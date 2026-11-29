use alloc::vec;

use sqlparser::ast::{Expr, FunctionArguments, InTarget};

use crate::{CalleeKind, Context, Volatility, resolution_effects, support};

pub(super) fn node<C: Context>(context: &mut C, expression: &Expr) -> Result<Volatility, C::Error> {
    if support::is_reference(expression) {
        return Ok(Volatility::Volatile);
    }
    match expression {
        Expr::Interval(interval) if !matches!(interval.value.as_ref(), Expr::Value(_)) => {
            Ok(Volatility::Volatile)
        }
        Expr::Function(call) if support::plain_arguments(call).is_none() => {
            Ok(Volatility::Volatile)
        }
        Expr::Cast { .. } => Ok(Volatility::Immutable),
        Expr::Function(call) if !context.has_catalog() => {
            if support::plain_arguments(call).is_none() {
                return Ok(Volatility::Volatile);
            }
            if matches!(call.args, FunctionArguments::None) {
                return Ok(Volatility::Stable);
            }
            if matches!(
                support::simple_name(&call.name).as_deref(),
                Some("coalesce" | "nullif" | "greatest" | "least")
            ) {
                return Ok(Volatility::Immutable);
            }
            let callees = context.callees(call)?;
            if callees.is_empty() {
                return Ok(Volatility::Volatile);
            }
            Ok(callees.iter().fold(Volatility::Immutable, |current, callee| {
                current.max(if callee.kind == CalleeKind::Normal && !callee.returns_set {
                    callee.volatility
                } else {
                    Volatility::Volatile
                })
            }))
        }
        Expr::Value(_)
        | Expr::TypedString(_)
        | Expr::Interval(_)
        | Expr::Nested(_)
        | Expr::Collate { .. }
        | Expr::UnaryOp { .. }
        | Expr::BinaryOp { .. }
        | Expr::IsNull { .. }
        | Expr::IsNotNull { .. }
        | Expr::IsTrue(_)
        | Expr::IsNotTrue(_)
        | Expr::IsFalse(_)
        | Expr::IsNotFalse(_)
        | Expr::IsUnknown(_)
        | Expr::IsNotUnknown(_)
        | Expr::IsDistinctFrom(_, _)
        | Expr::IsNotDistinctFrom(_, _)
        | Expr::Between { .. }
        | Expr::In { target: InTarget::List(_), .. }
        | Expr::Tuple(_)
        | Expr::Array(_)
        | Expr::Case { .. }
        | Expr::Like { .. }
        | Expr::ILike { .. }
        | Expr::SimilarTo { .. }
        | Expr::AnyOp { .. }
        | Expr::AllOp { .. }
        | Expr::Function(_) => resolution_effects::volatility(context, expression),
        _ => Ok(Volatility::Volatile),
    }
}

pub(super) fn skipped<C: Context>(
    context: &mut C,
    expression: &Expr,
    depth: u32,
) -> Result<Volatility, C::Error> {
    let mut pending = vec![(expression, depth)];
    let mut result = Volatility::Immutable;
    while let Some((expression, depth)) = pending.pop() {
        if depth >= super::DEPTH_LIMIT {
            return Ok(Volatility::Volatile);
        }
        let expression = support::unnest(expression);
        if support::resolve_reference(context, expression)?.is_some() {
            continue;
        }
        if context.has_catalog() && matches!(expression, Expr::Cast { .. }) {
            return Ok(Volatility::Volatile);
        }
        result = result.max(node(context, expression)?);
        if result == Volatility::Volatile {
            return Ok(result);
        }
        let child_depth = depth + 1;
        match expression {
            Expr::Function(call) => {
                let Some(arguments) = support::plain_arguments(call) else {
                    return Ok(Volatility::Volatile);
                };
                pending.extend(
                    arguments
                        .iter()
                        .filter_map(support::argument_expression)
                        .map(|argument| (argument, child_depth)),
                );
            }
            Expr::Like { expr, pattern, escape_char, .. }
            | Expr::ILike { expr, pattern, escape_char, .. }
            | Expr::SimilarTo { expr, pattern, escape_char, .. } => {
                pending.extend([(expr.as_ref(), child_depth), (pattern.as_ref(), child_depth)]);
                pending.extend(escape_char.as_deref().map(|escape| (escape, child_depth)));
            }
            Expr::AnyOp { left, right, .. } | Expr::AllOp { left, right, .. } => {
                pending.extend([(left.as_ref(), child_depth), (right.as_ref(), child_depth)]);
            }
            Expr::Interval(_) => {}
            _ => {
                let mut children = DepthChildren { pending: &mut pending, depth: child_depth };
                if !support::push_operands(&mut children, expression) {
                    return Ok(Volatility::Volatile);
                }
            }
        }
    }
    Ok(result)
}

struct DepthChildren<'pending, 'expression> {
    pending: &'pending mut alloc::vec::Vec<(&'expression Expr, u32)>,
    depth: u32,
}

impl<'expression> Extend<&'expression Expr> for DepthChildren<'_, 'expression> {
    fn extend<Expressions: IntoIterator<Item = &'expression Expr>>(
        &mut self,
        expressions: Expressions,
    ) {
        self.pending.extend(expressions.into_iter().map(|expression| (expression, self.depth)));
    }
}
