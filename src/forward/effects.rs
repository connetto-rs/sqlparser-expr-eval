use alloc::vec;
use core::ops::ControlFlow;

use sql_values::postgres::BuiltinType;
use sqlparser::ast::{
    BinaryOperator, DataType, Expr, Function, FunctionArguments, InTarget, LikeKind, Visitor,
};

use crate::{
    CalleeKind, CastResolution, Context, EvalDialect, Evaluation, Guarantees, Type, Volatility,
    resolution_effects, support, syntax,
};

pub(super) fn node<C: Context>(
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    expression: &Expr,
) -> Result<Volatility, C::Error> {
    if syntax::is_reference(expression) {
        return Ok(Volatility::Volatile);
    }
    match expression {
        Expr::Function(_) if support::row_fields(dialect, expression).is_some() => {
            Ok(Volatility::Immutable)
        }
        Expr::Interval(interval) if !matches!(interval.value.as_ref(), Expr::Value(_)) => {
            Ok(Volatility::Volatile)
        }
        Expr::Function(call) if syntax::plain_arguments(call).is_none() => Ok(Volatility::Volatile),
        Expr::Cast { .. } => Ok(Volatility::Immutable),
        Expr::Function(call) if !context.has_catalog() => callee_volatility(context, call),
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
        | Expr::Like { kind: LikeKind::Like, .. }
        | Expr::ILike { .. }
        | Expr::SimilarTo { .. }
        | Expr::AnyOp { .. }
        | Expr::AllOp { .. }
        | Expr::Function(_) => resolution_effects::volatility(context, expression),
        _ => Ok(Volatility::Volatile),
    }
}

pub(super) fn skipped<C: Context>(
    dialect: &dyn EvalDialect<C>,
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
        let expression = syntax::unnest(expression);
        if support::resolve_reference(context, expression)?.is_some() {
            continue;
        }
        if context.has_catalog() && matches!(expression, Expr::Cast { .. }) {
            return Ok(Volatility::Volatile);
        }
        result = result.max(node(dialect, context, expression)?);
        if result == Volatility::Volatile {
            return Ok(result);
        }
        let child_depth = depth + 1;
        match expression {
            Expr::Function(call) => {
                pending.extend(
                    syntax::plain_arguments(call)
                        .into_iter()
                        .flatten()
                        .filter_map(syntax::argument_expression)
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
                support::push_operands(&mut children, expression);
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

/// The most volatile function evaluating `expression` may run, through a
/// call, an operator, a written cast or a conversion the catalog inserts,
/// its nested queries included. A column reference or a row constructor runs
/// none, and a written cast whose operand's type does not resolve counts as
/// `Volatile`.
///
/// # Errors
///
/// Returns the context's resolution error.
pub fn function_volatility<C: Context>(
    expression: &Expr,
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
) -> Result<Volatility, C::Error> {
    let mut walk = FunctionWalk { dialect, context, most: Volatility::Immutable };
    match sqlparser_walk::walk(expression, &mut walk) {
        ControlFlow::Continue(()) => Ok(walk.most),
        ControlFlow::Break(None) => Ok(Volatility::Volatile),
        ControlFlow::Break(Some(error)) => Err(error),
    }
}

/// Visits each node [`function_volatility`] reads, keeping the most volatile
/// function seen, and stops at a `Volatile` one or a resolution error.
struct FunctionWalk<'a, C: Context> {
    dialect: &'a dyn EvalDialect<C>,
    context: &'a mut C,
    most: Volatility,
}

impl<C: Context> Visitor for FunctionWalk<'_, C> {
    type Break = Option<C::Error>;

    fn pre_visit_expr(&mut self, expression: &Expr) -> ControlFlow<Self::Break> {
        match runs(self.dialect, self.context, expression) {
            Ok(Volatility::Volatile) => ControlFlow::Break(None),
            Ok(volatility) => {
                self.most = self.most.max(volatility);
                ControlFlow::Continue(())
            }
            Err(error) => ControlFlow::Break(Some(error)),
        }
    }
}

/// The most volatile function `node` itself runs, apart from its operands.
fn runs<C: Context>(
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    node: &Expr,
) -> Result<Volatility, C::Error> {
    match node {
        Expr::Function(_) if support::row_fields(dialect, node).is_some() => {
            Ok(Volatility::Immutable)
        }
        Expr::Cast { expr, data_type, .. } if context.has_catalog() => {
            if let Some(volatility) =
                super::pushed_cast_volatility(node, expr, data_type, dialect, context)?
            {
                return Ok(volatility);
            }
            if let Some(fields) = support::row_fields(dialect, expr) {
                return row_cast(dialect, context, &fields, data_type);
            }
            let source = super::evaluate(expr, dialect, context, &Guarantees::new())?;
            let unknown = Type::Builtin(BuiltinType::Unknown);
            let Some(source_type) = written_type::<C>(&source, &unknown) else {
                return Ok(Volatility::Volatile);
            };
            match context.explicit_cast(node, source_type)? {
                CastResolution::Coercion(plan) => crate::coercion_volatility(context, &plan),
                CastResolution::Missing | CastResolution::Unresolved => Ok(Volatility::Volatile),
            }
        }
        Expr::Function(call) if !context.has_catalog() => callee_volatility(context, call),
        Expr::BinaryOp { op: BinaryOperator::PGCustomBinaryOperator(_), .. }
            if !context.has_catalog() =>
        {
            Ok(Volatility::Volatile)
        }
        _ => resolution_effects::volatility(context, node),
    }
}

/// The type of the evaluated cast operand `source`, `unknown` for a `NULL`
/// of no type.
fn written_type<'a, C: Context>(
    source: &'a Evaluation<C::Type>,
    unknown: &'a Type<C::Type>,
) -> Option<&'a Type<C::Type>> {
    source.ty().or_else(|| source.is_always_null().then_some(unknown))
}

/// The most volatile conversion a cast of the row constructor of `fields` to
/// `data_type` runs, each field converted explicitly to the type of its
/// attribute as `coerce_record_to_complex` converts it. `Volatile` unless
/// `data_type` is a composite type of as many attributes.
fn row_cast<C: Context>(
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    fields: &[&Expr],
    data_type: &DataType,
) -> Result<Volatility, C::Error> {
    let Some(Type::Catalog(target)) = context.data_type(data_type) else {
        return Ok(Volatility::Volatile);
    };
    let Some(attributes) = context.composite_fields(&target) else {
        return Ok(Volatility::Volatile);
    };
    if attributes.len() != fields.len() {
        return Ok(Volatility::Volatile);
    }
    // `explicit_coercion` borrows the context mutably.
    let attributes: vec::Vec<Type<C::Type>> =
        attributes.iter().map(|(_, attribute)| attribute.clone()).collect();
    let unknown = Type::Builtin(BuiltinType::Unknown);
    let mut result = Volatility::Immutable;
    for (field, attribute) in fields.iter().zip(&attributes) {
        let source = super::evaluate(field, dialect, context, &Guarantees::new())?;
        let Some(source_type) = written_type::<C>(&source, &unknown) else {
            return Ok(Volatility::Volatile);
        };
        let CastResolution::Coercion(plan) = context.explicit_coercion(source_type, attribute)?
        else {
            return Ok(Volatility::Volatile);
        };
        result = result.max(crate::coercion_volatility(context, &plan)?);
    }
    Ok(result)
}

/// The most volatile function a call may reach among the callees the context
/// lists for its name, read without a catalog. A call with no listed callee,
/// or one that is no plain function or returns a set, is `Volatile`.
fn callee_volatility<C: Context>(context: &mut C, call: &Function) -> Result<Volatility, C::Error> {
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

#[cfg(test)]
mod tests {
    use sqlparser::dialect::{PostgreSqlDialect, SQLiteDialect};

    use super::*;
    use crate::{
        Coercion, CoercionStep, CommonType, OperatorCoercions,
        resolution::tests::{Catalog, callee, parse},
    };

    fn functions(context: &mut Catalog, expression: &str) -> Result<Volatility, &'static str> {
        function_volatility(&parse(expression), &PostgreSqlDialect {}, context)
    }

    fn postgres_node(context: &mut Catalog, expression: &str) -> Result<Volatility, &'static str> {
        node(&PostgreSqlDialect {}, context, &parse(expression))
    }

    fn postgres_skipped(
        context: &mut Catalog,
        expression: &str,
        depth: u32,
    ) -> Result<Volatility, &'static str> {
        skipped(&PostgreSqlDialect {}, context, &parse(expression), depth)
    }

    /// Without a catalog a call reads through its listed callees, and only an
    /// `OPERATOR(...)` the context cannot know counts among operators.
    #[test]
    fn without_a_catalog_calls_read_their_callees() {
        let mut context = Catalog { legacy: true, ..Catalog::default() };
        for expression in ["custom(1)", "1 OPERATOR(app.<?>) 1", "EXISTS (SELECT custom(1))"] {
            assert_eq!(
                functions(&mut context, expression),
                Ok(Volatility::Volatile),
                "{expression}"
            );
        }
        for expression in ["a = 1", "CAST(1 AS INTEGER)", "coalesce(a, 1)"] {
            assert_eq!(
                functions(&mut context, expression),
                Ok(Volatility::Immutable),
                "{expression}"
            );
        }
        assert_eq!(functions(&mut context, "CURRENT_TIMESTAMP"), Ok(Volatility::Stable));
        context.callees = vec![callee(Volatility::Stable, false)];
        assert_eq!(functions(&mut context, "custom(1) + custom(2)"), Ok(Volatility::Stable));
    }

    /// Under a catalog a written cast reads the cast from its operand's type,
    /// and an operand of no known type leaves it `Volatile`.
    #[test]
    fn a_cast_reads_the_plan_from_its_operand_type() {
        let stable = Coercion {
            target: Type::Builtin(BuiltinType::Integer),
            steps: vec![CoercionStep::Function(3)],
        };
        let mut context = Catalog {
            operator: Some(OperatorCoercions { operator: 1, left: None, right: None }),
            explicit: CastResolution::Coercion(stable),
            ..Catalog::default()
        };
        for expression in ["CAST('1' AS INTEGER) = 1", "CAST(NULL AS INTEGER)"] {
            assert_eq!(functions(&mut context, expression), Ok(Volatility::Stable), "{expression}");
        }
        assert_eq!(functions(&mut context, "a = 1"), Ok(Volatility::Immutable));
        assert_eq!(functions(&mut context, "CAST(a AS INTEGER)"), Ok(Volatility::Volatile));
        context.explicit = CastResolution::Unresolved;
        assert_eq!(functions(&mut context, "CAST(1 AS INTEGER)"), Ok(Volatility::Volatile));
        context.operator = Some(OperatorCoercions { operator: 5, left: None, right: None });
        assert_eq!(functions(&mut context, "1 = 1"), Err("operator metadata unavailable"));
    }

    /// A cast PostgreSQL pushes into an array constructor runs each element's
    /// cast, and one whose element cast does not resolve is `Volatile`.
    #[test]
    fn a_cast_pushed_into_an_array_runs_its_element_casts() {
        let text = Type::Builtin(BuiltinType::Text);
        let mut context = Catalog {
            explicit: CastResolution::Coercion(Coercion { target: text.clone(), steps: vec![] }),
            coercion: CastResolution::Coercion(Coercion {
                target: Type::Builtin(BuiltinType::Integer),
                steps: vec![CoercionStep::Function(3)],
            }),
            common: Some(CommonType {
                target: text.clone(),
                inputs: vec![Coercion { target: text, steps: vec![] }],
            }),
            ..Catalog::default()
        };
        for expression in ["ARRAY['1']::INTEGER[]", "CAST(ARRAY[ARRAY['1']] AS INTEGER[])"] {
            assert_eq!(functions(&mut context, expression), Ok(Volatility::Stable), "{expression}");
        }
        assert_eq!(
            functions(&mut context, "TRY_CAST(ARRAY['1'] AS INTEGER[])"),
            Ok(Volatility::Immutable)
        );
        context.coercion = CastResolution::Unresolved;
        assert_eq!(functions(&mut context, "ARRAY['1']::INTEGER[]"), Ok(Volatility::Volatile));
    }

    /// A `ROW(...)` call PostgreSQL reads as a row constructor runs no
    /// function, so only its fields and the comparisons over it count.
    #[test]
    fn a_row_constructor_call_runs_no_function() {
        let stable = OperatorCoercions { operator: 3, left: None, right: None };
        let mut context = Catalog { row: Some(vec![Some(stable); 2]), ..Catalog::default() };
        assert_eq!(functions(&mut context, "ROW(1)"), Ok(Volatility::Immutable));
        assert_eq!(functions(&mut context, "ROW(1, 2) <> ROW(3, 4)"), Ok(Volatility::Stable));
        assert_eq!(functions(&mut context, "ROW(random())"), Ok(Volatility::Volatile));
        assert_eq!(postgres_node(&mut context, "ROW(1)"), Ok(Volatility::Immutable));
        assert_eq!(postgres_skipped(&mut context, "ROW(random())", 0), Ok(Volatility::Volatile));
        context.legacy = true;
        assert_eq!(functions(&mut context, "ROW(1)"), Ok(Volatility::Immutable));
        assert_eq!(postgres_node(&mut context, "ROW(1)"), Ok(Volatility::Immutable));
    }

    /// A dialect that does not read `ROW(...)` as a row resolves it as a
    /// call.
    #[test]
    fn a_row_call_outside_postgres_resolves_as_a_call() {
        let mut context = Catalog::default();
        let call = parse("ROW(1)");
        assert_eq!(
            function_volatility(&call, &SQLiteDialect {}, &mut context),
            Ok(Volatility::Volatile)
        );
        assert_eq!(node(&SQLiteDialect {}, &mut context, &call), Ok(Volatility::Volatile));
    }

    #[test]
    fn unsupported_and_set_returning_nodes_are_volatile() {
        let mut context = Catalog {
            legacy: true,
            callees: vec![callee(Volatility::Immutable, true)],
            ..Catalog::default()
        };
        assert_eq!(postgres_node(&mut context, "custom(1)"), Ok(Volatility::Volatile));
        assert_eq!(postgres_node(&mut context, "EXISTS(SELECT 1)"), Ok(Volatility::Volatile));
        assert_eq!(
            postgres_skipped(&mut context, "custom(DISTINCT 1)", 0),
            Ok(Volatility::Volatile)
        );
    }

    #[test]
    fn skipped_children_contribute_their_effects() {
        let mut context = Catalog { legacy: true, ..Catalog::default() };
        for expression in [
            "'a' LIKE custom('b')",
            "'a' ILIKE 'b' ESCAPE custom('!')",
            "custom('a') SIMILAR TO 'b'",
            "unknown_column LIKE 'b'",
            "1 = ANY(ARRAY[custom(2)])",
            "1 = ALL(ARRAY[custom(2)])",
        ] {
            assert_eq!(
                postgres_skipped(&mut context, expression, 0),
                Ok(Volatility::Volatile),
                "{expression}"
            );
        }
        assert_eq!(
            postgres_skipped(&mut context, "INTERVAL '1 day'", 0),
            Ok(Volatility::Immutable)
        );
        assert_eq!(
            postgres_skipped(&mut context, "TRUE", super::super::DEPTH_LIMIT),
            Ok(Volatility::Volatile)
        );
        context.legacy = false;
        assert_eq!(
            postgres_skipped(&mut context, "CAST(1 AS INTEGER)", 0),
            Ok(Volatility::Volatile)
        );
    }
}
