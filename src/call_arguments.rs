//! Casts PostgreSQL stores on the literal arguments of a call.

use core::mem;

use sqlparser::{
    ast::{CastKind, Expr, FunctionArg, FunctionArgExpr, FunctionArguments},
    dialect::PostgreSqlDialect,
};

use crate::{
    CallCoercions, CallResolution, CoercionStep, Context, Guarantees, Type, forward::evaluate,
    predicate::string_value, syntax::unnest,
};

/// What dropping an argument's outer cast leaves.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Step {
    /// The string literal cast a relabel stood over.
    Relabel,
    /// The bare string literal.
    Literal,
}

/// Drops the casts of the literal arguments of the call `node` is where
/// [`Context::call_resolution`] resolves the call without them to the same
/// function, reading the argument as the same value.
///
/// A relabel over a string literal cast, as in
/// `f(('write'::text)::character varying)`, is dropped where the call
/// relabels the literal cast to the relabel's type. A string literal cast,
/// as in `f(min_role => 'write'::text)`, is then dropped where the call reads
/// the bare literal as the cast's type. Arguments are read in written order,
/// each in the call the drops before it leave.
pub(crate) fn bare<C: Context>(node: &mut Expr, context: &mut C) -> Result<(), C::Error> {
    let Expr::Function(call) = node else { return Ok(()) };
    let FunctionArguments::List(list) = &call.args else { return Ok(()) };
    let mut stored = None;
    for position in 0..list.args.len() {
        while let Some(written) = argument(node, position)
            && let Some((candidate, step)) = candidate(written)
        {
            let passed = evaluate(written, &PostgreSqlDialect {}, context, &Guarantees::new())?;
            let Some(passed) = passed.ty().cloned() else { break };
            if stored.is_none() {
                stored = function(context.call_resolution(node)?);
            }
            let Some(resolved) = &stored else { return Ok(()) };
            let Some(written) = replace(node, position, candidate) else { break };
            match function(context.call_resolution(node)?) {
                Some(bare) if reads_alike(resolved, &bare, position, &passed, step) => {
                    stored = Some(bare);
                }
                _ => {
                    replace(node, position, written);
                    break;
                }
            }
        }
    }
    Ok(())
}

/// The argument at `position` of the call `node` is, when it is an
/// expression.
fn argument(node: &mut Expr, position: usize) -> Option<&mut Expr> {
    let Expr::Function(call) = node else { return None };
    let FunctionArguments::List(list) = &mut call.args else { return None };
    match list.args.get_mut(position)? {
        FunctionArg::Unnamed(FunctionArgExpr::Expr(argument))
        | FunctionArg::Named { arg: FunctionArgExpr::Expr(argument), .. }
        | FunctionArg::ExprNamed { arg: FunctionArgExpr::Expr(argument), .. } => Some(argument),
        _ => None,
    }
}

/// Puts `argument` at `position` of the call `node` is, giving back the
/// argument it replaces.
fn replace(node: &mut Expr, position: usize, argument: Expr) -> Option<Expr> {
    self::argument(node, position).map(|slot| mem::replace(slot, argument))
}

/// The argument `argument` is without its outer cast, when that cast is a
/// cast of a string literal or a cast over one.
fn candidate(argument: &Expr) -> Option<(Expr, Step)> {
    let Expr::Cast { kind: CastKind::Cast | CastKind::DoubleColon, expr, format: None, .. } =
        unnest(argument)
    else {
        return None;
    };
    match unnest(expr) {
        Expr::Value(value) if string_value(&value.value).is_some() => {
            Some((Expr::Value(value.clone()), Step::Literal))
        }
        inner @ Expr::Cast {
            kind: CastKind::Cast | CastKind::DoubleColon, format: None, ..
        } if matches!(candidate(inner), Some((_, Step::Literal))) => {
            Some((inner.clone(), Step::Relabel))
        }
        _ => None,
    }
}

/// The function a call resolves to with its argument conversions.
fn function<F, K, H>(
    resolution: Option<CallResolution<F, K, H>>,
) -> Option<CallCoercions<F, K, H>> {
    match resolution? {
        CallResolution::Function(call) => Some(call),
        CallResolution::Coercion(_) => None,
    }
}

/// Whether the call `bare` resolves with `step` applied at `position` passes
/// the same function the argument `stored` passes it as `passed`.
fn reads_alike<F: Eq, K, H: Eq>(
    stored: &CallCoercions<F, K, H>,
    bare: &CallCoercions<F, K, H>,
    position: usize,
    passed: &Type<H>,
    step: Step,
) -> bool {
    let Some(Some(coercion)) = bare.arguments.get(position) else { return false };
    let converted = match (step, coercion.steps.as_slice()) {
        (Step::Relabel, [CoercionStep::Relabel(_)]) => true,
        (Step::Literal, [CoercionStep::LiteralInput { type_name }]) => type_name == passed,
        _ => false,
    };
    converted
        && coercion.target == *passed
        && bare.function == stored.function
        && stored.arguments.get(position).is_some_and(|argument| {
            argument.as_ref().is_none_or(|coercion| coercion.steps.is_empty())
        })
}
