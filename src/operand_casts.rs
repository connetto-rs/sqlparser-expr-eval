//! Casts PostgreSQL stores on the string literal operands of an operator and
//! on the string literal arguments of `COALESCE`, `GREATEST`, `LEAST` and
//! `NULLIF`.

use alloc::vec::Vec;
use core::mem;

use sql_values::postgres::BuiltinType;
use sqlparser::ast::{
    CastKind, DataType, Expr, FunctionArg, FunctionArgExpr, FunctionArguments, ValueWithSpan,
};

use crate::{
    CoercionStep, Context, OperatorCoercions, Type,
    literal_casts::uncast,
    postgres::common_type,
    predicate::string_value,
    stored_arrays::{is_untyped, resolved},
    syntax::unnest,
};

/// Which operand of a binary operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Side {
    Left,
    Right,
}

/// Drops the cast of each string literal operand of the binary operator
/// `node` applies where [`Context::operator_coercions`] resolves the operator
/// without it to the same operator, reading the bare literal as the cast's
/// type.
///
/// The left operand is read first, and the right one beside what that leaves.
pub(crate) fn operator<C: Context>(node: &mut Expr, context: &mut C) -> Result<(), C::Error> {
    let mut stored = None;
    for side in [Side::Left, Side::Right] {
        let Some((literal, data_type)) = operand(node, side).and_then(|slot| string_cast(slot))
        else {
            continue;
        };
        let bare = Expr::Value(literal.clone());
        let Some(passed) = context.data_type(data_type) else { continue };
        if stored.is_none() {
            stored = context.operator_coercions(node)?;
        }
        let Some(resolved) = &stored else { return Ok(()) };
        let Some(written) = replace(node, side, bare) else { continue };
        match context.operator_coercions(node)? {
            Some(bare) if reads_alike(resolved, &bare, side, &passed) => stored = Some(bare),
            _ => {
                replace(node, side, written);
            }
        }
    }
    Ok(())
}

/// Drops the cast of each string literal among `arguments`, those of a
/// `COALESCE`, `GREATEST`, `LEAST` or `NULLIF`, where the other arguments
/// join into the cast's type, which PostgreSQL then reads the bare literal
/// as. Arguments that are all untyped join into `text`.
///
/// `NULLIF` compares its two arguments with `=`, which reads a literal as the
/// other argument's type.
pub(crate) fn joined<C: Context>(
    arguments: &mut FunctionArguments,
    context: &mut C,
) -> Result<(), C::Error> {
    let FunctionArguments::List(list) = arguments else { return Ok(()) };
    let arguments: Option<Vec<&mut Expr>> = list.args.iter_mut().map(positional).collect();
    let Some(mut arguments) = arguments else { return Ok(()) };
    if !arguments.iter().any(|argument| string_cast(argument).is_some()) {
        return Ok(());
    }
    // The type each argument takes part with, `None` for an untyped literal.
    let mut types = Vec::with_capacity(arguments.len());
    for argument in &arguments {
        types.push(if is_untyped(argument) {
            None
        } else {
            let Some(ty) = resolved(argument, context)? else { return Ok(()) };
            Some(ty)
        });
    }
    for (position, argument) in arguments.iter_mut().enumerate() {
        let Some((_, data_type)) = string_cast(argument) else { continue };
        let passed = context.data_type(data_type);
        let stored = types[position].take();
        if passed.is_some() && common(types.iter().flatten(), context) == passed {
            uncast(argument);
        } else {
            types[position] = stored;
        }
    }
    Ok(())
}

/// The type PostgreSQL joins `types` into, `text` for none.
fn common<'t, C: Context>(
    mut types: impl Iterator<Item = &'t Type<C::Type>>,
    context: &C,
) -> Option<Type<C::Type>>
where
    C::Type: 't,
{
    let Some(first) = types.next() else { return Some(Type::Builtin(BuiltinType::Text)) };
    types.try_fold(first.clone(), |current, ty| common_type(&current, ty, context)?.0)
}

/// The expression `argument` passes by position.
fn positional(argument: &mut FunctionArg) -> Option<&mut Expr> {
    match argument {
        FunctionArg::Unnamed(FunctionArgExpr::Expr(expression)) => Some(expression),
        _ => None,
    }
}

/// The string literal `expression` casts and the type it casts it to.
fn string_cast(expression: &Expr) -> Option<(&ValueWithSpan, &DataType)> {
    let Expr::Cast { kind: CastKind::Cast | CastKind::DoubleColon, expr, data_type, format: None } =
        unnest(expression)
    else {
        return None;
    };
    match unnest(expr) {
        Expr::Value(value) if string_value(&value.value).is_some() => Some((value, data_type)),
        _ => None,
    }
}

/// The operand on `side` of the binary operator `node` applies.
fn operand(node: &mut Expr, side: Side) -> Option<&mut Expr> {
    let Expr::BinaryOp { left, right, .. } = node else { return None };
    Some(match side {
        Side::Left => left,
        Side::Right => right,
    })
}

/// Puts `operand` on `side` of the binary operator `node` applies, giving
/// back the operand it replaces.
fn replace(node: &mut Expr, side: Side, operand: Expr) -> Option<Expr> {
    self::operand(node, side).map(|slot| mem::replace(slot, operand))
}

/// Whether the operator `bare` resolves with the literal on `side` bare is
/// the one `stored` resolves, reading the literal as the `passed` type the
/// stored operand reaches it as and the other operand alike.
fn reads_alike<Operator: Eq, Cast: Eq, Handle: Eq>(
    stored: &OperatorCoercions<Operator, Cast, Handle>,
    bare: &OperatorCoercions<Operator, Cast, Handle>,
    side: Side,
    passed: &Type<Handle>,
) -> bool {
    let (written, literal, others) = match side {
        Side::Left => (&stored.left, &bare.left, stored.right == bare.right),
        Side::Right => (&stored.right, &bare.right, stored.left == bare.left),
    };
    let read = literal.as_ref().is_some_and(|coercion| {
        coercion.target == *passed
            && matches!(
                coercion.steps.as_slice(),
                [CoercionStep::LiteralInput { type_name }] if type_name == passed
            )
    });
    read && others
        && bare.operator == stored.operator
        && written.as_ref().is_none_or(|coercion| coercion.steps.is_empty())
}
