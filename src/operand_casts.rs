//! Casts PostgreSQL stores on the operands of an operator, on the string
//! literal elements of an array it compares with, and on the string literal
//! arguments of `COALESCE`, `GREATEST`, `LEAST` and `NULLIF`.

use alloc::{boxed::Box, vec::Vec};
use core::mem;

use sql_values::postgres::BuiltinType;
use sqlparser::ast::{CastKind, DataType, Expr, FunctionArg, FunctionArgExpr, FunctionArguments};

use crate::{
    Context, OperatorCoercions, QuantifiedCoercions, Type,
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

/// Drops the cast of each operand of the binary operator or the comparison
/// with `ANY` or `ALL` that `node` applies where the context resolves the
/// operator without it to the same operator, converting the bare operand to
/// the cast's type.
///
/// Each cast is read beside what the drops before it leave, those of string
/// literals first and then the right operand's, so `(c)::text = ANY
/// ('{a}'::text[])` over a `char(n)` keeps the cast of `c`.
pub(crate) fn operator<C: Context>(node: &mut Expr, context: &mut C) -> Result<(), C::Error> {
    let mut stored = None;
    for (literal, side) in
        [(true, Side::Right), (true, Side::Left), (false, Side::Right), (false, Side::Left)]
    {
        let cast = operand(node, side).and_then(|slot| plain_cast(slot));
        if cast.is_some_and(|(inner, _)| literal == is_string(inner)) {
            drop_cast(node, side, &mut stored, context)?;
        }
    }
    Ok(())
}

/// Drops the cast of the left operand of `node` as [`operator`] does.
pub(crate) fn left<C: Context>(node: &mut Expr, context: &mut C) -> Result<(), C::Error> {
    drop_cast(node, Side::Left, &mut None, context)
}

/// The type the operator `node` applies converts its left operand to, `None`
/// where it reads the operand unconverted.
pub(crate) fn left_conversion<C: Context>(
    node: &Expr,
    context: &mut C,
) -> Result<Option<Type<C::Type>>, C::Error> {
    let left = resolution(node, context)?.and_then(|resolved| resolved.left);
    Ok(left.filter(|coercion| !coercion.steps.is_empty()).map(|coercion| coercion.target))
}

/// Drops the cast of the operand on `side` where `node` resolves alike
/// without it. `stored` holds the operator `node` resolves, once asked.
fn drop_cast<C: Context>(
    node: &mut Expr,
    side: Side,
    stored: &mut Option<OperatorCoercions<C::Operator, C::Cast, C::Type>>,
    context: &mut C,
) -> Result<(), C::Error> {
    let cast = operand(node, side).and_then(|slot| plain_cast(slot)).and_then(|(inner, ty)| {
        let passed = context.data_type(ty)?;
        Some((parenthesized(inner.clone()), passed))
    });
    let Some((bare, passed)) = cast else { return Ok(()) };
    if stored.is_none() {
        *stored = resolution(node, context)?;
    }
    let Some(resolved) = &*stored else { return Ok(()) };
    let Some(written) = replace(node, side, bare) else { return Ok(()) };
    match resolution(node, context)? {
        Some(bare) if reads_alike(resolved, &bare, side, &passed) => *stored = Some(bare),
        _ => {
            replace(node, side, written);
        }
    }
    Ok(())
}

/// The operator `node` applies, with the conversion of the whole array as the
/// right operand's in a comparison with `ANY` or `ALL`.
#[expect(clippy::type_complexity, reason = "resolution preserves distinct catalog handle kinds")]
fn resolution<C: Context>(
    node: &Expr,
    context: &mut C,
) -> Result<Option<OperatorCoercions<C::Operator, C::Cast, C::Type>>, C::Error> {
    if matches!(node, Expr::BinaryOp { .. }) {
        return context.operator_coercions(node);
    }
    Ok(match context.quantified_coercions(node)? {
        Some(QuantifiedCoercions::Scalar { comparison, array, .. }) => {
            Some(OperatorCoercions { right: array, ..comparison })
        }
        _ => None,
    })
}

/// Drops the cast of each string literal element of the `ARRAY[...]` that
/// `array` is, where the other elements join into the cast's type.
pub(crate) fn elements<C: Context>(array: &mut Expr, context: &mut C) -> Result<(), C::Error> {
    match array {
        Expr::Nested(inner) => elements(inner, context),
        Expr::Array(array) => join(&mut array.elem.iter_mut().collect::<Vec<_>>(), context),
        _ => Ok(()),
    }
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
    join(&mut arguments, context)
}

/// Drops the cast of each string literal among `arguments` where the others
/// join into the cast's type, the last one first, so that the first keeps the
/// type of arguments that are all cast literals.
fn join<C: Context>(arguments: &mut [&mut Expr], context: &mut C) -> Result<(), C::Error> {
    if !arguments.iter().any(|argument| string_cast(argument).is_some()) {
        return Ok(());
    }
    // The type each argument takes part with, `None` for an untyped literal.
    let mut types = Vec::with_capacity(arguments.len());
    for argument in arguments.iter() {
        types.push(if is_untyped(argument) {
            None
        } else {
            let Some(ty) = resolved(argument, context)? else { return Ok(()) };
            Some(ty)
        });
    }
    for (position, argument) in arguments.iter_mut().enumerate().rev() {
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
fn string_cast(expression: &Expr) -> Option<(&Expr, &DataType)> {
    plain_cast(expression).filter(|(inner, _)| is_string(inner))
}

/// Whether `expression` is a string literal.
fn is_string(expression: &Expr) -> bool {
    matches!(expression, Expr::Value(value) if string_value(&value.value).is_some())
}

/// What `expression` casts and the type it casts it to.
pub(crate) fn plain_cast(expression: &Expr) -> Option<(&Expr, &DataType)> {
    let Expr::Cast { kind: CastKind::Cast | CastKind::DoubleColon, expr, data_type, format: None } =
        unnest(expression)
    else {
        return None;
    };
    Some((unnest(expr), data_type))
}

/// `expression` as the operand of a cast or an operator, in parentheses where
/// it may bind looser.
pub(crate) fn parenthesized(expression: Expr) -> Expr {
    match expression {
        Expr::Identifier(_)
        | Expr::CompoundIdentifier(_)
        | Expr::Value(_)
        | Expr::Cast { .. }
        | Expr::Array(_)
        | Expr::Function(_)
        | Expr::Nested(_) => expression,
        _ => Expr::Nested(Box::new(expression)),
    }
}

/// The operand on `side` of the operator `node` applies.
fn operand(node: &mut Expr, side: Side) -> Option<&mut Expr> {
    let (Expr::BinaryOp { left, right, .. }
    | Expr::AnyOp { left, right, .. }
    | Expr::AllOp { left, right, .. }) = node
    else {
        return None;
    };
    Some(match side {
        Side::Left => left,
        Side::Right => right,
    })
}

/// Puts `operand` on `side` of the operator `node` applies, giving
/// back the operand it replaces.
fn replace(node: &mut Expr, side: Side, operand: Expr) -> Option<Expr> {
    self::operand(node, side).map(|slot| mem::replace(slot, operand))
}

/// Whether the operator `bare` resolves with the operand on `side` bare is
/// the one `stored` resolves, converting that operand to the `passed` type the
/// stored one reaches it as and reading the other operand alike.
fn reads_alike<Operator: Eq, Cast: Eq, Handle: Eq>(
    stored: &OperatorCoercions<Operator, Cast, Handle>,
    bare: &OperatorCoercions<Operator, Cast, Handle>,
    side: Side,
    passed: &Type<Handle>,
) -> bool {
    let (written, converted, others) = match side {
        Side::Left => (&stored.left, &bare.left, stored.right == bare.right),
        Side::Right => (&stored.right, &bare.right, stored.left == bare.left),
    };
    others
        && bare.operator == stored.operator
        && converted
            .as_ref()
            .is_some_and(|coercion| coercion.target == *passed && !coercion.steps.is_empty())
        && written.as_ref().is_none_or(|coercion| coercion.steps.is_empty())
}
