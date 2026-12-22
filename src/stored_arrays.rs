//! An `IN` or `NOT IN` list PostgreSQL stored as `= ANY (ARRAY[...])` or
//! `<> ALL (ARRAY[...])`, written back as the list.

use alloc::{boxed::Box, vec, vec::Vec};
use core::{mem, ops::ControlFlow};

use sql_values::postgres::BuiltinType;
use sqlparser::{
    ast::{Array, ArrayElemTypeDef, BinaryOperator, CastKind, DataType, Expr, InTarget, Value},
    dialect::PostgreSqlDialect,
};
use sqlparser_walk::walk_expressions;

use crate::{
    Context, Guarantees, Type, builtin_data_type, builtin_type,
    forward::evaluate,
    literal_casts::{Literal, literal_cast, relabel, relabels, uncast},
    literal_type,
    operand_casts::{self, parenthesized, plain_cast},
    postgres::common_type,
    scalar::number_literal,
    syntax::{signed_number, unnest},
};

/// Writes `expression`, a stored `x = ANY (ARRAY[e1, e2, ...])` or
/// `x <> ALL (ARRAY[e1, e2, ...])`, as `x IN (e1, e2, ...)` or
/// `x NOT IN (e1, e2, ...)`, where PostgreSQL parses that list to the stored
/// array.
///
/// PostgreSQL reads a list of two elements or more that name no column as an
/// array of the common type of `x` and the elements, a string literal taking
/// no part in it. The list is written only when that type is the stored
/// array's, once each cast of a literal and each relabel over a cast is
/// dropped. So `r = ANY (ARRAY[(0.5)::double precision, ...])` over a `real`
/// stays, since the list would compare `real` values. Any other cast stays on
/// its element, as in `k IN ((current_user)::text, 'x')`.
///
/// A relabel of the whole array is dropped with the same relabel of `x`, as
/// PostgreSQL stores `v IN ('a', 'b')` over a `varchar` as `(v)::text = ANY
/// ((ARRAY['a'::character varying, 'b'::character varying])::text[])`.
///
/// A cast of `x` alone to `text` is dropped over a `varchar` or a `char(n)`
/// beside an array of `name`, as PostgreSQL stores `v IN (current_user, 'x')`
/// as `(v)::text = ANY (ARRAY[CURRENT_USER, 'x'::name])`.
///
/// Any other cast of `x` is dropped where the list over the bare `x` parses to
/// the same array and the operator converts `x` alike, as PostgreSQL stores
/// `label IN ('a', 'b')` over a domain on `text` as `(label)::text = ANY
/// (ARRAY['a'::text, 'b'::text])`.
///
/// Where the operator converts a bare `x` to the array's type and only the
/// list over the converted `x` parses to the array, `x` is written with that
/// cast. `v = ANY (ARRAY['a', 'b'])` over a `varchar` is `v::text IN ('a',
/// 'b')`, since `v IN ('a', 'b')` reads an array of `varchar`.
///
/// An element naming a column, even inside a subquery, keeps the array, since
/// the column may be an outer query's.
///
/// # Errors
///
/// Returns the context's error when `x` or an element fails to resolve.
pub(crate) fn listed<C: Context>(expression: &mut Expr, context: &mut C) -> Result<(), C::Error> {
    let Some((left, elements, relabelled)) = comparison(expression) else { return Ok(()) };
    if relabelled.is_none()
        && let Some((bare, _)) = plain_cast(left)
        && listable(bare, OperandCast::None, elements, context)?
    {
        operand_casts::left(expression, context)?;
    }
    let Some(operand) = list_operand(expression, context)? else { return Ok(()) };
    let negated = matches!(expression, Expr::AllOp { .. });
    let Some((left, elements, _)) = comparison(expression) else { return Ok(()) };
    let mut elements = mem::take(elements);
    for element in &mut elements {
        if literal_cast(element).or_else(|| relabel(element)).is_some() {
            uncast(element);
        }
    }
    let mut expr = mem::replace(left, Box::new(Expr::Value(Value::Null.into())));
    match operand {
        ListOperand::Written => {}
        ListOperand::Uncast => uncast(&mut expr),
        ListOperand::Cast(data_type) => *expr = cast(parenthesized(*expr), data_type),
    }
    *expression = Expr::In { expr, target: InTarget::List(elements), negated, global: false };
    Ok(())
}

/// Drops the cast of the operand `x` of a written `x IN (e1, e2, ...)` or
/// `x NOT IN (e1, e2, ...)` where PostgreSQL stores the list without it alike.
///
/// # Errors
///
/// Returns the context's error when `x` or an element fails to resolve.
pub(crate) fn uncast_operand<C: Context>(
    expression: &mut Expr,
    context: &mut C,
) -> Result<(), C::Error> {
    let Expr::In { expr, target: InTarget::List(elements), negated, .. } = expression else {
        return Ok(());
    };
    let Some((bare, data_type)) = plain_cast(expr) else { return Ok(()) };
    if elements.len() < 2 || is_untyped(bare) || elements.iter().any(names_column) {
        return Ok(());
    }
    let Some(passed) = context.data_type(data_type) else { return Ok(()) };
    let Some(operand) = resolved(bare, context)? else { return Ok(()) };
    let mut listed = Vec::new();
    for element in elements.iter().filter(|element| !is_untyped(element)) {
        let Some(ty) = resolved(element, context)? else { return Ok(()) };
        listed.push(ty);
    }
    let stored = joined(passed, &listed, elements.len(), context);
    if stored.is_none() || joined(operand, &listed, elements.len(), context) != stored {
        return Ok(());
    }
    // The comparison PostgreSQL stores, over an array of the same type.
    let data_type = match stored.and_then(|ty| ty.builtin()) {
        Some(builtin) => builtin_data_type(builtin),
        None => data_type.clone(),
    };
    let element = cast(Expr::Value(Value::Null.into()), data_type);
    let left = mem::replace(expr, Box::new(Expr::Value(Value::Null.into())));
    let right = Box::new(Expr::Array(Array { elem: vec![element], named: true }));
    let mut comparison = if *negated {
        Expr::AllOp { left, compare_op: BinaryOperator::NotEq, right }
    } else {
        Expr::AnyOp { left, compare_op: BinaryOperator::Eq, right, is_some: false }
    };
    let outcome = operand_casts::left(&mut comparison, context);
    let Some((left, ..)) = self::comparison(&mut comparison) else { return outcome };
    mem::swap(expr, left);
    outcome
}

/// `expression::data_type`.
fn cast(expression: Expr, data_type: DataType) -> Expr {
    let expr = Box::new(expression);
    Expr::Cast { kind: CastKind::DoubleColon, expr, data_type, format: None }
}

/// The operand, the elements and the type a cast of the whole array gives
/// them, for `= ANY (ARRAY[...])` and `<> ALL (ARRAY[...])`.
fn comparison(
    expression: &mut Expr,
) -> Option<(&mut Box<Expr>, &mut Vec<Expr>, Option<BuiltinType>)> {
    let (Expr::AnyOp { left, compare_op: BinaryOperator::Eq, right, .. }
    | Expr::AllOp { left, compare_op: BinaryOperator::NotEq, right }) = expression
    else {
        return None;
    };
    let (elements, relabelled) = array(right)?;
    Some((left, elements, relabelled))
}

/// How a list writes the operand of the comparison it stands for.
enum ListOperand {
    /// As the comparison does.
    Written,
    /// Without its cast.
    Uncast,
    /// Cast to this type.
    Cast(DataType),
}

/// The operand of the list PostgreSQL parses to the array `expression`
/// compares with, `None` where no list does.
fn list_operand<C: Context>(
    expression: &mut Expr,
    context: &mut C,
) -> Result<Option<ListOperand>, C::Error> {
    let Some((left, elements, relabelled)) = comparison(expression) else { return Ok(None) };
    let cast = match unnest(left) {
        Expr::Cast { expr, data_type, .. } => {
            builtin_type(data_type).map(|target| (expr.as_ref(), target))
        }
        _ => None,
    };
    let dropped = match (relabelled, cast) {
        (Some(target), Some((operand, own))) if own == target => {
            Some((operand, OperandCast::WithArray(target)))
        }
        (Some(_), _) => return Ok(None),
        (None, Some((operand, BuiltinType::Text))) => Some((operand, OperandCast::BesideNames)),
        (None, _) => None,
    };
    if let Some((operand, cast)) = dropped
        && listable(operand, cast, elements, context)?
    {
        return Ok(Some(ListOperand::Uncast));
    }
    if relabelled.is_some() {
        return Ok(None);
    }
    if listable(left, OperandCast::None, elements, context)? {
        return Ok(Some(ListOperand::Written));
    }
    if is_untyped(left) || elements.len() < 2 || elements.iter().any(names_column) {
        return Ok(None);
    }
    let Some(converted) = operand_casts::left_conversion(expression, context)? else {
        return Ok(None);
    };
    let Some((_, elements, _)) = comparison(expression) else { return Ok(None) };
    let Some(target) = converted.builtin() else { return Ok(None) };
    Ok(lists(converted, OperandCast::None, elements, context)?
        .then(|| ListOperand::Cast(builtin_data_type(target))))
}

/// The cast PostgreSQL stored over the operand of a list.
#[derive(Clone, Copy)]
enum OperandCast {
    /// No cast.
    None,
    /// A relabel to this type, over the whole array too.
    WithArray(BuiltinType),
    /// A cast to `text`, to compare with the `name` elements of the array.
    BesideNames,
}

/// The elements of the array `expression` writes, with the type a cast of the
/// whole array gives them.
fn array(expression: &mut Expr) -> Option<(&mut Vec<Expr>, Option<BuiltinType>)> {
    match expression {
        Expr::Array(array) => Some((&mut array.elem, None)),
        Expr::Nested(inner) => array(inner),
        Expr::Cast {
            kind: CastKind::Cast | CastKind::DoubleColon,
            expr,
            data_type: DataType::Array(ArrayElemTypeDef::SquareBracket(target, None)),
            format: None,
        } => {
            match array(expr)? {
                (elements, None) => Some((elements, Some(builtin_type(target)?))),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether PostgreSQL reads the `IN` list of `left` and the `elements` of a
/// stored array to that array and stores `cast` over `left`.
fn listable<C: Context>(
    left: &Expr,
    cast: OperandCast,
    elements: &[Expr],
    context: &mut C,
) -> Result<bool, C::Error> {
    if elements.len() < 2 || elements.iter().any(names_column) {
        return Ok(false);
    }
    let Some(operand) = resolved(left, context)? else { return Ok(false) };
    lists(operand, cast, elements, context)
}

/// [`listable`] over an operand of the type `operand`.
fn lists<C: Context>(
    operand: Type<C::Type>,
    cast: OperandCast,
    elements: &[Expr],
    context: &mut C,
) -> Result<bool, C::Error> {
    let mut stored = None;
    let mut listed = Vec::new();
    for element in elements {
        let (ty, bare) = match element_types(element) {
            Some((ty, bare)) => (Type::Builtin(ty), bare.map(Type::Builtin)),
            None if is_untyped(element) => continue,
            None => {
                let Some(ty) = resolved(element, context)? else { return Ok(false) };
                (ty.clone(), Some(ty))
            }
        };
        if *stored.get_or_insert_with(|| ty.clone()) != ty {
            return Ok(false);
        }
        listed.extend(bare);
    }
    // An array of untyped literals alone is a `text[]`.
    let stored = stored.unwrap_or(Type::Builtin(BuiltinType::Text));
    let base = || operand.base(context).builtin().map(BuiltinType::pg_type);
    let casts = match cast {
        OperandCast::None => true,
        OperandCast::WithArray(target) => base().is_some_and(|source| relabels(source, target)),
        OperandCast::BesideNames => {
            stored.builtin() == Some(BuiltinType::Name)
                && matches!(base(), Some(BuiltinType::Varchar(_) | BuiltinType::Bpchar(_)))
        }
    };
    Ok(casts && joined(operand, &listed, elements.len(), context) == Some(stored))
}

/// The type PostgreSQL reads the array of a list as, over an operand of the
/// type `operand` and `count` elements, those that are typed being `listed`.
/// A domain gives way to its base type unless every element has it.
fn joined<C: Context>(
    operand: Type<C::Type>,
    listed: &[Type<C::Type>],
    count: usize,
    context: &C,
) -> Option<Type<C::Type>> {
    let common = if listed.len() == count && listed.iter().all(|ty| *ty == operand) {
        operand
    } else {
        unmodified(operand.base(context).into_owned())
    };
    listed.iter().try_fold(common, |common, ty| common_type(&common, ty, context)?.0)
}

/// `ty` without its modifier.
fn unmodified<Handle>(ty: Type<Handle>) -> Type<Handle> {
    match ty {
        Type::Builtin(builtin) => Type::Builtin(builtin.pg_type()),
        Type::Catalog(_) => ty,
    }
}

/// The type `expression` resolves to, without its modifier.
pub(crate) fn resolved<C: Context>(
    expression: &Expr,
    context: &mut C,
) -> Result<Option<Type<C::Type>>, C::Error> {
    let evaluation = evaluate(expression, &PostgreSqlDialect {}, context, &Guarantees::new())?;
    Ok(evaluation.ty().cloned().map(unmodified))
}

/// The type of the stored array element `expression` and the type of what
/// dropping its cast leaves, `None` for a string literal or a cast a relabel
/// stood over. Answers for a number and for a cast that drops.
fn element_types(expression: &Expr) -> Option<(BuiltinType, Option<BuiltinType>)> {
    if let Some((literal, target)) = literal_cast(expression).or_else(|| relabel(expression)) {
        return Some(match literal {
            Literal::Number(own) => (target, Some(own)),
            Literal::Text | Literal::Relabel => (target, None),
        });
    }
    let (digits, negated) = signed_number(unnest(expression), false)?;
    let own = number_literal(digits, negated)?.1;
    Some((own, Some(own)))
}

/// Whether `expression` is a literal that takes the type of its place.
pub(crate) fn is_untyped(expression: &Expr) -> bool {
    matches!(
        unnest(expression),
        Expr::Value(value) if literal_type(&value.value) == Some(BuiltinType::Unknown)
    )
}

/// Whether `expression` names a column, inside a subquery included.
fn names_column(expression: &Expr) -> bool {
    walk_expressions(expression, |node| {
        if matches!(node, Expr::Identifier(_) | Expr::CompoundIdentifier(_)) {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_break()
}
