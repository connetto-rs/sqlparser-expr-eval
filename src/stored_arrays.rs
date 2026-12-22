//! An `IN` or `NOT IN` list PostgreSQL stored as `= ANY (ARRAY[...])` or
//! `<> ALL (ARRAY[...])`, written back as the list.

use alloc::{boxed::Box, vec::Vec};
use core::{mem, ops::ControlFlow};

use sql_values::postgres::BuiltinType;
use sqlparser::{
    ast::{ArrayElemTypeDef, BinaryOperator, CastKind, DataType, Expr, InTarget, Value},
    dialect::PostgreSqlDialect,
};
use sqlparser_walk::walk_expressions;

use crate::{
    Context, Guarantees, Type, builtin_type,
    forward::evaluate,
    literal_casts::{Literal, literal_cast, relabel, relabels, uncast},
    literal_type,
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
/// An element naming a column, even inside a subquery, keeps the array, since
/// the column may be an outer query's.
///
/// # Errors
///
/// Returns the context's error when `x` or an element fails to resolve.
pub(crate) fn listed<C: Context>(expression: &mut Expr, context: &mut C) -> Result<(), C::Error> {
    let (left, right, negated) = match expression {
        Expr::AnyOp { left, compare_op: BinaryOperator::Eq, right, .. } => (left, right, false),
        Expr::AllOp { left, compare_op: BinaryOperator::NotEq, right } => (left, right, true),
        _ => return Ok(()),
    };
    let Some((elements, relabelled)) = array(right) else { return Ok(()) };
    let operand = match relabelled {
        None => left.as_ref(),
        Some(target) => {
            match unnest(left) {
                Expr::Cast { expr, data_type, .. } if builtin_type(data_type) == Some(target) => {
                    expr
                }
                _ => return Ok(()),
            }
        }
    };
    if !listable(operand, relabelled, elements, context)? {
        return Ok(());
    }
    let mut elements = mem::take(elements);
    for element in &mut elements {
        if literal_cast(element).or_else(|| relabel(element)).is_some() {
            uncast(element);
        }
    }
    if relabelled.is_some() {
        uncast(left);
    }
    let expr = mem::replace(left, Box::new(Expr::Value(Value::Null.into())));
    *expression = Expr::In { expr, target: InTarget::List(elements), negated, global: false };
    Ok(())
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
/// stored array to that array, through the relabel to `relabelled` if any.
fn listable<C: Context>(
    left: &Expr,
    relabelled: Option<BuiltinType>,
    elements: &[Expr],
    context: &mut C,
) -> Result<bool, C::Error> {
    if elements.len() < 2 || elements.iter().any(names_column) {
        return Ok(false);
    }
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
    let Some(mut common) = resolved(left, context)? else { return Ok(false) };
    if let Some(target) = relabelled
        && !common.builtin().is_some_and(|source| relabels(source, target))
    {
        return Ok(false);
    }
    // PostgreSQL keeps the first of two string types that convert to each
    // other, which `common_type` answers as `text`.
    if common.scalar(context).is_text() && common != stored {
        return Ok(false);
    }
    for bare in &listed {
        let Some((Some(joined), _)) = common_type(&common, bare, context) else {
            return Ok(false);
        };
        common = joined;
    }
    Ok(common == stored)
}

/// The type `expression` resolves to, without its modifier.
fn resolved<C: Context>(
    expression: &Expr,
    context: &mut C,
) -> Result<Option<Type<C::Type>>, C::Error> {
    let evaluation = evaluate(expression, &PostgreSqlDialect {}, context, &Guarantees::new())?;
    Ok(evaluation.ty().map(|ty| {
        match ty {
            Type::Builtin(builtin) => Type::Builtin(builtin.pg_type()),
            Type::Catalog(_) => ty.clone(),
        }
    }))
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
fn is_untyped(expression: &Expr) -> bool {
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
