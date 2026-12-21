//! A literal `IN` list PostgreSQL stored as `= ANY (ARRAY[...])`, written
//! back as the list.

use alloc::boxed::Box;
use core::mem;

use sql_values::postgres::BuiltinType;
use sqlparser::{
    ast::{BinaryOperator, Expr, InTarget, Value},
    dialect::PostgreSqlDialect,
};

use crate::{
    Context, Guarantees, Type,
    forward::evaluate,
    literal_casts::{Literal, literal_cast, uncast},
    postgres::common_type,
    scalar::number_literal,
    syntax::{signed_number, unnest},
};

/// Writes `expression`, a stored `x = ANY (ARRAY[e1, e2, ...])`, as
/// `x IN (e1, e2, ...)` with each element's literal cast dropped, where
/// PostgreSQL parses that list to the stored array.
///
/// PostgreSQL reads a list of two literals or more as an array of the common
/// type of `x` and the bare literals, a string literal taking no part in it.
/// The list is written only when every element is a literal, bare or cast,
/// and the stored array's type is that common type. So `r = ANY
/// (ARRAY[(0.5)::double precision, ...])` over a `real` stays, since the list
/// would compare `real` values.
///
/// # Errors
///
/// Returns the context's error when `x` fails to resolve.
pub(crate) fn listed<C: Context>(expression: &mut Expr, context: &mut C) -> Result<(), C::Error> {
    let Expr::AnyOp { left, compare_op: BinaryOperator::Eq, right, .. } = expression else {
        return Ok(());
    };
    let Expr::Array(array) = right.as_mut() else { return Ok(()) };
    if !listable(left, &array.elem, context)? {
        return Ok(());
    }
    let mut list = mem::take(&mut array.elem);
    for element in &mut list {
        if literal_cast(element).is_some() {
            uncast(element);
        }
    }
    let left = mem::replace(left, Box::new(Expr::Value(Value::Null.into())));
    *expression =
        Expr::In { expr: left, target: InTarget::List(list), negated: false, global: false };
    Ok(())
}

/// Whether PostgreSQL reads the `IN` list of `left` and the literal
/// `elements` of a stored array to that array.
fn listable<C: Context>(left: &Expr, elements: &[Expr], context: &mut C) -> Result<bool, C::Error> {
    let [first, _, ..] = elements else { return Ok(false) };
    let Some((stored, _)) = element(first) else { return Ok(false) };
    if !elements.iter().all(|other| element(other).is_some_and(|(ty, _)| ty == stored)) {
        return Ok(false);
    }
    let left = evaluate(left, &PostgreSqlDialect {}, context, &Guarantees::new())?;
    let Some(mut common) = left.ty().cloned() else { return Ok(false) };
    for (_, bare) in elements.iter().filter_map(element) {
        let Some(bare) = bare else { continue };
        let Some((Some(joined), _)) = common_type(&common, &Type::Builtin(bare), context) else {
            return Ok(false);
        };
        common = joined;
    }
    Ok(common.builtin().map(BuiltinType::pg_type) == Some(stored))
}

/// The type of the stored array element `expression` and the type its bare
/// literal resolves to alone, `None` for a string literal.
fn element(expression: &Expr) -> Option<(BuiltinType, Option<BuiltinType>)> {
    if let Some((literal, target)) = literal_cast(expression) {
        return Some(match literal {
            Literal::Number(own) => (target, Some(own)),
            Literal::Text | Literal::Relabel => (target, None),
        });
    }
    let (digits, negated) = signed_number(unnest(expression), false)?;
    let own = number_literal(digits, negated)?.1;
    Some((own, Some(own)))
}
