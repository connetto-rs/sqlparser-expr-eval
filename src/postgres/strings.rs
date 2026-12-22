//! How PostgreSQL joins and converts the types of its string category.

use sql_values::postgres::BuiltinType;

use crate::{
    Context,
    domain::Evaluation,
    scalar::{ScalarType, Type},
};

/// The string type `ty` is, is a domain over or is an array of.
pub(crate) fn string_type<C: Context>(ty: &Type<C::Type>, context: &C) -> Option<BuiltinType> {
    let element = ty.element(context);
    element.as_ref().unwrap_or(ty).base(context).builtin().filter(|builtin| {
        matches!(
            builtin,
            BuiltinType::Text
                | BuiltinType::Varchar(_)
                | BuiltinType::Bpchar(_)
                | BuiltinType::Name
        )
    })
}

/// The type PostgreSQL's `select_common_type` chooses between the string type
/// `chosen` so far and the `next` one. It leaves `chosen` only for a type that
/// does not convert back implicitly, which `name` alone is, and never leaves
/// `text`, the preferred type of the category.
pub(super) const fn common_string(chosen: BuiltinType, next: BuiltinType) -> BuiltinType {
    match (chosen, next) {
        (BuiltinType::Varchar(_) | BuiltinType::Bpchar(_), BuiltinType::Name) => BuiltinType::Name,
        _ => chosen.pg_type(),
    }
}

/// The type of a construct whose inputs do not all share `ty` and its
/// modifier, the base of a domain without any modifier.
pub(crate) fn unmodified<C: Context>(ty: &Type<C::Type>, context: &C) -> Type<C::Type> {
    match ty.base(context).into_owned() {
        Type::Builtin(builtin) => Type::Builtin(builtin.pg_type()),
        catalog @ Type::Catalog(_) => catalog,
    }
}

/// `evaluation`, of a string type or an array of one, read as the other such
/// type `target`, `None` where either type is another one or both are equal.
pub(crate) fn string_converted<C: Context>(
    evaluation: &Evaluation<C::Type>,
    target: &Type<C::Type>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let source = evaluation.ty().filter(|source| *source != target)?;
    let (from, to) = string_type(source, context).zip(string_type(target, context))?;
    let relabels = from.pg_type() == to.pg_type()
        || matches!(
            (from, to),
            (
                BuiltinType::Text | BuiltinType::Varchar(_) | BuiltinType::Name,
                BuiltinType::Text | BuiltinType::Varchar(_)
            )
        );
    Some(if relabels {
        evaluation.clone().with_type(target.clone())
    } else {
        // No implicit cast between strings raises.
        crate::coercion::convert(context, evaluation.clone(), target, false)
            .with_raises(evaluation.raises())
    })
}

/// The types the `=` of `NULLIF` over two strings reads its operands as,
/// `None` where an operand is no string or both are untyped. The result has
/// the first one. A `varchar` compares as `text` or beside a `char(n)` as one,
/// and an untyped operand as the other one's type.
#[expect(clippy::type_complexity, reason = "the one caller destructures the pair at once")]
pub(super) fn nullif_operands<C: Context>(
    left: &Evaluation<C::Type>,
    right: &Evaluation<C::Type>,
    context: &C,
) -> Option<(Type<C::Type>, Type<C::Type>)> {
    let typed = |operand: &Evaluation<C::Type>, other: &Evaluation<C::Type>| {
        let ty = if operand.is_untyped() { other } else { operand }.ty()?;
        string_type(ty, context).filter(|_| ty.scalar(context) != ScalarType::Array)
    };
    let (text, padded) = (BuiltinType::Text, BuiltinType::Bpchar(None));
    let operands = match (typed(left, right)?, typed(right, left)?) {
        (BuiltinType::Bpchar(_), BuiltinType::Bpchar(_) | BuiltinType::Varchar(_)) => {
            let own = left.ty().and_then(Type::builtin);
            (own.filter(|ty| *ty != BuiltinType::Unknown).unwrap_or(padded), padded)
        }
        (BuiltinType::Varchar(_), BuiltinType::Bpchar(_)) => (padded, padded),
        (BuiltinType::Name, BuiltinType::Name) => (BuiltinType::Name, BuiltinType::Name),
        (BuiltinType::Name, _) => (BuiltinType::Name, text),
        (_, BuiltinType::Name) => (text, BuiltinType::Name),
        _ => (text, text),
    };
    Some((Type::Builtin(operands.0), Type::Builtin(operands.1)))
}
