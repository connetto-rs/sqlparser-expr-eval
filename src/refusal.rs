//! The primary messages PostgreSQL 18 reports for what it refuses while it
//! parses an expression, `None` where a type or a text it names is unknown.

use alloc::{
    borrow::Cow,
    format,
    string::{String, ToString},
};

use sql_values::postgres::{BuiltinType, CastError, Literal, cast_literal};
use sqlparser::ast::{BinaryOperator, CharacterLength, DataType, Expr, Function, UnaryOperator};
use sqlstate::{SqlState, pg};

use crate::{
    Context, Evaluation, Type,
    scalar::{self, ScalarType},
};

/// The type of an operand as PostgreSQL names it, `unknown` for an untyped
/// literal or `NULL`.
pub(crate) fn operand_name<'c, C: Context>(
    operand: &Evaluation<C::Type>,
    context: &'c C,
) -> Option<Cow<'c, str>> {
    if operand.is_untyped() {
        return Some(Cow::Borrowed(BuiltinType::Unknown.diagnostic_name()));
    }
    type_name(operand.ty()?, context)
}

/// `ty` as PostgreSQL's `format_type` names it without a modifier.
pub(crate) fn type_name<'c, C: Context>(
    ty: &Type<C::Type>,
    context: &'c C,
) -> Option<Cow<'c, str>> {
    match ty {
        Type::Builtin(builtin) => Some(Cow::Borrowed(builtin.diagnostic_name())),
        Type::Catalog(handle) => context.type_name(handle),
    }
}

/// The refusal of the operator `op` for operands of the types named `left`
/// and `right`, reported with `sqlstate`.
pub(crate) fn binary_operator(
    sqlstate: SqlState,
    left: Option<Cow<'_, str>>,
    op: &str,
    right: Option<Cow<'_, str>>,
) -> Option<String> {
    Some(format!("operator {}: {} {op} {}", resolution(sqlstate)?, left?, right?))
}

/// `left op right` PostgreSQL refuses with `sqlstate`, naming the types of
/// the operands.
pub(crate) fn operator<C: Context>(
    sqlstate: SqlState,
    left: &Evaluation<C::Type>,
    op: &BinaryOperator,
    right: &Evaluation<C::Type>,
    context: &C,
) -> Evaluation<C::Type> {
    let message = operator_name(op).and_then(|op| {
        binary_operator(sqlstate, operand_name(left, context), &op, operand_name(right, context))
    });
    Evaluation::refused(None, sqlstate, message)
}

/// The refusal of the prefix operator `op` for an operand of the type named
/// `operand`, reported with `sqlstate`.
pub(crate) fn prefix_operator(
    sqlstate: SqlState,
    op: UnaryOperator,
    operand: Option<Cow<'_, str>>,
) -> Option<String> {
    Some(format!("operator {}: {op} {}", resolution(sqlstate)?, operand?))
}

/// What PostgreSQL says of a name it finds no candidate for, or several
/// equally good ones.
fn resolution(sqlstate: SqlState) -> Option<&'static str> {
    if sqlstate == pg::UNDEFINED_FUNCTION {
        Some("does not exist")
    } else if sqlstate == pg::AMBIGUOUS_FUNCTION {
        Some("is not unique")
    } else {
        None
    }
}

/// The operands of an operator or a call the catalog refuses, in the order
/// its message names their types.
pub(crate) enum Refused<'e> {
    /// A binary operator under the name PostgreSQL resolves it by.
    Binary(&'e Expr, Cow<'static, str>, &'e Expr),
    /// A prefix operator.
    Prefix(UnaryOperator, &'e Expr),
}

impl<'e> Refused<'e> {
    /// The operator `expression` applies, `None` for one resolved in
    /// several steps.
    pub(crate) fn of(expression: &'e Expr) -> Option<Self> {
        let pattern = |expr, negated, operator: &'static str, negation: &'static str, pattern| {
            Some(Self::Binary(
                expr,
                Cow::Borrowed(if negated { negation } else { operator }),
                pattern,
            ))
        };
        match expression {
            Expr::BinaryOp { op: BinaryOperator::And | BinaryOperator::Or, .. } => None,
            Expr::BinaryOp { left, op, right } => {
                Some(Self::Binary(left, Cow::Owned(operator_name(op)?), right))
            }
            Expr::IsDistinctFrom(left, right) | Expr::IsNotDistinctFrom(left, right) => {
                Some(Self::Binary(left, Cow::Borrowed("="), right))
            }
            Expr::Like {
                kind: sqlparser::ast::LikeKind::Like,
                negated,
                expr,
                pattern: matched,
                escape_char: None,
                ..
            } => pattern(expr, *negated, "~~", "!~~", matched),
            Expr::ILike { negated, expr, pattern: matched, escape_char: None, .. } => {
                pattern(expr, *negated, "~~*", "!~~*", matched)
            }
            Expr::UnaryOp { op, expr } if *op != UnaryOperator::Not => {
                Some(Self::Prefix(*op, expr))
            }
            Expr::Function(function) => nullif(function),
            _ => None,
        }
    }
}

fn nullif(function: &Function) -> Option<Refused<'_>> {
    if crate::support::simple_name(&function.name).as_deref() != Some("nullif") {
        return None;
    }
    let [left, right] = crate::syntax::plain_arguments(function)? else { return None };
    Some(Refused::Binary(
        crate::syntax::argument_expression(left)?,
        Cow::Borrowed("="),
        crate::syntax::argument_expression(right)?,
    ))
}

/// The operator as PostgreSQL's catalog names it.
pub(crate) fn operator_name(op: &BinaryOperator) -> Option<String> {
    match op {
        // The schema of a qualified operator belongs to its name.
        BinaryOperator::PGCustomBinaryOperator(_) => None,
        BinaryOperator::Custom(name) => Some(name.clone()),
        _ => {
            let name = op.to_string();
            (!name.contains(|character: char| character.is_ascii_alphanumeric())).then_some(name)
        }
    }
}

/// The refusal of a cast from a type to another PostgreSQL has none for.
pub(crate) fn missing_cast<C: Context>(
    from: Option<&Type<C::Type>>,
    to: Option<&Type<C::Type>>,
    context: &C,
) -> Option<String> {
    Some(format!("cannot cast type {} to {}", type_name(from?, context)?, type_name(to?, context)?))
}

/// The refusal of a value of `ty` where `construct` takes a condition.
pub(crate) fn condition<C: Context>(
    construct: &str,
    ty: Option<&Type<C::Type>>,
    context: &C,
) -> Option<String> {
    Some(format!(
        "argument of {construct} must be type boolean, not type {}",
        type_name(ty?, context)?
    ))
}

/// The refusal of `inputs`, in the order PostgreSQL's
/// `select_common_type` reads them, that `construct` joins into no common
/// type, reported with `sqlstate`.
pub(crate) fn common_type<'i, C: Context>(
    construct: &str,
    inputs: impl IntoIterator<Item = &'i Evaluation<C::Type>>,
    sqlstate: SqlState,
    context: &C,
) -> Option<String>
where
    C::Type: 'i,
{
    let mut inputs = inputs.into_iter().filter(|input| !input.is_untyped());
    let mut common = base(inputs.next()?.ty()?, context);
    if sqlstate == pg::DATATYPE_MISMATCH {
        for input in inputs {
            let ty = base(input.ty()?, context);
            if ty == common {
                continue;
            }
            let category = |ty: &Type<C::Type>| ty.scalar(context).type_category();
            if category(&common)? != category(&ty)? {
                return Some(format!(
                    "{construct} types {} and {} cannot be matched",
                    type_name(&common, context)?,
                    type_name(&ty, context)?
                ));
            }
            let joined = crate::postgres::common_type(&common, &ty, context)?.0?;
            let joined = base(&joined, context);
            // The type PostgreSQL has chosen so far is always an input's.
            if joined == ty {
                common = joined;
            } else if joined != common {
                return None;
            }
        }
        return None;
    }
    let mut unjoined = None;
    for input in inputs {
        let written = input.ty()?;
        let ty = base(written, context);
        if ty == common {
            continue;
        }
        // A third type may change the common type of the first two.
        if unjoined.as_ref().is_some_and(|(_, other)| *other != ty) {
            return None;
        }
        unjoined.get_or_insert((written, ty));
    }
    let construct = if construct == "CASE" { "CASE/WHEN" } else { construct };
    Some(format!(
        "{construct} could not convert type {} to {}",
        type_name(unjoined?.0, context)?,
        type_name(&common, context)?
    ))
}

/// The type `ty` reads as in a common type, a domain's base type and a type
/// without its modifier.
fn base<C: Context>(ty: &Type<C::Type>, context: &C) -> Type<C::Type> {
    let base = ty.base(context);
    match base.builtin() {
        Some(builtin) => Type::Builtin(builtin.pg_type()),
        None => base.into_owned(),
    }
}

/// The refusal of the modifier `data_type` states.
pub(crate) fn modifier(data_type: &DataType) -> Option<String> {
    use sqlparser::ast::ExactNumberInfo::{None as Unstated, Precision, PrecisionAndScale};
    // A modifier past `integer` is refused before the type checks it.
    let modelled = |value: i64| i32::try_from(value).ok();
    match data_type {
        DataType::Array(definition) => modifier(scalar::array_element(definition)?),
        DataType::Varchar(length)
        | DataType::CharacterVarying(length)
        | DataType::CharVarying(length) => {
            let Some(CharacterLength::IntegerLength { length, .. }) = length else { return None };
            let length = modelled(i64::try_from(*length).ok()?)?;
            Some(String::from(if length < 1 {
                "length for type varchar must be at least 1"
            } else {
                "length for type varchar cannot exceed 10485760"
            }))
        }
        DataType::Numeric(info) | DataType::Decimal(info) | DataType::Dec(info) => {
            let (precision, scale) = match info {
                Unstated => return None,
                Precision(precision) => (*precision, 0),
                PrecisionAndScale(precision, scale) => (*precision, *scale),
            };
            let precision = modelled(i64::try_from(precision).ok()?)?;
            let scale = modelled(scale)?;
            Some(if (1..=1000).contains(&precision) {
                format!("NUMERIC scale {scale} must be between -1000 and 1000")
            } else {
                format!("NUMERIC precision {precision} must be between 1 and 1000")
            })
        }
        _ => None,
    }
}

/// The refusal of the one text an untyped literal holds by the input
/// function of `target`, `None` for a literal that may hold another.
pub(crate) fn literal_input<C: Context>(
    literal: &Evaluation<C::Type>,
    target: Option<&Type<C::Type>>,
    context: &C,
) -> Option<String> {
    text_input(literal.constant()?.as_text()?, target?, context)
}

/// The refusal of `text` by the input function of `target`.
pub(crate) fn text_input<C: Context>(
    text: &str,
    target: &Type<C::Type>,
    context: &C,
) -> Option<String> {
    let target = &target.base(context);
    if target.scalar(context) == ScalarType::Enum {
        let name = type_name(target, context)?;
        return Some(format!("invalid input value for enum {name}: \"{text}\""));
    }
    if let Some(element) = target.element(context) {
        let element = scalar::cast_target(Some(&element), context)?;
        return array_input(text, element);
    }
    builtin_input(text, target.builtin()?)
}

/// The refusal of `text` by the input function of an array of `element`,
/// which names the text of the element it cannot read.
fn array_input(text: &str, element: BuiltinType) -> Option<String> {
    let error = sql_values::postgres::PgArray::parse(text, element).err()?;
    if error == CastError::MalformedArrayLiteral {
        return Some(format!("malformed array literal: \"{text}\""));
    }
    let elements = text.trim().strip_prefix('{')?.strip_suffix('}')?;
    if elements.contains(['{', '}', '"', '\\']) {
        return None;
    }
    elements
        .split(',')
        .map(str::trim)
        .filter(|element| !element.eq_ignore_ascii_case("null"))
        .find(|text| cast_literal(Literal::Quoted(text), element).is_err())
        .and_then(|text| builtin_input(text, element))
}

fn builtin_input(text: &str, target: BuiltinType) -> Option<String> {
    use BuiltinType as B;
    let error = cast_literal(Literal::Quoted(text), target).err()?;
    match error {
        CastError::InvalidInputSyntax(B::Bit(_) | B::Varbit(_) | B::Json) => None,
        CastError::Jsonb(error) => {
            (error.sqlstate() == pg::INVALID_TEXT_REPRESENTATION)
                .then(|| String::from("invalid input syntax for type json"))
        }
        CastError::ValueOutOfRange(real @ (B::Real | B::DoublePrecision)) => {
            Some(format!("\"{text}\" is out of range for type {}", real.diagnostic_name()))
        }
        CastError::ValueOutOfRange(integer) => {
            Some(format!("value \"{text}\" is out of range for type {}", integer.diagnostic_name()))
        }
        CastError::InvalidInputSyntax(_)
        | CastError::DateTimeFieldOutOfRange
        | CastError::DateOutOfRange
        | CastError::TimestampOutOfRange
        | CastError::TimeZoneDisplacementOutOfRange
        | CastError::IntervalFieldValueOutOfRange => Some(format!("{error}: \"{text}\"")),
        CastError::NumericFormatOverflow | CastError::IntervalOutOfRange => Some(error.to_string()),
        _ => None,
    }
}
