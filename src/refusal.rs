//! The primary messages PostgreSQL 18 reports for what it refuses while it
//! parses an expression and for the casts that raise, `None` where a type or a
//! text it names is unknown.

use alloc::{
    borrow::Cow,
    format,
    string::{String, ToString},
};

use sql_values::postgres::{
    BuiltinType, CastError, ExtractError, IntervalError, Literal, PgArray, PgValue, cast_literal,
};
use sqlparser::ast::{BinaryOperator, DataType, Expr, Function, UnaryOperator};
use sqlstate::{SqlState, pg};

use crate::{
    Context, Evaluation, Type,
    postgres::{numeric_modifier, varchar_limit},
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

/// The element type of `array`, the right operand of `ANY` or `ALL`, as
/// PostgreSQL names it, `unknown` for an untyped literal or `NULL`.
pub(crate) fn element_name<'c, C: Context>(
    array: &Evaluation<C::Type>,
    context: &'c C,
) -> Option<Cow<'c, str>> {
    if array.is_untyped() {
        return operand_name(array, context);
    }
    type_name(&array.ty()?.element(context)?, context)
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

/// The refusal, reported with `sqlstate`, of the comparison of the value a
/// `CASE` tests with the condition of an arm. PostgreSQL reads an untyped
/// tested value as `text` first.
pub(crate) fn case_comparison<C: Context>(
    sqlstate: SqlState,
    tested: &Evaluation<C::Type>,
    condition: &Evaluation<C::Type>,
    context: &C,
) -> Option<String> {
    let tested = if tested.is_untyped() {
        Some(Cow::Borrowed(BuiltinType::Text.diagnostic_name()))
    } else {
        operand_name(tested, context)
    };
    binary_operator(sqlstate, tested, "=", operand_name(condition, context))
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
    /// A binary operator between a value and each element of an array.
    Quantified(&'e Expr, Cow<'static, str>, &'e Expr),
    /// A prefix operator.
    Prefix(UnaryOperator, &'e Expr),
}

impl<'e> Refused<'e> {
    /// The operator `expression` applies, `None` for one resolved in
    /// several steps.
    pub(crate) fn of(expression: &'e Expr) -> Option<Self> {
        let pattern = |any, expr, operator: &'static str, pattern| {
            let form = if any { Self::Quantified } else { Self::Binary };
            Some(form(expr, Cow::Borrowed(operator), pattern))
        };
        match expression {
            Expr::BinaryOp { op: BinaryOperator::And | BinaryOperator::Or, .. } => None,
            Expr::BinaryOp { left, op, right } => {
                Some(Self::Binary(left, Cow::Owned(operator_name(op)?), right))
            }
            Expr::IsDistinctFrom(left, right) | Expr::IsNotDistinctFrom(left, right) => {
                Some(Self::Binary(left, Cow::Borrowed("="), right))
            }
            Expr::AnyOp { left, compare_op, right, .. }
            | Expr::AllOp { left, compare_op, right }
                if !matches!(crate::syntax::unnest(right), Expr::Subquery(_)) =>
            {
                Some(Self::Quantified(left, Cow::Owned(operator_name(compare_op)?), right))
            }
            Expr::Like {
                kind: sqlparser::ast::LikeKind::Like,
                negated,
                any,
                expr,
                pattern: matched,
                escape_char: None,
            } => pattern(*any, expr, if *negated { "!~~" } else { "~~" }, matched),
            Expr::ILike { negated, any, expr, pattern: matched, escape_char: None } => {
                pattern(*any, expr, if *negated { "!~~*" } else { "~~*" }, matched)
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
        // Every input joins the ones before it, up to the refused one.
        loop {
            let ty = base(inputs.next()?.ty()?, context);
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
            common = [common, ty].into_iter().find(|input| *input == joined)?;
        }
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
    if let DataType::Array(definition) = data_type {
        return modifier(scalar::array_element(definition)?);
    }
    // A modifier past `integer` is refused before the type checks it.
    if let Some(length) = varchar_limit(data_type) {
        return Some(String::from(if i32::try_from(length).ok()? < 1 {
            "length for type varchar must be at least 1"
        } else {
            "length for type varchar cannot exceed 10485760"
        }));
    }
    let (precision, scale) = numeric_modifier(data_type)?;
    let precision = i32::try_from(precision).ok()?;
    let scale = i32::try_from(scale).ok()?;
    Some(if (1..=1000).contains(&precision) {
        format!("NUMERIC scale {scale} must be between -1000 and 1000")
    } else {
        format!("NUMERIC precision {precision} must be between 1 and 1000")
    })
}

/// PostgreSQL's words for `error`, what casting `datum` of a built-in type
/// raises.
pub(crate) fn cast(error: &CastError, datum: &PgValue) -> Option<String> {
    use BuiltinType as B;
    let quoted = || datum.output().map(|text| format!("\"{text}\""));
    match error {
        CastError::Jsonb(error) if error.sqlstate() == pg::UNTRANSLATABLE_CHARACTER => {
            Some(String::from("unsupported Unicode escape sequence"))
        }
        CastError::Jsonb(_) => Some(String::from("invalid input syntax for type json")),
        CastError::ValueOutOfRange(real @ (B::Real | B::DoublePrecision)) => {
            // PostgreSQL quotes the number without the blanks around it.
            let text = datum.output()?.to_string();
            let number = text.trim_matches([' ', '\t', '\n', '\u{b}', '\u{c}', '\r']);
            Some(format!("\"{number}\" is out of range for type {}", real.diagnostic_name()))
        }
        CastError::ValueOutOfRange(integer) => {
            Some(format!(
                "value {} is out of range for type {}",
                quoted()?,
                integer.diagnostic_name()
            ))
        }
        // PostgreSQL words the errors of a bit string and `json` apart.
        CastError::InvalidInputSyntax(B::Bit(_) | B::Varbit(_) | B::Json)
        // The type of a value may be a domain's or an enum's.
        | CastError::CannotCast { .. }
        | CastError::Unsupported => None,
        CastError::InvalidInputSyntax(_)
        | CastError::DateTimeFieldOutOfRange
        | CastError::DateOutOfRange
        | CastError::TimestampOutOfRange
        | CastError::TimeZoneDisplacementOutOfRange
        | CastError::IntervalFieldValueOutOfRange
        | CastError::MalformedArrayLiteral => Some(format!("{error}: {}", quoted()?)),
        _ => Some(error.to_string()),
    }
}

/// PostgreSQL's words for `error`, what casting `datum` to an array of
/// `element` raises, which name the first element refused.
pub(crate) fn array_cast(
    error: &CastError,
    datum: &PgValue,
    element: BuiltinType,
) -> Option<String> {
    if let PgValue::Array(array) = datum {
        return array
            .elements()
            .iter()
            .flatten()
            .find_map(|value| {
                let error = PgArray::new(vec![Some(value.clone())]).cast(element).err()?;
                Some(cast(&error, value))
            })
            .flatten();
    }
    let text = datum.as_text()?;
    if matches!(
        error,
        CastError::MalformedArrayLiteral
            | CastError::ArrayDimensionsExceeded
            | CastError::UpperBoundLessThanLower
            | CastError::ArrayUpperBoundTooLarge(_)
            | CastError::ArraySizeExceeded
            | CastError::ArrayBoundOutOfRange
    ) {
        return cast(error, datum);
    }
    let elements = text.trim().strip_prefix('{')?.strip_suffix('}')?;
    if elements.contains(['{', '}', '"', '\\']) {
        return None;
    }
    elements
        .split(',')
        .map(str::trim)
        .filter(|text| !text.eq_ignore_ascii_case("null"))
        .find_map(|text| {
            let error = cast_literal(Literal::Quoted(text), element).err()?;
            Some(cast(&error, &PgValue::Text(text.into())))
        })
        .flatten()
}

/// The refusal of `text` where `context` declares no such label of the enum
/// `ty`.
pub(crate) fn enum_label<C: Context>(
    text: &str,
    ty: Option<&Type<C::Type>>,
    context: &C,
) -> Option<String> {
    Some(format!("invalid input value for enum {}: \"{text}\"", type_name(ty?, context)?))
}

/// PostgreSQL's words for `error`, what reading the interval `text` raises.
pub(crate) fn interval(error: IntervalError, text: &str) -> String {
    match error {
        IntervalError::InvalidSyntax | IntervalError::FieldValueOutOfRange => {
            format!("{error}: \"{text}\"")
        }
        IntervalError::OutOfRange | IntervalError::DivisionByZero => error.to_string(),
    }
}

/// PostgreSQL's words for `error`, what an `extract` of the unit written
/// `unit` raises.
pub(crate) fn extract(error: &ExtractError, unit: &str) -> Option<String> {
    // PostgreSQL folds the case of the unit under the locale and cuts it to
    // an identifier's 63 bytes.
    if let ExtractError::UnsupportedField { input_type, .. } = error
        && unit.is_ascii()
        && unit.len() < 64
    {
        let unit = unit.to_ascii_lowercase();
        return Some(format!("unit \"{unit}\" not supported for type {input_type}"));
    }
    None
}

/// PostgreSQL's words for a result past the range of the integer type `ty`.
pub(crate) fn out_of_range(ty: ScalarType) -> Option<String> {
    let ScalarType::Integer(integer) = ty else { return None };
    Some(CastError::OutOfRange(integer.into()).to_string())
}
