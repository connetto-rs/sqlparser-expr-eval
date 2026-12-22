//! Literals, typed string literals, and the casts and collations applied
//! to an expression, forward.

use alloc::string::String;

use sql_values::postgres::{BuiltinType, IntervalTypmod, PgBpchar, PgValue};
use sqlparser::ast::{CastKind, DataType, Expr, ObjectName, TypedString, Value, ValueWithSpan};
use sqlstate::pg;

use super::{
    super::{
        context::Context,
        domain::Evaluation,
        scalar::{self, Cast, Collation, TextRules, Type},
    },
    State, forward,
};
use crate::{CastResolution, Raises, raises::Parsing};

/// The forward evaluation of a literal, typed the way PostgreSQL types it.
pub(super) fn value<H: Clone + Ord + core::fmt::Debug>(value: &ValueWithSpan) -> Evaluation<H> {
    if let Value::Number(number, _) = &value.value {
        return match scalar::number_literal(number, false) {
            Some((datum, ty)) => {
                Evaluation::known(datum, Type::Builtin(ty))
                    .with_numeric_scale(crate::postgres::literal_numeric_scale(number))
            }
            None => Evaluation::unknown(None),
        };
    }
    let Some(ty) = crate::literal_type(&value.value).map(Type::Builtin) else {
        return Evaluation::unknown(None);
    };
    match &value.value {
        Value::Null => Evaluation::null(ty),
        Value::Boolean(value) => Evaluation::known(PgValue::Boolean(*value), ty),
        Value::SingleQuotedString(text) | Value::EscapedStringLiteral(text) => {
            Evaluation::known(PgValue::Text(text.clone()), ty)
        }
        Value::NationalStringLiteral(text) => {
            Evaluation::known(PgValue::Bpchar(PgBpchar::new(text.clone())), ty)
        }
        Value::DollarQuotedString(dollar) => {
            Evaluation::known(PgValue::Text(dollar.value.clone()), ty)
        }
        _ => Evaluation::unknown(ty),
    }
}

pub(super) fn interval<H: Clone + Ord + core::fmt::Debug>(
    interval: &sqlparser::ast::Interval,
) -> Evaluation<H> {
    let Some(BuiltinType::Interval(modifier)) = crate::data_type::interval_literal_type(interval)
    else {
        return Evaluation::raising(None, None);
    };
    let ty = Type::Builtin(BuiltinType::Interval(modifier));
    let Expr::Value(value) = interval.value.as_ref() else {
        return Evaluation::unknown(ty);
    };
    let text = match &value.value {
        Value::SingleQuotedString(text) | Value::EscapedStringLiteral(text) => text,
        Value::DollarQuotedString(value) => &value.value,
        _ => return Evaluation::unknown(ty),
    };
    match sql_values::postgres::parse_interval_typmod(text, modifier) {
        Ok(value) => Evaluation::known(PgValue::Interval(value), ty),
        Err(error) => Evaluation::raising(ty, Some(error.sqlstate())),
    }
}

/// The forward evaluation of a typed string literal, such as `DATE
/// '2024-01-01'`, which PostgreSQL reads with the type's input function.
pub(super) fn typed_string<C: Context>(
    context: &mut C,
    typed: &TypedString,
) -> Evaluation<C::Type> {
    let ty = context.data_type(&typed.data_type);
    let Value::SingleQuotedString(text) = &typed.value.value else {
        return Evaluation::unknown(ty);
    };
    match input(text, ty.as_ref(), context) {
        Cast::Folded(datum) => {
            let evaluation = Evaluation::known(datum, ty);
            if evaluation.scalar(context) == crate::ScalarType::Numeric
                && evaluation.ty().and_then(Type::builtin) == Some(BuiltinType::Numeric(None))
            {
                evaluation.with_numeric_scale(crate::postgres::literal_numeric_scale(text))
            } else {
                evaluation
            }
        }
        Cast::Raises(sqlstate) => Evaluation::raising(ty, Some(sqlstate)),
        Cast::Null | Cast::Unknown => Evaluation::unknown(ty),
        Cast::Accepted => Evaluation::unknown(ty).with_null(false).with_raises(Raises::Never),
    }
}

/// `text` read by the input function of `ty`.
fn input<C: Context>(text: &str, ty: Option<&Type<C::Type>>, context: &C) -> Cast {
    let unknown = Type::Builtin(BuiltinType::Unknown);
    scalar::cast(&PgValue::Text(text.into()), Some(&unknown), ty, context)
}

/// What PostgreSQL raises while it parses a typed literal, which reads the
/// text without the type's modifier and checks the modifier as it runs.
fn parse_refusal<C: Context>(
    context: &C,
    typed: &TypedString,
) -> Option<(sqlstate::SqlState, Option<String>)> {
    if crate::postgres::refuses_modifier(&typed.data_type) {
        return Some((pg::INVALID_PARAMETER_VALUE, crate::refusal::modifier(&typed.data_type)));
    }
    let Value::SingleQuotedString(text) = &typed.value.value else { return None };
    let ty = context.data_type(&typed.data_type);
    let ty = ty.as_ref().map(|ty| super::fold::literal_input_type(ty, context));
    match input(text, ty.as_deref(), context) {
        Cast::Raises(sqlstate) => {
            let message = ty.and_then(|ty| crate::refusal::text_input(text, &ty, context));
            Some((sqlstate, message))
        }
        Cast::Folded(_) | Cast::Null | Cast::Unknown | Cast::Accepted => None,
    }
}

#[inline(never)]
pub(super) fn typed_literal<C: Context>(
    state: &mut State<'_, C>,
    typed: &TypedString,
) -> Result<Evaluation<C::Type>, C::Error> {
    if state.dialect.resolves_operators_while_parsing()
        && let Some((sqlstate, message)) = parse_refusal(state.context, typed)
    {
        let refused =
            Evaluation::refused(state.context.data_type(&typed.data_type), sqlstate, message);
        state.parse(refused.parsing().clone());
        return Ok(refused);
    }
    let converted = typed_string(state.context, typed);
    checked(state.context, &typed.data_type, converted)
}

/// The forward evaluation of an `INTERVAL` literal.
pub(super) fn interval_literal<C: Context>(
    state: &mut State<'_, C>,
    literal: &sqlparser::ast::Interval,
) -> Evaluation<C::Type> {
    let evaluation = interval(literal);
    // The input function reads an interval literal while PostgreSQL parses it.
    if evaluation.always_raises() && state.dialect.resolves_operators_while_parsing() {
        let message = match (&*literal.value, &literal.leading_field) {
            (Expr::Value(ValueWithSpan { value: Value::SingleQuotedString(text), .. }), None) => {
                let interval = BuiltinType::Interval(IntervalTypmod::UNMODIFIED);
                crate::refusal::text_input(text, &Type::Builtin(interval), state.context)
            }
            _ => None,
        };
        state.parse(Parsing::refusing(evaluation.raises(), message));
    }
    evaluation
}

/// The forward evaluation of a cast, asking the dialect for its reading of
/// the cast.
#[inline(never)]
pub(super) fn cast<C: Context>(
    state: &mut State<'_, C>,
    occurrence: &Expr,
    kind: &CastKind,
    expr: &Expr,
    data_type: &DataType,
) -> Result<Evaluation<C::Type>, C::Error> {
    if state.context.has_catalog() {
        if let Some(pushed) = super::arrays::pushed_cast(state, occurrence, expr, data_type)? {
            return Ok(pushed);
        }
        let source = forward(state, expr)?;
        record_identity(state, occurrence, expr, &source, data_type);
        if source.always_raises() {
            state.volatility = crate::Volatility::Volatile;
            let ty = state.context.data_type(data_type);
            // PostgreSQL refuses a missing cast before it runs the source.
            let sqlstate = match source.ty() {
                Some(source_type) => {
                    match state.context.explicit_cast(occurrence, source_type)? {
                        CastResolution::Coercion(_) => source.raises().sqlstate(),
                        CastResolution::Missing => {
                            let message = crate::refusal::missing_cast(
                                Some(source_type),
                                ty.as_ref(),
                                state.context,
                            );
                            return Ok(super::arrays::missing(state, ty, message));
                        }
                        CastResolution::Unresolved => None,
                    }
                }
                None => None,
            };
            return Ok(Evaluation::raising(ty, sqlstate));
        }
        let unknown = Type::Builtin(BuiltinType::Unknown);
        let source_type = match source.ty() {
            Some(source_type) => source_type,
            None if source.is_always_null() => &unknown,
            None => {
                state.volatility = crate::Volatility::Volatile;
                return Ok(Evaluation::unknown(state.context.data_type(data_type)));
            }
        };
        return match state.context.explicit_cast(occurrence, source_type)? {
            CastResolution::Coercion(plan) => {
                if state.facts.is_some() {
                    state.volatility =
                        state.volatility.max(crate::coercion_volatility(state.context, &plan)?);
                }
                let collation = state.derived_collation([&source]);
                Ok(state
                    .coerce(source, &plan, true)?
                    .with_derived_collation(collation, state.context))
            }
            CastResolution::Missing => {
                let ty = state.context.data_type(data_type);
                let message = crate::refusal::missing_cast(source.ty(), ty.as_ref(), state.context);
                Ok(super::arrays::missing(state, ty, message))
            }
            CastResolution::Unresolved => {
                state.volatility = crate::Volatility::Volatile;
                Ok(Evaluation::unknown(state.context.data_type(data_type)))
            }
        };
    }
    // PostgreSQL casts each element of a cast `ARRAY[...]` to the element
    // type, which also types an empty one.
    if let (Expr::Array(array), DataType::Array(definition)) =
        (crate::syntax::unnest(expr), data_type)
        && let Some(element) = scalar::array_element(definition)
        && matches!(kind, CastKind::Cast | CastKind::DoubleColon)
    {
        return super::arrays::cast_constructor(state, kind, array, data_type, element);
    }
    let source = forward(state, expr)?;
    record_identity(state, occurrence, expr, &source, data_type);
    cast_evaluation(state, kind, source, data_type)
}

/// Records a written cast that PostgreSQL stores as its operand, because the
/// operand already has the cast's type and type modifier, a domain included.
/// A cast over `ARRAY[...]` is pushed into its elements instead.
fn record_identity<C: Context>(
    state: &mut State<'_, C>,
    occurrence: &Expr,
    operand: &Expr,
    source: &Evaluation<C::Type>,
    data_type: &DataType,
) {
    let Some(facts) = state.facts.as_mut() else { return };
    if !matches!(
        occurrence,
        Expr::Cast { kind: CastKind::Cast | CastKind::DoubleColon, format: None, .. }
    ) || matches!(crate::syntax::unnest(operand), Expr::Array(_))
    {
        return;
    }
    let Some(target) = state.context.data_type(data_type) else { return };
    if source.ty() != Some(&target) {
        return;
    }
    facts.identity_casts.push(super::facts::address(occurrence));
}

/// The dialect's reading of a cast of the already-evaluated `source`, met
/// with the checks of `data_type`. A collatable result keeps the collation
/// of `source`.
pub(super) fn cast_evaluation<C: Context>(
    state: &mut State<'_, C>,
    kind: &CastKind,
    source: Evaluation<C::Type>,
    data_type: &DataType,
) -> Result<Evaluation<C::Type>, C::Error> {
    let collation = state.derived_collation([&source]);
    let converted = conversion(state, kind, source, data_type);
    Ok(checked(state.context, data_type, converted)?
        .with_derived_collation(collation, state.context))
}

/// The dialect's reading of a cast of `source` to `data_type` before the
/// type's checks.
pub(super) fn conversion<C: Context>(
    state: &mut State<'_, C>,
    kind: &CastKind,
    source: Evaluation<C::Type>,
    data_type: &DataType,
) -> Evaluation<C::Type> {
    let to = state.context.data_type(data_type);
    let evaluation = state.dialect.cast(source, kind, data_type, to, state.context);
    state.parse(evaluation.parsing().clone());
    evaluation
}

/// `converted`, the value a cast or a typed literal of `data_type` converts
/// to, met with what the context says the type's checks make of it.
pub(super) fn checked<C: Context>(
    context: &mut C,
    data_type: &DataType,
    converted: Evaluation<C::Type>,
) -> Result<Evaluation<C::Type>, C::Error> {
    let identity = context.data_type(data_type);
    let Some(Type::Catalog(handle)) = identity.as_ref() else {
        return Ok(converted);
    };
    if !context.cast_checks(handle)? {
        return Ok(converted.with_type(identity));
    }
    let raises = converted.raises();
    let checked = context.checked_cast(handle, converted)?.with_type(identity);
    let raises = raises | checked.raises();
    Ok(checked.with_raises(raises))
}

/// Whether `node` is a cast or a typed literal whose type checks the
/// converted value as the expression runs, which the planner never folds.
/// An array's input function runs its elements' checks as an untyped
/// literal is parsed, so a cast of one to an array checks nothing later.
pub(super) fn checks_at_run_time<C: Context>(
    context: &mut C,
    node: &Expr,
) -> Result<bool, C::Error> {
    let (data_type, untyped) = match node {
        Expr::Cast { expr, data_type, .. } => {
            let untyped = match crate::syntax::unnest(expr) {
                Expr::Value(literal) => value::<C::Type>(literal).is_untyped(),
                _ => false,
            };
            (data_type, untyped)
        }
        Expr::TypedString(typed) => (&typed.data_type, true),
        _ => return Ok(false),
    };
    if untyped && matches!(data_type, DataType::Array(_)) {
        return Ok(false);
    }
    let mut data_type = data_type;
    while let DataType::Array(definition) = data_type {
        let Some(element) = scalar::array_element(definition) else {
            return Ok(false);
        };
        data_type = element;
    }
    match context.data_type(data_type) {
        Some(Type::Catalog(handle)) => context.cast_checks(&handle),
        _ => Ok(false),
    }
}

/// The forward evaluation of `expr COLLATE collation`, the operand's values
/// under the collation the context names, marked explicit. An untyped
/// literal or `NULL` reads as text, and an operand of another type than
/// text may raise, as an engine may refuse to collate it. A collation the
/// context cannot identify may name none, which PostgreSQL refuses while it
/// parses the expression.
pub(super) fn collate<C: Context>(
    state: &mut State<'_, C>,
    expr: &Expr,
    collation: &ObjectName,
) -> Result<Evaluation<C::Type>, C::Error> {
    let operand = forward(state, expr)?;
    let rules = TextRules { explicit: true, ..state.context.collation(collation)? };
    if rules.collation == Collation::Unknown {
        state.parse(Parsing::may(Raises::Only(pg::UNDEFINED_OBJECT)));
    }
    if operand.is_untyped() {
        return Ok(operand.with_type(Type::Builtin(BuiltinType::Text)).with_collation(rules));
    }
    Ok(if operand.collatable(state.context) {
        operand.with_collation(rules)
    } else {
        operand.with_raises(Raises::Any).with_parsing(Parsing::unmodelled())
    })
}

#[cfg(test)]
mod tests {
    use sql_values::postgres::{IntegerType, PgFloat4, PgValue};
    use sqlparser::{
        ast::{DataType, TimezoneInfo, TypedString, Value, ValueWithSpan},
        tokenizer::Span,
    };

    use crate::{scalar::ScalarType, test_context::ColumnContext};

    fn vspan(value: Value) -> ValueWithSpan {
        ValueWithSpan { value, span: Span::empty() }
    }

    fn typed(data_type: DataType, value: Value) -> TypedString {
        TypedString { data_type, value: vspan(value), uses_odbc_syntax: false }
    }

    fn ctx() -> ColumnContext {
        ColumnContext::new()
    }

    #[test]
    fn bit_literals_have_postgres_bit_type() {
        use sql_values::postgres::BuiltinType;
        use sqlparser::{dialect::PostgreSqlDialect, parser::Parser};

        let dialect = PostgreSqlDialect {};
        for text in ["X'1F'", "B'101'"] {
            let expression =
                Parser::new(&dialect).try_with_sql(text).unwrap().parse_expr().unwrap();
            let evaluation =
                crate::evaluate(&expression, &dialect, &mut ctx(), &crate::Guarantees::new())
                    .unwrap();
            assert_eq!(
                evaluation.ty(),
                Some(&crate::Type::Builtin(BuiltinType::Bit(None))),
                "{text}"
            );
        }
    }

    #[test]
    fn interval_input_rejects_bad_modifiers_and_keeps_nontext_unknown() {
        use sqlparser::{dialect::PostgreSqlDialect, parser::Parser};
        let dialect = PostgreSqlDialect {};
        let mut interval = sqlparser::ast::Interval {
            value: Box::new(sqlparser::ast::Expr::Value(vspan(Value::SingleQuotedString(
                "1".into(),
            )))),
            leading_field: Some(sqlparser::ast::DateTimeField::Second),
            leading_precision: None,
            last_field: None,
            fractional_seconds_precision: Some(7),
        };
        assert!(super::interval::<core::convert::Infallible>(&interval).always_raises());
        interval.fractional_seconds_precision = None;
        *interval.value = sqlparser::ast::Expr::Value(vspan(Value::Boolean(true)));
        assert!(super::interval::<core::convert::Infallible>(&interval).constant().is_none());
        let expression = Parser::new(&dialect)
            .try_with_sql("INTERVAL $$1 second$$")
            .unwrap()
            .parse_expr()
            .unwrap();
        let result =
            crate::evaluate(&expression, &dialect, &mut ctx(), &crate::Guarantees::new()).unwrap();
        assert_eq!(result.constant().map(ToString::to_string), Some("00:00:01".into()));
        let expression = sqlparser::ast::Expr::Cast {
            kind: sqlparser::ast::CastKind::Cast,
            expr: Box::new(sqlparser::ast::Expr::Identifier(sqlparser::ast::Ident::new("value"))),
            data_type: DataType::Array(sqlparser::ast::ArrayElemTypeDef::None),
            format: None,
        };
        assert!(!super::checks_at_run_time(&mut ctx(), &expression).unwrap());
    }
    #[test]
    fn interval_literals_apply_input_fields_and_precision() {
        use sql_values::postgres::{BuiltinType, IntervalFields, IntervalTypmod};
        use sqlparser::{dialect::PostgreSqlDialect, parser::Parser};
        let dialect = PostgreSqlDialect {};
        for (text, expected, fields, precision) in [
            ("INTERVAL '1' HOUR", "01:00:00", Some(IntervalFields::Hour), None),
            ("INTERVAL '1.23456' SECOND(3)", "00:00:01.235", Some(IntervalFields::Second), Some(3)),
            ("INTERVAL '1 day'", "1 day", None, None),
            (
                "INTERVAL '1:30.5' MINUTE TO SECOND(0)",
                "00:01:31",
                Some(IntervalFields::MinuteToSecond),
                Some(0),
            ),
            ("INTERVAL '3 4' HOUR", "3 days 04:00:00", Some(IntervalFields::Hour), None),
            ("INTERVAL '1.5' YEAR", "1 year", Some(IntervalFields::Year), None),
            (
                "INTERVAL '1 year 2 mons 3 days 04:05:06.789' DAY TO MINUTE",
                "1 year 2 mons 3 days 04:05:00",
                Some(IntervalFields::DayToMinute),
                None,
            ),
        ] {
            let expression = Parser::new(&dialect)
                .try_with_sql(text)
                .expect("SQL")
                .parse_expr()
                .expect("expression");
            let evaluation =
                crate::evaluate(&expression, &dialect, &mut ctx(), &crate::Guarantees::new())
                    .expect("infallible");
            assert_eq!(
                evaluation.constant().map(ToString::to_string),
                Some(expected.into()),
                "{text}"
            );
            assert_eq!(
                evaluation.ty(),
                Some(&crate::Type::Builtin(BuiltinType::Interval(
                    IntervalTypmod::new(fields, precision).expect("modifier")
                )))
            );
            assert!(!evaluation.may_raise(), "{text}");
        }
        let expression = Parser::new(&dialect)
            .try_with_sql("INTERVAL 'invalid' HOUR")
            .expect("SQL")
            .parse_expr()
            .expect("expression");
        assert!(
            crate::evaluate(&expression, &dialect, &mut ctx(), &crate::Guarantees::new())
                .expect("infallible")
                .always_raises()
        );
    }

    /// A number PostgreSQL cannot type is unknown, not a value.
    #[test]
    fn an_untypeable_number_stays_unknown() {
        let evaluation = super::value::<core::convert::Infallible>(&vspan(Value::Number(
            "0x".to_string(),
            false,
        )));
        assert_eq!(evaluation.scalar(&ctx()), ScalarType::Unknown);
        assert!(evaluation.may_raise());
    }

    /// A dollar-quoted string is an untyped literal of its body.
    #[test]
    fn a_dollar_quoted_string_is_an_untyped_literal() {
        let evaluation =
            super::value::<core::convert::Infallible>(&vspan(Value::DollarQuotedString(
                sqlparser::ast::DollarQuotedString { value: "hello".to_string(), tag: None },
            )));
        assert_eq!(evaluation.constant(), Some(&PgValue::Text("hello".to_string())));
        assert_eq!(evaluation.scalar(&ctx()), ScalarType::UnknownLiteral);
    }

    /// A placeholder is unknown to the evaluator.
    #[test]
    fn a_placeholder_is_unknown() {
        let evaluation =
            super::value::<core::convert::Infallible>(&vspan(Value::Placeholder("?".to_string())));
        assert_eq!(evaluation.scalar(&ctx()), ScalarType::Unknown);
        assert!(evaluation.may_raise());
    }

    /// A valid `DATE` literal folds to its date; an invalid one raises.
    #[test]
    fn a_typed_date_folds_and_an_invalid_one_raises() {
        let good = super::typed_string(
            &mut ctx(),
            &typed(DataType::Date, Value::SingleQuotedString("2024-01-01".to_string())),
        );
        assert_eq!(good.scalar(&ctx()), ScalarType::Date);
        assert!(!good.may_raise());
        assert!(matches!(good.constant(), Some(PgValue::Date(_))));

        let bad = super::typed_string(
            &mut ctx(),
            &typed(DataType::Date, Value::SingleQuotedString("2024-13-40".to_string())),
        );
        assert_eq!(bad.scalar(&ctx()), ScalarType::Date);
        assert!(bad.always_raises());
    }

    /// A valid `TIMESTAMP` literal folds; an invalid one raises.
    #[test]
    fn a_typed_timestamp_folds_and_an_invalid_one_raises() {
        let good = super::typed_string(
            &mut ctx(),
            &typed(
                DataType::Timestamp(None, TimezoneInfo::None),
                Value::SingleQuotedString("2024-01-01 01:02:03".to_string()),
            ),
        );
        assert_eq!(good.scalar(&ctx()), ScalarType::Timestamp);
        assert!(!good.may_raise());
        assert!(matches!(good.constant(), Some(PgValue::Timestamp(_))));

        let bad = super::typed_string(
            &mut ctx(),
            &typed(
                DataType::Timestamp(None, TimezoneInfo::None),
                Value::SingleQuotedString("2024-01-01 25:00:00".to_string()),
            ),
        );
        assert_eq!(bad.scalar(&ctx()), ScalarType::Timestamp);
        assert!(bad.always_raises());
    }

    /// A typed literal reads through the type's input function.
    #[test]
    fn a_typed_literal_reads_through_the_input_function() {
        let integer = super::typed_string(
            &mut ctx(),
            &typed(DataType::Int(None), Value::SingleQuotedString(" 5 ".to_string())),
        );
        assert_eq!(integer.scalar(&ctx()), ScalarType::Integer(IntegerType::Integer));
        assert_eq!(integer.constant(), Some(&PgValue::Integer(5)));
        let float = super::typed_string(
            &mut ctx(),
            &typed(DataType::Real, Value::SingleQuotedString("1.5".to_string())),
        );
        assert_eq!(float.scalar(&ctx()), ScalarType::Float);
        assert_eq!(float.constant(), Some(&PgValue::Float4(PgFloat4::from(1.5))));
    }

    /// A typed literal that is not a string is left unknown.
    #[test]
    fn a_non_string_typed_literal_is_unknown() {
        let evaluation = super::typed_string(
            &mut ctx(),
            &typed(DataType::Date, Value::Number("5".to_string(), false)),
        );
        assert_eq!(evaluation.scalar(&ctx()), ScalarType::Date);
        assert!(evaluation.may_raise());
    }
}
