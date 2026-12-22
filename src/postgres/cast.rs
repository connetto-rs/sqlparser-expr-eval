//! PostgreSQL's reading of a cast of an evaluated expression.

use alloc::collections::BTreeSet;
use core::{fmt::Debug, ops::Bound};

use sql_values::postgres::{
    BuiltinType, CastValue, CharLength, IntegerType, NumericTypmod, PgNumeric, PgValue,
    TimePrecision, cast_value,
};
use sqlparser::ast::{CastKind, CharacterLength, DataType, ExactNumberInfo};
use sqlstate::pg;

use crate::{
    Context, Raises,
    domain::{Evaluation, Unlisted, Values},
    raises::{Errors, Parsing},
    scalar::{self, ScalarType, Type},
};

/// The result of a cast of `source` to `to` under PostgreSQL's casts and
/// typmods.
pub(super) fn cast<C: Context>(
    source: &Evaluation<C::Type>,
    kind: &CastKind,
    data_type: &DataType,
    to: Option<Type<C::Type>>,
    context: &C,
) -> Evaluation<C::Type> {
    if source.is_impossible() {
        return Evaluation::impossible(to).with_errors(source.errors());
    }
    if !matches!(kind, CastKind::Cast | CastKind::DoubleColon) {
        return Evaluation::unknown(to).with_errors(source.errors());
    }
    if let DataType::Array(definition) = data_type {
        // An array without a stated element type casts nothing we can fold.
        let Some(element) = scalar::array_element(definition) else {
            return Evaluation::unknown(to).with_errors(source.errors());
        };
        let element_type = to.as_ref().and_then(|ty| ty.element(context));
        return cast_array(element, element_type.as_ref(), to, source, context);
    }
    // PostgreSQL picks the cast and reads an untyped literal while it parses.
    // A typed `NULL` or a raising source still needs a cast between the two
    // types.
    let missing = Raises::Only(pg::CANNOT_COERCE);
    let uncastable = (source.is_always_null() || source.always_raises())
        && !cast_exists(source.scalar(context), to.as_ref(), context)
        && cast_raises(source, to.as_ref(), context);
    let refuse_missing = || {
        let message = crate::refusal::missing_cast(source.ty(), to.as_ref(), context);
        Parsing::refusing(Errors::new(pg::CANNOT_COERCE, message))
    };
    let mut parsing = if uncastable { refuse_missing() } else { Parsing::default() };
    if !uncastable
        && (to.is_none()
            || (!source.scalar(context).is_text()
                && !source.is_untyped()
                && !cast_exists(source.scalar(context), to.as_ref(), context)
                && cast_raises(source, to.as_ref(), context)))
    {
        parsing.unmodelled = true;
    }
    let mut raises = source.errors();
    let mut null = source.may_be_null();
    let values = match source.values() {
        Values::Listed(listed) => {
            let fold = scalar::cast_datums(listed, |datum| {
                scalar::cast(datum, source.ty(), to.as_ref(), context)
            });
            let read = fold.errors.clone()
                | Raises::Any
                    .when(fold.undecided_raise && cast_raises(source, to.as_ref(), context));
            raises |= read.clone();
            null |= fold.null;
            let values = if fold.undecided {
                unlisted_cast(source, to.as_ref(), context)
            } else {
                Values::Listed(fold.values)
            };
            // A missing cast refuses every value of the type alike.
            if fold.errors.raises() == missing {
                parsing.unmodelled = false;
                parsing = parsing.then(refuse_missing());
            } else if source.scalar(context) == ScalarType::UnknownLiteral {
                let refused = !null && values.is_empty();
                parsing =
                    parsing.then(literal_parsing(source, to.as_ref(), read, refused, context));
            }
            values
        }
        Values::Unlisted(_) => {
            raises |= Raises::Any.when(cast_raises(source, to.as_ref(), context));
            unlisted_cast(source, to.as_ref(), context)
        }
    };
    let mut evaluation = Evaluation::reading(to, null, raises, values);
    if let Some(scale) = cast_scale(source, &evaluation, context) {
        evaluation = evaluation.with_numeric_scale(scale);
    }
    match modifier(data_type) {
        Modifier::Varchar(limit) => {
            if evaluation.scalar(context).is_text() {
                evaluation = truncate_text(&evaluation, limit);
            }
        }
        Modifier::Refused => {
            // PostgreSQL refuses the type itself while it parses, before it
            // reads the source.
            return Evaluation::refused(
                evaluation.ty().cloned(),
                pg::INVALID_PARAMETER_VALUE,
                crate::refusal::modifier(data_type),
            );
        }
        Modifier::Numeric(typmod) => {
            // The listed values are rounded one by one.
            let overflows = matches!(evaluation.values(), Values::Unlisted(_))
                && !source.is_always_null()
                && numeric_typmod_raises(source, typmod);
            let raises =
                evaluation.errors() | Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE).when(overflows);
            evaluation = round_numeric(evaluation, typmod).with_errors(raises);
        }
        Modifier::None => {
            // A modifier on an unmodelled type may refuse a value of the type
            // itself, as `geometry(Point)` refuses a polygon.
            if matches!(evaluation.scalar(context), ScalarType::Other | ScalarType::Unknown)
                && !matches!(evaluation.ty().and_then(Type::builtin), Some(BuiltinType::Bpchar(_)))
                && states_modifier(data_type)
                && !source.is_always_null()
            {
                evaluation = evaluation.with_errors(Raises::Any);
            }
        }
    }
    evaluation.with_parsing(parsing)
}

/// The scales `evaluation`, a cast of `source` to a `numeric` without a
/// modifier, may hold, and `None` for any other cast.
fn cast_scale<C: Context>(
    source: &Evaluation<C::Type>,
    evaluation: &Evaluation<C::Type>,
    context: &C,
) -> Option<crate::Interval<u32>> {
    if evaluation.scalar(context) != ScalarType::Numeric
        || evaluation.ty().and_then(Type::builtin) != Some(BuiltinType::Numeric(None))
        || evaluation.values().is_empty()
    {
        return None;
    }
    Some(match source.scalar(context) {
        ScalarType::Numeric | ScalarType::Integer(_) => source.numeric_scale_range().clone(),
        ScalarType::Text(_) | ScalarType::UnknownLiteral => {
            match source.constant_value() {
                Some(PgValue::Text(text)) => super::literal_numeric_scale(text),
                _ => crate::Interval::unbounded(),
            }
        }
        _ => crate::Interval::unbounded(),
    })
}

/// What PostgreSQL raises reading the untyped literal `source` as `to` while
/// it parses, where the cast raises `read` and always does when `refused`.
fn literal_parsing<C: Context>(
    source: &Evaluation<C::Type>,
    to: Option<&Type<C::Type>>,
    read: Errors,
    refused: bool,
    context: &C,
) -> Parsing {
    // PostgreSQL reads the literal without the modifier and checks it as the
    // cast runs.
    let unmodified = Type::Builtin(BuiltinType::Numeric(None));
    let (errors, refused) = match (to.and_then(Type::builtin), source.values()) {
        (Some(BuiltinType::Numeric(Some(_))), Values::Listed(listed)) => {
            let input = scalar::cast_datums(listed, |datum| {
                scalar::cast(datum, source.ty(), Some(&unmodified), context)
            });
            let refused = !input.null && !input.undecided && input.values.is_empty();
            (input.errors, refused)
        }
        _ => (read, refused),
    };
    Parsing { refused: refused && errors.may_raise(), ..Parsing::may(errors) }
}

/// The values a cast of `source` to `to` takes when they are not listed. A
/// finite date, time or `interval` casts to a finite value or raises.
fn unlisted_cast<C: Context>(
    source: &Evaluation<C::Type>,
    to: Option<&Type<C::Type>>,
    context: &C,
) -> Values {
    let temporal = source
        .ty()
        .and_then(|ty| ty.base(context).builtin())
        .is_some_and(crate::domain::is_datetime);
    Values::Unlisted(if temporal { Unlisted::over(to, &[source]) } else { Unlisted::any() })
}

/// The cast of `source` to an array of `element`: text read by `array_in`
/// and an array cast element by element, both under the element's
/// modifiers, while PostgreSQL has no cast from another type to an array.
fn cast_array<C: Context>(
    element: &DataType,
    ty: Option<&Type<C::Type>>,
    array: Option<Type<C::Type>>,
    source: &Evaluation<C::Type>,
    context: &C,
) -> Evaluation<C::Type> {
    let readable = matches!(
        source.scalar(context),
        ScalarType::Array
            | ScalarType::Text(_)
            | ScalarType::UnknownLiteral
            | ScalarType::Unknown
            | ScalarType::Other
    );
    if !readable {
        let message = crate::refusal::missing_cast(source.ty(), array.as_ref(), context);
        return Evaluation::refused(array, pg::CANNOT_COERCE, message);
    }
    let target = match element_target(element, ty, context) {
        ElementTarget::Refused => {
            return Evaluation::refused(
                array,
                pg::INVALID_PARAMETER_VALUE,
                crate::refusal::modifier(element),
            );
        }
        ElementTarget::Unmodelled => None,
        ElementTarget::Cast(target) => Some(target),
    };
    if source.is_always_null() {
        return Evaluation::null(array).with_errors(source.errors());
    }
    // A type the evaluator does not model may have no cast to the array.
    let unmodelled = source.scalar(context).is_unmodelled() && !source.is_untyped();
    let (Some(target), Values::Listed(listed)) = (target, source.values()) else {
        return Evaluation::new(
            array,
            source.may_be_null(),
            Raises::Any,
            Values::Unlisted(Unlisted::any()),
        )
        .with_parsing(Parsing {
            unmodelled: unmodelled || target.is_none(),
            ..Parsing::default()
        });
    };
    let fold = scalar::cast_datums(listed, |datum| scalar::array_cast(datum, target));
    let read = fold.errors | Raises::Any.when(unmodelled || fold.undecided_raise);
    let values = if fold.undecided {
        Values::Unlisted(Unlisted::any())
    } else {
        Values::Listed(fold.values)
    };
    let null = source.may_be_null() || fold.null;
    let untyped = source.scalar(context) == ScalarType::UnknownLiteral;
    let parsing = if untyped && !null && values.is_empty() && read.may_raise() {
        Parsing::refusing(read.clone())
    } else {
        Parsing { unmodelled, ..Parsing::may(read.clone().when(untyped)) }
    };
    Evaluation::reading(array, null, source.errors() | read, values).with_parsing(parsing)
}

/// How an array's element type reads as a cast target.
enum ElementTarget {
    /// PostgreSQL refuses the type's modifier.
    Refused,
    /// The casts do not model the type.
    Unmodelled,
    /// The target with its modifier.
    Cast(BuiltinType),
}

/// The cast target of an array's element type `ty`, spelled `element`, with
/// the `varchar`, `numeric` and `timestamp` modifiers it states.
fn element_target<C: Context>(
    element: &DataType,
    ty: Option<&Type<C::Type>>,
    context: &C,
) -> ElementTarget {
    match modifier(element) {
        // `modifier` checks the limit against PostgreSQL's range.
        Modifier::Varchar(limit) => {
            ElementTarget::Cast(BuiltinType::Varchar(CharLength::new(limit)))
        }
        Modifier::Refused => ElementTarget::Refused,
        Modifier::Numeric(typmod) => ElementTarget::Cast(BuiltinType::Numeric(Some(typmod))),
        Modifier::None => {
            if let (Some(ScalarType::Timestamp), DataType::Timestamp(Some(precision), _)) =
                (ty.map(|ty| ty.scalar(context)), element)
            {
                let precision = TimePrecision::new(u8::try_from(*precision).unwrap_or(u8::MAX));
                return ElementTarget::Cast(BuiltinType::Timestamp(Some(precision)));
            }
            match scalar::cast_target(ty, context) {
                Some(target) => ElementTarget::Cast(target),
                None => ElementTarget::Unmodelled,
            }
        }
    }
}

/// The modifier a type states: a bound or typmod PostgreSQL holds, or a
/// modifier it refuses.
enum Modifier {
    /// No `varchar` or `numeric` modifier.
    None,
    /// PostgreSQL refuses the modifier.
    Refused,
    /// A `varchar` bound PostgreSQL accepts.
    Varchar(usize),
    /// A `numeric` typmod PostgreSQL accepts.
    Numeric(NumericTypmod),
}

/// Whether PostgreSQL refuses the modifier `data_type` states.
pub(crate) fn refuses_modifier(data_type: &DataType) -> bool {
    matches!(modifier(data_type), Modifier::Refused)
}

/// The modifier `data_type` states, an array only one its elements' type is
/// refused for.
fn modifier(data_type: &DataType) -> Modifier {
    if let DataType::Array(definition) = data_type
        && scalar::array_element(definition).is_some_and(refuses_modifier)
    {
        return Modifier::Refused;
    }
    if let Some(limit) = varchar_limit(data_type) {
        return match CharLength::new(limit) {
            Some(_) => Modifier::Varchar(limit),
            None => Modifier::Refused,
        };
    }
    match numeric_modifier(data_type) {
        Some((precision, scale)) => {
            let typmod = u16::try_from(precision)
                .ok()
                .zip(i16::try_from(scale).ok())
                .and_then(|(precision, scale)| NumericTypmod::new(precision, scale));
            match typmod {
                Some(typmod) => Modifier::Numeric(typmod),
                None => Modifier::Refused,
            }
        }
        None => Modifier::None,
    }
}

/// The maximum length `varchar` typmods state, when they name one.
pub(crate) fn varchar_limit(data_type: &DataType) -> Option<usize> {
    let (DataType::Varchar(length)
    | DataType::CharacterVarying(length)
    | DataType::CharVarying(length)) = data_type
    else {
        return None;
    };
    match length {
        Some(CharacterLength::IntegerLength { length, .. }) => usize::try_from(*length).ok(),
        _ => None,
    }
}

/// The precision and scale of a `numeric(p, s)` or `numeric(p)` type, the
/// scale of `numeric(p)` being zero.
pub(crate) fn numeric_modifier(data_type: &DataType) -> Option<(u64, i64)> {
    match data_type {
        DataType::Numeric(ExactNumberInfo::PrecisionAndScale(precision, scale))
        | DataType::Decimal(ExactNumberInfo::PrecisionAndScale(precision, scale))
        | DataType::Dec(ExactNumberInfo::PrecisionAndScale(precision, scale)) => {
            Some((*precision, *scale))
        }
        DataType::Numeric(ExactNumberInfo::Precision(precision))
        | DataType::Decimal(ExactNumberInfo::Precision(precision))
        | DataType::Dec(ExactNumberInfo::Precision(precision)) => Some((*precision, 0)),
        _ => None,
    }
}

/// Whether `data_type` states a length on an unmodelled type, which
/// PostgreSQL may refuse, as it refuses `char(0)`. A precision only rounds.
fn states_modifier(data_type: &DataType) -> bool {
    match data_type {
        DataType::Custom(_, modifiers) => !modifiers.is_empty(),
        DataType::Character(length) | DataType::Char(length) => length.is_some(),
        DataType::Bit(length) | DataType::BitVarying(length) | DataType::VarBit(length) => {
            length.is_some()
        }
        _ => false,
    }
}

/// The value cast to `numeric` under `typmod`, `Err` with what the cast
/// raises.
fn apply_typmod(value: &PgNumeric, typmod: NumericTypmod) -> Result<PgNumeric, Errors> {
    match cast_value(CastValue::Numeric(value.clone()), BuiltinType::Numeric(Some(typmod))) {
        Ok(Some(CastValue::Numeric(rounded))) => Ok(rounded),
        result => {
            let worded =
                result.err().and_then(|error| Some(Errors::worded(error.sqlstate()?, error)));
            Err(worded.unwrap_or(Raises::Any.into()))
        }
    }
}

/// Whether a cast to `numeric` under `typmod` may raise on the source's
/// values. Rounding to the scale and the precision check are monotone in
/// the magnitude of a finite value, so finite extremes decide it, and an
/// unbounded or infinite extreme may hold an infinity, which raises.
pub(crate) fn numeric_typmod_raises<Handle: Clone + Ord + Debug>(
    source: &Evaluation<Handle>,
    typmod: NumericTypmod,
) -> bool {
    let range = source.number_range();
    let fits = |bound: &Bound<PgNumeric>| {
        match bound {
            Bound::Included(value) | Bound::Excluded(value) => {
                !value.is_nan() && !value.is_infinite() && apply_typmod(value, typmod).is_ok()
            }
            Bound::Unbounded => false,
        }
    };
    !(fits(&range.low) && fits(&range.high))
}

fn same_base<C: Context>(
    source: Option<&Type<C::Type>>,
    target: Option<&Type<C::Type>>,
    context: &C,
) -> bool {
    let (Some(source), Some(target)) = (source, target) else { return false };
    if source == target {
        return true;
    }
    if let (Type::Builtin(source), Type::Builtin(target)) = (source, target)
        && matches!(
            target,
            BuiltinType::TimestampTz(_) | BuiltinType::Time(_) | BuiltinType::TimeTz(_)
        )
        && source.pg_type() == target.pg_type()
    {
        return true;
    }
    if let Type::Catalog(handle) = source
        && let Some(base) = context.domain_base(handle)
    {
        return same_base(Some(&base), Some(target), context);
    }
    if let Type::Catalog(handle) = target
        && let Some(base) = context.domain_base(handle)
    {
        return same_base(Some(source), Some(&base), context);
    }
    false
}

/// Whether PostgreSQL has a cast from `from` to `to` among those
/// [`cast_raises`] reads as refusing some values.
fn cast_exists<C: Context>(from: ScalarType, to: Option<&Type<C::Type>>, context: &C) -> bool {
    let text = from.is_text() || from == ScalarType::UnknownLiteral;
    match to.map(|ty| ty.scalar(context)) {
        Some(ScalarType::Integer(IntegerType::Integer)) if from == ScalarType::Boolean => true,
        Some(ScalarType::Integer(_) | ScalarType::Numeric | ScalarType::Float) => {
            text || from.is_number() || from == ScalarType::Float
        }
        Some(ScalarType::Boolean) => {
            text || matches!(from, ScalarType::Boolean | ScalarType::Integer(IntegerType::Integer))
        }
        Some(ScalarType::Date | ScalarType::Timestamp) => {
            text || matches!(from, ScalarType::Date | ScalarType::Timestamp)
        }
        _ => false,
    }
}

/// Whether casting a non-constant of the source's type to `to` can raise.
pub(crate) fn cast_raises<C: Context>(
    source: &Evaluation<C::Type>,
    to: Option<&Type<C::Type>>,
    context: &C,
) -> bool {
    let from = source.scalar(context);
    let target = to.map_or(ScalarType::Unknown, |ty| ty.scalar(context));
    if source.is_always_null() && from.is_untyped() {
        return false;
    }
    match target {
        ScalarType::Text(_) | ScalarType::Unknown | ScalarType::UnknownLiteral => false,
        // PostgreSQL casts only `integer` among the other types to `boolean`.
        ScalarType::Boolean => {
            !matches!(from, ScalarType::Boolean | ScalarType::Integer(IntegerType::Integer))
        }
        ScalarType::Integer(target) => {
            if from.is_number() {
                let (low, high) = target.range().into_inner();
                let range = source.number_range();
                let below = match range.low {
                    core::ops::Bound::Unbounded => true,
                    core::ops::Bound::Included(value) => PgNumeric::from(low) > value,
                    core::ops::Bound::Excluded(value) => PgNumeric::from(low) >= value,
                };
                let above = match range.high {
                    core::ops::Bound::Unbounded => true,
                    core::ops::Bound::Included(value) => PgNumeric::from(high) < value,
                    core::ops::Bound::Excluded(value) => PgNumeric::from(high) <= value,
                };
                below || above
            } else {
                true
            }
        }
        ScalarType::Numeric => {
            if from.is_text() || from == ScalarType::UnknownLiteral {
                true
            } else {
                !from.is_number()
            }
        }
        ScalarType::Date | ScalarType::Timestamp => {
            // An identity cast and `timestamp::date` never raise, while
            // `date::timestamp` refuses a date from 294277-01-01.
            !(from == target || (from == ScalarType::Timestamp && target == ScalarType::Date))
        }
        // An integer always fits a `float`, a `numeric` or `float` may not.
        ScalarType::Float => !matches!(from, ScalarType::Integer(_)),
        // A label reads only as its own enum, and text may hold no label,
        // while a value of an unmodelled type reads as its own type unchanged.
        ScalarType::Enum | ScalarType::Other => !same_base(source.ty(), to, context),
        ScalarType::Array => true,
    }
}

/// The evaluation with its listed values truncated to at most `limit`
/// characters and its length interval bounded, as an explicit cast to a
/// bounded `varchar` does.
fn truncate_text<Handle: Clone + Ord + Debug>(
    evaluation: &Evaluation<Handle>,
    limit: usize,
) -> Evaluation<Handle> {
    let (null, raises, ty) = (evaluation.may_be_null(), evaluation.errors(), evaluation.ty());
    match evaluation.values() {
        Values::Listed(listed) => {
            let kept: BTreeSet<PgValue> = listed.iter().map(|value| clip(value, limit)).collect();
            Evaluation::reading(ty.cloned(), null, raises, Values::Listed(kept))
        }
        Values::Unlisted(unlisted) => {
            let cap = u64::try_from(limit).unwrap_or(u64::MAX);
            let high = match unlisted.length.high {
                core::ops::Bound::Included(value) if value <= cap => {
                    core::ops::Bound::Included(value)
                }
                core::ops::Bound::Excluded(value) if value <= cap => {
                    core::ops::Bound::Excluded(value)
                }
                _ => core::ops::Bound::Included(cap),
            };
            let mut narrowed = unlisted.clone();
            narrowed.length.high = high;
            Evaluation::reading(ty.cloned(), null, raises, Values::Unlisted(narrowed))
        }
    }
}

/// A text value cut to `limit` characters by the `varchar(n)` length
/// coercion, any other value as it is.
fn clip(value: &PgValue, limit: usize) -> PgValue {
    let clipped = match (value, CharLength::new(limit)) {
        (PgValue::Text(text), Some(length)) => {
            cast_value(CastValue::Text(text.clone()), BuiltinType::Varchar(Some(length)))
                .ok()
                .flatten()
        }
        _ => None,
    };
    match clipped.map(PgValue::from) {
        Some(clipped) => clipped,
        _ => value.clone(),
    }
}

/// The evaluation with its listed `numeric` values rounded to the typmod
/// scale, raising for a value the typmod's precision cannot hold after
/// rounding.
fn round_numeric<Handle: Clone + Ord + Debug>(
    evaluation: Evaluation<Handle>,
    typmod: NumericTypmod,
) -> Evaluation<Handle> {
    let Values::Listed(values) = evaluation.values() else {
        return evaluation;
    };
    let mut kept = BTreeSet::new();
    let mut raises = evaluation.errors();
    for value in values {
        let rounded = match value {
            PgValue::Numeric(numeric) => apply_typmod(numeric, typmod),
            _ => Err(Raises::Any.into()),
        };
        match rounded {
            Ok(rounded) => {
                kept.insert(PgValue::Numeric(rounded));
            }
            Err(refused) => raises |= refused,
        }
    }
    evaluation.with_values(Values::Listed(kept)).with_errors(raises)
}

#[cfg(test)]
mod tests {
    use alloc::{collections::BTreeSet, string::ToString};
    use core::{convert::Infallible, ops::Bound};

    use sql_values::postgres::{BuiltinType, NumericTypmod, PgJsonb, PgNumeric, PgValue};
    use sqlparser::ast::{ArrayElemTypeDef, CastKind, CharacterLength, DataType, ExactNumberInfo};

    use crate::{
        Raises, builtin_type,
        domain::{Evaluation, Interval, Unlisted, Values},
        scalar::Type,
        test_context::ColumnContext,
    };

    fn text(value: &str) -> Evaluation {
        Evaluation::<Infallible>::known(
            PgValue::Text(value.to_string()),
            Type::Builtin(BuiltinType::Unknown),
        )
    }

    fn num(text: &str) -> Evaluation {
        Evaluation::<Infallible>::known(
            PgValue::Numeric(PgNumeric::parse(text).expect("a numeric literal")),
            Type::Builtin(BuiltinType::Numeric(None)),
        )
    }

    /// A nullable, non-raising column of `ty` with unlisted values.
    fn column(ty: impl Into<Option<Type>>) -> Evaluation {
        Evaluation::<Infallible>::new(ty, true, Raises::Never, Values::Unlisted(Unlisted::any()))
    }

    /// A `varchar(n)` data type.
    fn varchar(n: u64) -> DataType {
        DataType::Varchar(Some(CharacterLength::IntegerLength { length: n, unit: None }))
    }

    /// A `numeric(p, s)` data type.
    fn numeric(p: u64, s: i64) -> DataType {
        DataType::Numeric(ExactNumberInfo::PrecisionAndScale(p, s))
    }

    /// A Unlisted numeric source whose values lie in `range`.
    fn numeric_in(low: Bound<PgNumeric>, high: Bound<PgNumeric>) -> Evaluation {
        Evaluation::<Infallible>::new(
            Type::Builtin(BuiltinType::Numeric(None)),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval { low, high },
                length: Interval::unbounded(),
            }),
        )
    }

    fn cast(source: &Evaluation, data_type: &DataType, to: impl Into<Option<Type>>) -> Evaluation {
        super::cast(
            source,
            &CastKind::Cast,
            data_type,
            builtin_type(data_type).map(Type::Builtin).or_else(|| to.into()),
            &ColumnContext::new(),
        )
    }

    fn cast_raises(source: &Evaluation, target: &Type) -> bool {
        super::cast_raises(source, Some(target), &ColumnContext::new())
    }

    fn cast_array(element: &DataType, target: &Type, source: &Evaluation) -> Evaluation {
        super::cast_array(
            element,
            Some(target),
            target.array(&ColumnContext::new()),
            source,
            &ColumnContext::new(),
        )
    }

    /// A cast of an impossible source is impossible.
    #[test]
    fn a_cast_of_an_impossible_source_is_impossible() {
        let source = Evaluation::<Infallible>::impossible(None);
        let evaluation = super::cast(
            &source,
            &CastKind::Cast,
            &DataType::Text,
            Some(Type::Builtin(BuiltinType::Text)),
            &ColumnContext::new(),
        );
        assert!(evaluation.is_impossible());
    }

    /// A non-`CAST`/`::` cast kind is unknown.
    #[test]
    fn a_try_cast_kind_is_unknown() {
        let source = text("5");
        let evaluation = super::cast(
            &source,
            &CastKind::TryCast,
            &DataType::Text,
            Some(Type::Builtin(BuiltinType::Text)),
            &ColumnContext::new(),
        );
        assert!(evaluation.may_be_null());
    }

    /// A cast to an array of unknown element type is unknown.
    #[test]
    fn a_cast_to_an_untyped_array_is_unknown() {
        let source = text("1");
        let data_type = DataType::Array(ArrayElemTypeDef::None);
        let evaluation = cast(&source, &data_type, None);
        assert!(evaluation.may_be_null());
        assert!(matches!(evaluation.values(), Values::Unlisted(_)));
    }

    /// A listed cast that raises on one member carries the error.
    #[test]
    fn a_listed_cast_that_raises_carries_the_error() {
        let source = text("not a boolean");
        let evaluation = cast(&source, &DataType::Boolean, Type::Builtin(BuiltinType::Boolean));
        assert!(evaluation.may_raise());
    }

    /// A listed cast to `numeric` folds the special values `numeric_in` reads.
    #[test]
    fn a_listed_cast_to_a_special_number_folds() {
        let source = text("infinity");
        let evaluation = cast(
            &source,
            &DataType::Numeric(ExactNumberInfo::None),
            Type::Builtin(BuiltinType::Numeric(None)),
        );
        assert_eq!(evaluation.constant(), Some(&PgValue::Numeric(PgNumeric::INFINITY)));
    }

    /// A `jsonb` `null` casts to a scalar type as `NULL`, never raising, so a
    /// listed `jsonb` source may be `NULL` beside the values it folds to.
    #[test]
    fn a_jsonb_null_casts_to_null() {
        let jsonb = |texts: &[&str]| {
            let listed = texts.iter().map(|text| PgValue::Jsonb(PgJsonb::parse(text).unwrap()));
            Evaluation::<Infallible>::new(
                Type::Builtin(BuiltinType::Jsonb),
                false,
                Raises::Never,
                Values::Listed(listed.collect()),
            )
        };
        let int4 = Type::Builtin(BuiltinType::Integer);
        let evaluation = cast(&jsonb(&["null"]), &DataType::Integer(None), int4.clone());
        assert!(evaluation.is_always_null());
        assert!(!evaluation.may_raise());
        let evaluation = cast(&jsonb(&["null", "7"]), &DataType::Integer(None), int4);
        assert!(evaluation.may_be_null());
        assert!(!evaluation.may_raise());
        let Values::Listed(listed) = evaluation.values() else { panic!("the values are listed") };
        assert_eq!(listed, &BTreeSet::from([PgValue::Integer(7)]));
    }

    /// A `varchar(n)` cast truncates each listed member to `n` characters.
    #[test]
    fn a_varchar_cast_truncates_listed_members() {
        let source = text("abcdefgh");
        let evaluation = cast(&source, &varchar(3), Type::Builtin(BuiltinType::Text));
        assert_eq!(evaluation.constant(), Some(&PgValue::Text("abc".to_string())));
    }

    /// PostgreSQL refuses a `varchar(0)` type, so every cast to it raises,
    /// an array element cast included.
    #[test]
    fn a_varchar_zero_cast_raises() {
        let text_type = Type::Builtin(BuiltinType::Text);
        assert!(cast(&text("abc"), &varchar(0), text_type.clone()).always_raises());
        assert!(cast(&column(text_type.clone()), &varchar(0), text_type).always_raises());
        let array = DataType::Array(ArrayElemTypeDef::SquareBracket(Box::new(varchar(0)), None));
        assert!(cast(&text("ab"), &array, None).always_raises());
    }

    /// A `varchar` bound does not shrink a listed non-text value.
    #[test]
    fn a_varchar_bound_keeps_a_listed_non_text_value() {
        let source = Evaluation::<Infallible>::known(
            PgValue::Integer(5),
            Type::Builtin(BuiltinType::Integer),
        );
        let evaluation = super::truncate_text(&source, 2);
        assert_eq!(evaluation.constant(), Some(&PgValue::Integer(5)));
    }

    /// A `varchar` bound keeps a length bound already within the cap.
    #[test]
    fn a_varchar_bound_keeps_an_in_range_length_bound() {
        let source = Evaluation::<Infallible>::new(
            Type::Builtin(BuiltinType::Text),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval::unbounded(),
                length: Interval { low: Bound::Unbounded, high: Bound::Included(5) },
            }),
        );
        let evaluation = super::truncate_text(&source, 10);
        assert_eq!(evaluation.length_range().high, Bound::Included(5));
    }

    /// A `varchar` bound keeps an excluded length bound within the cap.
    #[test]
    fn a_varchar_bound_keeps_an_in_range_excluded_bound() {
        let source = Evaluation::<Infallible>::new(
            Type::Builtin(BuiltinType::Text),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval::unbounded(),
                length: Interval { low: Bound::Unbounded, high: Bound::Excluded(5) },
            }),
        );
        let evaluation = super::truncate_text(&source, 10);
        assert_eq!(evaluation.length_range().high, Bound::Excluded(5));
    }

    /// `varchar_limit` reads a `varchar(n)`, `None` otherwise.
    #[test]
    fn varchar_limit_reads_varchar() {
        assert_eq!(super::varchar_limit(&DataType::String(Some(5))), None);
        assert_eq!(super::varchar_limit(&varchar(5)), Some(5));
        assert_eq!(super::varchar_limit(&DataType::Text), None);
        assert_eq!(super::varchar_limit(&DataType::Varchar(None)), None);
    }

    /// A `numeric(p, s)` cast rounds each listed member to `s`.
    #[test]
    fn a_numeric_cast_rounds_to_the_scale() {
        let source = num("12.349");
        let evaluation = cast(&source, &numeric(10, 2), Type::Builtin(BuiltinType::Numeric(None)));
        assert_eq!(
            evaluation.constant(),
            Some(&PgValue::Numeric(PgNumeric::parse("12.35").expect("rounded")))
        );
    }

    /// The modifier `numeric(precision, scale)`.
    fn typmod(precision: u16, scale: i16) -> NumericTypmod {
        NumericTypmod::new(precision, scale).expect("a valid modifier")
    }

    /// A `numeric(10, 0)` cast keeps an integer as is.
    #[test]
    fn a_numeric_zero_scale_cast_keeps_the_value() {
        let evaluation = super::round_numeric(num("12"), typmod(10, 0));
        assert_eq!(evaluation.constant(), Some(&PgValue::Numeric(PgNumeric::from(12))));
    }

    /// A `numeric(p, s)` cast of a non-numeric value raises.
    #[test]
    fn a_numeric_cast_of_a_non_numeric_value_raises() {
        let source = Evaluation::<Infallible>::known(
            PgValue::Integer(5),
            Type::Builtin(BuiltinType::Integer),
        );
        assert!(super::round_numeric(source, typmod(10, 2)).may_raise());
    }

    /// A `numeric(p, s)` cast past the precision raises, judged after the
    /// rounding, as `9.995::numeric(3, 2)` rounds to `10.00`.
    #[test]
    fn a_numeric_cast_past_the_precision_raises() {
        assert!(super::round_numeric(num("123.45"), typmod(2, 1)).may_raise());
        let rounded_up =
            cast(&num("9.995"), &numeric(3, 2), Type::Builtin(BuiltinType::Numeric(None)));
        assert!(rounded_up.may_raise());
        assert!(rounded_up.constant().is_none());
    }

    /// `numeric(p)` rounds to a scale of zero.
    #[test]
    fn a_numeric_cast_with_a_precision_alone_rounds_to_integers() {
        let data_type = DataType::Numeric(ExactNumberInfo::Precision(5));
        let evaluation = cast(&num("1.5"), &data_type, Type::Builtin(BuiltinType::Numeric(None)));
        assert_eq!(evaluation.constant(), Some(&PgValue::Numeric(PgNumeric::from(2))));
        assert!(!evaluation.may_raise());
    }

    /// A `numeric` typmod on a non-listed source is left as is.
    #[test]
    fn a_numeric_rounding_of_an_unlisted_source_is_left_alone() {
        let evaluation =
            super::round_numeric(column(Type::Builtin(BuiltinType::Numeric(None))), typmod(10, 2));
        assert!(matches!(evaluation.values(), Values::Unlisted(_)));
    }

    /// `numeric_typmod_raises` is true for a value the precision cannot hold,
    /// an unbounded range and an infinite bound, and false when a negative
    /// scale rounds the value into range.
    #[test]
    fn numeric_typmod_raises_on_the_unsound_inputs() {
        let one = num("1");
        assert!(super::numeric_typmod_raises(&one, typmod(2, 5)));
        assert!(!super::numeric_typmod_raises(&one, typmod(10, -1)));
        assert!(super::numeric_typmod_raises(
            &column(Type::Builtin(BuiltinType::Numeric(None))),
            typmod(10, 2)
        ));
        let infinite =
            numeric_in(Bound::Included(PgNumeric::from(1)), Bound::Included(PgNumeric::INFINITY));
        assert!(super::numeric_typmod_raises(&infinite, typmod(10, 2)));
    }

    /// A modifier PostgreSQL refuses, as `numeric(0, 0)`, makes the cast raise.
    #[test]
    fn a_refused_numeric_modifier_raises() {
        assert!(
            cast(&num("1"), &numeric(0, 0), Type::Builtin(BuiltinType::Numeric(None)))
                .always_raises()
        );
    }

    /// `numeric_typmod_raises` is false when the range fits the integer digits.
    #[test]
    fn numeric_typmod_raises_is_false_in_range() {
        let source =
            numeric_in(Bound::Included(PgNumeric::from(1)), Bound::Included(PgNumeric::from(9)));
        assert!(!super::numeric_typmod_raises(&source, typmod(5, 2)));
    }

    /// `cast_raises` is false for an always-`NULL` source.
    #[test]
    fn cast_raises_is_false_for_an_always_null_source() {
        let source = Evaluation::<Infallible>::null(None);
        assert!(!cast_raises(&source, &Type::Builtin(BuiltinType::Boolean)));
        // A typed `NULL` still needs a cast between the two types.
        let bigint = Evaluation::<Infallible>::null(Type::Builtin(BuiltinType::Bigint));
        assert!(cast_raises(&bigint, &Type::Builtin(BuiltinType::Boolean)));
    }

    /// A typed `NULL` takes a cast that refuses only some values.
    #[test]
    fn a_typed_null_takes_an_existing_cast() {
        let null = |ty| Evaluation::<Infallible>::null(Type::Builtin(ty));
        for (source, target, data_type) in [
            (BuiltinType::Numeric(None), BuiltinType::Integer, DataType::Integer(None)),
            (BuiltinType::Text, BuiltinType::Boolean, DataType::Boolean),
            (
                BuiltinType::DoublePrecision,
                BuiltinType::Numeric(None),
                DataType::Numeric(ExactNumberInfo::None),
            ),
            (
                BuiltinType::Integer,
                BuiltinType::Numeric(NumericTypmod::new(5, 2)),
                DataType::Numeric(ExactNumberInfo::PrecisionAndScale(5, 2)),
            ),
        ] {
            let cast = super::cast(
                &null(source),
                &CastKind::Cast,
                &data_type,
                Some(Type::Builtin(target)),
                &ColumnContext::new(),
            );
            assert!(cast.is_always_null(), "{source:?} to {target:?}");
        }
        let refused = super::cast(
            &null(BuiltinType::Bigint),
            &CastKind::Cast,
            &DataType::Boolean,
            Some(Type::Builtin(BuiltinType::Boolean)),
            &ColumnContext::new(),
        );
        assert!(refused.may_raise());
    }

    /// Only an `integer` or a `boolean` source never raises casting to boolean.
    #[test]
    fn cast_raises_from_text_to_boolean() {
        assert!(cast_raises(
            &column(Type::Builtin(BuiltinType::Text)),
            &Type::Builtin(BuiltinType::Boolean)
        ));
        assert!(cast_raises(
            &column(Type::Builtin(BuiltinType::Unknown)),
            &Type::Builtin(BuiltinType::Boolean)
        ));
        for raising in [
            Type::Builtin(BuiltinType::Numeric(None)),
            Type::Builtin(BuiltinType::Bigint),
            Type::Builtin(BuiltinType::Date),
        ] {
            assert!(cast_raises(&column(raising), &Type::Builtin(BuiltinType::Boolean)));
        }
        for clear in [Type::Builtin(BuiltinType::Integer), Type::Builtin(BuiltinType::Boolean)] {
            assert!(!cast_raises(&column(clear), &Type::Builtin(BuiltinType::Boolean)));
        }
    }

    /// An unbounded numeric source may raise casting to an integer.
    #[test]
    fn cast_raises_from_unbounded_numeric_to_integer() {
        let source = numeric_in(Bound::Unbounded, Bound::Unbounded);
        assert!(cast_raises(&source, &Type::Builtin(BuiltinType::Integer)));
    }

    /// A bounded numeric source's included and excluded bounds are checked.
    #[test]
    fn cast_raises_checks_the_included_and_excluded_bounds() {
        let low = PgNumeric::from(1);
        let high = PgNumeric::from(2);
        let included = numeric_in(Bound::Included(low.clone()), Bound::Included(high.clone()));
        let excluded = numeric_in(Bound::Excluded(low), Bound::Excluded(high));
        let target = Type::Builtin(BuiltinType::Bigint);
        assert!(!cast_raises(&included, &target));
        assert!(!cast_raises(&excluded, &target));
    }

    /// A non-number source may raise casting to an integer.
    #[test]
    fn cast_raises_from_non_number_to_integer() {
        assert!(cast_raises(
            &column(Type::Builtin(BuiltinType::Date)),
            &Type::Builtin(BuiltinType::Integer)
        ));
    }

    /// A text or unknown source may raise casting to numeric.
    #[test]
    fn cast_raises_from_text_to_numeric() {
        assert!(cast_raises(
            &column(Type::Builtin(BuiltinType::Text)),
            &Type::Builtin(BuiltinType::Numeric(None))
        ));
        assert!(!cast_raises(
            &column(Type::Builtin(BuiltinType::Numeric(None))),
            &Type::Builtin(BuiltinType::Numeric(None))
        ));
    }

    /// Identity casts and `timestamp::date` do not raise, while a date
    /// column may hold a date from 294277-01-01, which `date::timestamp`
    /// refuses.
    #[test]
    fn cast_raises_between_temporal_types() {
        assert!(cast_raises(
            &column(Type::Builtin(BuiltinType::Date)),
            &Type::Builtin(BuiltinType::Timestamp(None))
        ));
        assert!(!cast_raises(
            &column(Type::Builtin(BuiltinType::Date)),
            &Type::Builtin(BuiltinType::Date)
        ));
        assert!(!cast_raises(
            &column(Type::Builtin(BuiltinType::Timestamp(None))),
            &Type::Builtin(BuiltinType::Date)
        ));
        assert!(!cast_raises(
            &column(Type::Builtin(BuiltinType::Timestamp(None))),
            &Type::Builtin(BuiltinType::Timestamp(None))
        ));
    }

    /// Only an integer source never raises casting to float.
    #[test]
    fn cast_raises_to_float() {
        assert!(cast_raises(
            &column(Type::Builtin(BuiltinType::Text)),
            &Type::Builtin(BuiltinType::DoublePrecision)
        ));
        assert!(cast_raises(
            &column(Type::Builtin(BuiltinType::Numeric(None))),
            &Type::Builtin(BuiltinType::DoublePrecision)
        ));
        assert!(cast_raises(
            &column(Type::Builtin(BuiltinType::DoublePrecision)),
            &Type::Builtin(BuiltinType::DoublePrecision)
        ));
        assert!(!cast_raises(
            &column(Type::Builtin(BuiltinType::Bigint)),
            &Type::Builtin(BuiltinType::DoublePrecision)
        ));
    }

    /// The `text[]` value of the members.
    fn array(members: &[&str]) -> Evaluation {
        let elements =
            members.iter().map(|member| Some(PgValue::Text((*member).to_string()))).collect();
        Evaluation::<Infallible>::known(
            PgValue::Array(sql_values::postgres::PgArray::new(elements)),
            Type::Builtin(
                builtin_type(&DataType::Array(ArrayElemTypeDef::SquareBracket(
                    Box::new(DataType::Text),
                    None,
                )))
                .unwrap(),
            ),
        )
    }

    /// A cast to an array of a non-listed source is unknown.
    #[test]
    fn an_array_cast_of_an_unlisted_source_is_unknown() {
        let source = column(None);
        let elem = DataType::Int(None);
        let evaluation = cast_array(&elem, &Type::Builtin(BuiltinType::Integer), &source);
        assert!(evaluation.may_be_null());
    }

    /// An array cast that raises on one member carries the error.
    #[test]
    fn an_array_cast_that_raises_carries_the_error() {
        let source = array(&["not an integer"]);
        let elem = DataType::Int(None);
        let evaluation = cast_array(&elem, &Type::Builtin(BuiltinType::Integer), &source);
        assert!(evaluation.may_raise());
    }

    /// Text cast to an array reads through `array_in`, raising on a
    /// malformed literal or element, and a `NULL` never raises.
    #[test]
    fn an_array_cast_reads_text_through_array_in() {
        let int = Type::Builtin(BuiltinType::Integer);
        let evaluation = cast_array(&DataType::Int(None), &int, &text("{1,2}"));
        assert_eq!(evaluation.constant().map(ToString::to_string).as_deref(), Some("{1,2}"));
        assert!(cast_array(&DataType::Int(None), &int, &text("{a}")).always_raises());
        assert!(cast_array(&DataType::Int(None), &int, &text("{1")).always_raises());
        let null = Evaluation::<Infallible>::null(Type::Builtin(BuiltinType::Text));
        let evaluation = cast_array(&DataType::Int(None), &int, &null);
        assert!(!evaluation.may_raise());
    }

    /// A cast that is undecided on a member, as a date whose reading the
    /// `DateStyle` field order decides, is unknown, on its own and in an
    /// array.
    #[test]
    fn a_cast_that_is_undecided_is_unknown() {
        let evaluation =
            cast(&text("01/02/2026"), &DataType::Date, Type::Builtin(BuiltinType::Date));
        assert!(matches!(evaluation.values(), Values::Unlisted(_)));
        let evaluation =
            cast_array(&DataType::Date, &Type::Builtin(BuiltinType::Date), &array(&["01/02/2026"]));
        assert!(matches!(evaluation.values(), Values::Unlisted(_)));
    }

    /// An array cast casts each element under the element's `varchar` bound.
    #[test]
    fn an_array_cast_casts_its_elements() {
        let elem = varchar(1);
        let evaluation =
            cast_array(&elem, &Type::Builtin(BuiltinType::Text), &array(&["abcd", "xy"]));
        assert_eq!(evaluation.constant().map(ToString::to_string).as_deref(), Some("{a,x}"));
    }
}
