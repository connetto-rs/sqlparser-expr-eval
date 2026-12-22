//! PostgreSQL's reading of arithmetic on two evaluated operands.

use alloc::collections::BTreeSet;
use core::ops::Bound;

use sql_values::postgres::{
    BuiltinType, DateArithmeticError, Float8Error, IntegerType, IntervalTypmod, PgFloat8,
    PgInterval, PgNumeric, PgTimeZone, PgTimestamp, PgValue, ShiftError,
};
use sqlparser::ast::{BinaryOperator, UnaryOperator};
use sqlstate::pg;

use crate::{
    Raises,
    context::{Builtin, Context},
    domain::{Evaluation, Interval, Unlisted, Values},
    forward::{
        fold::{arithmetic_type, interval_contains_zero, neg_bound, without_numeric_typmod},
        fold_builtin,
    },
    raises::Errors,
    scalar::{self, ScalarType, Type},
    support::{intervals_disjoint, number_bounds},
    syntax,
};

/// The result of `left op right` where one side is an untyped `NULL`, which
/// reads as the type of a number on the other side.
fn null_with_number<C: Context>(
    left: &Evaluation<C::Type>,
    op: &BinaryOperator,
    right: &Evaluation<C::Type>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let number = |side: &Evaluation<C::Type>| {
        side.scalar(context).is_number() || side.scalar(context) == ScalarType::Float
    };
    let evaluation = if left.is_untyped_null() && number(right) {
        let typed = Evaluation::null(right.ty().cloned()).with_errors(left.errors());
        arithmetic(&typed, op, right, context)
    } else if right.is_untyped_null() && number(left) {
        let typed = Evaluation::null(left.ty().cloned()).with_errors(right.errors());
        arithmetic(left, op, &typed, context)
    } else {
        return None;
    };
    // A refusal names the `NULL` untyped.
    Some(if evaluation.parsing().refused {
        crate::refusal::operator(pg::UNDEFINED_FUNCTION, left, op, right, context)
    } else {
        evaluation
    })
}

/// The result of `left op right` under PostgreSQL's folding and interval
/// arithmetic.
pub(crate) fn arithmetic<C: Context>(
    left: &Evaluation<C::Type>,
    op: &BinaryOperator,
    right: &Evaluation<C::Type>,
    context: &C,
) -> Evaluation<C::Type> {
    let raises = left.errors() | right.errors();
    let null = left.may_be_null() || right.may_be_null();
    let operand_types = (
        left.ty().and_then(|ty| ty.base(context).builtin()),
        right.ty().and_then(|ty| ty.base(context).builtin()),
    );
    let character_operand = matches!(
        operand_types,
        (Some(BuiltinType::Bpchar(_)), Some(_)) | (Some(_), Some(BuiltinType::Bpchar(_)))
    );
    let text_subtraction = matches!(
        (operand_types, op),
        (
            (Some(BuiltinType::Jsonb | BuiltinType::Unknown), Some(BuiltinType::Bpchar(_))),
            BinaryOperator::Minus
        )
    );
    if character_operand && !text_subtraction {
        return crate::refusal::operator(pg::UNDEFINED_FUNCTION, left, op, right, context);
    }
    if let Some(result) = date_days(left, right, op, null, raises.clone(), context) {
        return result;
    }
    if let Some(result) = datetime_arithmetic(left, op, right, null, raises.clone(), context) {
        return result;
    }
    if let Some(result) = null_with_number(left, op, right, context) {
        return result;
    }
    let ty = arithmetic_type(left.ty(), right.ty(), context);
    let category = ty.as_ref().map_or(ScalarType::Unknown, |ty| ty.scalar(context));
    if !arithmetic_has_operator(&left.scalar(context), op, &right.scalar(context)) {
        // PostgreSQL picks the operator from the operand types while it
        // parses, so a pair of modelled types without one raises whatever
        // its values and whatever decides the expression.
        if modelled(&left.scalar(context)) && modelled(&right.scalar(context)) {
            return crate::refusal::operator(pg::UNDEFINED_FUNCTION, left, op, right, context);
        }
        // For a type the reading does not model an operator may exist or not.
        return Evaluation::new(None, null, Raises::Any, Values::Unlisted(Unlisted::any()));
    }
    // The operator is strict, so a `NULL` operand answers `NULL` without a
    // raise, save the widening of a `numeric` side to `double precision`
    // before it, which may overflow.
    if left.is_always_null() || right.is_always_null() {
        let widened = category == ScalarType::Float
            && [left, right]
                .iter()
                .any(|side| side.scalar(context) == ScalarType::Numeric && !side.is_always_null());
        let overflow = Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE).when(widened);
        return Evaluation::null(ty).with_errors(raises | overflow);
    }
    if let Some(folded) = fold_float8(left, op, right, ty.as_ref(), context) {
        return folded;
    }
    // A divisor that is zero whenever it is not `NULL` decides the reading
    // before the dividend's interval does.
    if matches!(op, BinaryOperator::Divide | BinaryOperator::Modulo)
        && matches!(category, ScalarType::Integer(_) | ScalarType::Numeric | ScalarType::Float)
        && is_always_zero(right.values())
    {
        let nan = if scalar::is_double_precision(ty.as_ref(), context) {
            PgValue::Float8(PgFloat8::from(f64::NAN))
        } else {
            PgValue::Numeric(PgNumeric::NAN)
        };
        return zero_divisor(left, ty, nan, null, raises);
    }
    // A float that is not a pair of constants may overflow or divide by zero.
    if matches!(category, ScalarType::Float | ScalarType::Unknown) {
        let refused = if matches!(op, BinaryOperator::Divide | BinaryOperator::Modulo) {
            Raises::Any
        } else {
            Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE)
        };
        let raises = raises | refused.when(category == ScalarType::Float);
        return Evaluation::reading(ty, null, raises, Values::Unlisted(Unlisted::any()));
    }
    let scale = if category == ScalarType::Numeric {
        numeric_scale(op, left.numeric_scale_range(), right.numeric_scale_range())
    } else {
        Interval::point(0)
    };
    if let (Some(left), Some(right)) = (left.constant(), right.constant()) {
        return match fold_arithmetic(left, op, right, category) {
            Ok(datum) => Evaluation::known(datum, ty),
            Err(None) => Evaluation::reading(ty, null, raises, Values::Unlisted(Unlisted::any())),
            Err(Some(errors)) => Evaluation::failing(ty, errors),
        }
        .with_numeric_scale(scale);
    }
    let left_interval = number_bounds(left.values());
    let right_interval = number_bounds(right.values());
    let quotient_overflows = category == ScalarType::Numeric
        && *op == BinaryOperator::Divide
        && quotient_may_overflow(&left.scalar(context), &left_interval, &right.scalar(context));
    let raises = raises | Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE).when(quotient_overflows);
    let (values, raises) = interval_values(op, &category, &left_interval, &right_interval, raises);
    Evaluation::reading(ty, null, raises, values).with_numeric_scale(scale)
}

/// The bitwise operator `op` over integers, a shift counting by an `integer`
/// and answering its left type. `None` where an operand's type is not
/// modelled.
pub(crate) fn bitwise<C: Context>(
    left: &Evaluation<C::Type>,
    op: &BinaryOperator,
    right: &Evaluation<C::Type>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let shift = syntax::shift_operator(op);
    let (left_scalar, right_scalar) = (left.scalar(context), right.scalar(context));
    let refused = |sqlstate| crate::refusal::operator(sqlstate, left, op, right, context);
    let returns = match (&left_scalar, &right_scalar) {
        (ScalarType::Integer(_), ScalarType::Integer(count))
            if shift && *count != IntegerType::Bigint =>
        {
            left.ty().map(|ty| ty.base(context).into_owned())
        }
        (ScalarType::Integer(_), ScalarType::Integer(_)) if !shift => {
            arithmetic_type(left.ty(), right.ty(), context)
        }
        // A `smallint` count only converts to `integer`, so it leaves an
        // untyped left operand open.
        (_, ScalarType::Integer(IntegerType::Smallint)) if shift && left.is_untyped() => {
            return Some(refused(pg::AMBIGUOUS_FUNCTION));
        }
        _ if left.is_untyped() && right.is_untyped() => {
            return Some(refused(pg::AMBIGUOUS_FUNCTION));
        }
        _ => {
            return ((left.is_untyped() || modelled(&left_scalar))
                && (right.is_untyped() || modelled(&right_scalar)))
            .then(|| refused(pg::UNDEFINED_FUNCTION));
        }
    };
    let raises = left.errors() | right.errors();
    if left.is_always_null() || right.is_always_null() {
        return Some(Evaluation::null(returns).with_errors(raises));
    }
    let null = left.may_be_null() || right.may_be_null();
    Some(Evaluation::reading(returns, null, raises, Values::Unlisted(Unlisted::any())))
}

/// The prefix operator `op` over `inner`: `@` the absolute value, `|/` the
/// square root, `||/` the cube root and `~` the bitwise not of an integer.
/// `None` for another operator, and for an operand whose type the reading
/// does not model or that is untyped, where PostgreSQL may pick among
/// several operators.
pub(crate) fn prefix<C: Context>(
    op: UnaryOperator,
    inner: &Evaluation<C::Type>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let scalar = inner.scalar(context);
    let refused = |sqlstate| {
        let operand = crate::refusal::operand_name(inner, context);
        Evaluation::refused(None, sqlstate, crate::refusal::prefix_operator(sqlstate, op, operand))
    };
    // An untyped operand fits the `~` of an integer, a bit string and an
    // address alike.
    if scalar == ScalarType::UnknownLiteral && op == UnaryOperator::BitwiseNot {
        return Some(refused(pg::AMBIGUOUS_FUNCTION));
    }
    let number = scalar.is_number() || scalar == ScalarType::Float;
    let (exists, builtin) = match op {
        UnaryOperator::PGAbs => (number, Some(Builtin::Abs)),
        UnaryOperator::PGSquareRoot => (number, Some(Builtin::Sqrt)),
        UnaryOperator::PGCubeRoot => (number, None),
        UnaryOperator::BitwiseNot => (matches!(scalar, ScalarType::Integer(_)), None),
        _ => return None,
    };
    if !exists {
        // PostgreSQL picks the operator from the operand type while it
        // parses, so a modelled type without one raises whatever its value.
        return modelled(&scalar).then(|| refused(pg::UNDEFINED_FUNCTION));
    }
    let returns = if matches!(op, UnaryOperator::PGAbs | UnaryOperator::BitwiseNot) {
        inner.ty().map(|ty| without_numeric_typmod(ty.base(context).into_owned()))
    } else {
        Some(Type::Builtin(BuiltinType::DoublePrecision))
    };
    if inner.is_always_null() {
        return Some(Evaluation::null(returns).with_errors(inner.errors()));
    }
    let folded = builtin
        .and_then(|builtin| {
            fold_builtin(builtin, core::slice::from_ref(inner), returns.clone(), context)
        })
        .unwrap_or_else(|| {
            // `||/` reads a `numeric` as `double precision`, which may
            // overflow.
            let read = Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE)
                .when(op == UnaryOperator::PGCubeRoot && scalar == ScalarType::Numeric);
            Evaluation::new(returns, inner.may_be_null(), read, Values::Unlisted(Unlisted::any()))
        });
    let raises = inner.errors() | folded.errors();
    Some(folded.with_errors(raises))
}

/// Whether a `numeric` quotient may pass the largest `numeric`, as a dividend
/// over the smallest nonzero `numeric` divisor does. A nonzero integer
/// divisor shrinks the dividend, and an integer dividend is too small to
/// overflow over any divisor.
fn quotient_may_overflow(
    dividend_type: &ScalarType,
    dividend: &Interval<PgNumeric>,
    divisor_type: &ScalarType,
) -> bool {
    if matches!(dividend_type, ScalarType::Integer(_))
        || matches!(divisor_type, ScalarType::Integer(_))
    {
        return false;
    }
    let dividend = finite_bounds(dividend);
    [dividend.low, dividend.high].iter().any(|bound| {
        match bound {
            Bound::Included(value) | Bound::Excluded(value) => {
                PgNumeric::parse("1e-16383")
                    .and_then(|smallest| value.checked_div(&smallest))
                    .is_err()
            }
            Bound::Unbounded => true,
        }
    })
}

/// The display scales of finite numeric arithmetic results.
pub(super) fn numeric_scale(
    operator: &BinaryOperator,
    left: &Interval<u32>,
    right: &Interval<u32>,
) -> Interval<u32> {
    let combine = match operator {
        BinaryOperator::Plus | BinaryOperator::Minus | BinaryOperator::Modulo => u32::max,
        BinaryOperator::Multiply => |left: u32, right: u32| left.saturating_add(right).min(16_383),
        _ => return Interval::unbounded(),
    };
    let low = |bound: &Bound<u32>| {
        match bound {
            Bound::Included(value) => *value,
            Bound::Excluded(value) => value.saturating_add(1),
            Bound::Unbounded => 0,
        }
    };
    let high = |bound: &Bound<u32>| {
        match bound {
            Bound::Included(value) => Some(*value),
            Bound::Excluded(value) => Some(value.saturating_sub(1)),
            Bound::Unbounded => None,
        }
    };
    Interval {
        low: Bound::Included(combine(low(&left.low), low(&right.low))),
        high: match (high(&left.high), high(&right.high)) {
            (Some(left), Some(right)) => Bound::Included(combine(left, right)),
            _ => Bound::Unbounded,
        },
    }
}

/// The display scale written by a finite numeric input.
pub(crate) fn literal_numeric_scale(text: &str) -> Interval<u32> {
    let text = text.trim();
    let (mantissa, exponent) = text.split_once(['e', 'E']).unwrap_or((text, "0"));
    let negative_exponent = exponent.starts_with('-');
    let exponent = exponent.bytes().filter(u8::is_ascii_digit).fold(0_i64, |value, digit| {
        value.saturating_mul(10).saturating_add(i64::from(digit - b'0'))
    });
    if !mantissa.bytes().any(|byte| byte.is_ascii_digit()) {
        return Interval::unbounded();
    }
    let fraction = mantissa
        .split_once('.')
        .map_or(0, |(_, fraction)| fraction.bytes().filter(u8::is_ascii_digit).count());
    let fraction = i64::try_from(fraction).unwrap_or(i64::MAX);
    let scale = if negative_exponent {
        fraction.saturating_add(exponent)
    } else {
        fraction.saturating_sub(exponent)
    };
    u32::try_from(scale.max(0)).map_or_else(|_| Interval::unbounded(), Interval::point)
}

type Float8Operation = fn(PgFloat8, PgFloat8) -> Result<PgFloat8, Float8Error>;
const FLOAT8_OPERATIONS: [(BinaryOperator, Float8Operation); 4] = [
    (BinaryOperator::Plus, PgFloat8::checked_add),
    (BinaryOperator::Minus, PgFloat8::checked_sub),
    (BinaryOperator::Multiply, PgFloat8::checked_mul),
    (BinaryOperator::Divide, PgFloat8::checked_div),
];

/// The fold of `left op right` into the `double precision` `ty` when both
/// operands are constants, an integer or `numeric` operand read as `double
/// precision` first, and `None` for another type or a non-constant operand.
fn fold_float8<C: Context>(
    left: &Evaluation<C::Type>,
    op: &BinaryOperator,
    right: &Evaluation<C::Type>,
    ty: Option<&Type<C::Type>>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    if !scalar::is_double_precision(ty, context) {
        return None;
    }
    let (_, operation) = FLOAT8_OPERATIONS.iter().find(|(candidate, _)| candidate == op)?;
    let (Some(left_value), Some(right_value)) = (left.constant(), right.constant()) else {
        return None;
    };
    let operands = scalar::float8(left_value, left.ty(), context)
        .and_then(|left| Ok((left, scalar::float8(right_value, right.ty(), context)?)));
    match operands {
        Ok((left, right)) => {
            Some(operation(left, right).map_or_else(
                |error| {
                    let errors = Errors::worded(error.sqlstate(), error);
                    Evaluation::failing(ty.cloned(), errors)
                },
                |value| Evaluation::known(PgValue::Float8(value), ty.cloned()),
            ))
        }
        Err(errors) => errors.map(|errors| Evaluation::failing(ty.cloned(), errors)),
    }
}

/// Whether every number of the set is zero, which leaves out `NaN`.
fn is_always_zero(values: &Values) -> bool {
    number_bounds(values) == Interval::point(PgNumeric::from(0_i64))
}

/// `left / 0` or `left % 0` of type `ty`, which raises `division by zero`
/// on a dividend that is not `NULL`, save a `NaN` one, which answers `nan`.
fn zero_divisor<Handle: Clone + Ord + core::fmt::Debug>(
    left: &Evaluation<Handle>,
    ty: Option<Type<Handle>>,
    nan: PgValue,
    null: bool,
    raises: Errors,
) -> Evaluation<Handle> {
    let is_nan = |value: &PgValue| {
        match value {
            PgValue::Numeric(number) => number.is_nan(),
            PgValue::Float8(float) => float.value().is_nan(),
            _ => false,
        }
    };
    let divides = match left.values() {
        Values::Listed(listed) => !listed.iter().all(is_nan),
        Values::Unlisted(_) => true,
    };
    let values =
        if left.may_be(&nan) { Values::Listed(BTreeSet::from([nan])) } else { Values::none() };
    Evaluation::reading(ty, null, raises | division_by_zero().when(divides), values)
}

/// The error of a division by zero.
fn division_by_zero() -> Errors {
    Errors::worded(pg::DIVISION_BY_ZERO, "division by zero")
}

/// Whether the reading knows every arithmetic operator PostgreSQL has for
/// the type, an array and an enum having none.
fn modelled(ty: &ScalarType) -> bool {
    matches!(
        ty,
        ScalarType::Boolean
            | ScalarType::Integer(_)
            | ScalarType::Numeric
            | ScalarType::Float
            | ScalarType::Text(_)
            | ScalarType::Date
            | ScalarType::Timestamp
            | ScalarType::Enum
            | ScalarType::Array
    )
}

/// Whether PostgreSQL has the arithmetic operator `op` for the pair of
/// types. Every number pair has the four operations and `%` save for
/// `double precision`. The `date` and `timestamp` pairs `date_days` and
/// `datetime_arithmetic` read are handled before this question is asked.
fn arithmetic_has_operator(left: &ScalarType, op: &BinaryOperator, right: &ScalarType) -> bool {
    let numeric = |ty: &ScalarType| ty.is_number() || *ty == ScalarType::Float;
    numeric(left)
        && numeric(right)
        && (*op != BinaryOperator::Modulo
            || (*left != ScalarType::Float && *right != ScalarType::Float))
}

/// The day counts of every `left - right` pair of listed dates, with what a
/// pair raises, as one with an infinite date does.
fn date_day_differences(
    lefts: &BTreeSet<PgValue>,
    rights: &BTreeSet<PgValue>,
) -> (BTreeSet<PgValue>, Errors) {
    let mut raises = Errors::default();
    let mut differences = BTreeSet::new();
    for left in lefts.iter().filter_map(PgValue::as_date) {
        for right in rights.iter().filter_map(PgValue::as_date) {
            match left.days_since(right) {
                Ok(days) => {
                    differences.insert(PgValue::Integer(i64::from(days)));
                }
                Err(error) => raises |= Errors::worded(error.sqlstate(), error),
            }
        }
    }
    (differences, raises)
}

/// `date ± integer`, `integer + date` and `date - date`, which PostgreSQL
/// reads with the integer as a count of days. PostgreSQL has these operators
/// for `integer` alone (a `smallint` widens to it), so `bigint` and
/// `timestamp` with an integer raise.
fn date_days<C: Context>(
    left: &Evaluation<C::Type>,
    right: &Evaluation<C::Type>,
    op: &BinaryOperator,
    null: bool,
    raises: Errors,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let integer_type = Type::Builtin(BuiltinType::Integer);
    let no_operator = |ty| {
        let refused = crate::refusal::operator(pg::UNDEFINED_FUNCTION, left, op, right, context);
        Some(refused.with_type(Type::Builtin(ty)))
    };
    match (left.scalar(context), right.scalar(context)) {
        (ScalarType::Date, ScalarType::Date) if *op == BinaryOperator::Minus => {
            return Some(match (left.values(), right.values()) {
                (Values::Listed(lefts), Values::Listed(rights)) => {
                    let (differences, differing) = date_day_differences(lefts, rights);
                    Evaluation::reading(
                        integer_type,
                        null,
                        raises | differing,
                        Values::Listed(differences),
                    )
                }
                // Either date may be infinite, which raises.
                _ => {
                    Evaluation::reading(
                        integer_type,
                        null,
                        raises | Raises::Only(pg::DATETIME_FIELD_OVERFLOW),
                        Values::Unlisted(Unlisted::any()),
                    )
                }
            });
        }
        (ScalarType::Timestamp, ScalarType::Integer(_))
        | (ScalarType::Integer(_), ScalarType::Timestamp) => {
            return no_operator(BuiltinType::Timestamp(None));
        }
        (ScalarType::Date, ScalarType::Integer(IntegerType::Bigint))
        | (ScalarType::Integer(IntegerType::Bigint), ScalarType::Date) => {
            return no_operator(BuiltinType::Date);
        }
        _ => {}
    }
    let (temporal, integer, sign) = match (left.scalar(context), right.scalar(context), op) {
        (ScalarType::Date, ScalarType::Integer(_), BinaryOperator::Plus) => (left, right, 1),
        (ScalarType::Date, ScalarType::Integer(_), BinaryOperator::Minus) => (left, right, -1),
        (ScalarType::Integer(_), ScalarType::Date, BinaryOperator::Plus) => (right, left, 1),
        (ScalarType::Date, ScalarType::Integer(_), _)
        | (ScalarType::Integer(_), ScalarType::Date, _) => {
            return no_operator(BuiltinType::Date);
        }
        _ => return None,
    };
    let (Values::Listed(dates), Values::Listed(days)) = (temporal.values(), integer.values())
    else {
        // A shifted date may leave the date range, which raises, and a finite
        // date stays finite.
        let date = Type::Builtin(BuiltinType::Date);
        let values = Values::Unlisted(Unlisted::over(Some(&date), &[temporal]));
        return Some(Evaluation::reading(
            date,
            null,
            raises | Raises::Only(pg::DATETIME_FIELD_OVERFLOW),
            values,
        ));
    };
    let mut values = BTreeSet::new();
    let mut raises = raises;
    // A listed integer may hold the same day count as a numeric value, which
    // still shifts the date but cannot be folded here. An `integer` or
    // `smallint` operand lists `int4` values.
    let mut misfitted = false;
    let day_count = |datum: &PgValue| {
        match datum {
            PgValue::Integer(days) => i32::try_from(*days).ok(),
            _ => None,
        }
    };
    for date in dates {
        for shift in days {
            let (PgValue::Date(date), Some(shift)) = (date, day_count(shift)) else {
                misfitted = true;
                continue;
            };
            let shifted =
                if sign < 0 { date.checked_sub_days(shift) } else { date.checked_add_days(shift) };
            match shifted {
                Ok(shifted) => {
                    values.insert(PgValue::Date(shifted));
                }
                Err(error) => raises |= Errors::worded(error.sqlstate(), error),
            }
        }
    }
    let date = Type::Builtin(BuiltinType::Date);
    let values = if misfitted {
        Values::Unlisted(Unlisted::over(Some(&date), &[temporal]))
    } else {
        Values::Listed(values)
    };
    Some(Evaluation::reading(date, null, raises, values))
}

/// The operand kinds of PostgreSQL's datetime and `interval` operators.
#[derive(Clone, Copy)]
enum Datetime {
    Date,
    Time,
    TimeTz,
    Timestamp,
    TimestampTz,
    Interval,
    /// A number, which scales an `interval` as a `double precision`.
    Number,
}

impl Datetime {
    /// The kind of the type of `side`, read through its domains.
    fn of<C: Context>(side: &Evaluation<C::Type>, context: &C) -> Option<Self> {
        match side.ty()?.base(context).builtin()? {
            BuiltinType::Date => Some(Self::Date),
            BuiltinType::Time(_) => Some(Self::Time),
            BuiltinType::TimeTz(_) => Some(Self::TimeTz),
            BuiltinType::Timestamp(_) => Some(Self::Timestamp),
            BuiltinType::TimestampTz(_) => Some(Self::TimestampTz),
            BuiltinType::Interval(_) => Some(Self::Interval),
            BuiltinType::Smallint
            | BuiltinType::Integer
            | BuiltinType::Bigint
            | BuiltinType::Real
            | BuiltinType::DoublePrecision
            | BuiltinType::Numeric(_) => Some(Self::Number),
            _ => None,
        }
    }

    /// The type of PostgreSQL's operator `left op right`, `None` where it
    /// has none and for the `date - date` that counts days. A `date` meeting
    /// a `timestamp` reads as one, and a `date` or `timestamp` meeting a
    /// `timestamptz` reads as a `timestamptz`.
    fn result(left: Self, op: &BinaryOperator, right: Self) -> Option<BuiltinType> {
        use BinaryOperator::{Divide, Minus, Multiply, Plus};
        use Datetime::{Date, Interval, Number, Time, TimeTz, Timestamp, TimestampTz};
        Some(match (left, op, right) {
            (Date, Minus, Timestamp | TimestampTz)
            | (Timestamp | TimestampTz, Minus, Date | Timestamp | TimestampTz)
            | (Time, Minus, Time)
            | (Interval, Plus | Minus, Interval)
            | (Number, Multiply, Interval)
            | (Interval, Multiply | Divide, Number) => {
                BuiltinType::Interval(IntervalTypmod::UNMODIFIED)
            }
            (Date | Timestamp, Plus | Minus, Interval)
            | (Interval, Plus, Date | Timestamp)
            | (Date, Plus, Time)
            | (Time, Plus, Date) => BuiltinType::Timestamp(None),
            (TimestampTz, Plus | Minus, Interval)
            | (Interval, Plus, TimestampTz)
            | (Date, Plus, TimeTz)
            | (TimeTz, Plus, Date) => BuiltinType::TimestampTz(None),
            (Time, Plus | Minus, Interval) | (Interval, Plus, Time) => BuiltinType::Time(None),
            (TimeTz, Plus | Minus, Interval) | (Interval, Plus, TimeTz) => {
                BuiltinType::TimeTz(None)
            }
            _ => return None,
        })
    }
}

/// The difference of two datetimes and the shift of one by an `interval`,
/// folded over every pair of listed values, `None` for another pair of
/// types.
fn datetime_arithmetic<C: Context>(
    left: &Evaluation<C::Type>,
    op: &BinaryOperator,
    right: &Evaluation<C::Type>,
    null: bool,
    raises: Errors,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let result = Datetime::result(Datetime::of(left, context)?, op, Datetime::of(right, context)?)?;
    let ty = Type::Builtin(result);
    // The operators are strict.
    if left.is_always_null() || right.is_always_null() {
        return Some(Evaluation::null(ty).with_errors(raises));
    }
    // An infinity, a value near the end of the range or a shift through the
    // session `TimeZone` may raise, and finite operands answer a finite value.
    let open = |ty: Type<C::Type>| {
        let values = Unlisted::over(Some(&ty), &[left, right]);
        Some(Evaluation::new(ty, null, Raises::Any, Values::Unlisted(values)))
    };
    let (Values::Listed(lefts), Values::Listed(rights)) = (left.values(), right.values()) else {
        return open(ty);
    };
    // A shift of a `timestamptz` by an `interval` without months or days
    // reads every zone alike.
    let zone = matches!(result, BuiltinType::TimestampTz(_))
        .then(|| PgTimeZone::parse("GMT").ok())
        .flatten();
    let mut values = BTreeSet::new();
    let mut raises = raises;
    for left in lefts {
        for right in rights {
            match fold_datetime(left, op, right, zone.as_ref()) {
                Ok(value) => {
                    values.insert(value);
                }
                Err(Some(errors)) => raises |= errors,
                Err(None) => return open(ty),
            }
        }
    }
    Some(Evaluation::reading(ty, null, raises, Values::Listed(values)))
}

/// The fold of `left op right` over two datetimes or a datetime and an
/// `interval`, `Err` with what it raises, or `Err(None)` when it
/// reads the session `TimeZone`, which a `timestamptz` shift by months or
/// days and a `timestamptz` meeting another datetime type do. `zone` stands
/// for any zone.
fn fold_datetime(
    left: &PgValue,
    op: &BinaryOperator,
    right: &PgValue,
    zone: Option<&PgTimeZone>,
) -> Result<PgValue, Option<Errors>> {
    let raised = |error: ShiftError| Some(Errors::worded(error.sqlstate(), error));
    // A date past the `timestamp` range raises.
    let timestamp = |datetime: &PgValue| {
        datetime.as_timestamp().ok_or_else(|| {
            let error = DateArithmeticError::DateOutOfRangeForTimestamp;
            Some(Errors::worded(error.sqlstate(), error))
        })
    };
    let difference = |later: PgTimestamp, earlier: PgTimestamp| {
        PgInterval::timestamp_difference(later, earlier).map(PgValue::Interval).map_err(raised)
    };
    let shifted = |at: Result<PgTimestamp, _>| at.map(PgValue::Timestamp).map_err(raised);
    let any_zone = |shift: &PgInterval| {
        zone.filter(|_| !shift.is_finite() || (shift.months == 0 && shift.days == 0)).ok_or(None)
    };
    let instant = |at: Result<_, _>| at.map(PgValue::TimestampTz).map_err(raised);
    match (left, op, right) {
        (
            PgValue::Date(_) | PgValue::Timestamp(_),
            BinaryOperator::Minus,
            PgValue::Date(_) | PgValue::Timestamp(_),
        ) => difference(timestamp(left)?, timestamp(right)?),
        (PgValue::TimestampTz(later), BinaryOperator::Minus, PgValue::TimestampTz(earlier)) => {
            PgInterval::timestamptz_difference(*later, *earlier)
                .map(PgValue::Interval)
                .map_err(raised)
        }
        (
            at @ (PgValue::Date(_) | PgValue::Timestamp(_)),
            BinaryOperator::Plus,
            PgValue::Interval(shift),
        )
        | (
            PgValue::Interval(shift),
            BinaryOperator::Plus,
            at @ (PgValue::Date(_) | PgValue::Timestamp(_)),
        ) => shifted(shift.add_to_timestamp(timestamp(at)?)),
        (
            at @ (PgValue::Date(_) | PgValue::Timestamp(_)),
            BinaryOperator::Minus,
            PgValue::Interval(shift),
        ) => shifted(shift.subtract_from_timestamp(timestamp(at)?)),
        (PgValue::TimestampTz(at), BinaryOperator::Plus, PgValue::Interval(shift))
        | (PgValue::Interval(shift), BinaryOperator::Plus, PgValue::TimestampTz(at)) => {
            instant(shift.add_to_timestamptz(*at, any_zone(shift)?))
        }
        (PgValue::TimestampTz(at), BinaryOperator::Minus, PgValue::Interval(shift)) => {
            instant(shift.subtract_from_timestamptz(*at, any_zone(shift)?))
        }
        _ => Err(None),
    }
}

/// The fold of a constant arithmetic operation, `Err` with what it raises,
/// or `Err(None)` when it is undecided.
fn fold_arithmetic(
    left: &PgValue,
    op: &BinaryOperator,
    right: &PgValue,
    category: ScalarType,
) -> Result<PgValue, Option<Errors>> {
    let undecided = || Some(Errors::from(Raises::Any));
    let out_of_range = || {
        let message = crate::refusal::out_of_range(category);
        Some(Errors::new(pg::NUMERIC_VALUE_OUT_OF_RANGE, message))
    };
    if let (PgValue::Integer(a), PgValue::Integer(b)) = (left, right) {
        let (a, b) = (i128::from(*a), i128::from(*b));
        if b == 0 && matches!(op, BinaryOperator::Divide | BinaryOperator::Modulo) {
            return Err(Some(division_by_zero()));
        }
        // Two `i64` operands never overflow `i128`.
        let result = match op {
            BinaryOperator::Plus => a + b,
            BinaryOperator::Minus => a - b,
            BinaryOperator::Multiply => a * b,
            BinaryOperator::Divide => a / b,
            BinaryOperator::Modulo => a % b,
            _ => return Err(undecided()),
        };
        let (lo, hi) = category.integer_bounds().unwrap_or((i64::MIN, i64::MAX));
        if result < i128::from(lo) || result > i128::from(hi) {
            return Err(out_of_range());
        }
        Ok(PgValue::Integer(i64::try_from(result).map_err(|_| out_of_range())?))
    } else {
        let left = left.as_numeric().ok_or_else(undecided)?;
        let right = right.as_numeric().ok_or_else(undecided)?;
        let result = match op {
            BinaryOperator::Plus => left.checked_add(&right),
            BinaryOperator::Minus => left.checked_sub(&right),
            BinaryOperator::Multiply => left.checked_mul(&right),
            BinaryOperator::Divide => left.checked_div(&right),
            BinaryOperator::Modulo => left.checked_rem(&right),
            _ => return Err(None),
        }
        .map_err(|error| Some(Errors::worded(error.sqlstate(), error)))?;
        Ok(PgValue::Numeric(result))
    }
}

/// The values the interval arithmetic of `op` keeps, with the errors `raises`
/// it adds to.
fn interval_values(
    op: &BinaryOperator,
    ty: &ScalarType,
    left: &Interval<PgNumeric>,
    right: &Interval<PgNumeric>,
    raises: Errors,
) -> (Values, Errors) {
    let (left, right) = (&finite_bounds(left), &finite_bounds(right));
    let mut values = Values::Unlisted(Unlisted::any());
    let mut raises = raises;
    let mut error0 = false;
    let division_by_zero = Raises::Only(pg::DIVISION_BY_ZERO);
    let interval = match op {
        BinaryOperator::Plus => Some(interval_add(left, right, &mut error0)),
        BinaryOperator::Minus => Some(interval_sub(left, right, &mut error0)),
        BinaryOperator::Multiply => Some(interval_mul(left, right, &mut error0)),
        BinaryOperator::Divide => {
            if interval_contains_zero(right) {
                // The divisor's interval is not split at zero, so the integer
                // type's minimum over -1 may overflow.
                raises |= division_by_zero
                    | Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE)
                        .when(matches!(ty, ScalarType::Integer(_)));
                None
            } else {
                Some(interval_div(left, right, &mut error0))
            }
        }
        BinaryOperator::Modulo => {
            if interval_contains_zero(right) {
                raises |= division_by_zero;
            }
            None
        }
        _ => None,
    };
    // A `numeric` sum, difference or product whose interval is unbounded,
    // past an operand's or where a bound overflowed, may overflow.
    if *ty == ScalarType::Numeric
        && matches!(op, BinaryOperator::Plus | BinaryOperator::Minus | BinaryOperator::Multiply)
        && interval.as_ref().is_none_or(reaches_unbounded)
    {
        raises |= Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE);
    }
    if let Some(mut interval) = interval {
        if matches!(ty, ScalarType::Integer(_)) {
            interval = integer_result_interval(&interval);
        } else if matches!(left.high, Bound::Unbounded) || matches!(right.high, Bound::Unbounded) {
            // A `numeric` operand unbounded above may be `NaN` or
            // `Infinity`, which make the result `NaN`, above every number.
            interval.high = Bound::Unbounded;
        }
        if let ScalarType::Integer(target) = ty {
            let (lo, hi) = target.range().into_inner();
            let (min, max) = (PgNumeric::from(lo), PgNumeric::from(hi));
            // The result overflows when it admits a value the type cannot
            // hold, past either end of the range.
            let below = Interval { low: Bound::Unbounded, high: Bound::Excluded(min) };
            let above = Interval { low: Bound::Excluded(max), high: Bound::Unbounded };
            if !intervals_disjoint(&interval, &below) || !intervals_disjoint(&interval, &above) {
                raises |= Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE);
            }
        }
        let (low, high) = (interval.low, interval.high);
        values = Values::Unlisted(Unlisted {
            excluded: BTreeSet::new(),
            numbers: Interval { low, high },
            length: Interval::unbounded(),
        });
    } else if matches!(op, BinaryOperator::Divide | BinaryOperator::Modulo) {
        // The divisor may be zero; the values are undecided.
    } else {
        raises = Raises::Any.into();
    }
    (values, raises)
}

/// The interval with a `NaN` or infinite bound widened to unbounded, which
/// keeps the bound arithmetic to finite values.
fn finite_bounds(interval: &Interval<PgNumeric>) -> Interval<PgNumeric> {
    let finite = |bound: &Bound<PgNumeric>| {
        match bound {
            Bound::Included(value) | Bound::Excluded(value)
                if value.is_nan() || value.is_infinite() =>
            {
                Bound::Unbounded
            }
            bound => bound.clone(),
        }
    };
    Interval { low: finite(&interval.low), high: finite(&interval.high) }
}

/// Whether either end of the interval is unbounded.
fn reaches_unbounded(interval: &Interval<PgNumeric>) -> bool {
    matches!(interval.low, Bound::Unbounded) || matches!(interval.high, Bound::Unbounded)
}

/// The interval of `left + right`.
fn interval_add(
    left: &Interval<PgNumeric>,
    right: &Interval<PgNumeric>,
    error: &mut bool,
) -> Interval<PgNumeric> {
    Interval {
        low: add_bound(&left.low, &right.low, error),
        high: add_bound(&left.high, &right.high, error),
    }
}

/// The interval of `left - right`.
fn interval_sub(
    left: &Interval<PgNumeric>,
    right: &Interval<PgNumeric>,
    error: &mut bool,
) -> Interval<PgNumeric> {
    Interval {
        low: add_bound(&left.low, &neg_bound(&right.high), error),
        high: add_bound(&left.high, &neg_bound(&right.low), error),
    }
}

/// The bound `a + b`, unbounded when either is, open when either is open.
fn add_bound(a: &Bound<PgNumeric>, b: &Bound<PgNumeric>, error: &mut bool) -> Bound<PgNumeric> {
    match (a, b) {
        (Bound::Unbounded, _) | (_, Bound::Unbounded) => Bound::Unbounded,
        (
            va @ (Bound::Included(_) | Bound::Excluded(_)),
            vb @ (Bound::Included(_) | Bound::Excluded(_)),
        ) => {
            let open = matches!(a, Bound::Excluded(_)) || matches!(b, Bound::Excluded(_));
            let (va, vb) = (bound_number(va), bound_number(vb));
            if let Ok(sum) = va.checked_add(&vb) {
                if open { Bound::Excluded(sum) } else { Bound::Included(sum) }
            } else {
                *error = true;
                Bound::Unbounded
            }
        }
    }
}

/// The value a finite bound stands at, `zero` for the unbounded bound.
fn bound_number(bound: &Bound<PgNumeric>) -> PgNumeric {
    match bound {
        Bound::Included(value) | Bound::Excluded(value) => value.clone(),
        Bound::Unbounded => PgNumeric::from(0_i64),
    }
}

/// The interval of `left * right`, widened to the unbounded when a factor
/// is unbounded at either end, since it then reaches every size, an
/// infinity times zero included.
fn interval_mul(
    left: &Interval<PgNumeric>,
    right: &Interval<PgNumeric>,
    error: &mut bool,
) -> Interval<PgNumeric> {
    corner_interval(left, right, error, |a, b| a.checked_mul(b).ok())
}

/// The interval of a binary operation whose extremes over two bounded
/// intervals lie at their corners, widened to the unbounded when a side is
/// unbounded at either end. A corner whose result overflows widens the end
/// its sign falls on, which is the sign of a product or a quotient.
fn corner_interval(
    left: &Interval<PgNumeric>,
    right: &Interval<PgNumeric>,
    error: &mut bool,
    operation: impl Fn(&PgNumeric, &PgNumeric) -> Option<PgNumeric>,
) -> Interval<PgNumeric> {
    if reaches_unbounded(left) || reaches_unbounded(right) {
        return Interval::unbounded();
    }
    let corners = [
        (left.low.clone(), right.low.clone()),
        (left.low.clone(), right.high.clone()),
        (left.high.clone(), right.low.clone()),
        (left.high.clone(), right.high.clone()),
    ];
    let mut low: Option<(PgNumeric, bool)> = None;
    let mut high: Option<(PgNumeric, bool)> = None;
    let (mut low_overflow, mut high_overflow) = (false, false);
    for (a, b) in corners {
        let (first, first_open) = unbind(a);
        let (second, second_open) = unbind(b);
        if let Some(result) = operation(&first, &second) {
            let open = first_open || second_open;
            if low.as_ref().is_none_or(|(min, _)| result < *min) {
                low = Some((result.clone(), open));
            }
            if high.as_ref().is_none_or(|(max, _)| result > *max) {
                high = Some((result, open));
            }
        } else {
            // The corner's result overflows, and its sign is still known, so
            // widen the end that holds it.
            *error = true;
            if (first < PgNumeric::from(0_i64)) == (second < PgNumeric::from(0_i64)) {
                high_overflow = true;
            } else {
                low_overflow = true;
            }
        }
    }
    match (low, high) {
        (Some((low, open)), Some((high, high_open))) => {
            Interval {
                low: if low_overflow {
                    Bound::Unbounded
                } else if open {
                    Bound::Excluded(low)
                } else {
                    Bound::Included(low)
                },
                high: if high_overflow {
                    Bound::Unbounded
                } else if high_open {
                    Bound::Excluded(high)
                } else {
                    Bound::Included(high)
                },
            }
        }
        _ => Interval::unbounded(),
    }
}

/// The bound apart from its openness.
fn unbind(bound: Bound<PgNumeric>) -> (PgNumeric, bool) {
    match bound {
        Bound::Included(value) => (value, false),
        Bound::Excluded(value) => (value, true),
        Bound::Unbounded => (PgNumeric::from(0_i64), false),
    }
}

/// The interval of `left / right`, `right` known not to contain zero,
/// widened to the unbounded when a side is unbounded at either end.
fn interval_div(
    left: &Interval<PgNumeric>,
    right: &Interval<PgNumeric>,
    error: &mut bool,
) -> Interval<PgNumeric> {
    corner_interval(left, right, error, |a, b| a.checked_div(b).ok())
}

/// The interval widened to hold the integer results of the division over
/// it, for an integer result type, widening an unrepresentable bound to the
/// unbounded to keep the interval sound.
fn integer_result_interval(interval: &Interval<PgNumeric>) -> Interval<PgNumeric> {
    let (low, high) = (interval.low.clone(), interval.high.clone());
    let lo = match low {
        Bound::Unbounded => Bound::Unbounded,
        Bound::Included(value) => floor_number(&value).map_or(Bound::Unbounded, Bound::Included),
        // the first integer strictly above `value`
        Bound::Excluded(value) => {
            floor_number(&value)
                .and_then(|floored| floored.checked_add(&PgNumeric::from(1)).ok())
                .map_or(Bound::Unbounded, Bound::Included)
        }
    };
    let hi = match high {
        Bound::Unbounded => Bound::Unbounded,
        Bound::Included(value) => ceil_number(&value).map_or(Bound::Unbounded, Bound::Included),
        // the last integer strictly below `value`
        Bound::Excluded(value) => {
            ceil_number(&value)
                .and_then(|ceiled| ceiled.checked_sub(&PgNumeric::from(1)).ok())
                .map_or(Bound::Unbounded, Bound::Included)
        }
    };
    Interval { low: lo, high: hi }
}

/// The largest integer at or below `value`, or `None` when that integer is
/// past the representable range.
fn floor_number(value: &PgNumeric) -> Option<PgNumeric> {
    value.clone().floor().ok()
}

/// The smallest integer at or above `value`, or `None` when that integer is
/// past the representable range.
fn ceil_number(value: &PgNumeric) -> Option<PgNumeric> {
    value.clone().ceil().ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_context::ColumnContext;

    #[test]
    fn open_display_scale_bounds_exclude_their_endpoints() {
        let scales = Interval { low: Bound::Excluded(1), high: Bound::Excluded(4) };
        assert_eq!(
            numeric_scale(&BinaryOperator::Multiply, &scales, &Interval::point(2)),
            Interval { low: Bound::Included(4), high: Bound::Included(5) },
        );
        assert_eq!(
            numeric_scale(&BinaryOperator::Plus, &scales, &Interval::point(2)),
            Interval { low: Bound::Included(2), high: Bound::Included(3) },
        );
    }

    fn number(text: &str) -> PgNumeric {
        PgNumeric::parse(text).expect("a number")
    }

    fn known_int(value: i64, width: IntegerType) -> Evaluation {
        Evaluation::known(
            PgValue::Integer(value),
            Some(Type::Builtin(match width {
                IntegerType::Smallint => BuiltinType::Smallint,
                IntegerType::Integer => BuiltinType::Integer,
                IntegerType::Bigint => BuiltinType::Bigint,
            })),
        )
    }

    fn known_number(text: &str) -> Evaluation {
        Evaluation::known(
            PgValue::Numeric(number(text)),
            Some(Type::Builtin(BuiltinType::Numeric(None))),
        )
    }

    fn known_date(text: &str) -> Evaluation {
        let date = sql_values::postgres::parse_date(text).expect("a date");
        Evaluation::known(PgValue::Date(date), Some(Type::Builtin(BuiltinType::Date)))
    }

    /// The evaluation whose numbers lie between two bounds.
    fn unlisted(ty: Option<Type>, low: &str, high: &str) -> Evaluation {
        Evaluation::new(
            ty,
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval {
                    low: Bound::Included(number(low)),
                    high: Bound::Included(number(high)),
                },
                length: Interval::unbounded(),
            }),
        )
    }

    /// The numbers an unlisted value set lies in.
    fn values_numbers(values: &Values) -> Interval<PgNumeric> {
        match values {
            Values::Unlisted(unlisted) => unlisted.numbers.clone(),
            Values::Listed(listed) => {
                let mut values =
                    listed.iter().map(|value| value.as_numeric().expect("a numeric value").clone());
                let low = values.next().expect("a value");
                let high = values.fold(low.clone(), Ord::max);
                Interval { low: Bound::Included(low), high: Bound::Included(high) }
            }
        }
    }

    /// The numbers a result's unlisted values lie in.
    fn result_numbers(result: &Evaluation) -> Interval<PgNumeric> {
        values_numbers(result.values())
    }

    /// The one value a constant pair folds to.
    fn folded(left: &Evaluation, op: &BinaryOperator, right: &Evaluation) -> PgValue {
        arithmetic(left, op, right, &ColumnContext::new())
            .constant()
            .expect("a fold to a single value")
            .clone()
    }

    /// A raising result of the right type.
    fn raised(result: &Evaluation, ty: Option<&Type>) {
        assert_eq!(result.ty(), ty);
        assert!(result.may_raise());
    }

    /// Float operands that are not both constants stay unknown, and may
    /// overflow or divide by zero.
    #[test]
    fn float_pairs_of_columns_stay_unknown() {
        let float = Evaluation::new(
            Some(Type::Builtin(BuiltinType::DoublePrecision)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let result = arithmetic(&float, &BinaryOperator::Plus, &float, &ColumnContext::new());
        assert_eq!(result.ty().cloned(), Some(Type::Builtin(BuiltinType::DoublePrecision)));
        assert!(result.may_raise());
        let one = known_int(1, IntegerType::Integer);
        assert!(
            arithmetic(&one, &BinaryOperator::Divide, &float, &ColumnContext::new()).may_raise()
        );
    }

    /// A `numeric` widens to `double precision` before the operator reads a
    /// `NULL` side, and may overflow it.
    #[test]
    fn a_numeric_widening_may_raise_beside_a_null_float() {
        let numeric = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let null = Evaluation::null(Some(Type::Builtin(BuiltinType::DoublePrecision)));
        let result = arithmetic(&numeric, &BinaryOperator::Multiply, &null, &ColumnContext::new());
        assert!(result.may_be_null());
        assert!(result.may_raise());
        let null_numeric = Evaluation::null(Some(Type::Builtin(BuiltinType::Numeric(None))));
        assert!(
            !arithmetic(&null_numeric, &BinaryOperator::Multiply, &null, &ColumnContext::new())
                .may_raise()
        );
    }

    /// A pair PostgreSQL has no operator for raises, on every operator.
    #[test]
    fn operator_less_pairs_raise() {
        let date = known_date("2020-01-01");
        for op in [
            BinaryOperator::Plus,
            BinaryOperator::Multiply,
            BinaryOperator::Divide,
            BinaryOperator::Modulo,
        ] {
            let result = arithmetic(&date, &op, &date, &ColumnContext::new());
            raised(&result, None);
        }
        // `date + float` has no operator either
        let float = Evaluation::new(
            Some(Type::Builtin(BuiltinType::DoublePrecision)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        raised(&arithmetic(&date, &BinaryOperator::Plus, &float, &ColumnContext::new()), None);
        let text = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        // Neither `int4 + text` nor `text + text` has an operator
        raised(
            &arithmetic(
                &known_int(1, IntegerType::Integer),
                &BinaryOperator::Plus,
                &text,
                &ColumnContext::new(),
            ),
            None,
        );
        raised(&arithmetic(&text, &BinaryOperator::Plus, &text, &ColumnContext::new()), None);
        // Two `timestamp`s have no operator between them
        let timestamp = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Timestamp(None))),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        raised(
            &arithmetic(&timestamp, &BinaryOperator::Plus, &timestamp, &ColumnContext::new()),
            None,
        );
        let boolean = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Boolean)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        raised(
            &arithmetic(
                &boolean,
                &BinaryOperator::Plus,
                &known_int(1, IntegerType::Integer),
                &ColumnContext::new(),
            ),
            None,
        );
        // `double precision` has no `%`
        raised(
            &arithmetic(
                &float,
                &BinaryOperator::Modulo,
                &known_int(2, IntegerType::Integer),
                &ColumnContext::new(),
            ),
            None,
        );
    }

    /// PostgreSQL picks the operator from the operand types before it reads
    /// a value, so a typed `NULL` without one raises, as
    /// `NULL::date + '2020-01-01'::date` does.
    #[test]
    fn operator_less_pairs_raise_whatever_their_values() {
        let date = Evaluation::null(Some(Type::Builtin(BuiltinType::Date)));
        raised(
            &arithmetic(
                &date,
                &BinaryOperator::Plus,
                &known_date("2020-01-01"),
                &ColumnContext::new(),
            ),
            None,
        );
    }

    /// An untyped `NULL` resolves against a number, as `NULL + 1` is an
    /// `integer`, and against any other type may find no operator, as
    /// `NULL + true` raises while `current_date - NULL` is an `integer`.
    #[test]
    fn an_untyped_null_resolves_against_the_other_side() {
        let null = Evaluation::null(None);
        let plus_one = arithmetic(
            &null,
            &BinaryOperator::Plus,
            &known_int(1, IntegerType::Integer),
            &ColumnContext::new(),
        );
        assert!(!plus_one.may_raise());
        assert!(plus_one.may_be_null());
        assert_eq!(plus_one.ty().cloned(), Some(Type::Builtin(BuiltinType::Integer)));
        let float = Evaluation::new(
            Some(Type::Builtin(BuiltinType::DoublePrecision)),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        assert!(
            arithmetic(&float, &BinaryOperator::Modulo, &null, &ColumnContext::new())
                .always_raises()
        );
        let boolean =
            Evaluation::known(PgValue::Boolean(true), Some(Type::Builtin(BuiltinType::Boolean)));
        let plus_true = arithmetic(&null, &BinaryOperator::Plus, &boolean, &ColumnContext::new());
        assert!(plus_true.may_raise());
        let minus_null = arithmetic(
            &known_date("2020-01-01"),
            &BinaryOperator::Minus,
            &null,
            &ColumnContext::new(),
        );
        assert!(minus_null.may_raise());
        assert!(minus_null.may_be_null());
    }

    /// Two `timestamp`s, or a `date` and a `timestamp`, subtract into an
    /// `interval`, which an unlisted `timestamp` leaves open, and which may
    /// raise for an infinity or past the `interval` range.
    #[test]
    fn timestamps_subtract_into_an_interval() {
        let timestamp = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Timestamp(None))),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        for (left, right) in [
            (&timestamp, &timestamp),
            (&known_date("2020-01-01"), &timestamp),
            (&timestamp, &known_date("2020-01-01")),
        ] {
            let difference = arithmetic(left, &BinaryOperator::Minus, right, &ColumnContext::new());
            assert_eq!(
                difference.ty().cloned(),
                Some(Type::Builtin(BuiltinType::Interval(
                    sql_values::postgres::IntervalTypmod::UNMODIFIED
                )))
            );
            assert!(difference.may_raise());
            assert!(matches!(difference.values(), Values::Unlisted(_)));
        }
    }

    /// A constant integer difference folds at the pair's width.
    #[test]
    fn a_constant_integer_difference_folds() {
        assert_eq!(
            folded(
                &known_int(1, IntegerType::Integer),
                &BinaryOperator::Minus,
                &known_int(2, IntegerType::Integer),
            ),
            PgValue::Integer(-1)
        );
    }

    /// An unbounded integer operand may overflow an integer result.
    #[test]
    fn an_unbounded_integer_operand_may_overflow() {
        let x = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let result = arithmetic(
            &x,
            &BinaryOperator::Plus,
            &known_int(1, IntegerType::Integer),
            &ColumnContext::new(),
        );
        assert_eq!(result.ty().cloned(), Some(Type::Builtin(BuiltinType::Integer)));
        assert!(result.may_raise());
    }

    /// Dividing an open interval keeps the open ends.
    #[test]
    fn dividing_an_open_interval_keeps_the_open_ends() {
        let x = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval {
                    low: Bound::Excluded(PgNumeric::from(0_i64)),
                    high: Bound::Excluded(number("10")),
                },
                length: Interval::unbounded(),
            }),
        );
        let result =
            arithmetic(&x, &BinaryOperator::Divide, &known_number("2"), &ColumnContext::new());
        let numbers = result_numbers(&result);
        assert_eq!(numbers.low, Bound::Excluded(PgNumeric::from(0_i64)));
        assert_eq!(numbers.high, Bound::Excluded(number("5")));
    }

    /// Constant integer pairs fold at the width the type of the pair gives
    /// them, and raise when the result leaves that width.
    #[test]
    fn constant_integer_folds_follow_the_width() {
        assert_eq!(
            folded(
                &known_int(32767, IntegerType::Smallint),
                &BinaryOperator::Plus,
                &known_int(1, IntegerType::Integer)
            ),
            PgValue::Integer(32768)
        );
        let result = arithmetic(
            &known_int(32767, IntegerType::Smallint),
            &BinaryOperator::Plus,
            &known_int(1, IntegerType::Smallint),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Smallint)));
        let result = arithmetic(
            &known_int(i64::from(i16::MIN), IntegerType::Smallint),
            &BinaryOperator::Plus,
            &known_int(-1, IntegerType::Smallint),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Smallint)));
        let result = arithmetic(
            &known_int(i64::from(i16::MIN), IntegerType::Smallint),
            &BinaryOperator::Modulo,
            &known_int(-1, IntegerType::Smallint),
            &ColumnContext::new(),
        );
        assert_eq!(result.constant(), Some(&PgValue::Integer(0)));

        let result = arithmetic(
            &known_int(2_147_483_647, IntegerType::Integer),
            &BinaryOperator::Plus,
            &known_int(1, IntegerType::Integer),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Integer)));
        let result = arithmetic(
            &known_int(2_147_483_647, IntegerType::Integer),
            &BinaryOperator::Multiply,
            &known_int(2, IntegerType::Integer),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Integer)));
        // the `int4` operand widens the pair to `int8`, whose range the
        // sum fits
        assert_eq!(
            folded(
                &known_int(i64::MIN, IntegerType::Bigint),
                &BinaryOperator::Plus,
                &known_int(2_147_483_647, IntegerType::Integer)
            ),
            PgValue::Integer(-9_223_372_034_707_292_161)
        );

        // the minimum of a width negates past the width, as `MIN / -1` does
        let result = arithmetic(
            &known_int(i64::MIN, IntegerType::Bigint),
            &BinaryOperator::Divide,
            &known_int(-1, IntegerType::Bigint),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Bigint)));
        let result = arithmetic(
            &known_int(i64::MIN, IntegerType::Bigint),
            &BinaryOperator::Modulo,
            &known_int(-1, IntegerType::Bigint),
            &ColumnContext::new(),
        );
        assert_eq!(result.constant(), Some(&PgValue::Integer(0)));
    }

    #[test]
    fn integer_division_truncates_and_zero_divisors_raise() {
        assert_eq!(
            folded(
                &known_int(-7, IntegerType::Integer),
                &BinaryOperator::Divide,
                &known_int(2, IntegerType::Integer)
            ),
            PgValue::Integer(-3)
        );
        assert_eq!(
            folded(
                &known_int(-7, IntegerType::Integer),
                &BinaryOperator::Modulo,
                &known_int(2, IntegerType::Integer)
            ),
            PgValue::Integer(-1)
        );
        assert_eq!(
            folded(
                &known_int(7, IntegerType::Integer),
                &BinaryOperator::Modulo,
                &known_int(-2, IntegerType::Integer)
            ),
            PgValue::Integer(1)
        );
        let result = arithmetic(
            &known_int(7, IntegerType::Integer),
            &BinaryOperator::Divide,
            &known_int(0, IntegerType::Integer),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Integer)));
        let result = arithmetic(
            &known_int(7, IntegerType::Integer),
            &BinaryOperator::Modulo,
            &known_int(0, IntegerType::Integer),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Integer)));

        // a non-arithmetic operator on integers raises, as PostgreSQL's
        // `operator does not exist` does
        let result = arithmetic(
            &known_int(1, IntegerType::Integer),
            &BinaryOperator::And,
            &known_int(2, IntegerType::Integer),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Integer)));
    }

    /// Constant numeric pairs fold at the numeric scale rules, and a pair
    /// that does not fit the `numeric` format raises.
    #[test]
    fn constant_numeric_folds_keep_the_numeric_rules() {
        assert_eq!(
            folded(&known_number("1.5"), &BinaryOperator::Plus, &known_number("2.25")),
            PgValue::Numeric(number("3.75"))
        );
        assert_eq!(
            folded(&known_number("7.5"), &BinaryOperator::Minus, &known_number("3.25")),
            PgValue::Numeric(number("4.25"))
        );
        assert_eq!(
            folded(&known_number("1.5"), &BinaryOperator::Multiply, &known_number("2.0")),
            PgValue::Numeric(number("3.00"))
        );
        assert_eq!(
            folded(&known_number("7.5"), &BinaryOperator::Divide, &known_number("2")),
            PgValue::Numeric(number("3.75000000000000000000"))
        );
        assert_eq!(
            folded(&known_number("7.5"), &BinaryOperator::Modulo, &known_number("2")),
            PgValue::Numeric(number("1.5"))
        );
        let result = arithmetic(
            &known_number("1.5"),
            &BinaryOperator::Divide,
            &known_number("0"),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Numeric(None))));

        let big = known_number(&"9".repeat(131_072));
        let result =
            arithmetic(&big, &BinaryOperator::Plus, &known_number("1"), &ColumnContext::new());
        raised(&result, Some(&Type::Builtin(BuiltinType::Numeric(None))));

        // a non-arithmetic operator on numerics leaves the values undecided
        let result = arithmetic(
            &known_number("1.5"),
            &BinaryOperator::Or,
            &known_number("2.0"),
            &ColumnContext::new(),
        );
        assert_eq!(result.ty().cloned(), Some(Type::Builtin(BuiltinType::Numeric(None))));
        assert!(!result.may_raise());
        assert!(matches!(result.values(), Values::Unlisted(_)));
    }

    /// `date + integer` and `integer + date` count days, `date - date`
    /// gives a day count, and a `timestamp` with an `integer` raises.
    #[test]
    fn date_arithmetic_counts_days() {
        let result = arithmetic(
            &known_date("2020-01-31"),
            &BinaryOperator::Plus,
            &known_int(1, IntegerType::Integer),
            &ColumnContext::new(),
        );
        assert_eq!(result.ty().cloned(), Some(Type::Builtin(BuiltinType::Date)));
        assert!(!result.may_raise());
        assert_eq!(
            result.constant(),
            Some(&PgValue::Date(sql_values::postgres::parse_date("2020-02-01").expect("a date")))
        );
        let result = arithmetic(
            &known_int(1, IntegerType::Integer),
            &BinaryOperator::Plus,
            &known_date("2020-01-31"),
            &ColumnContext::new(),
        );
        assert_eq!(
            result.constant(),
            Some(&PgValue::Date(sql_values::postgres::parse_date("2020-02-01").expect("a date")))
        );
        let result = arithmetic(
            &known_date("2020-01-31"),
            &BinaryOperator::Minus,
            &known_int(1, IntegerType::Integer),
            &ColumnContext::new(),
        );
        assert_eq!(
            result.constant(),
            Some(&PgValue::Date(sql_values::postgres::parse_date("2020-01-30").expect("a date")))
        );

        // a date minus a date is the day span, of type `int4`
        let result = arithmetic(
            &known_date("2020-01-05"),
            &BinaryOperator::Minus,
            &known_date("2020-01-01"),
            &ColumnContext::new(),
        );
        assert_eq!(result.ty().cloned(), Some(Type::Builtin(BuiltinType::Integer)));
        assert_eq!(result.constant(), Some(&PgValue::Integer(4)));
        let result = arithmetic(
            &known_date("2020-01-01"),
            &BinaryOperator::Minus,
            &known_date("2020-01-05"),
            &ColumnContext::new(),
        );
        assert_eq!(result.constant(), Some(&PgValue::Integer(-4)));
        // A date column may hold `infinity`, which `date - date` refuses.
        let dates = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Date)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let result = arithmetic(&dates, &BinaryOperator::Minus, &dates, &ColumnContext::new());
        assert_eq!(result.ty().cloned(), Some(Type::Builtin(BuiltinType::Integer)));
        assert!(result.may_raise());
        let infinite = Evaluation::known(
            PgValue::Date(sql_values::postgres::PgDate::INFINITY),
            Some(Type::Builtin(BuiltinType::Date)),
        );
        let result = arithmetic(
            &infinite,
            &BinaryOperator::Minus,
            &known_date("2020-01-01"),
            &ColumnContext::new(),
        );
        assert!(result.always_raises());
    }

    /// Unsupported temporal and integer operator pairs raise.
    #[test]
    fn unsupported_temporal_integer_operator_pairs_raise() {
        // a timestamp has no operator with an integer
        let timestamp = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Timestamp(None))),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let result = arithmetic(
            &timestamp,
            &BinaryOperator::Plus,
            &known_int(1, IntegerType::Integer),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Timestamp(None))));
        let result = arithmetic(
            &known_int(1, IntegerType::Integer),
            &BinaryOperator::Plus,
            &timestamp,
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Timestamp(None))));

        // PostgreSQL has no `date + bigint` or `bigint + date`
        let result = arithmetic(
            &known_date("2020-01-01"),
            &BinaryOperator::Plus,
            &known_int(1, IntegerType::Bigint),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Date)));
        let result = arithmetic(
            &known_int(1, IntegerType::Bigint),
            &BinaryOperator::Plus,
            &known_date("2020-01-01"),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Date)));

        // no other operator applies to a date with an integer
        let result = arithmetic(
            &known_date("2020-01-01"),
            &BinaryOperator::Multiply,
            &known_int(2, IntegerType::Integer),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Date)));
        let result = arithmetic(
            &known_int(2, IntegerType::Integer),
            &BinaryOperator::Minus,
            &known_date("2020-01-01"),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Date)));
        let result = arithmetic(
            &known_int(2, IntegerType::Integer),
            &BinaryOperator::Divide,
            &known_date("2020-01-01"),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Date)));
    }

    #[test]
    fn date_arithmetic_that_cannot_hold_the_result_raises() {
        let dates = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Date)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let result = arithmetic(
            &dates,
            &BinaryOperator::Plus,
            &unlisted(Some(Type::Builtin(BuiltinType::Integer)), "1", "2"),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Date)));

        // a shift past the date range raises, leaving no value behind
        let result = arithmetic(
            &Evaluation::known(
                PgValue::Date(sql_values::postgres::PgDate::from_ymd(5_874_897, 12, 31).unwrap()),
                Some(Type::Builtin(BuiltinType::Date)),
            ),
            &BinaryOperator::Plus,
            &known_int(1, IntegerType::Integer),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Date)));
        let Values::Listed(listed) = result.values() else { panic!("expected listed values") };
        assert!(listed.is_empty());
        let result = arithmetic(
            &Evaluation::known(
                PgValue::Date(sql_values::postgres::PgDate::from_ymd(-4713, 11, 24).unwrap()),
                Some(Type::Builtin(BuiltinType::Date)),
            ),
            &BinaryOperator::Minus,
            &known_int(1, IntegerType::Integer),
            &ColumnContext::new(),
        );
        raised(&result, Some(&Type::Builtin(BuiltinType::Date)));

        // a value the type cannot hold is simply skipped
        let days = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(1), PgValue::Numeric(number("1.5"))])),
        );
        let result = arithmetic(
            &known_date("2020-01-01"),
            &BinaryOperator::Plus,
            &days,
            &ColumnContext::new(),
        );
        assert_eq!(
            result.constant(),
            Some(&PgValue::Date(sql_values::postgres::parse_date("2020-01-02").expect("a date")))
        );
    }

    /// The interval arithmetic of `+` and `-` moves both bounds, open when
    /// either side is, unbounded when either side is, and adds an error when
    /// a bound overflows the `numeric` format.
    #[test]
    fn the_interval_arithmetic_of_addition_and_subtraction() {
        let result = arithmetic(
            &unlisted(Some(Type::Builtin(BuiltinType::Numeric(None))), "1", "2"),
            &BinaryOperator::Plus,
            &unlisted(Some(Type::Builtin(BuiltinType::Numeric(None))), "3", "4"),
            &ColumnContext::new(),
        );
        assert_eq!(
            result_numbers(&result),
            Interval { low: Bound::Included(number("4")), high: Bound::Included(number("6")) }
        );
        assert!(!result.may_raise());

        let result = arithmetic(
            &unlisted(Some(Type::Builtin(BuiltinType::Numeric(None))), "1", "10"),
            &BinaryOperator::Minus,
            &unlisted(Some(Type::Builtin(BuiltinType::Numeric(None))), "2", "3"),
            &ColumnContext::new(),
        );
        assert_eq!(
            result_numbers(&result),
            Interval { low: Bound::Included(number("-2")), high: Bound::Included(number("8")) }
        );

        let interval =
            Interval { low: Bound::Excluded(number("1")), high: Bound::Included(number("2")) };
        let result = interval_add(
            &interval,
            &Interval { low: Bound::Included(number("3")), high: Bound::Included(number("4")) },
            &mut false,
        );
        assert_eq!(result.low, Bound::Excluded(number("4")));
        assert_eq!(result.high, Bound::Included(number("6")));

        let result = interval_add(
            &Interval { low: Bound::Included(number("1")), high: Bound::Unbounded },
            &Interval { low: Bound::Included(number("1")), high: Bound::Included(number("2")) },
            &mut false,
        );
        assert_eq!(result.low, Bound::Included(number("2")));
        assert_eq!(result.high, Bound::Unbounded);

        let mut error = false;
        let result = interval_add(
            &Interval { low: Bound::Unbounded, high: Bound::Unbounded },
            &Interval { low: Bound::Unbounded, high: Bound::Unbounded },
            &mut error,
        );
        assert!(result.is_unbounded());
        assert!(!error);

        // a bound past the numeric format overflows to the unbounded
        let big = number(&"9".repeat(131_072));
        let mut error = false;
        let result = interval_add(
            &Interval { low: Bound::Included(big.clone()), high: Bound::Included(big) },
            &Interval { low: Bound::Included(number("1")), high: Bound::Included(number("1")) },
            &mut error,
        );
        assert!(result.is_unbounded());
        assert!(error);

        assert_eq!(bound_number(&Bound::Unbounded), PgNumeric::from(0_i64));
        assert_eq!(unbind(Bound::Unbounded), (PgNumeric::from(0_i64), false));
    }

    /// The interval arithmetic of `*` takes the corners of the sign
    /// combinations, widens an unbounded factor to the unbounded, and adds an
    /// error when a corner overflows the `numeric` format.
    #[test]
    fn the_interval_arithmetic_of_multiplication() {
        let result = arithmetic(
            &unlisted(Some(Type::Builtin(BuiltinType::Numeric(None))), "-2", "3"),
            &BinaryOperator::Multiply,
            &unlisted(Some(Type::Builtin(BuiltinType::Numeric(None))), "-1", "2"),
            &ColumnContext::new(),
        );
        assert_eq!(
            result_numbers(&result),
            Interval { low: Bound::Included(number("-4")), high: Bound::Included(number("6")) }
        );

        let interval =
            Interval { low: Bound::Excluded(number("-2")), high: Bound::Excluded(number("3")) };
        let result = interval_mul(
            &interval,
            &Interval { low: Bound::Excluded(number("-1")), high: Bound::Excluded(number("2")) },
            &mut false,
        );
        assert_eq!(result.low, Bound::Excluded(number("-4")));
        assert_eq!(result.high, Bound::Excluded(number("6")));

        let result = interval_mul(
            &Interval { low: Bound::Unbounded, high: Bound::Unbounded },
            &Interval { low: Bound::Included(number("1")), high: Bound::Included(number("2")) },
            &mut false,
        );
        assert!(result.is_unbounded());

        // a positive product past the format overflows the high end
        let big = number(&format!("1e{}", 70000));
        let bigger = number(&format!("1e{}", 70001));
        let big_interval = Interval { low: Bound::Included(big), high: Bound::Included(bigger) };
        let mut error = false;
        let result = interval_mul(&big_interval, &big_interval, &mut error);
        assert!(result.is_unbounded());
        assert!(error);

        // a mixed-sign overflow only widens the low end
        let interval = Interval {
            low: Bound::Included(number(&format!("-1e{}", 70001))),
            high: Bound::Included(number("-1")),
        };
        let result = interval_mul(&interval, &big_interval, &mut error);
        assert_eq!(result.low, Bound::Unbounded);
        assert_eq!(result.high, Bound::Included(number(&format!("-1e{}", 70000))));

        // a same-sign negative overflow only widens the high end
        let interval = Interval {
            low: Bound::Included(number(&format!("-1e{}", 70001))),
            high: Bound::Included(number(&format!("-1e{}", 70000))),
        };
        let result = interval_mul(
            &interval,
            &Interval {
                low: Bound::Included(number(&format!("-1e{}", 70001))),
                high: Bound::Included(number("1")),
            },
            &mut error,
        );
        assert_eq!(result.low, Bound::Included(number(&format!("-1e{}", 70001))));
        assert_eq!(result.high, Bound::Unbounded);
    }

    /// The interval arithmetic of `/` takes the corners, refuses a divisor
    /// that contains zero, and widens an overflow to the end it holds.
    #[test]
    fn the_interval_arithmetic_of_division() {
        let result = arithmetic(
            &unlisted(Some(Type::Builtin(BuiltinType::Numeric(None))), "1", "4"),
            &BinaryOperator::Divide,
            &unlisted(Some(Type::Builtin(BuiltinType::Numeric(None))), "2", "4"),
            &ColumnContext::new(),
        );
        assert_eq!(
            result_numbers(&result),
            Interval { low: Bound::Included(number("0.25")), high: Bound::Included(number("2")) }
        );
        assert!(!result.may_raise());

        let result = interval_div(
            &Interval { low: Bound::Unbounded, high: Bound::Unbounded },
            &Interval { low: Bound::Included(number("1")), high: Bound::Included(number("2")) },
            &mut false,
        );
        assert!(result.is_unbounded());

        // a quotient by a bound at zero errors and widens the end it holds
        let mut error = false;
        let result = interval_div(
            &Interval { low: Bound::Included(number("-2")), high: Bound::Included(number("-1")) },
            &Interval { low: Bound::Excluded(number("0")), high: Bound::Included(number("1")) },
            &mut error,
        );
        assert_eq!(result.low, Bound::Unbounded);
        assert_eq!(result.high, Bound::Included(number("-1")));
        assert!(error);

        let result = interval_div(
            &Interval { low: Bound::Included(number("1")), high: Bound::Included(number("2")) },
            &Interval { low: Bound::Excluded(number("0")), high: Bound::Included(number("1")) },
            &mut error,
        );
        assert_eq!(result.low, Bound::Included(number("1")));
        assert_eq!(result.high, Bound::Unbounded);

        // a quotient whose every corner errors is only the unbounded
        let result = interval_div(
            &Interval { low: Bound::Included(number("1")), high: Bound::Included(number("1")) },
            &Interval { low: Bound::Excluded(number("0")), high: Bound::Excluded(number("0")) },
            &mut error,
        );
        assert!(result.is_unbounded());
        assert!(error);
    }

    /// A divisor that may be zero adds an error and leaves the values
    /// undecided, for `/` and `%` alike.
    #[test]
    fn a_divisor_that_may_be_zero_adds_an_error() {
        let (values, error) = interval_values(
            &BinaryOperator::Divide,
            &ScalarType::Numeric,
            &Interval { low: Bound::Included(number("1")), high: Bound::Included(number("2")) },
            &Interval { low: Bound::Included(number("-1")), high: Bound::Included(number("1")) },
            Errors::default(),
        );
        assert!(matches!(values, Values::Unlisted(_)));
        assert_eq!(error.raises(), Raises::Only(pg::DIVISION_BY_ZERO));

        let (values, error) = interval_values(
            &BinaryOperator::Modulo,
            &ScalarType::Numeric,
            &Interval { low: Bound::Included(number("1")), high: Bound::Included(number("2")) },
            &Interval {
                low: Bound::Included(number("-0.5")),
                high: Bound::Included(number("0.5")),
            },
            Errors::default(),
        );
        assert!(matches!(values, Values::Unlisted(_)));
        assert_eq!(error.raises(), Raises::Only(pg::DIVISION_BY_ZERO));

        let (values, error) = interval_values(
            &BinaryOperator::Modulo,
            &ScalarType::Numeric,
            &Interval { low: Bound::Included(number("1")), high: Bound::Included(number("2")) },
            &Interval { low: Bound::Included(number("1")), high: Bound::Included(number("1")) },
            Errors::default(),
        );
        assert!(matches!(values, Values::Unlisted(_)));
        assert_eq!(error.raises(), Raises::Never);

        // a constant zero divisor raises division by zero
        assert_eq!(
            fold_arithmetic(
                &PgValue::Integer(1),
                &BinaryOperator::Modulo,
                &PgValue::Integer(0),
                ScalarType::Integer(IntegerType::Integer)
            ),
            Err(Some(division_by_zero()))
        );

        // an integer divisor that may be zero may also overflow the minimum
        let (_, error) = interval_values(
            &BinaryOperator::Divide,
            &ScalarType::Integer(IntegerType::Integer),
            &Interval { low: Bound::Unbounded, high: Bound::Unbounded },
            &Interval { low: Bound::Included(number("-1")), high: Bound::Included(number("1")) },
            Errors::default(),
        );
        assert_eq!(error.raises(), Raises::Any);

        // a non-arithmetic operator leaves the values undecided and adds an
        // error
        let (values, error) = interval_values(
            &BinaryOperator::And,
            &ScalarType::Numeric,
            &Interval { low: Bound::Included(number("1")), high: Bound::Included(number("2")) },
            &Interval { low: Bound::Included(number("1")), high: Bound::Included(number("2")) },
            Errors::default(),
        );
        assert!(matches!(values, Values::Unlisted(_)));
        assert_eq!(error.raises(), Raises::Any);
    }

    /// A divisor that is zero on every row raises on a dividend that is
    /// never `NaN`, as `1.5::float8 / 0` does, and answers `NaN` for a `NaN`
    /// one, as `'NaN'::float8 / 0` does.
    #[test]
    fn a_zero_divisor_raises_unless_the_dividend_is_nan() {
        let float = |values: &[&str]| {
            let values = values
                .iter()
                .map(|text| PgValue::Float8(PgFloat8::parse(text).expect("a double")))
                .collect();
            Evaluation::new(
                Some(Type::Builtin(BuiltinType::DoublePrecision)),
                false,
                Raises::Never,
                Values::Listed(values),
            )
        };
        let zero = known_int(0, IntegerType::Integer);
        let nan = PgValue::Float8(PgFloat8::from(f64::NAN));
        let result = arithmetic(
            &float(&["1.5", "2.5"]),
            &BinaryOperator::Divide,
            &zero,
            &ColumnContext::new(),
        );
        assert!(result.always_raises());
        let result =
            arithmetic(&float(&["NaN"]), &BinaryOperator::Divide, &zero, &ColumnContext::new());
        assert_eq!(result.constant(), Some(&nan));
        let result = arithmetic(
            &float(&["1.5", "NaN"]),
            &BinaryOperator::Divide,
            &zero,
            &ColumnContext::new(),
        );
        assert!(result.may_raise());
        assert_eq!(result.constant_value(), Some(&nan));
        // an operand that raises still raises beside a `NaN`
        let result = arithmetic(
            &float(&["NaN"]),
            &BinaryOperator::Divide,
            &zero.with_raises(Raises::Any),
            &ColumnContext::new(),
        );
        assert!(result.may_raise());
    }

    /// An integer result keeps only the integer values the interval admits,
    /// and raises when the interval leaves the type's width.
    #[test]
    fn an_integer_result_keeps_the_integer_values() {
        let result = arithmetic(
            &unlisted(Some(Type::Builtin(BuiltinType::Integer)), "1", "2"),
            &BinaryOperator::Plus,
            &unlisted(Some(Type::Builtin(BuiltinType::Integer)), "3", "4"),
            &ColumnContext::new(),
        );
        assert_eq!(
            result_numbers(&result),
            Interval { low: Bound::Included(number("4")), high: Bound::Included(number("6")) }
        );
        assert!(!result.may_raise());

        // an endpoint past the width adds an error
        let result = arithmetic(
            &unlisted(Some(Type::Builtin(BuiltinType::Integer)), "2147483646", "2147483647"),
            &BinaryOperator::Plus,
            &unlisted(Some(Type::Builtin(BuiltinType::Integer)), "1", "1"),
            &ColumnContext::new(),
        );
        assert!(result.may_raise());
        let result = arithmetic(
            &unlisted(Some(Type::Builtin(BuiltinType::Integer)), "-2147483648", "-2147483647"),
            &BinaryOperator::Plus,
            &unlisted(Some(Type::Builtin(BuiltinType::Integer)), "-1", "0"),
            &ColumnContext::new(),
        );
        assert!(result.may_raise());

        // a bound at the width, excluded or not, admits no overflow
        let (values, error) = interval_values(
            &BinaryOperator::Minus,
            &ScalarType::Integer(IntegerType::Integer),
            &Interval {
                low: Bound::Excluded(number("-2147483648")),
                high: Bound::Included(number("0")),
            },
            &Interval { low: Bound::Included(number("0")), high: Bound::Included(number("0")) },
            Errors::default(),
        );
        assert_eq!(error.raises(), Raises::Never);
        assert_eq!(
            values_numbers(&values),
            Interval {
                low: Bound::Included(number("-2147483647")),
                high: Bound::Included(number("0")),
            }
        );
        let (values, error) = interval_values(
            &BinaryOperator::Minus,
            &ScalarType::Integer(IntegerType::Integer),
            &Interval {
                low: Bound::Included(number("-2147483648")),
                high: Bound::Included(number("0")),
            },
            &Interval { low: Bound::Included(number("0")), high: Bound::Included(number("0")) },
            Errors::default(),
        );
        assert_eq!(error.raises(), Raises::Never);
        assert_eq!(
            values_numbers(&values),
            Interval {
                low: Bound::Included(number("-2147483648")),
                high: Bound::Included(number("0")),
            }
        );
        let (_, error) = interval_values(
            &BinaryOperator::Minus,
            &ScalarType::Integer(IntegerType::Integer),
            &Interval {
                low: Bound::Included(number("-2147483648.5")),
                high: Bound::Included(number("0")),
            },
            &Interval { low: Bound::Included(number("0")), high: Bound::Included(number("0")) },
            Errors::default(),
        );
        assert_eq!(error.raises(), Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE));

        // an unlisted endpoint the width cannot hold raises
        let result = arithmetic(
            &Evaluation::new(
                Some(Type::Builtin(BuiltinType::Integer)),
                false,
                Raises::Never,
                Values::Unlisted(Unlisted::any()),
            ),
            &BinaryOperator::Plus,
            &unlisted(Some(Type::Builtin(BuiltinType::Integer)), "1", "2"),
            &ColumnContext::new(),
        );
        assert!(result.may_raise());

        // a numeric result keeps the non-integer endpoints as they are
        let result = arithmetic(
            &unlisted(Some(Type::Builtin(BuiltinType::Numeric(None))), "0.5", "1.5"),
            &BinaryOperator::Plus,
            &unlisted(Some(Type::Builtin(BuiltinType::Numeric(None))), "0.5", "0.5"),
            &ColumnContext::new(),
        );
        assert_eq!(
            result_numbers(&result),
            Interval { low: Bound::Included(number("1")), high: Bound::Included(number("2")) }
        );
    }

    /// The integer results of an interval keep the integer endpoints and
    /// widen a past-format bound to the unbounded.
    #[test]
    fn integer_result_intervals_keep_the_integer_endpoints() {
        // the integer results of an interval with non-integer endpoints
        let interval =
            Interval { low: Bound::Included(number("0.5")), high: Bound::Included(number("5.5")) };
        assert_eq!(
            integer_result_interval(&interval),
            Interval { low: Bound::Included(number("0")), high: Bound::Included(number("6")) }
        );
        let interval =
            Interval { low: Bound::Excluded(number("0.5")), high: Bound::Excluded(number("5.5")) };
        assert_eq!(
            integer_result_interval(&interval),
            Interval { low: Bound::Included(number("1")), high: Bound::Included(number("5")) }
        );
        let interval =
            Interval { low: Bound::Excluded(number("3")), high: Bound::Excluded(number("10")) };
        assert_eq!(
            integer_result_interval(&interval),
            Interval { low: Bound::Included(number("4")), high: Bound::Included(number("9")) }
        );
        assert_eq!(
            integer_result_interval(&Interval { low: Bound::Unbounded, high: Bound::Unbounded }),
            Interval { low: Bound::Unbounded, high: Bound::Unbounded }
        );

        // a bound whose integer neighbour is past the format widens to the
        // unbounded, which keeps the interval sound
        let nines = "9".repeat(131_072);
        let neg_half = number(&format!("-{nines}.5"));
        assert_eq!(floor_number(&neg_half), None);
        assert_eq!(ceil_number(&number(&format!("{nines}.5"))), None);
        let result = integer_result_interval(&Interval {
            low: Bound::Excluded(neg_half),
            high: Bound::Included(number(&nines)),
        });
        assert_eq!(result.low, Bound::Unbounded);
        assert_eq!(result.high, Bound::Included(number(&nines)));
        let result = integer_result_interval(&Interval {
            low: Bound::Unbounded,
            high: Bound::Excluded(number(&format!("{nines}.5"))),
        });
        assert_eq!(result.high, Bound::Unbounded);
    }

    /// The floor and ceil of a number round to the surrounding integers, or
    /// to none when the surrounding integer is past the format.
    #[test]
    fn the_floor_and_ceil_round_to_the_integer() {
        assert_eq!(floor_number(&number("2.5")), Some(number("2")));
        assert_eq!(floor_number(&number("-2.5")), Some(number("-3")));
        assert_eq!(floor_number(&number("2.0")), Some(number("2")));
        assert_eq!(ceil_number(&number("2.5")), Some(number("3")));
        assert_eq!(ceil_number(&number("-2.5")), Some(number("-2")));
        assert_eq!(ceil_number(&number("2.0")), Some(number("2")));
    }

    /// The numbers a `numeric` evaluation lies between.
    fn numeric_between(low: Bound<PgNumeric>, high: Bound<PgNumeric>) -> Evaluation {
        Evaluation::new(
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval { low, high },
                length: Interval::unbounded(),
            }),
        )
    }

    /// A factor or divisor bounded on one side may be any size on the other,
    /// so the product and the quotient admit every value it reaches.
    #[test]
    fn a_half_bounded_operand_keeps_the_values_it_reaches() {
        let from_zero = Interval { low: Bound::Included(number("0")), high: Bound::Unbounded };
        let one_two =
            Interval { low: Bound::Included(number("1")), high: Bound::Included(number("2")) };
        // `5 * 2`, `2 * 5` and `10 / 1`.
        assert!(interval_mul(&from_zero, &one_two, &mut false).contains(&number("10")));
        assert!(interval_mul(&one_two, &from_zero, &mut false).contains(&number("10")));
        assert!(interval_div(&from_zero, &one_two, &mut false).contains(&number("10")));
        // `1 / 1000000`.
        let from_one = Interval { low: Bound::Included(number("1")), high: Bound::Unbounded };
        assert!(interval_div(&one_two, &from_one, &mut false).contains(&number("0.000001")));
        // `-Infinity * 0` is `NaN`, which sorts above every number.
        let to_zero = Interval { low: Bound::Unbounded, high: Bound::Included(number("0")) };
        let zero =
            Interval { low: Bound::Included(number("0")), high: Bound::Included(number("0")) };
        assert!(interval_mul(&to_zero, &zero, &mut false).contains(&PgNumeric::NAN));
    }

    /// A `numeric` operand that may be `NaN` or an infinity makes the
    /// difference `NaN`, as `2 - 'NaN'` and `'Infinity' - 'Infinity'` are.
    #[test]
    fn a_numeric_difference_admits_nan() {
        let one_two = numeric_between(Bound::Included(number("1")), Bound::Included(number("2")));
        let from_zero = numeric_between(Bound::Included(number("0")), Bound::Unbounded);
        let result =
            arithmetic(&one_two, &BinaryOperator::Minus, &from_zero, &ColumnContext::new());
        assert!(result_numbers(&result).contains(&PgNumeric::NAN));
        let to_infinity =
            numeric_between(Bound::Included(number("0")), Bound::Included(PgNumeric::INFINITY));
        let result =
            arithmetic(&to_infinity, &BinaryOperator::Minus, &to_infinity, &ColumnContext::new());
        assert!(result_numbers(&result).contains(&PgNumeric::NAN));
    }
}
