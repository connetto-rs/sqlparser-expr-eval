//! The sets of outcomes an expression can evaluate to.

use alloc::{collections::BTreeSet, string::String};
use core::{cmp::Ordering, convert::Infallible, fmt::Debug, ops::Bound};

use sql_values::postgres::{
    BuiltinType, PgDate, PgInterval, PgNumeric, PgTimestamp, PgTimestampTz, PgValue,
};

use super::{
    Context, Raises, ScalarType, TextRules, Type,
    raises::{Errors, Parsing},
    scalar::{CollationMismatch, Derived},
};

/// The most values a [`Values::Listed`] set holds before it widens into the
/// [`Unlisted`] hull of its members.
const LISTED_LIMIT: usize = 64;

/// The values between two bounds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Interval<T> {
    /// The lower bound.
    pub low: Bound<T>,
    /// The upper bound.
    pub high: Bound<T>,
}

/// Which of two lower or two upper bounds admits fewer values, `Less` for
/// the first.
fn tighter<T: Ord>(left: &Bound<T>, right: &Bound<T>, lower: bool) -> Ordering {
    match (left, right) {
        (Bound::Unbounded, Bound::Unbounded) => Ordering::Equal,
        (Bound::Unbounded, _) => Ordering::Greater,
        (_, Bound::Unbounded) => Ordering::Less,
        (
            Bound::Included(left_value) | Bound::Excluded(left_value),
            Bound::Included(right_value) | Bound::Excluded(right_value),
        ) => {
            let by_value =
                if lower { right_value.cmp(left_value) } else { left_value.cmp(right_value) };
            by_value.then_with(|| {
                match (left, right) {
                    (Bound::Excluded(_), Bound::Included(_)) => Ordering::Less,
                    (Bound::Included(_), Bound::Excluded(_)) => Ordering::Greater,
                    _ => Ordering::Equal,
                }
            })
        }
    }
}

impl<T: Ord + Clone> Interval<T> {
    /// Every value.
    #[must_use]
    pub fn unbounded() -> Self {
        Self { low: Bound::Unbounded, high: Bound::Unbounded }
    }

    /// The one value `value`.
    #[must_use]
    pub fn point(value: T) -> Self {
        Self { low: Bound::Included(value.clone()), high: Bound::Included(value) }
    }

    /// Whether the interval bounds neither side.
    #[must_use]
    pub fn is_unbounded(&self) -> bool {
        matches!((&self.low, &self.high), (Bound::Unbounded, Bound::Unbounded))
    }

    /// Whether `value` lies within the interval.
    #[must_use]
    pub fn contains(&self, value: &T) -> bool {
        let above = match &self.low {
            Bound::Unbounded => true,
            Bound::Included(low) => value >= low,
            Bound::Excluded(low) => value > low,
        };
        let below = match &self.high {
            Bound::Unbounded => true,
            Bound::Included(high) => value <= high,
            Bound::Excluded(high) => value < high,
        };
        above && below
    }

    /// Whether no value lies within the interval.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        match (&self.low, &self.high) {
            (Bound::Included(low), Bound::Included(high)) => low > high,
            (
                Bound::Included(low) | Bound::Excluded(low),
                Bound::Included(high) | Bound::Excluded(high),
            ) => low >= high,
            _ => false,
        }
    }

    /// The values within both intervals.
    #[must_use]
    pub fn meet(&self, other: &Self) -> Self {
        let pick = |left: &Bound<T>, right: &Bound<T>, lower: bool| {
            if tighter(left, right, lower).is_le() { left.clone() } else { right.clone() }
        };
        Self { low: pick(&self.low, &other.low, true), high: pick(&self.high, &other.high, false) }
    }

    /// The smallest interval holding both intervals.
    #[must_use]
    pub fn hull(&self, other: &Self) -> Self {
        let pick = |left: &Bound<T>, right: &Bound<T>, lower: bool| {
            if tighter(left, right, lower).is_ge() { left.clone() } else { right.clone() }
        };
        Self { low: pick(&self.low, &other.low, true), high: pick(&self.high, &other.high, false) }
    }
}

/// Whether the value is a finite integer or numeric.
fn finite_number(value: &PgValue) -> bool {
    match value {
        PgValue::Integer(_) => true,
        PgValue::Numeric(number) => !number.is_nan() && !number.is_infinite(),
        _ => false,
    }
}

/// The non-`NULL` values that are not listed one by one.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Unlisted {
    /// Values known not to occur.
    pub excluded: BTreeSet<PgValue>,
    /// The interval numbers lie in, unbounded for other types.
    pub numbers: Interval<PgNumeric>,
    /// The interval the character length of text lies in, unbounded for
    /// other types.
    pub length: Interval<u64>,
}

impl Unlisted {
    /// Every value.
    #[must_use]
    pub fn any() -> Self {
        Self {
            excluded: BTreeSet::new(),
            numbers: Interval::unbounded(),
            length: Interval::unbounded(),
        }
    }

    /// Every value but the two infinities of `ty`, when it has them.
    #[must_use]
    pub fn finite(ty: Option<BuiltinType>) -> Self {
        let mut unlisted = Self::any();
        unlisted.excluded.extend(ty.and_then(infinities).into_iter().flatten());
        unlisted
    }

    /// The values of a `ty` result computed from `operands`, finite when none
    /// of them holds an infinity.
    pub(crate) fn over<Handle: Clone + Ord + Debug>(
        ty: Option<&Type<Handle>>,
        operands: &[&Evaluation<Handle>],
    ) -> Self {
        if operands.iter().any(|operand| operand.may_be_infinite()) {
            Self::any()
        } else {
            Self::finite(ty.and_then(Type::builtin))
        }
    }

    /// Whether `value` is among these values.
    #[must_use]
    pub fn admits(&self, value: &PgValue) -> bool {
        if self.excluded.contains(value) {
            return false;
        }
        if let Some(number) = value.as_numeric()
            && !self.numbers.contains(&number)
        {
            return false;
        }
        crate::scalar::text_length(value).is_none_or(|length| self.length.contains(&length))
    }
}

/// The two infinities of `date`, the timestamps and `interval`.
fn infinities(ty: BuiltinType) -> Option<[PgValue; 2]> {
    Some(match ty {
        BuiltinType::Date => [PgValue::Date(PgDate::INFINITY), PgValue::Date(PgDate::NEG_INFINITY)],
        BuiltinType::Timestamp(_) => {
            [
                PgValue::Timestamp(PgTimestamp::INFINITY),
                PgValue::Timestamp(PgTimestamp::NEG_INFINITY),
            ]
        }
        BuiltinType::TimestampTz(_) => {
            [
                PgValue::TimestampTz(PgTimestampTz::INFINITY),
                PgValue::TimestampTz(PgTimestampTz::NEG_INFINITY),
            ]
        }
        BuiltinType::Interval(_) => {
            [PgValue::Interval(PgInterval::INFINITY), PgValue::Interval(PgInterval::NEG_INFINITY)]
        }
        _ => return None,
    })
}

/// Whether `ty` is a date, time or `interval` type, whose finite values
/// convert to finite values of another such type.
pub(crate) const fn is_datetime(ty: BuiltinType) -> bool {
    matches!(
        ty,
        BuiltinType::Date
            | BuiltinType::Time(_)
            | BuiltinType::TimeTz(_)
            | BuiltinType::Timestamp(_)
            | BuiltinType::TimestampTz(_)
            | BuiltinType::Interval(_)
    )
}

/// Whether `text` reads as an infinity of a date, timestamp, `interval` or
/// number type, whose infinities share the timestamp and float spellings.
fn spells_infinity(text: &str) -> bool {
    let timestamp = sql_values::postgres::cast_value(
        sql_values::postgres::CastValue::Text(text.into()),
        BuiltinType::Timestamp(None),
    );
    matches!(timestamp, Ok(Some(sql_values::postgres::CastValue::Timestamp(at))) if !at.is_finite())
        || sql_values::postgres::PgFloat8::parse(text)
            .is_ok_and(|number| number.value().is_infinite())
}

/// Whether `value` is an infinity.
fn is_infinite(value: &PgValue) -> bool {
    match value {
        PgValue::Date(date) => !date.is_finite(),
        PgValue::Timestamp(timestamp) => !timestamp.is_finite(),
        PgValue::TimestampTz(instant) => !instant.is_finite(),
        PgValue::Interval(interval) => !interval.is_finite(),
        PgValue::Numeric(number) => number.is_infinite(),
        PgValue::Float8(number) => number.value().is_infinite(),
        _ => false,
    }
}

/// The non-`NULL` values an expression can take.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum Values {
    /// One of these values, none at all when the set is empty.
    Listed(BTreeSet<PgValue>),
    /// Any value of the type that the description admits.
    Unlisted(Unlisted),
}

impl Values {
    /// No value.
    #[must_use]
    pub fn none() -> Self {
        Self::Listed(BTreeSet::new())
    }

    /// Whether `value` is among these values.
    #[must_use]
    pub fn admits(&self, value: &PgValue) -> bool {
        match self {
            Self::Listed(listed) => listed.contains(value),
            Self::Unlisted(unlisted) => unlisted.admits(value),
        }
    }

    /// Whether there is no value.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        matches!(self, Self::Listed(listed) if listed.is_empty())
    }

    fn meet(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Listed(left), Self::Listed(right)) => {
                Self::Listed(left.intersection(right).cloned().collect())
            }
            (Self::Listed(listed), Self::Unlisted(unlisted))
            | (Self::Unlisted(unlisted), Self::Listed(listed)) => {
                Self::Listed(
                    listed.iter().filter(|value| unlisted.admits(value)).cloned().collect(),
                )
            }
            (Self::Unlisted(left), Self::Unlisted(right)) => {
                Self::Unlisted(Unlisted {
                    excluded: left.excluded.union(&right.excluded).cloned().collect(),
                    numbers: left.numbers.meet(&right.numbers),
                    length: left.length.meet(&right.length),
                })
            }
        }
    }

    pub(crate) fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Listed(left), Self::Listed(right)) => {
                Self::Listed(left.union(right).cloned().collect())
            }
            (Self::Listed(listed), Self::Unlisted(unlisted))
            | (Self::Unlisted(unlisted), Self::Listed(listed)) => {
                let mut widened = unlisted.clone();
                widened.excluded.retain(|value| !listed.contains(value));
                widen_to(&mut widened, listed);
                Self::Unlisted(widened)
            }
            (Self::Unlisted(left), Self::Unlisted(right)) => {
                Self::Unlisted(Unlisted {
                    excluded: left.excluded.intersection(&right.excluded).cloned().collect(),
                    numbers: left.numbers.hull(&right.numbers),
                    length: left.length.hull(&right.length),
                })
            }
        }
    }
}

/// Widens the intervals of `unlisted` to hold every member of `listed`.
fn widen_to(unlisted: &mut Unlisted, listed: &BTreeSet<PgValue>) {
    for value in listed {
        if let Some(number) = value.as_numeric() {
            unlisted.numbers = unlisted.numbers.hull(&Interval::point(number));
        }
        if let Some(length) = crate::scalar::text_length(value) {
            unlisted.length = unlisted.length.hull(&Interval::point(length));
        }
    }
}

/// The hull of `listed` once it holds too many values to list.
fn hull_of(listed: &BTreeSet<PgValue>) -> Unlisted {
    let mut numbers = None::<Interval<PgNumeric>>;
    let mut length = None::<Interval<u64>>;
    let mut every_number = true;
    let mut every_text = true;
    for value in listed {
        match value.as_numeric() {
            Some(number) => {
                let point = Interval::point(number);
                numbers = Some(numbers.map_or_else(|| point.clone(), |hull| hull.hull(&point)));
            }
            None => every_number = false,
        }
        match crate::scalar::text_length(value) {
            Some(characters) => {
                let point = Interval::point(characters);
                length = Some(length.map_or_else(|| point.clone(), |hull| hull.hull(&point)));
            }
            None => every_text = false,
        }
    }
    Unlisted {
        excluded: BTreeSet::new(),
        numbers: numbers.filter(|_| every_number).unwrap_or_else(Interval::unbounded),
        length: length.filter(|_| every_text).unwrap_or_else(Interval::unbounded),
    }
}

/// The smallest integer at or above `bound` taken as a lower bound, `None`
/// when it is unbounded or out of `i64`.
pub(crate) fn integer_low(bound: &Bound<PgNumeric>) -> Option<i64> {
    match bound {
        Bound::Unbounded => None,
        Bound::Included(value) => {
            let rounded = value.to_i64_rounded()?;
            Some(if value.cmp_integer(rounded).is_gt() { rounded.checked_add(1)? } else { rounded })
        }
        Bound::Excluded(value) => {
            let rounded = value.to_i64_rounded()?;
            Some(if value.cmp_integer(rounded).is_ge() { rounded.checked_add(1)? } else { rounded })
        }
    }
}

/// The largest integer at or below `bound` taken as an upper bound, `None`
/// when it is unbounded or out of `i64`.
pub(crate) fn integer_high(bound: &Bound<PgNumeric>) -> Option<i64> {
    match bound {
        Bound::Unbounded => None,
        Bound::Included(value) => {
            let rounded = value.to_i64_rounded()?;
            Some(if value.cmp_integer(rounded).is_lt() { rounded.checked_sub(1)? } else { rounded })
        }
        Bound::Excluded(value) => {
            let rounded = value.to_i64_rounded()?;
            Some(if value.cmp_integer(rounded).is_le() { rounded.checked_sub(1)? } else { rounded })
        }
    }
}

fn integer_limits(
    numbers: &mut Interval<PgNumeric>,
    minimum: i64,
    maximum: i64,
) -> (Option<i64>, Option<i64>) {
    let lower_clamped = match &numbers.low {
        Bound::Unbounded => true,
        Bound::Included(value) => value.cmp_integer(minimum).is_le(),
        Bound::Excluded(value) => value.cmp_integer(minimum).is_lt(),
    };
    let low = if lower_clamped {
        numbers.low = Bound::Included(PgNumeric::from(minimum));
        Some(minimum)
    } else {
        integer_low(&numbers.low)
    };
    let upper_clamped = match &numbers.high {
        Bound::Unbounded => true,
        Bound::Included(value) => value.cmp_integer(maximum).is_ge(),
        Bound::Excluded(value) => value.cmp_integer(maximum).is_gt(),
    };
    let high = if upper_clamped {
        numbers.high = Bound::Included(PgNumeric::from(maximum));
        Some(maximum)
    } else {
        integer_high(&numbers.high)
    };
    (low, high)
}

/// Which of true, false and `NULL` a condition may evaluate to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Outcomes {
    /// Whether it may be true.
    pub truth: bool,
    /// Whether it may be false.
    pub falsity: bool,
    /// Whether it may be `NULL`.
    pub null: bool,
}

impl Outcomes {
    /// True alone.
    pub const TRUE: Self = Self { truth: true, falsity: false, null: false };
    /// False alone.
    pub const FALSE: Self = Self { truth: false, falsity: true, null: false };
    /// `NULL` alone.
    pub const NULL: Self = Self { truth: false, falsity: false, null: true };
    /// True or `NULL`, what a CHECK constraint accepts.
    pub const NOT_FALSE: Self = Self { truth: true, falsity: false, null: true };
    /// False or `NULL`, what a `WHERE` clause or a policy rejects.
    pub const NOT_TRUE: Self = Self { truth: false, falsity: true, null: true };
    /// Any of the three.
    pub const ANY: Self = Self { truth: true, falsity: true, null: true };
    /// None of the three.
    pub const NONE: Self = Self { truth: false, falsity: false, null: false };

    /// The outcomes in either set.
    #[must_use]
    pub fn union(self, other: Self) -> Self {
        Self {
            truth: self.truth || other.truth,
            falsity: self.falsity || other.falsity,
            null: self.null || other.null,
        }
    }

    /// The outcomes in both sets.
    #[must_use]
    pub fn intersection(self, other: Self) -> Self {
        Self {
            truth: self.truth && other.truth,
            falsity: self.falsity && other.falsity,
            null: self.null && other.null,
        }
    }

    /// Whether the set is empty.
    #[must_use]
    pub fn is_empty(self) -> bool {
        !(self.truth || self.falsity || self.null)
    }

    /// The outcomes with true and false swapped, what `NOT` makes of them.
    #[must_use]
    pub fn negated(self) -> Self {
        Self { truth: self.falsity, falsity: self.truth, null: self.null }
    }
}

/// What an expression can evaluate to over every row it may see.
///
/// Every field over-approximates: `null` and `raises` say what may happen,
/// and `values` holds every non-`NULL` value that may occur.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Evaluation<Handle = Infallible> {
    ty: Option<Type<Handle>>,
    collation: TextRules,
    null: bool,
    errors: Errors,
    values: Values,
    numeric_scale: Interval<u32>,
    parsing: Parsing,
}

impl<Handle: Clone + Ord + Debug> Evaluation<Handle> {
    /// Builds an evaluation and normalizes its built-in values.
    #[must_use]
    pub fn new(
        ty: impl Into<Option<Type<Handle>>>,
        null: bool,
        raises: Raises,
        values: Values,
    ) -> Self {
        Self::reading(ty, null, raises, values)
    }

    /// [`Self::new`] of errors that may carry their message.
    #[must_use]
    pub(crate) fn reading(
        ty: impl Into<Option<Type<Handle>>>,
        null: bool,
        errors: impl Into<Errors>,
        values: Values,
    ) -> Self {
        let ty = ty.into();
        let collation = if ty == Some(Type::Builtin(BuiltinType::Name)) {
            TextRules::C
        } else {
            TextRules::DEFAULT
        };
        let mut evaluation = Self {
            ty,
            collation,
            null,
            errors: errors.into(),
            values,
            numeric_scale: Interval::unbounded(),
            parsing: Parsing::default(),
        };
        evaluation.normalise_builtin();
        evaluation
    }

    /// Nothing known: any value of `ty`, `NULL`, or an error.
    #[must_use]
    pub fn unknown(ty: impl Into<Option<Type<Handle>>>) -> Self {
        Self::new(ty, true, Raises::Any, Values::Unlisted(Unlisted::any()))
    }

    /// Always `NULL`.
    #[must_use]
    pub fn null(ty: impl Into<Option<Type<Handle>>>) -> Self {
        Self::new(ty, true, Raises::Never, Values::none())
    }

    /// Always `value`.
    #[must_use]
    pub fn known(value: PgValue, ty: impl Into<Option<Type<Handle>>>) -> Self {
        Self::new(ty, false, Raises::Never, Values::Listed(BTreeSet::from([value])))
    }

    /// Always raises an error, reported with `sqlstate` or with an unknown
    /// SQLSTATE for `None`.
    #[must_use]
    pub fn raising(
        ty: impl Into<Option<Type<Handle>>>,
        sqlstate: Option<sqlstate::SqlState>,
    ) -> Self {
        Self::new(ty, false, Raises::of(sqlstate), Values::none())
    }

    /// Always raises one of `errors`.
    #[must_use]
    pub(crate) fn failing(ty: impl Into<Option<Type<Handle>>>, errors: impl Into<Errors>) -> Self {
        Self::reading(ty, false, errors, Values::none())
    }

    /// Refused with `sqlstate` while PostgreSQL parses the expression,
    /// whatever decides it, with `message` where it is known.
    #[must_use]
    pub(crate) fn refused(
        ty: impl Into<Option<Type<Handle>>>,
        sqlstate: sqlstate::SqlState,
        message: Option<String>,
    ) -> Self {
        Self::impossible(ty).with_parsing(Parsing::refusing(Errors::new(sqlstate, message)))
    }

    /// No outcome at all, what an expression evaluates to over no row.
    #[must_use]
    pub fn impossible(ty: impl Into<Option<Type<Handle>>>) -> Self {
        Self::new(ty, false, Raises::Never, Values::none())
    }

    /// A condition taking `outcomes`, raising what `raises` names.
    #[must_use]
    pub fn condition(outcomes: Outcomes, raises: Raises) -> Self {
        Self::deciding(outcomes, raises)
    }

    /// [`Self::condition`] of errors that may carry their message.
    #[must_use]
    pub(crate) fn deciding(outcomes: Outcomes, errors: impl Into<Errors>) -> Self {
        let mut values = BTreeSet::new();
        if outcomes.truth {
            values.insert(PgValue::Boolean(true));
        }
        if outcomes.falsity {
            values.insert(PgValue::Boolean(false));
        }
        Self::reading(
            Type::Builtin(BuiltinType::Boolean),
            outcomes.null,
            errors,
            Values::Listed(values),
        )
    }

    /// The type of the values.
    #[must_use]
    pub fn ty(&self) -> Option<&Type<Handle>> {
        self.ty.as_ref()
    }

    /// The type's value category under the expression's collation.
    #[must_use]
    pub fn scalar<C: Context<Type = Handle>>(&self, context: &C) -> ScalarType {
        let category = self.ty.as_ref().map_or(ScalarType::Unknown, |ty| ty.scalar(context));
        if category.is_text() { ScalarType::Text(self.collation) } else { category }
    }

    /// The expression's collation.
    #[must_use]
    pub const fn collation(&self) -> TextRules {
        self.collation
    }

    /// The same facts under another collation.
    #[must_use]
    pub fn with_collation(mut self, collation: TextRules) -> Self {
        self.collation = collation;
        self
    }

    /// Whether its type carries a collation, as text and arrays of text do.
    pub(crate) fn collatable<C: Context<Type = Handle>>(&self, context: &C) -> bool {
        self.scalar(context).is_text()
            || self
                .ty
                .as_ref()
                .and_then(|ty| ty.element(context))
                .is_some_and(|element| element.scalar(context).is_text())
    }

    /// The collation PostgreSQL derives for a call or an operator over
    /// `operands` from their collatable ones.
    pub(crate) fn derived_collation<'o, C: Context<Type = Handle>>(
        operands: impl IntoIterator<Item = &'o Self>,
        context: &C,
    ) -> Derived
    where
        Handle: 'o,
    {
        TextRules::derived(
            operands.into_iter().filter(|operand| operand.collatable(context)).map(Self::collation),
        )
    }

    /// The result of a call or an operator under the collation its operands
    /// derive, where its type is collatable or unknown, since a result of
    /// unknown type may be text, and refused where their explicit
    /// collations clash. Without derived rules it keeps the collation of its
    /// type.
    #[must_use]
    pub(crate) fn with_derived_collation<C: Context<Type = Handle>>(
        self,
        derived: Derived,
        context: &C,
    ) -> Self {
        let evaluation = match derived.rules {
            Some(collation)
                if self.collatable(context) || self.scalar(context) == ScalarType::Unknown =>
            {
                self.with_collation(collation)
            }
            _ => self,
        };
        evaluation.with_collation_mismatch(derived.mismatch)
    }

    /// The same facts where two explicit collations may clash, which
    /// PostgreSQL refuses while it parses the expression.
    #[must_use]
    pub(crate) fn with_collation_mismatch(self, mismatch: CollationMismatch) -> Self {
        self.with_parsing(mismatch.parsing())
    }

    /// The non-`NULL` values it may take.
    #[must_use]
    pub fn values(&self) -> &Values {
        &self.values
    }

    /// Whether a value it holds may be an infinity. A type without one, as
    /// `time` or `text`, holds none.
    #[must_use]
    pub fn may_be_infinite(&self) -> bool {
        match &self.values {
            Values::Listed(values) => {
                // An untyped literal takes the type of its context, which may
                // read its text as an infinity.
                let untyped = self.ty().and_then(Type::builtin) == Some(BuiltinType::Unknown);
                values.iter().any(|value| {
                    is_infinite(value)
                        || (untyped
                            && matches!(value, PgValue::Text(text) if spells_infinity(text)))
                })
            }
            Values::Unlisted(unlisted) => {
                let Some(ty) = self.ty().and_then(Type::builtin) else { return true };
                match infinities(ty) {
                    Some(pair) => !pair.iter().all(|infinity| unlisted.excluded.contains(infinity)),
                    None => {
                        matches!(
                            ty,
                            BuiltinType::Numeric(_)
                                | BuiltinType::Real
                                | BuiltinType::DoublePrecision
                        )
                    }
                }
            }
        }
    }

    /// Whether it may be `NULL`.
    #[must_use]
    pub fn may_be_null(&self) -> bool {
        self.null
    }

    /// Whether it may raise an error.
    #[must_use]
    pub fn may_raise(&self) -> bool {
        self.errors.may_raise()
    }

    /// The errors it may raise. Where it always raises, a single SQLSTATE
    /// is the one PostgreSQL reports on every row.
    #[must_use]
    pub fn raises(&self) -> Raises {
        self.errors.raises()
    }

    /// The primary message PostgreSQL 18 reports every error of
    /// [`Self::raises`] with, as PostgreSQL words it, and `None` where no
    /// single message is known. Where it always raises, this is the message
    /// of the error every row raises.
    #[must_use]
    pub fn raises_message(&self) -> Option<&str> {
        self.errors.message()
    }

    /// [`Self::raises`] with the message the errors share.
    pub(crate) fn errors(&self) -> Errors {
        self.errors.clone()
    }

    /// Whether every evaluation that does not raise is `NULL`.
    #[must_use]
    pub fn is_always_null(&self) -> bool {
        self.values.is_empty() && !self.may_raise() && self.null
    }

    /// Whether it is the untyped `NULL`, an `Unknown` with no value that
    /// never raises, which reads as the type of its context.
    #[must_use]
    pub fn is_untyped_null(&self) -> bool {
        self.ty.is_none() && self.is_always_null()
    }

    /// Whether it is an untyped literal or an untyped `NULL`.
    #[must_use]
    pub fn is_untyped(&self) -> bool {
        self.ty == Some(Type::Builtin(BuiltinType::Unknown)) || self.is_untyped_null()
    }

    /// Whether every evaluation raises an error.
    #[must_use]
    pub fn always_raises(&self) -> bool {
        self.values.is_empty() && !self.null && self.may_raise()
    }

    /// Whether this is the nothing-known reading over the untyped
    /// `Unknown`: nullable, able to raise, and admitting any value. The
    /// forward pass answers it when it gives up at the depth limit, and a
    /// callee may resolve to it. Either way it carries no information, so
    /// the backward pass reads it as "narrow nothing": restricting a
    /// subject on a reading that admits every value would rule out the
    /// solutions where the subject takes one of the other values. A
    /// genuine raising value is value-less, which keeps it apart.
    #[must_use]
    pub fn is_uninformative(&self) -> bool {
        self.ty.is_none()
            && self.null
            && self.raises() == Raises::Any
            && matches!(self.values, Values::Unlisted(_))
    }

    /// Whether it has no outcome at all, not even an error.
    #[must_use]
    pub fn is_impossible(&self) -> bool {
        self.values.is_empty() && !self.null && !self.may_raise()
    }

    /// Whether it may be the value `value`.
    #[must_use]
    pub fn may_be(&self, value: &PgValue) -> bool {
        self.values.admits(value)
    }

    /// Whether it may be true.
    #[must_use]
    pub fn may_be_true(&self) -> bool {
        self.may_be(&PgValue::Boolean(true))
    }

    /// Whether it may be false.
    #[must_use]
    pub fn may_be_false(&self) -> bool {
        self.may_be(&PgValue::Boolean(false))
    }

    /// Which of true, false and `NULL` it may be.
    #[must_use]
    pub fn outcomes(&self) -> Outcomes {
        Outcomes { truth: self.may_be_true(), falsity: self.may_be_false(), null: self.null }
    }

    /// The one value it takes whenever it neither is `NULL` nor raises.
    #[must_use]
    pub fn constant_value(&self) -> Option<&PgValue> {
        match &self.values {
            Values::Listed(listed) if listed.len() == 1 => listed.first(),
            _ => None,
        }
    }

    /// The one value it always takes: never `NULL`, never an error.
    #[must_use]
    pub fn constant(&self) -> Option<&PgValue> {
        self.constant_value().filter(|_| !self.null && !self.may_raise())
    }

    /// The interval the numbers it may take lie in.
    #[must_use]
    pub fn number_range(&self) -> Interval<PgNumeric> {
        crate::support::number_bounds(&self.values)
    }

    /// The interval the character lengths of the text it may take lie in.
    #[must_use]
    pub fn length_range(&self) -> Interval<u64> {
        crate::support::length_bounds(&self.values)
    }

    /// The common display scale of finite numeric outcomes, or `None` if absent
    /// or unknown.
    #[must_use]
    pub fn numeric_scale(&self) -> Option<u32> {
        if !self.has_finite_numbers() {
            return None;
        }
        match self.numeric_scale {
            Interval { low: Bound::Included(low), high: Bound::Included(high) } if low == high => {
                Some(low)
            }
            _ => None,
        }
    }

    pub(crate) fn has_finite_numbers(&self) -> bool {
        match &self.values {
            Values::Listed(listed) => listed.iter().any(finite_number),
            Values::Unlisted(_) => true,
        }
    }

    /// The display-scale interval of finite numeric outcomes.
    #[must_use]
    pub fn numeric_scale_range(&self) -> &Interval<u32> {
        &self.numeric_scale
    }

    pub(crate) fn with_numeric_scale(mut self, scale: Interval<u32>) -> Self {
        self.numeric_scale = if self.has_finite_numbers() { scale } else { Interval::unbounded() };
        if self.numeric_scale.is_empty() {
            match &mut self.values {
                Values::Listed(listed) => listed.retain(|value| !finite_number(value)),
                Values::Unlisted(unlisted) => {
                    self.values = Values::Listed(
                        [PgNumeric::NEG_INFINITY, PgNumeric::INFINITY, PgNumeric::NAN]
                            .into_iter()
                            .map(PgValue::Numeric)
                            .filter(|value| unlisted.admits(value))
                            .collect(),
                    );
                }
            }
            self.numeric_scale = Interval::unbounded();
        }
        self
    }

    /// The same values with the `NULL` possibility set to `null`.
    #[must_use]
    pub fn with_null(mut self, null: bool) -> Self {
        self.null = null;
        self
    }

    /// The same values raising what `raises` names.
    #[must_use]
    pub fn with_raises(self, raises: Raises) -> Self {
        self.with_errors(raises)
    }

    /// The same values raising `errors`.
    #[must_use]
    pub(crate) fn with_errors(mut self, errors: impl Into<Errors>) -> Self {
        self.errors = errors.into();
        self
    }

    /// What PostgreSQL may raise while it parses the expression.
    #[must_use]
    pub const fn parsing(&self) -> &Parsing {
        &self.parsing
    }

    /// The errors the dialect raises while it parses the expression, before
    /// any row runs, where it refuses the expression whatever the rows, and
    /// `None` where it may accept it.
    #[must_use]
    pub fn parse_refusal(&self) -> Option<Raises> {
        let raises = self.parsing.errors.raises();
        (self.parsing.refused && raises.may_raise()).then_some(raises)
    }

    /// The primary message PostgreSQL 18 reports for
    /// [`Self::parse_refusal`], as PostgreSQL words it, and `None` where no
    /// single message is known.
    #[must_use]
    pub fn parse_refusal_message(&self) -> Option<&str> {
        self.parsing.errors.message().filter(|_| self.parsing.refused)
    }

    /// The same facts where PostgreSQL may raise `parsing` while it parses
    /// the expression, after what the facts already carry and before anything
    /// in it runs, so that an expression it refuses raises those errors alone.
    #[must_use]
    pub fn with_parsing(mut self, parsing: Parsing) -> Self {
        let recorded = self.take_parsing();
        self.parsed(recorded.then(parsing))
    }

    /// Takes what PostgreSQL may raise while it parses the expression, which
    /// stays among the errors the expression raises.
    pub(crate) fn take_parsing(&mut self) -> Parsing {
        core::mem::take(&mut self.parsing)
    }

    /// [`Self::with_parsing`] of a `parsing` PostgreSQL meets before what
    /// the facts already carry.
    #[must_use]
    pub(crate) fn after_parsing(mut self, parsing: Parsing) -> Self {
        let recorded = self.take_parsing();
        self.parsed(parsing.then(recorded))
    }

    fn parsed(mut self, parsing: Parsing) -> Self {
        self.parsing = parsing;
        if self.parsing.refused {
            self.null = false;
            self.values = Values::none();
            self.errors = self.parsing.errors.clone();
        } else {
            self.errors |= self.parsing.errors.clone();
        }
        self
    }

    /// The same outcomes read as type `ty`.
    #[must_use]
    pub fn with_type(mut self, ty: impl Into<Option<Type<Handle>>>) -> Self {
        let ty = ty.into();
        if self.ty != ty {
            self.ty = ty;
            self.normalise_builtin();
        }
        self
    }

    /// The same `NULL` and error possibilities with the values `values`.
    #[must_use]
    pub fn with_values(mut self, values: Values) -> Self {
        self.values = values;
        self.normalise_builtin();
        self
    }

    /// The outcomes both evaluations allow.
    #[must_use]
    pub fn meet(&self, other: &Self) -> Self {
        let ty = if self.untyped_type() { &other.ty } else { &self.ty };
        Self::reading(
            ty.clone(),
            self.null && other.null,
            self.errors().meet(other.errors()),
            self.values.meet(&other.values),
        )
        .with_numeric_scale(self.numeric_scale.meet(&other.numeric_scale))
        .with_collation(if self.untyped_type() { other.collation } else { self.collation })
    }

    /// The outcomes either evaluation allows.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        let ty = if self.ty == other.ty || other.untyped_type() {
            self.ty.clone()
        } else if self.untyped_type() {
            other.ty.clone()
        } else {
            None
        };
        Self::reading(
            ty,
            self.null || other.null,
            self.errors() | other.errors(),
            self.values.join(&other.values),
        )
        .with_numeric_scale(if !self.has_finite_numbers() {
            other.numeric_scale.clone()
        } else if !other.has_finite_numbers() {
            self.numeric_scale.clone()
        } else {
            self.numeric_scale.hull(&other.numeric_scale)
        })
        .with_collation(if self.collation == other.collation {
            self.collation
        } else {
            TextRules::UNKNOWN
        })
    }

    fn untyped_type(&self) -> bool {
        self.ty.is_none() || self.ty == Some(Type::Builtin(BuiltinType::Unknown))
    }

    fn normalise_builtin(&mut self) {
        let category = match &self.ty {
            Some(Type::Builtin(builtin)) => ScalarType::from(*builtin),
            Some(Type::Catalog(_)) => ScalarType::Other,
            None => ScalarType::Unknown,
        };
        self.normalise_category(category, None);
        self.normalise_numeric_scale(self.ty.as_ref().and_then(Type::builtin));
    }

    /// Normalizes values using the context's type definitions.
    pub fn normalise<C: Context<Type = Handle>>(&mut self, context: &C) {
        if !matches!(self.ty, Some(Type::Catalog(_))) {
            return;
        }
        let category = self.scalar(context);
        let labels = self.ty.as_ref().and_then(|ty| ty.enum_labels(context));
        self.normalise_category(category, labels);
        self.normalise_numeric_scale(self.ty.as_ref().and_then(|ty| ty.base(context).builtin()));
    }

    fn normalise_numeric_scale(&mut self, builtin: Option<BuiltinType>) {
        if self.values.is_empty() {
            self.numeric_scale = Interval::unbounded();
            return;
        }
        match builtin {
            Some(BuiltinType::Numeric(Some(typmod))) => {
                self.numeric_scale = Interval::point(u32::try_from(typmod.scale()).unwrap_or(0));
            }
            Some(BuiltinType::Smallint | BuiltinType::Integer | BuiltinType::Bigint) => {
                self.numeric_scale = Interval::point(0);
            }
            Some(builtin) if !ScalarType::from(builtin).is_number() => {
                self.numeric_scale = Interval::unbounded();
            }
            _ => {}
        }
    }

    fn normalise_category(
        &mut self,
        category: ScalarType,
        labels: Option<&[alloc::string::String]>,
    ) {
        self.drop_values_outside_type(category, labels);
        if let Values::Listed(listed) = &self.values
            && listed.len() > LISTED_LIMIT
        {
            self.values = Values::Unlisted(hull_of(listed));
            return;
        }
        let Values::Unlisted(unlisted) = &mut self.values else {
            return;
        };
        if unlisted.length.low == Bound::Unbounded {
            unlisted.length.low = Bound::Included(0);
        }
        match category {
            ScalarType::Boolean => {
                let listed = [false, true]
                    .into_iter()
                    .map(PgValue::Boolean)
                    .filter(|value| !unlisted.excluded.contains(value))
                    .collect();
                self.values = Values::Listed(listed);
            }
            ScalarType::Enum if labels.is_some_and(|labels| labels.len() <= LISTED_LIMIT) => {
                let listed = labels
                    .into_iter()
                    .flatten()
                    .map(|label| PgValue::Text(label.clone()))
                    .filter(|value| unlisted.admits(value))
                    .collect();
                self.values = Values::Listed(listed);
            }
            ScalarType::Integer(integer) => {
                let (min, max) = integer.range().into_inner();
                match integer_limits(&mut unlisted.numbers, min, max) {
                    (Some(low), Some(high)) if low <= high => {
                        let count = i128::from(high) - i128::from(low) + 1;
                        if usize::try_from(count).is_ok_and(|count| count <= LISTED_LIMIT) {
                            let listed = (low..=high)
                                .map(PgValue::Integer)
                                .filter(|value| !unlisted.excluded.contains(value))
                                .collect();
                            self.values = Values::Listed(listed);
                        }
                    }
                    // An endpoint the type's range cannot hold admits no
                    // value of the type, as does an empty range.
                    _ => {
                        self.values = Values::none();
                    }
                }
            }
            ScalarType::Text(_)
                if unlisted.length.contains(&0)
                    && !unlisted.length.contains(&1)
                    && unlisted.length.high != Bound::Unbounded =>
            {
                let empty = PgValue::Text(alloc::string::String::new());
                let listed = BTreeSet::from([empty])
                    .into_iter()
                    .filter(|value| !unlisted.excluded.contains(value))
                    .collect();
                self.values = Values::Listed(listed);
            }
            _ => {}
        }
        let numbers_admit_nothing = |unlisted: &Unlisted| {
            match (&unlisted.numbers.low, &unlisted.numbers.high) {
                (Bound::Included(low), Bound::Included(high)) if low == high => {
                    unlisted.excluded.contains(&PgValue::Numeric(low.clone()))
                }
                _ => unlisted.numbers.is_empty(),
            }
        };
        if let Values::Unlisted(unlisted) = &self.values
            && ((category.is_number() && numbers_admit_nothing(unlisted))
                || (category.is_text() && unlisted.length.is_empty()))
        {
            self.values = Values::none();
        }
    }

    /// Drops the listed values the type cannot hold, as a type resolution
    /// such as a `meet` against a subject's type may leave them behind.
    fn drop_values_outside_type(
        &mut self,
        category: ScalarType,
        labels: Option<&[alloc::string::String]>,
    ) {
        let Values::Listed(listed) = &self.values else {
            return;
        };
        let keep = |value: &PgValue| {
            match category {
                ScalarType::Unknown
                | ScalarType::UnknownLiteral
                | ScalarType::Float
                | ScalarType::Other => true,
                ScalarType::Enum => {
                    matches!(value, PgValue::Text(label) if labels.is_none_or(|labels| labels.contains(label)))
                }
                ScalarType::Boolean => matches!(value, PgValue::Boolean(_)),
                ScalarType::Integer(target) => {
                    match value {
                        PgValue::Integer(value) => {
                            let (min, max) = target.range().into_inner();
                            *value >= min && *value <= max
                        }
                        // A numeric value may stand for the same integer.
                        PgValue::Numeric(value) => {
                            let (min, max) = target.range().into_inner();
                            value.is_integral()
                                && *value >= PgNumeric::from(min)
                                && *value <= PgNumeric::from(max)
                        }
                        _ => false,
                    }
                }
                ScalarType::Numeric => value.as_numeric().is_some(),
                ScalarType::Text(_) => matches!(value, PgValue::Text(_)),
                ScalarType::Date => matches!(value, PgValue::Date(_)),
                // A date reads as its midnight in a timestamp context.
                ScalarType::Timestamp => {
                    matches!(value, PgValue::Timestamp(_) | PgValue::Date(_))
                }
                ScalarType::Array => matches!(value, PgValue::Array(_)),
            }
        };
        if listed.iter().any(|value| !keep(value)) {
            let kept: BTreeSet<PgValue> =
                listed.iter().filter(|value| keep(value)).cloned().collect();
            self.values = Values::Listed(kept);
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeSet;
    use core::{cmp::Ordering, ops::Bound};

    use super::*;
    use crate::guarantees::{Guarantees, Subject};

    fn num(text: &str) -> PgNumeric {
        PgNumeric::parse(text).unwrap()
    }

    #[test]
    fn evaluations_raising_different_sqlstates_still_always_raise() {
        let ty = Type::Builtin(BuiltinType::Integer);
        let syntax = Evaluation::<Infallible>::raising(
            ty.clone(),
            Some(sqlstate::pg::INVALID_TEXT_REPRESENTATION),
        );
        let range =
            Evaluation::<Infallible>::raising(ty, Some(sqlstate::pg::NUMERIC_VALUE_OUT_OF_RANGE));
        for evaluation in [syntax.join(&range), syntax.meet(&range)] {
            assert!(evaluation.always_raises());
            assert_eq!(evaluation.raises(), Raises::Any);
        }
        assert_eq!(
            syntax.join(&syntax).raises(),
            Raises::Only(sqlstate::pg::INVALID_TEXT_REPRESENTATION)
        );
    }

    #[test]
    fn tighter_orders_bounds() {
        // An excluded side admits fewer values than an included one
        assert_eq!(
            tighter(&Bound::Excluded(num("5")), &Bound::Included(num("5")), true),
            Ordering::Less
        );
        assert_eq!(
            tighter(&Bound::Included(num("5")), &Bound::Excluded(num("5")), true),
            Ordering::Greater
        );
        assert_eq!(
            tighter(&Bound::Included(num("5")), &Bound::Included(num("5")), false),
            Ordering::Equal
        );
        // A lower bound nearer the value is tighter
        assert_eq!(
            tighter(&Bound::Included(num("3")), &Bound::Included(num("5")), true),
            Ordering::Greater
        );
        // An upper bound nearer the value is tighter
        assert_eq!(
            tighter(&Bound::Included(num("5")), &Bound::Included(num("3")), false),
            Ordering::Greater
        );
        assert_eq!(
            tighter(&Bound::<PgNumeric>::Unbounded, &Bound::<PgNumeric>::Unbounded, true),
            Ordering::Equal
        );
        assert_eq!(
            tighter(&Bound::<PgNumeric>::Unbounded, &Bound::Included(num("5")), true),
            Ordering::Greater
        );
        assert_eq!(
            tighter(&Bound::Included(num("5")), &Bound::<PgNumeric>::Unbounded, false),
            Ordering::Less
        );
    }

    #[test]
    fn interval_meet_and_hull() {
        assert!(Interval::<u64>::unbounded().is_unbounded());
        assert!(!Interval::point(1u64).is_unbounded());
        // The tighter low wins a meet, the looser low wins a hull
        let open = Interval { low: Bound::Excluded(5u64), high: Bound::Unbounded };
        let closed = Interval { low: Bound::Included(5u64), high: Bound::Unbounded };
        assert_eq!(open.meet(&closed), open);
        assert_eq!(open.hull(&closed), closed);
        // An excluded endpoint keeps its value out
        assert!(!open.contains(&5));
        assert!(closed.contains(&5));
        // An empty interval admits nothing
        assert!(Interval { low: Bound::Included(5u64), high: Bound::Included(4u64) }.is_empty());
    }

    #[test]
    fn unlisted_admits_by_number_and_length() {
        let mut unlisted = Unlisted::any();
        unlisted.numbers =
            Interval { low: Bound::Included(num("10")), high: Bound::Included(num("20")) };
        unlisted.length = Interval::point(2);
        unlisted.excluded.insert(PgValue::Integer(15));
        assert!(!unlisted.admits(&PgValue::Integer(15)));
        assert!(!unlisted.admits(&PgValue::Integer(5)));
        assert!(unlisted.admits(&PgValue::Text(alloc::string::String::from("ab"))));
        assert!(!unlisted.admits(&PgValue::Text(alloc::string::String::from("abc"))));
    }

    #[test]
    fn join_widens_the_unlisted_side() {
        let listed = Evaluation::<Infallible>::new(
            None,
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Integer(1),
                PgValue::Text(alloc::string::String::from("ab")),
            ])),
        );
        // A narrow numeric reading joins against the listed side: the
        // intervals widen to hold every member
        let narrow = Evaluation::<Infallible>::new(
            Type::Builtin(BuiltinType::Numeric(None)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval::point(num("2")),
                length: Interval::point(3),
            }),
        );
        let joined = listed.join(&narrow);
        assert_eq!(joined.ty(), Some(&Type::Builtin(BuiltinType::Numeric(None))));
        assert_eq!(
            joined.values(),
            &Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval {
                    low: Bound::Included(num("1")),
                    high: Bound::Included(num("2"))
                },
                length: Interval { low: Bound::Included(2), high: Bound::Included(3) },
            })
        );
        // A join against a typed evaluation resolves the type
        let typed = Evaluation::<Infallible>::unknown(None).join(&Evaluation::<Infallible>::known(
            PgValue::Integer(1),
            Type::Builtin(BuiltinType::Integer),
        ));
        assert_eq!(typed.ty(), Some(&Type::Builtin(BuiltinType::Integer)));
        // Two unrelated types join to an `Other` naming no type
        let mixed = Evaluation::<Infallible>::known(
            PgValue::Text(alloc::string::String::from("a")),
            Type::Builtin(BuiltinType::Text),
        )
        .join(&Evaluation::<Infallible>::known(
            PgValue::Integer(1),
            Type::Builtin(BuiltinType::Integer),
        ));
        assert_eq!(mixed.ty(), None);
    }

    #[test]
    fn hull_of_reads_the_envelope() {
        let integers: BTreeSet<PgValue> = (1..=65).map(PgValue::Integer).collect();
        let hull = hull_of(&integers);
        assert_eq!(
            hull.numbers,
            Interval { low: Bound::Included(num("1")), high: Bound::Included(num("65")) }
        );
        assert!(hull.length.is_unbounded());
        let texts: BTreeSet<PgValue> = BTreeSet::from([
            PgValue::Text(alloc::string::String::from("ab")),
            PgValue::Text(alloc::string::String::from("c")),
        ]);
        let hull = hull_of(&texts);
        assert_eq!(hull.length, Interval { low: Bound::Included(1), high: Bound::Included(2) });
        assert!(hull.numbers.is_unbounded());
        // A mixed hull is unbounded on both sides
        let mixed = hull_of(&BTreeSet::from([
            PgValue::Integer(1),
            PgValue::Text(alloc::string::String::from("ab")),
        ]));
        assert!(mixed.numbers.is_unbounded());
        assert!(mixed.length.is_unbounded());
    }

    #[test]
    fn integer_clamping_matches_interval_intersection() {
        let mut bounds = vec![Bound::Unbounded];
        for spelling in [
            "-Infinity",
            "-9223372036854775809",
            "-3.5",
            "0",
            "3.5",
            "32767",
            "32768",
            "2147483647",
            "9223372036854775807",
            "9223372036854775808",
            "Infinity",
            "NaN",
        ] {
            let value = num(spelling);
            bounds.extend([Bound::Included(value.clone()), Bound::Excluded(value)]);
        }
        for (minimum, maximum) in [
            (i64::from(i16::MIN), i64::from(i16::MAX)),
            (i64::from(i32::MIN), i64::from(i32::MAX)),
            (i64::MIN, i64::MAX),
        ] {
            for low in &bounds {
                for high in &bounds {
                    let mut actual = Interval { low: low.clone(), high: high.clone() };
                    let expected = actual.meet(&Interval {
                        low: Bound::Included(PgNumeric::from(minimum)),
                        high: Bound::Included(PgNumeric::from(maximum)),
                    });
                    let endpoints = (integer_low(&expected.low), integer_high(&expected.high));
                    assert_eq!(integer_limits(&mut actual, minimum, maximum), endpoints);
                    assert_eq!(actual, expected);
                }
            }
        }
    }

    #[test]
    fn integer_ends_of_the_number_interval() {
        // `integer_low`
        assert_eq!(integer_low(&Bound::Unbounded), None);
        assert_eq!(integer_low(&Bound::Included(num("5.1"))), Some(6));
        assert_eq!(integer_low(&Bound::Included(num("5"))), Some(5));
        assert_eq!(integer_low(&Bound::Excluded(num("5"))), Some(6));
        assert_eq!(integer_low(&Bound::Excluded(num("4.9"))), Some(5));
        // `integer_high`
        assert_eq!(integer_high(&Bound::Unbounded), None);
        assert_eq!(integer_high(&Bound::Included(num("5.9"))), Some(5));
        assert_eq!(integer_high(&Bound::Included(num("5"))), Some(5));
        assert_eq!(integer_high(&Bound::Excluded(num("5.1"))), Some(5));
        assert_eq!(integer_high(&Bound::Excluded(num("5"))), Some(4));
    }

    #[test]
    fn impossible_evaluation() {
        assert!(
            Evaluation::<Infallible>::impossible(Type::Builtin(BuiltinType::Text)).is_impossible()
        );
        assert!(!Evaluation::<Infallible>::null(Type::Builtin(BuiltinType::Text)).is_impossible());
        assert!(
            !Evaluation::<Infallible>::raising(Type::Builtin(BuiltinType::Text), None)
                .is_impossible()
        );
    }

    #[test]
    fn normalise_enumerates_small_integer_intervals() {
        let int4 = Type::Builtin(BuiltinType::Integer);
        // A small interval enumerates its members, honouring exclusions
        let evaluation = Evaluation::<Infallible>::new(
            int4.clone(),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::from([PgValue::Integer(4)]),
                numbers: Interval {
                    low: Bound::Included(num("1")),
                    high: Bound::Included(num("5")),
                },
                length: Interval::unbounded(),
            }),
        );
        assert_eq!(
            evaluation.values(),
            &Values::Listed(BTreeSet::from([
                PgValue::Integer(1),
                PgValue::Integer(2),
                PgValue::Integer(3),
                PgValue::Integer(5)
            ]))
        );
        // An interval past the listing limit stays a hull
        let evaluation = Evaluation::<Infallible>::new(
            Type::Builtin(BuiltinType::Bigint),
            false,
            Raises::Never,
            Values::Listed((1..=65).map(PgValue::Integer).collect()),
        );
        assert_eq!(
            evaluation.values(),
            &Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval {
                    low: Bound::Included(num("1")),
                    high: Bound::Included(num("65"))
                },
                // the hull path widens before the length lower bound is set
                length: Interval::unbounded(),
            })
        );
        // An inverted integer range admits no value of the type
        let evaluation = Evaluation::<Infallible>::new(
            int4,
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval {
                    low: Bound::Included(num("5")),
                    high: Bound::Included(num("4")),
                },
                length: Interval::unbounded(),
            }),
        );
        assert!(evaluation.values().is_empty());
        // A low bound past the type's range admits no value
        let evaluation = Evaluation::<Infallible>::new(
            Type::Builtin(BuiltinType::Bigint),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval {
                    low: Bound::Excluded(num(&i64::MAX.to_string())),
                    high: Bound::Included(num(&i64::MAX.to_string())),
                },
                length: Interval::unbounded(),
            }),
        );
        assert!(evaluation.values().is_empty());
    }

    #[test]
    fn normalise_collapses_the_empty_string() {
        let text = Type::Builtin(BuiltinType::Text);
        let length = |low: Bound<u64>, high: Bound<u64>| {
            Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval::unbounded(),
                length: Interval { low, high },
            }
        };
        // Only the empty string fits
        let evaluation = Evaluation::<Infallible>::new(
            text.clone(),
            false,
            Raises::Never,
            Values::Unlisted(length(Bound::Included(0), Bound::Included(0))),
        );
        assert_eq!(
            evaluation.values(),
            &Values::Listed(BTreeSet::from([PgValue::Text(alloc::string::String::new())]))
        );
        // An excluded empty string leaves no value
        let mut excluded = length(Bound::Included(0), Bound::Included(0));
        excluded.excluded.insert(PgValue::Text(alloc::string::String::new()));
        let evaluation = Evaluation::<Infallible>::new(
            text.clone(),
            false,
            Raises::Never,
            Values::Unlisted(excluded),
        );
        assert!(evaluation.values().is_empty());
        // An interval still admitting one character stays unlisted
        let evaluation = Evaluation::<Infallible>::new(
            text,
            false,
            Raises::Never,
            Values::Unlisted(length(Bound::Included(0), Bound::Included(1))),
        );
        assert!(matches!(evaluation.values(), Values::Unlisted(_)));
    }

    #[test]
    fn normalise_drops_values_the_type_cannot_hold() {
        // An `int4` holds integers and the integrals in its range, not
        // fractions, out-of-range numerics or text
        let evaluation = Evaluation::<Infallible>::new(
            Type::Builtin(BuiltinType::Integer),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Integer(1),
                PgValue::Numeric(num("2")),
                PgValue::Numeric(num("2.5")),
                PgValue::Numeric(num("4294967296")),
                PgValue::Text(alloc::string::String::from("a")),
            ])),
        );
        assert_eq!(
            evaluation.values(),
            &Values::Listed(BTreeSet::from([PgValue::Integer(1), PgValue::Numeric(num("2")),]))
        );
        // A `smallint` range is narrower still
        let evaluation = Evaluation::<Infallible>::new(
            Type::Builtin(BuiltinType::Smallint),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Numeric(num("32767")),
                PgValue::Numeric(num("32768")),
            ])),
        );
        assert_eq!(
            evaluation.values(),
            &Values::Listed(BTreeSet::from([PgValue::Numeric(num("32767"))]))
        );
        // A `timestamp` holds timestamps and their midnights, not text
        let date = sql_values::postgres::parse_date("2024-02-29").unwrap();
        let timestamp = sql_values::postgres::parse_timestamp("2024-02-29 12:34:56").unwrap();
        let evaluation = Evaluation::<Infallible>::new(
            Type::Builtin(BuiltinType::Timestamp(None)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Date(date),
                PgValue::Timestamp(timestamp),
                PgValue::Text(alloc::string::String::from("a")),
            ])),
        );
        assert_eq!(
            evaluation.values(),
            &Values::Listed(BTreeSet::from([PgValue::Date(date), PgValue::Timestamp(timestamp)]))
        );
        // A `date` keeps only its dates
        let evaluation = Evaluation::<Infallible>::new(
            Type::Builtin(BuiltinType::Date),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Date(date), PgValue::Timestamp(timestamp)])),
        );
        assert_eq!(evaluation.values(), &Values::Listed(BTreeSet::from([PgValue::Date(date)])));
        // A `boolean` keeps only booleans
        let evaluation = Evaluation::<Infallible>::new(
            Type::Builtin(BuiltinType::Boolean),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Boolean(true), PgValue::Integer(1)])),
        );
        assert_eq!(evaluation.values(), &Values::Listed(BTreeSet::from([PgValue::Boolean(true)])));
        // A `numeric` keeps only numbers
        let evaluation = Evaluation::<Infallible>::new(
            Type::Builtin(BuiltinType::Numeric(None)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Numeric(num("1.5")),
                PgValue::Text(alloc::string::String::from("1")),
            ])),
        );
        assert_eq!(
            evaluation.values(),
            &Values::Listed(BTreeSet::from([PgValue::Numeric(num("1.5"))]))
        );
    }

    #[test]
    fn values_meet_and_join() {
        let text = |text: &str| PgValue::Text(alloc::string::String::from(text));
        // A listed meet keeps the shared members
        assert_eq!(
            Values::Listed(BTreeSet::from([PgValue::Integer(1), PgValue::Integer(2)]))
                .meet(&Values::Listed(BTreeSet::from([PgValue::Integer(2), text("a")]))),
            Values::Listed(BTreeSet::from([PgValue::Integer(2)]))
        );
        // A listed side filters through the unlisted side
        let unlisted = Unlisted {
            excluded: BTreeSet::from([PgValue::Integer(1)]),
            numbers: Interval::unbounded(),
            length: Interval::point(1),
        };
        assert_eq!(
            Values::Listed(BTreeSet::from([PgValue::Integer(1), text("a")]))
                .meet(&Values::Unlisted(unlisted)),
            Values::Listed(BTreeSet::from([text("a")]))
        );
        // A listed join unions the members
        assert_eq!(
            Values::Listed(BTreeSet::from([PgValue::Integer(1)]))
                .join(&Values::Listed(BTreeSet::from([text("a")]))),
            Values::Listed(BTreeSet::from([PgValue::Integer(1), text("a")]))
        );
        // An unlisted join keeps the common exclusions
        let left = Unlisted {
            excluded: BTreeSet::from([PgValue::Integer(1)]),
            numbers: Interval::unbounded(),
            length: Interval::unbounded(),
        };
        let right = Unlisted {
            excluded: BTreeSet::from([text("a")]),
            numbers: Interval::unbounded(),
            length: Interval::unbounded(),
        };
        assert_eq!(
            Values::Unlisted(left).join(&Values::Unlisted(right)),
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval::unbounded(),
                length: Interval::unbounded(),
            })
        );
    }

    /// The ranges of a listed set read the members of each kind, whatever
    /// the other members are.
    #[test]
    fn listed_ranges_read_the_members_of_their_kind() {
        let mixed = Evaluation::<Infallible>::new(
            None,
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(1), PgValue::Text("ab".to_string())])),
        );
        assert_eq!(mixed.number_range(), Interval::point(PgNumeric::from(1)));
        assert_eq!(mixed.length_range(), Interval::point(2));
    }

    /// A point interval whose one value is excluded admits nothing.
    #[test]
    fn an_excluded_point_admits_nothing() {
        let five = || PgNumeric::from(5);
        let point = || Interval { low: Bound::Included(five()), high: Bound::Included(five()) };
        let degenerate = || {
            Evaluation::<Infallible>::new(
                Type::Builtin(BuiltinType::Numeric(None)),
                false,
                Raises::Never,
                Values::Unlisted(Unlisted {
                    excluded: BTreeSet::from([PgValue::Numeric(five())]),
                    numbers: point(),
                    length: Interval::unbounded(),
                }),
            )
        };
        assert!(degenerate().is_impossible());
        let mut guarantees = Guarantees::new();
        guarantees.restrict(Subject::Reference("x"), degenerate());
        assert!(guarantees.is_impossible());
    }
}
