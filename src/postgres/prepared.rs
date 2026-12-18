//! PostgreSQL's comparison of concrete values under operand types resolved
//! once, for a consumer that applies one comparison to many value pairs.

mod column;

use alloc::{string::String, vec::Vec};
use core::cmp::Ordering;

use sql_values::postgres::{PgFloat8, PgInterval, PgValue, PgValueRef};
use sqlparser::ast::BinaryOperator;
use sqlstate::{SqlState, pg};

use super::comparison::PairRule;
use crate::{
    Context, Raises, Type,
    domain::{Evaluation, Values},
    forward::fold::Category,
    scalar::{ScalarType, TextRules, ValueOrder},
};

/// A comparison operator PostgreSQL applies to two values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ComparisonOperator {
    /// `=`.
    Eq,
    /// `<>`.
    NotEq,
    /// `<`.
    Lt,
    /// `<=`.
    LtEq,
    /// `>`.
    Gt,
    /// `>=`.
    GtEq,
    /// `IS DISTINCT FROM`, under the operand types' `=`.
    IsDistinctFrom,
    /// `IS NOT DISTINCT FROM`, under the operand types' `=`.
    IsNotDistinctFrom,
}

impl ComparisonOperator {
    /// The strict operator `op` names, `None` for any other binary operator.
    #[must_use]
    pub fn from_binary(op: &BinaryOperator) -> Option<Self> {
        Some(match op {
            BinaryOperator::Eq => Self::Eq,
            BinaryOperator::NotEq => Self::NotEq,
            BinaryOperator::Lt => Self::Lt,
            BinaryOperator::LtEq => Self::LtEq,
            BinaryOperator::Gt => Self::Gt,
            BinaryOperator::GtEq => Self::GtEq,
            _ => return None,
        })
    }

    /// The operator that answers the same with its operands swapped, `<`
    /// for `>` and `<=` for `>=`, the rest unchanged.
    #[must_use]
    pub const fn commuted(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::LtEq => Self::GtEq,
            Self::Gt => Self::Lt,
            Self::GtEq => Self::LtEq,
            other => other,
        }
    }

    /// The operator PostgreSQL calls on two non-`NULL` values.
    fn binary(self) -> BinaryOperator {
        match self {
            Self::Eq | Self::IsDistinctFrom | Self::IsNotDistinctFrom => BinaryOperator::Eq,
            Self::NotEq => BinaryOperator::NotEq,
            Self::Lt => BinaryOperator::Lt,
            Self::LtEq => BinaryOperator::LtEq,
            Self::Gt => BinaryOperator::Gt,
            Self::GtEq => BinaryOperator::GtEq,
        }
    }

    /// Whether a `NULL` operand makes the answer `NULL`.
    fn strict(self) -> bool {
        !matches!(self, Self::IsDistinctFrom | Self::IsNotDistinctFrom)
    }
}

/// What PostgreSQL answers for a comparison of concrete values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Truth {
    /// `true`.
    True,
    /// `false`.
    False,
    /// `NULL`.
    Null,
    /// The evaluator cannot tell which answer PostgreSQL gives, whether
    /// `true`, `false`, `NULL` or an error.
    Undecided,
    /// PostgreSQL raises the error.
    Raises(ComparisonError),
}

impl Truth {
    #[inline]
    fn negated(self) -> Self {
        match self {
            Self::True => Self::False,
            Self::False => Self::True,
            other => other,
        }
    }
}

/// An error PostgreSQL raises comparing two values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ComparisonError {
    /// Two texts under conflicting implicit collations, which leave the
    /// comparison without a collation.
    IndeterminateCollation,
    /// Two texts under different explicit collations, which PostgreSQL
    /// refuses while it parses the comparison, whatever the values.
    CollationMismatch,
    /// A `numeric` past the range of `double precision`, read as one to
    /// compare with a `double precision`.
    NumericValueOutOfRange,
}

impl ComparisonError {
    /// The SQLSTATE PostgreSQL reports the error with.
    #[must_use]
    pub const fn sqlstate(self) -> SqlState {
        match self {
            Self::IndeterminateCollation => pg::INDETERMINATE_COLLATION,
            Self::CollationMismatch => pg::COLLATION_MISMATCH,
            Self::NumericValueOutOfRange => pg::NUMERIC_VALUE_OUT_OF_RANGE,
        }
    }
}

/// The orderings of two non-`NULL` values under which an operator holds,
/// `IS [NOT] DISTINCT FROM` holding as `<>` and `=` do.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Holds {
    less: bool,
    equal: bool,
    greater: bool,
}

impl Holds {
    const fn of(operator: ComparisonOperator) -> Self {
        let (less, equal, greater) = match operator {
            ComparisonOperator::Eq | ComparisonOperator::IsNotDistinctFrom => (false, true, false),
            ComparisonOperator::NotEq | ComparisonOperator::IsDistinctFrom => (true, false, true),
            ComparisonOperator::Lt => (true, false, false),
            ComparisonOperator::LtEq => (true, true, false),
            ComparisonOperator::Gt => (false, false, true),
            ComparisonOperator::GtEq => (false, true, true),
        };
        Self { less, equal, greater }
    }

    /// Whether the operator reads only whether the values are equal.
    const fn equality(self) -> bool {
        self.less == self.greater
    }

    #[inline]
    fn truth(self, ordering: Ordering) -> Truth {
        let holds = match ordering {
            Ordering::Less => self.less,
            Ordering::Equal => self.equal,
            Ordering::Greater => self.greater,
        };
        if holds { Truth::True } else { Truth::False }
    }
}

/// What decides two texts that differ in their bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Differing {
    /// Their byte order, under a collation that orders by byte.
    Bytes,
    /// Their inequality, under an equality operator and a collation that
    /// equates only identical texts.
    Unequal,
    /// Nothing the evaluator models.
    Open,
}

impl Differing {
    const fn of(rules: TextRules, holds: Holds) -> Self {
        match (holds.equality(), rules.identity_equality, rules.byte_order) {
            (true, true, _) => Self::Unequal,
            (false, _, true) => Self::Bytes,
            _ => Self::Open,
        }
    }
}

/// How a prepared comparison decides a pair of non-`NULL` values.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Rule {
    /// The values compare in their own order.
    Values,
    /// Enum labels, and arrays of them, compare in declaration order.
    Labels(Vec<String>),
    /// Texts compare under the resolved collation, a `char(n)` without its
    /// trailing spaces, identical texts as equal.
    Text(Differing),
    /// Texts compare as `char(n)` values under the resolved collation, each
    /// without its trailing spaces, identical texts as equal.
    Bpchar(Differing),
    /// Times and intervals compare as intervals, a `time` cast to one.
    Intervals,
    /// Numbers compare as `double precision`, a `real` widened exactly.
    Float8,
    /// The collations conflict, so every pair raises.
    Raises(ComparisonError),
    /// The evaluator does not model the values.
    Undecided,
}

/// A comparison operator resolved against two operand types, applied to
/// value pairs without a [`Context`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedComparison {
    operator: ComparisonOperator,
    holds: Holds,
    rule: Rule,
}

impl PreparedComparison {
    /// `operator` between a value of `left_type` under `left_collation` and a
    /// value of `right_type` under `right_collation`, the types the resolved
    /// operator takes once its coercions apply. `None` when PostgreSQL has
    /// no such comparison or a side is an untyped literal.
    #[must_use]
    pub fn new<C: Context>(
        left_type: &Type<C::Type>,
        left_collation: TextRules,
        operator: ComparisonOperator,
        right_type: &Type<C::Type>,
        right_collation: TextRules,
        context: &C,
    ) -> Option<Self> {
        let side = |ty: &Type<C::Type>, collation| {
            Evaluation::new(ty.clone(), false, Raises::Never, Values::none())
                .with_collation(collation)
        };
        let (left, right) = (side(left_type, left_collation), side(right_type, right_collation));
        if left.is_untyped() || right.is_untyped() {
            return None;
        }
        let rule = match PairRule::of(&left, &operator.binary(), &right, context) {
            PairRule::Refused => return None,
            PairRule::ConflictingCollations => {
                Rule::Raises(if left_collation.explicit && right_collation.explicit {
                    ComparisonError::CollationMismatch
                } else {
                    ComparisonError::IndeterminateCollation
                })
            }
            PairRule::Open { .. } | PairRule::CrossType { .. } => Rule::Undecided,
            PairRule::Ordered
            | PairRule::Category(Category::Number | Category::Boolean | Category::Timestamp) => {
                Rule::Values
            }
            PairRule::Float8 => Rule::Float8,
            PairRule::TimeInterval => Rule::Intervals,
            PairRule::Bpchar(_) => {
                return Some(Self::for_text(operator, left_collation, right_collation, true));
            }
            PairRule::BpcharText(_) | PairRule::Category(Category::Text(..)) => {
                return Some(Self::for_text(operator, left_collation, right_collation, false));
            }
            PairRule::Category(Category::Enum(labels)) => Rule::Labels(labels.to_vec()),
            // Text elements order under their collation, which decides only
            // what its rules allow.
            PairRule::Category(Category::Array(ScalarType::Text(rules), _)) => {
                let equality =
                    matches!(operator.binary(), BinaryOperator::Eq | BinaryOperator::NotEq);
                if rules.identity_equality && (rules.byte_order || equality) {
                    Rule::Values
                } else {
                    Rule::Undecided
                }
            }
            PairRule::Category(Category::Array(_, order)) => {
                match order {
                    Some(ValueOrder::Values) => Rule::Values,
                    Some(ValueOrder::Labels(labels)) => Rule::Labels(labels.to_vec()),
                    None => Rule::Undecided,
                }
            }
        };
        Some(Self { operator, holds: Holds::of(operator), rule })
    }

    /// Builds a resolved text comparison, trimming both sides when
    /// `blank_padded`.
    pub(super) fn for_text(
        operator: ComparisonOperator,
        left_collation: TextRules,
        right_collation: TextRules,
        blank_padded: bool,
    ) -> Self {
        let holds = Holds::of(operator);
        let differing = Differing::of(
            TextRules::resolved(left_collation, right_collation).unwrap_or(TextRules::UNKNOWN),
            holds,
        );
        let rule = if blank_padded { Rule::Bpchar(differing) } else { Rule::Text(differing) };
        Self { operator, holds, rule }
    }

    /// What PostgreSQL answers for `left` against `right`, `None` standing
    /// for `NULL`. A value of another type than its side's gives
    /// [`Truth::Undecided`].
    #[inline]
    #[must_use]
    pub fn apply(&self, left: Option<&PgValueRef<'_>>, right: Option<&PgValueRef<'_>>) -> Truth {
        match (left, right) {
            (Some(left), Some(right)) => self.pair(left, right),
            (None, None) => self.both_null(),
            _ => self.one_null(),
        }
    }

    /// The answer for a `NULL` against a value. `IS [NOT] DISTINCT FROM`
    /// reads a `NULL` as unequal to any value.
    #[inline]
    fn one_null(&self) -> Truth {
        self.null_answer(Ordering::Less)
    }

    /// The answer for two `NULL`s, which `IS [NOT] DISTINCT FROM` reads as
    /// equal.
    #[inline]
    fn both_null(&self) -> Truth {
        self.null_answer(Ordering::Equal)
    }

    /// The answer for a pair holding a `NULL`, which a strict operator reads
    /// as `NULL` and `IS [NOT] DISTINCT FROM` as ordered by `ordering`, save
    /// under a comparison PostgreSQL refuses outright.
    #[inline]
    fn null_answer(&self, ordering: Ordering) -> Truth {
        if let Rule::Raises(error @ ComparisonError::CollationMismatch) = self.rule {
            Truth::Raises(error)
        } else if self.operator.strict() {
            Truth::Null
        } else {
            self.holds.truth(ordering)
        }
    }

    /// Whether [`apply`](Self::apply) answers every pair of non-`NULL` values
    /// of the operand types with something other than [`Truth::Undecided`].
    #[must_use]
    pub fn always_decides(&self) -> bool {
        match &self.rule {
            Rule::Values | Rule::Labels(_) | Rule::Intervals | Rule::Float8 | Rule::Raises(_) => {
                true
            }
            Rule::Text(differing) | Rule::Bpchar(differing) => *differing != Differing::Open,
            Rule::Undecided => false,
        }
    }

    /// The operator applied to two non-`NULL` values.
    #[inline]
    fn pair(&self, left: &PgValueRef<'_>, right: &PgValueRef<'_>) -> Truth {
        let holds = self.holds;
        match &self.rule {
            Rule::Values => holds.truth(left.cmp(right)),
            Rule::Labels(labels) => holds.truth(ValueOrder::Labels(labels).compare(left, right)),
            Rule::Text(differing) => texts(holds, *differing, text(left), text(right)),
            Rule::Bpchar(differing) => {
                texts(holds, *differing, text(left).map(blankless), text(right).map(blankless))
            }
            Rule::Intervals => {
                match (interval(left), interval(right)) {
                    (Some(left), Some(right)) => holds.truth(left.cmp(&right)),
                    _ => Truth::Undecided,
                }
            }
            Rule::Float8 => {
                match (float8(left), float8(right)) {
                    (Err(error), _) | (_, Err(error)) => Truth::Raises(error),
                    (Ok(Some(left)), Ok(Some(right))) => holds.truth(left.cmp(&right)),
                    _ => Truth::Undecided,
                }
            }
            Rule::Raises(error) => Truth::Raises(*error),
            Rule::Undecided => Truth::Undecided,
        }
    }
}

/// The text a value compares by, a `char(n)` without its trailing spaces.
#[inline]
fn text<'a>(value: &'a PgValueRef<'_>) -> Option<&'a str> {
    match value {
        PgValueRef::Bpchar(bpchar) => Some(bpchar.as_text()),
        PgValueRef::Text(text) => Some(text),
        _ => None,
    }
}

/// A text read as a `char(n)`, without its trailing spaces.
#[inline]
fn blankless(text: &str) -> &str {
    text.trim_end_matches(' ')
}

/// The answer for two texts under `differing`, undecided when a side is not
/// a text.
#[inline]
fn texts(holds: Holds, differing: Differing, left: Option<&str>, right: Option<&str>) -> Truth {
    match (left, right, differing) {
        (Some(left), Some(right), Differing::Bytes) => {
            holds.truth(left.as_bytes().cmp(right.as_bytes()))
        }
        (Some(left), Some(right), _) if left == right => holds.truth(Ordering::Equal),
        (Some(_), Some(_), Differing::Unequal) => holds.truth(Ordering::Less),
        _ => Truth::Undecided,
    }
}

/// An interval or a `time` read as one, as the cast `time::interval` reads
/// it, `None` for another value.
#[inline]
fn interval(value: &PgValueRef<'_>) -> Option<PgInterval> {
    match value {
        PgValueRef::Interval(interval) => Some(*interval),
        PgValueRef::Time(time) => {
            Some(PgInterval { months: 0, days: 0, microseconds: time.micros() })
        }
        _ => None,
    }
}

/// A number read as `double precision`, as PostgreSQL's implicit cast reads
/// it, `None` for a value that is not a number.
#[inline]
fn float8(value: &PgValueRef<'_>) -> Result<Option<PgFloat8>, ComparisonError> {
    match value {
        PgValueRef::Integer(integer) => Ok(Some(PgFloat8::from_integer(*integer))),
        PgValueRef::Numeric(numeric) => {
            PgFloat8::from_numeric(numeric)
                .map(Some)
                .map_err(|_| ComparisonError::NumericValueOutOfRange)
        }
        PgValueRef::Float4(float) => Ok(Some(PgFloat8::from(*float))),
        PgValueRef::Float8(float) => Ok(Some(*float)),
        _ => Ok(None),
    }
}

/// Which of the elements a value must satisfy the comparison against.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Quantifier {
    /// `ANY`, which `IN` reads as with `=`.
    Any,
    /// `ALL`, which `NOT IN` reads as with `<>`.
    All,
}

/// A prepared comparison of one value against the elements of a constant
/// list or array, as `IN`, `NOT IN`, `op ANY` and `op ALL` apply it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedMembership {
    comparison: PreparedComparison,
    quantifier: Quantifier,
    elements: Vec<Option<PgValue>>,
}

impl PreparedMembership {
    /// `comparison` under `quantifier` against `elements`, each `None` for a
    /// `NULL` element, in the order PostgreSQL compares them.
    #[must_use]
    pub fn new(
        comparison: PreparedComparison,
        quantifier: Quantifier,
        elements: impl IntoIterator<Item = Option<PgValue>>,
    ) -> Self {
        Self { comparison, quantifier, elements: elements.into_iter().collect() }
    }

    /// Whether [`apply`](Self::apply) answers every value of the compared
    /// type with something other than [`Truth::Undecided`].
    #[must_use]
    pub fn always_decides(&self) -> bool {
        self.comparison.always_decides() || self.elements.iter().all(Option::is_none)
    }

    /// What PostgreSQL answers for `value`, `None` standing for `NULL`. The
    /// first element that settles the quantifier stops the comparison, so an
    /// error a later element would raise is never reached.
    #[inline]
    #[must_use]
    pub fn apply(&self, value: Option<&PgValueRef<'_>>) -> Truth {
        let settles = match self.quantifier {
            Quantifier::Any => Truth::True,
            Quantifier::All => Truth::False,
        };
        // No element leaves the quantifier unsettled, even for a `NULL`
        // value.
        if self.elements.is_empty() {
            return settles.negated();
        }
        if value.is_none() && self.comparison.operator.strict() {
            return Truth::Null;
        }
        let mut null = false;
        for element in &self.elements {
            let answer = match (value, element) {
                (Some(value), Some(element)) => {
                    self.comparison.pair(value, &PgValueRef::from(element))
                }
                _ => self.comparison.apply(value, element.as_ref().map(PgValueRef::from).as_ref()),
            };
            match answer {
                Truth::Null => null = true,
                // An undecided element may settle the quantifier or raise
                // before the ones after it.
                answer @ (Truth::Undecided | Truth::Raises(_)) => return answer,
                answer if answer == settles => return settles,
                Truth::True | Truth::False => {}
            }
        }
        if null { Truth::Null } else { settles.negated() }
    }
}

#[cfg(test)]
mod tests {
    use sql_values::postgres::{BuiltinType, IntervalTypmod, PgNumeric};

    use super::*;
    use crate::test_context::ColumnContext;

    fn prepared(ty: BuiltinType, operator: ComparisonOperator) -> PreparedComparison {
        let ty = Type::Builtin(ty);
        PreparedComparison::new(
            &ty,
            TextRules::DEFAULT,
            operator,
            &ty,
            TextRules::DEFAULT,
            &ColumnContext::new(),
        )
        .expect("the type compares with itself")
    }

    #[test]
    fn a_numeric_past_double_precision_raises_against_a_float() {
        let comparison = PreparedComparison::new(
            &Type::Builtin(BuiltinType::Numeric(None)),
            TextRules::DEFAULT,
            ComparisonOperator::Lt,
            &Type::Builtin(BuiltinType::DoublePrecision),
            TextRules::DEFAULT,
            &ColumnContext::new(),
        )
        .expect("numeric compares with double precision");
        let huge = PgValue::Numeric(PgNumeric::parse("1e400").expect("a numeric"));
        let one = PgValue::Float8(PgFloat8::from_integer(1));
        let (huge, one) = (PgValueRef::from(&huge), PgValueRef::from(&one));
        let truth = comparison.apply(Some(&huge), Some(&one));
        assert_eq!(truth, Truth::Raises(ComparisonError::NumericValueOutOfRange));
        assert!(
            matches!(truth, Truth::Raises(error) if error.sqlstate() == pg::NUMERIC_VALUE_OUT_OF_RANGE)
        );
        assert_eq!(comparison.apply(None, Some(&one)), Truth::Null);
    }

    /// The answers PostgreSQL 18 gives, `byteacmp` ordering bytes unsigned
    /// and a prefix before the longer value.
    #[test]
    fn bytea_compares_bytewise_with_a_prefix_first() {
        for (left, operator, right, expected) in [
            (&[1][..], ComparisonOperator::Lt, &[1, 0][..], Truth::True),
            (&[2], ComparisonOperator::Gt, &[1, 0], Truth::True),
            (&[0xff], ComparisonOperator::Gt, &[0x7f], Truth::True),
            (&[], ComparisonOperator::Lt, &[0], Truth::True),
            (&[1, 2], ComparisonOperator::Eq, &[1, 2], Truth::True),
            (&[1, 2], ComparisonOperator::IsDistinctFrom, &[1, 3], Truth::True),
        ] {
            let truth = prepared(BuiltinType::Bytea, operator)
                .apply(Some(&PgValueRef::Bytea(left)), Some(&PgValueRef::Bytea(right)));
            assert_eq!(truth, expected, "{left:?} {operator:?} {right:?}");
        }
    }

    #[test]
    fn the_strict_binary_operators_read_as_comparisons() {
        for operator in [
            ComparisonOperator::Eq,
            ComparisonOperator::NotEq,
            ComparisonOperator::Lt,
            ComparisonOperator::LtEq,
            ComparisonOperator::Gt,
            ComparisonOperator::GtEq,
        ] {
            assert_eq!(ComparisonOperator::from_binary(&operator.binary()), Some(operator));
        }
        assert_eq!(ComparisonOperator::from_binary(&BinaryOperator::Plus), None);
    }

    #[test]
    fn a_commuted_operator_answers_the_swapped_pair_alike() {
        let values = [None, Some(1), Some(2)];
        for operator in [
            ComparisonOperator::Eq,
            ComparisonOperator::NotEq,
            ComparisonOperator::Lt,
            ComparisonOperator::LtEq,
            ComparisonOperator::Gt,
            ComparisonOperator::GtEq,
            ComparisonOperator::IsDistinctFrom,
            ComparisonOperator::IsNotDistinctFrom,
        ] {
            let (forward, swapped) = (
                prepared(BuiltinType::Integer, operator),
                prepared(BuiltinType::Integer, operator.commuted()),
            );
            for left in values {
                for right in values {
                    let (left, right) =
                        (left.map(PgValueRef::Integer), right.map(PgValueRef::Integer));
                    assert_eq!(
                        forward.apply(left.as_ref(), right.as_ref()),
                        swapped.apply(right.as_ref(), left.as_ref()),
                        "{left:?} {operator:?} {right:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn an_untyped_side_is_refused() {
        let text = Type::Builtin(BuiltinType::Text);
        let unknown = Type::Builtin(BuiltinType::Unknown);
        let comparison = PreparedComparison::new(
            &unknown,
            TextRules::DEFAULT,
            ComparisonOperator::Eq,
            &text,
            TextRules::DEFAULT,
            &ColumnContext::new(),
        );
        assert_eq!(comparison, None);
    }

    #[test]
    fn values_the_evaluator_cannot_order_stay_undecided() {
        let reals = sql_values::postgres::PgArray::new(alloc::vec![None]);
        let reals = PgValueRef::Array(&reals);
        let comparison = prepared(BuiltinType::RealArray, ComparisonOperator::Eq);
        assert_eq!(comparison.apply(Some(&reals), Some(&reals)), Truth::Undecided);
        // A value of another type than its side's settles nothing.
        let number = PgValueRef::Integer(1);
        let text = prepared(BuiltinType::Text, ComparisonOperator::Eq);
        assert_eq!(text.apply(Some(&number), Some(&number)), Truth::Undecided);
        let float = prepared(BuiltinType::DoublePrecision, ComparisonOperator::Eq);
        let word = PgValueRef::Text("one");
        assert_eq!(float.apply(Some(&word), Some(&word)), Truth::Undecided);
        let span = PreparedComparison::new(
            &Type::Builtin(BuiltinType::Time(None)),
            TextRules::DEFAULT,
            ComparisonOperator::Eq,
            &Type::Builtin(BuiltinType::Interval(IntervalTypmod::UNMODIFIED)),
            TextRules::DEFAULT,
            &ColumnContext::new(),
        )
        .expect("time compares with interval");
        assert_eq!(span.apply(Some(&word), Some(&word)), Truth::Undecided);
    }

    #[test]
    fn a_membership_stops_at_the_first_settling_element() {
        let comparison = prepared(BuiltinType::Integer, ComparisonOperator::Eq);
        let one = PgValueRef::Integer(1);
        let list = |elements: &[Option<i64>], quantifier| {
            PreparedMembership::new(
                comparison.clone(),
                quantifier,
                elements.iter().map(|element| element.map(PgValue::Integer)),
            )
        };
        assert_eq!(list(&[Some(2), None, Some(1)], Quantifier::Any).apply(Some(&one)), Truth::True);
        assert_eq!(list(&[Some(2), None], Quantifier::Any).apply(Some(&one)), Truth::Null);
        assert_eq!(list(&[], Quantifier::Any).apply(None), Truth::False);
        assert_eq!(list(&[], Quantifier::All).apply(None), Truth::True);
        assert_eq!(list(&[Some(1)], Quantifier::Any).apply(None), Truth::Null);
    }
}
