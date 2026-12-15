//! PostgreSQL's comparison of concrete values under operand types resolved
//! once, for a consumer that applies one comparison to many value pairs.

use alloc::{string::String, vec::Vec};

use sql_values::postgres::{PgFloat8, PgValue, PgValueRef};
use sqlparser::ast::BinaryOperator;
use sqlstate::{SqlState, pg};

use super::comparison::PairRule;
use crate::{
    Context, Raises, Type,
    domain::{Evaluation, Values},
    forward::fold::{Category, ordered_truth, text_truth},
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
    fn of(truth: Option<bool>) -> Self {
        match truth {
            Some(true) => Self::True,
            Some(false) => Self::False,
            None => Self::Undecided,
        }
    }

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
            Self::NumericValueOutOfRange => pg::NUMERIC_VALUE_OUT_OF_RANGE,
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
    /// trailing spaces.
    Text(TextRules),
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
        let rules = || TextRules::resolved(left_collation, right_collation);
        let rule = match PairRule::of(&left, &operator.binary(), &right, context) {
            PairRule::Refused => return None,
            PairRule::ConflictingCollations => {
                Rule::Raises(ComparisonError::IndeterminateCollation)
            }
            PairRule::Open { .. } => Rule::Undecided,
            PairRule::Ordered
            | PairRule::Category(Category::Number | Category::Boolean | Category::Timestamp) => {
                Rule::Values
            }
            PairRule::Bpchar => {
                if TextRules::conflicting(left_collation, right_collation) {
                    Rule::Raises(ComparisonError::IndeterminateCollation)
                } else {
                    Rule::Text(rules().unwrap_or(TextRules::UNKNOWN))
                }
            }
            PairRule::Float8 => Rule::Float8,
            PairRule::Category(Category::Text(..)) => {
                Rule::Text(rules().unwrap_or(TextRules::UNKNOWN))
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
        Some(Self { operator, rule })
    }

    /// What PostgreSQL answers for `left` against `right`, `None` standing
    /// for `NULL`. A value of another type than its side's gives
    /// [`Truth::Undecided`].
    #[must_use]
    pub fn apply(&self, left: Option<&PgValueRef<'_>>, right: Option<&PgValueRef<'_>>) -> Truth {
        let (left, right) = match (left, right) {
            (Some(left), Some(right)) => (left, right),
            _ if self.operator.strict() => return Truth::Null,
            (None, None) => {
                return self.distinctness(Truth::True);
            }
            _ => return self.distinctness(Truth::False),
        };
        let equal = self.pair(left, right);
        if self.operator.strict() { equal } else { self.distinctness(equal) }
    }

    /// Whether [`apply`](Self::apply) answers every pair of non-`NULL` values
    /// of the operand types with something other than [`Truth::Undecided`].
    #[must_use]
    pub fn always_decides(&self) -> bool {
        match &self.rule {
            Rule::Values | Rule::Labels(_) | Rule::Float8 | Rule::Raises(_) => true,
            Rule::Text(rules) => {
                if matches!(self.operator.binary(), BinaryOperator::Eq | BinaryOperator::NotEq) {
                    rules.identity_equality
                } else {
                    rules.byte_order
                }
            }
            Rule::Undecided => false,
        }
    }

    /// The answer of `IS [NOT] DISTINCT FROM` once its operands are `equal`.
    fn distinctness(&self, equal: Truth) -> Truth {
        if self.operator == ComparisonOperator::IsDistinctFrom { equal.negated() } else { equal }
    }

    /// The operator applied to two non-`NULL` values.
    fn pair(&self, left: &PgValueRef<'_>, right: &PgValueRef<'_>) -> Truth {
        let op = self.operator.binary();
        match &self.rule {
            Rule::Values => Truth::of(ordered_truth(&op, ValueOrder::Values.compare(left, right))),
            Rule::Labels(labels) => {
                Truth::of(ordered_truth(&op, ValueOrder::Labels(labels).compare(left, right)))
            }
            Rule::Text(rules) => {
                match (text(left), text(right)) {
                    (Some(left), Some(right)) => Truth::of(text_truth(*rules, &op, left, right)),
                    _ => Truth::Undecided,
                }
            }
            Rule::Float8 => {
                match (float8(left), float8(right)) {
                    (Err(error), _) | (_, Err(error)) => Truth::Raises(error),
                    (Ok(Some(left)), Ok(Some(right))) => {
                        Truth::of(ordered_truth(&op, left.cmp(&right)))
                    }
                    _ => Truth::Undecided,
                }
            }
            Rule::Raises(error) => Truth::Raises(*error),
            Rule::Undecided => Truth::Undecided,
        }
    }
}

/// The text a value compares by, a `char(n)` without its trailing spaces.
fn text<'a>(value: &'a PgValueRef<'_>) -> Option<&'a str> {
    match value {
        PgValueRef::Bpchar(bpchar) => Some(bpchar.as_text()),
        PgValueRef::Text(text) => Some(text),
        _ => None,
    }
}

/// A number read as `double precision`, as PostgreSQL's implicit cast reads
/// it, `None` for a value that is not a number.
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
            let element = element.as_ref().map(PgValueRef::from);
            match self.comparison.apply(value, element.as_ref()) {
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
    use sql_values::postgres::{BuiltinType, PgNumeric};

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
