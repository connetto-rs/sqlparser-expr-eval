//! Operators, forward: comparisons, arithmetic and string concatenation.

use alloc::{borrow::Cow, collections::BTreeSet, string::String, vec::Vec};
use core::{cmp::Ordering, fmt::Debug, ops::Bound};

use sql_values::postgres::{BuiltinType, IntegerType, PgNumeric, PgValue};
use sqlparser::ast::{BinaryOperator, Expr, UnaryOperator};
use sqlstate::pg;

use super::{
    super::{
        backward::CmpOp,
        context::{Context, Volatility},
        domain::{Evaluation, Interval, Outcomes, Unlisted, Values},
        guarantees::Guarantees,
        scalar::{self, CollationMismatch, Ordered, ScalarType, TextRules, Type, ValueOrder},
        support, syntax,
    },
    State, forward,
};
use crate::{
    Raises,
    raises::{Errors, Parsing},
};

/// The category two operands compare in, with the text rules when both are
/// text, the enum type when both are the one enum, and the element type
/// when both are arrays.
pub(crate) enum Category<'a> {
    Number,
    Boolean,
    Text(TextRules, TextRules),
    Timestamp,
    Enum(&'a [String]),
    Array(ScalarType, Option<ValueOrder<'a>>),
}

/// The comparison category of two resolved operand types.
pub(crate) fn comparison_category<'catalog, C: Context>(
    left: &Evaluation<C::Type>,
    right: &Evaluation<C::Type>,
    context: &'catalog C,
) -> Option<Category<'catalog>> {
    Some(match (left.scalar(context), right.scalar(context)) {
        (left, right)
            if (left.is_number() || left == ScalarType::Float)
                && (right.is_number() || right == ScalarType::Float) =>
        {
            Category::Number
        }
        (ScalarType::Boolean, ScalarType::Boolean) => Category::Boolean,
        (ScalarType::Text(left), ScalarType::Text(right)) => Category::Text(left, right),
        (ScalarType::Date | ScalarType::Timestamp, ScalarType::Date | ScalarType::Timestamp) => {
            Category::Timestamp
        }
        (ScalarType::Enum, ScalarType::Enum) => {
            let left_type = left.ty()?;
            let right_type = right.ty()?;
            if left_type != right_type
                || !matches!(left_type.base(context), alloc::borrow::Cow::Borrowed(_))
            {
                return None;
            }
            Category::Enum(left_type.enum_labels(context)?)
        }
        (ScalarType::Array, ScalarType::Array) => {
            let left_element = left.ty()?.element(context)?;
            let right_element = right.ty()?.element(context)?;
            if left_element != right_element {
                return None;
            }
            let element = left_element.scalar(context);
            Category::Array(
                if element.is_text() {
                    ScalarType::Text(
                        TextRules::resolved(left.collation(), right.collation())
                            .unwrap_or(TextRules::UNKNOWN),
                    )
                } else {
                    element
                },
                ValueOrder::of(left, context),
            )
        }
        _ => return None,
    })
}

/// The kinds of answer one non-`NULL` left value may give against the whole
/// set of non-`NULL` right values, each a possibility. No kind at all means
/// no pair of values meets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RowKinds {
    /// The left value may satisfy the operator against every right value.
    pub all_true: bool,
    /// The left value may fail the operator against every right value.
    pub all_false: bool,
    /// The left value may satisfy the operator against some right values and
    /// fail it against others.
    pub mixed: bool,
}

impl RowKinds {
    /// No pair of values meets.
    pub const NONE: Self = Self { all_true: false, all_false: false, mixed: false };
    /// Every kind stays possible.
    pub const ANY: Self = Self { all_true: true, all_false: true, mixed: true };

    /// Some pair may satisfy the operator.
    #[must_use]
    pub fn may_be_true(self) -> bool {
        self.all_true || self.mixed
    }

    /// Some pair may fail the operator.
    #[must_use]
    pub fn may_be_false(self) -> bool {
        self.all_false || self.mixed
    }

    /// The kinds against any non-empty subset of the right values, as a
    /// subquery's rows may hold any of the values its column may hold, so a
    /// pair that may satisfy is a subset satisfied throughout.
    #[must_use]
    pub(crate) fn over_subsets(self) -> Self {
        Self { all_true: self.may_be_true(), all_false: self.may_be_false(), mixed: self.mixed }
    }

    /// These kinds with a mixed row wherever a pair may satisfy, or may
    /// fail, outside the rows that may do so against every right value.
    #[must_use]
    fn with_pairs(self, may_satisfy: bool, may_fail: bool) -> Self {
        Self {
            mixed: self.mixed || (may_satisfy && !self.all_true) || (may_fail && !self.all_false),
            ..self
        }
    }
}

/// A dialect's reading of the comparison of two evaluated operands.
#[derive(Debug, Clone)]
#[non_exhaustive]
pub struct Comparison {
    /// The kinds of answer a left value may give against the right values.
    pub rows: RowKinds,
    /// The errors evaluating the operands or applying the operator may
    /// raise.
    pub(crate) errors: Errors,
    /// What PostgreSQL may raise while it parses the comparison.
    pub(crate) parsing: Parsing,
}

impl Comparison {
    /// The reading with `rows` raising what `raises` names.
    #[must_use]
    pub fn new(rows: RowKinds, raises: Raises) -> Self {
        Self::raising(rows, raises)
    }

    /// [`Self::new`] of errors that may carry their message.
    #[must_use]
    pub(crate) fn raising(rows: RowKinds, errors: impl Into<Errors>) -> Self {
        Self { rows, errors: errors.into(), parsing: Parsing::default() }
    }

    /// The errors evaluating the operands or applying the operator may
    /// raise.
    #[must_use]
    pub fn raises(&self) -> Raises {
        self.errors.raises()
    }

    /// The comparison PostgreSQL refuses with `sqlstate` while it parses it,
    /// with `message` where it is known.
    #[must_use]
    pub(crate) fn refused(sqlstate: sqlstate::SqlState, message: Option<String>) -> Self {
        let errors = Errors::new(sqlstate, message);
        Self { rows: RowKinds::NONE, errors: errors.clone(), parsing: Parsing::refusing(errors) }
    }

    /// The same reading where PostgreSQL may raise `parsing` while it parses
    /// the comparison, so that a comparison it refuses raises those errors
    /// alone.
    #[must_use]
    pub(crate) fn with_parsing(mut self, parsing: Parsing) -> Self {
        self.parsing = core::mem::take(&mut self.parsing).then(parsing);
        if self.parsing.refused {
            self.rows = RowKinds::NONE;
            self.errors = self.parsing.errors.clone();
        } else {
            self.errors |= self.parsing.errors.clone();
        }
        self
    }
}

/// A dialect's comparison with the operands' `NULL` possibility, which
/// together decide its outcomes.
pub(crate) struct Compared {
    /// The kinds of answer a left value may give against the right values.
    pub(crate) rows: RowKinds,
    /// A side may be `NULL`.
    pub(crate) null: bool,
    /// The errors evaluating the operands or applying the operator may
    /// raise.
    pub(crate) errors: Errors,
}

impl Compared {
    /// The outcomes the comparison takes.
    pub(crate) fn outcomes(&self) -> Outcomes {
        Outcomes {
            truth: self.rows.may_be_true(),
            falsity: self.rows.may_be_false(),
            null: self.null,
        }
    }
}

/// The comparison of two already-evaluated operands under the dialect.
pub(super) fn comparison_evals<C: Context>(
    state: &mut State<'_, C>,
    left: Evaluation<C::Type>,
    op: &BinaryOperator,
    right: Evaluation<C::Type>,
) -> Compared {
    if left.is_impossible() || right.is_impossible() {
        let raises = left.errors() | right.errors();
        return Compared { rows: RowKinds::NONE, null: false, errors: raises };
    }
    // Two different explicit collations refuse the comparison before any
    // value, `NULL` included, meets another.
    let mismatch = state.derived_collation([&left, &right]).mismatch;
    if mismatch == CollationMismatch::Certain {
        let raises = left.errors() | right.errors() | mismatch.raises();
        return Compared { rows: RowKinds::NONE, null: false, errors: raises };
    }
    let null = left.may_be_null() || right.may_be_null();
    let Comparison { rows, errors, parsing } =
        state.dialect.comparison(left, op, right, state.context);
    state.parse(parsing);
    Compared { rows, null, errors: errors | mismatch.raises() }
}

/// The conservative reading of a comparison: number values and, for
/// equality, booleans compare by value, while the standard dialects type
/// untyped literals with their own affinity and compare text under their
/// own collation.
pub(crate) fn standard_comparison<C: Context>(
    left: &Evaluation<C::Type>,
    op: &BinaryOperator,
    right: &Evaluation<C::Type>,
    raises: Errors,
    context: &C,
) -> Comparison {
    let refused = || raises.clone() | Raises::Any.when(!comparable(left, right, context));
    // A comparison operator is strict, so an always-`NULL` side meets no
    // value.
    if left.is_always_null() || right.is_always_null() {
        return Comparison::raising(RowKinds::NONE, refused());
    }
    let category = if left.scalar(context).is_number() && right.scalar(context).is_number() {
        Some(Category::Number)
    } else if left.scalar(context) == ScalarType::Boolean
        && right.scalar(context) == ScalarType::Boolean
    {
        (matches!(op, BinaryOperator::Eq | BinaryOperator::NotEq)).then_some(Category::Boolean)
    } else {
        None
    };
    // The engine resolves the values' types under its own rules, so the
    // pair facts are undecidable; every outcome they support stays
    // possible.
    let Some(category) = category else {
        return Comparison::raising(RowKinds::ANY, refused());
    };
    Comparison::raising(pair_analysis(left, right, &category, op), raises)
}

/// The kinds of answer a left value may give against the right values of two
/// operands in a resolved category.
pub(crate) fn pair_analysis<Handle: Clone + Ord + Debug>(
    left: &Evaluation<Handle>,
    right: &Evaluation<Handle>,
    category: &Category<'_>,
    op: &BinaryOperator,
) -> RowKinds {
    // With no value on a side, no pair of values meets.
    if left.values().is_empty() || right.values().is_empty() {
        return RowKinds::NONE;
    }
    match category {
        Category::Number => number_pairs(left.values(), right.values(), op),
        Category::Boolean => boolean_pairs(left, right, op),
        Category::Text(rules_left, rules_right) => {
            text_pairs(left.values(), right.values(), *rules_left, *rules_right, op)
        }
        // Text elements order under their collation, which decides only what
        // its rules allow, while other elements order by value, as dates and
        // timestamps do.
        Category::Array(ScalarType::Text(rules), _)
            if !(rules.identity_equality
                && (rules.byte_order
                    || matches!(op, BinaryOperator::Eq | BinaryOperator::NotEq))) =>
        {
            RowKinds::ANY
        }
        // Text elements left here equal by identity, and order by byte where
        // the operator orders.
        Category::Array(ScalarType::Text(_), _) | Category::Timestamp => {
            ordered_values(left.values(), right.values(), ValueOrder::Values, op)
        }
        Category::Enum(enumeration) => {
            ordered_values(left.values(), right.values(), ValueOrder::Labels(enumeration), op)
        }
        Category::Array(_, order) => {
            match order {
                Some(order) => ordered_values(left.values(), right.values(), *order, op),
                None => RowKinds::ANY,
            }
        }
    }
}

/// An untyped literal re-read as the type that resolved it, the way
/// PostgreSQL types an untyped literal against its use.
pub(crate) fn reinterpret_unknown<C: Context>(
    evaluation: Evaluation<C::Type>,
    target: Option<&Type<C::Type>>,
    context: &C,
) -> Evaluation<C::Type> {
    read_unknown(evaluation, target, context).0
}

/// The type whose input function PostgreSQL reads an untyped literal of
/// `target` with while it parses, `target` without its modifier save for an
/// `interval`'s, so that only a cast or an assignment enforces the modifier.
pub(crate) fn literal_input_type<'t, C: Context>(
    target: &'t Type<C::Type>,
    context: &C,
) -> Cow<'t, Type<C::Type>> {
    match scalar::cast_target(Some(target), context) {
        Some(builtin)
            if !matches!(builtin, BuiltinType::Interval(_)) && builtin.pg_type() != builtin =>
        {
            Cow::Owned(Type::Builtin(builtin.pg_type()))
        }
        _ => Cow::Borrowed(target),
    }
}

/// [`reinterpret_unknown`] with what reading a constant untyped literal
/// raises, which PostgreSQL raises while it parses the expression.
pub(crate) fn read_unknown<C: Context>(
    evaluation: Evaluation<C::Type>,
    target: Option<&Type<C::Type>>,
    context: &C,
) -> (Evaluation<C::Type>, Parsing) {
    let input = target.map(|target| literal_input_type(target, context));
    let target = input.as_deref();
    if evaluation.scalar(context) != ScalarType::UnknownLiteral
        || target.is_some_and(|target| target.scalar(context).is_text())
    {
        return (evaluation.with_type(target.cloned()), Parsing::default());
    }
    if let Values::Listed(listed) = evaluation.values() {
        let fold = scalar::cast_datums(listed, |datum| {
            scalar::cast(datum, evaluation.ty(), target, context)
        });
        let read = fold.errors | Raises::Any.when(fold.undecided_raise);
        let values = if fold.undecided {
            Values::Unlisted(Unlisted::any())
        } else {
            Values::Listed(fold.values)
        };
        let null = evaluation.may_be_null() || fold.null;
        // A type the reading does not name leaves its input function unknown.
        let parsing = if target.is_some() {
            let refused = !null && values.is_empty();
            Parsing { refused, ..Parsing::may(read.clone()) }
        } else {
            Parsing::default()
        };
        let reading =
            Evaluation::reading(target.cloned(), null, evaluation.errors() | read, values)
                .with_collation(evaluation.collation());
        return (reading, parsing);
    }
    let reading = Evaluation::new(
        target.cloned(),
        evaluation.may_be_null(),
        Raises::Any,
        Values::Unlisted(Unlisted::any()),
    )
    .with_collation(evaluation.collation());
    (reading, Parsing::default())
}

/// Whether every engine has a comparison between the two sides, an untyped
/// literal only when its text reads as the other side's type.
fn comparable<C: Context>(
    left: &Evaluation<C::Type>,
    right: &Evaluation<C::Type>,
    context: &C,
) -> bool {
    let reads_as = |literal: &Evaluation<C::Type>, other: &Evaluation<C::Type>| {
        match other.scalar(context) {
            ScalarType::UnknownLiteral | ScalarType::Unknown | ScalarType::Text(_) => true,
            ScalarType::Float | ScalarType::Other => false,
            _ => {
                let Values::Listed(values) = literal.values() else {
                    return false;
                };
                values.iter().all(|value| {
                    matches!(
                        scalar::cast(value, literal.ty(), other.ty(), context),
                        scalar::Cast::Folded(_) | scalar::Cast::Null
                    )
                })
            }
        }
    };
    match (left.scalar(context), right.scalar(context)) {
        (ScalarType::UnknownLiteral, _) => reads_as(left, right),
        (_, ScalarType::UnknownLiteral) => reads_as(right, left),
        (ScalarType::Unknown, _) | (_, ScalarType::Unknown) => true,
        _ => {
            match comparison_category(left, right, context) {
                Some(Category::Array(ScalarType::Text(_), _)) | None => false,
                Some(_) => true,
            }
        }
    }
}

/// The numeric value set and its bounds.
struct NumberSet<'a> {
    values: &'a Values,
}

impl<'a> NumberSet<'a> {
    /// The interval the set lies in, unbounded when it holds no number.
    fn bounds(&self) -> Interval<PgNumeric> {
        support::number_bounds(self.values)
    }

    /// The one value the set holds, if it holds exactly one.
    fn single(&self) -> Option<&'a PgValue> {
        match self.values {
            Values::Listed(listed) if listed.len() == 1 => listed.first(),
            _ => None,
        }
    }

    /// Whether no value of the set could be a value of `other`.
    fn disjoint(&self, other: &NumberSet<'a>) -> bool {
        match (self.values, other.values) {
            (Values::Listed(l), Values::Listed(r)) => l.iter().all(|value| !r.contains(value)),
            (Values::Listed(l), Values::Unlisted(u)) | (Values::Unlisted(u), Values::Listed(l)) => {
                l.iter().all(|value| !u.admits(value))
            }
            (Values::Unlisted(a), Values::Unlisted(b)) => {
                support::intervals_disjoint(&a.numbers, &b.numbers)
            }
        }
    }
}

/// Whether every value at or below the upper bound `high` is below every
/// value at or above the lower bound `low`, strictly when `strict` is set.
fn below(high: &Bound<PgNumeric>, low: &Bound<PgNumeric>, strict: bool) -> bool {
    match (high, low) {
        (Bound::Included(high), Bound::Included(low)) if strict => high < low,
        (
            Bound::Included(high) | Bound::Excluded(high),
            Bound::Included(low) | Bound::Excluded(low),
        ) => high <= low,
        _ => false,
    }
}

/// The kinds of answer a left value of one numeric set may give against
/// the other set under `op`.
fn number_pairs(left: &Values, right: &Values, op: &BinaryOperator) -> RowKinds {
    let left = NumberSet { values: left };
    let right = NumberSet { values: right };
    let Interval { low: llo, high: lhi } = left.bounds();
    let Interval { low: rlo, high: rhi } = right.bounds();
    let same = matches!((left.single(), right.single()), (Some(l), Some(r)) if l == r);
    // A row's comparison is certain against every member once it holds
    // strictly past the open bound, or at the closed one.
    let below_open = match &rlo {
        Bound::Unbounded => false,
        Bound::Included(value) => has_beyond(left.values, value, Ordering::Less, true),
        Bound::Excluded(value) => has_beyond(left.values, value, Ordering::Less, false),
    };
    let below_any = bound_value(&rlo)
        .is_some_and(|value| has_beyond(left.values, value, Ordering::Less, false));
    let above_open = match &rhi {
        Bound::Unbounded => false,
        Bound::Included(value) => has_beyond(left.values, value, Ordering::Greater, true),
        Bound::Excluded(value) => has_beyond(left.values, value, Ordering::Greater, false),
    };
    let above_any = bound_value(&rhi)
        .is_some_and(|value| has_beyond(left.values, value, Ordering::Greater, false));
    let eq_match = number_eq_match(left.values, right.values);
    let eq_absent = number_eq_absent(left.values, right.values);
    let (every_satisfies, every_fails, row_satisfies, row_fails) = match op {
        BinaryOperator::Eq => (same, left.disjoint(&right), eq_match, eq_absent),
        BinaryOperator::NotEq => (left.disjoint(&right), same, eq_absent, eq_match),
        BinaryOperator::Lt => {
            (below(&lhi, &rlo, true), below(&rhi, &llo, false), below_open, above_any)
        }
        BinaryOperator::LtEq => {
            (below(&lhi, &rlo, false), below(&rhi, &llo, true), below_any, above_open)
        }
        BinaryOperator::Gt => {
            (below(&rhi, &llo, true), below(&lhi, &rlo, false), above_open, below_any)
        }
        BinaryOperator::GtEq => {
            (below(&rhi, &llo, false), below(&lhi, &rlo, true), above_any, below_open)
        }
        _ => return RowKinds::ANY,
    };
    RowKinds { all_true: row_satisfies, all_false: row_fails, mixed: false }
        .with_pairs(!every_fails, !every_satisfies)
}

/// The value a bound stands at, or `None` for the unbounded bound.
fn bound_value(bound: &Bound<PgNumeric>) -> Option<&PgNumeric> {
    match bound {
        Bound::Included(value) | Bound::Excluded(value) => Some(value),
        Bound::Unbounded => None,
    }
}

/// Whether some value of `left` lies on the `side` of `right`, `Less` for
/// below and `Greater` for above, strictly when `strict`. An unlisted `left`
/// decides by its bound on that side.
fn has_beyond(left: &Values, right: &PgNumeric, side: Ordering, strict: bool) -> bool {
    let beyond = |value: &PgNumeric| {
        let order = value.cmp(right);
        order == side || (!strict && order == Ordering::Equal)
    };
    match left {
        Values::Listed(listed) => listed.iter().filter_map(PgValue::as_numeric).any(|v| beyond(&v)),
        Values::Unlisted(unlisted) => {
            let bound =
                if side == Ordering::Less { &unlisted.numbers.low } else { &unlisted.numbers.high };
            match bound {
                Bound::Unbounded => true,
                Bound::Included(value) => beyond(value),
                // An excluded bound holds values strictly past it.
                Bound::Excluded(value) => value.cmp(right) == side,
            }
        }
    }
}

/// The one value a numeric set holds, or `None` when it holds several.
fn single_number(values: &Values) -> Option<PgNumeric> {
    match values {
        Values::Listed(listed) if listed.len() == 1 => listed.first().and_then(PgValue::as_numeric),
        Values::Unlisted(unlisted) => {
            let (Bound::Included(low), Bound::Included(high)) =
                (&unlisted.numbers.low, &unlisted.numbers.high)
            else {
                return None;
            };
            (low == high).then(|| low.clone())
        }
        Values::Listed(_) => None,
    }
}

/// Whether some value of `left` is certainly equal to the one value of
/// `right`, which a row then satisfies with every member.
fn number_eq_match(left: &Values, right: &Values) -> bool {
    let Some(right) = single_number(right) else {
        return false;
    };
    let datum = PgValue::Numeric(right);
    match left {
        Values::Listed(listed) => listed.contains(&datum),
        Values::Unlisted(unlisted) => unlisted.admits(&datum),
    }
}

/// Whether some value of `left` is certainly none of the values of `right`,
/// which a row then violates with every member.
fn number_eq_absent(left: &Values, right: &Values) -> bool {
    match right {
        Values::Listed(right) => {
            match left {
                Values::Listed(left) => left.iter().any(|value| !right.contains(value)),
                // A range with several values outruns a finite set.
                Values::Unlisted(_) => {
                    single_number(left)
                        .is_none_or(|value| !right.contains(&PgValue::Numeric(value.clone())))
                }
            }
        }
        Values::Unlisted(right) => {
            match left {
                Values::Listed(left) => left.iter().any(|value| !right.admits(value)),
                Values::Unlisted(_) => {
                    let (low, high) = (&right.numbers.low, &right.numbers.high);
                    let below = match low {
                        Bound::Unbounded => false,
                        Bound::Included(value) => has_beyond(left, value, Ordering::Less, true),
                        Bound::Excluded(value) => has_beyond(left, value, Ordering::Less, false),
                    };
                    let above = match high {
                        Bound::Unbounded => false,
                        Bound::Included(value) => has_beyond(left, value, Ordering::Greater, true),
                        Bound::Excluded(value) => has_beyond(left, value, Ordering::Greater, false),
                    };
                    below || above
                }
            }
        }
    }
}

/// The kinds of answer a left boolean may give against the right booleans
/// under `op`, `false` ordering before `true`. A boolean evaluation lists its
/// values, both when it holds them.
fn boolean_pairs<Handle: Clone + Ord + Debug>(
    left: &Evaluation<Handle>,
    right: &Evaluation<Handle>,
    op: &BinaryOperator,
) -> RowKinds {
    pair_certainties(booleans_held(left), &booleans_held(right), |a, b| {
        certainties(ordered_truth(op, a.cmp(b)))
    })
}

/// The booleans a boolean evaluation may hold.
fn booleans_held<Handle: Clone + Ord + Debug>(
    side: &Evaluation<Handle>,
) -> impl Iterator<Item = bool> + Clone + '_ {
    [true, false].into_iter().filter(move |&value| side.may_be(&PgValue::Boolean(value)))
}

/// The kinds of answer a left value may give against the right values.
/// `judge` answers whether a pair certainly satisfies and whether it
/// certainly fails, which an undecidable pair answers with neither.
pub(crate) fn pair_certainties<A, B>(
    lefts: impl Iterator<Item = A>,
    rights: &(impl Iterator<Item = B> + Clone),
    judge: impl Fn(&A, &B) -> (bool, bool),
) -> RowKinds {
    let mut rows = RowKinds::NONE;
    for a in lefts {
        let (mut may_satisfy, mut may_fail) = (false, false);
        let (mut always_may_satisfy, mut always_may_fail) = (true, true);
        for b in rights.clone() {
            let (satisfies, fails) = judge(&a, &b);
            may_satisfy |= !fails;
            may_fail |= !satisfies;
            always_may_satisfy &= !fails;
            always_may_fail &= !satisfies;
        }
        rows = RowKinds {
            all_true: rows.all_true || always_may_satisfy,
            all_false: rows.all_false || always_may_fail,
            mixed: rows.mixed,
        }
        .with_pairs(may_satisfy, may_fail);
    }
    rows
}

/// The kinds of answer a left text may give against the right texts under
/// `op`, under the collation the two sides' collations resolve to.
fn text_pairs(
    left: &Values,
    right: &Values,
    rules_left: TextRules,
    rules_right: TextRules,
    op: &BinaryOperator,
) -> RowKinds {
    let rules = TextRules::resolved(rules_left, rules_right).unwrap_or(TextRules::UNKNOWN);
    let identity = rules.identity_equality;
    let (Values::Listed(l), Values::Listed(r)) = (left, right) else {
        return unlisted_text_pairs(left, right, identity, op);
    };
    let rights = r.iter().filter_map(PgValue::as_text);
    pair_certainties(l.iter().filter_map(PgValue::as_text), &rights, |a, b| {
        certainties(text_truth(rules, op, a, b))
    })
}

/// The kinds of answer a text comparison with an unlisted side takes, decided
/// under identity equality where that side excludes every listed value.
fn unlisted_text_pairs(
    left: &Values,
    right: &Values,
    identity: bool,
    op: &BinaryOperator,
) -> RowKinds {
    let (unlisted, listed, unlisted_left) = match (left, right) {
        (Values::Unlisted(unlisted), Values::Listed(listed)) => (unlisted, listed, true),
        (Values::Listed(listed), Values::Unlisted(unlisted)) => (unlisted, listed, false),
        _ => return RowKinds::ANY,
    };
    let equality = match op {
        BinaryOperator::Eq => true,
        BinaryOperator::NotEq => false,
        _ if unlisted_left => return RowKinds { all_true: true, all_false: true, mixed: false },
        _ => return RowKinds::ANY,
    };
    if identity && listed.iter().all(|value| !unlisted.admits(value)) {
        return RowKinds { all_true: !equality, all_false: equality, mixed: false };
    }
    // An unlisted right side may hold values one left value meets and misses.
    if !unlisted_left {
        return RowKinds::ANY;
    }
    if listed.len() == 1 {
        return RowKinds { all_true: true, all_false: true, mixed: false };
    }
    // Identity equality alone stops one value matching two members.
    RowKinds { all_true: !(equality && identity), all_false: equality || !identity, mixed: true }
}

/// Whether two texts under the resolved `rules` satisfy `op`, `None` when
/// the rules leave it open. A byte-identical pair is equal under any
/// collation, a differing one unequal only under an identity collation, and
/// ordered only under a byte collation.
pub(crate) fn text_truth(rules: TextRules, op: &BinaryOperator, a: &str, b: &str) -> Option<bool> {
    if a == b {
        return ordered_truth(op, Ordering::Equal);
    }
    match op {
        BinaryOperator::Eq | BinaryOperator::NotEq => {
            rules.identity_equality.then_some(matches!(op, BinaryOperator::NotEq))
        }
        _ if rules.byte_order => ordered_truth(op, a.as_bytes().cmp(b.as_bytes())),
        _ => None,
    }
}

/// Whether a pair in `ordering` satisfies the comparison `op`, `None` for an
/// operator that is not a comparison.
pub(crate) fn ordered_truth(op: &BinaryOperator, ordering: Ordering) -> Option<bool> {
    Some(match op {
        BinaryOperator::Eq => ordering.is_eq(),
        BinaryOperator::NotEq => ordering.is_ne(),
        BinaryOperator::Lt => ordering.is_lt(),
        BinaryOperator::LtEq => ordering.is_le(),
        BinaryOperator::Gt => ordering.is_gt(),
        BinaryOperator::GtEq => ordering.is_ge(),
        _ => return None,
    })
}

/// A pair's truth as whether it certainly satisfies and whether it certainly
/// fails, an open truth giving neither.
fn certainties(truth: Option<bool>) -> (bool, bool) {
    match truth {
        Some(satisfies) => (satisfies, !satisfies),
        None => (false, false),
    }
}

/// The kinds of answer a left value may give against the right ones under
/// `op`, whose operators follow `order`.
pub(crate) fn ordered_values(
    left: &Values,
    right: &Values,
    order: ValueOrder<'_>,
    op: &BinaryOperator,
) -> RowKinds {
    let (Values::Listed(left_values), Values::Listed(right_values)) = (left, right) else {
        return RowKinds::ANY;
    };
    // A date compares with a timestamp as `date_cmp_timestamp` does, which
    // the value order follows.
    let ordered = |value| Ordered::new(order, value);
    ordered_pairs(left_values.iter().map(ordered), &right_values.iter().map(ordered), op)
}

/// The kinds of answer a left key may give against the right keys under
/// `op`, compared in the keys' order.
fn ordered_pairs<T: Ord>(
    lefts: impl Iterator<Item = T>,
    rights: &(impl Iterator<Item = T> + Clone),
    op: &BinaryOperator,
) -> RowKinds {
    if ordered_truth(op, Ordering::Equal).is_none() {
        return RowKinds::ANY;
    }
    pair_certainties(lefts, rights, |a, b| certainties(ordered_truth(op, a.cmp(b))))
}

/// The comparison of two expressions, forward.
pub(super) fn comparison<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    op: &BinaryOperator,
    right: &Expr,
) -> Result<Evaluation<C::Type>, C::Error> {
    let left_evaluation = forward(state, left)?;
    let right_evaluation = forward(state, right)?;
    comparison_values(state, (left, left_evaluation), op, (right, right_evaluation), true)
}

pub(super) fn comparison_values<C: Context>(
    state: &mut State<'_, C>,
    (left, left_evaluation): (&Expr, Evaluation<C::Type>),
    op: &BinaryOperator,
    (right, right_evaluation): (&Expr, Evaluation<C::Type>),
    use_relations: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    if strict_raises(state, (left, &left_evaluation), (right, &right_evaluation))? {
        // A comparison PostgreSQL refuses for the operand types raises while
        // it parses, before an operand folded at plan time runs.
        let operands = left_evaluation.errors() | right_evaluation.errors();
        let raises =
            operands | comparison_evals(state, left_evaluation, op, right_evaluation).errors;
        return Ok(Evaluation::failing(Type::Builtin(BuiltinType::Boolean), raises));
    }
    let comparison = if use_relations {
        related(state, (left, left_evaluation), op, (right, right_evaluation))?
    } else {
        comparison_evals(state, left_evaluation, op, right_evaluation)
    };
    Ok(Evaluation::deciding(comparison.outcomes(), comparison.errors))
}

/// What the planner makes of an operand of a strict operator.
#[derive(Clone, Copy)]
struct Planned {
    constant: bool,
    may_fold_to_null: bool,
}

impl Planned {
    /// What the planner makes of `operand`.
    fn of<C: Context>(context: &mut C, operand: &Expr) -> Result<Self, C::Error> {
        Ok(Self {
            constant: planner_constant(context, operand)?,
            may_fold_to_null: support::may_fold_to_null(context, operand)?,
        })
    }

    /// What the planner makes of a strict operator over `self` and `other`.
    fn joined(self, other: Self) -> Self {
        Self {
            constant: self.constant && other.constant,
            may_fold_to_null: self.may_fold_to_null || other.may_fold_to_null,
        }
    }
}

/// Whether the planner folds `expression` to a constant before it runs, as
/// it does a [`support::fixed`] expression over immutable functions with no
/// cast whose checks run at run time and no reference or answered node the
/// context leaves to run time.
fn planner_constant<C: Context>(context: &mut C, expression: &Expr) -> Result<bool, C::Error> {
    support::fixed(context, expression, Volatility::Immutable, super::literals::checks_at_run_time)
}

/// Whether a strict operator over `left` and `right`, both with an outcome,
/// always raises because one operand always raises and is constant or the
/// other cannot fold to `NULL`.
fn raises_through<Handle: Clone + Ord + Debug>(
    left: (&Evaluation<Handle>, Planned),
    right: (&Evaluation<Handle>, Planned),
) -> bool {
    if left.0.is_impossible() || right.0.is_impossible() {
        return false;
    }
    let raises = |(raising, planned): (&Evaluation<Handle>, Planned),
                  (other, other_planned): (&Evaluation<Handle>, Planned)| {
        raising.always_raises()
            && (planned.constant || !other.may_be_null() || !other_planned.may_fold_to_null)
    };
    raises(left, right) || raises(right, left)
}

/// Whether a strict operator always raises once `raising` does beside an
/// `other` operand that may be `NULL`, which the planner folds first only
/// when `raising` runs late and `other` may fold to `NULL`.
pub(super) fn raise_settles<C: Context>(
    context: &mut C,
    raising: &Expr,
    other: &Expr,
) -> Result<bool, C::Error> {
    Ok(planner_constant(context, raising)? || !support::may_fold_to_null(context, other)?)
}

/// [`raises_through`] under the dialect, reading the operands' plans only
/// when one always raises.
fn strict_raises<C: Context>(
    state: &mut State<'_, C>,
    (left, left_evaluation): (&Expr, &Evaluation<C::Type>),
    (right, right_evaluation): (&Expr, &Evaluation<C::Type>),
) -> Result<bool, C::Error> {
    if !(left_evaluation.always_raises() || right_evaluation.always_raises())
        || !state.dialect.strict_operators_raise_with_operands()
    {
        return Ok(false);
    }
    let left_planned = Planned::of(state.context, left)?;
    let right_planned = Planned::of(state.context, right)?;
    Ok(raises_through((left_evaluation, left_planned), (right_evaluation, right_planned)))
}

/// The comparison of the operands `left` and `right` read as their
/// evaluations, kept to the orders the guarantees relate the two operands
/// in.
fn related<C: Context>(
    state: &mut State<'_, C>,
    (left, left_evaluation): (&Expr, Evaluation<C::Type>),
    op: &BinaryOperator,
    (right, right_evaluation): (&Expr, Evaluation<C::Type>),
) -> Result<Compared, C::Error> {
    let order = state.dialect.comparison_order(&left_evaluation, &right_evaluation, state.context);
    let mut compared = comparison_evals(state, left_evaluation, op, right_evaluation);
    let (left, right) = (syntax::unnest(left), syntax::unnest(right));
    let (Some(order), Some(operator)) = (order, CmpOp::of(op).map(CmpOp::relation)) else {
        return Ok(compared);
    };
    // An operand stands equal to itself even where no relation is kept.
    if !state.guarantees.has_relations() && left != right {
        return Ok(compared);
    }
    let (Some(left), Some(right)) = (
        crate::support::subject(state.dialect, state.context, left)?,
        crate::support::subject(state.dialect, state.context, right)?,
    ) else {
        return Ok(compared);
    };
    let relation = state.guarantees.relation(order, &left, &right);
    compared.rows = RowKinds {
        all_true: compared.rows.may_be_true() && !relation.intersection(operator).is_empty(),
        all_false: compared.rows.may_be_false() && !relation.is_subset(operator),
        mixed: false,
    };
    Ok(compared)
}

/// `[ NOT ] BETWEEN`, forward.
pub(super) fn between<C: Context>(
    state: &mut State<'_, C>,
    expr: &Expr,
    low: &Expr,
    high: &Expr,
    negated: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    let x = forward(state, expr)?;
    let low_evaluation = forward(state, low)?;
    let low_cmp = related(state, (expr, x.clone()), &BinaryOperator::GtEq, (low, low_evaluation))?;
    let high_evaluation = forward(state, high)?;
    let high_cmp = related(state, (expr, x), &BinaryOperator::LtEq, (high, high_evaluation))?;
    let outcomes = support::and_outcomes(low_cmp.outcomes(), high_cmp.outcomes());
    let outcomes = if negated { support::not_outcomes(outcomes) } else { outcomes };
    Ok(Evaluation::deciding(outcomes, low_cmp.errors | high_cmp.errors))
}

/// The operator of a binary expression, forward.
pub(super) fn binary<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    op: &BinaryOperator,
    right: &Expr,
) -> Result<Evaluation<C::Type>, C::Error> {
    if let Some((left_fields, right_fields)) =
        support::row_equality_operands(state.dialect, left, op, right)
    {
        return super::rows::comparison(state, &left_fields, op, &right_fields);
    }
    match op {
        BinaryOperator::Eq
        | BinaryOperator::NotEq
        | BinaryOperator::Lt
        | BinaryOperator::LtEq
        | BinaryOperator::Gt
        | BinaryOperator::GtEq => comparison(state, left, op, right),
        BinaryOperator::StringConcat => left_deep(state, left, op, right, Class::Concat),
        BinaryOperator::Plus | BinaryOperator::Minus => {
            left_deep(state, left, op, right, Class::Additive)
        }
        BinaryOperator::Multiply | BinaryOperator::Divide | BinaryOperator::Modulo => {
            left_deep(state, left, op, right, Class::Multiplicative)
        }
        BinaryOperator::BitwiseAnd
        | BinaryOperator::BitwiseOr
        | BinaryOperator::PGBitwiseXor
        | BinaryOperator::PGBitwiseShiftLeft
        | BinaryOperator::PGBitwiseShiftRight => left_deep(state, left, op, right, Class::Bitwise),
        BinaryOperator::And | BinaryOperator::Or => {
            let and = *op == BinaryOperator::And;
            and_or(state, &syntax::and_or_terms(left, right, and), [left, right], and)
        }
        BinaryOperator::PGRegexMatch | BinaryOperator::PGRegexNotMatch => {
            let subject = forward(state, left)?;
            let pattern = forward(state, right)?;
            let negated = *op == BinaryOperator::PGRegexNotMatch;
            let mismatch = state.derived_collation([&subject, &pattern]).mismatch;
            Ok(state
                .dialect
                .regex_match(&subject, negated, &pattern, state.context)
                .unwrap_or_else(|| Evaluation::unknown(crate::Type::Builtin(BuiltinType::Boolean)))
                .with_collation_mismatch(mismatch))
        }
        BinaryOperator::Glob => {
            let subject = forward(state, left)?;
            let pattern = forward(state, right)?;
            Ok(state.dialect.glob_match(&subject, &pattern).unwrap_or_else(|| {
                Evaluation::new(None, true, Raises::Any, Values::Unlisted(Unlisted::any()))
            }))
        }
        BinaryOperator::Is | BinaryOperator::IsNot => {
            super::functions::is_distinct(state, left, right, *op == BinaryOperator::Is)
        }
        _ if crate::predicate::like_operator(op).is_some() => {
            super::functions::like(state, left, right, None, false)
        }
        _ => {
            // An operator the reading does not model may raise or answer
            // `NULL`.
            let left = forward(state, left)?;
            let right = forward(state, right)?;
            let result = if *op == BinaryOperator::PGOverlap {
                overlap_type(&left, &right, state.context)
            } else {
                syntax::boolean_operator(op).then_some(BuiltinType::Boolean)
            };
            let ty = result.map(Type::Builtin);
            Ok(Evaluation::new(ty, true, Raises::Any, Values::Unlisted(Unlisted::any())))
        }
    }
}

/// The type `left && right` answers, which one typed operand settles beside
/// an untyped one, `None` where no built-in `&&` takes the operands.
fn overlap_type<C: Context>(
    left: &Evaluation<C::Type>,
    right: &Evaluation<C::Type>,
    context: &C,
) -> Option<BuiltinType> {
    let left_result = left.ty().and_then(|ty| overlap_result(ty, context));
    let right_result = right.ty().and_then(|ty| overlap_result(ty, context));
    if left.scalar(context).is_untyped() {
        right_result
    } else if right.scalar(context).is_untyped() || left_result == right_result {
        left_result
    } else {
        None
    }
}

/// The type the built-in `&&` over `operand` answers in PostgreSQL 18's
/// `pg_operator`, reading a domain as its base and `cidr` as `inet`.
fn overlap_result<C: Context>(operand: &Type<C::Type>, context: &C) -> Option<BuiltinType> {
    use BuiltinType as B;
    if operand.scalar(context).is_array() {
        return Some(B::Boolean);
    }
    match operand.base(context).builtin()? {
        B::Tsquery => Some(B::Tsquery),
        B::Int2Vector
        | B::Oidvector
        | B::Int4Range
        | B::Int8Range
        | B::Numrange
        | B::Tsrange
        | B::Tstzrange
        | B::Daterange
        | B::Int4Multirange
        | B::Int8Multirange
        | B::Nummultirange
        | B::Tsmultirange
        | B::Tstzmultirange
        | B::Datemultirange
        | B::Box
        | B::Circle
        | B::Polygon
        | B::Inet
        | B::Cidr => Some(B::Boolean),
        _ => None,
    }
}

/// The forward evaluation of the flat `AND`/`OR` chain of `terms`, walked
/// iteratively. While the path budget holds, a term is read under what each
/// outcome of the prefix seen so far implies, so the terms stay correlated;
/// past the budget, the terms read independently under the base guarantees.
pub(super) fn and_or<C: Context>(
    state: &mut State<'_, C>,
    terms: &[&Expr],
    operands: [&Expr; 2],
    and: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    if state.cache.enabled() {
        state.scope.chain = true;
    }
    let combine = if and { support::and_outcomes_set } else { support::or_outcomes_set };
    if state.dialect.folds_deciding_constants()
        && let Some(error) = folded_chain(state, terms, and)?
    {
        if let Some(facts) = state.facts.as_mut() {
            record_chain_aliases(facts, operands, and);
        }
        let decided = if and { Outcomes::FALSE } else { Outcomes::TRUE };
        return Ok(Evaluation::condition(decided, Raises::Any.when(error)));
    }
    if state.facts.is_some() {
        record_chain(state, operands, and)?;
    }
    let base = state.guarantees.clone();
    let mut prefix = Prefix::start(&base, and);
    let mut outcomes = if and { Outcomes::TRUE } else { Outcomes::FALSE };
    let mut raises = Errors::default();
    let construct = if and { "AND" } else { "OR" };
    // A term that decides the chain may be read first, and the engine then
    // skips a term that would raise.
    let mut deciding = false;
    let mut first = true;
    for (position, term) in terms.iter().enumerate() {
        // The first term has no prefix to read under, nor has a term after a
        // prefix that always raises, and each later term reads correlated
        // only while the budget holds.
        if !first && !outcomes.is_empty() && state.budget.get() > 0 {
            state.budget.set(state.budget.get() - 1);
            let mut next_outcomes = Outcomes::NONE;
            // The term is read once per outcome the prefix may take, under
            // what that outcome implies, so the sides correlate.
            for (single, guarantee) in [
                (Outcomes::TRUE, &prefix.truth),
                (Outcomes::FALSE, &prefix.falsity),
                (Outcomes::NULL, &prefix.null),
            ] {
                if single.intersection(outcomes).is_empty() {
                    continue;
                }
                let evaluation = state.within(term, guarantee)?;
                let evaluation = state.as_condition(construct, evaluation);
                let evaluation_outcomes = evaluation.outcomes();
                deciding |=
                    if and { evaluation_outcomes.falsity } else { evaluation_outcomes.truth };
                for reading in support::OUTCOMES {
                    if reading.intersection(evaluation_outcomes).is_empty() {
                        continue;
                    }
                    next_outcomes = next_outcomes.union(combine(single, reading));
                }
                raises |= evaluation.errors();
            }
            outcomes = next_outcomes;
        } else {
            let guarantees = state.guarantees;
            let evaluation = state.within(term, guarantees)?;
            let evaluation = state.as_condition(construct, evaluation);
            let evaluation_outcomes = evaluation.outcomes();
            deciding |= if and { evaluation_outcomes.falsity } else { evaluation_outcomes.truth };
            outcomes = combine(outcomes, evaluation_outcomes);
            raises |= evaluation.errors();
        }
        first = false;
        // The running guarantees feed the next term's correlated reads, so
        // the last term updates none.
        if position + 1 < terms.len() && state.budget.get() > 0 {
            prefix = prefix.advanced(state, term, &base, and)?;
        }
    }
    if deciding {
        outcomes = outcomes.union(if and { Outcomes::FALSE } else { Outcomes::TRUE });
    }
    Ok(Evaluation::deciding(outcomes, raises))
}

fn record_chain_aliases<Handle, Cast>(
    facts: &mut super::facts::Collector<Handle, Cast>,
    operands: [&Expr; 2],
    and: bool,
) {
    let operator = if and { BinaryOperator::And } else { BinaryOperator::Or };
    let mut pending = Vec::from(operands);
    while let Some(node) = pending.pop() {
        match node {
            Expr::Nested(inner) => {
                facts.aliases.push((
                    super::facts::address(node),
                    super::facts::address(syntax::unnest(inner)),
                ));
                pending.push(inner);
            }
            Expr::BinaryOp { left, op, right } if *op == operator => {
                pending.extend([left.as_ref(), right.as_ref()]);
            }
            _ => {}
        }
    }
}

pub(super) fn record_chain<'expression, C: Context>(
    state: &mut State<'_, C>,
    operands: [&'expression Expr; 2],
    and: bool,
) -> Result<Vec<&'expression Expr>, C::Error> {
    let budget = state.budget.get();
    let initial_budget = state.facts.as_ref().map_or(0, |facts| facts.budget);
    let operator = if and { BinaryOperator::And } else { BinaryOperator::Or };
    let combine = if and { support::and_outcomes_set } else { support::or_outcomes_set };
    let mut pending = vec![(operands[1], false), (operands[0], false)];
    let mut evaluations: Vec<(Evaluation<C::Type>, crate::Volatility)> = Vec::new();
    let mut terms = Vec::new();
    while let Some((node, expanded)) = pending.pop() {
        match node {
            Expr::Nested(inner) => {
                if let Some(facts) = state.facts.as_mut() {
                    facts.aliases.push((
                        super::facts::address(node),
                        super::facts::address(syntax::unnest(inner)),
                    ));
                }
                pending.push((inner, false));
            }
            Expr::BinaryOp { left, op, right } if *op == operator => {
                if expanded {
                    let (right, right_volatility) = evaluations.remove(evaluations.len() - 1);
                    let (left, left_volatility) = evaluations.remove(evaluations.len() - 1);
                    let volatility = left_volatility.max(right_volatility);
                    let evaluation = Evaluation::deciding(
                        combine(left.outcomes(), right.outcomes()),
                        left.errors() | right.errors(),
                    );
                    if let Some(facts) = state.facts.as_mut() {
                        facts.record(node, &evaluation, volatility);
                    }
                    evaluations.push((evaluation, volatility));
                } else {
                    pending.extend([(node, true), (right, false), (left, false)]);
                }
            }
            _ => {
                state.budget.set(initial_budget);
                let evaluation = state.condition(if and { "AND" } else { "OR" }, node)?;
                evaluations.push((evaluation, state.last_volatility));
                terms.push(node);
            }
        }
    }
    if state.facts.as_ref().is_some_and(|facts| facts.chain_readings) {
        record_chain_readings(state, &terms, and)?;
    }
    state.budget.set(budget);
    Ok(terms)
}

fn record_chain_readings<C: Context>(
    state: &mut State<'_, C>,
    terms: &[&Expr],
    and: bool,
) -> Result<(), C::Error> {
    state.budget.set(0);
    let restrictions = if and {
        [Outcomes::TRUE, Outcomes::NOT_FALSE]
    } else {
        [Outcomes::FALSE, Outcomes::NOT_TRUE]
    };
    let mut narrowed = Vec::with_capacity(terms.len());
    for term in terms {
        narrowed.push(super::super::backward::implied_each_within(
            term,
            &restrictions,
            state.dialect,
            state.context,
            state.guarantees,
            state.budget,
            state.cache,
        )?);
    }
    let mut prefixes = Vec::with_capacity(terms.len() + 1);
    prefixes.push([state.guarantees.clone(), state.guarantees.clone()]);
    for restrictions in &narrowed {
        let previous = &prefixes[prefixes.len() - 1];
        prefixes.push([previous[0].meet(&restrictions[0]), previous[1].meet(&restrictions[1])]);
    }
    let mut suffix = [state.guarantees.clone(), state.guarantees.clone()];
    for position in (0..terms.len()).rev() {
        let decisive = prefixes[position][0].meet(&suffix[0]);
        let non_deciding = prefixes[position][1].meet(&suffix[1]);
        let decisive = super::evaluate_within(
            terms[position],
            state.dialect,
            state.context,
            &decisive,
            state.budget,
            state.cache,
        )?;
        let non_deciding = super::evaluate_within(
            terms[position],
            state.dialect,
            state.context,
            &non_deciding,
            state.budget,
            state.cache,
        )?;
        if let Some(facts) = state.facts.as_mut() {
            facts.terms.push((
                super::facts::address(terms[position]),
                super::facts::TermFacts { decisive, non_deciding },
            ));
        }
        suffix = [narrowed[position][0].meet(&suffix[0]), narrowed[position][1].meet(&suffix[1])];
    }
    Ok(())
}

/// The guarantees each outcome of the prefix of an `AND`/`OR` chain seen so
/// far implies, and the guarantee of the prefix not being false, or not
/// being true for an `OR`, which the outcome updates draw on.
struct Prefix<R, Handle> {
    truth: Guarantees<R, Handle>,
    falsity: Guarantees<R, Handle>,
    null: Guarantees<R, Handle>,
    helper: Guarantees<R, Handle>,
}

impl<R: Ord + Clone, Handle: Clone + Ord + Debug> Prefix<R, Handle> {
    /// The empty prefix of a chain read under `base`, which takes the
    /// chain's identity outcome.
    fn start(base: &Guarantees<R, Handle>, and: bool) -> Self {
        Self {
            truth: if and { base.clone() } else { Guarantees::impossible() },
            falsity: if and { Guarantees::impossible() } else { base.clone() },
            null: Guarantees::impossible(),
            helper: base.clone(),
        }
    }

    /// The prefix extended by `term`, the chain being read under `base`.
    fn advanced<C: Context<Reference = R, Type = Handle>>(
        self,
        state: &mut State<'_, C>,
        term: &Expr,
        base: &Guarantees<R, Handle>,
        and: bool,
    ) -> Result<Self, C::Error> {
        if and {
            let [truth, null_from_null, null_from_true, false_from_helper, helper] = narrow_each(
                state,
                term,
                [
                    (&self.truth, Outcomes::TRUE),
                    (&self.null, Outcomes::NOT_FALSE),
                    (&self.truth, Outcomes::NULL),
                    (&self.helper, Outcomes::FALSE),
                    (&self.helper, Outcomes::NOT_FALSE),
                ],
            )?;
            return Ok(Self {
                truth,
                falsity: self.falsity.join(&false_from_helper),
                null: null_from_null.join(&null_from_true),
                helper,
            });
        }
        // The term alone may be the true one, so it is read under the base,
        // not the prefix.
        let [falsity, true_from_base, null_from_null, null_from_helper, helper] = narrow_each(
            state,
            term,
            [
                (&self.falsity, Outcomes::FALSE),
                (base, Outcomes::TRUE),
                (&self.null, Outcomes::NOT_TRUE),
                (&self.helper, Outcomes::NULL),
                (&self.helper, Outcomes::NOT_TRUE),
            ],
        )?;
        Ok(Self {
            truth: self.truth.join(&true_from_base),
            falsity,
            null: null_from_null.join(&null_from_helper),
            helper,
        })
    }
}

/// Whether the planner may raise as it reduces the `AND`/`OR` chain of
/// `terms` to a constant term that decides it, `false` under `AND` and
/// `true` under `OR`, `None` when no term folds to that constant. Nested
/// chains of the same operator flatten into the chain, and the planner
/// folds the constants of every term before the deciding one.
pub(super) fn folded_chain<C: Context>(
    state: &mut State<'_, C>,
    terms: &[&Expr],
    and: bool,
) -> Result<Option<bool>, C::Error> {
    let decided = if and { Outcomes::FALSE } else { Outcomes::TRUE };
    let op = if and { BinaryOperator::And } else { BinaryOperator::Or };
    let mut flat = Vec::with_capacity(terms.len());
    let mut pending: Vec<&Expr> = terms.iter().rev().copied().collect();
    while let Some(term) = pending.pop() {
        match syntax::unnest(term) {
            Expr::BinaryOp { left, op: inner, right } if *inner == op => {
                pending.extend(syntax::and_or_terms(left, right, and).into_iter().rev());
            }
            term => flat.push((term, None)),
        }
    }
    let construct = if and { "AND" } else { "OR" };
    let mut deciding = None;
    // The constants are read first, but PostgreSQL parses the terms in
    // written order, so each keeps what it records until all are read.
    let inherited = core::mem::take(&mut state.parsing);
    for (position, (term, parsed)) in flat.iter_mut().enumerate() {
        if planner_constant(state.context, term)? {
            let evaluation = state.condition(construct, term)?;
            *parsed = Some(core::mem::take(&mut state.parsing));
            if evaluation.outcomes() == decided && !evaluation.may_raise() {
                if let Some(facts) = state.facts.as_mut() {
                    facts.terms.push((
                        super::facts::address(term),
                        super::facts::TermFacts {
                            decisive: evaluation.clone(),
                            non_deciding: evaluation,
                        },
                    ));
                }
                deciding = Some(position);
                break;
            }
        }
    }
    state.parsing = inherited;
    let Some(deciding) = deciding else {
        return Ok(None);
    };
    // The planner never runs a term it skips, but PostgreSQL parses it.
    let guarantees = state.guarantees;
    let mut skipped = Vec::new();
    for (term, parsed) in &mut flat {
        if let Some(parsed) = parsed.take() {
            state.parse(parsed);
        } else {
            let evaluation = state.within(term, guarantees)?;
            state.as_condition(construct, evaluation);
            skipped.push(*term);
        }
    }
    if state.facts.is_some() {
        for term in skipped {
            state.volatility = state.volatility.max(super::effects::skipped(
                state.dialect,
                state.context,
                term,
                state.depth,
            )?);
        }
    }
    for (term, _) in &flat[..deciding] {
        if folding_may_raise(state, term)? {
            return Ok(Some(true));
        }
    }
    Ok(Some(false))
}

/// Whether the planner may raise as it folds the immutable constants within
/// `expression`, which it does before the expression runs. It folds the
/// arguments of a call it leaves for run time, the body of a callee it
/// inlines, and the conversion of a cast whose checks it leaves for run
/// time. A call that may reach an inlinable callee or one the context does
/// not know, or a node without operands to walk, such as a subquery, may
/// raise wherever it raises.
fn folding_may_raise<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
) -> Result<bool, C::Error> {
    let mut stack = vec![expression];
    while let Some(node) = stack.pop() {
        let node = syntax::unnest(node);
        if syntax::is_reference(node) {
            continue;
        }
        // An answer stands for the node and its operands, which hides the
        // parts the planner folds.
        if let Some(answer) = state.context.expression(node)? {
            if answer.may_raise() {
                return Ok(true);
            }
            continue;
        }
        match node {
            Expr::Cast { kind, expr, data_type, .. }
                if super::literals::checks_at_run_time(state.context, node)? =>
            {
                if !planner_constant(state.context, expr)? {
                    stack.push(expr);
                    continue;
                }
                let source = forward(state, expr)?;
                if super::literals::conversion(state, kind, source, data_type).may_raise() {
                    return Ok(true);
                }
                continue;
            }
            Expr::TypedString(typed)
                if super::literals::checks_at_run_time(state.context, node)? =>
            {
                if super::literals::typed_string(state.context, typed).may_raise() {
                    return Ok(true);
                }
                continue;
            }
            _ => {}
        }
        let walked = !planner_constant(state.context, node)?
            && match node {
                Expr::Function(call) => {
                    support::push_unfolded_call(state.context, &mut stack, call)?
                }
                _ => support::push_operands(&mut stack, node),
            };
        if !walked && forward(state, node)?.may_raise() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// [`backward::implied_each_within`](super::super::backward::implied_each_within)
/// on one term for each `(base, outcomes)` request, drawing on the pass's
/// budget. Requests on equal bases share one backward pass, and an
/// impossible base implies impossible guarantees without one.
fn narrow_each<C, Reference, Handle, Error, const N: usize>(
    state: &mut State<'_, C>,
    term: &Expr,
    requests: [(&Guarantees<Reference, Handle>, Outcomes); N],
) -> Result<[Guarantees<Reference, Handle>; N], Error>
where
    C: Context<Reference = Reference, Type = Handle, Error = Error>,
    Reference: Clone + Ord,
    Handle: Clone + Ord + Debug,
{
    let mut narrowed: [Guarantees<Reference, Handle>; N] =
        core::array::from_fn(|_| Guarantees::impossible());
    let mut answered = [false; N];
    for (position, &(base, _)) in requests.iter().enumerate() {
        if answered[position] || base.is_impossible() {
            continue;
        }
        let sharing: Vec<usize> = (position..N)
            .filter(|&other| {
                let other_base = requests[other].0;
                !answered[other] && (core::ptr::eq(other_base, base) || *other_base == *base)
            })
            .collect();
        let outcomes: Vec<Outcomes> = sharing.iter().map(|&other| requests[other].1).collect();
        let answers = super::super::backward::implied_each_within(
            term,
            &outcomes,
            state.dialect,
            state.context,
            base,
            state.budget,
            state.cache,
        )?;
        for (other, answer) in sharing.into_iter().zip(answers) {
            narrowed[other] = answer;
            answered[other] = true;
        }
    }
    Ok(narrowed)
}

/// The unary operator of an expression, forward.
pub(super) fn unary<C: Context>(
    state: &mut State<'_, C>,
    op: UnaryOperator,
    expr: &Expr,
) -> Result<Evaluation<C::Type>, C::Error> {
    match op {
        UnaryOperator::Not => {
            let inner = state.condition("NOT", expr)?;
            if inner.is_impossible() {
                return Ok(Evaluation::impossible(Type::Builtin(BuiltinType::Boolean)));
            }
            let outcomes = inner.outcomes();
            Ok(Evaluation::deciding(
                Outcomes { truth: outcomes.falsity, falsity: outcomes.truth, null: outcomes.null },
                inner.errors(),
            ))
        }
        UnaryOperator::Minus => negate(state, expr),
        UnaryOperator::Plus => {
            let inner = forward(state, expr)?;
            if state.dialect.unary_plus_preserves(&inner, state.context) {
                let ty = inner.ty().cloned().map(without_numeric_typmod);
                return Ok(inner.with_type(ty));
            }
            Ok(Evaluation::reading(
                inner.ty().cloned(),
                inner.may_be_null(),
                inner.errors() | Raises::Any.when(support::sign_may_raise(&inner, state.context)),
                Values::Unlisted(Unlisted::any()),
            )
            .with_collation(inner.collation()))
        }
        _ => {
            let inner = forward(state, expr)?;
            if let Some(result) = state.dialect.prefix_operator(op, &inner, state.context) {
                return Ok(result);
            }
            // An operator the reading does not model may raise or answer
            // `NULL`.
            Ok(Evaluation::new(None, true, Raises::Any, Values::Unlisted(Unlisted::any())))
        }
    }
}

/// The precedence class a flat left-nested chain of binary operators walks
/// over; operators of a class fold left-associatively along their own spine.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    Additive,
    Multiplicative,
    Bitwise,
    Concat,
}

/// The chain class of `op`, when it walks a left-deep spine.
fn chain_class(op: &BinaryOperator) -> Option<Class> {
    match op {
        BinaryOperator::Plus | BinaryOperator::Minus => Some(Class::Additive),
        BinaryOperator::Multiply | BinaryOperator::Divide | BinaryOperator::Modulo => {
            Some(Class::Multiplicative)
        }
        BinaryOperator::BitwiseAnd
        | BinaryOperator::BitwiseOr
        | BinaryOperator::PGBitwiseXor
        | BinaryOperator::PGBitwiseShiftLeft
        | BinaryOperator::PGBitwiseShiftRight => Some(Class::Bitwise),
        BinaryOperator::StringConcat => Some(Class::Concat),
        _ => None,
    }
}

/// The forward evaluation of a flat left-nested chain of `op` and the same
/// precedence class, walked iteratively so a long spine keeps the stack flat:
/// the leftmost operand is read once, then the (operator, right operand)
/// pairs fold upward.
fn left_deep<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    op: &BinaryOperator,
    right: &Expr,
    class: Class,
) -> Result<Evaluation<C::Type>, C::Error> {
    // The spine's (operator, left operand, right operand) triples read
    // top-down, the root first; the walk stops at a different class or a
    // non-operator.
    let mut triples: alloc::vec::Vec<(&BinaryOperator, &Expr, &Expr)> = alloc::vec::Vec::new();
    let mut spine = left;
    triples.push((op, spine, right));
    loop {
        let node = syntax::unnest(spine);
        let Expr::BinaryOp { left: l, op: o, right: r } = node else {
            break;
        };
        if chain_class(o) != Some(class)
            || support::row_against_subquery(state.dialect, l, r).is_some()
        {
            break;
        }
        spine = l;
        triples.push((o, spine, r));
    }
    let strict = state.dialect.strict_operators_raise_with_operands();
    // The folded prefix's plan, read once an operand always raises and then
    // carried up so a long spine is walked once.
    let mut planned: Option<Planned> = None;
    let mut acc = forward(state, spine)?;
    for (o, l, r) in triples.iter().rev() {
        if let Some(facts) = state.facts.as_mut()
            && let Expr::BinaryOp { op: operator, .. } = syntax::unnest(l)
            && chain_class(operator) == Some(class)
        {
            facts.record_nested(l, &acc, state.volatility);
        }
        let right = forward(state, r)?;
        let mut raises = strict && (acc.always_raises() || right.always_raises());
        let operand_raises = acc.errors() | right.errors();
        if raises || planned.is_some() {
            let left_planned = match planned {
                Some(left_planned) => left_planned,
                None => Planned::of(state.context, l)?,
            };
            let right_planned = Planned::of(state.context, r)?;
            raises &= raises_through((&acc, left_planned), (&right, right_planned));
            planned = Some(left_planned.joined(right_planned));
        }
        let mut combine = |left: Evaluation<C::Type>, right: Evaluation<C::Type>| {
            match class {
                Class::Additive | Class::Multiplicative => {
                    arithmetic_combine(state, left, o, right)
                }
                Class::Bitwise => bitwise_combine(state, left, o, right),
                Class::Concat => {
                    let collation = state.derived_collation([&left, &right]);
                    concat_combine(state, &left, &right)
                        .with_derived_collation(collation, state.context)
                }
            }
        };
        acc = if raises {
            // An operator PostgreSQL refuses for the operand types raises
            // while it parses, before an operand folded at plan time runs.
            let typed = |operand: &Evaluation<C::Type>| Evaluation::unknown(operand.ty().cloned());
            let refusal = combine(typed(&acc), typed(&right));
            let raises = operand_raises | refusal.errors().when(refusal.always_raises());
            combine(acc, right).with_null(false).with_errors(raises).with_values(Values::none())
        } else {
            combine(acc, right)
        };
    }
    Ok(acc)
}

/// The combination of two already-evaluated operands of `left || right`.
fn concat_combine<C: Context>(
    state: &State<'_, C>,
    left: &Evaluation<C::Type>,
    right: &Evaluation<C::Type>,
) -> Evaluation<C::Type> {
    if left.is_uninformative() || right.is_uninformative() {
        return Evaluation::unknown(None);
    }
    let raises = left.errors() | right.errors();
    let null = left.may_be_null() || right.may_be_null();
    if left.is_impossible() || right.is_impossible() {
        return Evaluation::impossible(Type::Builtin(BuiltinType::Text));
    }
    if let Some(array) = super::arrays::concat(left, right, state.context) {
        return array;
    }
    // An untyped `NULL` takes the text side `||` needs.
    let is_text = |evaluation: &Evaluation<C::Type>| {
        evaluation.scalar(state.context).is_text()
            || evaluation.scalar(state.context) == ScalarType::UnknownLiteral
            || evaluation.is_untyped_null()
    };
    if !is_text(left) && !is_text(right) {
        // Neither side is text, so `||` has no type to resolve to.
        return Evaluation::new(
            Type::Builtin(BuiltinType::Text),
            null,
            Raises::Any,
            Values::Unlisted(Unlisted::any()),
        )
        .with_parsing(Parsing::unmodelled());
    }
    // `||` is strict: a `NULL` side nulls the result.
    if left.is_always_null() || right.is_always_null() {
        return Evaluation::null(Type::Builtin(BuiltinType::Text)).with_errors(raises);
    }
    if let Some(folded) = state.dialect.concat(left, right, state.context) {
        return folded;
    }
    Evaluation::reading(
        Type::Builtin(BuiltinType::Text),
        null,
        raises,
        Values::Unlisted(Unlisted::any()),
    )
}

/// The combination of two already-evaluated operands of a numeric operator,
/// deferring the fold and the bounds to the dialect.
fn arithmetic_combine<C: Context>(
    state: &mut State<'_, C>,
    left: Evaluation<C::Type>,
    op: &BinaryOperator,
    right: Evaluation<C::Type>,
) -> Evaluation<C::Type> {
    if left.is_uninformative() || right.is_uninformative() {
        return Evaluation::unknown(None);
    }
    let untyped =
        |side: &Evaluation<C::Type>| side.scalar(state.context) == ScalarType::UnknownLiteral;
    let (left_untyped, right_untyped) = (untyped(&left), untyped(&right));
    // Two untyped operands fit the operator of every type alike.
    if left_untyped && right_untyped && state.dialect.resolves_operators_while_parsing() {
        let evaluation =
            crate::refusal::operator(pg::AMBIGUOUS_FUNCTION, &left, op, &right, state.context);
        state.parse(evaluation.parsing().clone());
        return evaluation;
    }
    // PostgreSQL resolves the operator before it reads an untyped literal.
    let recorded = core::mem::take(&mut state.parsing);
    let (left, right) = arithmetic_sides(state, left, right);
    let read = core::mem::replace(&mut state.parsing, recorded);
    if left.is_impossible() || right.is_impossible() {
        state.parse(read);
        return Evaluation::impossible(None);
    }
    let mut evaluation = state.dialect.arithmetic(&left, op, &right, state.context);
    if evaluation.parsing().refused && (left_untyped || right_untyped) {
        // The refusal names the type the literal has before it is read.
        let written = |side: &Evaluation<C::Type>, untyped: bool| {
            Evaluation::null(if untyped { None } else { side.ty().cloned() })
        };
        evaluation = crate::refusal::operator(
            pg::UNDEFINED_FUNCTION,
            &written(&left, left_untyped),
            op,
            &written(&right, right_untyped),
            state.context,
        );
    }
    state.parse(evaluation.parsing().clone());
    state.parse(read);
    evaluation
}

/// The combination of two already-evaluated operands of a bitwise operator,
/// an untyped one read as the type the other picks.
fn bitwise_combine<C: Context>(
    state: &mut State<'_, C>,
    left: Evaluation<C::Type>,
    op: &BinaryOperator,
    right: Evaluation<C::Type>,
) -> Evaluation<C::Type> {
    let integer = Type::Builtin(BuiltinType::Integer);
    let shift = syntax::shift_operator(op);
    let (left, right) = match (left.scalar(state.context), right.scalar(state.context)) {
        (ScalarType::Integer(_), _) if right.is_untyped() => {
            let target = if shift { Some(&integer) } else { left.ty() };
            let right = state.reinterpret_unknown(right, target);
            (left, right)
        }
        (_, ScalarType::Integer(width))
            if left.is_untyped() && (!shift || width == IntegerType::Integer) =>
        {
            (state.reinterpret_unknown(left, right.ty()), right)
        }
        _ => (left, right),
    };
    if left.is_impossible() || right.is_impossible() {
        return Evaluation::impossible(None);
    }
    let evaluation = state.dialect.bitwise(&left, op, &right, state.context).unwrap_or_else(|| {
        // An operator the reading does not model may raise or answer
        // `NULL`.
        Evaluation::new(None, true, Raises::Any, Values::Unlisted(Unlisted::any()))
    });
    state.parse(evaluation.parsing().clone());
    evaluation
}

/// The type a numeric binary operator resolves to.
pub(crate) fn arithmetic_type<C: Context>(
    left: Option<&Type<C::Type>>,
    right: Option<&Type<C::Type>>,
    context: &C,
) -> Option<Type<C::Type>> {
    let left_scalar = left.map_or(ScalarType::Unknown, |value| value.scalar(context));
    let right_scalar = right.map_or(ScalarType::Unknown, |value| value.scalar(context));
    match (left_scalar, right_scalar) {
        (ScalarType::Integer(left_integer), ScalarType::Integer(right_integer)) => {
            Some(Type::Builtin(match left_integer.wider(right_integer) {
                sql_values::postgres::IntegerType::Smallint => BuiltinType::Smallint,
                sql_values::postgres::IntegerType::Integer => BuiltinType::Integer,
                sql_values::postgres::IntegerType::Bigint => BuiltinType::Bigint,
            }))
        }
        (left, right) if left.is_number() && right.is_number() => {
            Some(Type::Builtin(BuiltinType::Numeric(None)))
        }
        (scalar, ScalarType::UnknownLiteral) if scalar.is_number() => {
            left.cloned().map(without_numeric_typmod)
        }
        (ScalarType::UnknownLiteral, scalar) if scalar.is_number() => {
            right.cloned().map(without_numeric_typmod)
        }
        // PostgreSQL has `real` operators for two `real` operands alone.
        (ScalarType::Float, number) | (number, ScalarType::Float) if number.is_number() => {
            Some(Type::Builtin(BuiltinType::DoublePrecision))
        }
        (ScalarType::Float, ScalarType::Float) if scalar::is_double_precision(right, context) => {
            right.cloned()
        }
        (ScalarType::Float, _) => left.cloned(),
        (_, ScalarType::Float) => right.cloned(),
        _ => None,
    }
}

/// Removes a numeric scalar or array's declared precision and scale.
pub(crate) fn without_numeric_typmod<Handle>(ty: Type<Handle>) -> Type<Handle> {
    match ty {
        Type::Builtin(BuiltinType::Numeric(_)) => Type::Builtin(BuiltinType::Numeric(None)),
        Type::Builtin(BuiltinType::NumericArray(_)) => {
            Type::Builtin(BuiltinType::NumericArray(None))
        }
        ty => ty,
    }
}

/// A datetime type's chain and rank, with the type without its precision.
/// Dates, timestamps and `timestamptz`s make one chain, `time`s and
/// `timetz`s another, and PostgreSQL converts each type implicitly to the
/// higher ranks of its chain.
const fn datetime_rank(ty: BuiltinType) -> Option<(u8, u8, BuiltinType)> {
    Some(match ty {
        BuiltinType::Date => (0, 0, BuiltinType::Date),
        BuiltinType::Timestamp(_) => (0, 1, BuiltinType::Timestamp(None)),
        BuiltinType::TimestampTz(_) => (0, 2, BuiltinType::TimestampTz(None)),
        BuiltinType::Time(_) => (1, 0, BuiltinType::Time(None)),
        BuiltinType::TimeTz(_) => (1, 1, BuiltinType::TimeTz(None)),
        _ => return None,
    })
}

/// The type PostgreSQL resolves two different datetime types to, the higher
/// ranked one without a precision, `None` for types of different chains or
/// not datetime types.
pub(crate) fn datetime_common(left: BuiltinType, right: BuiltinType) -> Option<BuiltinType> {
    let (left_chain, left_rank, left_unmodified) = datetime_rank(left)?;
    let (right_chain, right_rank, right_unmodified) = datetime_rank(right)?;
    if left_chain != right_chain {
        return None;
    }
    Some(if left_rank >= right_rank { left_unmodified } else { right_unmodified })
}

/// Whether a value of type `from` converts to the datetime type `to` a join
/// resolved it to.
pub(crate) fn datetime_widens<Handle: Clone + Ord + Debug>(
    from: Option<&Type<Handle>>,
    to: &Type<Handle>,
) -> bool {
    let (Some(from), Some(to)) = (from.and_then(Type::builtin), to.builtin()) else {
        return false;
    };
    from != to && datetime_common(from, to) == Some(to)
}

/// `evaluation` read as the datetime type `target` a join resolved it to,
/// `None` when `target` is not one. A date reads as the timestamp at its
/// midnight, raising past the timestamp range. A zoned target reads the
/// session time zone, so its values stay unlisted, and a date or a timestamp
/// shifted by that zone may pass the range.
pub(crate) fn datetime_widened<Handle: Clone + Ord + Debug>(
    evaluation: &Evaluation<Handle>,
    target: &Type<Handle>,
) -> Option<Evaluation<Handle>> {
    if !datetime_widens(evaluation.ty(), target) {
        return None;
    }
    let (from, to) = (evaluation.ty()?.builtin()?, target.builtin()?);
    let (chain, from_rank, _) = datetime_rank(from)?;
    if datetime_rank(to).is_some_and(|(_, to_rank, _)| to_rank == from_rank) {
        return Some(evaluation.clone().with_type(target.clone()));
    }
    let null = evaluation.may_be_null();
    let unlisted = || Values::Unlisted(Unlisted::over(Some(target), &[evaluation]));
    if from != BuiltinType::Date || to != BuiltinType::Timestamp(None) {
        let raises =
            evaluation.errors() | Raises::Only(pg::DATETIME_FIELD_OVERFLOW).when(chain == 0);
        return Some(Evaluation::reading(target.clone(), null, raises, unlisted()));
    }
    let Values::Listed(listed) = evaluation.values() else {
        let raises = evaluation.errors() | Raises::Only(pg::DATETIME_FIELD_OVERFLOW);
        return Some(Evaluation::reading(target.clone(), null, raises, unlisted()));
    };
    let mut raises = evaluation.errors();
    let mut values = BTreeSet::new();
    for date in listed.iter().filter_map(PgValue::as_date) {
        match date.to_timestamp() {
            Ok(timestamp) => {
                values.insert(PgValue::Timestamp(timestamp));
            }
            Err(error) => raises |= Errors::worded(error.sqlstate(), error),
        }
    }
    Some(Evaluation::reading(target.clone(), null, raises, Values::Listed(values)))
}

/// Resolves arithmetic literals against their numeric operand.
fn arithmetic_sides<C: Context>(
    state: &mut State<'_, C>,
    left: Evaluation<C::Type>,
    right: Evaluation<C::Type>,
) -> (Evaluation<C::Type>, Evaluation<C::Type>) {
    let number = |scalar: ScalarType| scalar.is_number() || scalar == ScalarType::Float;
    match (left.scalar(state.context), right.scalar(state.context)) {
        (ScalarType::UnknownLiteral, right_scalar) if number(right_scalar) => {
            (state.reinterpret_unknown(left, right.ty()), right)
        }
        (left_scalar, ScalarType::UnknownLiteral) if number(left_scalar) => {
            let right = state.reinterpret_unknown(right, left.ty());
            (left, right)
        }
        (ScalarType::UnknownLiteral, ScalarType::UnknownLiteral) => {
            let integer = Type::Builtin(BuiltinType::Integer);
            (
                reinterpret_unknown(left, Some(&integer), state.context).with_errors(Raises::Any),
                reinterpret_unknown(right, Some(&integer), state.context),
            )
        }
        _ => (left, right),
    }
}

/// The bound negated.
pub(crate) fn neg_bound(bound: &Bound<PgNumeric>) -> Bound<PgNumeric> {
    match bound {
        Bound::Unbounded => Bound::Unbounded,
        Bound::Included(value) => Bound::Included(-value.clone()),
        Bound::Excluded(value) => Bound::Excluded(-value.clone()),
    }
}

/// Whether the interval admits zero.
pub(crate) fn interval_contains_zero(interval: &Interval<PgNumeric>) -> bool {
    let zero = PgNumeric::from(0_i64);
    let low_ok = match &interval.low {
        Bound::Unbounded => true,
        Bound::Included(value) => *value <= zero,
        Bound::Excluded(value) => *value < zero,
    };
    let high_ok = match &interval.high {
        Bound::Unbounded => true,
        Bound::Included(value) => *value >= zero,
        Bound::Excluded(value) => *value > zero,
    };
    low_ok && high_ok
}

pub(super) fn signed_literal<C: Context>(
    state: &mut State<'_, C>,
    expr: &Expr,
) -> Option<Evaluation<C::Type>> {
    // A minus chain over a number literal folds into the literal, typed the
    // way PostgreSQL's `make_const` types the signed constant.
    if let Some((number, negated)) = syntax::signed_number(expr, true)
        && let Some((value, ty)) = scalar::number_literal(number, negated)
    {
        if let Some(facts) = state.facts.as_mut() {
            let mut occurrence = expr;
            let mut negative = !negated;
            let literal = |(value, identity)| {
                Evaluation::known(value, Type::Builtin(identity))
                    .with_numeric_scale(crate::postgres::literal_numeric_scale(number))
            };
            let positive = scalar::number_literal(number, false).map(literal);
            let negative_value = scalar::number_literal(number, true).map(literal);
            loop {
                if let Some(evaluation) = if negative { &negative_value } else { &positive } {
                    facts.record_nested(occurrence, evaluation, crate::Volatility::Immutable);
                }
                let Expr::UnaryOp { op: UnaryOperator::Minus, expr: inner } =
                    syntax::unnest(occurrence)
                else {
                    break;
                };
                occurrence = inner;
                negative = !negative;
            }
        }
        return Some(
            Evaluation::known(value, Type::Builtin(ty))
                .with_numeric_scale(crate::postgres::literal_numeric_scale(number)),
        );
    }
    None
}

/// The forward evaluation of `-expr`.
fn negate<C: Context>(
    state: &mut State<'_, C>,
    expr: &Expr,
) -> Result<Evaluation<C::Type>, C::Error> {
    let inner = forward(state, expr)?;
    let ty = inner.ty().cloned().map(without_numeric_typmod);
    let category = inner.scalar(state.context);
    // An untyped operand fits the minus of a number and of an interval alike.
    if category == ScalarType::UnknownLiteral && state.dialect.resolves_operators_while_parsing() {
        let message = crate::refusal::prefix_operator(
            pg::AMBIGUOUS_FUNCTION,
            UnaryOperator::Minus,
            crate::refusal::operand_name(&inner, state.context),
        );
        return Ok(Evaluation::refused(None, pg::AMBIGUOUS_FUNCTION, message));
    }
    let numeric_scale = inner.numeric_scale_range().clone();
    if !category.is_number() {
        if category == ScalarType::Float
            && scalar::is_double_precision(ty.as_ref(), state.context)
            && let Values::Listed(listed) = inner.values()
            && let Some(negated) = listed
                .iter()
                .map(|value| {
                    let float = scalar::float8(value, ty.as_ref(), state.context).ok()?;
                    Some(PgValue::Float8(-float))
                })
                .collect::<Option<BTreeSet<PgValue>>>()
        {
            return Ok(Evaluation::reading(
                ty,
                inner.may_be_null(),
                inner.errors(),
                Values::Listed(negated),
            ));
        }
        // A `real` or an unlisted float negates to a value of its type the
        // reading does not fold.
        let negated = if category == ScalarType::Float { ty } else { None };
        return Ok(Evaluation::reading(
            negated,
            inner.may_be_null(),
            inner.errors() | Raises::Any.when(support::sign_may_raise(&inner, state.context)),
            Values::Unlisted(Unlisted::any()),
        ));
    }
    if inner.is_impossible() {
        return Ok(Evaluation::impossible(ty));
    }
    let null = inner.may_be_null();
    // The negation of an integer type's minimum is out of its range.
    let out_of_range = inner.errors() | Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE);
    match inner.values() {
        Values::Listed(listed) => {
            let mut out = BTreeSet::new();
            let mut raises = inner.errors();
            for datum in listed {
                // A numeric type lists only numeric datums.
                if let PgValue::Integer(value) = datum {
                    if let ScalarType::Integer(target) = category
                        && *value == *target.range().start()
                    {
                        raises |= Errors::new(
                            pg::NUMERIC_VALUE_OUT_OF_RANGE,
                            crate::refusal::out_of_range(category),
                        );
                        continue;
                    }
                    // The negation of the `i64` minimum lies in the wider type.
                    let negated = value.checked_neg().map_or_else(
                        || PgValue::Numeric(-PgNumeric::from(*value)),
                        PgValue::Integer,
                    );
                    out.insert(negated);
                }
                if let PgValue::Numeric(numeric) = datum {
                    out.insert(PgValue::Numeric(-numeric.clone()));
                }
            }
            Ok(Evaluation::reading(ty, null, raises, Values::Listed(out)))
        }
        Values::Unlisted(unlisted) => {
            let (low, high) = (neg_bound(&unlisted.numbers.high), neg_bound(&unlisted.numbers.low));
            let mut raises = inner.errors();
            if let ScalarType::Integer(target) = category {
                let min = PgNumeric::from(*target.range().start());
                if unlisted.numbers.contains(&min) {
                    raises = out_of_range;
                }
            }
            let mut narrowed = unlisted.clone();
            narrowed.numbers = Interval { low, high };
            Ok(Evaluation::reading(ty, null, raises, Values::Unlisted(narrowed)))
        }
    }
    .map(|evaluation| evaluation.with_numeric_scale(numeric_scale))
}

#[cfg(test)]
mod tests {
    use crate::{Raises, raises::Errors};
    #[test]
    fn an_enum_domain_does_not_compare_as_its_base_enum() {
        struct Catalog {
            labels: Vec<String>,
        }

        impl crate::Context for Catalog {
            type Reference = String;
            type Type = &'static str;
            type Operator = core::convert::Infallible;
            type Function = core::convert::Infallible;
            type Cast = core::convert::Infallible;
            type OperatorFamily = core::convert::Infallible;
            type Error = core::convert::Infallible;

            fn reference(
                &mut self,
                expression: &Expr,
            ) -> Result<Option<crate::context::Resolved<String, Self::Type>>, Self::Error>
            {
                let Expr::Identifier(identifier) = expression else {
                    return Ok(None);
                };
                let handle = match identifier.value.as_str() {
                    "selected" => "selected_priority",
                    "priority" => "priority",
                    _ => return Ok(None),
                };
                Ok(Some(crate::context::Resolved {
                    reference: identifier.value.clone(),
                    evaluation: Evaluation::known(
                        PgValue::Text("urgent".to_string()),
                        Type::Catalog(handle),
                    ),
                }))
            }

            fn callees(
                &mut self,
                _: &sqlparser::ast::Function,
            ) -> Result<Vec<crate::context::Callee<Self::Type>>, Self::Error> {
                Ok(Vec::new())
            }

            fn enum_labels(&self, handle: &Self::Type) -> Option<&[String]> {
                (*handle == "priority").then_some(self.labels.as_slice())
            }

            fn domain_base(&self, handle: &Self::Type) -> Option<Type<Self::Type>> {
                (*handle == "selected_priority").then_some(Type::Catalog("priority"))
            }
        }

        let mut context =
            Catalog { labels: ["urgent", "routine", "deferred"].map(str::to_string).to_vec() };
        let domain = Evaluation::known(
            PgValue::Text("urgent".to_string()),
            Type::Catalog("selected_priority"),
        );
        let base =
            Evaluation::known(PgValue::Text("urgent".to_string()), Type::Catalog("priority"));
        assert!(super::comparison_category(&domain, &base, &context).is_none());
        assert!(super::comparison_category(&base, &domain, &context).is_none());
        assert!(super::comparison_category(&domain, &domain, &context).is_none());
        for expression in [
            "selected = priority",
            "priority = selected",
            "selected = selected",
            "selected = 'urgent'",
            "'urgent' = selected",
            "unknown_name = priority",
            "unknown_function() = priority",
            "public.priority = priority",
        ] {
            let result = evaluate(
                &parse(expression),
                &PostgreSqlDialect {},
                &mut context,
                &Guarantees::new(),
            )
            .expect("catalog resolution is infallible");
            assert!(result.may_raise(), "{expression}");
            assert_ne!(result.constant(), Some(&PgValue::Boolean(true)), "{expression}");
        }
    }

    use alloc::collections::BTreeSet;
    use core::{cell::Cell, ops::Bound};

    use sql_values::postgres::{BuiltinType, PgNumeric, PgValue};
    use sqlparser::{
        ast::{BinaryOperator, Expr, UnaryOperator, Value, ValueWithSpan},
        dialect::PostgreSqlDialect,
        tokenizer::Span,
    };

    use super::{
        Category, RowKinds, arithmetic_type, interval_contains_zero, pair_analysis,
        standard_comparison,
    };
    use crate::{
        domain::{Evaluation, Interval, Unlisted, Values},
        forward::{evaluate, evaluate_within},
        guarantees::{Guarantees, Subject},
        scalar::{TextRules, Type},
        test_context::{ColumnContext, parse, read, read_default},
    };
    #[test]
    fn uncertain_unknown_literals_keep_comparison_errors() {
        for literal in [
            Evaluation::known(PgValue::Text("7".into()), Type::Builtin(BuiltinType::Unknown))
                .with_raises(Raises::Any),
            Evaluation::new(
                Type::Builtin(BuiltinType::Unknown),
                false,
                Raises::Never,
                Values::Unlisted(Unlisted::any()),
            ),
        ] {
            let context = ColumnContext::new().with_column("literal", literal);
            let result = read_default(context, "literal = 7");
            assert!(result.may_raise());
            assert!(result.may_be_true() && result.may_be_false());
        }
    }

    fn read_guarantees(
        mut context: ColumnContext,
        guarantees: &Guarantees<String>,
        sql: &str,
    ) -> Evaluation {
        evaluate(&parse(sql), &PostgreSqlDialect {}, &mut context, guarantees).expect("resolves")
    }

    fn int4(values: Values) -> Evaluation {
        Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Integer),
            true,
            Raises::Never,
            values,
        )
    }

    fn int4_unlisted() -> Evaluation {
        int4(Values::Unlisted(Unlisted::any()))
    }

    fn numeric_unlisted() -> Evaluation {
        Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Numeric(None)),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
    }

    fn point(value: i64) -> Evaluation {
        Evaluation::<core::convert::Infallible>::known(
            PgValue::Integer(value),
            Type::Builtin(BuiltinType::Integer),
        )
    }

    fn numbers(interval: Interval<PgNumeric>) -> Evaluation {
        Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Numeric(None)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted { numbers: interval, ..Unlisted::any() }),
        )
    }

    fn number_interval(low: i64, high: i64) -> Interval<PgNumeric> {
        Interval {
            low: Bound::Included(PgNumeric::from(low)),
            high: Bound::Included(PgNumeric::from(high)),
        }
    }

    fn bound(low: &str, low_value: i64, high: &str, high_value: i64) -> Interval<PgNumeric> {
        let bound = |mode: &str, value: i64| {
            match mode {
                "i" => Bound::Included(PgNumeric::from(value)),
                "e" => Bound::Excluded(PgNumeric::from(value)),
                _ => Bound::Unbounded,
            }
        };
        Interval { low: bound(low, low_value), high: bound(high, high_value) }
    }

    fn guarantees_for(x: &str, ty: Type, interval: Interval<PgNumeric>) -> Guarantees<String> {
        let mut guarantees = Guarantees::new();
        guarantees.restrict(
            Subject::Reference(x.to_string()),
            Evaluation::<core::convert::Infallible>::new(
                ty,
                false,
                Raises::Never,
                Values::Unlisted(Unlisted { numbers: interval, ..Unlisted::any() }),
            ),
        );
        guarantees
    }

    #[test]
    fn a_comparison_read_outside_names_its_errors_without_a_message() {
        let raises = Raises::Only(sqlstate::pg::NUMERIC_VALUE_OUT_OF_RANGE);
        let read = super::Comparison::new(super::RowKinds::ANY, raises);
        assert_eq!((read.raises(), read.errors.message()), (raises, None));
    }

    #[test]
    fn standard_comparison_of_columns_stays_open() {
        let result = read_default(
            ColumnContext::new()
                .with_column("a", int4_unlisted())
                .with_column("b", int4_unlisted()),
            "a = b",
        );
        assert!(result.may_be_true());
        assert!(result.may_be_false());
        assert!(result.may_be_null());
        assert!(!result.may_raise());
    }

    /// A resolved category computes each pair certainty from the values,
    /// the facts `ANY` and `ALL` read for their outcomes.
    #[test]
    fn a_resolved_comparison_computes_the_pair_certainties() {
        let one = point(1);
        let two = point(2);
        // every non-`NULL` pair satisfies, closing `ALL`'s falsity
        assert!(
            !standard_comparison(
                &one,
                &BinaryOperator::Eq,
                &one,
                Errors::default(),
                &ColumnContext::new()
            )
            .rows
            .may_be_false()
        );
        // no non-`NULL` pair satisfies, closing `ANY`'s truth
        assert!(
            !standard_comparison(
                &one,
                &BinaryOperator::Eq,
                &two,
                Errors::default(),
                &ColumnContext::new()
            )
            .rows
            .may_be_true()
        );
        // some left value satisfies every right value, keeping `ALL`'s
        // `NULL` reading when a `NULL` member is possible
        assert!(
            standard_comparison(
                &one,
                &BinaryOperator::Eq,
                &one,
                Errors::default(),
                &ColumnContext::new()
            )
            .rows
            .all_true
        );
        // some left value satisfies no right value, keeping `ANY`'s
        // `NULL` reading when a `NULL` member is possible
        assert!(
            standard_comparison(
                &one,
                &BinaryOperator::Eq,
                &two,
                Errors::default(),
                &ColumnContext::new()
            )
            .rows
            .all_false
        );
    }

    /// An unresolved category leaves every outcome the pair facts support
    /// open.
    #[test]
    fn an_unresolved_comparison_leaves_every_pair_fact_open() {
        let text = |value: &str| {
            Evaluation::<core::convert::Infallible>::new(
                Type::Builtin(BuiltinType::Text),
                false,
                Raises::Never,
                Values::Listed(BTreeSet::from([PgValue::Text(value.to_string())])),
            )
        };
        let comparison = standard_comparison(
            &text("a"),
            &BinaryOperator::Eq,
            &text("b"),
            Errors::default(),
            &ColumnContext::new(),
        );
        assert_eq!(comparison.rows, RowKinds::ANY);
    }

    #[test]
    fn number_pairs_certainties_follow_the_bounds() {
        // a closed interval below the other admits every pair
        assert_eq!(
            pair_analysis(&point(1), &point(2), &Category::Number, &BinaryOperator::Lt),
            RowKinds { all_true: true, all_false: false, mixed: false },
        );
        // a closed interval above the other admits no pair
        assert_eq!(
            pair_analysis(&point(2), &point(1), &Category::Number, &BinaryOperator::Lt),
            RowKinds { all_true: false, all_false: true, mixed: false },
        );
        // an excluded lower bound decides a strict row certainty, and the
        // unbounded upper bound keeps the opposite one possible
        let below = numbers(bound("e", 1, "_", 0));
        assert_eq!(
            pair_analysis(&below, &point(3), &Category::Number, &BinaryOperator::Lt),
            RowKinds { all_true: true, all_false: true, mixed: false },
        );
        // a value below any right value admits every strict pair
        assert_eq!(
            pair_analysis(
                &numbers(bound("_", 0, "i", 0)),
                &point(3),
                &Category::Number,
                &BinaryOperator::Lt,
            ),
            RowKinds { all_true: true, all_false: false, mixed: false },
        );
        // an unbounded right range admits no strict certainty
        assert_eq!(
            pair_analysis(
                &point(0),
                &numbers(bound("_", 0, "_", 0)),
                &Category::Number,
                &BinaryOperator::Lt,
            ),
            RowKinds { all_true: false, all_false: false, mixed: true },
        );
        // every value is above an excluded upper bound
        assert_eq!(
            pair_analysis(
                &point(5),
                &numbers(number_interval(1, 3)),
                &Category::Number,
                &BinaryOperator::Gt
            ),
            RowKinds { all_true: true, all_false: false, mixed: false },
        );
        // an excluded upper bound decides a strict row certainty
        let above = numbers(bound("e", 1, "e", 10));
        assert_eq!(
            pair_analysis(&above, &point(3), &Category::Number, &BinaryOperator::Gt),
            RowKinds { all_true: true, all_false: true, mixed: false },
        );
    }

    #[test]
    fn unlisted_intervals_admit_pair_certainties() {
        // disjoint unlisted intervals admit no equal pair, and a value
        // below the right range is certainly unequal
        assert_eq!(
            pair_analysis(
                &numbers(number_interval(0, 2)),
                &numbers(number_interval(3, 5)),
                &Category::Number,
                &BinaryOperator::Eq,
            ),
            RowKinds { all_true: false, all_false: true, mixed: false },
        );
        // overlapping unlisted intervals: a value below the right range is
        // certainly unequal
        assert_eq!(
            pair_analysis(
                &numbers(number_interval(0, 2)),
                &numbers(number_interval(1, 3)),
                &Category::Number,
                &BinaryOperator::NotEq,
            ),
            RowKinds { all_true: true, all_false: false, mixed: true },
        );
        // an excluded right bound still admits a certain difference
        assert_eq!(
            pair_analysis(
                &numbers(number_interval(0, 2)),
                &numbers(bound("e", 1, "e", 3)),
                &Category::Number,
                &BinaryOperator::NotEq,
            ),
            RowKinds { all_true: true, all_false: false, mixed: true },
        );
        // an unbounded right range admits no certain difference
        assert_eq!(
            pair_analysis(
                &numbers(number_interval(0, 2)),
                &numbers(bound("_", 0, "_", 0)),
                &Category::Number,
                &BinaryOperator::NotEq,
            ),
            RowKinds { all_true: false, all_false: false, mixed: true },
        );
        // a listed value outside an unlisted range is different from every
        // member of it, so no pair is ever equal
        assert_eq!(
            pair_analysis(
                &point(5),
                &numbers(number_interval(0, 3)),
                &Category::Number,
                &BinaryOperator::NotEq,
            ),
            RowKinds { all_true: true, all_false: false, mixed: false },
        );
        // a single point of an unlisted range matches its value
        assert_eq!(
            pair_analysis(
                &point(2),
                &numbers(number_interval(2, 2)),
                &Category::Number,
                &BinaryOperator::Eq
            ),
            RowKinds { all_true: true, all_false: false, mixed: true },
        );
        // a numeric value equal to an unlisted point
        let numeric_point = Evaluation::<core::convert::Infallible>::known(
            PgValue::Numeric(PgNumeric::from(2)),
            Type::Builtin(BuiltinType::Numeric(None)),
        );
        assert_eq!(
            pair_analysis(
                &numeric_point,
                &numbers(number_interval(2, 2)),
                &Category::Number,
                &BinaryOperator::Eq
            ),
            RowKinds { all_true: true, all_false: false, mixed: true },
        );
    }

    #[test]
    fn an_empty_value_set_meets_nothing_and_booleans_order_by_value() {
        // an empty value set meets no value
        let empty = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Integer),
            false,
            Raises::Any,
            Values::none(),
        );
        assert_eq!(
            pair_analysis(&empty, &point(1), &Category::Number, &BinaryOperator::Eq),
            RowKinds::NONE,
        );
        // `true < true` fails for every row
        let flag = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Boolean),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Boolean(true)])),
        );
        assert_eq!(
            pair_analysis(&flag, &flag, &Category::Boolean, &BinaryOperator::Lt),
            RowKinds { all_true: false, all_false: true, mixed: false },
        );
        // an empty boolean side meets no value either
        let none = Evaluation::<core::convert::Infallible>::impossible(Type::Builtin(
            BuiltinType::Boolean,
        ));
        assert_eq!(
            pair_analysis(&flag, &none, &Category::Boolean, &BinaryOperator::Eq),
            RowKinds::NONE,
        );
    }

    #[test]
    fn boolean_equality_pairs_decide_per_value() {
        let known = |value: bool| {
            Evaluation::<core::convert::Infallible>::known(
                PgValue::Boolean(value),
                Type::Builtin(BuiltinType::Boolean),
            )
        };
        assert_eq!(
            pair_analysis(&known(true), &known(true), &Category::Boolean, &BinaryOperator::Eq),
            RowKinds { all_true: true, all_false: false, mixed: false },
        );
        assert_eq!(
            pair_analysis(&known(true), &known(false), &Category::Boolean, &BinaryOperator::Eq),
            RowKinds { all_true: false, all_false: true, mixed: false },
        );
        let both = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Boolean),
            true,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Boolean(false), PgValue::Boolean(true)])),
        );
        assert_eq!(
            pair_analysis(&both, &known(true), &Category::Boolean, &BinaryOperator::Eq),
            RowKinds { all_true: true, all_false: true, mixed: false },
        );
        assert_eq!(
            pair_analysis(&both, &both, &Category::Boolean, &BinaryOperator::NotEq),
            RowKinds { all_true: false, all_false: false, mixed: true },
        );
    }

    #[test]
    fn and_or_correlate_the_sides() {
        let context = || ColumnContext::new().with_column("x", int4_unlisted());
        let result = read(context(), "x IS NULL OR x IS NOT NULL");
        assert!(result.may_be_true());
        assert!(!result.may_be_false());
        assert!(!result.may_be_null());
        let result = read(context(), "x IS NULL AND x IS NOT NULL");
        assert!(!result.may_be_true());
        assert!(result.may_be_false());
        assert!(!result.may_be_null());
    }

    #[test]
    fn a_depleted_path_budget_stays_sound() {
        let budget = Cell::new(1);
        let expression = parse("x = 1 AND x = 2 AND x = 3");
        let result = evaluate_within(
            &expression,
            &PostgreSqlDialect {},
            &mut ColumnContext::new().with_column("x", int4_unlisted()),
            &Guarantees::new(),
            &budget,
            &mut crate::forward::ReadCache::default(),
        )
        .expect("resolves");
        assert!(!result.may_be_true());
        assert!(result.may_be_false());
        assert!(result.may_be_null());
    }

    fn number_value(token: &str) -> Expr {
        Expr::Value(ValueWithSpan {
            value: Value::Number(token.to_string(), false),
            span: Span::empty(),
        })
    }

    #[test]
    fn an_unmodelled_binary_operator_stays_unknown() {
        let expression = Expr::BinaryOp {
            left: Box::new(number_value("1")),
            op: BinaryOperator::PGOverlap,
            right: Box::new(number_value("2")),
        };
        let result = evaluate(
            &expression,
            &PostgreSqlDialect {},
            &mut ColumnContext::new(),
            &Guarantees::new(),
        )
        .expect("resolves");
        assert_eq!(result.ty(), None);
        assert!(matches!(result.values(), Values::Unlisted(_)));
        assert!(result.may_be_null() && result.may_raise());
    }

    #[test]
    fn not_flips_the_outcomes() {
        let result = read(ColumnContext::new(), "NOT true");
        assert!(result.may_be_false());
        assert!(!result.may_be_true());
        assert!(!result.may_be_null());
        let result = read(ColumnContext::new(), "NOT NULL");
        assert!(result.may_be_null());
        assert!(!result.may_be_true());
        assert!(!result.may_be_false());
        let flag = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Boolean),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let result = read(ColumnContext::new().with_column("flag", flag), "NOT flag");
        assert!(result.may_be_true());
        assert!(result.may_be_false());
        assert!(result.may_be_null());
        let impossible = Evaluation::<core::convert::Infallible>::impossible(Type::Builtin(
            BuiltinType::Boolean,
        ));
        let result = read(ColumnContext::new().with_column("flag", impossible), "NOT flag");
        assert!(result.is_impossible());
    }

    #[test]
    fn unary_plus_keeps_a_number_and_opens_other_types() {
        let result = read(ColumnContext::new(), "+5");
        assert_eq!(result.constant(), Some(&PgValue::Integer(5)));
        let result = read(ColumnContext::new().with_column("x", int4_unlisted()), "+x");
        assert!(matches!(result.values(), Values::Unlisted(_)));
        assert!(!result.may_raise());
        // the standard dialect does not fold the sign
        let result = read_default(ColumnContext::new().with_column("x", int4_unlisted()), "+x");
        assert!(matches!(result.values(), Values::Unlisted(_)));
        // postgres does not know + over a non-number, so it keeps the type
        // and opens the values
        let s = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Text),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let result = read(ColumnContext::new().with_column("s", s), "+s");
        assert_eq!(result.ty(), Some(&Type::Builtin(BuiltinType::Text)));
        assert!(matches!(result.values(), Values::Unlisted(_)));
    }

    #[test]
    fn an_unmodelled_unary_operator_stays_unknown() {
        let expression = Expr::UnaryOp {
            op: UnaryOperator::Hash,
            expr: Box::new(Expr::Value(ValueWithSpan {
                value: Value::Boolean(true),
                span: Span::empty(),
            })),
        };
        let result = evaluate(
            &expression,
            &PostgreSqlDialect {},
            &mut ColumnContext::new(),
            &Guarantees::new(),
        )
        .expect("resolves");
        assert_eq!(result.ty(), None);
        assert!(result.may_be_null() && result.may_raise());
    }

    fn text_unlisted() -> Evaluation {
        Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Text),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
    }

    #[test]
    fn negation_folds_and_bounds() {
        let result = read(ColumnContext::new(), "-5");
        assert_eq!(result.constant(), Some(&PgValue::Integer(-5)));
        // the minimum int4 has no negative
        let min = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Integer),
            true,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Integer(i64::from(i32::MIN)),
                PgValue::Integer(1),
            ])),
        );
        let result = read(ColumnContext::new().with_column("x", min), "-x");
        assert!(result.may_raise());
        assert_eq!(result.constant_value(), Some(&PgValue::Integer(-1)));
        // an unlisted int4 may hold the minimum, so negation may raise and
        // the interval is mirrored
        let result = read(ColumnContext::new().with_column("x", int4_unlisted()), "-x");
        assert!(result.may_raise());
        let Values::Unlisted(unlisted) = result.values() else { panic!("stays unlisted") };
        // the mirrored interval is clamped to the int4 range, which the
        // result type admits
        assert_eq!(unlisted.numbers.low, Bound::Included(PgNumeric::from(-i64::from(i32::MAX))));
        assert_eq!(unlisted.numbers.high, Bound::Included(PgNumeric::from(i64::from(i32::MAX))));
        // a listed numeric negates value by value
        let listed = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Numeric(None)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Numeric(
                PgNumeric::parse("1.5").expect("valid"),
            )])),
        );
        let result = read(ColumnContext::new().with_column("n", listed), "-n");
        assert!(!result.may_raise());
        assert_eq!(
            result.constant_value(),
            Some(&PgValue::Numeric(PgNumeric::parse("-1.5").expect("valid"))),
        );
        // a numeric range away from zero negates cleanly with mirrored
        // excluded bounds
        let guarantees =
            guarantees_for("n", Type::Builtin(BuiltinType::Numeric(None)), bound("e", 0, "e", 5));
        let result = read_guarantees(
            ColumnContext::new().with_column("n", numeric_unlisted()),
            &guarantees,
            "-n",
        );
        assert!(!result.may_raise());
        let Values::Unlisted(unlisted) = result.values() else { panic!("stays unlisted") };
        assert_eq!(unlisted.numbers.low, Bound::Excluded(PgNumeric::from(-5)));
        assert_eq!(unlisted.numbers.high, Bound::Excluded(PgNumeric::from(0_i64)));
        // a wide integer range away from the minimum negates cleanly
        let guarantees =
            guarantees_for("x", Type::Builtin(BuiltinType::Integer), number_interval(1, 100));
        let result = read_guarantees(
            ColumnContext::new().with_column("x", int4_unlisted()),
            &guarantees,
            "-x",
        );
        assert!(!result.may_raise());
        let Values::Unlisted(unlisted) = result.values() else { panic!("stays unlisted") };
        assert_eq!(unlisted.numbers.low, Bound::Included(PgNumeric::from(-100)));
        assert_eq!(unlisted.numbers.high, Bound::Included(PgNumeric::from(-1)));
        // a non-number negates to an unknown type
        let result = read(ColumnContext::new().with_column("s", text_unlisted()), "-s");
        assert_eq!(result.ty(), None);
        assert!(matches!(result.values(), Values::Unlisted(_)));
    }

    #[test]
    fn a_divisor_may_be_zero_only_when_its_interval_admits_it() {
        let result = read(ColumnContext::new().with_column("x", int4_unlisted()), "1 / x");
        assert!(result.may_raise());
        assert!(result.may_be_null());
        let result = read(ColumnContext::new().with_column("n", numeric_unlisted()), "1 / n");
        assert!(result.may_raise());
        // a divisor proven non-zero cannot raise
        let guarantees =
            guarantees_for("n", Type::Builtin(BuiltinType::Numeric(None)), bound("e", 0, "_", 0));
        let result = read_guarantees(
            ColumnContext::new().with_column("n", numeric_unlisted()),
            &guarantees,
            "1 / n",
        );
        assert!(!result.may_raise());
        assert!(!result.may_be_null());
    }

    #[test]
    fn interval_contains_zero_checks_its_bounds() {
        assert!(interval_contains_zero(&bound("_", 0, "_", 0)));
        assert!(interval_contains_zero(&number_interval(-1, 1)));
        assert!(!interval_contains_zero(&bound("e", 0, "_", 0)));
        assert!(!interval_contains_zero(&bound("_", 0, "e", 0)));
        assert!(!interval_contains_zero(&number_interval(1, 2)));
    }

    #[test]
    fn between_keeps_its_bounds_inclusive() {
        let context = || ColumnContext::new().with_column("x", int4_unlisted());
        let result = read(context(), "x BETWEEN 1 AND 3");
        assert!(result.may_be_true());
        assert!(result.may_be_false());
        assert!(result.may_be_null());
        let result = read(ColumnContext::new(), "2 BETWEEN 1 AND 3");
        assert!(result.may_be_true());
        assert!(!result.may_be_false());
        assert!(!result.may_be_null());
        let result = read(ColumnContext::new(), "1 BETWEEN 1 AND 3");
        assert!(result.may_be_true());
        assert!(!result.may_be_false());
        let result = read(ColumnContext::new(), "4 BETWEEN 1 AND 3");
        assert!(result.may_be_false());
        assert!(!result.may_be_true());
        let result = read(ColumnContext::new(), "0 NOT BETWEEN 0 AND 0");
        assert!(result.may_be_false());
        assert!(!result.may_be_true());
        let result = read(ColumnContext::new(), "NULL BETWEEN 1 AND 3");
        assert!(result.may_be_null());
        assert!(!result.may_be_true());
        assert!(!result.may_be_false());
        let result = read(ColumnContext::new(), "1 / 0 BETWEEN 1 AND 3");
        assert!(result.always_raises());
    }

    #[test]
    fn an_always_null_side_of_a_refused_pair_may_raise() {
        let generic = |sql: &str| {
            evaluate(
                &parse(sql),
                &sqlparser::dialect::GenericDialect,
                &mut ColumnContext::new().with_column(
                    "f",
                    Evaluation::<core::convert::Infallible>::new(
                        Type::Builtin(BuiltinType::DoublePrecision),
                        true,
                        Raises::Never,
                        Values::Unlisted(Unlisted::any()),
                    ),
                ),
                &Guarantees::new(),
            )
            .expect("the context resolves")
        };
        assert!(generic("NULL::text = -1").may_raise());
        assert!(!generic("NULL = -1").may_raise());
        assert!(generic("1 = ''").may_raise());
        assert!(generic("'1' = f").may_raise());
    }

    #[test]
    fn concatenation_folds_its_known_sides() {
        let result = read(ColumnContext::new(), "'a' || 'b'");
        assert_eq!(result.constant(), Some(&PgValue::Text("ab".to_string())));
        let result = read(ColumnContext::new().with_column("s", text_unlisted()), "s || 'x'");
        assert!(matches!(result.values(), Values::Unlisted(_)));
        assert!(!result.may_raise());
        assert!(result.may_be_null());
        // two non-text operands have no type to resolve, so the value
        // stays open and the error stays possible
        let result = read(ColumnContext::new(), "1 || 2");
        assert!(result.may_raise());
        assert!(matches!(result.values(), Values::Unlisted(_)));
        let known = Evaluation::<core::convert::Infallible>::known(
            PgValue::Text("he".to_string()),
            Type::Builtin(BuiltinType::Text),
        );
        let result = read(ColumnContext::new().with_column("s", known), "s || 'llo'");
        assert_eq!(result.constant(), Some(&PgValue::Text("hello".to_string())));
        let impossible =
            Evaluation::<core::convert::Infallible>::impossible(Type::Builtin(BuiltinType::Text));
        let result = read(ColumnContext::new().with_column("s", impossible), "'a' || s");
        assert!(result.is_impossible());
    }

    #[test]
    fn arithmetic_resolves_untyped_literals_against_the_number() {
        let result = read(ColumnContext::new(), "'1' + 1");
        assert_eq!(result.constant(), Some(&PgValue::Integer(2)));
        let result = read(ColumnContext::new(), "1 + '1'");
        assert_eq!(result.constant(), Some(&PgValue::Integer(2)));
        // Two untyped literals leave the operator ambiguous.
        assert!(read(ColumnContext::new(), "'1' + '2'").may_raise());
    }

    /// `integer = text` resolves the text literal as an integer, which raises.
    #[test]
    fn a_number_compared_with_a_text_literal_raises() {
        let result = read(ColumnContext::new(), "5 = 'a'");
        assert!(result.may_raise());
        assert!(!result.may_be_true());
        assert!(!result.may_be_false());
        assert!(!result.may_be_null());
    }

    #[test]
    fn arithmetic_type_widens_and_resolves() {
        let int2 = Type::Builtin(BuiltinType::Smallint);
        let int4 = Type::Builtin(BuiltinType::Integer);
        let int8 = Type::Builtin(BuiltinType::Bigint);
        let numeric = Type::Builtin(BuiltinType::Numeric(None));
        let float = Type::Builtin(BuiltinType::DoublePrecision);
        let real = Type::Builtin(BuiltinType::Real);
        let literal = Type::Builtin(BuiltinType::Unknown);
        let context = ColumnContext::new();
        assert_eq!(arithmetic_type(Some(&int2), Some(&int4), &context), Some(int4.clone()));
        assert_eq!(arithmetic_type(Some(&int4), Some(&int8), &context), Some(int8.clone()));
        assert_eq!(arithmetic_type(Some(&int4), Some(&numeric), &context), Some(numeric.clone()));
        assert_eq!(arithmetic_type(Some(&float), Some(&int4), &context), Some(float.clone()));
        for number in [&int2, &int4, &int8, &numeric, &float] {
            assert_eq!(arithmetic_type(Some(&real), Some(number), &context), Some(float.clone()));
            assert_eq!(arithmetic_type(Some(number), Some(&real), &context), Some(float.clone()));
        }
        for operand in [&real, &literal] {
            assert_eq!(arithmetic_type(Some(&real), Some(operand), &context), Some(real.clone()));
            assert_eq!(arithmetic_type(Some(operand), Some(&real), &context), Some(real.clone()));
        }
        assert_eq!(arithmetic_type(Some(&int4), Some(&literal), &context), Some(int4.clone()));
        assert_eq!(arithmetic_type(Some(&literal), Some(&numeric), &context), Some(numeric));
        assert_eq!(
            arithmetic_type(Some(&Type::Builtin(BuiltinType::Text)), Some(&int4), &context),
            None
        );
        let result = read(ColumnContext::new().with_column("s", text_unlisted()), "s + 1");
        // PostgreSQL has no `+` for a text and an integer, so the pair
        // raises.
        assert_eq!(result.ty(), None);
        assert!(result.may_raise());
        let result = read(
            ColumnContext::new().with_column(
                "f",
                Evaluation::<core::convert::Infallible>::new(
                    Type::Builtin(BuiltinType::DoublePrecision),
                    true,
                    Raises::Never,
                    Values::Unlisted(Unlisted::any()),
                ),
            ),
            "f + 1",
        );
        assert_eq!(result.ty(), Some(&Type::Builtin(BuiltinType::DoublePrecision)));
        assert!(matches!(result.values(), Values::Unlisted(_)));
    }

    fn text(rules: TextRules, values: &[&str]) -> Evaluation {
        Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Text),
            false,
            Raises::Never,
            Values::Listed(values.iter().map(|value| PgValue::Text(value.to_string())).collect()),
        )
        .with_collation(rules)
    }

    #[test]
    fn text_pairs_follow_the_collation_and_the_order() {
        // A listed left against an unlisted right admits no pair certainty.
        assert_eq!(
            pair_analysis(
                &text(TextRules::DEFAULT, &["a"]),
                &Evaluation::<core::convert::Infallible>::new(
                    Type::Builtin(BuiltinType::Text),
                    false,
                    Raises::Never,
                    Values::Unlisted(Unlisted::any()),
                ),
                &Category::Text(TextRules::DEFAULT, TextRules::DEFAULT),
                &BinaryOperator::Eq,
            ),
            RowKinds::ANY,
        );
        // An equal pair under the inequality is a certain falsity per row.
        assert_eq!(
            pair_analysis(
                &text(TextRules::DEFAULT, &["a"]),
                &text(TextRules::DEFAULT, &["a"]),
                &Category::Text(TextRules::DEFAULT, TextRules::DEFAULT),
                &BinaryOperator::NotEq,
            ),
            RowKinds { all_true: false, all_false: true, mixed: false },
        );
        // An empty side admits no pair at all.
        let empty = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Text),
            false,
            Raises::Any,
            Values::none(),
        );
        assert_eq!(
            pair_analysis(
                &empty,
                &text(TextRules::DEFAULT, &["a"]),
                &Category::Text(TextRules::DEFAULT, TextRules::DEFAULT),
                &BinaryOperator::Eq,
            ),
            RowKinds::NONE,
        );
    }

    fn instant(value: &str) -> Evaluation {
        Evaluation::<core::convert::Infallible>::known(
            PgValue::Timestamp(
                sql_values::postgres::parse_timestamp(value).expect("a valid timestamp"),
            ),
            Type::Builtin(BuiltinType::Timestamp(None)),
        )
    }

    #[test]
    fn timestamp_pairs_follow_their_operator() {
        let earlier = instant("2026-01-01 00:00:00");
        let later = instant("2026-01-01 01:00:00");
        assert_eq!(
            pair_analysis(
                &instant("2026-01-01 00:00:00"),
                &instant("2026-01-01 00:00:00"),
                &Category::Timestamp,
                &BinaryOperator::NotEq,
            ),
            RowKinds { all_true: false, all_false: true, mixed: false },
        );
        assert_eq!(
            pair_analysis(&earlier, &later, &Category::Timestamp, &BinaryOperator::LtEq),
            RowKinds { all_true: true, all_false: false, mixed: false },
        );
        assert_eq!(
            pair_analysis(
                &instant("2026-01-01 00:00:00"),
                &instant("2026-01-01 00:00:00"),
                &Category::Timestamp,
                &BinaryOperator::GtEq,
            ),
            RowKinds { all_true: true, all_false: false, mixed: false },
        );
        // An operator the timestamps do not support admits no certainty.
        assert_eq!(
            pair_analysis(&earlier, &later, &Category::Timestamp, &BinaryOperator::Spaceship),
            RowKinds::ANY,
        );
        // An empty side admits no pair at all.
        let empty = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Timestamp(None)),
            false,
            Raises::Any,
            Values::none(),
        );
        assert_eq!(
            pair_analysis(&earlier, &empty, &Category::Timestamp, &BinaryOperator::Eq),
            RowKinds::NONE,
        );
    }

    #[test]
    fn an_unmodelled_number_operator_admits_no_certainty() {
        assert_eq!(
            pair_analysis(&point(1), &point(1), &Category::Number, &BinaryOperator::Spaceship),
            RowKinds::ANY,
        );
    }

    #[test]
    fn an_unlisted_range_against_a_listed_value_is_certainly_different() {
        // some member of the range is outside the listed value
        assert_eq!(
            pair_analysis(
                &numbers(number_interval(0, 3)),
                &point(2),
                &Category::Number,
                &BinaryOperator::NotEq
            ),
            RowKinds { all_true: true, all_false: true, mixed: false },
        );
        // a single-valued range disjoint from the value differs on every
        // pair, and admits the row certainty through its point
        assert_eq!(
            pair_analysis(
                &numbers(number_interval(2, 2)),
                &point(3),
                &Category::Number,
                &BinaryOperator::NotEq
            ),
            RowKinds { all_true: true, all_false: false, mixed: false },
        );
        // a single-valued range holding the value is certainly equal
        assert_eq!(
            pair_analysis(
                &numbers(number_interval(2, 2)),
                &point(2),
                &Category::Number,
                &BinaryOperator::NotEq
            ),
            RowKinds { all_true: false, all_false: true, mixed: true },
        );
    }

    #[test]
    fn an_impossible_side_nulls_the_arithmetic_and_the_negation() {
        let impossible = Evaluation::<core::convert::Infallible>::impossible(Type::Builtin(
            BuiltinType::Integer,
        ));
        let context = || ColumnContext::new().with_column("x", impossible.clone());
        let result = read(context(), "1 + x");
        assert!(result.is_impossible());
        let result = read(context(), "-x");
        assert!(result.is_impossible());
    }

    #[test]
    fn negation_of_an_unbounded_numeric_stays_unbounded() {
        let result = read(ColumnContext::new().with_column("n", numeric_unlisted()), "-n");
        assert!(!result.may_raise());
        let Values::Unlisted(unlisted) = result.values() else { panic!("stays unlisted") };
        assert_eq!(unlisted.numbers.low, Bound::Unbounded);
        assert_eq!(unlisted.numbers.high, Bound::Unbounded);
        // an excluded integer bound stays excluded when mirrored
        let guarantees =
            guarantees_for("x", Type::Builtin(BuiltinType::Integer), bound("e", 0, "i", 100));
        let result = read_guarantees(
            ColumnContext::new().with_column("x", int4_unlisted()),
            &guarantees,
            "-x",
        );
        assert!(!result.may_raise());
        let Values::Unlisted(unlisted) = result.values() else { panic!("stays unlisted") };
        assert_eq!(unlisted.numbers.low, Bound::Included(PgNumeric::from(-100)));
        assert_eq!(unlisted.numbers.high, Bound::Excluded(PgNumeric::from(0_i64)));
    }

    #[test]
    fn a_date_column_compared_with_a_timestamp_resolves() {
        let date = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Date),
            true,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Date(
                sql_values::postgres::parse_date("2026-01-01").expect("valid"),
            )])),
        );
        let result = read(
            ColumnContext::new().with_column("d", date),
            "d = TIMESTAMP '2026-01-01 00:00:00'",
        );
        assert!(result.may_be_true());
        assert!(!result.may_be_false());
        let ts = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Timestamp(None)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Timestamp(
                sql_values::postgres::parse_timestamp("2026-01-01 01:00:00").expect("valid"),
            )])),
        );
        let result = read(ColumnContext::new().with_column("t", ts), "t = DATE '2026-01-01'");
        assert!(!result.may_be_true());
        assert!(result.may_be_false());
    }

    /// An unknown literal whose reading a setting decides stays open.
    #[test]
    fn an_unknown_literal_a_setting_decides_stays_open() {
        let literal = Evaluation::<core::convert::Infallible>::known(
            PgValue::Text("13/01/2026".to_string()),
            Type::Builtin(BuiltinType::Unknown),
        );
        let resolved = super::reinterpret_unknown(
            literal,
            Some(&Type::Builtin(BuiltinType::Date)),
            &ColumnContext::new(),
        );
        assert!(matches!(resolved.values(), Values::Unlisted(_)));
        assert!(resolved.may_raise());
    }

    /// A minus over a number literal folds into the constant before it is
    /// typed, as PostgreSQL's `make_const` types `-2147483648` as `integer`.
    #[test]
    fn a_negated_number_literal_is_typed_with_its_sign() {
        let int4 = Type::Builtin(BuiltinType::Integer);
        let int8 = Type::Builtin(BuiltinType::Bigint);
        let minimum = read(ColumnContext::new(), "-2147483648");
        assert_eq!(minimum.ty(), Some(&int4));
        assert_eq!(minimum.constant(), Some(&PgValue::Integer(-2_147_483_648)));
        assert_eq!(read(ColumnContext::new(), "-2147483648 + 1").ty(), Some(&int4));
        // A double minus lifts the constant back past `integer`.
        let lifted = read(ColumnContext::new(), "- -2147483648");
        assert_eq!(lifted.ty(), Some(&int8));
        assert!(!lifted.may_raise());
        assert_eq!(
            read(ColumnContext::new(), "-(1.5)").ty(),
            Some(&Type::Builtin(BuiltinType::Numeric(None)))
        );
    }

    /// One untyped literal the target cannot read raises on its own rows,
    /// while the others keep the values they fold to.
    #[test]
    fn a_raising_literal_keeps_the_values_the_others_fold_to() {
        let literals = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::Unknown),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Text("5".to_string()),
                PgValue::Text("oops".to_string()),
            ])),
        );
        let resolved = super::reinterpret_unknown(
            literals,
            Some(&Type::Builtin(BuiltinType::Integer)),
            &ColumnContext::new(),
        );
        assert!(resolved.may_raise());
        assert_eq!(resolved.values(), &Values::Listed(BTreeSet::from([PgValue::Integer(5)])));
    }

    /// A negation past `i64` keeps the value the wider type holds.
    #[test]
    fn a_negation_past_i64_keeps_the_wider_value() {
        let evaluation =
            read(ColumnContext::new(), "-(CASE WHEN true THEN -9223372036854775808 ELSE 1.5 END)");
        assert!(
            evaluation.may_be(&PgValue::Numeric(
                PgNumeric::parse("9223372036854775808").expect("a number")
            ))
        );
    }

    /// An untyped literal may raise against a type its text does not read as,
    /// and an always-`NULL` side keeps the refusal of its type.
    #[test]
    fn an_untyped_or_null_side_keeps_the_refusal() {
        let float = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::DoublePrecision),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let read = |sql: &str| read(ColumnContext::new().with_column("f", float.clone()), sql);
        assert!(read("'' BETWEEN 1 AND 10").may_raise());
        assert!(read("'' = ANY (ARRAY[-1])").may_raise());
        assert!(!read("'1' = 1").may_raise());
        assert!(read("1 = ''").may_raise());
        assert!(!read("'1' = f").may_raise());
        assert!(read("'a' = f").may_raise());
        assert!(read("NULL::text = -1").may_raise());
        assert!(!read("NULL = -1").may_raise());
    }

    /// Operands whose operator an engine may not resolve read the raise.
    #[test]
    fn an_unresolved_operator_may_raise() {
        let read = |sql: &str| read(ColumnContext::new(), sql);
        assert!(read("-(NULL)").may_raise());
        let float = Evaluation::<core::convert::Infallible>::new(
            Type::Builtin(BuiltinType::DoublePrecision),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let negated = super::super::evaluate(
            &parse("-f"),
            &sqlparser::dialect::GenericDialect,
            &mut ColumnContext::new().with_column("f", float),
            &Guarantees::new(),
        )
        .expect("the context resolves");
        assert_eq!(negated.ty(), Some(&Type::Builtin(BuiltinType::DoublePrecision)));
        assert!(read("1 || NULL::int").may_raise());
        assert!(!read("NULL || 'a'").may_raise());
    }

    /// An untyped literal reads as the `boolean` its input gives, and another
    /// type as any `boolean` an engine may coerce it to, which PostgreSQL
    /// refuses.
    #[test]
    fn a_condition_reads_its_operand_as_boolean() {
        let read = |sql: &str| read(ColumnContext::new(), sql);
        assert!(read("'1' AND '1'").may_be_true());
        assert!(read("'1' AND NULL").may_be_null());
        assert!(read("NOT 't'").may_be_false());
        assert!(!read("'t' OR false").may_raise());
        assert!(read("'a' AND true").may_raise());
        let integer = crate::test_context::read_default(ColumnContext::new(), "1 AND true");
        assert!(integer.may_raise() && integer.may_be_true());
        assert_eq!(
            read("1 AND true").parse_refusal(),
            Some(Raises::Only(sqlstate::pg::DATATYPE_MISMATCH))
        );
    }

    /// A term that decides an `AND` or an `OR` may be read before a raising
    /// term, which the engine then never reads.
    #[test]
    fn a_deciding_term_may_skip_a_raising_term() {
        let read = |sql: &str| read(ColumnContext::new(), sql);
        let and = read("false AND (1 / 0 = 1)");
        assert!(and.may_be_false() && !and.may_be_true());
        let or = read("(1 / 0 = 1) OR true");
        assert!(or.may_be_true() && !or.may_be_false());
        assert!(read("true AND (1 / 0 = 1)").always_raises());
    }

    /// An operand an engine refuses under a boolean, a sign or a comparison
    /// reads the raise.
    #[test]
    fn a_refused_operand_type_reads_the_raise() {
        let column = |ty: Type| {
            Evaluation::<core::convert::Infallible>::new(
                ty,
                true,
                Raises::Never,
                Values::Unlisted(Unlisted::any()),
            )
        };
        let context = || {
            ColumnContext::new()
                .with_column("t", column(Type::Builtin(BuiltinType::Text)))
                .with_column("d", column(Type::Builtin(BuiltinType::Date)))
        };
        for sql in
            ["1 AND true", "'a' AND true", "NOT 1", "+t", "-t", "-'abc'", "d IN (1)", "1 = true"]
        {
            assert!(read(context(), sql).may_raise(), "{sql}");
        }
    }
}
