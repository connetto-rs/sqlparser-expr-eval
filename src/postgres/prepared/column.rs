//! A prepared comparison or membership applied to a column of values at
//! once.

use core::{borrow::Borrow, cmp::Ordering};

use sql_values::postgres::{PgColumnRef, PgFloat4, PgFloat8, PgValueRef};

use super::{
    ComparisonOperator, Differing, Holds, PreparedComparison, PreparedMembership, Quantifier, Rule,
    Truth, blankless, float8, text,
};

impl PreparedComparison {
    /// Writes into `out` what [`apply`](Self::apply) answers for each value
    /// of `column` against `constant`, `None` standing for a `NULL`
    /// constant. A value is `NULL` where `nulls` holds `true`, its payload
    /// read as nothing.
    ///
    /// # Panics
    ///
    /// When `out` or `nulls` holds another number of positions than
    /// `column`.
    pub fn apply_column(
        &self,
        column: &PgColumnRef<'_>,
        nulls: Option<&[bool]>,
        constant: Option<&PgValueRef<'_>>,
        out: &mut [Truth],
    ) {
        assert_eq!(out.len(), column.len(), "one truth per value of the column");
        let Some(constant) = constant else {
            out.fill(self.one_null());
            if let Some(nulls) = nulls {
                blend(out, nulls, self.both_null());
            }
            return;
        };
        self.against(column, constant, out, assign);
        if let Some(nulls) = nulls {
            blend(out, nulls, self.one_null());
        }
    }

    /// Writes into `out` what [`apply`](Self::apply) answers for each value
    /// of `left` against the value of `right` at the same position. A value
    /// is `NULL` where its side's mask holds `true`, its payload read as
    /// nothing.
    ///
    /// # Panics
    ///
    /// When `out`, `right` or a mask holds another number of positions than
    /// `left`.
    pub fn apply_columns(
        &self,
        left: &PgColumnRef<'_>,
        left_nulls: Option<&[bool]>,
        right: &PgColumnRef<'_>,
        right_nulls: Option<&[bool]>,
        out: &mut [Truth],
    ) {
        assert_eq!(out.len(), left.len(), "one truth per value of the left column");
        assert_eq!(right.len(), left.len(), "columns of one length");
        self.between(left, right, out);
        let (one, both) = (self.one_null(), self.both_null());
        match (left_nulls, right_nulls) {
            (None, None) => {}
            (Some(nulls), None) | (None, Some(nulls)) => blend(out, nulls, one),
            (Some(left), Some(right)) => {
                assert_eq!(left.len(), out.len(), "one mark per value of the left column");
                assert_eq!(right.len(), out.len(), "one mark per value of the right column");
                for ((truth, left), right) in out.iter_mut().zip(left).zip(right) {
                    *truth = match (*left, *right) {
                        (true, true) => both,
                        (true, false) | (false, true) => one,
                        (false, false) => *truth,
                    };
                }
            }
        }
    }

    /// Passes `sink` the answer for each value of `column` against
    /// `constant`, every value read as non-`NULL`, with the truth at its
    /// position. A rule and a column variant that compare by one payload
    /// type run one loop over the payloads, the operator picked once.
    fn against(
        &self,
        column: &PgColumnRef<'_>,
        constant: &PgValueRef<'_>,
        out: &mut [Truth],
        sink: impl Fn(&mut Truth, Truth),
    ) {
        let (holds, primitive) = (self.holds, Primitive::of(self.operator));
        match (&self.rule, column, constant) {
            (Rule::Values, PgColumnRef::Boolean(values), PgValueRef::Boolean(constant)) => {
                ordered(primitive, values.iter(), constant, out, sink);
            }
            (Rule::Values, PgColumnRef::Integer(values), PgValueRef::Integer(constant)) => {
                ordered(primitive, values.iter(), constant, out, sink);
            }
            (Rule::Values, PgColumnRef::Numeric(values), PgValueRef::Numeric(constant)) => {
                ordered(primitive, values.iter(), *constant, out, sink);
            }
            (Rule::Values, PgColumnRef::Date(values), PgValueRef::Date(constant)) => {
                ordered(primitive, values.iter(), constant, out, sink);
            }
            (Rule::Values, PgColumnRef::Timestamp(values), PgValueRef::Timestamp(constant)) => {
                ordered(primitive, values.iter(), constant, out, sink);
            }
            (Rule::Values, PgColumnRef::TimestampTz(values), PgValueRef::TimestampTz(constant)) => {
                ordered(primitive, values.iter(), constant, out, sink);
            }
            (Rule::Values, PgColumnRef::Time(values), PgValueRef::Time(constant)) => {
                ordered(primitive, values.iter(), constant, out, sink);
            }
            (Rule::Values, PgColumnRef::TimeTz(values), PgValueRef::TimeTz(constant)) => {
                ordered(primitive, values.iter(), constant, out, sink);
            }
            (Rule::Values, PgColumnRef::Interval(values), PgValueRef::Interval(constant)) => {
                ordered(primitive, values.iter(), constant, out, sink);
            }
            (Rule::Values, PgColumnRef::Uuid(values), PgValueRef::Uuid(constant)) => {
                ordered(primitive, values.iter(), constant, out, sink);
            }
            (Rule::Values, PgColumnRef::Bytea(values), PgValueRef::Bytea(constant)) => {
                ordered(primitive, values.iter(), *constant, out, sink);
            }
            (Rule::Values, PgColumnRef::Array(values), PgValueRef::Array(constant)) => {
                ordered(primitive, values.iter(), *constant, out, sink);
            }
            (Rule::Values, PgColumnRef::Jsonb(values), PgValueRef::Jsonb(constant)) => {
                ordered(primitive, values.iter(), *constant, out, sink);
            }
            (Rule::Text(differing), PgColumnRef::Text(values), constant) => {
                if let Some(constant) = text(constant) {
                    texts(holds, primitive, *differing, values.iter(), constant, out, sink);
                } else {
                    every(out, Truth::Undecided, sink);
                }
            }
            (Rule::Text(differing), PgColumnRef::Bpchar(values), constant) => {
                if let Some(constant) = text(constant) {
                    let values = values.iter().map(blankless);
                    texts(holds, primitive, *differing, values, constant, out, sink);
                } else {
                    every(out, Truth::Undecided, sink);
                }
            }
            (
                Rule::Bpchar(differing),
                PgColumnRef::Text(values) | PgColumnRef::Bpchar(values),
                constant,
            ) => {
                if let Some(constant) = text(constant) {
                    let values = values.iter().map(blankless);
                    texts(holds, primitive, *differing, values, blankless(constant), out, sink);
                } else {
                    every(out, Truth::Undecided, sink);
                }
            }
            (Rule::Float8, PgColumnRef::Float8(values), constant) => {
                if let Ok(Some(constant)) = float8(constant) {
                    ordered(primitive, values.iter(), &constant, out, sink);
                } else {
                    self.each_against(column, constant, out, sink);
                }
            }
            (Rule::Float8, PgColumnRef::Float4(values), constant) => {
                if let Ok(Some(constant)) = float8(constant) {
                    let values = values.iter().map(|value| PgFloat8::from(*value));
                    ordered(primitive, values, &constant, out, sink);
                } else {
                    self.each_against(column, constant, out, sink);
                }
            }
            (Rule::Float8, PgColumnRef::Integer(values), constant) => {
                if let Ok(Some(constant)) = float8(constant) {
                    let values = values.iter().map(|value| PgFloat8::from_integer(*value));
                    ordered(primitive, values, &constant, out, sink);
                } else {
                    self.each_against(column, constant, out, sink);
                }
            }
            (Rule::Raises(error), ..) => every(out, Truth::Raises(*error), sink),
            (Rule::Undecided, ..) => every(out, Truth::Undecided, sink),
            _ => self.each_against(column, constant, out, sink),
        }
    }

    /// Writes the answer for each pair of values at one position, every
    /// value read as non-`NULL`.
    fn between(&self, left: &PgColumnRef<'_>, right: &PgColumnRef<'_>, out: &mut [Truth]) {
        let (holds, primitive) = (self.holds, Primitive::of(self.operator));
        match (&self.rule, left, right) {
            (Rule::Values, PgColumnRef::Boolean(left), PgColumnRef::Boolean(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Values, PgColumnRef::Integer(left), PgColumnRef::Integer(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Values, PgColumnRef::Numeric(left), PgColumnRef::Numeric(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Values, PgColumnRef::Date(left), PgColumnRef::Date(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Values, PgColumnRef::Timestamp(left), PgColumnRef::Timestamp(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Values, PgColumnRef::TimestampTz(left), PgColumnRef::TimestampTz(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Values, PgColumnRef::Time(left), PgColumnRef::Time(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Values, PgColumnRef::TimeTz(left), PgColumnRef::TimeTz(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Values, PgColumnRef::Interval(left), PgColumnRef::Interval(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Values, PgColumnRef::Uuid(left), PgColumnRef::Uuid(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Float8, PgColumnRef::Float4(left), PgColumnRef::Float4(right)) => {
                let widened = |value: &PgFloat4| PgFloat8::from(*value);
                paired(primitive, left.iter().map(widened), right.iter().map(widened), out);
            }
            (Rule::Float8, PgColumnRef::Float8(left), PgColumnRef::Float8(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Values, PgColumnRef::Bytea(left), PgColumnRef::Bytea(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Values, PgColumnRef::Array(left), PgColumnRef::Array(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Values, PgColumnRef::Jsonb(left), PgColumnRef::Jsonb(right)) => {
                paired(primitive, left.iter(), right.iter(), out);
            }
            (Rule::Text(differing), PgColumnRef::Text(left), PgColumnRef::Text(right)) => {
                text_pairs(holds, primitive, *differing, left.iter(), right.iter(), out);
            }
            (
                Rule::Bpchar(differing),
                PgColumnRef::Text(left) | PgColumnRef::Bpchar(left),
                PgColumnRef::Text(right) | PgColumnRef::Bpchar(right),
            ) => {
                let (left, right) = (left.iter().map(blankless), right.iter().map(blankless));
                text_pairs(holds, primitive, *differing, left, right, out);
            }
            (Rule::Raises(error), ..) => out.fill(Truth::Raises(*error)),
            (Rule::Undecided, ..) => out.fill(Truth::Undecided),
            _ => {
                for (truth, (left, right)) in out.iter_mut().zip(left.iter().zip(right.iter())) {
                    *truth = self.pair(&left, &right);
                }
            }
        }
    }

    /// Passes `sink` [`pair`](Self::pair) for each value of `column` in
    /// turn, for the rules and variants no typed loop covers.
    fn each_against(
        &self,
        column: &PgColumnRef<'_>,
        constant: &PgValueRef<'_>,
        out: &mut [Truth],
        sink: impl Fn(&mut Truth, Truth),
    ) {
        for (truth, value) in out.iter_mut().zip(column.iter()) {
            sink(truth, self.pair(&value, constant));
        }
    }
}

impl PreparedMembership {
    /// Writes into `out` what [`apply`](Self::apply) answers for each value
    /// of `column`. A value is `NULL` where `nulls` holds `true`, its payload
    /// read as nothing.
    ///
    /// # Panics
    ///
    /// When `out` or `nulls` holds another number of positions than
    /// `column`.
    pub fn apply_column(
        &self,
        column: &PgColumnRef<'_>,
        nulls: Option<&[bool]>,
        out: &mut [Truth],
    ) {
        assert_eq!(out.len(), column.len(), "one truth per value of the column");
        let settles = match self.quantifier {
            Quantifier::Any => Truth::True,
            Quantifier::All => Truth::False,
        };
        let unsettled = settles.negated();
        out.fill(unsettled);
        // Each element answers every value still unsettled, so a value keeps
        // the first answer that settles it, an undecided answer or an error,
        // as `apply` stops at it.
        let merge = move |current: &mut Truth, answer: Truth| {
            if *current == unsettled || *current == Truth::Null {
                *current = match answer {
                    Truth::True | Truth::False if answer != settles => *current,
                    answer => answer,
                };
            }
        };
        for element in &self.elements {
            match element {
                Some(element) => {
                    self.comparison.against(column, &PgValueRef::from(element), out, merge);
                }
                None => every(out, self.comparison.one_null(), merge),
            }
        }
        if let Some(nulls) = nulls {
            blend(out, nulls, self.apply(None));
        }
    }
}

/// The sink that writes each answer over the truth at its position.
#[inline]
fn assign(current: &mut Truth, answer: Truth) {
    *current = answer;
}

/// Overwrites the truth at each position `nulls` marks with `truth`.
#[inline]
fn blend(out: &mut [Truth], nulls: &[bool], truth: Truth) {
    assert_eq!(nulls.len(), out.len(), "one mark per value of the column");
    for (current, null) in out.iter_mut().zip(nulls) {
        *current = if *null { truth } else { *current };
    }
}

/// Passes `sink` one answer for every position.
#[inline]
fn every(out: &mut [Truth], answer: Truth, sink: impl Fn(&mut Truth, Truth)) {
    for truth in out {
        sink(truth, answer);
    }
}

/// Passes `sink` `True` where `holds` accepts the row and `False`
/// elsewhere.
#[inline]
fn fill<R>(
    rows: impl Iterator<Item = R>,
    out: &mut [Truth],
    holds: impl Fn(R) -> bool,
    sink: impl Fn(&mut Truth, Truth),
) {
    for (truth, row) in out.iter_mut().zip(rows) {
        sink(truth, if holds(row) { Truth::True } else { Truth::False });
    }
}

/// The comparison of two non-`NULL` values an operator makes, `IS [NOT]
/// DISTINCT FROM` comparing as `<>` and `=` do.
#[derive(Debug, Clone, Copy)]
enum Primitive {
    Eq,
    NotEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
}

impl Primitive {
    const fn of(operator: ComparisonOperator) -> Self {
        match operator {
            ComparisonOperator::Eq | ComparisonOperator::IsNotDistinctFrom => Self::Eq,
            ComparisonOperator::NotEq | ComparisonOperator::IsDistinctFrom => Self::NotEq,
            ComparisonOperator::Lt => Self::Lt,
            ComparisonOperator::LtEq => Self::LtEq,
            ComparisonOperator::Gt => Self::Gt,
            ComparisonOperator::GtEq => Self::GtEq,
        }
    }
}

/// Passes `sink` whether each row stands to `constant` as `primitive`
/// requires, the operator picked once so each loop compares with one
/// primitive.
#[inline]
fn ordered<R: Borrow<T>, T: Ord + ?Sized>(
    primitive: Primitive,
    rows: impl Iterator<Item = R>,
    constant: &T,
    out: &mut [Truth],
    sink: impl Fn(&mut Truth, Truth),
) {
    match primitive {
        Primitive::Eq => fill(rows, out, |row| row.borrow() == constant, sink),
        Primitive::NotEq => fill(rows, out, |row| row.borrow() != constant, sink),
        Primitive::Lt => fill(rows, out, |row| row.borrow() < constant, sink),
        Primitive::LtEq => fill(rows, out, |row| row.borrow() <= constant, sink),
        Primitive::Gt => fill(rows, out, |row| row.borrow() > constant, sink),
        Primitive::GtEq => fill(rows, out, |row| row.borrow() >= constant, sink),
    }
}

/// Writes whether each left row stands to the right row at its position as
/// `primitive` requires.
#[inline]
fn paired<R: Ord>(
    primitive: Primitive,
    left: impl Iterator<Item = R>,
    right: impl Iterator<Item = R>,
    out: &mut [Truth],
) {
    let rows = left.zip(right);
    match primitive {
        Primitive::Eq => fill(rows, out, |(left, right)| left == right, assign),
        Primitive::NotEq => fill(rows, out, |(left, right)| left != right, assign),
        Primitive::Lt => fill(rows, out, |(left, right)| left < right, assign),
        Primitive::LtEq => fill(rows, out, |(left, right)| left <= right, assign),
        Primitive::Gt => fill(rows, out, |(left, right)| left > right, assign),
        Primitive::GtEq => fill(rows, out, |(left, right)| left >= right, assign),
    }
}

/// Passes `sink` the answer for each text row against `constant` under
/// `differing`, as [`pair`](PreparedComparison::pair) decides two texts.
#[inline]
fn texts<R: Borrow<str>>(
    holds: Holds,
    primitive: Primitive,
    differing: Differing,
    rows: impl Iterator<Item = R>,
    constant: &str,
    out: &mut [Truth],
    sink: impl Fn(&mut Truth, Truth),
) {
    let (same, differ) = match differing {
        Differing::Bytes => return ordered(primitive, rows, constant, out, sink),
        Differing::Unequal => (holds.truth(Ordering::Equal), holds.truth(Ordering::Less)),
        Differing::Open => (holds.truth(Ordering::Equal), Truth::Undecided),
    };
    for (truth, row) in out.iter_mut().zip(rows) {
        sink(truth, if row.borrow() == constant { same } else { differ });
    }
}

/// Writes the answer for each pair of text rows at one position under
/// `differing`.
#[inline]
fn text_pairs<'a>(
    holds: Holds,
    primitive: Primitive,
    differing: Differing,
    left: impl Iterator<Item = &'a str>,
    right: impl Iterator<Item = &'a str>,
    out: &mut [Truth],
) {
    let (same, differ) = match differing {
        Differing::Bytes => return paired(primitive, left, right, out),
        Differing::Unequal => (holds.truth(Ordering::Equal), holds.truth(Ordering::Less)),
        Differing::Open => (holds.truth(Ordering::Equal), Truth::Undecided),
    };
    for (truth, (left, right)) in out.iter_mut().zip(left.zip(right)) {
        *truth = if left == right { same } else { differ };
    }
}
