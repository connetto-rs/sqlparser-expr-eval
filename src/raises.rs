//! The errors an expression may raise, told apart by SQLSTATE.

use alloc::{
    string::{String, ToString},
    sync::Arc,
};
use core::{
    fmt::Display,
    ops::{BitOr, BitOrAssign},
};

use sqlstate::{SqlState, pg};

/// The errors an expression may raise over every row it may see, by the
/// SQLSTATE PostgreSQL 18 reports them with.
///
/// ```
/// use sqlparser_expr_eval::Raises;
/// use sqlstate::pg;
///
/// let division = Raises::Only(pg::DIVISION_BY_ZERO);
/// assert_eq!(division | Raises::Never, division);
/// assert_eq!(division | Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE), Raises::Any);
/// assert_eq!(division.sqlstate(), Some(pg::DIVISION_BY_ZERO));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Raises {
    /// It never raises.
    #[default]
    Never,
    /// Every error it may raise is reported with this SQLSTATE.
    Only(SqlState),
    /// It may raise errors of more than one SQLSTATE, or of one not known.
    Any,
}

impl Raises {
    /// An error reported with `sqlstate`, or with an unknown SQLSTATE for
    /// `None`.
    #[must_use]
    pub const fn of(sqlstate: Option<SqlState>) -> Self {
        match sqlstate {
            Some(sqlstate) => Self::Only(sqlstate),
            None => Self::Any,
        }
    }

    /// Whether it may raise an error.
    #[must_use]
    pub const fn may_raise(self) -> bool {
        !matches!(self, Self::Never)
    }

    /// The SQLSTATE every error it may raise is reported with.
    #[must_use]
    pub const fn sqlstate(self) -> Option<SqlState> {
        match self {
            Self::Only(sqlstate) => Some(sqlstate),
            Self::Never | Self::Any => None,
        }
    }

    /// The errors both may raise. Two SQLSTATEs that differ leave an error
    /// of neither known.
    #[must_use]
    pub fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Never, _) | (_, Self::Never) => Self::Never,
            (Self::Any, known) | (known, Self::Any) => known,
            (Self::Only(left), Self::Only(right)) if left == right => self,
            (Self::Only(_), Self::Only(_)) => Self::Any,
        }
    }

    /// The errors it may raise where `raises` holds.
    #[must_use]
    pub const fn when(self, raises: bool) -> Self {
        if raises { self } else { Self::Never }
    }
}

/// The errors either may raise.
impl BitOr for Raises {
    type Output = Self;

    fn bitor(self, other: Self) -> Self {
        match (self, other) {
            (Self::Never, either) | (either, Self::Never) => either,
            (Self::Only(left), Self::Only(right)) if left == right => self,
            _ => Self::Any,
        }
    }
}

/// The errors any of them may raise.
impl FromIterator<Self> for Raises {
    fn from_iter<I: IntoIterator<Item = Self>>(iter: I) -> Self {
        iter.into_iter().fold(Self::Never, |joined, raises| joined | raises)
    }
}

impl BitOrAssign for Raises {
    fn bitor_assign(&mut self, other: Self) {
        *self = *self | other;
    }
}

/// The errors an expression may raise, with the primary message PostgreSQL 18
/// reports every one of them with where it is known.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(crate) struct Errors {
    raises: Raises,
    message: Option<Arc<str>>,
}

impl Errors {
    /// An error reported with `sqlstate`, and with `message` where it is
    /// known.
    pub(crate) fn new(sqlstate: SqlState, message: Option<String>) -> Self {
        Self { raises: Raises::Only(sqlstate), message: message.map(Arc::from) }
    }

    /// The error PostgreSQL reports with `sqlstate` and words as `message`.
    pub(crate) fn worded(sqlstate: SqlState, message: impl Display) -> Self {
        Self::new(sqlstate, Some(message.to_string()))
    }

    /// The errors by SQLSTATE alone.
    pub(crate) const fn raises(&self) -> Raises {
        self.raises
    }

    /// The message of every error it may raise.
    pub(crate) fn message(&self) -> Option<&str> {
        self.message.as_deref()
    }

    /// Whether it may raise an error.
    pub(crate) const fn may_raise(&self) -> bool {
        self.raises.may_raise()
    }

    /// [`Raises::meet`], keeping the one message known of the errors.
    #[must_use]
    pub(crate) fn meet(self, other: Self) -> Self {
        let raises = self.raises.meet(other.raises);
        let message = match (self.message, other.message) {
            (Some(left), Some(right)) => (left == right).then_some(left),
            (left, right) => left.or(right),
        };
        Self { raises, message: message.filter(|_| raises.sqlstate().is_some()) }
    }

    /// The errors it may raise where `raises` holds.
    #[must_use]
    pub(crate) fn when(self, raises: bool) -> Self {
        if raises { self } else { Self::default() }
    }
}

impl From<Raises> for Errors {
    fn from(raises: Raises) -> Self {
        Self { raises, message: None }
    }
}

/// The errors either may raise, under the message both share.
impl<E: Into<Errors>> BitOr<E> for Errors {
    type Output = Self;

    fn bitor(self, other: E) -> Self {
        let other = other.into();
        if !self.may_raise() {
            return other;
        }
        if !other.may_raise() || self == other {
            return self;
        }
        Self::from(self.raises | other.raises)
    }
}

impl<E: Into<Errors>> BitOrAssign<E> for Errors {
    fn bitor_assign(&mut self, other: E) {
        *self = core::mem::take(self) | other;
    }
}

/// The errors any of them may raise.
impl FromIterator<Self> for Errors {
    fn from_iter<I: IntoIterator<Item = Self>>(iter: I) -> Self {
        iter.into_iter().fold(Self::default(), |joined, errors| joined | errors)
    }
}

/// What PostgreSQL may raise while it parses an expression or a query, before
/// the planner folds any of it or a row runs, so that no fold skips it.
///
/// The default raises nothing.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Parsing {
    /// The errors it may raise.
    pub(crate) errors: Errors,
    /// Whether it raises one of them whatever the rows.
    pub(crate) refused: bool,
    /// Whether PostgreSQL may refuse something the reading does not model,
    /// so that no later refusal is known to be the one it reports.
    pub(crate) unmodelled: bool,
}

impl Parsing {
    /// Parsing that may raise `errors`.
    pub(crate) fn may(errors: impl Into<Errors>) -> Self {
        Self { errors: errors.into(), ..Self::default() }
    }

    /// Parsing the reading does not model, which PostgreSQL may refuse.
    #[must_use]
    pub fn unmodelled() -> Self {
        Self { unmodelled: true, ..Self::default() }
    }

    /// Parsing that always raises one of `errors`.
    pub(crate) fn refusing(errors: impl Into<Errors>) -> Self {
        Self { refused: true, ..Self::may(errors) }
    }

    /// This parsing followed by `next`, which PostgreSQL never reaches once
    /// this one refuses. It derives collations over the whole expression
    /// last, so a clash gives way to any other refusal.
    #[must_use]
    pub fn then(self, next: Self) -> Self {
        let clash = self.errors.raises == Raises::Only(pg::COLLATION_MISMATCH);
        if self.refused && self.errors.may_raise() && !clash {
            return self;
        }
        if next.refused && clash && next.errors.may_raise() {
            return next;
        }
        self | next
    }
}

/// Two parsings in no known order.
impl BitOr for Parsing {
    type Output = Self;

    fn bitor(self, other: Self) -> Self {
        let unmodelled = self.unmodelled || other.unmodelled;
        let refused = self.refused || other.refused;
        let mut errors = self.errors | other.errors;
        if unmodelled && refused && errors.may_raise() {
            errors = Raises::Any.into();
        }
        Self { errors, refused, unmodelled }
    }
}

#[cfg(test)]
mod tests {
    use sqlstate::pg;

    use super::{Errors, Parsing, Raises};

    #[test]
    fn differing_sqlstates_leave_none_known() {
        let syntax = Raises::Only(pg::INVALID_TEXT_REPRESENTATION);
        let range = Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE);
        assert_eq!(syntax | range, Raises::Any);
        assert_eq!(syntax.meet(range), Raises::Any);
        assert_eq!(syntax.meet(Raises::Any), syntax);
        assert_eq!(syntax.meet(Raises::Never), Raises::Never);
        assert_eq!(Raises::Any | Raises::Never, Raises::Any);
    }

    #[test]
    fn errors_met_keep_the_one_message_known() {
        let range = |message: &str| Errors::worded(pg::NUMERIC_VALUE_OUT_OF_RANGE, message);
        let unworded = Errors::from(Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE));
        assert_eq!(range("a").meet(range("a")), range("a"));
        assert_eq!(range("a").meet(range("b")), unworded);
        assert_eq!(unworded.meet(range("a")), range("a"));
        assert_eq!(Errors::from(Raises::Any).meet(range("a")), range("a"));
        assert_eq!(range("a").meet(Errors::worded(pg::DIVISION_BY_ZERO, "b")), Raises::Any.into());
        assert_eq!(range("a").meet(Errors::default()), Errors::default());
    }

    #[test]
    fn the_first_refusal_in_order_keeps_its_message() {
        let refusing =
            |sqlstate, message: &str| Parsing::refusing(Errors::worded(sqlstate, message));
        let first = refusing(pg::UNDEFINED_FUNCTION, "first");
        let second = refusing(pg::UNDEFINED_FUNCTION, "second");
        assert_eq!(first.clone().then(second.clone()), first);
        assert_eq!(Parsing::default().then(second.clone()), second);
        let unordered = first.clone() | second.clone();
        assert_eq!(
            (unordered.errors.raises(), unordered.errors.message()),
            (first.errors.raises(), None)
        );
        assert_eq!(first.clone() | Parsing::default(), first);
        // An error the first may raise leaves the second uncertain.
        let uncertain = Parsing::may(Raises::Any).then(second.clone());
        assert_eq!((uncertain.errors.raises(), uncertain.errors.message()), (Raises::Any, None));
        // So does a term the reading does not model.
        let unmodelled = Parsing::unmodelled().then(second.clone());
        assert_eq!((unmodelled.errors.raises(), unmodelled.errors.message()), (Raises::Any, None));
        assert_eq!(second.clone().then(Parsing::unmodelled()), second);
        // Collations are derived last.
        let clash = Parsing::refusing(Raises::Only(pg::COLLATION_MISMATCH));
        assert_eq!(clash.clone().then(second.clone()), second);
        assert_eq!(second.clone().then(clash), second);
    }
}
