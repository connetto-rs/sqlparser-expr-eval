//! The errors an expression may raise, told apart by SQLSTATE.

use alloc::{string::String, sync::Arc};
use core::ops::{BitOr, BitOrAssign};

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

/// What PostgreSQL may raise while it parses an expression, before the
/// planner folds any of it or a row runs, so that no fold skips it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub(crate) struct Parsing {
    /// The errors it may raise.
    pub(crate) raises: Raises,
    /// Whether it raises one of them whatever the rows.
    pub(crate) refused: bool,
    /// The primary message of the one error it always raises.
    pub(crate) message: Option<Arc<str>>,
    /// Whether PostgreSQL may refuse something the reading does not model,
    /// so that no later refusal is known to be the one it reports.
    pub(crate) unmodelled: bool,
}

impl Parsing {
    /// Parsing that may raise `raises`.
    pub(crate) const fn may(raises: Raises) -> Self {
        Self { raises, refused: false, message: None, unmodelled: false }
    }

    /// Parsing the reading does not model, which PostgreSQL may refuse.
    pub(crate) const fn unmodelled() -> Self {
        Self { raises: Raises::Never, refused: false, message: None, unmodelled: true }
    }

    /// Parsing that always raises one of `raises`, with `message` where it
    /// is known.
    pub(crate) fn refusing(raises: Raises, message: Option<String>) -> Self {
        Self { raises, refused: true, message: message.map(Arc::from), unmodelled: false }
    }

    /// This parsing followed by `next`, which PostgreSQL never reaches once
    /// this one refuses. It derives collations over the whole expression
    /// last, so a clash gives way to any other refusal.
    #[must_use]
    pub(crate) fn then(self, next: Self) -> Self {
        let clash = Raises::Only(pg::COLLATION_MISMATCH);
        if self.refused && self.raises.may_raise() && self.raises != clash {
            return self;
        }
        if next.refused && self.raises == clash && next.raises.may_raise() {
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
        if unmodelled && refused && (self.raises | other.raises).may_raise() {
            return Self { raises: Raises::Any, refused, message: None, unmodelled };
        }
        let message = if self.raises == Raises::Never || self.message == other.message {
            other.message
        } else if other.raises == Raises::Never {
            self.message
        } else {
            None
        };
        Self { raises: self.raises | other.raises, refused, message, unmodelled }
    }
}

#[cfg(test)]
mod tests {
    use sqlstate::pg;

    use super::{Parsing, Raises};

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
    fn the_first_refusal_in_order_keeps_its_message() {
        let refusing = |sqlstate, message: &str| {
            Parsing::refusing(Raises::Only(sqlstate), Some(message.into()))
        };
        let first = refusing(pg::UNDEFINED_FUNCTION, "first");
        let second = refusing(pg::UNDEFINED_FUNCTION, "second");
        assert_eq!(first.clone().then(second.clone()), first);
        assert_eq!(Parsing::default().then(second.clone()), second);
        let unordered = first.clone() | second.clone();
        assert_eq!((unordered.raises, unordered.message), (first.raises, None));
        assert_eq!(first.clone() | Parsing::default(), first);
        // An error the first may raise leaves the second uncertain.
        let uncertain = Parsing::may(Raises::Any).then(second.clone());
        assert_eq!((uncertain.raises, uncertain.message), (Raises::Any, None));
        // So does a term the reading does not model.
        let unmodelled = Parsing::unmodelled().then(second.clone());
        assert_eq!((unmodelled.raises, unmodelled.message), (Raises::Any, None));
        assert_eq!(second.clone().then(Parsing::unmodelled()), second);
        // Collations are derived last.
        let clash = Parsing::refusing(Raises::Only(pg::COLLATION_MISMATCH), None);
        assert_eq!(clash.clone().then(second.clone()), second);
        assert_eq!(second.clone().then(clash), second);
    }
}
