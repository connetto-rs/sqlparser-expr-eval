//! The errors an expression may raise, told apart by SQLSTATE.

use core::ops::{BitOr, BitOrAssign};

use sqlstate::SqlState;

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
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub(crate) struct Parsing {
    /// The errors it may raise.
    pub(crate) raises: Raises,
    /// Whether it raises one of them whatever the rows.
    pub(crate) refused: bool,
}

impl Parsing {
    /// Parsing that may raise `raises`.
    pub(crate) const fn may(raises: Raises) -> Self {
        Self { raises, refused: false }
    }

    /// Parsing that always raises one of `raises`.
    pub(crate) const fn refusing(raises: Raises) -> Self {
        Self { raises, refused: true }
    }
}

impl BitOr for Parsing {
    type Output = Self;

    fn bitor(self, other: Self) -> Self {
        Self { raises: self.raises | other.raises, refused: self.refused || other.refused }
    }
}

impl BitOrAssign for Parsing {
    fn bitor_assign(&mut self, other: Self) {
        *self = *self | other;
    }
}

#[cfg(test)]
mod tests {
    use sqlstate::pg;

    use super::Raises;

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
}
