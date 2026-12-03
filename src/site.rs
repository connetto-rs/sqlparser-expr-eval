//! Where a condition sits.

/// Where a condition sits, which decides the outcomes that act alike.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Site {
    /// A `CHECK` or domain constraint, which admits true and `NULL` alike.
    Check,
    /// A policy, `WHERE`, `ON`, index predicate or PL/pgSQL condition, which
    /// rejects false and `NULL` alike.
    Filter,
    /// A stored or returned value, where true, false and `NULL` all differ.
    Value,
}

impl Site {
    /// The site of the operand of a `NOT` sitting at `self`. A filter merges
    /// false and `NULL`, so the operand of its `NOT` merges true and `NULL`
    /// as a check does, and a check turns into a filter the same way.
    #[must_use]
    pub const fn negated(self) -> Self {
        match self {
            Self::Check => Self::Filter,
            Self::Filter => Self::Check,
            Self::Value => Self::Value,
        }
    }
}
