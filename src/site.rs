//! Where a condition sits.

use crate::Outcomes;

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

    /// The boolean `NULL` acts as at `self`, `None` at a value, where `NULL`
    /// differs from both.
    #[must_use]
    pub const fn null_reads_as(self) -> Option<bool> {
        match self {
            Self::Check => Some(true),
            Self::Filter => Some(false),
            Self::Value => None,
        }
    }

    /// The boolean a condition taking only `outcomes` acts as at `self`,
    /// `None` where its outcomes act differently or it takes none.
    #[must_use]
    pub fn decided(self, outcomes: Outcomes) -> Option<bool> {
        let null = if outcomes.null { Some(self.null_reads_as()?) } else { None };
        match (outcomes.truth, outcomes.falsity, null) {
            (true, false, None | Some(true)) => Some(true),
            (false, true, None | Some(false)) => Some(false),
            (false, false, Some(value)) => Some(value),
            _ => None,
        }
    }

    /// The outcomes the other terms of an `AND`, or an `OR` when not
    /// `conjunction`, sitting at `self` take on the rows where one term
    /// decides what the site reads. A term the site reads as the operator's
    /// identity, `true` for `AND` and `false` for `OR`, under these outcomes
    /// changes nothing.
    #[must_use]
    pub const fn peer_outcomes(self, conjunction: bool) -> Outcomes {
        match (conjunction, self) {
            (true, Self::Filter) => Outcomes::TRUE,
            (true, _) => Outcomes::NOT_FALSE,
            (false, Self::Check) => Outcomes::FALSE,
            (false, _) => Outcomes::NOT_TRUE,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A check reads `NULL` as true and a filter as false, and a value tells
    /// all three outcomes apart.
    #[test]
    fn a_site_decides_the_outcomes_it_reads_alike() {
        let all = [
            Outcomes::TRUE,
            Outcomes::FALSE,
            Outcomes::NULL,
            Outcomes::NOT_FALSE,
            Outcomes::NOT_TRUE,
            Outcomes { truth: true, falsity: true, null: false },
            Outcomes { truth: true, falsity: true, null: true },
            Outcomes { truth: false, falsity: false, null: false },
        ];
        let expected = |site, outcomes| {
            match (site, outcomes) {
                (_, Outcomes::TRUE) | (Site::Check, Outcomes::NULL | Outcomes::NOT_FALSE) => {
                    Some(true)
                }
                (_, Outcomes::FALSE) | (Site::Filter, Outcomes::NULL | Outcomes::NOT_TRUE) => {
                    Some(false)
                }
                _ => None,
            }
        };
        for site in [Site::Check, Site::Filter, Site::Value] {
            for outcomes in all {
                assert_eq!(
                    site.decided(outcomes),
                    expected(site, outcomes),
                    "{site:?} {outcomes:?}"
                );
            }
        }
    }

    /// A term decides an `AND` only where no other term already settles
    /// the site's reading, and an `OR` likewise.
    #[test]
    fn peers_take_the_outcomes_that_leave_a_term_deciding() {
        for (site, conjunction, peers) in [
            (Site::Filter, true, Outcomes::TRUE),
            (Site::Check, true, Outcomes::NOT_FALSE),
            (Site::Value, true, Outcomes::NOT_FALSE),
            (Site::Check, false, Outcomes::FALSE),
            (Site::Filter, false, Outcomes::NOT_TRUE),
            (Site::Value, false, Outcomes::NOT_TRUE),
        ] {
            assert_eq!(site.peer_outcomes(conjunction), peers, "{site:?} {conjunction}");
        }
    }
}
