use alloc::vec::Vec;
use core::fmt::Debug;

use sqlparser::ast::Expr;

use crate::{Evaluation, Volatility};

/// Settings for evaluation with per-occurrence facts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvaluationSettings {
    /// The maximum number of correlated chain expansions.
    pub correlation_budget: u32,
}

impl Default for EvaluationSettings {
    fn default() -> Self {
        Self { correlation_budget: super::PATH_BUDGET }
    }
}

/// A chain term read under guarantees from its other terms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TermFacts<Handle> {
    pub(super) decisive: Evaluation<Handle>,
    pub(super) non_deciding: Evaluation<Handle>,
}

impl<Handle> TermFacts<Handle> {
    /// Reads with the other terms all `TRUE` for `AND`, or all `FALSE` for
    /// `OR`.
    #[must_use]
    pub const fn decisive(&self) -> &Evaluation<Handle> {
        &self.decisive
    }

    /// Reads with the other terms all `NOT_FALSE` for `AND`, or all `NOT_TRUE`
    /// for `OR`.
    #[must_use]
    pub const fn non_deciding(&self) -> &Evaluation<Handle> {
        &self.non_deciding
    }
}

/// The base and optional chain readings of one occurrence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeFacts<Handle> {
    base: Evaluation<Handle>,
    term: Option<TermFacts<Handle>>,
    volatility: Volatility,
}

impl<Handle> NodeFacts<Handle> {
    /// Maximum volatility of the original subtree, including coercions.
    #[must_use]
    pub const fn volatility(&self) -> Volatility {
        self.volatility
    }

    /// Reads the occurrence under the caller's guarantees.
    #[must_use]
    pub const fn base(&self) -> &Evaluation<Handle> {
        &self.base
    }

    /// Returns the readings under the other terms of this occurrence's chain.
    #[must_use]
    pub const fn term(&self) -> Option<&TermFacts<Handle>> {
        self.term.as_ref()
    }
}

/// Address-keyed facts borrowing the expression whose occurrences they
/// describe.
#[derive(Debug)]
pub struct ExpressionFacts<'expression, Handle> {
    root: &'expression Expr,
    evaluation: Evaluation<Handle>,
    nodes: Vec<(usize, NodeFacts<Handle>)>,
}

impl<Handle> ExpressionFacts<'_, Handle> {
    /// Returns the borrowed root.
    #[must_use]
    pub const fn expression(&self) -> &Expr {
        self.root
    }

    /// Returns the root's evaluation, including context-provided answers.
    #[must_use]
    pub const fn evaluation(&self) -> &Evaluation<Handle> {
        &self.evaluation
    }

    /// Returns the occurrence's facts, or `None` for an unknown or foreign
    /// occurrence.
    #[must_use]
    pub fn get(&self, occurrence: &Expr) -> Option<&NodeFacts<Handle>> {
        self.nodes
            .binary_search_by_key(&address(occurrence), |(address, _)| *address)
            .ok()
            .map(|index| &self.nodes[index].1)
    }
}

#[derive(Default)]
pub(super) struct Collector<Handle> {
    pub(super) nodes: Vec<(usize, NodeFacts<Handle>)>,
    pub(super) terms: Vec<(usize, TermFacts<Handle>)>,
    pub(super) aliases: Vec<(usize, usize)>,
    pub(super) budget: u32,
}

impl<Handle: Clone + Ord + Debug> Collector<Handle> {
    pub(super) fn record(
        &mut self,
        expression: &Expr,
        evaluation: &Evaluation<Handle>,
        volatility: Volatility,
    ) {
        self.nodes.push((
            address(expression),
            NodeFacts { base: evaluation.clone(), term: None, volatility },
        ));
    }

    pub(super) fn record_nested(
        &mut self,
        mut expression: &Expr,
        evaluation: &Evaluation<Handle>,
        volatility: Volatility,
    ) {
        loop {
            self.record(expression, evaluation, volatility);
            let Expr::Nested(inner) = expression else {
                break;
            };
            expression = inner;
        }
    }

    pub(super) fn update_root(
        &mut self,
        root: &Expr,
        evaluation: &Evaluation<Handle>,
        volatility: Volatility,
    ) {
        if let Some((_, facts)) =
            self.nodes.iter_mut().rev().find(|(occurrence, _)| *occurrence == address(root))
        {
            facts.base = evaluation.clone();
            facts.volatility = volatility;
        }
    }

    pub(super) fn finish(
        self,
        root: &Expr,
        evaluation: Evaluation<Handle>,
    ) -> ExpressionFacts<'_, Handle> {
        let Self { mut nodes, terms, aliases, .. } = self;
        nodes.sort_unstable_by_key(|(address, _)| *address);
        nodes.dedup_by_key(|(address, _)| *address);
        for (address, term) in terms {
            if let Ok(index) = nodes.binary_search_by_key(&address, |(address, _)| *address) {
                nodes[index].1.term = Some(term);
            }
        }
        let recorded = nodes.len();
        nodes.reserve(aliases.len());
        for (alias, inner) in aliases {
            if let Ok(index) =
                nodes[..recorded].binary_search_by_key(&inner, |(address, _)| *address)
            {
                nodes.push((alias, nodes[index].1.clone()));
            }
        }
        nodes.sort_unstable_by_key(|(address, _)| *address);
        nodes.dedup_by(|later, earlier| {
            if later.0 != earlier.0 {
                return false;
            }
            if earlier.1.term.is_none() {
                earlier.1.term = later.1.term.take();
            }
            true
        });
        ExpressionFacts { root, evaluation, nodes }
    }
}

pub(super) fn address(expression: &Expr) -> usize {
    core::ptr::from_ref(expression).addr()
}
