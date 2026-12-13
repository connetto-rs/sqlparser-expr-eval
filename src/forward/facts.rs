use alloc::vec::Vec;
use core::fmt::Debug;

use sqlparser::ast::Expr;

use crate::{Coercion, Evaluation, Volatility};

/// Settings for evaluation with per-occurrence facts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvaluationSettings {
    /// The maximum number of correlated chain expansions.
    pub correlation_budget: u32,
    /// Collects both peer-conditioned readings for every chain term.
    pub chain_readings: bool,
}

impl Default for EvaluationSettings {
    fn default() -> Self {
        Self { correlation_budget: super::PATH_BUDGET, chain_readings: true }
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
    identity_cast: bool,
}

impl<Handle> NodeFacts<Handle> {
    pub(super) fn new(base: Evaluation<Handle>, volatility: Volatility) -> Self {
        Self { base, term: None, volatility, identity_cast: false }
    }

    /// Whether PostgreSQL stores this written cast's operand in its place,
    /// because the operand already has the cast's type and type modifier, a
    /// domain included. A cast over `ARRAY[...]` to an array type, read with a
    /// catalog, is pushed into the constructor, which then has the cast's type
    /// (see [`OccurrenceFacts::pushed_cast`]).
    #[must_use]
    pub const fn identity_cast(&self) -> bool {
        self.identity_cast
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

    /// Maximum volatility of the original subtree, including coercions.
    #[must_use]
    pub const fn volatility(&self) -> Volatility {
        self.volatility
    }
}

/// Address-keyed facts borrowing the expression whose occurrences they
/// describe.
#[derive(Debug)]
pub struct ExpressionFacts<'expression, Handle, Cast> {
    occurrences: OccurrenceFacts<'expression, Handle, Cast>,
    evaluation: Evaluation<Handle>,
}

impl<'expression, Handle, Cast> ExpressionFacts<'expression, Handle, Cast> {
    /// Returns the borrowed root.
    #[must_use]
    pub const fn expression(&self) -> &Expr {
        self.occurrences.root
    }

    /// Returns the root's evaluation, including context-provided answers.
    #[must_use]
    pub const fn evaluation(&self) -> &Evaluation<Handle> {
        &self.evaluation
    }

    /// Returns the occurrence table independently of the root evaluation.
    #[must_use]
    pub const fn occurrences(&self) -> &OccurrenceFacts<'expression, Handle, Cast> {
        &self.occurrences
    }

    /// Returns the occurrence's facts, or `None` for an unknown or foreign
    /// occurrence.
    #[must_use]
    pub fn get(&self, occurrence: &Expr) -> Option<&NodeFacts<Handle>> {
        self.occurrences.get(occurrence)
    }
}

/// The conversion of each element of an `ARRAY[...]` constructor a written
/// cast was pushed into, keyed by the constructor's address.
type PushedCasts<Cast, Handle> = Vec<(usize, Vec<Option<Coercion<Cast, Handle>>>)>;

/// Collected facts borrowing their original expression occurrences.
#[derive(Debug)]
pub struct OccurrenceFacts<'expression, Handle, Cast> {
    root: &'expression Expr,
    nodes: Vec<(usize, NodeFacts<Handle>)>,
    pushed_casts: PushedCasts<Cast, Handle>,
}

impl<Handle, Cast> OccurrenceFacts<'_, Handle, Cast> {
    /// Returns the original root whose occurrences the table describes.
    #[must_use]
    pub const fn expression(&self) -> &Expr {
        self.root
    }

    /// Returns the occurrence's facts, or `None` when it has no collected fact.
    #[must_use]
    pub fn get(&self, occurrence: &Expr) -> Option<&NodeFacts<Handle>> {
        self.nodes
            .binary_search_by_key(&address(occurrence), |(address, _)| *address)
            .ok()
            .map(|index| &self.nodes[index].1)
    }

    /// Returns the explicit conversion PostgreSQL applies to each element of
    /// an `ARRAY[...]` occurrence that a written cast to an array type, or to
    /// a domain over one, is pushed into, in element order. An element is
    /// `None` when it is a nested constructor, which has its own entry, when
    /// it always raises or when its conversion has no step. Catalog-free
    /// evaluation records none.
    #[must_use]
    pub fn pushed_cast(&self, constructor: &Expr) -> Option<&[Option<Coercion<Cast, Handle>>]> {
        self.pushed_casts
            .binary_search_by_key(&address(constructor), |(address, _)| *address)
            .ok()
            .map(|index| self.pushed_casts[index].1.as_slice())
    }
}

#[derive(Default)]
pub(super) struct Collector<Handle, Cast> {
    pub(super) nodes: Vec<(usize, NodeFacts<Handle>)>,
    pub(super) terms: Vec<(usize, TermFacts<Handle>)>,
    pub(super) aliases: Vec<(usize, usize)>,
    pub(super) identity_casts: Vec<usize>,
    pub(super) pushed_casts: PushedCasts<Cast, Handle>,
    pub(super) budget: u32,
    pub(super) chain_readings: bool,
}

impl<Handle: Clone + Ord + Debug, Cast> Collector<Handle, Cast> {
    pub(super) const fn new(settings: EvaluationSettings) -> Self {
        Self {
            nodes: Vec::new(),
            terms: Vec::new(),
            aliases: Vec::new(),
            identity_casts: Vec::new(),
            pushed_casts: Vec::new(),
            budget: settings.correlation_budget,
            chain_readings: settings.chain_readings,
        }
    }

    pub(super) fn record(
        &mut self,
        expression: &Expr,
        evaluation: &Evaluation<Handle>,
        volatility: Volatility,
    ) {
        self.nodes.push((
            address(expression),
            NodeFacts { base: evaluation.clone(), term: None, volatility, identity_cast: false },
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
    ) -> ExpressionFacts<'_, Handle, Cast> {
        ExpressionFacts { evaluation, occurrences: self.finish_occurrences(root) }
    }

    pub(super) fn finish_occurrences(self, root: &Expr) -> OccurrenceFacts<'_, Handle, Cast> {
        let Self { mut nodes, terms, aliases, identity_casts, mut pushed_casts, .. } = self;
        pushed_casts.sort_by_key(|(address, _)| *address);
        pushed_casts.dedup_by_key(|(address, _)| *address);
        nodes.sort_unstable_by_key(|(address, _)| *address);
        nodes.dedup_by_key(|(address, _)| *address);
        for (address, term) in terms {
            if let Ok(index) = nodes.binary_search_by_key(&address, |(address, _)| *address) {
                nodes[index].1.term = Some(term);
            }
        }
        for address in identity_casts {
            if let Ok(index) = nodes.binary_search_by_key(&address, |(address, _)| *address) {
                nodes[index].1.identity_cast = true;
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
        nodes.dedup_by_key(|(address, _)| *address);
        OccurrenceFacts { root, nodes, pushed_casts }
    }
}

pub(crate) fn address(expression: &Expr) -> usize {
    core::ptr::from_ref(expression).addr()
}
