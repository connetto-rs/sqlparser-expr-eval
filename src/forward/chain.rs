use alloc::vec::Vec;
use core::{
    cell::Cell,
    fmt::{self, Debug},
};

use sqlparser::ast::Expr;

use super::{
    EvaluationSettings, NodeFacts, OccurrenceFacts, ReadCache, State, cache, evaluate_within,
    facts, fold,
};
use crate::{Context, EvalDialect, Evaluation, Guarantees, Outcomes, Volatility};

struct Term<'expression, Reference, Handle> {
    expression: &'expression Expr,
    base: Option<Evaluation<Handle>>,
    summaries: Vec<(Outcomes, Guarantees<Reference, Handle>)>,
}

/// Lazy peer readings and residual evaluation of original chain occurrences.
///
/// Every operation must use the same context, dialect and options as the base
/// facts. Retaining terms preserves their original order and occurrence
/// identities.
pub struct ChainReadings<'expression, Reference, Handle> {
    terms: Vec<Term<'expression, Reference, Handle>>,
    and: bool,
    guarantees: Guarantees<Reference, Handle>,
    settings: EvaluationSettings,
    cache: ReadCache<Reference, Handle>,
    original: Option<(&'expression Expr, Volatility)>,
}

impl<Reference, Handle> Debug for ChainReadings<'_, Reference, Handle> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ChainReadings")
            .field("terms", &self.terms.len())
            .field("and", &self.and)
            .finish_non_exhaustive()
    }
}

impl<'expression, Reference: Clone + Ord, Handle: Clone + Ord + Debug>
    ChainReadings<'expression, Reference, Handle>
{
    /// Borrows the flattened original terms of an `AND` or `OR` chain.
    #[must_use]
    pub fn new<Cast>(
        terms: &[&'expression Expr],
        and: bool,
        guarantees: &Guarantees<Reference, Handle>,
        facts: &OccurrenceFacts<'expression, Handle, Cast>,
        settings: EvaluationSettings,
    ) -> Self {
        let mut cache = ReadCache::default();
        cache.enable();
        Self {
            terms: terms
                .iter()
                .map(|&expression| {
                    Term {
                        expression,
                        base: facts.get(expression).map(|facts| facts.base().clone()),
                        summaries: Vec::new(),
                    }
                })
                .collect(),
            and,
            guarantees: guarantees.clone(),
            settings,
            cache,
            original: None,
        }
    }

    /// Collects an ordinary chain's term facts while deferring its root.
    ///
    /// The returned table is independent of the mutable chain readings.
    /// Returns `None` for a non-chain, an overridden or converted root, or a
    /// planner-deciding constant. Those roots use eager evaluation.
    ///
    /// # Errors
    ///
    /// Returns the context's resolution error.
    #[expect(clippy::type_complexity, reason = "the table and readings share the context's types")]
    pub fn collect<D: EvalDialect, C: Context<Reference = Reference, Type = Handle>>(
        expression: &'expression Expr,
        dialect: &D,
        options: &D::Options,
        context: &mut C,
        guarantees: &Guarantees<Reference, Handle>,
        settings: EvaluationSettings,
    ) -> Result<Option<(OccurrenceFacts<'expression, Handle, C::Cast>, Self)>, C::Error> {
        let root = crate::support::unnest(expression);
        let Expr::BinaryOp { left, op, right } = root else { return Ok(None) };
        let and = match op {
            sqlparser::ast::BinaryOperator::And => true,
            sqlparser::ast::BinaryOperator::Or => false,
            _ => return Ok(None),
        };
        if context.expression(root)?.is_some() || context.root_conversion(expression)?.is_some() {
            return Ok(None);
        }
        let budget = Cell::new(settings.correlation_budget);
        let mut cache = ReadCache::default();
        cache.enable();
        let mut facts = facts::Collector {
            nodes: Vec::new(),
            terms: Vec::new(),
            aliases: Vec::new(),
            identity_casts: Vec::new(),
            pushed_casts: Vec::new(),
            budget: settings.correlation_budget,
            chain_readings: settings.chain_readings,
        };
        let mut state = State {
            dialect,
            options,
            context,
            guarantees,
            budget: &budget,
            cache: &mut cache,
            scope: cache::Scope::default(),
            depth: 1,
            facts: Some(&mut facts),
            volatility: Volatility::Immutable,
            last_volatility: Volatility::Immutable,
        };
        if dialect.folds_deciding_constants(options)
            && fold::folded_chain(&mut state, &crate::support::and_or_terms(left, right, and), and)?
                .is_some()
        {
            return Ok(None);
        }
        let terms = fold::record_chain(&mut state, [left, right], and)?;
        let volatility = state.volatility.max(super::effects::node(state.context, root)?);
        let facts = facts.finish_occurrences(expression);
        let mut readings = Self::new(&terms, and, guarantees, &facts, settings);
        readings.cache = cache;
        readings.original = Some((expression, volatility));
        Ok(Some((facts, readings)))
    }

    /// Reads the original root with its eager budget and guarantees.
    ///
    /// Returns `None` when this analysis was constructed from separate terms.
    ///
    /// # Errors
    ///
    /// Returns the context's resolution error.
    pub fn original_fact<D: EvalDialect, C: Context<Reference = Reference, Type = Handle>>(
        &mut self,
        dialect: &D,
        options: &D::Options,
        context: &mut C,
    ) -> Result<Option<NodeFacts<Handle>>, C::Error> {
        let Some((expression, volatility)) = self.original else { return Ok(None) };
        let evaluation = evaluate_within(
            expression,
            dialect,
            options,
            context,
            &self.guarantees,
            &Cell::new(self.settings.correlation_budget),
            &mut self.cache,
        )?;
        Ok(Some(NodeFacts::new(evaluation, volatility)))
    }

    /// Keeps only listed original occurrences, preserving their order.
    pub fn retain(&mut self, retained: &[&'expression Expr]) {
        self.terms.retain(|term| {
            retained.iter().any(|expression| core::ptr::eq(*expression, term.expression))
        });
    }

    /// Reads a retained occurrence assuming every retained peer has one of
    /// `peer_outcomes`. Returns `None` for a removed or foreign occurrence.
    ///
    /// # Errors
    ///
    /// Returns the context's resolution error.
    pub fn read<D: EvalDialect, C: Context<Reference = Reference, Type = Handle>>(
        &mut self,
        occurrence: &Expr,
        peer_outcomes: Outcomes,
        dialect: &D,
        options: &D::Options,
        context: &mut C,
    ) -> Result<Option<Evaluation<Handle>>, C::Error> {
        let Some(position) =
            self.terms.iter().position(|term| core::ptr::eq(term.expression, occurrence))
        else {
            return Ok(None);
        };
        let budget = Cell::new(0);
        let mut guarantees = self.guarantees.clone();
        for (index, term) in self.terms.iter_mut().enumerate() {
            if index == position {
                continue;
            }
            if let Some((_, summary)) =
                term.summaries.iter().find(|(outcomes, _)| *outcomes == peer_outcomes)
            {
                guarantees = guarantees.meet(summary);
            } else {
                let summary = crate::backward::implied_within(
                    term.expression,
                    peer_outcomes,
                    dialect,
                    options,
                    context,
                    &self.guarantees,
                    &budget,
                    &mut self.cache,
                )?;
                guarantees = guarantees.meet(&summary);
                term.summaries.push((peer_outcomes, summary));
            }
        }
        evaluate_within(
            self.terms[position].expression,
            dialect,
            options,
            context,
            &guarantees,
            &budget,
            &mut self.cache,
        )
        .map(Some)
    }

    /// Evaluates the retained chain without constructing a replacement tree.
    ///
    /// # Errors
    ///
    /// Returns the context's resolution error.
    pub fn evaluate<D: EvalDialect, C: Context<Reference = Reference, Type = Handle>>(
        &mut self,
        dialect: &D,
        options: &D::Options,
        context: &mut C,
    ) -> Result<Evaluation<Handle>, C::Error> {
        let budget = Cell::new(self.settings.correlation_budget);
        match self.terms.as_slice() {
            [] => {
                Ok(Evaluation::condition(
                    if self.and { Outcomes::TRUE } else { Outcomes::FALSE },
                    false,
                ))
            }
            [term] => {
                match &term.base {
                    Some(base) => Ok(base.clone()),
                    None => {
                        evaluate_within(
                            term.expression,
                            dialect,
                            options,
                            context,
                            &self.guarantees,
                            &budget,
                            &mut self.cache,
                        )
                    }
                }
            }
            terms => {
                let expressions: Vec<&Expr> = terms.iter().map(|term| term.expression).collect();
                let mut state = State {
                    dialect,
                    options,
                    context,
                    guarantees: &self.guarantees,
                    budget: &budget,
                    cache: &mut self.cache,
                    scope: cache::Scope::default(),
                    depth: 0,
                    facts: None,
                    volatility: Volatility::Immutable,
                    last_volatility: Volatility::Immutable,
                };
                fold::and_or(&mut state, &expressions, [expressions[0], expressions[1]], self.and)
            }
        }
    }
}
