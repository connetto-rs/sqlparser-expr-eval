use alloc::vec::Vec;
use core::{
    cell::Cell,
    fmt::{self, Debug},
};

use sql_values::postgres::BuiltinType;
use sqlparser::ast::{BinaryOperator, Expr};

use super::{
    EvaluationSettings, NodeFacts, OccurrenceFacts, ReadCache, State, cache, evaluate_within,
    facts, fold,
};
use crate::{Context, EvalDialect, Evaluation, Guarantees, Outcomes, Type, Volatility};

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
        let root = crate::syntax::unnest(expression);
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
            && fold::folded_chain(&mut state, &crate::syntax::and_or_terms(left, right, and), and)?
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

/// The terms of an `AND` over `children` that read as one equality, with the
/// equality: `x >= c` and `x <= c`, in either order, compared under the
/// built-in ordering of `x`'s built-in type with a constant `c` of that type,
/// read as `x = c` under its built-in equality, which PostgreSQL decides
/// alike under a nondeterministic collation. Neither comparison may raise or
/// be volatile. Every child must be an occurrence `facts` holds.
///
/// # Errors
///
/// Returns the context's resolution error.
pub fn closed_range<C: Context>(
    children: &[&Expr],
    facts: &OccurrenceFacts<'_, C::Type, C::Cast>,
    context: &mut C,
) -> Result<Option<(usize, usize, Expr)>, C::Error> {
    for (first_index, first) in children.iter().enumerate() {
        let Expr::BinaryOp { left: subject, op: first_operator, right: bound } = first else {
            continue;
        };
        if !matches!(first_operator, BinaryOperator::GtEq | BinaryOperator::LtEq) {
            continue;
        }
        let Some((subject_facts, bound_facts)) = facts.get(subject).zip(facts.get(bound)) else {
            continue;
        };
        let operand_type = subject_facts.base().ty();
        if !matches!(operand_type, Some(Type::Builtin(_)))
            || operand_type != bound_facts.base().ty()
            || bound_facts.base().constant().is_none()
        {
            continue;
        }
        for (second_index, second) in children.iter().enumerate().skip(first_index + 1) {
            let Expr::BinaryOp { left, op: second_operator, right } = second else {
                continue;
            };
            if left != subject
                || right != bound
                || !matches!(
                    (first_operator, second_operator),
                    (BinaryOperator::GtEq, BinaryOperator::LtEq)
                        | (BinaryOperator::LtEq, BinaryOperator::GtEq)
                )
                || [*first, *second].iter().any(|expression| {
                    facts.get(expression).is_none_or(|node| {
                        node.base().may_raise() || node.volatility() == Volatility::Volatile
                    })
                })
            {
                continue;
            }
            if !builtin_comparison(first, first_operator, operand_type, context)?
                || !builtin_comparison(second, second_operator, operand_type, context)?
            {
                continue;
            }
            let equality = Expr::BinaryOp {
                left: subject.clone(),
                op: BinaryOperator::Eq,
                right: bound.clone(),
            };
            if !builtin_comparison(&equality, &BinaryOperator::Eq, operand_type, context)? {
                continue;
            }
            return Ok(Some((first_index, second_index, equality)));
        }
    }
    Ok(None)
}

/// Whether the catalog reads `expression` as the built-in `operator` over
/// operands of `operand_type`, converting neither.
fn builtin_comparison<C: Context>(
    expression: &Expr,
    operator: &BinaryOperator,
    operand_type: Option<&Type<C::Type>>,
    context: &mut C,
) -> Result<bool, C::Error> {
    let Some(resolution) = context.operator_coercions(expression)? else {
        return Ok(false);
    };
    let converted = |conversion: &crate::Coercion<C::Cast, C::Type>| {
        !conversion.steps.is_empty() || Some(&conversion.target) != operand_type
    };
    if resolution.left.as_ref().is_some_and(converted)
        || resolution.right.as_ref().is_some_and(converted)
    {
        return Ok(false);
    }
    Ok(context.operator(&resolution.operator)?.is_some_and(|description| {
        description.builtin.as_ref() == Some(operator)
            && description.returns == Type::Builtin(BuiltinType::Boolean)
    }))
}

#[cfg(test)]
mod tests {
    use alloc::{string::String, vec, vec::Vec};
    use core::convert::Infallible;

    use sqlparser::{ast::Function, dialect::PostgreSqlDialect};

    use super::*;
    use crate::{
        Callee, Coercion, OperatorCoercions, OperatorDescription, PostgreSqlOptions, Resolved,
        syntax::and_or_terms, test_context::parse,
    };

    /// A catalog that selects each comparison's written built-in operator,
    /// save one it does not resolve, converting the left operand to `left`.
    struct Ordering {
        unresolved: Option<BinaryOperator>,
        left: Option<Type<()>>,
    }

    impl Context for Ordering {
        type Reference = ();
        type Type = ();
        type Operator = BinaryOperator;
        type Function = ();
        type Cast = ();
        type OperatorFamily = ();
        type Error = Infallible;

        fn reference(&mut self, _: &Expr) -> Result<Option<Resolved<(), ()>>, Infallible> {
            Ok(None)
        }

        fn callees(&mut self, _: &Function) -> Result<Vec<Callee<()>>, Infallible> {
            Ok(Vec::new())
        }

        fn has_catalog(&self) -> bool {
            true
        }

        fn operator_coercions(
            &mut self,
            expression: &Expr,
        ) -> Result<Option<OperatorCoercions<BinaryOperator, (), ()>>, Infallible> {
            let Expr::BinaryOp { op, .. } = expression else { return Ok(None) };
            if self.unresolved.as_ref() == Some(op) {
                return Ok(None);
            }
            let left = self.left.clone().map(|target| Coercion { target, steps: vec![] });
            Ok(Some(OperatorCoercions { operator: op.clone(), left, right: None }))
        }

        fn operator(
            &mut self,
            handle: &BinaryOperator,
        ) -> Result<Option<OperatorDescription<BinaryOperator, (), (), ()>>, Infallible> {
            Ok(Some(OperatorDescription::builtin(
                handle.clone(),
                Type::Builtin(BuiltinType::Boolean),
            )))
        }
    }

    /// The positions and the equality [`closed_range`] finds among the terms
    /// of `chain`.
    fn closed(chain: &str, context: &mut Ordering) -> Option<(usize, usize, String)> {
        let root = parse(chain);
        let facts = crate::evaluate_with_facts(
            &root,
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            context,
            &Guarantees::new(),
            EvaluationSettings::default(),
        )
        .expect("the context resolves");
        let Expr::BinaryOp { left, right, .. } = &root else { return None };
        let children = and_or_terms(left, right, true);
        closed_range(&children, facts.occurrences(), context)
            .expect("the context resolves")
            .map(|(first, second, equality)| (first, second, equality.to_string()))
    }

    /// A constant closed range reads as one equality, and nothing else does.
    /// A term past one that reads false is never evaluated, so every
    /// comparison here reads true or comes last.
    #[test]
    fn a_closed_range_over_a_constant_reads_as_equality() {
        let resolving = || Ordering { unresolved: None, left: None };
        assert_eq!(
            closed("TRUE AND 2 <= 2 AND TRUE AND 3 > 0 AND 2 >= 2", &mut resolving()),
            Some((1, 4, String::from("2 = 2")))
        );
        let integer = Some(Type::Builtin(BuiltinType::Integer));
        assert_eq!(
            closed("2 >= 2 AND 2 <= 2", &mut Ordering { unresolved: None, left: integer }),
            Some((0, 1, String::from("2 = 2")))
        );
        for chain in [
            "2 >= 2 AND 2 >= 2",
            "2 >= 2 AND 2 <= 3",
            "2 >= 2 AND 3 <= 2",
            "2 > 1 AND 2 <= 1",
            "2 >= 1.5 AND 2 <= 1.5",
            "2 >= 1 / 0 AND 2 <= 1 / 0",
            "2 >= 3 AND 2 >= 2 AND 2 <= 2",
            "x >= 2 AND x <= 2",
            "f() >= 2 AND f() <= 2",
        ] {
            assert_eq!(closed(chain, &mut resolving()), None, "{chain}");
        }
        for operator in [BinaryOperator::GtEq, BinaryOperator::LtEq, BinaryOperator::Eq] {
            let mut context = Ordering { unresolved: Some(operator), left: None };
            assert_eq!(closed("2 >= 2 AND 2 <= 2", &mut context), None);
        }
        let numeric = Some(Type::Builtin(BuiltinType::Numeric(None)));
        let mut converting = Ordering { unresolved: None, left: numeric };
        assert_eq!(closed("2 >= 2 AND 2 <= 2", &mut converting), None);
    }
}
