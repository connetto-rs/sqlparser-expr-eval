//! The forward pass: what an expression evaluates to over every row.

mod answerability;
mod arrays;
mod cache;
mod chain;
mod effects;
mod facts;
pub(crate) mod fold;
mod functions;

pub(crate) use functions::fold_builtin;
mod literals;
mod resolved;
mod rows;

use core::cell::Cell;

pub use answerability::{Answerability, answerability};
pub(super) use cache::ReadCache;
pub use chain::{ChainReadings, closed_range};
pub use effects::function_volatility;
pub(crate) use facts::address;
pub use facts::{EvaluationSettings, ExpressionFacts, NodeFacts, OccurrenceFacts, TermFacts};
use sqlparser::ast::{Expr, InTarget, LikeKind};
use sqlstate::pg;

use super::{
    context::Context, dialect::EvalDialect, domain::Evaluation, guarantees::Guarantees,
    scalar::ScalarType, syntax,
};

/// How many times one top-level evaluation reads the right operand of an
/// `AND` or an `OR` once per outcome of its left operand, which correlates
/// the two sides and keeps the work bounded.
pub(super) const PATH_BUDGET: u32 = 64;

/// How deep the passes may recurse before a node answers unknown, so that a
/// deep nesting keeps the stack inside a small thread. A parser-built tree
/// stays under the parser's own recursion limit, so this only bounds
/// hand-built trees. Measured as the largest depth whose frames fit a
/// default 2 MiB debug thread on the widest frame, the unary-minus chain
/// whose `negate` reads its values.
pub(super) const DEPTH_LIMIT: u32 = 32;

/// Reads `expression` through `context` into what it can evaluate to,
/// meeting the result at every node with the guarantee that node's subject
/// satisfies under `guarantees`, under the dialect's behaviour.
///
/// # Errors
///
/// Returns the context's error when a reference, a call, a subquery or an
/// expression it is asked about fails to resolve.
pub fn evaluate<C: Context>(
    expression: &Expr,
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    guarantees: &Guarantees<C::Reference, C::Type>,
) -> Result<Evaluation<C::Type>, C::Error> {
    let evaluation = evaluate_within(
        expression,
        dialect,
        context,
        guarantees,
        &Cell::new(PATH_BUDGET),
        &mut ReadCache::default(),
    )?;
    match context.root_conversion(expression)? {
        Some(conversion) => root_conversion(dialect, context, evaluation, &conversion),
        None => Ok(evaluation),
    }
}

/// `evaluation` of a root converted as `conversion` plans, keeping what
/// PostgreSQL raises while it parses the root and the conversion.
fn root_conversion<C: Context>(
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    mut evaluation: Evaluation<C::Type>,
    conversion: &crate::Coercion<C::Cast, C::Type>,
) -> Result<Evaluation<C::Type>, C::Error> {
    if dialect.resolves_operators_while_parsing() {
        return crate::coerce(context, evaluation, conversion);
    }
    let parsing = evaluation.take_parsing();
    let converted = crate::coercion::apply(context, evaluation, conversion, false)?;
    Ok(converted.with_parsing(parsing))
}

/// Evaluates borrowed comparison operands using the selected operator.
///
/// Without a plan, a catalog-free context uses equality. A catalog context
/// leaves the comparison unknown.
///
/// # Errors
///
/// Returns the context's operand, operator or coercion error.
pub fn evaluate_comparison<C: Context>(
    left: &Expr,
    right: &Expr,
    plan: Option<&crate::OperatorCoercions<C::Operator, C::Cast, C::Type>>,
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    guarantees: &Guarantees<C::Reference, C::Type>,
) -> Result<Evaluation<C::Type>, C::Error> {
    evaluate_comparison_within(
        left,
        right,
        plan,
        dialect,
        context,
        guarantees,
        &Cell::new(PATH_BUDGET),
        &mut ReadCache::default(),
    )
}

/// [`evaluate_comparison`] drawing on the path budget and the occurrence
/// cache of an enclosing pass.
#[expect(
    clippy::too_many_arguments,
    reason = "the inference environment shares its budget and occurrence cache with the enclosing pass"
)]
pub(super) fn evaluate_comparison_within<C: Context>(
    left: &Expr,
    right: &Expr,
    plan: Option<&crate::OperatorCoercions<C::Operator, C::Cast, C::Type>>,
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    guarantees: &Guarantees<C::Reference, C::Type>,
    budget: &Cell<u32>,
    cache: &mut ReadCache<C::Reference, C::Type>,
) -> Result<Evaluation<C::Type>, C::Error> {
    let mut state = State {
        dialect,
        context,
        guarantees,
        budget,
        cache,
        scope: cache::Scope::default(),
        depth: 0,
        facts: None,
        volatility: crate::Volatility::Immutable,
        last_volatility: crate::Volatility::Immutable,
        parsing: crate::raises::Parsing::default(),
        ordered: true,
    };
    let left_value = forward(&mut state, left)?;
    let right_value = forward(&mut state, right)?;
    comparison_reading(&mut state, (left, left_value), (right, right_value), plan)
}

pub(super) fn comparison_reading<C: Context>(
    state: &mut State<'_, C>,
    left: (&Expr, Evaluation<C::Type>),
    right: (&Expr, Evaluation<C::Type>),
    plan: Option<&crate::OperatorCoercions<C::Operator, C::Cast, C::Type>>,
) -> Result<Evaluation<C::Type>, C::Error> {
    match plan {
        Some(plan) => resolved::operator(state, plan, left.1, right.1, Some((left.0, right.0))),
        None if state.context.has_catalog() => {
            Ok(if left.1.always_raises() || right.1.always_raises() {
                Evaluation::raising(None, None)
            } else {
                Evaluation::unknown(None)
            })
        }
        None => {
            fold::comparison_values(state, left, &sqlparser::ast::BinaryOperator::Eq, right, true)
        }
    }
}

/// Evaluates occurrences with uncorrelated leave-one-out readings that can miss
/// correlated implications.
///
/// Flattened chain interiors combine uncorrelated child readings and may be
/// weaker than standalone evaluation.
///
/// Context-answered, skipped and depth-limited occurrences have no entry, nor
/// have the row constructors a row comparison reads field by field.
/// A zero correlation budget still collects leave-one-out readings.
///
/// # Errors
///
/// Returns the context's resolution error.
pub fn evaluate_with_facts<'expression, C: Context>(
    expression: &'expression Expr,
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    guarantees: &Guarantees<C::Reference, C::Type>,
    settings: EvaluationSettings,
) -> Result<ExpressionFacts<'expression, C::Type, C::Cast>, C::Error> {
    let budget = Cell::new(settings.correlation_budget);
    let mut facts = facts::Collector::new(settings);
    let mut state = State {
        dialect,
        context,
        guarantees,
        budget: &budget,
        cache: &mut ReadCache::default(),
        scope: cache::Scope::default(),
        depth: 0,
        facts: Some(&mut facts),
        volatility: crate::Volatility::Immutable,
        last_volatility: crate::Volatility::Immutable,
        parsing: crate::raises::Parsing::default(),
        ordered: true,
    };
    let mut evaluation = forward(&mut state, expression)?;
    if let Some(conversion) = state.context.root_conversion(expression)? {
        let volatility =
            state.last_volatility.max(crate::coercion_volatility(state.context, &conversion)?);
        evaluation = root_conversion(dialect, state.context, evaluation, &conversion)?;
        facts.update_root(expression, &evaluation, volatility);
    }
    Ok(facts.finish(expression, evaluation))
}

/// The most volatile function the cast `occurrence` of `operand` to
/// `data_type` runs when PostgreSQL pushes it into the array constructor
/// `operand`, its elements' own functions included, or `None` when the cast
/// is no pushed one.
pub(super) fn pushed_cast_volatility<C: Context>(
    occurrence: &Expr,
    operand: &Expr,
    data_type: &sqlparser::ast::DataType,
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
) -> Result<Option<crate::Volatility>, C::Error> {
    let mut facts = facts::Collector::new(EvaluationSettings::default());
    let mut state = State {
        dialect,
        context,
        guarantees: &Guarantees::new(),
        budget: &Cell::new(PATH_BUDGET),
        cache: &mut ReadCache::default(),
        scope: cache::Scope::default(),
        depth: 0,
        facts: Some(&mut facts),
        volatility: crate::Volatility::Immutable,
        last_volatility: crate::Volatility::Immutable,
        parsing: crate::raises::Parsing::default(),
        ordered: true,
    };
    Ok(arrays::pushed_cast(&mut state, occurrence, operand, data_type)?.map(|_| state.volatility))
}

/// [`evaluate`] drawing on the path budget of an enclosing pass.
pub(super) fn evaluate_within<C: Context>(
    expression: &Expr,
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    guarantees: &Guarantees<C::Reference, C::Type>,
    budget: &Cell<u32>,
    cache: &mut ReadCache<C::Reference, C::Type>,
) -> Result<Evaluation<C::Type>, C::Error> {
    let mut state = State {
        dialect,
        context,
        guarantees,
        budget,
        cache,
        scope: self::cache::Scope::default(),
        depth: 0,
        facts: None,
        volatility: crate::Volatility::Immutable,
        last_volatility: crate::Volatility::Immutable,
        parsing: crate::raises::Parsing::default(),
        ordered: true,
    };
    forward(&mut state, expression)
}

/// What the forward pass walks over: the dialect, the context, the guarantees
/// it meets at every node and the path budget it shares with the backward pass.
pub(super) struct State<'a, C: Context> {
    pub(super) dialect: &'a dyn EvalDialect<C>,
    pub(super) context: &'a mut C,
    pub(super) guarantees: &'a Guarantees<C::Reference, C::Type>,
    pub(super) budget: &'a Cell<u32>,
    pub(super) cache: &'a mut ReadCache<C::Reference, C::Type>,
    scope: cache::Scope,
    /// How deep the pass has walked, for the depth limit.
    pub(super) depth: u32,
    facts: Option<&'a mut facts::Collector<C::Type, C::Cast>>,
    volatility: crate::Volatility,
    last_volatility: crate::Volatility,
    /// What PostgreSQL may raise while it parses the node being read.
    parsing: crate::raises::Parsing,
    /// Whether the node being read records what PostgreSQL may raise in the
    /// order PostgreSQL parses it.
    ordered: bool,
}

impl<C: Context> State<'_, C> {
    /// The collation `operands` derive, clashing only where the dialect
    /// refuses two different explicit collations, a clash recorded for the
    /// node being read.
    pub(super) fn derived_collation<'o>(
        &mut self,
        operands: impl IntoIterator<Item = &'o Evaluation<C::Type>>,
    ) -> crate::scalar::Derived
    where
        C::Type: 'o,
    {
        let derived = self.row_collation(operands);
        self.parse(derived.mismatch.parsing());
        derived
    }

    /// The collation `operands` derive where they need not meet, as the
    /// fields of a row, so that no clash is recorded.
    pub(super) fn row_collation<'o>(
        &self,
        operands: impl IntoIterator<Item = &'o Evaluation<C::Type>>,
    ) -> crate::scalar::Derived
    where
        C::Type: 'o,
    {
        let derived = Evaluation::derived_collation(operands, self.context);
        if self.dialect.refuses_collation_mismatch() { derived } else { derived.admitted() }
    }

    /// Records what PostgreSQL may raise while it parses the node being
    /// read.
    pub(super) fn parse(&mut self, parsing: crate::raises::Parsing) {
        let recorded = core::mem::take(&mut self.parsing);
        self.parsing = if self.ordered { recorded.then(parsing) } else { recorded | parsing };
    }

    /// What `query`, nested in the node being read, can return, what
    /// PostgreSQL may raise while it parses the query recorded for the node.
    pub(super) fn query(
        &mut self,
        query: &sqlparser::ast::Query,
    ) -> Result<crate::QueryEvaluation<C::Type>, C::Error> {
        let mut evaluation = self.context.query(query, self.guarantees)?;
        self.parse(evaluation.take_parsing());
        Ok(evaluation)
    }

    /// An untyped literal read as `target`, what the reading raises recorded
    /// for the node being read where the dialect reads it while it parses.
    pub(super) fn reinterpret_unknown(
        &mut self,
        evaluation: Evaluation<C::Type>,
        target: Option<&crate::Type<C::Type>>,
    ) -> Evaluation<C::Type> {
        let (reading, parsing) = fold::read_unknown(evaluation, target, self.context);
        if self.dialect.resolves_operators_while_parsing() {
            self.parse(parsing);
        }
        reading
    }

    /// `value` converted as `coercion` plans, what reading an untyped literal
    /// raises recorded for the node being read as
    /// [`Self::reinterpret_unknown`] records it.
    pub(super) fn coerce(
        &mut self,
        value: Evaluation<C::Type>,
        coercion: &crate::Coercion<C::Cast, C::Type>,
        explicit: bool,
    ) -> Result<Evaluation<C::Type>, C::Error> {
        let (converted, parsing) = crate::coercion::read(self.context, value, coercion, explicit)?;
        if self.dialect.resolves_operators_while_parsing() {
            self.parse(parsing);
        }
        Ok(converted)
    }

    /// The refusal of a construct whose `inputs` PostgreSQL joins into no
    /// common type, where the dialect resolves the common type while it
    /// parses, recorded for the node being read. Without a catalog the
    /// inputs join as `COALESCE`'s do, and over a catalog that declines the
    /// common type, inputs in different type categories never join. The
    /// inputs are given in the order PostgreSQL joins them for `construct`.
    pub(super) fn no_common_type<'i>(
        &mut self,
        construct: &str,
        inputs: impl IntoIterator<Item = &'i Evaluation<C::Type>> + Clone,
    ) -> Option<Evaluation<C::Type>>
    where
        C::Type: 'i,
    {
        if !self.dialect.resolves_operators_while_parsing() {
            return None;
        }
        let sqlstate = if self.context.has_catalog() {
            crate::postgres::mismatched_categories(inputs.clone(), self.context)
                .then_some(pg::DATATYPE_MISMATCH)?
        } else {
            crate::postgres::join_refusal(inputs.clone(), self.context)?
        };
        let message = crate::refusal::common_type(construct, inputs, sqlstate, self.context);
        let refused = Evaluation::refused(None, sqlstate, message);
        self.parse(refused.parsing().clone());
        Some(refused)
    }

    /// `evaluation` read as a condition, an untyped literal read as `boolean`
    /// recorded for the node being read as [`Self::reinterpret_unknown`]
    /// records it, and a value of another built-in type or a domain over one
    /// refused where the dialect reads conditions while it parses, since no
    /// cast a user may create converts it to `boolean`. `construct` is what
    /// PostgreSQL calls the reader of the condition.
    pub(super) fn as_condition(
        &mut self,
        construct: &str,
        evaluation: Evaluation<C::Type>,
    ) -> Evaluation<C::Type> {
        let boolean = crate::Type::Builtin(sql_values::postgres::BuiltinType::Boolean);
        match evaluation.scalar(self.context) {
            ScalarType::UnknownLiteral => self.reinterpret_unknown(evaluation, Some(&boolean)),
            ScalarType::Boolean => evaluation,
            _ if crate::scalar::cast_target(evaluation.ty(), self.context).is_some()
                && self.dialect.resolves_operators_while_parsing() =>
            {
                let message = crate::refusal::condition(construct, evaluation.ty(), self.context);
                let refused = Evaluation::refused(boolean, pg::DATATYPE_MISMATCH, message);
                self.parse(refused.parsing().clone());
                refused
            }
            _ => crate::support::as_condition(evaluation, self.context),
        }
    }

    /// The refusal of `operand` on the right of `ANY` or `ALL` where it is a
    /// typed value of a built-in or enum type other than an array, where the
    /// dialect reads the operand's type while it parses, recorded for the
    /// node being read.
    pub(super) fn non_array_operand(
        &mut self,
        operand: &Evaluation<C::Type>,
    ) -> Option<Evaluation<C::Type>> {
        if !self.dialect.resolves_operators_while_parsing() || operand.is_untyped() {
            return None;
        }
        let scalar = operand.scalar(self.context);
        let builtin = crate::scalar::cast_target(operand.ty(), self.context);
        let array = match builtin {
            Some(builtin) => {
                crate::Type::<C::Type>::Builtin(builtin).element(self.context).is_some()
            }
            None => scalar != ScalarType::Enum,
        };
        if array {
            return None;
        }
        let boolean = crate::Type::Builtin(sql_values::postgres::BuiltinType::Boolean);
        let message = "op ANY/ALL (array) requires array on right side".into();
        let refused = Evaluation::refused(boolean, pg::WRONG_OBJECT_TYPE, Some(message));
        self.parse(refused.parsing().clone());
        Some(refused)
    }

    /// `expression` read as a condition, as [`Self::as_condition`] reads it.
    pub(super) fn condition(
        &mut self,
        construct: &str,
        expression: &Expr,
    ) -> Result<Evaluation<C::Type>, C::Error> {
        let evaluation = forward(self, expression)?;
        Ok(self.as_condition(construct, evaluation))
    }

    /// `term` read by a pass of its own under `guarantees`, what it raises
    /// while PostgreSQL parses it recorded for the node being read.
    pub(super) fn within(
        &mut self,
        term: &Expr,
        guarantees: &Guarantees<C::Reference, C::Type>,
    ) -> Result<Evaluation<C::Type>, C::Error> {
        let evaluation =
            evaluate_within(term, self.dialect, self.context, guarantees, self.budget, self.cache)?;
        self.parse(evaluation.parsing().clone());
        Ok(evaluation)
    }
}

/// The forward evaluation of one node, meeting its subject's guarantee.
#[cfg_attr(feature = "recursive-protection", recursive::recursive)]
fn forward<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
) -> Result<Evaluation<C::Type>, C::Error> {
    let original = expression;
    let expression = syntax::unnest(expression);
    if !state.cache.enabled() && state.facts.is_none() {
        let (evaluation, _) = forward_read(state, expression)?;
        state.parse(evaluation.parsing().clone());
        return Ok(evaluation);
    }
    let inherited_volatility =
        core::mem::replace(&mut state.volatility, crate::Volatility::Immutable);
    let (evaluation, recorded) = if state.cache.enabled() {
        cached_read(state, expression)?
    } else {
        forward_read(state, expression)?
    };
    state.parse(evaluation.parsing().clone());
    state.last_volatility = state.volatility;
    state.volatility = inherited_volatility.max(state.volatility);
    if recorded && let Some(facts) = state.facts.as_mut() {
        let mut occurrence = original;
        loop {
            facts.record(occurrence, &evaluation, state.last_volatility);
            if let Expr::Nested(inner) = occurrence {
                occurrence = inner;
            } else {
                break;
            }
        }
    }
    Ok(evaluation)
}

#[inline(never)]
fn cached_read<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
) -> Result<(Evaluation<C::Type>, bool), C::Error> {
    let inherited_scope =
        core::mem::replace(&mut state.scope, cache::Scope { deepest: state.depth, chain: false });
    let budget = state.budget.get();
    let address = facts::address(expression);
    let collecting = state.facts.is_some();
    let cached = state.cache.get(address, state.guarantees, budget, state.depth, collecting);
    let result = if let Some(reading) = cached {
        state.scope.deepest = state.depth + reading.depth;
        state.scope.chain = reading.chain;
        state.volatility = reading.volatility;
        state.budget.set(budget - reading.spent);
        (reading.evaluation.clone(), true)
    } else {
        let (evaluation, recorded) = forward_read(state, expression)?;
        if recorded && state.scope.deepest < DEPTH_LIMIT {
            state.cache.insert(
                address,
                cache::Reading {
                    guarantees: state.guarantees.clone(),
                    evaluation: evaluation.clone(),
                    budget,
                    spent: budget.saturating_sub(state.budget.get()),
                    depth: state.scope.deepest - state.depth,
                    chain: state.scope.chain,
                    collected: collecting,
                    volatility: state.volatility,
                },
            );
        }
        (evaluation, recorded)
    };
    state.scope.deepest = inherited_scope.deepest.max(state.scope.deepest);
    state.scope.chain |= inherited_scope.chain;
    Ok(result)
}

fn forward_read<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
) -> Result<(Evaluation<C::Type>, bool), C::Error> {
    if state.depth >= DEPTH_LIMIT {
        // Past the depth limit the node answers unknown, which is a safe
        // over-approximation.
        state.volatility = crate::Volatility::Volatile;
        return Ok((Evaluation::unknown(None), false));
    }
    if syntax::is_reference(expression) {
        return read_reference(state, expression);
    }
    read_expression(state, expression)
}

#[inline(never)]
fn read_reference<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
) -> Result<(Evaluation<C::Type>, bool), C::Error> {
    let Some(resolved) = state.context.reference(expression)? else {
        return read_expression(state, expression);
    };
    let mut evaluation = resolved.evaluation;
    evaluation.normalise(state.context);
    if let Some(guarantee) = state.guarantees.reference(&resolved.reference) {
        evaluation = evaluation.meet(guarantee);
        evaluation.normalise(state.context);
    }
    Ok((evaluation, true))
}

/// The reading of a node that is no reference, carrying what PostgreSQL may
/// raise while it parses the node and every node beneath it.
fn read_expression<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
) -> Result<(Evaluation<C::Type>, bool), C::Error> {
    let inherited = core::mem::take(&mut state.parsing);
    let ordered = core::mem::replace(
        &mut state.ordered,
        reads_in_parse_order(state.context.has_catalog(), expression),
    );
    let (evaluation, recorded) = read_node(state, expression)?;
    state.ordered = ordered;
    let mut parsing = core::mem::replace(&mut state.parsing, inherited);
    // An operator, a call or a name the reading gives no type may not exist.
    if state.dialect.resolves_operators_while_parsing()
        && evaluation.ty().is_none()
        && evaluation.may_raise()
        && !evaluation.parsing().refused
    {
        parsing = parsing.then(crate::raises::Parsing::unmodelled());
    }
    Ok((evaluation.after_parsing(parsing), recorded))
}

/// Whether reading `expression` records its refusals in the order PostgreSQL
/// meets them, so that the first one recorded is the one it reports.
fn reads_in_parse_order(catalog: bool, expression: &Expr) -> bool {
    let tuple = |expr: &Expr| matches!(syntax::unnest(expr), Expr::Tuple(_));
    match expression {
        Expr::BinaryOp { left, right, .. }
        | Expr::IsDistinctFrom(left, right)
        | Expr::IsNotDistinctFrom(left, right) => !(tuple(left) && tuple(right)),
        // PostgreSQL reads the type before the operand.
        Expr::Cast { data_type, .. } => !crate::postgres::refuses_modifier(data_type),
        // The catalog compares the members one by one, where PostgreSQL reads
        // those that are no column as one array.
        Expr::In { target: sqlparser::ast::InTarget::List(members), .. } => {
            !catalog || members.len() < 2
        }
        // The catalog joins the results of a `CASE` before its conditions.
        Expr::Case { .. } => !catalog,
        Expr::Function(call) => syntax::plain_arguments(call).is_some(),
        _ => true,
    }
}

fn read_node<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
) -> Result<(Evaluation<C::Type>, bool), C::Error> {
    let answer = state.context.expression(expression)?;
    let mut evaluation = if let Some(answer) = answer {
        if state.facts.is_some() {
            state.volatility =
                effects::skipped(state.dialect, state.context, expression, state.depth)?;
        }
        answer
    } else {
        // An error abandons the pass, so only the success path restores the
        // depth.
        state.depth += 1;
        let evaluation = evaluate_node(state, expression)?;
        state.depth -= 1;
        if state.facts.is_some() {
            state.volatility =
                state.volatility.max(effects::node(state.dialect, state.context, expression)?);
        }
        evaluation
    };
    evaluation.normalise(state.context);
    // Only an expression some guarantee is about pays for resolving the
    // names that key it.
    if !state.guarantees.names_expression(expression) {
        return Ok((evaluation, true));
    }
    meet_subject(state, expression, evaluation)
}

#[inline(never)]
fn meet_subject<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    evaluation: Evaluation<C::Type>,
) -> Result<(Evaluation<C::Type>, bool), C::Error> {
    let mut evaluation = match crate::support::subject(state.dialect, state.context, expression)? {
        Some(subject) => {
            match state.guarantees.get(&subject) {
                Some(guarantee) => evaluation.meet(guarantee),
                None => evaluation,
            }
        }
        None => evaluation,
    };
    evaluation.normalise(state.context);
    Ok((evaluation, true))
}

/// The forward evaluation of a non-reference, non-nested node, nested
/// expressions being unwound by [`forward`].
fn evaluate_node<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
) -> Result<Evaluation<C::Type>, C::Error> {
    if !state.dialect.resolves_operators_while_parsing() {
        return evaluate_resolvable(state, expression);
    }
    match state.context.parse_refusal(expression)? {
        Some(sqlstate) => evaluate_refused(state, expression, sqlstate),
        None => evaluate_resolvable(state, expression),
    }
}

/// The forward evaluation of a node the context refuses with `sqlstate`. Its
/// operands are still read, so that their refusals precede the node's.
#[inline(never)]
fn evaluate_refused<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    sqlstate: sqlstate::SqlState,
) -> Result<Evaluation<C::Type>, C::Error> {
    let worded = refused_operands(state, expression, sqlstate)?;
    let message = if state.parsing.refused {
        None
    } else {
        state.context.parse_refusal_message(expression)?.or(worded)
    };
    let refused = Evaluation::refused(None, sqlstate, message);
    state.parse(refused.parsing().clone());
    Ok(refused)
}

/// Reads the operands of `expression`, which the context refuses with
/// `sqlstate`, and words the refusal from their types where one operator is
/// refused. The operator itself is not read, since what it may raise is the
/// refusal.
fn refused_operands<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    sqlstate: sqlstate::SqlState,
) -> Result<Option<alloc::string::String>, C::Error> {
    use crate::refusal::{Refused, binary_operator, element_name, operand_name, prefix_operator};
    if let Some(comparison) = rows::compared(state.dialect, expression) {
        return rows::refused(state, expression, comparison, sqlstate);
    }
    if let Some((operand, subquery)) = crate::support::unread_subquery(state.dialect, expression) {
        // What it refuses is recorded for the node.
        let _ = functions::subquery_operands(state, operand, subquery)?;
        return Ok(None);
    }
    Ok(match Refused::of(expression) {
        Some(Refused::Binary(left, operator, right)) => {
            let left = forward(state, left)?;
            let right = forward(state, right)?;
            let context = &*state.context;
            binary_operator(
                sqlstate,
                operand_name(&left, context),
                &operator,
                operand_name(&right, context),
            )
        }
        Some(Refused::Quantified(left, operator, array)) => {
            let left = forward(state, left)?;
            let array = forward(state, array)?;
            // PostgreSQL looks the operator up once it has an array.
            if state.non_array_operand(&array).is_some() {
                return Ok(None);
            }
            let context = &*state.context;
            binary_operator(
                sqlstate,
                operand_name(&left, context),
                &operator,
                element_name(&array, context),
            )
        }
        Some(Refused::Prefix(operator, operand)) => {
            let operand = forward(state, operand)?;
            prefix_operator(sqlstate, operator, operand_name(&operand, state.context))
        }
        None => {
            evaluate_resolvable(state, expression)?;
            None
        }
    })
}

/// The forward evaluation of a node the context resolves.
fn evaluate_resolvable<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
) -> Result<Evaluation<C::Type>, C::Error> {
    if let Expr::UnaryOp { op: sqlparser::ast::UnaryOperator::Minus, expr } = expression
        && let Some(value) = fold::signed_literal(state, expr)
    {
        return Ok(value);
    }
    if let Expr::UnaryOp { op: sqlparser::ast::UnaryOperator::Plus, expr } = expression
        && syntax::signed_number(expr, false).is_some()
    {
        return fold::unary(state, sqlparser::ast::UnaryOperator::Plus, expr);
    }
    if let Some((operand, subquery)) = crate::support::unread_subquery(state.dialect, expression) {
        return functions::unread_subquery(state, operand, subquery);
    }
    if let Expr::Function(call) = expression
        && let Some(refused) = functions::refused_array_subquery(state, call)?
    {
        return Ok(refused);
    }
    if let Some(evaluation) = resolved::evaluate(state, expression)? {
        return Ok(evaluation);
    }
    match expression {
        Expr::Value(value) => Ok(literals::value(value)),
        Expr::Interval(interval) => Ok(literals::interval_literal(state, interval)),
        Expr::TypedString(typed) => literals::typed_literal(state, typed),
        Expr::UnaryOp { op, expr } => fold::unary(state, *op, expr),
        Expr::BinaryOp { left, op, right } => fold::binary(state, left, op, right),
        Expr::Cast { kind, expr, data_type, .. } => {
            literals::cast(state, expression, kind, expr, data_type)
        }
        Expr::Collate { expr, collation } => literals::collate(state, expr, collation),
        Expr::Function(call) => functions::call(state, call),
        Expr::Case { operand, conditions, else_result, .. } => {
            functions::case(state, operand.as_deref(), conditions, else_result.as_deref())
        }
        Expr::IsNull { expr, .. } => functions::is_null(state, expr, false),
        Expr::IsNotNull { expr, .. } => functions::is_null(state, expr, true),
        Expr::IsUnknown(expr) => functions::is_unknown(state, expr, false),
        Expr::IsNotUnknown(expr) => functions::is_unknown(state, expr, true),
        Expr::IsTrue(expr) => functions::is_true_false(state, expr, true, false),
        Expr::IsNotTrue(expr) => functions::is_true_false(state, expr, true, true),
        Expr::IsFalse(expr) => functions::is_true_false(state, expr, false, false),
        Expr::IsNotFalse(expr) => functions::is_true_false(state, expr, false, true),
        Expr::IsDistinctFrom(left, right) => functions::is_distinct(state, left, right, false),
        Expr::IsNotDistinctFrom(left, right) => functions::is_distinct(state, left, right, true),
        Expr::In { expr, target: InTarget::List(list), negated, .. } => {
            functions::in_list(state, expr, list, *negated)
        }
        Expr::In { expr, target: InTarget::Subquery(subquery), negated, .. } => {
            functions::in_subquery(state, expr, subquery, *negated)
        }
        Expr::In { expr, target: InTarget::Unnest(_) | InTarget::Table { .. }, .. } => {
            functions::in_relation(state, expr)
        }
        Expr::Between { expr, negated, low, high } => {
            fold::between(state, expr, low, high, *negated)
        }
        Expr::Like { kind: LikeKind::Like, expr, pattern, escape_char, .. }
        | Expr::ILike { expr, pattern, escape_char, .. } => {
            functions::like(state, expr, pattern, escape_char.as_deref(), false)
        }
        Expr::SimilarTo { expr, pattern, escape_char, .. } => {
            functions::like(state, expr, pattern, escape_char.as_deref(), true)
        }
        Expr::AnyOp { left, compare_op, right, .. } => {
            functions::any_all(state, left, compare_op, right, true)
        }
        Expr::AllOp { left, compare_op, right, .. } => {
            functions::any_all(state, left, compare_op, right, false)
        }
        Expr::Exists { subquery, negated } => functions::exists(state, subquery, *negated),
        Expr::Subquery(query) => functions::scalar_subquery(state, query),
        Expr::Array(array) => arrays::constructor(state, array),
        Expr::CompoundFieldAccess { root, access_chain } => field_access(state, root, access_chain),
        Expr::AtTimeZone { timestamp, time_zone } => {
            functions::at_time_zone(state, timestamp, time_zone)
        }
        _ => {
            if let Some(function) = state.dialect.syntax_call(expression) {
                functions::call(state, &function)
            } else if syntax::boolean_by_construction(expression) {
                Ok(Evaluation::unknown(crate::Type::Builtin(
                    sql_values::postgres::BuiltinType::Boolean,
                )))
            } else {
                Ok(Evaluation::unknown(None))
            }
        }
    }
}

fn field_access<C: Context>(
    state: &mut State<'_, C>,
    root: &Expr,
    access_chain: &[sqlparser::ast::AccessExpr],
) -> Result<Evaluation<C::Type>, C::Error> {
    let mut evaluation = forward(state, root)?;
    for access in access_chain {
        let sqlparser::ast::AccessExpr::Dot(Expr::Identifier(identifier)) = access else {
            return Ok(Evaluation::unknown(None));
        };
        let identity = evaluation
            .ty()
            .and_then(|ty| ty.composite_fields(state.context))
            .and_then(|fields| fields.iter().find(|(name, _)| name == &identifier.value))
            .map(|(_, identity)| identity.clone());
        let Some(identity) = identity else {
            return Ok(Evaluation::unknown(None));
        };
        evaluation = if evaluation.values().is_empty() {
            Evaluation::null(identity)
                .with_null(evaluation.may_be_null())
                .with_errors(evaluation.errors())
        } else {
            Evaluation::unknown(identity).with_errors(evaluation.errors())
        };
        evaluation.normalise(state.context);
    }
    Ok(evaluation)
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeSet;

    use sql_values::postgres::{BuiltinType, PgValue};
    use sqlparser::dialect::PostgreSqlDialect;
    use sqlstate::pg;

    use super::{
        super::{
            backward::implied,
            context::{Builtin, Callee, NullInput, Rows},
            domain::{Evaluation, Outcomes, Unlisted, Values},
            guarantees::Guarantees,
            scalar::{ScalarType, Type},
            test_context::{self, ColumnContext, read, read_default},
        },
        evaluate,
    };
    use crate::Raises;

    #[test]
    fn ordinary_chains_leave_lazy_reading_cache_disabled() {
        for sql in ["x > 3 AND x > 5", "x > 3 OR x > 5"] {
            let mut context = ColumnContext::new()
                .with_column("x", Evaluation::unknown(Type::Builtin(BuiltinType::Integer)));
            let mut cache = super::ReadCache::default();
            super::evaluate_within(
                &test_context::parse(sql),
                &PostgreSqlDialect {},
                &mut context,
                &Guarantees::new(),
                &core::cell::Cell::new(64),
                &mut cache,
            )
            .expect("context resolves");
            assert!(!cache.enabled(), "{sql}");
        }
    }

    #[test]
    fn integer_overflow_always_raises() {
        let evaluation = read(ColumnContext::new(), "2147483647 + 1");
        assert!(evaluation.always_raises());
    }

    #[test]
    fn division_by_zero_raises() {
        let evaluation = read(ColumnContext::new(), "1 / 0");
        assert!(evaluation.always_raises());
    }

    /// A text column cast to an array may hold a malformed array literal, and
    /// a well-formed literal is a value its `IS NULL` reads.
    #[test]
    fn an_array_cast_of_text_may_raise() {
        let context = ColumnContext::new().with_column(
            "t",
            Evaluation::new(
                Type::Builtin(BuiltinType::Text),
                true,
                Raises::Never,
                Values::Unlisted(Unlisted::any()),
            ),
        );
        assert!(read(context, "CAST(t AS INT[])").may_raise());
        let tested = read(ColumnContext::new(), "('{1,2}'::INT[]) IS NULL");
        assert!(tested.may_be_false() && !tested.always_raises());
    }

    #[test]
    fn integer_division_folds() {
        let evaluation = read(ColumnContext::new(), "7 / 2");
        assert_eq!(evaluation.constant(), Some(&PgValue::Integer(3)));
    }

    #[test]
    fn numeric_division_folds_at_scale() {
        let evaluation = read(ColumnContext::new(), "7.0 / 2");
        let constant = evaluation.constant().expect("a numeric division is a constant");
        let PgValue::Numeric(numeric) = constant else { panic!("the constant is numeric") };
        assert_eq!(numeric.to_string(), "3.5000000000000000");
    }

    #[test]
    fn a_left_deep_division_chain_folds_pairwise() {
        let evaluation = read(ColumnContext::new(), "8 / 4 / 2");
        assert_eq!(evaluation.constant(), Some(&PgValue::Integer(1)));
    }

    #[test]
    fn a_left_deep_concat_chain_folds_pairwise() {
        let evaluation = read(ColumnContext::new(), "'a' || 'b' || 'c'");
        assert_eq!(evaluation.constant(), Some(&PgValue::Text("abc".to_string())));
    }

    #[test]
    fn a_comparison_inside_an_additive_spine_stops_the_walk() {
        let context = ColumnContext::new().with_column(
            "x",
            Evaluation::new(
                Type::Builtin(BuiltinType::Integer),
                true,
                Raises::Never,
                Values::Unlisted(Unlisted::any()),
            ),
        );
        // PostgreSQL has no `+` for booleans, so the pair raises
        let evaluation = read(context, "(x < 5) + 3");
        assert!(evaluation.may_raise());
    }

    #[test]
    fn arithmetic_with_an_untyped_side_keeps_the_unknown_reading() {
        let context = ColumnContext::new().with_column("x", Evaluation::unknown(None));
        let evaluation = read(context, "x + 1");
        assert!(evaluation.is_uninformative());
    }

    #[test]
    fn a_concat_with_an_untyped_side_keeps_the_unknown_reading() {
        let context = ColumnContext::new().with_column("x", Evaluation::unknown(None));
        let evaluation = read(context, "x || 'a'");
        assert!(evaluation.is_uninformative());
    }

    #[test]
    fn date_adding_a_listed_numeric_shift_cannot_fold() {
        let date = Evaluation::new(
            Type::Builtin(BuiltinType::Date),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Date(
                sql_values::postgres::parse_date("2000-01-01").unwrap(),
            )])),
        );
        let days = Evaluation::new(
            Type::Builtin(BuiltinType::Integer),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Numeric(
                sql_values::postgres::PgNumeric::from(3),
            )])),
        );
        let context = ColumnContext::new().with_column("d", date).with_column("n", days);
        // A numeric shift stands for the same day count but cannot be folded
        // against a listed date, so the shift stays open
        let evaluation = read(context, "d + n");
        assert_eq!(evaluation.scalar(&ColumnContext::new()), ScalarType::Date);
        assert!(matches!(evaluation.values(), Values::Unlisted(_)));
    }

    #[test]
    fn concat_operator_with_null_is_always_null() {
        let evaluation = read(ColumnContext::new(), "'a' || NULL");
        assert!(evaluation.is_always_null());
    }

    /// An array holding a non-constant member keeps its type and leaves its
    /// values unlisted.
    #[test]
    fn an_array_with_a_non_constant_member_is_unlisted() {
        let evaluation = read(
            ColumnContext::new()
                .with_column("x", Evaluation::unknown(Type::Builtin(BuiltinType::Text))),
            "ARRAY[x]",
        );
        assert_eq!(
            evaluation.ty(),
            Type::Builtin(BuiltinType::Text).array(&ColumnContext::new()).as_ref()
        );
        assert!(!matches!(evaluation.values(), Values::Listed(_)));
    }

    #[test]
    fn concat_call_skips_nulls() {
        let mut callee =
            test_context::builtin_callee(Builtin::Concat, Type::Builtin(BuiltinType::Text));
        callee.null_input = NullInput::CalledOnNull(Vec::new());
        let evaluation =
            read(ColumnContext::new().with_callee("concat", callee), "concat('a', NULL)");
        assert_eq!(evaluation.constant(), Some(&PgValue::Text("a".to_string())));
    }

    #[test]
    fn nullif_equal_arguments_is_null() {
        let evaluation = read(ColumnContext::new(), "nullif(1, 1)");
        assert!(evaluation.is_always_null());
    }

    #[test]
    fn or_with_null_keeps_the_truth() {
        let evaluation = read(ColumnContext::new(), "true OR NULL");
        assert!(evaluation.may_be_true());
        assert!(!evaluation.may_be_false());
        assert!(!evaluation.may_be_null());
    }

    #[test]
    fn and_with_null_keeps_the_falsity() {
        let evaluation = read(ColumnContext::new(), "false AND NULL");
        assert!(evaluation.may_be_false());
        assert!(!evaluation.may_be_true());
        assert!(!evaluation.may_be_null());
    }

    #[test]
    fn case_skips_the_null_condition() {
        let evaluation = read(ColumnContext::new(), "CASE WHEN NULL THEN 1 ELSE 2 END");
        assert_eq!(evaluation.constant(), Some(&PgValue::Integer(2)));
    }

    /// A context with an integer `id`, nullable when `null`.
    fn id_column(null: bool) -> ColumnContext {
        let id = Type::Builtin(BuiltinType::Integer);
        let values = Values::Unlisted(super::super::domain::Unlisted::any());
        ColumnContext::new().with_column("id", Evaluation::new(id, null, Raises::Never, values))
    }

    #[test]
    fn not_in_a_null_member_never_true() {
        let evaluation = read(id_column(true), "id NOT IN (1, NULL)");
        assert!(!evaluation.may_be_true());
    }

    #[test]
    fn in_a_null_member_never_true() {
        let evaluation = read(id_column(true), "id IN (NULL)");
        assert!(!evaluation.may_be_true());
    }

    #[test]
    fn equality_with_null_is_always_null() {
        let evaluation = read(id_column(true), "id = NULL");
        assert!(evaluation.is_always_null());
    }

    #[test]
    fn is_null_of_a_never_null_column_is_false() {
        let evaluation = read(id_column(false), "id IS NULL");
        assert!(evaluation.may_be_false());
        assert!(!evaluation.may_be_true());
    }

    #[test]
    fn standard_concat_stays_unknown() {
        let evaluation = read_default(ColumnContext::new(), "'a' || 'b'");
        let Values::Unlisted(unlisted) = evaluation.values() else { panic!("stays unlisted") };
        assert_eq!(unlisted.length.high, core::ops::Bound::Unbounded);
        assert!(unlisted.excluded.is_empty());
    }

    #[test]
    fn standard_arithmetic_stays_unknown() {
        let evaluation = read_default(ColumnContext::new(), "1 + 2");
        assert!(
            evaluation.values().is_empty() || {
                matches!(evaluation.values(), Values::Unlisted(_))
            }
        );
    }

    #[test]
    fn standard_comparison_of_boolean_literals() {
        let evaluation = read_default(ColumnContext::new(), "1 = 2");
        assert!(evaluation.may_be_false());
        assert!(!evaluation.may_be_true());
        assert!(!evaluation.may_be_null());
    }

    #[test]
    fn standard_division_by_zero_may_be_null_and_may_raise() {
        let evaluation = read_default(ColumnContext::new(), "1 / 0");
        assert!(evaluation.may_be_null());
        assert!(evaluation.may_raise());
    }

    #[test]
    fn standard_modulo_by_zero_may_be_null_and_may_raise() {
        let evaluation = read_default(ColumnContext::new(), "1 % 0");
        assert!(evaluation.may_be_null());
        assert!(evaluation.may_raise());
    }

    #[test]
    fn standard_arithmetic_may_raise_and_folds_nothing() {
        let evaluation = read_default(ColumnContext::new(), "1 + 2");
        assert!(evaluation.may_raise());
        assert!(!evaluation.may_be_null());
        assert!(
            evaluation.values().is_empty() || matches!(evaluation.values(), Values::Unlisted(_))
        );
    }

    #[test]
    fn standard_division_by_a_certain_divisor_stays_strict() {
        let evaluation = read_default(ColumnContext::new(), "1 / 2");
        assert!(!evaluation.may_be_null());
        assert!(evaluation.may_raise());
    }

    #[test]
    fn standard_text_literal_against_a_number_stays_unknown() {
        let evaluation = read_default(ColumnContext::new(), "'1' = 1");
        assert!(evaluation.may_be_true());
        assert!(evaluation.may_be_false());
    }

    #[test]
    fn standard_text_literals_compare_unknown() {
        let evaluation = read_default(ColumnContext::new(), "'a' = 'A'");
        assert!(evaluation.may_be_true());
        assert!(evaluation.may_be_false());
    }

    #[test]
    fn standard_boolean_literals_compare_by_value() {
        let evaluation = read_default(ColumnContext::new(), "true = false");
        assert!(evaluation.may_be_false());
        assert!(!evaluation.may_be_true());
        assert!(!evaluation.may_be_null());
    }

    #[test]
    fn standard_date_literals_compare_unknown() {
        let evaluation =
            read_default(ColumnContext::new(), "DATE '2026-01-01' < DATE '2026-01-02'");
        assert!(evaluation.may_be_true());
        assert!(evaluation.may_be_false());
    }

    #[test]
    fn a_called_on_null_callee_keeps_the_values() {
        let strict = test_context::strict_callee(Type::Builtin(BuiltinType::Text));
        let called_on_null =
            Callee { null_input: NullInput::CalledOnNull(Vec::new()), token: 1, ..strict.clone() };
        let context =
            ColumnContext::new().with_callee("f", strict).with_callee("f", called_on_null);
        let evaluation = read(context, "f(NULL)");
        assert!(evaluation.may_be_null());
        assert!(!evaluation.is_always_null());
    }

    #[test]
    fn a_builtin_folds_only_when_every_callee_folds() {
        let mut folding = test_context::strict_callee(Type::Builtin(BuiltinType::Integer));
        folding.builtin = Some(Builtin::Length);
        let opaque = test_context::strict_callee(Type::Builtin(BuiltinType::Integer));
        let context =
            ColumnContext::new().with_callee("length", folding).with_callee("length", opaque);
        let evaluation = read(context, "length('abc')");
        assert!(evaluation.constant().is_none());
        assert!(evaluation.may_be_null());
    }

    #[test]
    fn a_builtin_still_folds_with_equal_callees() {
        let mut folding = test_context::strict_callee(Type::Builtin(BuiltinType::Integer));
        folding.builtin = Some(Builtin::Length);
        let mut equal = test_context::strict_callee(Type::Builtin(BuiltinType::Integer));
        equal.builtin = Some(Builtin::Length);
        equal.token = 1;
        let context =
            ColumnContext::new().with_callee("length", folding).with_callee("length", equal);
        let evaluation = read(context, "length('abc')");
        assert_eq!(evaluation.constant(), Some(&PgValue::Integer(3)));
    }

    #[test]
    fn an_all_over_a_null_member_is_null_when_it_equals_the_rest() {
        let context = ColumnContext::new().with_column(
            "x",
            Evaluation::new(
                Type::Builtin(BuiltinType::Integer),
                false,
                Raises::Never,
                Values::Listed(alloc::collections::BTreeSet::from([PgValue::Integer(1)])),
            ),
        );
        let evaluation = read(context, "x = ALL (ARRAY[1, NULL])");
        assert!(evaluation.is_always_null());
    }

    #[test]
    fn an_all_over_a_null_member_is_null_when_some_value_equals_the_rest() {
        let context = ColumnContext::new().with_column(
            "x",
            Evaluation::new(
                Type::Builtin(BuiltinType::Integer),
                false,
                Raises::Never,
                Values::Listed(alloc::collections::BTreeSet::from([
                    PgValue::Integer(1),
                    PgValue::Integer(2),
                ])),
            ),
        );
        let evaluation = read(context, "x = ALL (ARRAY[1, NULL])");
        assert!(evaluation.may_be_null());
        assert!(evaluation.may_be_false());
        assert!(!evaluation.may_be_true());
    }

    /// A possibly empty subquery reads `FALSE` to `ANY` and `TRUE` to `ALL`
    /// on its empty rows, past what the rows it returns read.
    #[test]
    fn a_quantifier_over_a_sometimes_empty_result_takes_its_empty_reading() {
        let column = |value: i64| {
            Evaluation::new(
                Type::Builtin(BuiltinType::Integer),
                false,
                Raises::Never,
                Values::Listed(BTreeSet::from([PgValue::Integer(value)])),
            )
        };
        // `1 = ANY` and `2 = ALL` over the member `1` alone read the
        // opposite of the empty reading.
        for (x, sql) in [(1, "x = ANY (SELECT v FROM q)"), (2, "x = ALL (SELECT v FROM q)")] {
            let context = ColumnContext::new()
                .with_column("x", column(x))
                .with_query(Rows { none: true, one: true, many: true }, column(1));
            let evaluation = read(context, sql);
            assert!(evaluation.may_be_true(), "{sql}");
            assert!(evaluation.may_be_false(), "{sql}");
            assert!(!evaluation.may_be_null(), "{sql}");
        }
    }

    #[test]
    fn an_any_over_a_null_member_is_null_when_it_is_apart() {
        let context = ColumnContext::new().with_column(
            "x",
            Evaluation::new(
                Type::Builtin(BuiltinType::Integer),
                false,
                Raises::Never,
                Values::Listed(alloc::collections::BTreeSet::from([PgValue::Integer(2)])),
            ),
        );
        let evaluation = read(context, "x = ANY (ARRAY[1, NULL])");
        assert!(evaluation.is_always_null());
    }

    #[test]
    fn alternative_callee_bodies_join_their_answers() {
        let callee = test_context::strict_callee(Type::Builtin(BuiltinType::Text));
        let other = Callee { token: 1, ..callee.clone() };
        let context = ColumnContext::new()
            .with_callee("f", callee)
            .with_callee("f", other)
            .with_body(
                0,
                Evaluation::known(PgValue::Text("x".into()), Type::Builtin(BuiltinType::Text)),
            )
            .with_body(
                1,
                Evaluation::known(PgValue::Text("y".into()), Type::Builtin(BuiltinType::Text)),
            );
        let evaluation = read(context, "f('a')");
        assert!(evaluation.may_be(&PgValue::Text("x".into())));
        assert!(evaluation.may_be(&PgValue::Text("y".into())));
        assert!(!evaluation.is_always_null());
    }

    fn always(sql: &str, value: &PgValue) {
        let evaluation = read(ColumnContext::new(), sql);
        assert_eq!(evaluation.constant(), Some(value));
    }

    #[test]
    fn a_null_operand_reads_the_null_outcome_of_is_true() {
        assert!(read(ColumnContext::new(), "(NULL) IS TRUE").may_be_false());
        always("(NULL) IS NOT TRUE", &PgValue::Boolean(true));
        assert!(read(ColumnContext::new(), "(NULL) IS FALSE").may_be_false());
        always("(NULL) IS NOT FALSE", &PgValue::Boolean(true));
    }

    #[test]
    fn distinct_from_reads_the_null_rows() {
        always("NULL IS DISTINCT FROM 1", &PgValue::Boolean(true));
        always("NULL IS NOT DISTINCT FROM 1", &PgValue::Boolean(false));
        always("NULL IS DISTINCT FROM NULL", &PgValue::Boolean(false));
        always("NULL IS NOT DISTINCT FROM NULL", &PgValue::Boolean(true));
    }

    #[test]
    fn a_date_plus_days_folds_to_a_date() {
        let evaluation = read(ColumnContext::new(), "DATE '2026-01-01' + 5");
        assert_eq!(evaluation.scalar(&ColumnContext::new()), ScalarType::Date);
        assert!(evaluation.constant().is_some());
        assert!(!evaluation.may_be_null());
    }

    #[test]
    fn an_integer_product_folds() {
        always("5 * 3", &PgValue::Integer(15));
    }

    #[test]
    fn a_bounded_varchar_cast_truncates_the_value() {
        always("'abcdef'::varchar(3)", &PgValue::Text("abc".to_string()));
    }

    #[test]
    fn a_boolean_cast_to_text_spells_the_word() {
        always("true::text", &PgValue::Text("true".to_string()));
        always("false::text", &PgValue::Text("false".to_string()));
    }

    #[test]
    fn a_text_cast_to_an_integer_folds() {
        always("'123'::int", &PgValue::Integer(123));
    }

    #[test]
    fn a_numeric_typmod_rounds_to_the_scale() {
        let evaluation = read(ColumnContext::new(), "1.9999::numeric(10, 4)");
        assert_eq!(evaluation.scalar(&ColumnContext::new()), ScalarType::Numeric);
        assert!(evaluation.constant().is_some());
    }

    #[test]
    fn a_coalesce_past_the_nulls_folds_to_the_next_value() {
        always("coalesce(null, null, 5)", &PgValue::Integer(5));
    }

    #[test]
    fn a_coalesce_of_a_constant_folds_to_it() {
        always("coalesce(5, 6)", &PgValue::Integer(5));
    }

    #[test]
    fn a_coalesce_of_all_nulls_may_be_null() {
        let evaluation = read(ColumnContext::new(), "coalesce(null, null)");
        assert!(evaluation.may_be_null());
    }

    #[test]
    fn a_greatest_folds_to_the_maximum() {
        always("greatest(1, 9)", &PgValue::Integer(9));
    }

    #[test]
    fn a_least_folds_to_the_minimum() {
        always("least(9, 1)", &PgValue::Integer(1));
    }

    #[test]
    fn date_literals_compare_by_order() {
        assert!(read(ColumnContext::new(), "DATE '2026-01-01' < DATE '2026-01-02'").may_be_true());
    }

    #[test]
    fn integer_literals_compare_by_value() {
        always("1 = 2", &PgValue::Boolean(false));
        always("1 < 2", &PgValue::Boolean(true));
    }

    use sqlparser::{
        ast::{BinaryOperator, Expr, Ident, UnaryOperator, Value, ValueWithSpan},
        tokenizer::Span,
    };

    /// The boolean column `name` as a read expression.
    fn column(name: &str) -> Expr {
        Expr::Identifier(Ident::new(name.to_string()))
    }

    fn boolean_unknown() -> Evaluation {
        Evaluation::new(
            Type::Builtin(BuiltinType::Boolean),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
    }

    fn integer_unknown() -> Evaluation {
        Evaluation::new(
            Type::Builtin(BuiltinType::Integer),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
    }

    fn number(token: &str) -> Expr {
        Expr::Value(ValueWithSpan {
            value: Value::Number(token.to_string(), false),
            span: Span::empty(),
        })
    }

    /// The smallest nesting depth that overflows a 2 MiB stack in a
    /// recursive implementation holding one `Evaluation` per frame, measured
    /// by descending a recursive stack with that frame.
    const DEPTH: usize = 5_672;

    /// Runs `evaluate` on a 2 MiB thread and returns its result. The deep
    /// expression is leaked: a left-nested tree's recursive destructor would
    /// itself overflow the small stack, so it must not run there.
    fn on_small_stack(expression: Expr, mut context: ColumnContext) -> Evaluation {
        std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(move || {
                let result =
                    evaluate(&expression, &PostgreSqlDialect {}, &mut context, &Guarantees::new());
                std::mem::forget(expression);
                result
            })
            .expect("the thread starts")
            .join()
            .expect("the thread keeps the stack small")
            .expect("the context resolves")
    }

    #[test]
    fn a_5_672_term_and_or_or_chain_evaluates_on_a_small_stack() {
        for op in [BinaryOperator::And, BinaryOperator::Or] {
            let terms = DEPTH;
            let mut expression = column("c0");
            for i in 1..terms {
                expression = Expr::BinaryOp {
                    left: Box::new(expression),
                    op: op.clone(),
                    right: Box::new(column(&format!("c{i}"))),
                };
            }
            let mut context = ColumnContext::new();
            for i in 0..terms {
                context = context.with_column(&format!("c{i}"), boolean_unknown());
            }
            let evaluation = on_small_stack(expression, context);
            assert!(evaluation.may_be_true(), "{op}");
            assert!(evaluation.may_be_false(), "{op}");
            assert!(evaluation.may_be_null(), "{op}");
        }
    }

    #[test]
    fn a_5_672_nested_nots_evaluate_on_a_small_stack() {
        let mut expression = column("x");
        for _ in 0..DEPTH {
            expression = Expr::UnaryOp { op: UnaryOperator::Not, expr: Box::new(expression) };
        }
        let evaluation =
            on_small_stack(expression, ColumnContext::new().with_column("x", boolean_unknown()));
        assert!(!evaluation.is_impossible());
        assert!(evaluation.may_be_true());
        assert!(evaluation.may_be_null());
    }

    #[test]
    fn a_5_672_nested_parentheses_evaluate_on_a_small_stack() {
        let mut expression = column("x");
        for _ in 0..DEPTH {
            expression = Expr::Nested(Box::new(expression));
        }
        let evaluation =
            on_small_stack(expression, ColumnContext::new().with_column("x", boolean_unknown()));
        assert!(evaluation.may_be_true());
        assert!(evaluation.may_be_null());
    }

    #[test]
    fn a_5_672_nested_additions_evaluate_on_a_small_stack() {
        let one = number("1");
        let mut expression = column("x");
        for _ in 0..DEPTH {
            expression = Expr::BinaryOp {
                left: Box::new(expression),
                op: BinaryOperator::Plus,
                right: Box::new(one.clone()),
            };
        }
        let evaluation =
            on_small_stack(expression, ColumnContext::new().with_column("x", integer_unknown()));
        assert!(!evaluation.is_impossible());
        assert_eq!(evaluation.constant(), None);
    }

    #[test]
    fn a_5_672_nested_negations_evaluate_on_a_small_stack() {
        let mut expression = column("x");
        for _ in 0..DEPTH {
            expression = Expr::UnaryOp { op: UnaryOperator::Minus, expr: Box::new(expression) };
        }
        let evaluation =
            on_small_stack(expression, ColumnContext::new().with_column("x", integer_unknown()));
        assert!(!evaluation.is_impossible());
        assert_eq!(evaluation.constant(), None);
    }

    /// A setting declared `UUID` holds a canonical rendering, so a context
    /// that knows it answers the cast as never raising, whatever its
    /// unknown operands would raise.
    #[test]
    fn a_node_the_context_answers_reads_as_the_answer() {
        let cast = "NULLIF(current_setting('app.installation_id', true), '')::UUID";
        assert!(read(ColumnContext::new(), cast).may_raise());
        let answered = || {
            ColumnContext::new().with_expression(
                cast,
                Evaluation::unknown(Type::Builtin(BuiltinType::Uuid))
                    .with_null(false)
                    .with_raises(Raises::Never),
            )
        };
        assert!(!read(answered(), cast).may_raise());
        let tested = read(answered(), &format!("({cast}) IS NULL"));
        assert!(!tested.may_be_true() && tested.may_be_false() && !tested.may_raise());
    }

    /// A guarantee the backward pass keys on an answered node narrows a
    /// later read of the same node.
    #[test]
    fn an_answered_node_meets_its_guarantee() {
        let context = || {
            ColumnContext::new()
                .with_callee("f", test_context::strict_callee(Type::Builtin(BuiltinType::Text)))
                .with_expression(
                    "f()",
                    Evaluation::unknown(Type::Builtin(BuiltinType::Text))
                        .with_raises(Raises::Never),
                )
        };
        let guarantees = implied(
            &test_context::parse("f() IS NOT NULL"),
            Outcomes::TRUE,
            &PostgreSqlDialect {},
            &mut context(),
            &Guarantees::new(),
        )
        .expect("the context resolves");
        let read = evaluate(
            &test_context::parse("f()"),
            &PostgreSqlDialect {},
            &mut context(),
            &guarantees,
        )
        .expect("the context resolves");
        assert!(!read.may_be_null() && !read.may_raise());
    }

    struct CatalogContext {
        labels: Vec<String>,
        checks: usize,
        fields: Vec<(String, Type<u32>)>,
        catalog: bool,
    }

    impl crate::Context for CatalogContext {
        type Reference = String;
        type Type = u32;
        type Operator = core::convert::Infallible;
        type Function = core::convert::Infallible;
        type Cast = core::convert::Infallible;
        type OperatorFamily = core::convert::Infallible;
        type Error = core::convert::Infallible;

        fn has_catalog(&self) -> bool {
            self.catalog
        }

        fn reference(
            &mut self,
            expression: &Expr,
        ) -> Result<Option<crate::Resolved<String, u32>>, Self::Error> {
            let Expr::Identifier(identifier) = expression else { return Ok(None) };
            if matches!(identifier.value.as_str(), "null_record" | "raising_record") {
                return Ok(Some(crate::Resolved {
                    reference: identifier.value.clone(),
                    evaluation: if identifier.value == "null_record" {
                        Evaluation::null(Type::Catalog(4))
                    } else {
                        Evaluation::raising(Type::Catalog(4), None)
                    },
                }));
            }
            let identity = match identifier.value.as_str() {
                "mood" => Type::Catalog(1),
                "positive" => Type::Catalog(2),
                "record" => Type::Catalog(4),
                _ => return Ok(None),
            };
            Ok(Some(crate::Resolved {
                reference: identifier.value.clone(),
                evaluation: Evaluation::new(
                    identity,
                    false,
                    Raises::Never,
                    Values::Unlisted(Unlisted::any()),
                ),
            }))
        }

        fn callees(
            &mut self,
            _: &sqlparser::ast::Function,
        ) -> Result<Vec<Callee<u32>>, Self::Error> {
            Ok(Vec::new())
        }

        fn data_type(&self, data_type: &sqlparser::ast::DataType) -> Option<Type<u32>> {
            if let sqlparser::ast::DataType::Custom(name, _) = data_type {
                match name.to_string().as_str() {
                    "mood" => return Some(Type::Catalog(1)),
                    "positive" => return Some(Type::Catalog(2)),
                    _ => {}
                }
            }
            crate::builtin_type(data_type).map(Type::Builtin)
        }

        fn enum_labels(&self, handle: &u32) -> Option<&[String]> {
            (*handle == 1).then_some(self.labels.as_slice())
        }

        fn domain_base(&self, handle: &u32) -> Option<Type<u32>> {
            (*handle == 2).then_some(Type::Builtin(BuiltinType::Integer))
        }

        fn composite_fields(&self, handle: &u32) -> Option<&[(String, Type<u32>)]> {
            (*handle == 4).then_some(self.fields.as_slice())
        }

        fn array_element(&self, handle: &u32) -> Option<Type<u32>> {
            (*handle == 3).then_some(Type::Catalog(1))
        }

        fn array_type(&self, element: &Type<u32>) -> Option<Type<u32>> {
            (*element == Type::Catalog(1)).then_some(Type::Catalog(3))
        }

        fn cast_checks(&mut self, handle: &u32) -> Result<bool, Self::Error> {
            Ok(*handle == 2)
        }

        fn checked_cast(
            &mut self,
            handle: &u32,
            converted: Evaluation<u32>,
        ) -> Result<Evaluation<u32>, Self::Error> {
            assert_eq!(*handle, 2);
            self.checks += 1;
            Ok(match converted.constant() {
                Some(PgValue::Integer(value)) if *value > 0 => converted,
                _ => Evaluation::raising(Type::Catalog(*handle), Some(pg::CHECK_VIOLATION)),
            })
        }
    }

    fn catalog_context() -> CatalogContext {
        CatalogContext {
            labels: vec!["sad".into(), "happy".into()],
            checks: 0,
            fields: vec![("mood".into(), Type::Catalog(1)), ("positive".into(), Type::Catalog(2))],
            catalog: false,
        }
    }

    fn catalog_read(context: &mut CatalogContext, expression: &str) -> Evaluation<u32> {
        evaluate(
            &test_context::parse(expression),
            &PostgreSqlDialect {},
            context,
            &Guarantees::new(),
        )
        .unwrap()
    }

    #[test]
    fn catalog_enum_references_are_normalised_before_restriction() {
        let mut context = catalog_context();
        let evaluation = catalog_read(&mut context, "mood");
        assert_eq!(evaluation.ty(), Some(&Type::Catalog(1)));
        assert!(evaluation.may_be(&PgValue::Text("happy".into())));
        assert!(!evaluation.may_be(&PgValue::Text("missing".into())));
        let guarantees = implied(
            &test_context::parse("mood = 'happy'"),
            Outcomes::TRUE,
            &PostgreSqlDialect {},
            &mut context,
            &Guarantees::new(),
        )
        .unwrap();
        let restricted = evaluate(
            &test_context::parse("mood"),
            &PostgreSqlDialect {},
            &mut context,
            &guarantees,
        )
        .unwrap();
        assert_eq!(restricted.ty(), Some(&Type::Catalog(1)));
        assert_eq!(restricted.constant(), Some(&PgValue::Text("happy".into())));
    }

    #[test]
    fn domain_casts_check_converted_values_and_keep_identity() {
        let mut context = catalog_context();
        let converted = catalog_read(&mut context, "'7'::positive");
        assert_eq!(converted.ty(), Some(&Type::Catalog(2)));
        assert_eq!(converted.constant(), Some(&PgValue::Integer(7)));
        assert_eq!(context.checks, 1);
        assert!(catalog_read(&mut context, "'-1'::positive").always_raises());
        let joined = catalog_read(&mut context, "coalesce('7'::positive, '8'::positive)");
        assert_eq!(joined.ty(), Some(&Type::Catalog(2)));
    }

    #[test]
    fn catalog_arrays_preserve_their_element_identity() {
        let mut context = catalog_context();
        for expression in [
            "ARRAY['happy'::mood]",
            "ARRAY['happy']::mood[]",
            "ARRAY['happy'::mood] || ARRAY['sad'::mood]",
        ] {
            let array = catalog_read(&mut context, expression);
            assert_eq!(array.ty(), Some(&Type::Catalog(3)));
            assert_eq!(array.ty().and_then(|ty| ty.element(&context)), Some(Type::Catalog(1)));
        }
    }

    #[test]
    fn composite_fields_keep_catalog_identity() {
        let mut context = catalog_context();
        let mood = catalog_read(&mut context, "(record).mood");
        assert_eq!(mood.ty(), Some(&Type::Catalog(1)));
        assert!(mood.may_be_null());
        assert!(!mood.may_be(&PgValue::Text("missing".into())));
        let positive = catalog_read(&mut context, "(record).positive");
        assert_eq!(positive.ty(), Some(&Type::Catalog(2)));
    }

    #[test]
    fn checked_array_elements_remain_runtime_casts() {
        let mut context = catalog_context();
        for expression in ["ARRAY[5]::positive[]", "ARRAY[[5]]::positive[][]"] {
            assert!(
                super::literals::checks_at_run_time(
                    &mut context,
                    &test_context::parse(expression),
                )
                .unwrap(),
                "{expression}",
            );
        }
        assert!(
            !super::literals::checks_at_run_time(
                &mut context,
                &test_context::parse("'{5}'::positive[]"),
            )
            .unwrap(),
        );
    }
    #[test]
    fn null_composite_fields_preserve_nullness_and_identity() {
        let mut context = catalog_context();
        let field = catalog_read(&mut context, "(null_record).mood");
        assert_eq!(field.ty(), Some(&Type::Catalog(1)));
        assert!(field.values().is_empty() && field.may_be_null());
        assert!(!field.may_raise());
        let raising = catalog_read(&mut context, "(raising_record).mood");
        assert_eq!(raising.ty(), Some(&Type::Catalog(1)));
        assert!(raising.always_raises());
    }

    #[test]
    fn unresolved_fields_and_catalog_names_remain_unknown() {
        let mut context = catalog_context();
        for expression in ["(record).missing", "(record)[1]", "missing", "f()"] {
            let result = catalog_read(&mut context, expression);
            assert_eq!(result.ty(), None, "{expression}");
            assert!(result.may_be_null(), "{expression}");
            assert!(result.may_raise(), "{expression}");
        }
        context.catalog = true;
        let cast = catalog_read(&mut context, "'7'::missing");
        assert_eq!(cast.ty(), None);
        assert!(cast.may_raise());
        assert_eq!(cast.constant(), None);
        let positive = catalog_read(&mut context, "positive");
        assert_eq!(positive.ty(), Some(&Type::Catalog(2)));
        assert!(positive.may_be(&PgValue::Integer(7)));
    }

    #[test]
    fn unresolved_catalog_comparison_propagates_operand_errors() {
        let mut context = catalog_context();
        context.catalog = true;
        let result = super::evaluate_comparison(
            &test_context::parse("raising_record"),
            &test_context::parse("1"),
            None,
            &PostgreSqlDialect {},
            &mut context,
            &Guarantees::new(),
        )
        .expect("catalog resolution is infallible");
        assert!(result.always_raises());
    }

    #[test]
    fn decided_nested_chains_retain_occurrence_facts() {
        let expression = test_context::parse("((TRUE AND FALSE) AND TRUE) AND TRUE");
        let facts = super::evaluate_with_facts(
            &expression,
            &PostgreSqlDialect {},
            &mut ColumnContext::new(),
            &Guarantees::new(),
            super::EvaluationSettings::default(),
        )
        .expect("context resolves");
        assert_eq!(facts.evaluation().constant(), Some(&PgValue::Boolean(false)));
        let root = facts.occurrences().expression();
        assert_eq!(
            facts.get(root).expect("root fact").base().constant(),
            Some(&PgValue::Boolean(false)),
        );
    }
    #[test]
    fn guarantees_ignore_calls_that_no_longer_resolve() {
        let mut context = ColumnContext::new()
            .with_callee("f", test_context::strict_callee(Type::Builtin(BuiltinType::Text)));
        let guarantees = implied(
            &test_context::parse("f() IS NOT NULL"),
            Outcomes::TRUE,
            &PostgreSqlDialect {},
            &mut context,
            &Guarantees::new(),
        )
        .expect("context resolves");
        let result = evaluate(
            &test_context::parse("f()"),
            &PostgreSqlDialect {},
            &mut ColumnContext::new(),
            &guarantees,
        )
        .expect("context resolves");
        assert!(result.may_be_null());
        assert!(result.may_raise());
    }
    #[test]
    fn repeated_nested_chain_readings_preserve_term_facts() {
        let expression = test_context::parse("((flag) AND (other)) OR fallback");
        let mut context = ColumnContext::new();
        for name in ["flag", "other", "fallback"] {
            context = context.with_column(
                name,
                Evaluation::unknown(Type::Builtin(BuiltinType::Boolean)).with_raises(Raises::Never),
            );
        }
        let facts = super::evaluate_with_facts(
            &expression,
            &PostgreSqlDialect {},
            &mut context,
            &Guarantees::new(),
            super::EvaluationSettings::default(),
        )
        .expect("context resolves");
        let Expr::BinaryOp { left, .. } = &expression else { panic!("outer chain") };
        let Expr::Nested(inner) = left.as_ref() else { panic!("nested chain") };
        let Expr::BinaryOp { left: term, .. } = inner.as_ref() else { panic!("inner chain") };
        let alias = facts.get(term).expect("nested term facts");
        let reading = alias.term().expect("peer-conditioned term");
        assert!(reading.decisive().may_be_true());
        assert!(reading.decisive().may_be_false());
        assert!(!reading.decisive().may_raise());
        assert_eq!(alias.base().ty(), Some(&Type::Builtin(BuiltinType::Boolean)));
    }
    #[test]
    fn depth_limited_readings_do_not_poison_shallower_cache_reads() {
        let expression = test_context::parse("1 + 2");
        let mut context = ColumnContext::new();
        let mut cache = super::ReadCache::default();
        cache.enable();
        let mut state = super::State {
            dialect: &PostgreSqlDialect {},
            context: &mut context,
            guarantees: &Guarantees::new(),
            budget: &core::cell::Cell::new(64),
            cache: &mut cache,
            scope: super::cache::Scope::default(),
            depth: super::DEPTH_LIMIT - 1,
            facts: None,
            volatility: crate::Volatility::Immutable,
            last_volatility: crate::Volatility::Immutable,
            parsing: crate::raises::Parsing::default(),
            ordered: true,
        };
        let limited = super::forward(&mut state, &expression).expect("context resolves");
        assert_eq!(limited.constant(), None);
        state.depth = 0;
        let shallow = super::forward(&mut state, &expression).expect("context resolves");
        assert_eq!(shallow.constant(), Some(&PgValue::Integer(3)));
        assert!(!shallow.may_raise());
    }

    #[test]
    fn signed_number_ast_facts_preserve_the_valid_sign_reading() {
        let number = Expr::Value(sqlparser::ast::Value::Number("-7".into(), false).into());
        let expression = Expr::UnaryOp {
            op: UnaryOperator::Minus,
            expr: Box::new(Expr::UnaryOp { op: UnaryOperator::Minus, expr: Box::new(number) }),
        };
        let facts = super::evaluate_with_facts(
            &expression,
            &PostgreSqlDialect {},
            &mut ColumnContext::new(),
            &Guarantees::new(),
            super::EvaluationSettings::default(),
        )
        .expect("context resolves");
        assert_eq!(facts.evaluation().constant(), Some(&PgValue::Integer(-7)));
        let Expr::UnaryOp { expr: inner, .. } = &expression else { panic!("outer minus") };
        let Expr::UnaryOp { expr: number, .. } = inner.as_ref() else { panic!("inner minus") };
        assert_eq!(
            facts.get(number).expect("number facts").base().constant(),
            Some(&PgValue::Integer(-7)),
        );
    }
    #[test]
    fn depth_limited_chain_terms_have_no_occurrence_facts() {
        let mut expression = test_context::parse("flag AND other");
        for _ in 1..super::DEPTH_LIMIT {
            expression = Expr::UnaryOp { op: UnaryOperator::Not, expr: Box::new(expression) };
        }
        let mut context = ColumnContext::new();
        for name in ["flag", "other"] {
            context = context.with_column(
                name,
                Evaluation::unknown(Type::Builtin(BuiltinType::Boolean)).with_raises(Raises::Never),
            );
        }
        let facts = super::evaluate_with_facts(
            &expression,
            &PostgreSqlDialect {},
            &mut context,
            &Guarantees::new(),
            super::EvaluationSettings::default(),
        )
        .expect("context resolves");
        let mut chain = &expression;
        while let Expr::UnaryOp { expr, .. } = chain {
            chain = expr;
        }
        let Expr::BinaryOp { left, right, .. } = chain else { panic!("chain") };
        assert!(facts.get(left).is_none());
        assert!(facts.get(right).is_none());
        assert!(facts.evaluation().may_be_true());
        assert!(facts.evaluation().may_be_false());
        assert!(!facts.evaluation().may_raise());
    }
}
