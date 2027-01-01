//! The backward pass: what the subjects must satisfy for the expression to
//! take an outcome.

use alloc::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    string::String,
    vec::Vec,
};
use core::{cell::Cell, fmt::Debug, ops::Bound};

use sql_values::postgres::{BuiltinType, IntervalTypmod, PgNumeric, PgValue};
use sqlparser::ast::{
    Array, BinaryOperator, CaseWhen, CastKind, CharacterLength, DataType, Expr, Function,
    FunctionArguments, InTarget, LikeKind, Query, UnaryOperator,
};

use super::{
    context::{Builtin, Callee, Context, NullInput},
    dialect::{EvalDialect, LengthUnit},
    domain::{Evaluation, Interval, Outcomes, Unlisted, Values},
    forward::{
        self,
        fold::{Category, comparison_category},
    },
    guarantees::{Guarantees, Subject},
    predicate::{self, Matching},
    relation::Relation,
    resolution::{Coercion, CommonTypeKind},
    scalar::{ScalarType, Type},
    support, syntax,
};
use crate::Raises;

/// The dialect, the context, the guarantees narrowed so far and the path budget
/// shared with the forward pass.
struct State<'a, C: Context> {
    dialect: &'a dyn EvalDialect<C>,
    context: &'a mut C,
    guarantees: &'a mut Guarantees<C::Reference, C::Type>,
    budget: &'a Cell<u32>,
    cache: &'a mut forward::ReadCache<C::Reference, C::Type>,
    /// How deep the pass has walked, for the depth limit.
    depth: u32,
}

/// The guarantees the subjects must satisfy when `expression` takes one of
/// `outcomes`, under `guarantees`, in the dialect.
///
/// # Errors
///
/// Returns the context's error when a reference, a call or a subquery fails
/// to resolve.
pub fn implied<C: Context>(
    expression: &Expr,
    outcomes: Outcomes,
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    guarantees: &Guarantees<C::Reference, C::Type>,
) -> Result<Guarantees<C::Reference, C::Type>, C::Error> {
    let budget = Cell::new(forward::PATH_BUDGET);
    let mut cache = forward::ReadCache::default();
    if let Some(conversion) = context.root_conversion(expression)? {
        let evaluation = forward::evaluate_within(
            expression, dialect, context, guarantees, &budget, &mut cache,
        )?;
        let preserving = crate::resolution::preserving(context, &conversion)?;
        let source_type = if preserving { evaluation.ty().cloned() } else { None };
        let evaluation = crate::coercion::apply(context, evaluation, &conversion, false)?;
        if evaluation.outcomes().intersection(outcomes).is_empty() {
            return Ok(Guarantees::impossible());
        }
        if !preserving {
            return Ok(guarantees.clone());
        }
        let (expression, negated) = unwrapped(expression);
        let (evaluation, outcomes) = if negated {
            (
                Evaluation::deciding(evaluation.outcomes().negated(), evaluation.errors()),
                outcomes.negated(),
            )
        } else {
            (evaluation.with_type(source_type), outcomes)
        };
        let mut base = guarantees.clone();
        let mut state = State {
            dialect,
            context,
            guarantees: &mut base,
            budget: &budget,
            cache: &mut cache,
            depth: 1,
        };
        return Ok(merged(
            reading_outcomes(&mut state, expression, &evaluation, outcomes)?.into_iter().flatten(),
        ));
    }
    implied_within(expression, outcomes, dialect, context, guarantees, &budget, &mut cache)
}

/// Narrows borrowed comparison operands under the selected operator.
///
/// Without a plan, a catalog-free context uses equality. Where a catalog
/// context selects no value-preserving operator, the comparison narrows no
/// operand and leaves the guarantees impossible only when it cannot take
/// any of `outcomes`.
///
/// # Errors
///
/// Returns the context's operand, operator or coercion error.
pub fn implied_comparison<C: Context>(
    left: &Expr,
    right: &Expr,
    plan: Option<&crate::OperatorCoercions<C::Operator, C::Cast, C::Type>>,
    outcomes: Outcomes,
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    guarantees: &Guarantees<C::Reference, C::Type>,
) -> Result<Guarantees<C::Reference, C::Type>, C::Error> {
    let budget = Cell::new(forward::PATH_BUDGET);
    let mut base = guarantees.clone();
    let mut state = State {
        dialect,
        context,
        guarantees: &mut base,
        budget: &budget,
        cache: &mut forward::ReadCache::default(),
        depth: 0,
    };
    planned_comparison(&mut state, left, right, plan, outcomes)?;
    Ok(base)
}

/// [`implied`] drawing on the path budget of an enclosing pass.
pub(super) fn implied_within<C: Context>(
    expression: &Expr,
    outcomes: Outcomes,
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    guarantees: &Guarantees<C::Reference, C::Type>,
    budget: &Cell<u32>,
    cache: &mut forward::ReadCache<C::Reference, C::Type>,
) -> Result<Guarantees<C::Reference, C::Type>, C::Error> {
    let mut narrowed = guarantees.clone();
    let mut state = State { dialect, context, guarantees: &mut narrowed, budget, cache, depth: 0 };
    node(&mut state, expression, outcomes)?;
    Ok(narrowed)
}

/// [`implied_within`] for each outcome set of `requests`, all of them drawn
/// from one forward reading of `expression` and one narrowing per single
/// outcome.
#[expect(
    clippy::type_complexity,
    reason = "each requested outcome retains the context's reference and type identities"
)]
pub(super) fn implied_each_within<C: Context>(
    expression: &Expr,
    requests: &[Outcomes],
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    guarantees: &Guarantees<C::Reference, C::Type>,
    budget: &Cell<u32>,
    cache: &mut forward::ReadCache<C::Reference, C::Type>,
) -> Result<Vec<Guarantees<C::Reference, C::Type>>, C::Error> {
    let mut base = guarantees.clone();
    let mut state = State { dialect, context, guarantees: &mut base, budget, cache, depth: 0 };
    node_each(&mut state, expression, requests)
}

/// `expression` without its parentheses and its run of `NOT`, and whether
/// that run negates the outcomes. `NOT` negates the outcome set exactly, so
/// the run is folded here; splitting per level would double the branches at
/// each.
fn unwrapped(expression: &Expr) -> (&Expr, bool) {
    let mut expression = expression;
    let mut negated = false;
    loop {
        expression = match expression {
            Expr::Nested(inner) => inner,
            Expr::UnaryOp { op: UnaryOperator::Not, expr: inner } => {
                negated = !negated;
                inner
            }
            _ => return (expression, negated),
        };
    }
}

/// Narrows the guarantees so that `expression` takes one of `outcomes`.
#[cfg_attr(feature = "recursive-protection", recursive::recursive)]
fn node<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    if !single_outcome(outcomes) {
        *state.guarantees = merged(node_each(state, expression, &[outcomes])?);
        return Ok(());
    }
    let (expression, negated) = unwrapped(expression);
    let outcomes = if negated { outcomes.negated() } else { outcomes };
    if state.depth >= forward::DEPTH_LIMIT {
        // Past the depth limit the pass narrows nothing more, which is a
        // safe over-approximation.
        return Ok(());
    }
    // An error abandons the pass, so only the success paths restore the
    // depth.
    state.depth += 1;
    let evaluation = forward_of(state, expression)?;
    single_node(state, expression, &evaluation, outcomes)?;
    state.depth -= 1;
    Ok(())
}

/// The guarantees, narrowed from a copy of the current ones, under which
/// `expression` takes one of each outcome set of `requests`. The forward
/// reading of `expression` and the narrowing for each single outcome are
/// shared between the requests.
#[expect(
    clippy::type_complexity,
    reason = "each requested outcome retains the context's reference and type identities"
)]
#[cfg_attr(feature = "recursive-protection", recursive::recursive)]
fn node_each<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    requests: &[Outcomes],
) -> Result<Vec<Guarantees<C::Reference, C::Type>>, C::Error> {
    let (expression, negated) = unwrapped(expression);
    let requests: Vec<Outcomes> = requests
        .iter()
        .map(|&outcomes| if negated { outcomes.negated() } else { outcomes })
        .collect();
    let wanted = requests.iter().fold(Outcomes::NONE, |wanted, &outcomes| wanted.union(outcomes));
    let mut narrowed: [Option<Guarantees<C::Reference, C::Type>>; 3] = [None, None, None];
    if state.depth >= forward::DEPTH_LIMIT {
        // Past the depth limit the pass narrows nothing more, which is a
        // safe over-approximation.
        for (slot, single) in narrowed.iter_mut().zip(singles(wanted)) {
            *slot = single.map(|_| state.guarantees.clone());
        }
    } else if !wanted.is_empty() {
        // An error abandons the pass, so only the success paths restore the
        // depth.
        state.depth += 1;
        let evaluation = forward_of(state, expression)?;
        narrowed = reading_outcomes(state, expression, &evaluation, wanted)?;
        state.depth -= 1;
    }
    Ok(requests
        .iter()
        .map(|&outcomes| {
            merged(
                narrowed
                    .iter()
                    .zip(singles(outcomes))
                    .filter(|(_, single)| single.is_some())
                    .filter_map(|(guarantees, _)| guarantees.clone()),
            )
        })
        .collect())
}

#[expect(clippy::type_complexity, reason = "each truth outcome retains its guarantees")]
fn reading_outcomes<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    evaluation: &Evaluation<C::Type>,
    wanted: Outcomes,
) -> Result<[Option<Guarantees<C::Reference, C::Type>>; 3], C::Error> {
    let mut narrowed = [None, None, None];
    for (slot, single) in narrowed.iter_mut().zip(singles(wanted)) {
        if let Some(single) = single {
            *slot =
                Some(branch(state, |state| single_node(state, expression, evaluation, single))?);
        }
    }
    Ok(narrowed)
}

/// Whether `outcomes` holds a single outcome.
fn single_outcome(outcomes: Outcomes) -> bool {
    [outcomes.truth, outcomes.falsity, outcomes.null].iter().filter(|bit| **bit).count() == 1
}

/// The single-outcome members of `outcomes`.
fn singles(outcomes: Outcomes) -> [Option<Outcomes>; 3] {
    [
        outcomes.truth.then_some(Outcomes::TRUE),
        outcomes.falsity.then_some(Outcomes::FALSE),
        outcomes.null.then_some(Outcomes::NULL),
    ]
}

/// The guarantees after `apply` runs on a copy of the current ones.
fn branch<C: Context>(
    state: &mut State<'_, C>,
    apply: impl FnOnce(&mut State<'_, C>) -> Result<(), C::Error>,
) -> Result<Guarantees<C::Reference, C::Type>, C::Error> {
    let guarantees = state.guarantees.clone();
    narrowed(state, guarantees, apply)
}

/// `guarantees` after `apply` runs on them in place of the current ones.
fn narrowed<C: Context>(
    state: &mut State<'_, C>,
    mut guarantees: Guarantees<C::Reference, C::Type>,
    apply: impl FnOnce(&mut State<'_, C>) -> Result<(), C::Error>,
) -> Result<Guarantees<C::Reference, C::Type>, C::Error> {
    let mut branch_state = State {
        dialect: state.dialect,
        context: state.context,
        guarantees: &mut guarantees,
        budget: state.budget,
        cache: state.cache,
        depth: state.depth,
    };
    apply(&mut branch_state)?;
    Ok(guarantees)
}

/// Replaces the guarantees with the disjunction of `branches`.
fn merge<C: Context>(state: &mut State<'_, C>, branches: Vec<Guarantees<C::Reference, C::Type>>) {
    *state.guarantees = merged(branches);
}

/// The disjunction of `branches`, impossible when every branch is.
fn merged<R: Ord + Clone, H: Clone + Ord + Debug>(
    branches: impl IntoIterator<Item = Guarantees<R, H>>,
) -> Guarantees<R, H> {
    let mut joined: Option<Guarantees<R, H>> = None;
    for branch in branches {
        if branch.is_impossible() {
            continue;
        }
        joined = Some(match joined {
            Some(joined) => joined.join(&branch),
            None => branch,
        });
    }
    joined.unwrap_or_else(Guarantees::impossible)
}

/// Marks the guarantees impossible.
fn impossible<C: Context>(state: &mut State<'_, C>) {
    *state.guarantees = Guarantees::impossible();
}

/// Marks the guarantees impossible when `evaluation`, read as a condition,
/// takes none of `outcomes`.
fn refute<C: Context>(
    state: &mut State<'_, C>,
    evaluation: &Evaluation<C::Type>,
    outcomes: Outcomes,
) {
    if support::as_condition(evaluation.clone(), state.context)
        .outcomes()
        .intersection(outcomes)
        .is_empty()
    {
        impossible(state);
    }
}

/// The forward evaluation of `expression` under the current guarantees.
fn forward_of<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
) -> Result<Evaluation<C::Type>, C::Error> {
    forward::evaluate_within(
        expression,
        state.dialect,
        state.context,
        state.guarantees,
        state.budget,
        state.cache,
    )
}

/// Restricts `expression`'s subject so it cannot be `NULL`.
fn restrict_non_null<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
) -> Result<(), C::Error> {
    let evaluation = forward_of(state, expression)?;
    restrict_subject(state, expression, evaluation.with_null(false))
}

/// Narrows the subject of `expression` to `evaluation`, or marks the
/// guarantees impossible when `evaluation` admits nothing. An expression
/// that may not key a guarantee narrows nothing else.
fn restrict_subject<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    mut evaluation: Evaluation<C::Type>,
) -> Result<(), C::Error> {
    if evaluation.values().is_empty() && !evaluation.may_be_null() {
        impossible(state);
        return Ok(());
    }
    let expression = syntax::unnest(expression);
    // A value-preserving text cast holds exactly its operand's values, so a
    // restriction on the cast is a restriction on the operand's subject.
    let expression = if let Expr::Cast { kind, expr: operand, data_type, .. } = expression
        && value_preserving_text_cast(state, kind, data_type, operand)?
    {
        let operand_evaluation = forward_of(state, operand)?;
        evaluation = evaluation
            .with_type(operand_evaluation.ty().cloned())
            .with_collation(operand_evaluation.collation());
        operand
    } else {
        expression
    };
    if let Expr::Function(call) = expression {
        restrict_null_counted(state, call, &evaluation)?;
    }
    if let Some(subject) = support::subject(state.dialect, state.context, expression)? {
        state.guarantees.restrict(subject, evaluation);
    }
    Ok(())
}

/// Restricts each argument of a `num_nonnulls` or `num_nulls` call to the
/// nullness that every count `evaluation` admits forces on it. An argument
/// is forced counted when no admitted count is reachable without it, and
/// uncounted when none is reachable with it.
fn restrict_null_counted<C: Context>(
    state: &mut State<'_, C>,
    call: &Function,
    evaluation: &Evaluation<C::Type>,
) -> Result<(), C::Error> {
    let Values::Listed(admitted) = evaluation.values() else {
        return Ok(());
    };
    let Some(arguments) = syntax::plain_arguments(call) else {
        return Ok(());
    };
    let callees = state.context.callees(call)?;
    let nulls = match callees.first().and_then(|callee| callee.builtin) {
        Some(builtin @ (Builtin::NumNonnulls | Builtin::NumNulls))
            if callees.iter().all(|callee| callee.builtin == Some(builtin)) =>
        {
            builtin == Builtin::NumNulls
        }
        _ => return Ok(()),
    };
    let mut open = Vec::new();
    let mut counted = 0_usize;
    for argument in arguments.iter().filter_map(syntax::argument_expression) {
        match support::null_counted(nulls, &forward_of(state, argument)?) {
            Some(true) => counted += 1,
            Some(false) => {}
            None => open.push(argument),
        }
    }
    let Some(others) = open.len().checked_sub(1) else {
        return Ok(());
    };
    // Whether an admitted count lies in `low..=high`.
    let reachable = |low: usize, high: usize| {
        admitted.iter().any(|count| {
            matches!(count, PgValue::Integer(count)
                if usize::try_from(*count).is_ok_and(|count| (low..=high).contains(&count)))
        })
    };
    // The other open arguments reach every count from `counted` to
    // `counted + others`.
    let (with, without) =
        (reachable(counted + 1, counted + others + 1), reachable(counted, counted + others));
    if with == without {
        return Ok(());
    }
    for argument in open {
        if with == nulls {
            restrict_none(state, argument)?;
        } else {
            restrict_non_null(state, argument)?;
        }
    }
    Ok(())
}

/// Whether the cast of `operand` to `data_type` is a plain cast of a text
/// value to a text type that changes no character, which carries a value
/// restriction through to the operand. The operand's collation must decide
/// equality by identity, so the restriction passes only under the column's
/// identity collation.
fn value_preserving_text_cast<C: Context>(
    state: &mut State<'_, C>,
    kind: &CastKind,
    data_type: &DataType,
    operand: &Expr,
) -> Result<bool, C::Error> {
    if !matches!(kind, CastKind::Cast | CastKind::DoubleColon) {
        return Ok(false);
    }
    if !state.context.data_type(data_type).is_some_and(|ty| ty.scalar(state.context).is_text())
        || cast_text_limit(data_type).is_some()
    {
        return Ok(false);
    }
    let operand = forward_of(state, operand)?;
    Ok(matches!(
        operand.scalar(state.context),
        ScalarType::Text(rules) if rules.identity_equality
    ))
}

/// Restricts `expression`'s subject to hold no value.
fn restrict_none<C: Context>(state: &mut State<'_, C>, expression: &Expr) -> Result<(), C::Error> {
    let evaluation = forward_of(state, expression)?;
    restrict_subject(state, expression, evaluation.with_values(Values::none()))
}

/// Narrows the guarantees for one outcome of `expression`, whose forward
/// reading under them is `evaluation`.
fn single_node<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    evaluation: &Evaluation<C::Type>,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    // A shape that may not narrow its inputs still takes no outcome its
    // reading rules out.
    let operator = match crate::resolution::narrowing(state.dialect, state.context, expression)? {
        crate::resolution::Narrowing::Unsupported => {
            refute(state, evaluation, outcomes);
            return Ok(());
        }
        crate::resolution::Narrowing::Structural => None,
        crate::resolution::Narrowing::Operator(operator) => Some(operator),
    };
    // A nothing-known reading narrows nothing, save the structural `coalesce`
    // rule.
    let coalesce = matches!(
        expression,
        Expr::Function(call) if support::simple_name(&call.name).as_deref() == Some("coalesce")
    );
    if evaluation.is_uninformative() && !coalesce {
        return Ok(());
    }
    // An untyped literal reads through the `boolean` input and has no
    // subject to narrow.
    if evaluation.scalar(state.context) == ScalarType::UnknownLiteral {
        refute(state, evaluation, outcomes);
        return Ok(());
    }
    if support::could_be_boolean(&evaluation.scalar(state.context)) {
        let pruned = support::prune(evaluation, outcomes, state.context);
        if pruned.outcomes().is_empty() {
            impossible(state);
            return Ok(());
        }
        restrict_subject(state, expression, pruned)?;
        return shape(state, expression, outcomes, operator.as_ref());
    }
    // A non-`boolean` subject reads every value as a condition.
    if outcomes.truth || outcomes.falsity {
        let pruned = support::prune(evaluation, outcomes, state.context);
        restrict_subject(state, expression, pruned)?;
        return Ok(());
    }
    restrict_subject(state, expression, evaluation.clone().with_values(Values::none()))
}

/// The input narrowing of one boolean outcome of `expression`.
fn shape<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    outcomes: Outcomes,
    selected_operator: Option<&BinaryOperator>,
) -> Result<(), C::Error> {
    match expression {
        Expr::BinaryOp { left, op: BinaryOperator::And, right } => {
            and_or(state, &syntax::and_or_terms(left, right, true), true, outcomes)
        }
        Expr::BinaryOp { left, op: BinaryOperator::Or, right } => {
            and_or(state, &syntax::and_or_terms(left, right, false), false, outcomes)
        }
        Expr::BinaryOp { left, op, right } => {
            binary_input(state, left, selected_operator.unwrap_or(op), op, right, outcomes)
        }
        Expr::AnyOp { left, compare_op, right, .. } => {
            any_all(
                state,
                left,
                right,
                selected_operator.unwrap_or(compare_op),
                Family::Any,
                outcomes,
            )
        }
        Expr::AllOp { left, compare_op, right, .. } => {
            any_all(
                state,
                left,
                right,
                selected_operator.unwrap_or(compare_op),
                Family::All,
                outcomes,
            )
        }
        Expr::Between { expr: value, negated, low, high } => {
            between(state, value, low, high, *negated, outcomes)
        }
        Expr::In { expr: value, target, negated, .. } => {
            in_target(state, value, target, *negated, outcomes)
        }
        Expr::Like {
            negated,
            any: false,
            kind: LikeKind::Like,
            expr: subject,
            pattern,
            escape_char,
        } => {
            pattern_input(
                state,
                subject,
                pattern,
                escape_char.as_deref(),
                *negated,
                false,
                outcomes,
            )
        }
        Expr::Function(call) => call_input(state, call, outcomes),
        Expr::Cast { expr: operand, data_type, .. } => {
            cast_input(state, operand, data_type, outcomes)
        }
        Expr::IsNull { expr: inner, .. } | Expr::IsUnknown(inner) => {
            is_null_input(state, inner, outcomes)
        }
        Expr::IsNotNull { expr: inner, .. } | Expr::IsNotUnknown(inner) => {
            is_null_input(state, inner, outcomes.negated())
        }
        Expr::IsTrue(inner) => boolean_value(state, inner, true, false, outcomes),
        Expr::IsNotTrue(inner) => boolean_value(state, inner, true, true, outcomes),
        Expr::IsFalse(inner) => boolean_value(state, inner, false, false, outcomes),
        Expr::IsNotFalse(inner) => boolean_value(state, inner, false, true, outcomes),
        Expr::IsDistinctFrom(left, right) | Expr::IsNotDistinctFrom(left, right) => {
            let negated = matches!(expression, Expr::IsNotDistinctFrom(..));
            distinct_input(state, left, right, negated, outcomes)
        }
        Expr::Case { operand, conditions, else_result, .. } => {
            case(
                state,
                expression,
                operand.as_deref(),
                conditions,
                else_result.as_deref(),
                outcomes,
            )
        }
        _ => Ok(()),
    }
}

/// The inputs of `left op right` taking one outcome, other than `AND` and
/// `OR`, `operator` being the operator the catalog selects for the written
/// `op`.
fn binary_input<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    operator: &BinaryOperator,
    op: &BinaryOperator,
    right: &Expr,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    if *operator == BinaryOperator::Glob {
        return pattern_input(state, left, right, None, false, true, outcomes);
    }
    if let Some((Matching::Like, negated)) = predicate::like_operator(operator) {
        return pattern_input(state, left, right, None, negated, false, outcomes);
    }
    if matches!(operator, BinaryOperator::Is | BinaryOperator::IsNot) {
        let negated = *operator == BinaryOperator::Is;
        return distinct_input(state, left, right, negated, outcomes);
    }
    if let Some((left_fields, right_fields)) =
        support::row_equality_operands(state.dialect, left, op, right)
    {
        return row_comparison(state, &left_fields, &right_fields, operator, outcomes);
    }
    // The subquery is no value of its own beside a row.
    if support::row_against_subquery(state.dialect, left, right).is_some() {
        return Ok(());
    }
    let Some(op) = CmpOp::of(operator) else {
        return Ok(());
    };
    comparison(state, left, right, op, outcomes)
}

/// The inputs of `occurrence`, a `CASE`, taking one outcome. Either an arm's
/// condition is true where no earlier one is and its result takes the
/// outcome, or no condition is true and the `ELSE` result, `NULL` without
/// one, takes it. Under a catalog each result takes the outcome through its
/// conversion to the `CASE`'s common type.
fn case<C: Context>(
    state: &mut State<'_, C>,
    occurrence: &Expr,
    operand: Option<&Expr>,
    arms: &[CaseWhen],
    default: Option<&Expr>,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    // The common type lists the default's conversion first.
    let conversions = if state.context.has_catalog() {
        let inputs: Vec<&Expr> =
            default.into_iter().chain(arms.iter().map(|arm| &arm.result)).collect();
        match state.context.common_type(CommonTypeKind::Case, &inputs)? {
            Some(common) if common.inputs.len() == inputs.len() => Some(common.inputs),
            _ => return Ok(()),
        }
    } else {
        None
    };
    let conversion = |position: usize| conversions.as_ref().map(|inputs| &inputs[position]);
    let offset = usize::from(default.is_some());
    let mut branches = Vec::with_capacity(arms.len() + 1);
    // The guarantees under which no arm read so far has a true condition.
    let mut unmatched = state.guarantees.clone();
    for (position, arm) in arms.iter().enumerate() {
        if unmatched.is_impossible() {
            break;
        }
        branches.push(narrowed(state, unmatched.clone(), |state| {
            case_condition(state, occurrence, operand, arm, position, Outcomes::TRUE)?;
            case_result(state, &arm.result, conversion(position + offset), outcomes)
        })?);
        unmatched = narrowed(state, unmatched, |state| {
            case_condition(state, occurrence, operand, arm, position, Outcomes::NOT_TRUE)
        })?;
    }
    // No row reaching the end, or an outcome a missing `ELSE` cannot take,
    // leaves no branch for the end.
    match default {
        _ if unmatched.is_impossible() => {}
        Some(default) => {
            branches.push(narrowed(state, unmatched, |state| {
                case_result(state, default, conversion(0), outcomes)
            })?);
        }
        None if outcomes.null => branches.push(unmatched),
        None => {}
    }
    merge(state, branches);
    Ok(())
}

/// Narrows the guarantees so that the condition of `arm`, at `position` in
/// `occurrence`, takes one of `outcomes`. A simple `CASE` compares its
/// operand with the arm's value under the arm's selected equality.
fn case_condition<C: Context>(
    state: &mut State<'_, C>,
    occurrence: &Expr,
    operand: Option<&Expr>,
    arm: &CaseWhen,
    position: usize,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    let Some(operand) = operand else {
        return node(state, &arm.condition, outcomes);
    };
    let plan = if state.context.has_catalog() {
        state.context.case_comparison(occurrence, position)?
    } else {
        None
    };
    planned_comparison(state, operand, &arm.condition, plan.as_ref(), outcomes)
}

/// The equality a value list compares its subject with at a zero-based
/// position, `None` for built-in equality.
type MatchPlan<C> = Option<
    crate::OperatorCoercions<<C as Context>::Operator, <C as Context>::Cast, <C as Context>::Type>,
>;

/// Narrows the guarantees so that `subject` matched against `values` takes
/// one of `outcomes`. The match is true when the subject equals a value,
/// false when it differs from every value, and `NULL` otherwise, comparing
/// in order and stopping at the first equal value, as PL/pgSQL reads the
/// value list of a simple `CASE` statement's `WHEN`. `plans` answers the
/// equality at each position, read as [`implied_comparison`] reads it.
///
/// # Errors
///
/// Returns the error of `plans` or of the context.
pub fn implied_match<'value, C: Context>(
    subject: &Expr,
    values: impl IntoIterator<Item = &'value Expr>,
    mut plans: impl FnMut(&mut C, usize) -> Result<MatchPlan<C>, C::Error>,
    outcomes: Outcomes,
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    guarantees: &Guarantees<C::Reference, C::Type>,
) -> Result<Guarantees<C::Reference, C::Type>, C::Error> {
    let mut truth = Guarantees::impossible();
    let mut falsity = guarantees.clone();
    let mut null = Guarantees::impossible();
    for (position, value) in values.into_iter().enumerate() {
        if falsity.is_impossible() && null.is_impossible() {
            break;
        }
        let plan = plans(context, position)?;
        let mut restrict = |inputs: &Guarantees<C::Reference, C::Type>, outcomes| {
            if inputs.is_impossible() {
                return Ok(Guarantees::impossible());
            }
            implied_comparison(subject, value, plan.as_ref(), outcomes, dialect, context, inputs)
        };
        if outcomes.truth {
            truth = truth
                .join(&restrict(&falsity, Outcomes::TRUE)?)
                .join(&restrict(&null, Outcomes::TRUE)?);
        }
        let next_null =
            restrict(&falsity, Outcomes::NULL)?.join(&restrict(&null, Outcomes::NOT_TRUE)?);
        falsity = restrict(&falsity, Outcomes::FALSE)?;
        null = next_null;
    }
    let mut narrowed = truth;
    if outcomes.falsity {
        narrowed = narrowed.join(&falsity);
    }
    if outcomes.null {
        narrowed = narrowed.join(&null);
    }
    Ok(narrowed)
}

/// Whether matching `subject` against `values`, as [`implied_match`] reads
/// the match, may raise before a value equals the subject. Each comparison
/// runs only where no earlier value equals the subject.
///
/// # Errors
///
/// Returns the error of `plans` or of the context.
pub fn may_raise_match<'value, C: Context>(
    subject: &Expr,
    values: impl IntoIterator<Item = &'value Expr>,
    mut plans: impl FnMut(&mut C, usize) -> Result<MatchPlan<C>, C::Error>,
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    guarantees: &Guarantees<C::Reference, C::Type>,
) -> Result<bool, C::Error> {
    let mut pending = Cow::Borrowed(guarantees);
    for (position, value) in values.into_iter().enumerate() {
        if pending.is_impossible() {
            break;
        }
        let plan = plans(context, position)?;
        let evaluation = forward::evaluate_comparison(
            subject,
            value,
            plan.as_ref(),
            dialect,
            context,
            &pending,
        )?;
        if evaluation.may_raise() {
            return Ok(true);
        }
        let remaining = implied_comparison(
            subject,
            value,
            plan.as_ref(),
            Outcomes::NOT_TRUE,
            dialect,
            context,
            &pending,
        )?;
        pending = Cow::Owned(pending.meet(&remaining));
    }
    Ok(false)
}

/// Narrows the guarantees so that `result`, read through `conversion` when
/// a catalog converts it, takes one of `outcomes`. A conversion that may
/// change the value leaves the result's inputs unnarrowed.
fn case_result<C: Context>(
    state: &mut State<'_, C>,
    result: &Expr,
    conversion: Option<&Coercion<C::Cast, C::Type>>,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    if let Some(conversion) = conversion
        && !crate::resolution::preserving(state.context, conversion)?
    {
        let evaluation = forward_of(state, result)?;
        let evaluation = crate::coercion::apply(state.context, evaluation, conversion, false)?;
        refute(state, &evaluation, outcomes);
        return Ok(());
    }
    node(state, result, outcomes)
}

/// Narrows the guarantees so that `left` compared with `right` under `plan`
/// takes one of `outcomes`. Without a plan, a catalog-free context uses
/// equality. A catalog context without a value-preserving operator narrows
/// no operand.
fn planned_comparison<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    right: &Expr,
    plan: Option<&crate::OperatorCoercions<C::Operator, C::Cast, C::Type>>,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    let evaluation = forward::evaluate_comparison_within(
        left,
        right,
        plan,
        state.dialect,
        state.context,
        state.guarantees,
        state.budget,
        state.cache,
    )?;
    let operator = match plan {
        Some(plan) => {
            crate::resolution::preserving_operator(state.context, plan)?
                .as_ref()
                .and_then(CmpOp::of)
        }
        None if !state.context.has_catalog() => Some(CmpOp::Eq),
        None => None,
    };
    let mut branches = Vec::new();
    for outcome in singles(outcomes).into_iter().flatten() {
        if support::prune(&evaluation, outcome, state.context).outcomes().is_empty() {
            continue;
        }
        let Some(operator) = operator else {
            // Without a value-preserving operator no outcome narrows an
            // operand.
            return Ok(());
        };
        branches.push(branch(state, |state| comparison(state, left, right, operator, outcome))?);
    }
    merge(state, branches);
    Ok(())
}

/// The inputs of the flat `AND`/`OR` chain of `terms` taking one outcome.
fn and_or<C: Context>(
    state: &mut State<'_, C>,
    terms: &[&Expr],
    and: bool,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    // `FALSE` absorbs into an `AND` and `TRUE` into an `OR`, so the chain
    // takes them when every term does.
    if (and && outcomes.truth) || (!and && outcomes.falsity) {
        let outcome = if and { Outcomes::TRUE } else { Outcomes::FALSE };
        for term in terms {
            node(state, term, outcome)?;
        }
        return Ok(());
    }
    // `FALSE` in an `AND` and `TRUE` in an `OR` settle on one term alone,
    // leaving the others open; `NULL` needs the others clear of the opposite.
    let (distributed, side) = if and {
        if outcomes.null {
            (Outcomes::NULL, Some(Outcomes::NOT_FALSE))
        } else {
            (Outcomes::FALSE, None)
        }
    } else if outcomes.null {
        (Outcomes::NULL, Some(Outcomes::NOT_TRUE))
    } else {
        (Outcomes::TRUE, None)
    };
    disjunctive(state, terms, distributed, side)
}

/// One term of a flat chain takes `distributed` while the others stay
/// within `side`, when `side` holds; `FALSE` in an `AND` and `TRUE` in an
/// `OR` need no such read, since the outcome settles on one term alone.
fn disjunctive<C: Context>(
    state: &mut State<'_, C>,
    terms: &[&Expr],
    distributed: Outcomes,
    side: Option<Outcomes>,
) -> Result<(), C::Error> {
    let count = terms.len();
    let mut branches: Vec<Guarantees<C::Reference, C::Type>> = Vec::with_capacity(count);
    let Some(side) = side else {
        for &term in terms {
            branches.push(branch(state, |s| node(s, term, distributed))?);
        }
        let joined = branches.into_iter().reduce(|a, b| a.join(&b)).unwrap_or_default();
        *state.guarantees = state.guarantees.meet(&joined);
        return Ok(());
    };
    // The side holds the distributed outcome, so each term's two reads share
    // its narrowing.
    let mut sides: Vec<Guarantees<C::Reference, C::Type>> = Vec::with_capacity(count);
    for &term in terms {
        let mut narrowed = node_each(state, term, &[distributed, side])?.into_iter();
        branches.extend(narrowed.next());
        sides.extend(narrowed.next());
    }
    let joined = disjunctive_side(&sides, &branches, state.guarantees);
    *state.guarantees = state.guarantees.meet(&joined);
    Ok(())
}

/// The per-subject join of the side-and-distributed branches, walked per
/// subject so no term's read is recomputed per term, impossible when no
/// branch stands. Every branch narrows `base`, and a subject they all leave
/// as it was is left out.
fn disjunctive_side<R: Ord + Clone, H: Clone + Ord + Debug>(
    sides: &[Guarantees<R, H>],
    distributed: &[Guarantees<R, H>],
    base: &Guarantees<R, H>,
) -> Guarantees<R, H> {
    let count = sides.len();
    let side_impossible: Vec<bool> = sides.iter().map(Guarantees::is_impossible).collect();
    let mut prefix_or = vec![false; count];
    let mut suffix_or = vec![false; count];
    let mut running = false;
    for i in 0..count {
        prefix_or[i] = running;
        running |= side_impossible[i];
    }
    running = false;
    for i in (0..count).rev() {
        suffix_or[i] = running;
        running |= side_impossible[i];
    }
    // Branch `i` is impossible when its own read or any other term's side
    // read is impossible.
    let branch_impossible: Vec<bool> = (0..count)
        .map(|i| distributed[i].is_impossible() || prefix_or[i] || suffix_or[i])
        .collect();
    let non_impossible = branch_impossible.iter().filter(|&&impossible| !impossible).count();
    if non_impossible == 0 {
        return Guarantees::impossible();
    }
    let mut readers: BTreeMap<Subject<R>, (Vec<usize>, Vec<usize>)> = BTreeMap::new();
    for (i, guarantees) in sides.iter().enumerate() {
        for (subject, _) in guarantees.evaluated_beyond(base) {
            readers.entry(subject).or_default().0.push(i);
        }
    }
    for (i, guarantees) in distributed.iter().enumerate() {
        for (subject, _) in guarantees.evaluated_beyond(base) {
            readers.entry(subject).or_default().1.push(i);
        }
    }
    // A branch that leaves a subject of `base` as it was reads it too.
    let reading = |branches: &[Guarantees<R, H>], subject: &Subject<R>| {
        (0..count).filter(|&i| branches[i].get(subject).is_some()).collect()
    };
    for (subject, (side_readers, distributed_readers)) in &mut readers {
        if base.get(subject).is_some() {
            *side_readers = reading(sides, subject);
            *distributed_readers = reading(distributed, subject);
        }
    }
    readers.iter().fold(
        Guarantees::new(),
        |mut joined, (subject, (side_readers, distributed_readers))| {
            // A side read is drawn from the same branch as its distributed
            // one, so the branches that touch the subject are the distributed
            // readers.
            let non_impossible_in =
                distributed_readers.iter().filter(|&&i| !branch_impossible[i]).count();
            if non_impossible_in > 0 && non_impossible <= non_impossible_in {
                // Every non-impossible branch reads the subject; the join runs
                // over their reads, each meeting the other terms' sides.
                let mut side_values = Vec::with_capacity(side_readers.len() + 1);
                let mut running: Option<Evaluation<H>> = None;
                for &i in side_readers {
                    side_values.push(running.clone());
                    let value = sides[i].get(subject);
                    running = running
                        .as_ref()
                        .zip(value)
                        .map(|(previous, value)| previous.meet(value))
                        .or_else(|| running.clone())
                        .or_else(|| value.cloned());
                }
                side_values.push(running);
                let mut value: Option<Evaluation<H>> = None;
                for i in (0..count).filter(|&i| !branch_impossible[i]) {
                    let own = distributed[i].get(subject);
                    let position = side_readers.iter().position(|&read| read == i);
                    // `side_values` is the running meet over the other terms'
                    // sides, so the value at the subject's position is already
                    // the meet with everything that follows.
                    let without_own = match position {
                        Some(position) => {
                            side_values[position]
                                .clone()
                                .or_else(|| side_values[position + 1].clone())
                        }
                        None => side_values[side_values.len() - 1].clone(),
                    };
                    // Every non-impossible branch reads the subject, in its own
                    // read or in the other terms' sides, so the own read is
                    // present and the join keeps it.
                    let term_value = own.map(|own| {
                        without_own.as_ref().map_or(own.clone(), |without| own.meet(without))
                    });
                    value = value
                        .as_ref()
                        .zip(term_value.as_ref())
                        .map(|(value, term)| value.join(term))
                        .or(value.take())
                        .or_else(|| term_value.clone());
                }
                restrict_some(&mut joined, subject, value);
            }
            if non_impossible > non_impossible_in {
                // A non-impossible branch that leaves the subject open settles
                // it at the meet of the sides that read it.
                let value = meet_values(side_readers.iter().filter_map(|&i| sides[i].get(subject)));
                restrict_some(&mut joined, subject, value);
            }
            joined
        },
    )
}

/// Narrows `subject` to `value` when the reading settles one.
fn restrict_some<R: Ord + Clone, H: Clone + Ord + Debug>(
    guarantees: &mut Guarantees<R, H>,
    subject: &Subject<R>,
    value: Option<Evaluation<H>>,
) {
    if let Some(value) = value {
        guarantees.restrict(subject.clone(), value);
    }
}

/// The meet of the present values, `None` when none holds.
fn meet_values<'a, H: Clone + Ord + Debug + 'a>(
    values: impl IntoIterator<Item = &'a Evaluation<H>>,
) -> Option<Evaluation<H>> {
    values.into_iter().fold(None, |previous, value| {
        Some(match previous {
            Some(previous) => previous.meet(value),
            None => value.clone(),
        })
    })
}

/// The inputs of `value BETWEEN low AND high` taking one outcome.
fn between<C: Context>(
    state: &mut State<'_, C>,
    value: &Expr,
    low: &Expr,
    high: &Expr,
    negated: bool,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    let outcomes = if negated { outcomes.negated() } else { outcomes };
    if outcomes.truth {
        comparison(state, low, value, CmpOp::Less { strict: false }, Outcomes::TRUE)?;
        return comparison(state, value, high, CmpOp::Less { strict: false }, Outcomes::TRUE);
    }
    let alternatives: &[(Outcomes, Outcomes)] = if outcomes.falsity {
        &[(Outcomes::FALSE, Outcomes::ANY), (Outcomes::ANY, Outcomes::FALSE)]
    } else {
        &[
            (Outcomes::NULL, Outcomes::TRUE),
            (Outcomes::TRUE, Outcomes::NULL),
            (Outcomes::NULL, Outcomes::NULL),
        ]
    };
    let mut branches = Vec::with_capacity(alternatives.len());
    for &(low_outcome, high_outcome) in alternatives {
        branches.push(branch(state, |state| {
            if low_outcome != Outcomes::ANY {
                comparison(state, low, value, CmpOp::Less { strict: false }, low_outcome)?;
            }
            if high_outcome != Outcomes::ANY {
                comparison(state, value, high, CmpOp::Less { strict: false }, high_outcome)?;
            }
            Ok(())
        })?);
    }
    merge(state, branches);
    Ok(())
}

/// The inputs of `value IN target` taking one outcome.
fn in_target<C: Context>(
    state: &mut State<'_, C>,
    value: &Expr,
    target: &InTarget,
    negated: bool,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    let outcomes = if negated { outcomes.negated() } else { outcomes };
    match target {
        InTarget::List(members) => in_list(state, value, members, outcomes),
        InTarget::Subquery(subquery) => in_subquery(state, value, subquery, outcomes),
        InTarget::Unnest(_) | InTarget::Table { .. } => Ok(()),
    }
}

/// The inputs of `value IN (member, ...)` taking one outcome.
fn in_list<C: Context>(
    state: &mut State<'_, C>,
    value: &Expr,
    members: &[Expr],
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    let mut member_evaluations: Vec<Evaluation<C::Type>> = Vec::new();
    for member in members {
        member_evaluations.push(forward_of(state, member)?);
    }
    let any_null = member_evaluations.iter().any(Evaluation::may_be_null);
    let mut all_listed = true;
    let mut union = BTreeSet::new();
    for evaluation in &member_evaluations {
        if let Values::Listed(listed) = evaluation.values() {
            union.extend(listed.iter().cloned());
        } else {
            all_listed = false;
        }
    }
    // A constant member is present on every row, but a member that is not
    // a constant holds one of its values on each row. Its values settle a
    // `TRUE` reading, while only the constants keep `x` apart otherwise.
    let constants: BTreeSet<PgValue> =
        member_evaluations.iter().filter_map(Evaluation::constant).cloned().collect();
    let exact = member_evaluations
        .iter()
        .all(|member| member.constant().is_some() || member.is_always_null());
    let values = if exact || outcomes.truth {
        if all_listed { Values::Listed(union) } else { Values::Unlisted(Unlisted::any()) }
    } else if constants.is_empty() {
        Values::Unlisted(Unlisted::any())
    } else {
        Values::Listed(constants)
    };
    let other = typed_members(values, any_null);
    comparison_with(state, value, &other, CmpOp::Eq, Family::Any, outcomes)
}

/// The inputs of `value IN (SELECT ...)` taking one outcome.
fn in_subquery<C: Context>(
    state: &mut State<'_, C>,
    value: &Expr,
    subquery: &Query,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    if let Some(fields) = support::row_fields(state.dialect, value) {
        return row_subquery(state, &fields, subquery, CmpOp::Eq, Family::Any, outcomes);
    }
    let Some(column) = subquery_column(state, subquery, Family::Any, outcomes)? else {
        return Ok(());
    };
    // A row set holds any of the column's values, so the condition reads
    // against one row.
    comparison_with(state, value, &column, CmpOp::Eq, Family::Single, outcomes)
}

/// The inputs of `(field, ...) op ANY/ALL (subquery)` taking one outcome.
fn row_subquery<C: Context>(
    state: &mut State<'_, C>,
    fields: &[&Expr],
    subquery: &Query,
    op: CmpOp,
    family: Family,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    // An unequal row may differ in any one field, so only equality narrows.
    let equal = match op {
        CmpOp::Eq => outcomes.truth,
        CmpOp::NotEq => outcomes.falsity,
        CmpOp::Less { .. } | CmpOp::Greater { .. } => false,
    };
    if !equal {
        return Ok(());
    }
    let Some(columns) = subquery_columns(state, subquery, family, outcomes)? else {
        return Ok(());
    };
    if columns.len() != fields.len() {
        return Ok(());
    }
    for (field, column) in fields.iter().zip(&columns) {
        comparison_with(state, field, column, CmpOp::Eq, Family::Single, Outcomes::TRUE)?;
    }
    Ok(())
}

/// The only column a quantified subquery operand compares against, `None`
/// where the subquery narrows nothing.
fn subquery_column<C: Context>(
    state: &mut State<'_, C>,
    subquery: &Query,
    family: Family,
    outcomes: Outcomes,
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    let columns = subquery_columns(state, subquery, family, outcomes)?;
    Ok(columns
        .and_then(|columns| <[Evaluation<C::Type>; 1]>::try_from(columns).ok())
        .map(|[column]| column))
}

/// The columns a quantified subquery operand compares against, `None` where
/// the subquery narrows nothing. A possibly empty row set reads `FALSE` to
/// `ANY` and `TRUE` to `ALL` whatever the left side is, so those outcomes
/// carry no input value.
#[expect(
    clippy::type_complexity,
    reason = "optional columns retain the context's type identity and resolution error"
)]
fn subquery_columns<C: Context>(
    state: &mut State<'_, C>,
    subquery: &Query,
    family: Family,
    outcomes: Outcomes,
) -> Result<Option<Vec<Evaluation<C::Type>>>, C::Error> {
    let qe = state.context.query(subquery, state.guarantees)?;
    let Some(columns) = qe.columns else {
        return Ok(None);
    };
    let empty_reading = if family == Family::All { outcomes.truth } else { outcomes.falsity };
    if !(qe.rows.one || qe.rows.many) || qe.rows.none && empty_reading {
        return Ok(None);
    }
    Ok(Some(
        columns.into_iter().map(|column| column.with_raises(Raises::Any.when(qe.error))).collect(),
    ))
}

/// The inputs of `left op ANY/ALL (right)` taking one outcome.
fn any_all<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    right: &Expr,
    op: &BinaryOperator,
    family: Family,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    // An operator that is not a value comparison, such as a `LIKE ANY`
    // pattern match, implies no value restriction.
    let Some(op) = CmpOp::of(op) else {
        return Ok(());
    };
    let other = match syntax::unnest(right) {
        Expr::Subquery(subquery) => {
            if let Some(fields) = support::row_fields(state.dialect, left) {
                return row_subquery(state, &fields, subquery, op, family, outcomes);
            }
            let Some(column) = subquery_column(state, subquery, family, outcomes)? else {
                return Ok(());
            };
            // A row set holds any of the column's values, so the condition
            // reads against one row.
            return comparison_with(state, left, &column, op, Family::Single, outcomes);
        }
        Expr::Array(Array { elem, .. }) => {
            let (values, null) = listed_union(state, elem)?;
            // An element neither known nor `NULL` admits every value, so a
            // non-`NULL` member may exist.
            let nonempty = match &values {
                Values::Listed(listed) => !listed.is_empty(),
                Values::Unlisted(_) => true,
            };
            if !nonempty {
                // The empty and `NULL`-only list outcomes are decided by the
                // forward pass.
                return Ok(());
            }
            typed_members(values, null)
        }
        other => {
            // One constant array, such as `ARRAY[...]::text[]` or
            // `'{1,2}'::int[]`, narrows to its elements. The forward pass
            // decides its empty and `NULL`-only readings.
            let evaluation = forward_of(state, other)?;
            let Some(PgValue::Array(array)) = evaluation.constant() else {
                return Ok(());
            };
            let (values, null) = support::array_members(array);
            if values.is_empty() {
                return Ok(());
            }
            typed_members(Values::Listed(values), null)
        }
    };
    comparison_with(state, left, &other, op, family, outcomes)
}

/// The union of the elements' values with their `NULL` possibility,
/// unknown when an element is neither a value nor always `NULL`.
fn listed_union<C: Context>(
    state: &mut State<'_, C>,
    elements: &[Expr],
) -> Result<(Values, bool), C::Error> {
    let mut union = BTreeSet::new();
    let mut null = false;
    for element in elements {
        let evaluation = forward_of(state, element)?;
        match evaluation.constant() {
            // A sub-array of a multidimensional array holds members of its own.
            Some(PgValue::Array(array)) => {
                let (members, has_null) = support::array_members(array);
                union.extend(members);
                null |= has_null;
            }
            Some(datum) => {
                union.insert(datum.clone());
            }
            None if evaluation.is_always_null() => null = true,
            None => return Ok((Values::Unlisted(Unlisted::any()), true)),
        }
    }
    Ok((Values::Listed(union), null))
}

/// The members of an `IN` list or an `ANY`/`ALL` array, typed by their
/// constants so each compares under its own type: integers as `bigint`,
/// which holds every one, integers among `numeric`s as `numeric`s, `jsonb`,
/// `uuid` and `bytea` as the unmodelled types a column of each reads as, and
/// text untyped, as the literal a column reads under its own type.
fn typed_members<H: Clone + Ord + Debug>(values: Values, null: bool) -> Evaluation<H> {
    let Values::Listed(listed) = values else {
        return Evaluation::new(None, null, Raises::Never, values);
    };
    let kind = |value: &PgValue| {
        match value {
            PgValue::Integer(_) => Some(Type::Builtin(BuiltinType::Bigint)),
            PgValue::Numeric(_) => Some(Type::Builtin(BuiltinType::Numeric(None))),
            PgValue::Float4(_) => Some(Type::Builtin(BuiltinType::Real)),
            PgValue::Float8(_) => Some(Type::Builtin(BuiltinType::DoublePrecision)),
            PgValue::Boolean(_) => Some(Type::Builtin(BuiltinType::Boolean)),
            PgValue::Date(_) => Some(Type::Builtin(BuiltinType::Date)),
            PgValue::Timestamp(_) => Some(Type::Builtin(BuiltinType::Timestamp(None))),
            PgValue::Jsonb(_) => Some(Type::Builtin(BuiltinType::Jsonb)),
            PgValue::Uuid(_) => Some(Type::Builtin(BuiltinType::Uuid)),
            PgValue::Bytea(_) => Some(Type::Builtin(BuiltinType::Bytea)),
            PgValue::Bpchar(_) => Some(Type::Builtin(BuiltinType::Bpchar(None))),
            PgValue::TimestampTz(_) => Some(Type::Builtin(BuiltinType::TimestampTz(None))),
            PgValue::Time(_) => Some(Type::Builtin(BuiltinType::Time(None))),
            PgValue::TimeTz(_) => Some(Type::Builtin(BuiltinType::TimeTz(None))),
            PgValue::Interval(_) => {
                Some(Type::Builtin(BuiltinType::Interval(IntervalTypmod::UNMODIFIED)))
            }
            PgValue::Text(_) | PgValue::Array(_) => None,
        }
    };
    let ty = listed.iter().map(kind).reduce(|ty, next| {
        if ty == next {
            ty
        } else if ty.as_ref().is_some_and(|ty| {
            matches!(ty, Type::Builtin(BuiltinType::Bigint | BuiltinType::Numeric(_)))
        }) && next.as_ref().is_some_and(|ty| {
            matches!(ty, Type::Builtin(BuiltinType::Bigint | BuiltinType::Numeric(_)))
        }) {
            Some(Type::Builtin(BuiltinType::Numeric(None)))
        } else {
            None
        }
    });
    let ty = ty.flatten();
    let listed = if ty == Some(Type::Builtin(BuiltinType::Numeric(None))) {
        listed
            .into_iter()
            .map(|value| {
                match value {
                    PgValue::Integer(integer) => PgValue::Numeric(PgNumeric::from(integer)),
                    other => other,
                }
            })
            .collect()
    } else {
        listed
    };
    Evaluation::new(ty, null, Raises::Never, Values::Listed(listed))
}

/// A branch in which `value` is non-`NULL` and restricted by `restrict` to
/// `other`'s listed values, apart from them or among them.
fn member_branch<C: Context>(
    state: &mut State<'_, C>,
    value: &Expr,
    other: &Evaluation<C::Type>,
    restrict: fn(BTreeSet<PgValue>) -> Restriction,
) -> Result<Guarantees<C::Reference, C::Type>, C::Error> {
    branch(state, |s| {
        restrict_non_null(s, value)?;
        let evaluation = forward_of(s, value)?;
        let restriction = match other.values() {
            Values::Listed(listed) if !listed.is_empty() => restrict(listed.clone()),
            _ => Restriction::Skip,
        };
        apply(s, value, &evaluation, &restriction)
    })
}

/// The inputs of a call taking one outcome, by its callees' null behaviour.
fn call_input<C: Context>(
    state: &mut State<'_, C>,
    call: &Function,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    if call.over.is_some() {
        return Ok(());
    }
    let arguments = support::call_arguments(call);
    if support::simple_name(&call.name).as_deref() == Some("coalesce") {
        // The result is `NULL` exactly when every argument is `NULL`.
        if outcomes.null {
            for argument in arguments.iter().flatten() {
                restrict_none(state, argument)?;
            }
        }
        return Ok(());
    }
    let callees = state.context.callees(call)?;
    if outcomes.truth || outcomes.falsity {
        // A strict callee's `NULL` argument forces the result `NULL` only
        // when every callee the call may reach is strict.
        let all_strict = !callees.is_empty()
            && callees.iter().all(|callee| matches!(callee.null_input, NullInput::Strict));
        // The arguments some reachable callee answers `NULL` for, each once.
        let mut positions = BTreeSet::new();
        for callee in &callees {
            if callee.null_input == NullInput::Strict && !all_strict {
                continue;
            }
            positions
                .extend((0..arguments.len()).filter(|&index| callee.null_input.nulls_at(index)));
        }
        for argument in positions.into_iter().filter_map(|position| arguments[position].as_ref()) {
            restrict_non_null(state, argument)?;
        }
        return Ok(());
    }
    let Some(sources) = null_sources(&callees, &arguments) else {
        return Ok(());
    };
    let mut branches: Vec<Guarantees<C::Reference, C::Type>> = Vec::with_capacity(sources.len());
    for argument in sources {
        branches.push(branch(state, |s| restrict_none(s, argument))?);
    }
    // With no source the result is never `NULL`, and merging no branch
    // leaves the guarantees impossible.
    merge(state, branches);
    Ok(())
}

/// The arguments one of which is `NULL` when a call reaching `callees`
/// returns `NULL`, `None` when the result may be `NULL` with each of them
/// non-`NULL` or when one of them is no expression.
fn null_sources<'a, H: Clone + Ord + Debug>(
    callees: &[Callee<H>],
    arguments: &'a [Option<Expr>],
) -> Option<Vec<&'a Expr>> {
    if callees.is_empty()
        || callees.iter().any(|callee| callee.nulls_on_non_null_arguments(arguments.len()))
    {
        return None;
    }
    arguments
        .iter()
        .enumerate()
        .filter(|&(position, _)| callees.iter().any(|callee| callee.null_input.nulls_at(position)))
        .map(|(_, argument)| argument.as_ref())
        .collect()
}

/// The operand of a cast taking one outcome.
fn cast_input<C: Context>(
    state: &mut State<'_, C>,
    operand: &Expr,
    data_type: &DataType,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    let to = state.context.data_type(data_type);
    let operand_evaluation = forward_of(state, operand)?;
    if operand_evaluation.ty() == to.as_ref()
        || (to.as_ref().is_some_and(|ty| ty.scalar(state.context).is_text())
            && cast_text_limit(data_type).is_none())
    {
        return node(state, operand, outcomes);
    }
    if outcomes.truth || outcomes.falsity {
        return restrict_non_null(state, operand);
    }
    restrict_none(state, operand)
}

/// The character limit a `varchar` typmod states, when it names one.
fn cast_text_limit(data_type: &DataType) -> Option<usize> {
    let (DataType::Varchar(length)
    | DataType::CharacterVarying(length)
    | DataType::CharVarying(length)) = data_type
    else {
        return None;
    };
    match length {
        Some(CharacterLength::IntegerLength { length, .. }) => usize::try_from(*length).ok(),
        _ => None,
    }
}

/// The operand of an `IS [NOT] NULL` taking one outcome.
fn is_null_input<C: Context>(
    state: &mut State<'_, C>,
    inner: &Expr,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    // The test reads `true` or `false` alone, so the single outcome
    // admitted after the forward pass admits one of its values.
    if outcomes.truth { restrict_none(state, inner) } else { restrict_non_null(state, inner) }
}

/// The operand of an `IS [NOT] TRUE/FALSE` taking one outcome, read for the
/// truth values that outcome leaves it.
fn boolean_value<C: Context>(
    state: &mut State<'_, C>,
    inner: &Expr,
    is_true_test: bool,
    negated: bool,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    // The test reads `true` or `false` alone, so the single outcome
    // admitted after the forward pass is one of them.
    let operand = match (is_true_test, outcomes.truth != negated) {
        (true, true) => Outcomes::TRUE,
        (true, false) => Outcomes::NOT_TRUE,
        (false, true) => Outcomes::FALSE,
        (false, false) => Outcomes::NOT_FALSE,
    };
    node(state, inner, operand)
}

/// The inputs of `(left, ...) op (right, ...)` taking one outcome, for `op`
/// `=` or `<>`. Every field pair takes the outcome of a `TRUE` `=` or a
/// `FALSE` `<>`, while any one pair may decide the other outcomes.
fn row_comparison<C: Context>(
    state: &mut State<'_, C>,
    left: &[&Expr],
    right: &[&Expr],
    op: &BinaryOperator,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    let (op, field) = match op {
        BinaryOperator::Eq if outcomes.truth => (CmpOp::Eq, Outcomes::TRUE),
        BinaryOperator::NotEq if outcomes.falsity => (CmpOp::NotEq, Outcomes::FALSE),
        _ => return Ok(()),
    };
    for (left, right) in left.iter().zip(right) {
        comparison(state, left, right, op, field)?;
    }
    Ok(())
}

/// The inputs of `(left, ...) IS [NOT] DISTINCT FROM (right, ...)` taking
/// one outcome. Every field pair is not distinct where the rows are not,
/// while any one pair may make them distinct.
fn row_distinct<C: Context>(
    state: &mut State<'_, C>,
    left: &[&Expr],
    right: &[&Expr],
    negated: bool,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    let same = if negated { outcomes.truth } else { outcomes.falsity };
    if !same {
        return Ok(());
    }
    for (left, right) in left.iter().zip(right) {
        distinct(state, left, right, true, Outcomes::TRUE)?;
    }
    Ok(())
}

/// The inputs of `x IS [NOT] DISTINCT FROM y`, or of SQLite's `x IS [NOT] y`,
/// taking one outcome, row operands compared field by field. `negated` reads
/// `IS NOT DISTINCT FROM`.
fn distinct_input<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    right: &Expr,
    negated: bool,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    match support::row_operands(state.dialect, left, right) {
        Some((left_fields, right_fields)) => {
            row_distinct(state, &left_fields, &right_fields, negated, outcomes)
        }
        None => distinct(state, left, right, negated, outcomes),
    }
}

/// The inputs of `x IS [NOT] DISTINCT FROM y` when the predicate is true.
fn distinct<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    right: &Expr,
    negated: bool,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    if !outcomes.truth {
        return Ok(());
    }
    if negated {
        // Both `NULL`, or both non-`NULL` and equal.
        let both_null = branch(state, |s| {
            restrict_none(s, left)?;
            restrict_none(s, right)
        })?;
        let equal = branch(state, |s| {
            restrict_non_null(s, left)?;
            restrict_non_null(s, right)?;
            comparison(s, left, right, CmpOp::Eq, Outcomes::TRUE)
        })?;
        merge(state, Vec::from([both_null, equal]));
        return Ok(());
    }
    // Exactly one `NULL`, or both non-`NULL` and different.
    let left_null = branch(state, |s| {
        restrict_none(s, left)?;
        restrict_non_null(s, right)
    })?;
    let right_null = branch(state, |s| {
        restrict_none(s, right)?;
        restrict_non_null(s, left)
    })?;
    let different = branch(state, |s| {
        restrict_non_null(s, left)?;
        restrict_non_null(s, right)?;
        comparison(s, left, right, CmpOp::Eq, Outcomes::FALSE)
    })?;
    merge(state, Vec::from([left_null, right_null, different]));
    Ok(())
}

/// The inputs of `left op right`, two single values, taking one outcome.
fn comparison<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    right: &Expr,
    op: CmpOp,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    let family = Family::Single;
    let (left, right) = (syntax::unnest(left), syntax::unnest(right));
    if outcomes.null {
        let branches = [side_null_branch(state, left)?, side_null_branch(state, right)?];
        merge(state, Vec::from(branches));
        return Ok(());
    }
    restrict_non_null(state, left)?;
    restrict_non_null(state, right)?;
    let left_evaluation = forward_of(state, left)?;
    let right_evaluation = forward_of(state, right)?;
    if matches!(op, CmpOp::Eq | CmpOp::NotEq)
        && left_evaluation.scalar(state.context) == ScalarType::Boolean
        && right_evaluation.scalar(state.context) == ScalarType::Boolean
        && state.budget.get() > 0
    {
        state.budget.set(state.budget.get() - 1);
        return boolean_equality(state, (left, right), op, outcomes.truth);
    }
    let left_restriction =
        restriction(family, op, outcomes.truth, &right_evaluation, &left_evaluation, state.context);
    apply(state, left, &left_evaluation, &left_restriction)?;
    let right_restriction = restriction(
        family,
        op.flipped(),
        outcomes.truth,
        &left_evaluation,
        &right_evaluation,
        state.context,
    );
    apply(state, right, &right_evaluation, &right_restriction)?;
    // A length-like call's argument carries the constraint on its length.
    restrict_counted_argument(state, left, family, op, outcomes.truth, &right_evaluation)?;
    restrict_counted_argument(
        state,
        right,
        family,
        op.flipped(),
        outcomes.truth,
        &left_evaluation,
    )?;
    let types = (&left_evaluation, &right_evaluation);
    relate(state, (left, right), types, op, outcomes.truth)
}

/// The inputs of `left = right` or `left <> right` taking `is_true`, between
/// two non-`NULL` `boolean` operands, narrowed per pair of truth values. Each
/// side is read under both outcomes, so the caller spends the path budget on
/// every use.
fn boolean_equality<C: Context>(
    state: &mut State<'_, C>,
    (left, right): (&Expr, &Expr),
    op: CmpOp,
    is_true: bool,
) -> Result<(), C::Error> {
    let pairs = if (op == CmpOp::Eq) == is_true {
        [(Outcomes::TRUE, Outcomes::TRUE), (Outcomes::FALSE, Outcomes::FALSE)]
    } else {
        [(Outcomes::TRUE, Outcomes::FALSE), (Outcomes::FALSE, Outcomes::TRUE)]
    };
    let mut branches = Vec::with_capacity(pairs.len());
    for (left_outcome, right_outcome) in pairs {
        branches.push(branch(state, |s| {
            node(s, left, left_outcome)?;
            node(s, right, right_outcome)
        })?);
    }
    merge(state, branches);
    let left_evaluation = forward_of(state, left)?;
    let right_evaluation = forward_of(state, right)?;
    relate(state, (left, right), (&left_evaluation, &right_evaluation), op, is_true)
}

/// Records the relation `left op right` taking `is_true` leaves between two
/// operands of the types `types` that hold a value, when both are subjects
/// compared under one total order.
fn relate<C: Context>(
    state: &mut State<'_, C>,
    (left, right): (&Expr, &Expr),
    (left_type, right_type): (&Evaluation<C::Type>, &Evaluation<C::Type>),
    op: CmpOp,
    is_true: bool,
) -> Result<(), C::Error> {
    if state.guarantees.is_impossible() {
        return Ok(());
    }
    let Some(order) = state.dialect.comparison_order(left_type, right_type, state.context) else {
        return Ok(());
    };
    let (Some(left), Some(right)) = (
        support::subject(state.dialect, state.context, left)?,
        support::subject(state.dialect, state.context, right)?,
    ) else {
        return Ok(());
    };
    let relation = if is_true { op.relation() } else { op.relation().complement() };
    state.guarantees.relate(order, &left, &right, relation);
    Ok(())
}

/// The input narrowing of `left op right`, where `right` is evaluated
/// already and stands under `family`'s quantification.
fn comparison_with<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    right: &Evaluation<C::Type>,
    op: CmpOp,
    family: Family,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    if outcomes.null {
        let mut branches = Vec::from([side_null_branch(state, left)?]);
        // A `NULL` member reads `NULL` unless another member settles it.
        if right.may_be_null() {
            let branch = match (family, op) {
                (Family::Any, CmpOp::Eq) | (Family::All, CmpOp::NotEq) => {
                    member_branch(state, left, right, Restriction::Exclude)?
                }
                (Family::Any, CmpOp::NotEq) | (Family::All, CmpOp::Eq) => {
                    member_branch(state, left, right, Restriction::Keep)?
                }
                _ => branch(state, |s| restrict_non_null(s, left))?,
            };
            branches.push(branch);
        }
        merge(state, branches);
        return Ok(());
    }
    restrict_non_null(state, left)?;
    let left_evaluation = forward_of(state, left)?;
    let restriction =
        restriction(family, op, outcomes.truth, right, &left_evaluation, state.context);
    apply(state, left, &left_evaluation, &restriction)
}

/// A branch in which `side` is `NULL`, through its strict inputs when it
/// is a call or a comparison, and through its reading as a condition when
/// it is another `boolean`.
fn side_null_branch<C: Context>(
    state: &mut State<'_, C>,
    side: &Expr,
) -> Result<Guarantees<C::Reference, C::Type>, C::Error> {
    let side = syntax::unnest(side);
    let side_evaluation = forward_of(state, side)?;
    if !side_evaluation.may_be_null() {
        return Ok(Guarantees::impossible());
    }
    let boolean = side_evaluation.scalar(state.context) == ScalarType::Boolean;
    branch(state, |s| {
        match side {
            Expr::Function(call) => {
                if let Some((arg, _)) = length_argument(s, call)? {
                    return restrict_none(s, arg);
                }
                let arguments = support::call_arguments(call);
                let callees = s.context.callees(call)?;
                // A function may return `NULL` for non-`NULL` input, so only
                // one returning `NULL` on `NULL` input alone tells which input
                // was `NULL`.
                let Some(sources) = null_sources(&callees, &arguments) else {
                    return restrict_none(s, side);
                };
                let mut branches: Vec<Guarantees<C::Reference, C::Type>> =
                    Vec::with_capacity(sources.len());
                for argument in sources {
                    branches.push(branch(s, |s2| restrict_none(s2, argument))?);
                }
                merge(s, branches);
                Ok(())
            }
            Expr::BinaryOp {
                left,
                op:
                    BinaryOperator::Lt
                    | BinaryOperator::LtEq
                    | BinaryOperator::Gt
                    | BinaryOperator::GtEq
                    | BinaryOperator::Eq
                    | BinaryOperator::NotEq,
                right,
            } => {
                let branches = [side_null_branch(s, left)?, side_null_branch(s, right)?];
                merge(s, Vec::from(branches));
                Ok(())
            }
            _ if boolean => node(s, side, Outcomes::NULL),
            _ => restrict_none(s, side),
        }
    })
}

/// The operator a comparison restricts with, the way the restriction reads.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CmpOp {
    /// `=`.
    Eq,
    /// `<>`.
    NotEq,
    /// `<` when `strict`, `<=` otherwise.
    Less { strict: bool },
    /// `>` when `strict`, `>=` otherwise.
    Greater { strict: bool },
}

impl CmpOp {
    /// The operator that `operator` reads as a value comparison, `None`
    /// where it compares no values, such as a `LIKE` pattern match.
    pub(crate) fn of(operator: &BinaryOperator) -> Option<Self> {
        Some(match operator {
            BinaryOperator::Eq => CmpOp::Eq,
            BinaryOperator::NotEq => CmpOp::NotEq,
            BinaryOperator::Lt => CmpOp::Less { strict: true },
            BinaryOperator::LtEq => CmpOp::Less { strict: false },
            BinaryOperator::Gt => CmpOp::Greater { strict: true },
            BinaryOperator::GtEq => CmpOp::Greater { strict: false },
            _ => return None,
        })
    }

    /// The operator the comparison reads as from the other side.
    fn flipped(self) -> Self {
        match self {
            CmpOp::Eq => CmpOp::Eq,
            CmpOp::NotEq => CmpOp::NotEq,
            CmpOp::Less { strict } => CmpOp::Greater { strict },
            CmpOp::Greater { strict } => CmpOp::Less { strict },
        }
    }

    /// The orders of the left operand to the right one that satisfy the
    /// operator.
    pub(crate) fn relation(self) -> Relation {
        match self {
            CmpOp::Eq => Relation::EQUAL,
            CmpOp::NotEq => Relation::EQUAL.complement(),
            CmpOp::Less { strict: true } => Relation::LESS,
            CmpOp::Less { strict: false } => Relation::GREATER.complement(),
            CmpOp::Greater { strict: true } => Relation::GREATER,
            CmpOp::Greater { strict: false } => Relation::LESS.complement(),
        }
    }
}

/// The quantification a comparison's right side stands under.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Family {
    /// A plain comparison of two single values.
    Single,
    /// `ANY` semantics: some right value.
    Any,
    /// `ALL` semantics: every right value.
    All,
}

/// One side of a value constraint.
#[derive(Clone)]
struct Side {
    value: PgValue,
    strict: bool,
}

/// How an outcome restricts the other side of a comparison.
enum Restriction {
    /// The values must lie in a numeric interval.
    Interval(Interval<PgNumeric>),
    /// The values must be among a set.
    Keep(BTreeSet<PgValue>),
    /// The values must be outside a set.
    Exclude(BTreeSet<PgValue>),
    /// The values must lie between datum bounds.
    Side { low: Option<Side>, high: Option<Side> },
    /// The text values must hold a number of characters in an interval.
    Length(Interval<u64>),
    /// No value satisfies the outcome.
    Dead,
    /// The outcome imposes nothing knowable.
    Skip,
}

/// How `left op right` taking `is_true` restricts the left side, from the
/// right side's values.
fn restriction<C: Context>(
    family: Family,
    op: CmpOp,
    is_true: bool,
    right: &Evaluation<C::Type>,
    left: &Evaluation<C::Type>,
    context: &C,
) -> Restriction {
    let left_scalar = left.scalar(context);
    let right_scalar = right.scalar(context);
    if !compatible(&left_scalar, &right_scalar)
        || (matches!(
            left_scalar,
            ScalarType::Enum | ScalarType::Other | ScalarType::Array | ScalarType::Float
        ) && !right_scalar.is_untyped()
            && left.ty() != right.ty())
    {
        return Restriction::Skip;
    }
    // A typed value side must not meet an untyped literal's raw datum.
    if left_scalar == ScalarType::UnknownLiteral && !right_scalar.is_untyped() {
        return Restriction::Skip;
    }
    // An untyped value side reads its values as the other side's type.
    let reinterpreted;
    let right = if right_scalar.is_untyped() && !left_scalar.is_untyped() && !left_scalar.is_text()
    {
        let Some(read) = reinterpreted_as(right, left.ty(), context) else {
            return Restriction::Skip;
        };
        reinterpreted = read;
        &reinterpreted
    } else {
        right
    };
    let right_scalar = right.scalar(context);
    match op {
        CmpOp::Eq | CmpOp::NotEq => {
            // A non-identity collation, an untyped side's included, can equate
            // distinct strings.
            let identity = |side: &Evaluation<C::Type>, scalar: &ScalarType| {
                match scalar {
                    ScalarType::Text(rules) => rules.identity_equality,
                    _ if scalar.is_untyped() => side.collation().identity_equality,
                    _ => true,
                }
            };
            if !identity(left, &left_scalar) || !identity(right, &right_scalar) {
                return Restriction::Skip;
            }
            equality(family, op, is_true, right, context)
        }
        CmpOp::Less { strict } | CmpOp::Greater { strict } => {
            let greater = matches!(op, CmpOp::Greater { .. });
            if right_scalar.is_number() {
                ordering_numeric(family, greater, strict, is_true, &right.number_range())
            } else if let Some(Category::Enum(labels)) = comparison_category(left, right, context)
                && let Values::Listed(listed) = right.values()
                && let Some(span) = label_span(listed, labels)
            {
                ordering_labels(family, greater, strict, is_true, labels, span)
            } else if orderable(&left_scalar, &right_scalar) {
                if let Values::Listed(listed) = right.values()
                    && let (Some(min), Some(max)) =
                        (listed.iter().next(), listed.iter().next_back())
                {
                    ordering_datum(family, greater, strict, is_true, min, max)
                } else {
                    Restriction::Skip
                }
            } else {
                Restriction::Skip
            }
        }
    }
}

/// The listed `source` re-read as `target`, `NULL` where a value casts to
/// `NULL`, and `None` when one cast stays undecided.
fn reinterpreted_as<C: Context>(
    source: &Evaluation<C::Type>,
    target: Option<&Type<C::Type>>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let Values::Listed(listed) = source.values() else {
        return None;
    };
    let fold = crate::scalar::cast_datums(listed, |datum| {
        crate::scalar::cast(datum, source.ty(), target, context)
    });
    if fold.undecided {
        return None;
    }
    let null = source.may_be_null() || fold.null;
    Some(Evaluation::reading(target.cloned(), null, source.errors(), Values::Listed(fold.values)))
}

/// Whether the categories can compare as values.
fn compatible(left: &ScalarType, right: &ScalarType) -> bool {
    if left == right {
        return true;
    }
    left.is_untyped()
        || right.is_untyped()
        || (left.is_number() && right.is_number())
        || (left.is_text() && right.is_text())
}

/// Whether the categories compare by value order.
fn orderable(left: &ScalarType, right: &ScalarType) -> bool {
    match (left, right) {
        (ScalarType::Text(left), ScalarType::Text(right)) => left.byte_order && right.byte_order,
        (ScalarType::Date, ScalarType::Date) | (ScalarType::Timestamp, ScalarType::Timestamp) => {
            true
        }
        _ => false,
    }
}

/// The set restriction of an equality outcome.
fn equality<C: Context>(
    family: Family,
    op: CmpOp,
    is_true: bool,
    right: &Evaluation<C::Type>,
    context: &C,
) -> Restriction {
    let set = match right.values() {
        Values::Listed(listed) if !listed.is_empty() => Some(listed.clone()),
        // A value-less other side reads `NULL` everywhere, so no input takes
        // the outcome.
        Values::Listed(_) => return Restriction::Dead,
        Values::Unlisted(unlisted) => {
            match point_of(&right.number_range()) {
                Some(value) if right.scalar(context).is_number() => {
                    Some(BTreeSet::from([PgValue::Numeric(value)]))
                }
                // Text equal under identity holds the other side's
                // characters, so its length.
                _ if family == Family::Single
                    && matches!((op, is_true), (CmpOp::Eq, true) | (CmpOp::NotEq, false))
                    && right.scalar(context).is_text()
                    && unlisted.length != Unlisted::any().length =>
                {
                    return Restriction::Length(unlisted.length.clone());
                }
                _ => None,
            }
        }
    };
    let Some(set) = set else {
        return Restriction::Skip;
    };
    // A one-member set reads the same as the single comparison under every
    // quantifier.
    if set.len() == 1 {
        match (family, op, is_true) {
            (_, CmpOp::Eq, true) | (_, CmpOp::NotEq, false) => Restriction::Keep(set),
            _ => Restriction::Exclude(set),
        }
    } else {
        // A value the other side holds is apart from some other member, so
        // a single `<>` or an `= ALL` negation it satisfies is not ruled
        // out by its membership.
        match (family, op, is_true) {
            (Family::All, CmpOp::Eq, true) | (Family::Any, CmpOp::NotEq, false) => {
                Restriction::Dead
            }
            (Family::Single | Family::Any, CmpOp::Eq, true)
            | (Family::Single | Family::All, CmpOp::NotEq, false) => Restriction::Keep(set),
            (Family::Any, CmpOp::Eq, false) | (Family::All, CmpOp::NotEq, true) => {
                Restriction::Exclude(set)
            }
            _ => Restriction::Skip,
        }
    }
}

/// The value an interval holds, when it holds exactly one.
fn point_of(interval: &Interval<PgNumeric>) -> Option<PgNumeric> {
    match (&interval.low, &interval.high) {
        (Bound::Included(low), Bound::Included(high)) if low == high => Some(low.clone()),
        _ => None,
    }
}

/// Whether the other's bound stays closed, open or flips.
#[derive(Clone, Copy, PartialEq, Eq)]
enum BoundKind {
    /// Always strict at the other's value.
    Strict,
    /// Inclusive when the other's bound is closed, strict when it is open.
    Follows,
    /// Inclusive when the other's bound is open, strict when it is closed.
    Inverts,
    /// Always inclusive at the other's value.
    AlwaysIn,
}

/// The bound a constraint takes from the other's bound.
fn mapped(bound: &Bound<PgNumeric>, kind: BoundKind) -> Option<Bound<PgNumeric>> {
    match (bound, kind) {
        (Bound::Unbounded, _) => None,
        (Bound::Included(value) | Bound::Excluded(value), BoundKind::Strict)
        | (Bound::Excluded(value), BoundKind::Follows)
        | (Bound::Included(value), BoundKind::Inverts) => Some(Bound::Excluded(value.clone())),
        (Bound::Included(value), BoundKind::Follows | BoundKind::AlwaysIn)
        | (Bound::Excluded(value), BoundKind::Inverts | BoundKind::AlwaysIn) => {
            Some(Bound::Included(value.clone()))
        }
    }
}

/// An end of an interval or of a listed set.
#[derive(Clone, Copy)]
enum End {
    Low,
    High,
}

/// Where an ordering outcome bounds the left side from the right's values.
struct OrderingBound {
    /// The end of the right side that bounds the left.
    from: End,
    /// The end of the left side it bounds.
    onto: End,
    /// Whether the bound excludes the right's value itself.
    strict: bool,
    /// Whether the left must stand past every right value, as for `ANY`
    /// taking `false` and `ALL` taking `true`, not past one of them.
    every: bool,
}

/// The bound an ordering outcome sets, `x > right` when `greater` and
/// `x < right` otherwise, strict when `strict`.
fn ordering_bound(family: Family, greater: bool, strict: bool, is_true: bool) -> OrderingBound {
    let every = matches!((family, is_true), (Family::Any, false) | (Family::All, true));
    // A true `x > v` bounds `x` from below, a false one from above.
    let onto_low = greater == is_true;
    // One right value bounds the left at its near end, every right value at
    // its far end.
    let from_low = onto_low != every;
    let end = |low: bool| if low { End::Low } else { End::High };
    // A false outcome holds the negated comparison, whose strictness flips.
    OrderingBound { from: end(from_low), onto: end(onto_low), strict: strict == is_true, every }
}

/// The interval a numeric ordering outcome restricts the left side to.
fn ordering_numeric(
    family: Family,
    greater: bool,
    strict: bool,
    is_true: bool,
    range: &Interval<PgNumeric>,
) -> Restriction {
    let bound = ordering_bound(family, greater, strict, is_true);
    let from = match bound.from {
        End::Low => &range.low,
        End::High => &range.high,
    };
    let kind = match (bound.every, bound.strict) {
        (false, true) => BoundKind::Strict,
        (false, false) => BoundKind::Follows,
        (true, true) => BoundKind::Inverts,
        (true, false) => BoundKind::AlwaysIn,
    };
    let mapped = mapped(from, kind).unwrap_or(Bound::Unbounded);
    Restriction::Interval(match bound.onto {
        End::Low => Interval { low: mapped, high: Bound::Unbounded },
        End::High => Interval { low: Bound::Unbounded, high: mapped },
    })
}

/// The datum bounds a listed right side sets on the left.
fn ordering_datum(
    family: Family,
    greater: bool,
    strict: bool,
    is_true: bool,
    min: &PgValue,
    max: &PgValue,
) -> Restriction {
    let bound = ordering_bound(family, greater, strict, is_true);
    let value = match bound.from {
        End::Low => min,
        End::High => max,
    };
    let side = Some(Side { value: value.clone(), strict: bound.strict });
    match bound.onto {
        End::Low => Restriction::Side { low: side, high: None },
        End::High => Restriction::Side { low: None, high: side },
    }
}

/// The declaration positions of the lowest and the highest of `values` among
/// `labels`, `None` when `values` is empty or holds a value that is no label.
fn label_span(values: &BTreeSet<PgValue>, labels: &[String]) -> Option<(usize, usize)> {
    values
        .iter()
        .try_fold(None, |span: Option<(usize, usize)>, value| {
            let position = labels
                .iter()
                .position(|label| matches!(value, PgValue::Text(text) if text == label))?;
            Some(Some(
                span.map_or((position, position), |(min, max)| {
                    (min.min(position), max.max(position))
                }),
            ))
        })
        .flatten()
}

/// The labels of an enum, declared as `labels`, that an ordering outcome
/// against right values spanning the positions `(min, max)` admits on the
/// left.
fn ordering_labels(
    family: Family,
    greater: bool,
    strict: bool,
    is_true: bool,
    labels: &[String],
    (min, max): (usize, usize),
) -> Restriction {
    let bound = ordering_bound(family, greater, strict, is_true);
    let from = match bound.from {
        End::Low => min,
        End::High => max,
    };
    let admitted = |position: usize| {
        match (bound.onto, bound.strict) {
            (End::Low, true) => position > from,
            (End::Low, false) => position >= from,
            (End::High, true) => position < from,
            (End::High, false) => position <= from,
        }
    };
    Restriction::Keep(
        labels
            .iter()
            .enumerate()
            .filter(|(position, _)| admitted(*position))
            .map(|(_, label)| PgValue::Text(label.clone()))
            .collect(),
    )
}

/// Restricts `expression`'s subject by `restriction`, against its values.
fn apply<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    evaluation: &Evaluation<C::Type>,
    restriction: &Restriction,
) -> Result<(), C::Error> {
    let Some(values) = apply_values(evaluation, restriction) else {
        impossible(state);
        return Ok(());
    };
    restrict_subject(state, expression, evaluation.clone().with_values(values))
}

/// `evaluation`'s values narrowed by `restriction`, `None` when nothing
/// satisfies it.
fn apply_values<H: Clone + Ord + Debug>(
    evaluation: &Evaluation<H>,
    restriction: &Restriction,
) -> Option<Values> {
    match restriction {
        Restriction::Skip => Some(evaluation.values().clone()),
        Restriction::Dead => None,
        Restriction::Interval(range) => apply_interval(evaluation, range),
        Restriction::Keep(set) => Some(apply_set(evaluation, set, true)),
        Restriction::Exclude(set) => Some(apply_set(evaluation, set, false)),
        Restriction::Side { low, high } => {
            Some(apply_side(evaluation, low.as_ref(), high.as_ref()))
        }
        Restriction::Length(range) => {
            apply_length_values(evaluation, &u64_range_to_numeric(range), evaluation.ty().is_none())
        }
    }
}

/// The values of `evaluation` inside `range`, `None` when none lie in it.
fn apply_interval<H: Clone + Ord + Debug>(
    evaluation: &Evaluation<H>,
    range: &Interval<PgNumeric>,
) -> Option<Values> {
    match evaluation.values() {
        Values::Listed(listed) => {
            Some(Values::Listed(support::filter_listed_by_interval(listed, range)))
        }
        Values::Unlisted(unlisted) => {
            let numbers = unlisted.numbers.meet(range);
            (!numbers.is_empty()).then(|| {
                Values::Unlisted(Unlisted {
                    excluded: unlisted.excluded.clone(),
                    numbers,
                    length: unlisted.length.clone(),
                })
            })
        }
    }
}

/// The values of `evaluation` kept to, or dropped from, `set`.
fn apply_set<H: Clone + Ord + Debug>(
    evaluation: &Evaluation<H>,
    set: &BTreeSet<PgValue>,
    keep: bool,
) -> Values {
    match evaluation.values() {
        Values::Listed(listed) => {
            let kept: BTreeSet<PgValue> =
                listed.iter().filter(|value| keep == set.contains(value)).cloned().collect();
            Values::Listed(kept)
        }
        Values::Unlisted(unlisted) => {
            if keep {
                let mut kept = set.clone();
                kept.retain(|value| !unlisted.excluded.contains(value));
                Values::Listed(kept)
            } else {
                let mut widened = unlisted.clone();
                widened.excluded.extend(set.iter().cloned());
                Values::Unlisted(widened)
            }
        }
    }
}

/// The listed values between datum bounds; unknown values stay untouched.
fn apply_side<H: Clone + Ord + Debug>(
    evaluation: &Evaluation<H>,
    low: Option<&Side>,
    high: Option<&Side>,
) -> Values {
    let Values::Listed(listed) = evaluation.values() else {
        return evaluation.values().clone();
    };
    let kept: BTreeSet<PgValue> = listed
        .iter()
        .filter(|value| {
            let value = *value;
            let above_low = match low {
                Some(Side { value: bound, strict: true }) => value > bound,
                Some(Side { value: bound, strict: false }) => value >= bound,
                None => true,
            };
            above_low
                && match high {
                    Some(Side { value: bound, strict: true }) => value < bound,
                    Some(Side { value: bound, strict: false }) => value <= bound,
                    None => true,
                }
        })
        .cloned()
        .collect();
    Values::Listed(kept)
}

/// The argument a call counts under the dialect and what it counts of it,
/// `None` when the call does not count its argument.
fn length_argument<'e, C: Context>(
    state: &mut State<'_, C>,
    call: &'e Function,
) -> Result<Option<(&'e Expr, LengthUnit)>, C::Error> {
    let callees = state.context.callees(call)?;
    let Some((position, unit)) = state.dialect.counted_length_argument(call, &callees) else {
        return Ok(None);
    };
    Ok(argument_at(call, position).map(|argument| (syntax::unnest(argument), unit)))
}

/// The argument expression at `position` of a call, `None` where an
/// unsupported form stands in.
fn argument_at(call: &Function, position: usize) -> Option<&Expr> {
    let FunctionArguments::List(list) = &call.args else {
        return None;
    };
    list.args.get(position).and_then(syntax::argument_expression)
}

/// Restricts the argument a length-like `side` counts to the lengths that
/// `side op other` taking `is_true` leaves it.
fn restrict_counted_argument<C: Context>(
    state: &mut State<'_, C>,
    side: &Expr,
    family: Family,
    op: CmpOp,
    is_true: bool,
    other: &Evaluation<C::Type>,
) -> Result<(), C::Error> {
    let Expr::Function(call) = side else {
        return Ok(());
    };
    if let Some((arg, unit)) = length_argument(state, call)?
        && let Some(count) = length_restriction(family, op, is_true, other, state.context)
    {
        let characters = match unit {
            LengthUnit::Characters => count,
            LengthUnit::Bytes => characters_in_bytes(&count),
        };
        apply_length(state, arg, &characters)?;
    }
    Ok(())
}

/// The character counts a text of `bytes` bytes may hold. A character takes
/// one to four bytes in every encoding the engines store text in, so the
/// bytes bound the characters from above as they stand and from below at a
/// quarter.
fn characters_in_bytes(bytes: &Interval<PgNumeric>) -> Interval<PgNumeric> {
    let fewest_bytes = match numeric_bound(&bytes.low) {
        Bound::Included(fewest) => Some(fewest),
        Bound::Excluded(fewer) => fewer.checked_add(1),
        Bound::Unbounded => None,
    };
    let low = fewest_bytes
        .map_or(Bound::Unbounded, |fewest| u64_bound(&Bound::Included(fewest.div_ceil(4))));
    Interval { low, high: bytes.high.clone() }
}

/// The restriction an ordering outcome sets on a length-like call's result.
fn length_restriction<C: Context>(
    family: Family,
    op: CmpOp,
    is_true: bool,
    other: &Evaluation<C::Type>,
    context: &C,
) -> Option<Interval<PgNumeric>> {
    let left = Evaluation::unknown(Type::Builtin(BuiltinType::Numeric(None)));
    match restriction(family, op, is_true, other, &left, context) {
        Restriction::Interval(range) => Some(range),
        Restriction::Keep(set) if set.len() == 1 => {
            let value = set.iter().next()?.as_numeric()?;
            Some(Interval::point(value))
        }
        _ => None,
    }
}

/// Restricts the text a length-like call counts to the character counts
/// `range` admits, making the argument non-`NULL`. The other values of an
/// untyped argument keep, and a typed argument other than text, such as
/// `bytea` or `char(n)`, may count any length.
fn apply_length<C: Context>(
    state: &mut State<'_, C>,
    arg: &Expr,
    range: &Interval<PgNumeric>,
) -> Result<(), C::Error> {
    let evaluation = forward_of(state, arg)?;
    let untyped = evaluation.ty().is_none();
    let scalar = evaluation.scalar(state.context);
    if !untyped && !scalar.is_text() && scalar != ScalarType::UnknownLiteral {
        return Ok(());
    }
    let Some(values) = apply_length_values(&evaluation, range, untyped) else {
        impossible(state);
        return Ok(());
    };
    restrict_subject(state, arg, evaluation.clone().with_values(values).with_null(false))
}

/// The inputs of a constant `LIKE` pattern match, or a `GLOB` one when
/// `glob`, taking one outcome, the match negated when `negated`. A match
/// holds its subject to the lengths of the strings the pattern matches when
/// the escape is constant too and equality under the subject's collation is
/// identity, which a nondeterministic or padding collation is not. Over a
/// pattern and escape never `NULL`, only a `NULL` subject answers `NULL`.
fn pattern_input<C: Context>(
    state: &mut State<'_, C>,
    subject: &Expr,
    pattern: &Expr,
    escape: Option<&Expr>,
    negated: bool,
    glob: bool,
    outcomes: Outcomes,
) -> Result<(), C::Error> {
    let pattern = forward_of(state, pattern)?;
    let escape = match escape {
        Some(escape) => Some(forward_of(state, escape)?),
        None => None,
    };
    if outcomes.null {
        if !pattern.may_be_null() && !escape.as_ref().is_some_and(Evaluation::may_be_null) {
            is_null_input(state, subject, Outcomes::TRUE)?;
        }
        return Ok(());
    }
    if outcomes.truth == negated {
        return Ok(());
    }
    let Some(PgValue::Text(pattern)) = pattern.constant() else {
        return Ok(());
    };
    let escape = match escape.as_ref().map(Evaluation::constant) {
        None => None,
        Some(Some(PgValue::Text(escape))) => Some(escape.as_str()),
        Some(_) => return Ok(()),
    };
    let lengths = if glob {
        crate::pattern_lengths::glob_lengths(pattern)
    } else {
        state.dialect.like_lengths(pattern, escape)
    };
    let Some(lengths) = lengths else {
        return Ok(());
    };
    let evaluation = forward_of(state, subject)?;
    let identity = match evaluation.scalar(state.context) {
        ScalarType::Text(rules) => rules.identity_equality,
        scalar if scalar.is_untyped() => evaluation.collation().identity_equality,
        _ => false,
    };
    if identity {
        apply_length(state, subject, &u64_range_to_numeric(&lengths))?;
    }
    Ok(())
}

/// The values of `evaluation` whose lengths `range` admits, the values other
/// than text kept, `None` when `range` leaves a text-typed value none.
fn apply_length_values<H: Clone + Ord + Debug>(
    evaluation: &Evaluation<H>,
    range: &Interval<PgNumeric>,
    untyped: bool,
) -> Option<Values> {
    match evaluation.values() {
        Values::Listed(listed) => {
            let kept: BTreeSet<PgValue> = listed
                .iter()
                .filter(|value| {
                    crate::scalar::text_length(value).is_none_or(|length| {
                        support::count_numeric(length).is_some_and(|number| range.contains(&number))
                    })
                })
                .cloned()
                .collect();
            Some(Values::Listed(kept))
        }
        Values::Unlisted(unlisted) => {
            let narrowed = u64_range_to_numeric(&unlisted.length).meet(range);
            if narrowed.is_empty() && !untyped {
                return None;
            }
            Some(Values::Unlisted(Unlisted {
                excluded: unlisted.excluded.clone(),
                numbers: unlisted.numbers.clone(),
                length: numeric_to_u64_range(&narrowed),
            }))
        }
    }
}

/// The numeric interval a character-count interval lies in.
fn u64_range_to_numeric(range: &Interval<u64>) -> Interval<PgNumeric> {
    Interval { low: u64_bound(&range.low), high: u64_bound(&range.high) }
}

/// The bound a character-count bound takes in numerics.
fn u64_bound(bound: &Bound<u64>) -> Bound<PgNumeric> {
    match bound {
        Bound::Unbounded => Bound::Unbounded,
        bound @ (Bound::Included(value) | Bound::Excluded(value)) => {
            match i64::try_from(*value) {
                Ok(value) => {
                    match bound {
                        Bound::Included(_) => Bound::Included(PgNumeric::from(value)),
                        _ => Bound::Excluded(PgNumeric::from(value)),
                    }
                }
                Err(_) => Bound::Unbounded,
            }
        }
    }
}

/// The character-count interval a numeric length interval lies in.
fn numeric_to_u64_range(range: &Interval<PgNumeric>) -> Interval<u64> {
    Interval { low: numeric_bound(&range.low), high: numeric_bound(&range.high) }
}

/// The bound a numeric length bound takes in character counts.
fn numeric_bound(bound: &Bound<PgNumeric>) -> Bound<u64> {
    match bound {
        Bound::Unbounded => Bound::Unbounded,
        bound @ (Bound::Included(value) | Bound::Excluded(value)) => {
            match crate::scalar::exact_i64(value) {
                Some(value) if value >= 0 => {
                    // The non-negative guard makes the conversion lossless.
                    let length = value.unsigned_abs();
                    match bound {
                        Bound::Included(_) => Bound::Included(length),
                        _ => Bound::Excluded(length),
                    }
                }
                _ => Bound::Unbounded,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use sql_values::postgres::BuiltinType;
    use sqlparser::dialect::PostgreSqlDialect;

    use super::*;
    use crate::{
        Builtin, Guarantees, NullResult, Outcomes, Rows, TextRules, Type, Values,
        test_context::{ColumnContext, Counted, parse, strict_callee},
    };

    #[test]
    fn a_chain_compares_no_subject_its_terms_leave_as_they_were() {
        let comparisons = Cell::new(0);
        let mut base = Guarantees::<Counted<'_>>::new();
        for id in 0..8 {
            base.restrict(
                Subject::Reference(Counted { id, comparisons: &comparisons }),
                plain_column(None),
            );
        }
        let branches = [base.clone(), base.clone()];
        comparisons.set(0);
        let joined = disjunctive_side(&branches, &branches, &base);
        assert_eq!(comparisons.get(), 0);
        assert_eq!(base.meet(&joined), base);
    }

    #[test]
    fn a_chain_narrows_shared_guarantees_as_it_does_rebuilt_ones() {
        let value = |value| {
            Evaluation::<core::convert::Infallible>::known(
                PgValue::Integer(value),
                Type::Builtin(BuiltinType::Integer),
            )
        };
        let wide = || value(1).join(&value(2)).with_null(true);
        let base = || {
            let mut base = Guarantees::<String>::new();
            for name in ["b", "d", "f"] {
                base.restrict(Subject::Reference(name.to_string()), wide());
            }
            base.restrict(
                Subject::Reference("j".to_string()),
                wide().with_parsing(crate::raises::Parsing::unmodelled()),
            );
            base
        };
        let narrow = |mut side: Guarantees<String>, changes: &[(&str, i64)]| {
            for &(name, constant) in changes {
                side.restrict(Subject::Reference(name.to_string()), value(constant));
            }
            side
        };
        let shared = base();
        let none: &[(&str, i64)] = &[];
        for (sides, distributed) in [
            ([none, none], [&[("b", 1)][..], &[("d", 2)][..]]),
            ([&[("b", 1)], none], [&[("b", 1)], &[("b", 2)]]),
            ([&[("b", 1)], &[("b", 2)]], [&[("b", 1)], &[("b", 2)]]),
            ([&[("a", 0)], &[("a", 0)]], [&[("a", 0)], &[("a", 0), ("f", 1)]]),
            ([none, none], [&[("b", 1), ("b", 2)], &[("b", 2)]]),
            ([&[("b", 1), ("b", 2)], none], [none, none]),
        ] {
            let read = |base: &dyn Fn() -> Guarantees<String>| {
                let branches =
                    |changes: [&[(&str, i64)]; 2]| changes.map(|side| narrow(base(), side));
                base().meet(&disjunctive_side(&branches(sides), &branches(distributed), &base()))
            };
            assert_eq!(read(&|| shared.clone()), read(&base));
        }
    }

    /// A nullable, non-raising column evaluation.
    fn unknown_column(ty: Option<Type>) -> Evaluation {
        Evaluation::<core::convert::Infallible>::new(
            ty,
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
    }

    /// A never-null, non-raising column evaluation.
    fn plain_column(ty: Option<Type>) -> Evaluation {
        Evaluation::<core::convert::Infallible>::new(
            ty,
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
    }

    /// A boolean routine that runs on `NULL` input, returns `NULL` for a
    /// `NULL` at one of `positions`, and may return `NULL` on any input.
    fn called_on_null(positions: Vec<usize>) -> crate::Callee {
        crate::context::Callee {
            builtin: None,
            null_input: crate::context::NullInput::CalledOnNull(positions),
            null_result: NullResult::AnyInput,
            volatility: crate::context::Volatility::Immutable,
            kind: crate::context::CalleeKind::Normal,
            returns: Some(Type::Builtin(BuiltinType::Boolean)),
            returns_set: false,
            error: true,
            inlinable: false,
            token: 1,
            body_folds: false,
        }
    }

    /// `callee`, returning `NULL` only on `NULL` input.
    fn only_on_null_input(callee: crate::Callee) -> crate::Callee {
        crate::Callee { null_result: NullResult::OnlyOnNullInput, ..callee }
    }

    /// PostgreSQL's `length(text)`.
    fn length_callee() -> crate::Callee {
        let mut callee = only_on_null_input(crate::test_context::strict_callee(Some(
            Type::Builtin(BuiltinType::Integer),
        )));
        callee.builtin = Some(Builtin::Length);
        callee
    }

    fn implied_with(
        context: ColumnContext,
        expression: &Expr,
        outcomes: Outcomes,
    ) -> Guarantees<String> {
        let mut context = context;
        implied(expression, outcomes, &PostgreSqlDialect {}, &mut context, &Guarantees::new())
            .expect("the context resolves")
    }

    fn column<'a>(guarantees: &'a Guarantees<String>, name: &str) -> &'a Evaluation {
        let evaluation = guarantees.reference(&name.to_string());
        assert!(evaluation.is_some(), "the guarantee keeps {name}");
        evaluation.unwrap()
    }

    /// Whether the subject may be `NULL`, reading an unrestricted subject as
    /// nullable.
    fn nullable(guarantees: &Guarantees<String>, name: &str) -> bool {
        guarantees
            .reference(&name.to_string())
            .is_none_or(Evaluation::<core::convert::Infallible>::may_be_null)
    }

    #[test]
    fn in_list_keeps_the_members() {
        let expression = parse("x IN ('a', 'b')");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &expression,
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Listed(listed) = x.values() else { panic!("x is listed") };
        let expected: BTreeSet<PgValue> =
            [PgValue::Text("a".to_string()), PgValue::Text("b".to_string())].into();
        assert_eq!(listed, &expected);
    }

    /// Typed members compare under their own type, so a member past the
    /// column's range or with a fraction is a value no row holds, never a
    /// raise or a rounded one.
    #[test]
    fn typed_members_compare_under_their_own_type() {
        let x = plain_column(Some(Type::Builtin(BuiltinType::Integer)));
        let admits = |sql: &str, outcomes: Outcomes, value: i64| {
            let guarantees = implied_with(
                ColumnContext::new().with_column("x", x.clone()),
                &parse(sql),
                outcomes,
            );
            !guarantees.is_impossible()
                && guarantees
                    .reference(&"x".to_string())
                    .is_none_or(|x| x.may_be(&PgValue::Integer(value)))
        };
        assert!(admits("x IN (9223372036854775807)", Outcomes::FALSE, 1));
        assert!(admits("x NOT IN (2147483648)", Outcomes::TRUE, 1));
        assert!(admits("x IN (1.5)", Outcomes::FALSE, 2));
        assert!(!admits("x IN (1.5)", Outcomes::TRUE, 2));
        assert!(admits("x = ANY (ARRAY[9223372036854775807])", Outcomes::FALSE, 1));
        assert!(admits("x = ANY (ARRAY[1.5])", Outcomes::FALSE, 2));
    }

    /// Members of the other modelled types keep their own type too, and an
    /// integer among `numeric`s reads as a `numeric`.
    #[test]
    fn typed_members_of_each_type_narrow_their_column() {
        let implied = |name: &str, ty: Option<Type>, sql: &str, outcomes: Outcomes| {
            implied_with(
                ColumnContext::new().with_column(name, plain_column(ty)),
                &parse(sql),
                outcomes,
            )
        };
        let n = implied(
            "n",
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            "n IN (1, 1.5)",
            Outcomes::TRUE,
        );
        let n = column(&n, "n");
        assert!(n.may_be(&PgValue::Numeric(PgNumeric::from(1))));
        assert!(!n.may_be(&PgValue::Numeric(PgNumeric::from(2))));
        let b =
            implied("b", Some(Type::Builtin(BuiltinType::Boolean)), "b IN (true)", Outcomes::TRUE);
        let b = column(&b, "b");
        assert!(b.may_be(&PgValue::Boolean(true)) && !b.may_be(&PgValue::Boolean(false)));
        let d = implied(
            "d",
            Some(Type::Builtin(BuiltinType::Date)),
            "d IN (DATE '2024-03-01')",
            Outcomes::TRUE,
        );
        let d = column(&d, "d");
        let day =
            |text: &str| PgValue::Date(sql_values::postgres::parse_date(text).expect("a date"));
        assert!(d.may_be(&day("2024-03-01")) && !d.may_be(&day("2025-01-01")));
        let ts = "ts IN (TIMESTAMP '2024-03-01 10:00')";
        assert!(
            !implied("ts", Some(Type::Builtin(BuiltinType::Timestamp(None))), ts, Outcomes::TRUE)
                .is_impossible()
        );
        assert!(
            !implied("ts", Some(Type::Builtin(BuiltinType::Timestamp(None))), ts, Outcomes::FALSE)
                .is_impossible()
        );
    }

    /// `jsonb` members read as the type a `jsonb` column has, so they
    /// narrow it to themselves.
    #[test]
    fn jsonb_members_narrow_a_jsonb_column() {
        let jsonb =
            |text: &str| PgValue::Jsonb(sql_values::postgres::PgJsonb::parse(text).unwrap());
        let context = ColumnContext::new()
            .with_column("j", plain_column(Some(Type::Builtin(BuiltinType::Jsonb))))
            .with_column(
                "k",
                Evaluation::<core::convert::Infallible>::known(
                    jsonb("[1, 2]"),
                    Some(Type::Builtin(BuiltinType::Jsonb)),
                ),
            );
        let guarantees = implied_with(context, &parse("j IN (k)"), Outcomes::TRUE);
        let j = column(&guarantees, "j");
        assert!(j.may_be(&jsonb("[1, 2]")));
        assert!(!j.may_be(&jsonb("[]")));
    }

    /// `bytea` members read as the type a `bytea` column has, so they narrow
    /// it to themselves.
    #[test]
    fn bytea_members_narrow_a_bytea_column() {
        let bytea = |bytes: &[u8]| PgValue::Bytea(bytes.to_vec().into());
        let context = ColumnContext::new()
            .with_column("b", plain_column(Some(Type::Builtin(BuiltinType::Bytea))))
            .with_column(
                "k",
                Evaluation::<core::convert::Infallible>::known(
                    bytea(&[1, 0]),
                    Some(Type::Builtin(BuiltinType::Bytea)),
                ),
            );
        let guarantees = implied_with(context, &parse("b IN (k)"), Outcomes::TRUE);
        let b = column(&guarantees, "b");
        assert!(b.may_be(&bytea(&[1, 0])));
        assert!(!b.may_be(&bytea(&[1])));
    }

    /// `uuid` members read as the type a `uuid` column has, so they narrow
    /// it to themselves, while a list mixing them with text has no type.
    #[test]
    fn uuid_members_narrow_a_uuid_column() {
        let uuid = |text: &str| PgValue::Uuid(sql_values::postgres::PgUuid::parse(text).unwrap());
        let member = "a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11";
        let other = "00000000-0000-0000-0000-000000000000";
        let context = ColumnContext::new()
            .with_column("u", plain_column(Some(Type::Builtin(BuiltinType::Uuid))))
            .with_column(
                "k",
                Evaluation::<core::convert::Infallible>::known(
                    uuid(member),
                    Some(Type::Builtin(BuiltinType::Uuid)),
                ),
            );
        let guarantees = implied_with(context, &parse("u IN (k)"), Outcomes::TRUE);
        let u = column(&guarantees, "u");
        assert!(u.may_be(&uuid(member)));
        assert!(!u.may_be(&uuid(other)));

        let uuids = typed_members::<core::convert::Infallible>(
            Values::Listed([uuid(member), uuid(other)].into()),
            false,
        );
        assert_eq!(uuids.ty(), Some(&Type::Builtin(BuiltinType::Uuid)));
        let mixed = typed_members::<core::convert::Infallible>(
            Values::Listed([uuid(member), PgValue::Text(other.into())].into()),
            false,
        );
        assert_eq!(mixed.ty(), None);
    }

    #[test]
    fn builtin_constant_members_keep_their_catalog_type() {
        use sql_values::postgres::{BuiltinType, IntervalTypmod, Literal, cast_literal};

        for (target, input) in [
            (BuiltinType::Bpchar(None), "ab  "),
            (BuiltinType::TimestampTz(None), "2000-01-01 00:00+00"),
            (BuiltinType::Time(None), "12:34:56"),
            (BuiltinType::TimeTz(None), "12:34:56+02"),
            (BuiltinType::Interval(IntervalTypmod::UNMODIFIED), "1 month"),
        ] {
            let value = cast_literal(Literal::Quoted(input), target).unwrap().into();
            let members =
                typed_members::<core::convert::Infallible>(Values::Listed([value].into()), false);
            assert_eq!(members.ty(), Some(&Type::Builtin(target)));
        }
    }

    #[test]
    fn a_false_equality_keeps_the_apart_values_of_a_multi_value_side() {
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Text("read".into()),
                PgValue::Text("write".into()),
                PgValue::Text("admin".into()),
            ])),
        );
        let expression = parse("x = 'admin'");
        let guarantees =
            implied_with(ColumnContext::new().with_column("x", x), &expression, Outcomes::FALSE);
        assert!(!guarantees.is_impossible());
        let x = column(&guarantees, "x");
        let Values::Listed(listed) = x.values() else { panic!("x is listed") };
        let expected: BTreeSet<PgValue> =
            [PgValue::Text("read".into()), PgValue::Text("write".into())].into();
        assert_eq!(listed, &expected);
    }

    #[test]
    fn a_called_on_null_callee_keeps_the_argument_null() {
        let other = called_on_null(Vec::new());
        let expression = parse("f(x)");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee(
                    "f",
                    crate::test_context::strict_callee(Some(Type::Builtin(BuiltinType::Boolean))),
                )
                .with_callee("f", other),
            &expression,
            Outcomes::TRUE,
        );
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn length_not_false_bounds_the_length() {
        let expression = parse("length(x) <= 10");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("length", length_callee()),
            &expression,
            Outcomes::NOT_FALSE,
        );
        let x = column(&guarantees, "x");
        assert!(x.may_be_null());
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.length.low, Bound::Included(0));
        assert_eq!(unlisted.length.high, Bound::Included(10));
    }

    #[test]
    fn length_bounds_not_false_is_impossible_for_never_null() {
        let expression = parse("length(x) < 3 AND length(x) > 10");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", plain_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("length", length_callee()),
            &expression,
            Outcomes::NOT_FALSE,
        );
        assert!(guarantees.is_impossible());

        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("length", length_callee()),
            &expression,
            Outcomes::NOT_FALSE,
        );
        assert!(!guarantees.is_impossible());
        let x = column(&guarantees, "x");
        assert!(x.is_always_null());
    }

    /// Every `NULL` branch of the chain is impossible on a never-null column,
    /// so the reading keeps the bounds of its other outcome.
    #[test]
    fn a_chain_on_a_never_null_column_keeps_its_bounds() {
        for (condition, outcomes) in [
            ("length(x) <= 63 AND length(x) <= 64", Outcomes::NOT_FALSE),
            ("length(x) > 63 OR length(x) > 64", Outcomes::NOT_TRUE),
        ] {
            for ty in [None, Some(Type::Builtin(BuiltinType::Text))] {
                let mut context = ColumnContext::new().with_column("x", plain_column(ty));
                let guarantees = implied(
                    &parse(condition),
                    outcomes,
                    &sqlparser::dialect::SQLiteDialect {},
                    &mut context,
                    &Guarantees::new(),
                )
                .expect("the context resolves");
                assert!(!column(&guarantees, "x").may_be_null(), "{condition}");
                assert_eq!(length_of(&guarantees, "x").high, Bound::Included(63), "{condition}");
            }
        }
    }

    /// The guarantees `condition` taking `outcomes` leaves on the text column
    /// `x`, under PostgreSQL and under SQLite with and without a declared
    /// type, for a nullable and a never-null `x`.
    fn implied_on_text(condition: &str, outcomes: Outcomes) -> Vec<(bool, Guarantees<String>)> {
        let expression = parse(condition);
        let mut readings = Vec::new();
        for (nullable, column) in [(true, unknown_column as fn(_) -> _), (false, plain_column)] {
            let mut context = ColumnContext::new()
                .with_column("x", column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("length", length_callee());
            let guarantees = implied(
                &expression,
                outcomes,
                &PostgreSqlDialect {},
                &mut context,
                &Guarantees::new(),
            )
            .expect("the context resolves");
            readings.push((nullable, guarantees));
            for ty in [None, Some(Type::Builtin(BuiltinType::Text))] {
                let mut context = ColumnContext::new().with_column("x", column(ty));
                let guarantees = implied(
                    &expression,
                    outcomes,
                    &sqlparser::dialect::SQLiteDialect {},
                    &mut context,
                    &Guarantees::new(),
                )
                .expect("the context resolves");
                readings.push((nullable, guarantees));
            }
        }
        readings
    }

    /// Each outcome of `P IS [NOT] TRUE/FALSE` reads `P` for the truth
    /// values it leaves, so the columns inside `P` take their bounds.
    #[test]
    fn a_boolean_test_narrows_the_inputs_of_its_operand() {
        for (condition, outcomes, operand_null) in [
            ("(length(x) <= 63) IS TRUE", Outcomes::TRUE, false),
            ("(length(x) > 63) IS TRUE", Outcomes::FALSE, true),
            ("(length(x) > 63) IS FALSE", Outcomes::TRUE, false),
            ("(length(x) <= 63) IS FALSE", Outcomes::FALSE, true),
            ("(length(x) > 63) IS NOT TRUE", Outcomes::TRUE, true),
            ("(length(x) <= 63) IS NOT TRUE", Outcomes::FALSE, false),
            ("(length(x) <= 63) IS NOT FALSE", Outcomes::TRUE, true),
            ("(length(x) > 63) IS NOT FALSE", Outcomes::FALSE, false),
        ] {
            for (nullable, guarantees) in implied_on_text(condition, outcomes) {
                assert_eq!(
                    column(&guarantees, "x").may_be_null(),
                    nullable && operand_null,
                    "{condition}"
                );
                assert_eq!(length_of(&guarantees, "x").high, Bound::Included(63), "{condition}");
            }
        }
    }

    /// A compound operand of a boolean test, and a compound side of a
    /// `boolean` comparison whose `NULL` branch the reading joins, bound
    /// every column they constrain.
    #[test]
    fn a_compound_boolean_operand_bounds_its_columns() {
        for condition in [
            "(length(x) <= 63 AND x <> '') IS TRUE",
            "(length(x) <= 63 AND x <> '') IS NOT FALSE",
            "(length(x) > 63 OR x = '') IS FALSE",
            "(length(x) > 63 OR x = '') IS NOT TRUE",
            "(length(x) <= 63 AND x <> '') = true",
            "(length(x) > 63 OR x = '') = false",
        ] {
            for (_, guarantees) in implied_on_text(condition, Outcomes::NOT_FALSE) {
                assert!(
                    !column(&guarantees, "x").may_be(&PgValue::Text(String::new())),
                    "{condition}"
                );
                assert_eq!(length_of(&guarantees, "x").high, Bound::Included(63), "{condition}");
            }
        }
    }

    #[test]
    fn disjuncts_partition_on_a() {
        let expression = parse("(a IS NULL AND b IS NULL) OR (a IS NOT NULL AND b IS NOT NULL)");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("a", Evaluation::<core::convert::Infallible>::null(None))
                .with_column("b", unknown_column(None)),
            &expression,
            Outcomes::NOT_FALSE,
        );
        let b = column(&guarantees, "b");
        assert!(b.is_always_null());
    }

    #[test]
    fn not_equal_excludes_the_value() {
        let expression = parse("x <> ''");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &expression,
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert!(unlisted.excluded.contains(&PgValue::Text(String::new())));
    }

    #[test]
    fn greater_bounds_from_below() {
        let expression = parse("x > 5");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &expression,
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.numbers.low, Bound::Excluded(PgNumeric::from(5)));
    }

    #[test]
    fn greater_equal_false_bounds_from_above() {
        let expression = parse("x >= 5");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &expression,
            Outcomes::FALSE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.numbers.high, Bound::Excluded(PgNumeric::from(5)));
    }

    #[test]
    fn equality_keeps_the_value() {
        let expression = parse("x = 7");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &expression,
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Listed(listed) = x.values() else { panic!("x is listed") };
        let expected: BTreeSet<PgValue> = [PgValue::Numeric(PgNumeric::from(7))].into();
        assert_eq!(listed, &expected);
    }

    #[test]
    fn an_equality_to_a_fraction_is_impossible_for_an_integer() {
        let expression = parse("x = 3.5");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Integer)))),
            &expression,
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn between_bounds_both_sides() {
        let expression = parse("x BETWEEN 1 AND 10");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &expression,
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.numbers.low, Bound::Included(PgNumeric::from(1)));
        assert_eq!(unlisted.numbers.high, Bound::Included(PgNumeric::from(10)));
    }

    #[test]
    fn not_comparison_flips_the_outcome() {
        let expression = parse("NOT (x < 3)");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &expression,
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.numbers.low, Bound::Included(PgNumeric::from(3)));
    }

    #[test]
    fn is_null_makes_the_column_always_null() {
        let expression = parse("x IS NULL");
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", unknown_column(None)),
            &expression,
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(x.is_always_null());
    }

    #[test]
    fn is_not_null_makes_the_column_non_null() {
        let expression = parse("x IS NOT NULL");
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", unknown_column(None)),
            &expression,
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
    }

    #[test]
    fn a_text_cast_passes_the_restriction_to_the_column() {
        let expression = parse("(v)::text = 'read'::text");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("v", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &expression,
            Outcomes::TRUE,
        );
        let v = column(&guarantees, "v");
        assert!(!v.may_be_null());
        let Values::Listed(listed) = v.values() else { panic!("v is listed") };
        let expected: BTreeSet<PgValue> = [PgValue::Text("read".to_string())].into();
        assert_eq!(listed, &expected);
    }

    #[test]
    fn a_cast_array_lists_its_folded_members() {
        let expression = parse("v = ANY ((ARRAY['read', 'write'])::varchar(2)[])");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("v", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &expression,
            Outcomes::TRUE,
        );
        let v = column(&guarantees, "v");
        assert!(!v.may_be_null());
        let Values::Listed(listed) = v.values() else { panic!("v is listed") };
        let expected: BTreeSet<PgValue> =
            [PgValue::Text("re".to_string()), PgValue::Text("wr".to_string())].into();
        assert_eq!(listed, &expected);
    }

    #[test]
    fn a_bounded_varchar_cast_keeps_the_restriction_off_the_column() {
        let expression = parse("(v)::varchar(2) = 're'");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("v", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &expression,
            Outcomes::TRUE,
        );
        assert!(guarantees.reference(&"v".to_string()).is_none());
    }

    #[test]
    fn a_case_insensitive_column_cast_keeps_the_restriction_off_the_column() {
        let expression = parse("(v)::text = 'read'::text");
        let guarantees = implied_with(
            ColumnContext::new().with_column(
                "v",
                unknown_column(Some(Type::Builtin(BuiltinType::Text)))
                    .with_collation(TextRules::UNKNOWN),
            ),
            &expression,
            Outcomes::TRUE,
        );
        assert!(guarantees.reference(&"v".to_string()).is_none());
    }

    #[test]
    fn an_any_over_a_column_array_is_not_impossible() {
        let expression = parse("x = ANY (ARRAY[col])");
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("col", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &expression,
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(matches!(x.values(), Values::Unlisted(_)));
    }

    /// The guarantees `expression` takes `outcomes` under, over the column
    /// `x` and a nested query projecting `v` over several rows.
    fn quantified(
        x: Evaluation,
        v: Evaluation,
        sql: &str,
        outcomes: Outcomes,
    ) -> Guarantees<String> {
        let context = ColumnContext::new()
            .with_column("x", x)
            .with_query(Rows { none: false, one: false, many: true }, v);
        implied_with(context, &parse(sql), outcomes)
    }

    #[test]
    fn numeric_any_all_restrict_as_postgres_reads_them() {
        let x = plain_column(Some(Type::Builtin(BuiltinType::Numeric(None))));
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(3), PgValue::Integer(5)])),
        );
        let open = || Bound::Unbounded;
        let inc = |n: i64| Bound::Included(PgNumeric::from(n));
        let exc = |n: i64| Bound::Excluded(PgNumeric::from(n));
        let expected: &[(&str, Outcomes, Bound<PgNumeric>, Bound<PgNumeric>)] = &[
            ("x < ANY (SELECT v FROM q)", Outcomes::TRUE, open(), exc(5)),
            ("x < ANY (SELECT v FROM q)", Outcomes::FALSE, inc(3), open()),
            ("x <= ANY (SELECT v FROM q)", Outcomes::TRUE, open(), inc(5)),
            ("x <= ANY (SELECT v FROM q)", Outcomes::FALSE, exc(3), open()),
            ("x > ANY (SELECT v FROM q)", Outcomes::TRUE, exc(3), open()),
            ("x > ANY (SELECT v FROM q)", Outcomes::FALSE, open(), inc(5)),
            ("x >= ANY (SELECT v FROM q)", Outcomes::TRUE, inc(3), open()),
            ("x >= ANY (SELECT v FROM q)", Outcomes::FALSE, open(), exc(5)),
            ("x < ALL (SELECT v FROM q)", Outcomes::TRUE, open(), exc(5)),
            ("x < ALL (SELECT v FROM q)", Outcomes::FALSE, inc(3), open()),
            ("x <= ALL (SELECT v FROM q)", Outcomes::TRUE, open(), inc(5)),
            ("x <= ALL (SELECT v FROM q)", Outcomes::FALSE, exc(3), open()),
            ("x > ALL (SELECT v FROM q)", Outcomes::TRUE, exc(3), open()),
            ("x > ALL (SELECT v FROM q)", Outcomes::FALSE, open(), inc(5)),
            ("x >= ALL (SELECT v FROM q)", Outcomes::TRUE, inc(3), open()),
            ("x >= ALL (SELECT v FROM q)", Outcomes::FALSE, open(), exc(5)),
            // An array holds every member on every row, so the readings
            // against every member bound `x` at the far member.
            ("x < ANY (ARRAY[3, 5])", Outcomes::FALSE, inc(5), open()),
            ("x <= ANY (ARRAY[3, 5])", Outcomes::FALSE, exc(5), open()),
            ("x > ANY (ARRAY[3, 5])", Outcomes::FALSE, open(), inc(3)),
            ("x >= ANY (ARRAY[3, 5])", Outcomes::FALSE, open(), exc(3)),
            ("x < ALL (ARRAY[3, 5])", Outcomes::TRUE, open(), exc(3)),
            ("x <= ALL (ARRAY[3, 5])", Outcomes::TRUE, open(), inc(3)),
            ("x > ALL (ARRAY[3, 5])", Outcomes::TRUE, exc(5), open()),
            ("x >= ALL (ARRAY[3, 5])", Outcomes::TRUE, inc(5), open()),
        ];
        for (sql, outcomes, low, high) in expected {
            let guarantees = quantified(x.clone(), v.clone(), sql, *outcomes);
            let x = column(&guarantees, "x");
            assert!(!x.may_be_null(), "{sql} {outcomes:?}");
            let Values::Unlisted(unlisted) = x.values() else { panic!("{sql} {outcomes:?}") };
            assert_eq!(unlisted.numbers.low, *low, "{sql} {outcomes:?}");
            assert_eq!(unlisted.numbers.high, *high, "{sql} {outcomes:?}");
        }
    }

    /// Non-`NULL` integers holding `values`.
    fn listed_integers(values: &[i64]) -> Evaluation {
        Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            false,
            Raises::Never,
            Values::Listed(values.iter().copied().map(PgValue::Integer).collect()),
        )
    }

    /// The nullable integer columns `o` and `k` beside a nested query
    /// projecting `{1, 2}` and `{5}` over `rows`.
    fn row_context(rows: Rows) -> ColumnContext {
        let int = || unknown_column(Some(Type::Builtin(BuiltinType::Integer)));
        ColumnContext::new()
            .with_column("o", int())
            .with_column("k", int())
            .with_query_columns(rows, vec![listed_integers(&[1, 2]), listed_integers(&[5])])
    }

    /// Whether `held` admits exactly the non-`NULL` integers `values` among
    /// `1` to `5`.
    fn holds_only(held: &Evaluation, values: &[i64]) -> bool {
        !held.may_be_null()
            && (1..=5).all(|value| held.may_be(&PgValue::Integer(value)) == values.contains(&value))
    }

    /// A row reading equal to some query row holds, in each field, a value
    /// of the column in its position.
    #[test]
    fn a_row_equal_to_a_query_row_narrows_each_field() {
        let possibly_empty = Rows { none: true, one: true, many: true };
        let nonempty = Rows { none: false, one: true, many: true };
        for (rows, sql, outcomes) in [
            (possibly_empty, "(o, k) IN (SELECT * FROM q)", Outcomes::TRUE),
            (possibly_empty, "(o, k) = ANY (SELECT * FROM q)", Outcomes::TRUE),
            (possibly_empty, "(o, k) NOT IN (SELECT * FROM q)", Outcomes::FALSE),
            (possibly_empty, "(o, k) <> ALL (SELECT * FROM q)", Outcomes::FALSE),
            (nonempty, "(o, k) = ALL (SELECT * FROM q)", Outcomes::TRUE),
            (nonempty, "(o, k) <> ANY (SELECT * FROM q)", Outcomes::FALSE),
            (possibly_empty, "ROW(o, k) IN (SELECT * FROM q)", Outcomes::TRUE),
        ] {
            let guarantees = implied_with(row_context(rows), &parse(sql), outcomes);
            assert!(holds_only(column(&guarantees, "o"), &[1, 2]), "{sql}");
            assert!(holds_only(column(&guarantees, "k"), &[5]), "{sql}");
        }
    }

    /// A row unequal to the query rows may differ in any one field, and an
    /// empty query or an ordering decides nothing of a field.
    #[test]
    fn a_row_unequal_to_the_query_rows_narrows_no_field() {
        let possibly_empty = Rows { none: true, one: true, many: true };
        for (sql, outcomes) in [
            ("(o, k) IN (SELECT * FROM q)", Outcomes::FALSE),
            ("(o, k) IN (SELECT * FROM q)", Outcomes::NULL),
            ("(o, k) NOT IN (SELECT * FROM q)", Outcomes::TRUE),
            ("(o, k) = ALL (SELECT * FROM q)", Outcomes::TRUE),
            ("(o, k) <> ANY (SELECT * FROM q)", Outcomes::FALSE),
            ("(o, k) < ANY (SELECT * FROM q)", Outcomes::TRUE),
        ] {
            let guarantees = implied_with(row_context(possibly_empty), &parse(sql), outcomes);
            for field in ["o", "k"] {
                let open = guarantees
                    .reference(&field.to_string())
                    .is_none_or(|held| held.may_be_null() && held.may_be(&PgValue::Integer(3)));
                assert!(open, "{sql} {outcomes:?} {field}");
            }
        }
    }

    /// A row comparison whose outcome every field comparison takes narrows
    /// each field.
    #[test]
    fn a_row_comparison_every_field_takes_narrows_each_field() {
        for (sql, outcomes) in [
            ("(o, k) = (1, 5)", Outcomes::TRUE),
            ("ROW(o, k) = ROW(1, 5)", Outcomes::TRUE),
            ("(o, k) <> (1, 5)", Outcomes::FALSE),
            ("(o, k) IS NOT DISTINCT FROM (1, 5)", Outcomes::TRUE),
            ("(o, k) IS DISTINCT FROM (1, 5)", Outcomes::FALSE),
        ] {
            let guarantees = implied_with(row_context(Rows::ONE), &parse(sql), outcomes);
            assert!(holds_only(column(&guarantees, "o"), &[1]), "{sql}");
            assert!(holds_only(column(&guarantees, "k"), &[5]), "{sql}");
        }
    }

    /// A row comparison any one field may decide narrows no field.
    #[test]
    fn a_row_comparison_one_field_decides_narrows_no_field() {
        for (sql, outcomes) in [
            ("(o, k) = (1, 5)", Outcomes::FALSE),
            ("(o, k) = (1, 5)", Outcomes::NULL),
            ("(o, k) <> (1, 5)", Outcomes::TRUE),
            ("(o, k) <> (1, 5)", Outcomes::NULL),
            ("(o, k) IS DISTINCT FROM (1, 5)", Outcomes::TRUE),
            ("(o, k) IS NOT DISTINCT FROM (1, 5)", Outcomes::FALSE),
        ] {
            let guarantees = implied_with(row_context(Rows::ONE), &parse(sql), outcomes);
            assert!(!guarantees.is_impossible(), "{sql} {outcomes:?}");
            for field in ["o", "k"] {
                assert!(
                    guarantees.reference(&field.to_string()).is_none(),
                    "{sql} {outcomes:?} {field}"
                );
            }
        }
    }

    /// A comparison of rows of different widths raises, so it takes no
    /// outcome.
    #[test]
    fn a_comparison_of_rows_of_different_widths_takes_no_outcome() {
        for (sql, outcomes) in [
            ("(o, k) = (1, 5, 6)", Outcomes::TRUE),
            ("(o, k) <> (1, 5, 6)", Outcomes::FALSE),
            ("(o, k) IS NOT DISTINCT FROM (1, 5, 6)", Outcomes::TRUE),
        ] {
            let guarantees = implied_with(row_context(Rows::ONE), &parse(sql), outcomes);
            assert!(guarantees.is_impossible(), "{sql} {outcomes:?}");
        }
    }

    /// A row comparison narrows the terms that follow it in a conjunction.
    #[test]
    fn a_row_comparison_narrows_the_conjuncts_after_it() {
        let evaluation =
            crate::test_context::read(row_context(Rows::ONE), "(o, k) = (1, 5) AND o = 3");
        assert!(!evaluation.may_be_true());
    }

    /// A row membership narrows the terms that follow it in a conjunction.
    #[test]
    fn a_row_membership_narrows_the_conjuncts_after_it() {
        let evaluation = crate::test_context::read(
            row_context(Rows::ONE),
            "(o, k) IN (SELECT * FROM q) AND o = 3",
        );
        assert!(!evaluation.may_be_true());
    }

    /// `IN` over an all-`NULL` projection reads `FALSE` on its empty rows,
    /// whatever `x` holds.
    #[test]
    fn an_in_subquery_over_an_always_null_column_reads_false_on_empty_rows() {
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            true,
            Raises::Never,
            Values::none(),
        );
        let guarantees = quantified_over(
            Rows { none: true, one: false, many: true },
            unknown_column(Some(Type::Builtin(BuiltinType::Integer))),
            v,
            "x IN (SELECT v FROM q)",
            Outcomes::FALSE,
        );
        assert!(!guarantees.is_impossible());
    }

    /// `IN` over an all-`NULL` projection never reads `TRUE`, and `= ALL`
    /// over two distinct cast members never does either.
    #[test]
    fn a_member_set_no_value_can_satisfy_is_impossible_to_read_true() {
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            true,
            Raises::Never,
            Values::none(),
        );
        let guarantees = quantified_over(
            Rows { none: false, one: true, many: true },
            unknown_column(Some(Type::Builtin(BuiltinType::Integer))),
            v,
            "x IN (SELECT v FROM q)",
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x = ALL (ARRAY[1, 2]::numeric[])"),
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
    }

    /// A member that is not a constant holds one of its values on each row,
    /// so `IN` reads its values as a possibility, not as members all at once.
    #[test]
    fn an_in_list_member_that_is_not_a_constant_reads_one_value() {
        let listed = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(1), PgValue::Integer(2)])),
        );
        let context = || {
            ColumnContext::new().with_column("x", listed.clone()).with_column("y", listed.clone())
        };
        for (sql, outcomes) in [("x IN (y)", Outcomes::FALSE), ("x NOT IN (y)", Outcomes::TRUE)] {
            let guarantees = implied_with(context(), &parse(sql), outcomes);
            assert!(!guarantees.is_impossible(), "{sql}");
            assert!(column(&guarantees, "x").may_be(&PgValue::Integer(1)), "{sql}");
        }
        // A nullable member reads `NULL` for any non-`NULL` `x` on its
        // `NULL` rows.
        let context = || context().with_column("z", listed.clone().with_null(true));
        let guarantees = implied_with(context(), &parse("x IN (z)"), Outcomes::NULL);
        assert!(column(&guarantees, "x").may_be(&PgValue::Integer(1)));
        // Constant members are all present on every row.
        let guarantees = implied_with(context(), &parse("x IN (1, 3)"), Outcomes::FALSE);
        assert!(!column(&guarantees, "x").may_be(&PgValue::Integer(1)));
    }

    /// A value-less other side reads `NULL` everywhere, so no input takes an
    /// equality outcome.
    #[test]
    fn a_value_less_side_admits_no_equality_outcome() {
        let nothing = Evaluation::<core::convert::Infallible>::null(Some(Type::Builtin(
            BuiltinType::Integer,
        )));
        for is_true in [true, false] {
            let restriction = super::equality(
                Family::Single,
                CmpOp::Eq,
                is_true,
                &nothing,
                &ColumnContext::new(),
            );
            assert!(matches!(restriction, Restriction::Dead));
        }
    }

    /// An ordering against listed text leaves an unlisted side's values
    /// open.
    #[test]
    fn an_ordering_against_listed_text_keeps_an_unlisted_side_open() {
        let byte = |text: &str| PgValue::Text(text.to_string());
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([byte("a"), byte("e")])),
        )
        .with_collation(TextRules::C);
        let guarantees = quantified(
            plain_column(Some(Type::Builtin(BuiltinType::Text))).with_collation(TextRules::C),
            v,
            "x < ANY (SELECT v FROM q)",
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(matches!(column(&guarantees, "x").values(), Values::Unlisted(_)));
    }

    /// `<> ANY` reads `FALSE` on an empty row set whatever `x` holds.
    #[test]
    fn an_any_reading_false_over_possibly_empty_rows_admits_every_value() {
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(1), PgValue::Integer(2)])),
        );
        let guarantees = quantified_over(
            Rows { none: true, one: false, many: true },
            plain_column(Some(Type::Builtin(BuiltinType::Integer))),
            v,
            "x <> ANY (SELECT v FROM q)",
            Outcomes::FALSE,
        );
        assert!(!guarantees.is_impossible());
    }

    /// `< ANY` reads `FALSE` on an empty row set whatever `x` holds.
    #[test]
    fn a_less_any_reading_false_over_possibly_empty_rows_admits_every_value() {
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval {
                    low: Bound::Included(PgNumeric::from(0)),
                    high: Bound::Unbounded,
                },
                length: Interval::unbounded(),
            }),
        );
        let guarantees = quantified_over(
            Rows { none: true, one: false, many: true },
            plain_column(Some(Type::Builtin(BuiltinType::Numeric(None)))),
            v,
            "x < ANY (SELECT v FROM q)",
            Outcomes::FALSE,
        );
        assert!(!guarantees.is_impossible());
    }

    /// A listed date `> ALL` reading true keeps the values past the
    /// minimum, since a row set may hold the minimum alone.
    #[test]
    fn a_listed_date_all_reading_true_keeps_the_values_past_the_min() {
        let day =
            |text: &str| PgValue::Date(sql_values::postgres::parse_date(text).expect("a date"));
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Date)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([day("2024-01-01"), day("2024-06-01")])),
        );
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Date)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([day("2024-03-01"), day("2025-01-01")])),
        );
        let guarantees = quantified_over(
            Rows { none: false, one: false, many: true },
            x,
            v,
            "x > ALL (SELECT v FROM q)",
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        let Values::Listed(listed) = x.values() else { panic!("x stays listed") };
        let expected = BTreeSet::from([day("2024-03-01"), day("2025-01-01")]);
        assert_eq!(listed, &expected);
    }

    #[test]
    fn a_null_member_keeps_the_rows_postgres_reads_as_null() {
        let x = plain_column(Some(Type::Builtin(BuiltinType::Numeric(None))));
        let admits = |sql: &str, value: i64| {
            let guarantees = implied_with(
                ColumnContext::new().with_column("x", x.clone()),
                &parse(sql),
                Outcomes::NULL,
            );
            column(&guarantees, "x").may_be(&PgValue::Numeric(PgNumeric::from(value)))
        };
        assert!(admits("x <> ALL (ARRAY[3, NULL])", 1));
        assert!(admits("x <> ANY (ARRAY[3, NULL])", 3));
        assert!(admits("x < ANY (ARRAY[0, NULL])", 5));
        assert!(admits("x > ALL (ARRAY[0, NULL])", 1));
        assert!(admits("x = ANY (ARRAY[3, NULL])", 1));
        assert!(admits("x = ALL (ARRAY[3, NULL])", 3));
    }

    /// Parentheses around the array of an `ANY` leave its members read.
    #[test]
    fn any_reads_a_parenthesised_array() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", plain_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x = ANY ((ARRAY[3, 5]))"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(x.may_be(&PgValue::Numeric(PgNumeric::from(3))));
        assert!(!x.may_be(&PgValue::Numeric(PgNumeric::from(4))));
    }

    /// `ANY` over a multidimensional constructor reads every element, a
    /// `NULL` one among them.
    #[test]
    fn any_reads_every_element_of_a_multidimensional_constructor() {
        for sql in ["x = ANY (ARRAY[[1, 2], [3, 5]])", "x = ANY (ARRAY[[1, NULL], [3, 5]])"] {
            let guarantees = implied_with(
                ColumnContext::new().with_column(
                    "x",
                    plain_column(Some(Type::Builtin(BuiltinType::Numeric(None)))),
                ),
                &parse(sql),
                Outcomes::TRUE,
            );
            let x = column(&guarantees, "x");
            assert!(x.may_be(&PgValue::Numeric(PgNumeric::from(5))), "{sql}");
            assert!(!x.may_be(&PgValue::Numeric(PgNumeric::from(4))), "{sql}");
        }
    }

    /// An untyped literal term reads through the `boolean` input.
    #[test]
    fn an_untyped_literal_term_reads_as_a_boolean() {
        let context = || {
            ColumnContext::new()
                .with_column("b", plain_column(Some(Type::Builtin(BuiltinType::Boolean))))
        };
        assert!(!implied_with(context(), &parse("'t' AND b"), Outcomes::TRUE).is_impossible());
        assert!(!implied_with(context(), &parse("'f' OR b"), Outcomes::FALSE).is_impossible());
        assert!(implied_with(context(), &parse("'f' AND b"), Outcomes::TRUE).is_impossible());
    }

    /// An untyped ordering bound reads as the column type.
    #[test]
    fn an_untyped_ordering_bound_reads_as_the_column_type() {
        let x = plain_column(Some(Type::Builtin(BuiltinType::Numeric(None))));
        let admits = |sql: &str, outcomes: Outcomes, value: &str| {
            let guarantees = implied_with(
                ColumnContext::new().with_column("x", x.clone()),
                &parse(sql),
                outcomes,
            );
            let number = PgNumeric::parse(value).expect("a number");
            !guarantees.is_impossible()
                && column(&guarantees, "x").may_be(&PgValue::Numeric(number))
        };
        assert!(admits("x BETWEEN 1 AND '2'", Outcomes::TRUE, "1.5"));
        assert!(admits("x BETWEEN 1 AND '2'", Outcomes::TRUE, "2"));
        assert!(admits("x BETWEEN 1 AND '2'", Outcomes::FALSE, "2.25"));
        assert!(!admits("x <= '2'", Outcomes::TRUE, "2.25"));
    }

    #[test]
    fn an_untyped_literal_reads_as_the_column_type() {
        let x = plain_column(Some(Type::Builtin(BuiltinType::Numeric(None))));
        // `x = '1'` reads the literal as `numeric`, so only one survives.
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x.clone()),
            &parse("x = '1'"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        let evaluation = column(&guarantees, "x");
        assert!(evaluation.may_be(&PgValue::Numeric(PgNumeric::from(1))));
        assert!(!evaluation.may_be(&PgValue::Numeric(PgNumeric::from(2))));
        // `x IN (1, '2')` reads both members as `numeric`.
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x.clone()),
            &parse("x IN (1, '2')"),
            Outcomes::TRUE,
        );
        let evaluation = column(&guarantees, "x");
        assert!(evaluation.may_be(&PgValue::Numeric(PgNumeric::from(1))));
        assert!(evaluation.may_be(&PgValue::Numeric(PgNumeric::from(2))));
        assert!(!evaluation.may_be(&PgValue::Numeric(PgNumeric::from(3))));
        // `b = 'true'` reads the literal as `boolean`, so `b` stays true.
        let b = plain_column(Some(Type::Builtin(BuiltinType::Boolean)));
        let guarantees = implied_with(
            ColumnContext::new().with_column("b", b.clone()),
            &parse("b = 'true'"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        let evaluation = column(&guarantees, "b");
        assert!(evaluation.may_be(&PgValue::Boolean(true)));
        assert!(!evaluation.may_be(&PgValue::Boolean(false)));
        // `x = 'abc'` raises on every row, so it is never `TRUE`.
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x.clone()),
            &parse("x = 'abc'"),
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
        // An unlisted untyped side reads no membership.
        let any = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Unknown)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        assert!(
            super::reinterpreted_as(
                &any,
                Some(Type::Builtin(BuiltinType::Numeric(None))).as_ref(),
                &ColumnContext::new()
            )
            .is_none()
        );
        // A literal the type's input refuses drops out of the membership.
        let literals = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Unknown)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Text("1".to_string()),
                PgValue::Text("abc".to_string()),
            ])),
        );
        let read = super::reinterpreted_as(
            &literals,
            Some(Type::Builtin(BuiltinType::Numeric(None))).as_ref(),
            &ColumnContext::new(),
        );
        assert_eq!(
            read.as_ref().and_then(Evaluation::<core::convert::Infallible>::constant),
            Some(&PgValue::Numeric(PgNumeric::from(1)))
        );
        // A `jsonb` `null` re-read as a scalar type is `NULL`.
        let mixed = Evaluation::<core::convert::Infallible>::new(
            None,
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Text("1".to_string()),
                PgValue::Jsonb(sql_values::postgres::PgJsonb::parse("null").unwrap()),
            ])),
        );
        let read = super::reinterpreted_as(
            &mixed,
            Some(Type::Builtin(BuiltinType::Integer)).as_ref(),
            &ColumnContext::new(),
        )
        .expect("every member casts");
        assert!(read.may_be_null());
        assert_eq!(read.constant_value(), Some(&PgValue::Integer(1)));
    }

    #[test]
    fn not_equal_quantifiers_restrict_as_postgres_reads_them() {
        let x = plain_column(Some(Type::Builtin(BuiltinType::Numeric(None))));
        let admits = |guarantees: &Guarantees<String>, value: i64| {
            column(guarantees, "x").may_be(&PgValue::Numeric(PgNumeric::from(value)))
        };
        // `x <> ANY (ARRAY[1, 2])` true holds for `x = 1`, so no value drops.
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x.clone()),
            &parse("x <> ANY (ARRAY[1, 2])"),
            Outcomes::TRUE,
        );
        assert!(admits(&guarantees, 1));
        assert!(admits(&guarantees, 3));
        // `x <> ANY (ARRAY[1, 2])` false needs `x` to equal every member.
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x.clone()),
            &parse("x <> ANY (ARRAY[1, 2])"),
            Outcomes::FALSE,
        );
        assert!(guarantees.is_impossible());
        // `x <> ALL (ARRAY[1, 2])` true keeps `x` apart from both members.
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x.clone()),
            &parse("x <> ALL (ARRAY[1, 2])"),
            Outcomes::TRUE,
        );
        assert!(!admits(&guarantees, 1));
        assert!(!admits(&guarantees, 2));
        assert!(admits(&guarantees, 3));
        // `x <> ALL (ARRAY[1, 2])` false is one of the members.
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x.clone()),
            &parse("x <> ALL (ARRAY[1, 2])"),
            Outcomes::FALSE,
        );
        assert!(admits(&guarantees, 1));
        assert!(admits(&guarantees, 2));
        assert!(!admits(&guarantees, 3));
        // A single member still decides.
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x.clone()),
            &parse("x <> ANY (ARRAY[1])"),
            Outcomes::TRUE,
        );
        assert!(!admits(&guarantees, 1));
        assert!(admits(&guarantees, 2));
    }

    #[test]
    fn an_all_null_over_a_null_member_keeps_the_equal_value() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x = ALL (ARRAY[1, NULL])"),
            Outcomes::NULL,
        );
        assert!(!guarantees.is_impossible());
        let x = column(&guarantees, "x");
        assert!(x.may_be_null());
        assert!(x.may_be(&PgValue::Numeric(PgNumeric::from(1))));
        assert!(!x.may_be(&PgValue::Numeric(PgNumeric::from(2))));
    }

    #[test]
    fn text_any_all_restrict_as_postgres_reads_them() {
        // `x` holds two byte-ordered values, and the query projects `a` and
        // `e` around them.
        let byte = |text: &str| PgValue::Text(text.to_string());
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([byte("`"), byte("b")])),
        )
        .with_collation(TextRules::C);
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([byte("a"), byte("e")])),
        )
        .with_collation(TextRules::C);
        let keeps: BTreeSet<PgValue> = [byte("`"), byte("b")].into();
        let only_b: BTreeSet<PgValue> = [byte("b")].into();
        let expected: &[(&str, Outcomes, &BTreeSet<PgValue>)] = &[
            ("x < ANY (SELECT v FROM q)", Outcomes::TRUE, &keeps),
            ("x < ANY (SELECT v FROM q)", Outcomes::FALSE, &only_b),
            ("x <= ANY (SELECT v FROM q)", Outcomes::TRUE, &keeps),
            ("x <= ANY (SELECT v FROM q)", Outcomes::FALSE, &only_b),
            ("x > ANY (SELECT v FROM q)", Outcomes::TRUE, &only_b),
            ("x > ANY (SELECT v FROM q)", Outcomes::FALSE, &keeps),
            ("x >= ANY (SELECT v FROM q)", Outcomes::TRUE, &only_b),
            ("x >= ANY (SELECT v FROM q)", Outcomes::FALSE, &keeps),
            ("x < ALL (SELECT v FROM q)", Outcomes::TRUE, &keeps),
            ("x < ALL (SELECT v FROM q)", Outcomes::FALSE, &only_b),
            ("x <= ALL (SELECT v FROM q)", Outcomes::TRUE, &keeps),
            ("x <= ALL (SELECT v FROM q)", Outcomes::FALSE, &only_b),
            ("x > ALL (SELECT v FROM q)", Outcomes::TRUE, &only_b),
            ("x > ALL (SELECT v FROM q)", Outcomes::FALSE, &keeps),
            ("x >= ALL (SELECT v FROM q)", Outcomes::TRUE, &only_b),
            ("x >= ALL (SELECT v FROM q)", Outcomes::FALSE, &keeps),
        ];
        for (sql, outcomes, listed) in expected {
            let guarantees = quantified(x.clone(), v.clone(), sql, *outcomes);
            assert!(!guarantees.is_impossible(), "{sql} {outcomes:?}");
            let x = column(&guarantees, "x");
            let Values::Listed(values) = x.values() else { panic!("{sql} {outcomes:?}") };
            assert_eq!(values, *listed, "{sql} {outcomes:?}");
        }
    }

    /// A dialect that counts the characters of any call's first argument.
    struct CountsAnyArgument;

    impl crate::ContextFreeDialect for CountsAnyArgument {}

    impl<C: Context> EvalDialect<C> for CountsAnyArgument {
        fn counted_length_argument(
            &self,
            _call: &Function,
            _callees: &[crate::Callee<C::Type>],
        ) -> Option<(usize, LengthUnit)> {
            Some((0, LengthUnit::Characters))
        }
    }

    /// The guarantees `expression` takes `outcomes` under, with the generic
    /// dialect.
    fn implied_generic(
        context: ColumnContext,
        expression: &Expr,
        outcomes: Outcomes,
    ) -> Guarantees<String> {
        let mut context = context;
        implied(
            expression,
            outcomes,
            &sqlparser::dialect::GenericDialect {},
            &mut context,
            &Guarantees::new(),
        )
        .expect("the context resolves")
    }

    /// The guarantees `expression` takes `outcomes` under, with a dialect
    /// that counts the first argument's characters in every call.
    fn implied_counting(
        context: ColumnContext,
        expression: &Expr,
        outcomes: Outcomes,
    ) -> Guarantees<String> {
        let mut context = context;
        implied(expression, outcomes, &CountsAnyArgument {}, &mut context, &Guarantees::new())
            .expect("the context resolves")
    }

    /// The guarantees `sql` takes `outcomes` under over `x` and a query
    /// projecting `v` over `rows`.
    fn quantified_over(
        rows: Rows,
        x: Evaluation,
        v: Evaluation,
        sql: &str,
        outcomes: Outcomes,
    ) -> Guarantees<String> {
        let context = ColumnContext::new().with_column("x", x).with_query(rows, v);
        implied_with(context, &parse(sql), outcomes)
    }

    /// A subquery's rows may hold any of the values its column may hold, so
    /// a condition read against every row reads against one row backward.
    #[test]
    fn a_subquery_condition_reads_any_row_backward() {
        let int4 = Some(Type::Builtin(BuiltinType::Integer));
        let listed = Evaluation::<core::convert::Infallible>::new(
            int4.clone(),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(1), PgValue::Integer(2)])),
        );
        let rows = Rows { none: false, one: true, many: true };
        for (sql, outcomes) in [
            ("x = ANY (SELECT y FROM t)", Outcomes::FALSE),
            ("x IN (SELECT y FROM t)", Outcomes::FALSE),
            ("x <> ALL (SELECT y FROM t)", Outcomes::TRUE),
            ("x < ALL (SELECT y FROM t)", Outcomes::TRUE),
        ] {
            let guarantees = quantified_over(rows, listed.clone(), listed.clone(), sql, outcomes);
            assert!(!guarantees.is_impossible(), "{sql}");
            let x = guarantees.reference(&"x".to_string());
            assert!(x.is_none_or(|x| x.may_be(&PgValue::Integer(1))), "{sql}");
        }
        // An empty row set reads `FALSE` to `ANY` whatever `x` holds.
        let one = Evaluation::<core::convert::Infallible>::known(PgValue::Integer(1), int4);
        let rows = Rows { none: true, one: true, many: false };
        let guarantees = quantified_over(
            rows,
            listed.clone(),
            one,
            "x = ANY (SELECT y FROM t)",
            Outcomes::FALSE,
        );
        let x = guarantees.reference(&"x".to_string());
        assert!(x.is_none_or(|x| x.may_be(&PgValue::Integer(1))));
    }

    #[test]
    fn no_outcome_marks_the_guarantees_impossible() {
        let expression = parse("x IS NULL");
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", unknown_column(None)),
            &expression,
            Outcomes::NONE,
        );
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn a_multi_outcome_admitting_no_single_is_impossible() {
        // `x` is certainly `true`, so `NOT TRUE` admits nothing.
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Boolean)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Boolean(true)])),
        );
        let guarantees =
            implied_with(ColumnContext::new().with_column("x", x), &parse("x"), Outcomes::NOT_TRUE);
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn a_non_boolean_subject_narrows_only_its_null() {
        // PostgreSQL refuses a non-`boolean` condition, read here under a
        // dialect that reads it as some `boolean`.
        let implied_with = |context: ColumnContext, expression: &Expr, outcomes: Outcomes| {
            let mut context = context;
            let dialect = sqlparser::dialect::GenericDialect {};
            implied(expression, outcomes, &dialect, &mut context, &Guarantees::new())
                .expect("the context resolves")
        };
        let expression = parse("x");
        // A `true` or `false` outcome narrows only the `NULL` possibility.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &expression,
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(!nullable(&guarantees, "x"));
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &expression,
            Outcomes::FALSE,
        );
        assert!(!guarantees.is_impossible());
        assert!(!nullable(&guarantees, "x"));
        // `x IS TRUE` keeps every value a non-`boolean` `x` may hold.
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Numeric(PgNumeric::from(1)),
                PgValue::Numeric(PgNumeric::from(2)),
            ])),
        );
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x),
            &parse("x IS TRUE"),
            Outcomes::TRUE,
        );
        assert!(column(&guarantees, "x").may_be(&PgValue::Numeric(PgNumeric::from(2))));
        // A `NULL` outcome narrows a nullable subject to `NULL` alone.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &expression,
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "x").is_always_null());
        // A never-`NULL` subject admits no outcome at all.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", plain_column(Some(Type::Builtin(BuiltinType::Text)))),
            &expression,
            Outcomes::NULL,
        );
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn a_nested_parenthesis_reads_the_inner_expression() {
        // Outer parentheses read the inner expression.
        let expression = parse("((x IS NULL))");
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", unknown_column(None)),
            &expression,
            Outcomes::TRUE,
        );
        assert!(column(&guarantees, "x").is_always_null());
    }

    #[test]
    fn an_unrelated_unary_op_keeps_the_outcome_on_the_expression() {
        // PostgreSQL raises on `+x` for a boolean `x`; the forward pass
        // keeps the type with unlisted values, and the subject stays on the
        // expression it names.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("+x"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", plain_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("+x"),
            Outcomes::NULL,
        );
        assert!(guarantees.is_impossible());
    }

    /// PostgreSQL has no `+` for booleans, so the pair raises and the
    /// outcome is ruled out.
    #[test]
    fn an_operator_less_binary_op_rules_out_the_outcome() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("x + y"),
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn a_true_conjunction_makes_both_sides_true() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("a", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                .with_column("b", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("a AND b"),
            Outcomes::TRUE,
        );
        for name in ["a", "b"] {
            let side = column(&guarantees, name);
            assert!(!side.may_be_null(), "{name} is non-NULL");
            assert!(side.may_be_true(), "{name} may be true");
            assert!(!side.may_be_false(), "{name} is not false");
        }
    }

    #[test]
    fn a_false_conjunction_keeps_no_single_side() {
        // Either side may be the false one, and `FALSE` settles the chain
        // on its own, so each side is left open.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("a", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                .with_column("b", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("a AND b"),
            Outcomes::FALSE,
        );
        assert!(guarantees.reference(&"a".to_string()).is_none());
        assert!(guarantees.reference(&"b".to_string()).is_none());
    }

    #[test]
    fn a_null_conjunction_keeps_a_null_side_and_a_true_side() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("a", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                .with_column("b", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("a AND b"),
            Outcomes::NULL,
        );
        // The `NULL` outcome needs one side `NULL` and the other not false.
        let a = column(&guarantees, "a");
        assert!(a.may_be_null());
        assert!(a.may_be_true());
        assert!(!a.may_be_false());
        let b = column(&guarantees, "b");
        assert!(b.may_be_null());
        assert!(b.may_be_true());
        assert!(!b.may_be_false());
    }

    #[test]
    fn a_true_disjunction_keeps_no_single_side() {
        // Either side may be the true one, so neither is constrained on its
        // own.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("a", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                .with_column("b", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("a OR b"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"a".to_string()).is_none());
        assert!(guarantees.reference(&"b".to_string()).is_none());
    }

    #[test]
    fn a_false_disjunction_makes_both_sides_false() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("a", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                .with_column("b", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("a OR b"),
            Outcomes::FALSE,
        );
        for name in ["a", "b"] {
            let side = column(&guarantees, name);
            assert!(!side.may_be_null(), "{name} is non-NULL");
            assert!(side.may_be_false(), "{name} is false");
            assert!(!side.may_be_true(), "{name} is not true");
        }
    }

    #[test]
    fn a_null_disjunction_keeps_false_or_null_sides() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("a", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                .with_column("b", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("a OR b"),
            Outcomes::NULL,
        );
        // `NULL OR b` is `NULL` only when `b` is not true, and the other
        // branch around.
        for name in ["a", "b"] {
            let side = column(&guarantees, name);
            assert!(side.may_be_null(), "{name} may be NULL");
            assert!(side.may_be_false(), "{name} may be false");
            assert!(!side.may_be_true(), "{name} is not true");
        }
    }

    #[test]
    fn a_true_chain_past_the_depth_limit_narrows_only_what_it_reaches() {
        // A right-nested chain walks one depth per term, so a spine past the
        // depth limit stops narrowing and leaves the rest open
        let identifier = |name: &str| Expr::Identifier(sqlparser::ast::Ident::new(name));
        let mut expression = identifier("a32");
        for i in (0..32).rev() {
            expression = Expr::BinaryOp {
                left: Box::new(identifier(&format!("a{i}"))),
                op: BinaryOperator::And,
                right: Box::new(expression),
            };
        }
        let mut context = ColumnContext::new();
        for i in 0..33 {
            context = context.with_column(
                &format!("a{i}"),
                unknown_column(Some(Type::Builtin(BuiltinType::Boolean))),
            );
        }
        let guarantees = implied_with(context, &expression, Outcomes::TRUE);
        assert!(!guarantees.is_impossible());
        // The terms reached stay restricted by the true outcome
        for name in ["a29", "a30"] {
            let term = column(&guarantees, name);
            assert!(term.may_be_true(), "{name} may be true");
            assert!(!term.may_be_false(), "{name} is not false");
            assert!(!term.may_be_null(), "{name} is not NULL");
        }
        // The terms past the limit are left open
        assert!(guarantees.reference(&"a31".to_string()).is_none());
        assert!(guarantees.reference(&"a32".to_string()).is_none());
    }

    #[test]
    fn a_null_chain_past_the_depth_limit_narrows_only_what_it_reaches() {
        // A right-nested chain taking `NULL` reads each term's `NULL` and
        // not-true sides together, one depth per term, so the spine past the
        // depth limit stops narrowing and leaves the rest open
        let identifier = |name: &str| Expr::Identifier(sqlparser::ast::Ident::new(name));
        let mut expression = identifier("a32");
        for i in (0..32).rev() {
            expression = Expr::BinaryOp {
                left: Box::new(identifier(&format!("a{i}"))),
                op: BinaryOperator::Or,
                right: Box::new(expression),
            };
        }
        let mut context = ColumnContext::new();
        for i in 0..33 {
            context = context.with_column(
                &format!("a{i}"),
                unknown_column(Some(Type::Builtin(BuiltinType::Boolean))),
            );
        }
        let guarantees = implied_with(context, &expression, Outcomes::NULL);
        assert!(!guarantees.is_impossible());
        // The terms reached are never true
        for name in ["a0", "a29", "a30"] {
            let term = column(&guarantees, name);
            assert!(!term.may_be_true(), "{name} is not true");
            assert!(term.may_be_null(), "{name} may be NULL");
        }
        // The terms past the limit are left open
        assert!(guarantees.reference(&"a31".to_string()).is_none());
        assert!(guarantees.reference(&"a32".to_string()).is_none());
    }

    #[test]
    fn a_boolean_overlap_keeps_the_outcome_on_the_pair() {
        let context = ColumnContext::new()
            .with_column("a", plain_column(None))
            .with_column("b", plain_column(None));
        let guarantees = implied_with(context, &parse("a && b"), Outcomes::TRUE);
        // PostgreSQL has no input narrowing for `&&`, so only the pair itself
        // carries the outcome
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"a".to_string()).is_none());
        assert!(guarantees.reference(&"b".to_string()).is_none());
    }

    /// A condition the backward pass has no narrowing for leaves its inputs
    /// open.
    #[test]
    fn an_unnarrowed_condition_leaves_its_inputs_open() {
        let context = ColumnContext::new()
            .with_column("a", plain_column(None))
            .with_column("b", plain_column(None));
        let guarantees = implied_with(context, &parse("a + b"), Outcomes::TRUE);
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"a".to_string()).is_none());
    }

    #[test]
    fn a_null_conjunction_past_an_admitted_side_is_impossible() {
        let b = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Boolean)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Boolean(false)])),
        );
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("a", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                .with_column("b", b),
            &parse("a AND b"),
            Outcomes::NULL,
        );
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn a_null_conjunction_of_two_false_terms_and_a_nullable_one_is_impossible() {
        // Both false terms cannot be the null one, and the nullable term
        // being null needs the false terms clear of `false`, so no branch
        // stands
        let false_column = || {
            Evaluation::<core::convert::Infallible>::new(
                Some(Type::Builtin(BuiltinType::Boolean)),
                false,
                Raises::Never,
                Values::Listed(BTreeSet::from([PgValue::Boolean(false)])),
            )
        };
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("a", false_column())
                .with_column("b", false_column())
                .with_column("c", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("a AND b AND c"),
            Outcomes::NULL,
        );
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn a_null_conjunction_keeps_its_fixed_call_and_cast_terms() {
        // The fixed call `f(1)` reads on its side only, and the always-null
        // cast reads in its branch only
        let context = ColumnContext::new()
            .with_column("s", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
            .with_callee("f", strict_callee(Some(Type::Builtin(BuiltinType::Boolean))));
        let guarantees =
            implied_with(context, &parse("NULL::boolean AND f(1) AND s"), Outcomes::NULL);
        assert!(!guarantees.is_impossible());
        assert!(nullable(&guarantees, "s"));
    }

    #[test]
    fn a_null_any_over_a_null_array_keeps_the_value_open() {
        let context = ColumnContext::new()
            .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))));
        let guarantees = implied_with(context, &parse("x = ANY (NULL::text[])"), Outcomes::NULL);
        assert!(!guarantees.is_impossible());
        assert!(nullable(&guarantees, "x"));
    }

    #[test]
    fn a_null_coalesced_conjunction_points_at_its_arguments() {
        let context = ColumnContext::new()
            .with_column("s", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
            .with_column("t", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))));
        let guarantees =
            implied_with(context, &parse("coalesce(s, t) AND coalesce(s, t)"), Outcomes::NULL);
        assert!(!guarantees.is_impossible());
        let s = column(&guarantees, "s");
        assert!(s.is_always_null());
        let t = column(&guarantees, "t");
        assert!(t.is_always_null());
    }

    #[test]
    fn a_null_conjunction_with_a_call_keeps_the_side_meets() {
        let context = ColumnContext::new()
            .with_column("s", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
            .with_column("t", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
            .with_callee("f", strict_callee(Some(Type::Builtin(BuiltinType::Boolean))));
        let guarantees =
            implied_with(context, &parse("coalesce(s, t) AND s AND f(s)"), Outcomes::NULL);
        assert!(!guarantees.is_impossible());
        let s = column(&guarantees, "s");
        assert!(s.may_be_true());
        assert!(s.may_be_null());
        assert!(!s.may_be_false());
    }

    #[test]
    fn a_null_conjunction_reads_a_column_on_one_side_and_in_a_branch() {
        // `s > 0` reads `s` in its own branch and on its side, and the strict
        // call reads `s` on its side alone
        let s = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let context = ColumnContext::new()
            .with_column("s", s)
            .with_callee("f", strict_callee(Some(Type::Builtin(BuiltinType::Boolean))));
        let guarantees = implied_with(context, &parse("s > 0 AND f(s)"), Outcomes::NULL);
        assert!(!guarantees.is_impossible());
        let s = column(&guarantees, "s");
        // The branch read keeps `s` nullable, the side read keeps it valued
        assert!(s.may_be_null());
        assert!(!s.is_always_null());
    }

    #[test]
    fn a_null_conjunction_reads_a_column_in_a_branch_and_on_one_side() {
        // The strict call reads `s` on its side alone, and `s > 0` reads `s`
        // in its own branch and on its side
        let s = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let context = ColumnContext::new()
            .with_column("s", s)
            .with_callee("f", strict_callee(Some(Type::Builtin(BuiltinType::Boolean))));
        let guarantees = implied_with(context, &parse("f(s) AND s > 0"), Outcomes::NULL);
        assert!(!guarantees.is_impossible());
        let s = column(&guarantees, "s");
        // The branch read keeps `s` nullable, the side read keeps it valued
        assert!(s.may_be_null());
        assert!(!s.is_always_null());
    }

    #[test]
    fn a_null_conjunction_meets_a_column_read_on_two_sides() {
        // Both comparisons read `s` on their sides, and the third term leaves
        // a side open, so the open sides settle `s` at their meet
        let s = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let context = ColumnContext::new()
            .with_column("s", s)
            .with_column("c", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))));
        let guarantees = implied_with(context, &parse("s > 0 AND s < 10 AND c"), Outcomes::NULL);
        assert!(!guarantees.is_impossible());
        let s = column(&guarantees, "s");
        // The sides keep `s` within the meet of `(0, infinity)` and
        // `(-infinity, 10)`, and the branch reads keep it nullable
        assert!(s.may_be_null());
        assert!(!s.is_always_null());
        let c = column(&guarantees, "c");
        assert!(c.may_be_null());
        assert!(c.may_be_true());
    }

    #[test]
    fn is_null_tests_take_no_null_outcome() {
        let context = || ColumnContext::new().with_column("x", unknown_column(None));
        let guarantees = implied_with(context(), &parse("x IS NULL"), Outcomes::NULL);
        assert!(guarantees.is_impossible());
        let guarantees = implied_with(context(), &parse("x IS NOT NULL"), Outcomes::NULL);
        assert!(guarantees.is_impossible());
        // `IS UNKNOWN` reads as `IS NULL`.
        let guarantees = implied_with(context(), &parse("x IS UNKNOWN"), Outcomes::TRUE);
        assert!(column(&guarantees, "x").is_always_null());
        let guarantees = implied_with(context(), &parse("x IS NOT UNKNOWN"), Outcomes::TRUE);
        assert!(!column(&guarantees, "x").may_be_null());
    }

    #[test]
    fn a_null_equality_admits_no_true_row() {
        // `x = NULL` is `NULL` whatever `x` holds, so `TRUE` admits nothing.
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", unknown_column(None)),
            &parse("x = NULL"),
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn is_true_tests_narrow_the_boolean() {
        let context = || {
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
        };
        let guarantees = implied_with(context(), &parse("x IS TRUE"), Outcomes::TRUE);
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(x.may_be_true());
        assert!(!x.may_be_false());
        // `IS TRUE` false admits `false` and `NULL`.
        let guarantees = implied_with(context(), &parse("x IS TRUE"), Outcomes::FALSE);
        let x = column(&guarantees, "x");
        assert!(x.may_be_null());
        assert!(x.may_be_false());
        assert!(!x.may_be_true());
        let guarantees = implied_with(context(), &parse("x IS NOT TRUE"), Outcomes::TRUE);
        let x = column(&guarantees, "x");
        assert!(x.may_be_null());
        assert!(x.may_be_false());
        assert!(!x.may_be_true());
        let guarantees = implied_with(context(), &parse("x IS FALSE"), Outcomes::TRUE);
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(x.may_be_false());
        assert!(!x.may_be_true());
        // `IS NOT FALSE` true admits `true` and `NULL`.
        let guarantees = implied_with(context(), &parse("x IS NOT FALSE"), Outcomes::TRUE);
        let x = column(&guarantees, "x");
        assert!(x.may_be_null());
        assert!(x.may_be_true());
        assert!(!x.may_be_false());
        // The `IS` tests take no `NULL` outcome.
        let guarantees = implied_with(context(), &parse("x IS TRUE"), Outcomes::NULL);
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn a_distinct_from_true_keeps_a_null_or_a_different_side() {
        let value = |text: &str| PgValue::Text(text.to_string());
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a")])),
        );
        let y = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a"), value("b")])),
        );
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x).with_column("y", y),
            &parse("x IS DISTINCT FROM y"),
            Outcomes::TRUE,
        );
        // Neither side is `NULL` to begin with, so the distinct side reads
        // as the apart values; the pairs PostgreSQL admits are those where
        // the sides differ.
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(x.may_be(&value("a")));
        assert!(!x.may_be(&value("b")));
        let y = column(&guarantees, "y");
        assert!(!y.may_be_null());
        assert!(!y.may_be(&value("a")));
        assert!(y.may_be(&value("b")));
    }

    #[test]
    fn a_not_distinct_from_true_keeps_a_null_or_an_equal_side() {
        let value = |text: &str| PgValue::Text(text.to_string());
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a")])),
        );
        let y = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a"), value("b")])),
        );
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x).with_column("y", y),
            &parse("x IS NOT DISTINCT FROM y"),
            Outcomes::TRUE,
        );
        // The equal pair admits neither `NULL` side; the pair PostgreSQL
        // alone admits reads the side apart from its other values.
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(x.may_be(&value("a")));
        assert!(!x.may_be(&value("b")));
        let y = column(&guarantees, "y");
        assert!(!y.may_be_null());
        assert!(y.may_be(&value("a")));
        assert!(!y.may_be(&value("b")));
    }

    #[test]
    fn a_not_distinct_from_false_keeps_no_single_side() {
        // The false outcome needs a `NULL` on one side only, or distinct
        // values, so neither side is constrained on its own.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("x IS NOT DISTINCT FROM y"),
            Outcomes::FALSE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
        assert!(guarantees.reference(&"y".to_string()).is_none());
    }

    /// A never-null `integer` `k` holding `value` alone, beside a nullable
    /// `integer` `a`.
    fn kind_and_a(value: i64) -> ColumnContext {
        let integer = Some(Type::Builtin(BuiltinType::Integer));
        let k = Evaluation::<core::convert::Infallible>::new(
            integer.clone(),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(value)])),
        );
        ColumnContext::new().with_column("k", k).with_column("a", unknown_column(integer))
    }

    #[test]
    fn an_equality_of_conditions_pairs_their_truth_values() {
        let equal = "(k = 1) = (a IS NULL)";
        let different = "(k = 1) <> (a IS NULL)";
        for (sql, outcomes, k, a_null) in [
            (equal, Outcomes::TRUE, 1, true),
            (equal, Outcomes::TRUE, 2, false),
            (equal, Outcomes::FALSE, 1, false),
            (equal, Outcomes::FALSE, 2, true),
            (different, Outcomes::TRUE, 1, false),
            (different, Outcomes::TRUE, 2, true),
            (different, Outcomes::FALSE, 2, false),
        ] {
            let guarantees = implied_with(kind_and_a(k), &parse(sql), outcomes);
            let a = column(&guarantees, "a");
            assert_eq!(a.is_always_null(), a_null, "{sql} {outcomes:?} with k = {k}");
            assert_eq!(a.may_be_null(), a_null, "{sql} {outcomes:?} with k = {k}");
        }
    }

    #[test]
    fn an_equality_of_null_tests_carries_one_side_to_the_other() {
        for (a, b_null) in [
            (Evaluation::<core::convert::Infallible>::null(None), true),
            (plain_column(None), false),
        ] {
            let guarantees = implied_with(
                ColumnContext::new().with_column("a", a).with_column("b", unknown_column(None)),
                &parse("(a IS NULL) = (b IS NULL)"),
                Outcomes::TRUE,
            );
            let b = column(&guarantees, "b");
            assert_eq!(b.is_always_null(), b_null);
            assert_eq!(b.may_be_null(), b_null);
        }
    }

    #[test]
    fn an_equality_of_conditions_reads_a_listed_side_as_false() {
        let value = |text: &str| PgValue::Text(text.to_string());
        let kind = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("folder"), value("project")])),
        );
        let guarantees = implied_with(
            ColumnContext::new().with_column("kind", kind).with_column(
                "created_by_id",
                unknown_column(Some(Type::Builtin(BuiltinType::Integer))),
            ),
            &parse("(kind = 'ownable') = (created_by_id IS NOT NULL)"),
            Outcomes::TRUE,
        );
        assert!(column(&guarantees, "created_by_id").is_always_null());
    }

    #[test]
    fn a_deep_chain_of_condition_equalities_stays_within_the_path_budget() {
        // Each equality reads its left side under both outcomes, so the
        // narrowing doubles per level until the budget runs out.
        let mut sql = "x IS NULL".to_string();
        for _ in 0..forward::DEPTH_LIMIT {
            sql = format!("({sql}) = (x IS NULL)");
        }
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", unknown_column(None)),
            &parse(&sql),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
    }

    #[test]
    fn a_null_equality_with_a_never_null_side_points_at_the_other() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", plain_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("x = y"),
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "y").is_always_null());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn a_null_comparison_with_two_never_null_sides_is_impossible() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", plain_column(Some(Type::Builtin(BuiltinType::Numeric(None)))))
                .with_column("y", plain_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x < y"),
            Outcomes::NULL,
        );
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn a_null_equality_with_a_never_null_constant_side_points_at_the_other() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("'a' = x"),
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "x").is_always_null());
    }

    #[test]
    fn a_two_column_equality_restricts_both_sides() {
        let value = |text: &str| PgValue::Text(text.to_string());
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a")])),
        );
        let y = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a"), value("b")])),
        );
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x).with_column("y", y.clone()),
            &parse("x = y"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(x.may_be(&value("a")));
        let other = column(&guarantees, "y");
        assert!(!other.may_be_null());
        assert!(other.may_be(&value("a")));
        assert!(!other.may_be(&value("b")));

        // A false equality over a multi-value side rules nothing out, and a
        // false `<>` keeps the other side's values.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", y.clone()),
            &parse("x = y"),
            Outcomes::FALSE,
        );
        assert!(!column(&guarantees, "x").may_be_null());
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", y),
            &parse("x <> y"),
            Outcomes::FALSE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(x.may_be(&value("a")));
        assert!(x.may_be(&value("b")));
    }

    #[test]
    fn an_incompatible_comparison_keeps_no_value_under_the_generic_dialect() {
        // PostgreSQL errors on `text = date`; the generic dialect reads the
        // comparison as an unknown boolean, which still rules out `NULL`.
        let guarantees = implied_generic(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Date)))),
            &parse("x = y"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(!column(&guarantees, "x").may_be_null());
        assert!(!column(&guarantees, "y").may_be_null());
        let x = column(&guarantees, "x");
        assert!(matches!(x.values(), Values::Unlisted(_)));
    }

    #[test]
    fn a_non_identity_collation_keeps_no_membership() {
        // Equality under a non-identity collation may equate distinct
        // strings, so no membership guarantee stands.
        let guarantees = implied_with(
            ColumnContext::new().with_column(
                "x",
                unknown_column(Some(Type::Builtin(BuiltinType::Text)))
                    .with_collation(TextRules::UNKNOWN),
            ),
            &parse("x = 'a'"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(matches!(x.values(), Values::Unlisted(_)));
    }

    #[test]
    fn an_unorderable_pair_keeps_no_bound() {
        // A byte-ordered side against a plain collation reads no order.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column(
                    "y",
                    unknown_column(Some(Type::Builtin(BuiltinType::Text)))
                        .with_collation(TextRules::C),
                ),
            &parse("x < y"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(!column(&guarantees, "x").may_be_null());
        assert!(!column(&guarantees, "y").may_be_null());
        let x = column(&guarantees, "x");
        assert!(matches!(x.values(), Values::Unlisted(_)));
    }

    #[test]
    fn a_single_value_equality_outcome_bounds_the_other_side() {
        let context = || {
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))))
        };
        let guarantees = implied_with(context(), &parse("x <= 5"), Outcomes::TRUE);
        let x = column(&guarantees, "x");
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.numbers.high, Bound::Included(PgNumeric::from(5)));

        let guarantees = implied_with(context(), &parse("x < 5"), Outcomes::FALSE);
        let x = column(&guarantees, "x");
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.numbers.low, Bound::Included(PgNumeric::from(5)));

        // `x > 5` false keeps the five and the below.
        let guarantees = implied_with(context(), &parse("x > 5"), Outcomes::FALSE);
        let x = column(&guarantees, "x");
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.numbers.high, Bound::Included(PgNumeric::from(5)));

        let guarantees = implied_with(context(), &parse("x >= 5"), Outcomes::TRUE);
        let x = column(&guarantees, "x");
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.numbers.low, Bound::Included(PgNumeric::from(5)));
    }

    #[test]
    fn a_single_value_equality_negation_keeps_or_excludes_it() {
        let context = || {
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))))
        };
        // `x = 7` false keeps every value apart from seven.
        let guarantees = implied_with(context(), &parse("x = 7"), Outcomes::FALSE);
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(!x.may_be(&PgValue::Numeric(PgNumeric::from(7))));
        assert!(x.may_be(&PgValue::Numeric(PgNumeric::from(8))));
        // `x <> 7` false keeps the seven alone.
        let guarantees = implied_with(context(), &parse("x <> 7"), Outcomes::FALSE);
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Listed(listed) = x.values() else { panic!("x is listed") };
        let expected: BTreeSet<PgValue> = [PgValue::Numeric(PgNumeric::from(7))].into();
        assert_eq!(listed, &expected);
    }

    #[test]
    fn a_numeric_point_reads_as_a_listed_value() {
        // `y` holds one numeric value the guarantees do not list.
        let y = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval::point(PgNumeric::from(7)),
                length: Interval::unbounded(),
            }),
        );
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))))
                .with_column("y", y),
            &parse("x = y"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Listed(listed) = x.values() else { panic!("x is listed") };
        let expected: BTreeSet<PgValue> = [PgValue::Numeric(PgNumeric::from(7))].into();
        assert_eq!(listed, &expected);
    }

    #[test]
    fn a_listed_date_comparison_restricts_by_value() {
        let day = |text: &str| {
            PgValue::Date(sql_values::postgres::parse_date(text).expect("the date parses"))
        };
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Date)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([day("2026-01-01"), day("2026-01-15")])),
        );
        let y = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Date)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([day("2026-01-10")])),
        );
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x).with_column("y", y),
            &parse("x > y"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(x.may_be(&day("2026-01-15")));
        assert!(!x.may_be(&day("2026-01-01")));
        let y = column(&guarantees, "y");
        assert!(!y.may_be_null());
        assert!(y.may_be(&day("2026-01-10")));
    }

    #[test]
    fn an_in_list_with_a_column_member_keeps_the_union() {
        let value = |text: &str| PgValue::Text(text.to_string());
        let y = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a"), value("b")])),
        );
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", y.clone()),
            &parse("x IN (y, 'c')"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Listed(listed) = x.values() else { panic!("x is listed") };
        let expected: BTreeSet<PgValue> = [value("a"), value("b"), value("c")].into();
        assert_eq!(listed, &expected);

        // `NOT IN` true keeps every value apart from the constant members,
        // and `a` too, which `y` may not hold on its row.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", y.clone()),
            &parse("x NOT IN (y, 'c')"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(x.may_be(&value("a")));
        assert!(!x.may_be(&value("c")));
        assert!(x.may_be(&value("d")));

        // With no `NULL` member, `x IN (y, 'c')` is `NULL` only for a
        // `NULL` `x`; every other `x` compares to a value.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", y),
            &parse("x IN (y, 'c')"),
            Outcomes::NULL,
        );
        let x = column(&guarantees, "x");
        assert!(x.may_be_null());
        assert!(!x.may_be(&value("d")));
        assert!(!x.may_be(&value("a")));
    }

    #[test]
    fn an_in_list_with_a_null_member_reads_as_postgres_reads_it() {
        let numeric = |value: i64| PgValue::Numeric(PgNumeric::from(value));
        let context = || {
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))))
        };
        // `x IN (1, NULL)` true holds only for `x = 1`, never false, and
        // `NULL` for every other `x`.
        let guarantees = implied_with(context(), &parse("x IN (1, NULL)"), Outcomes::TRUE);
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(x.may_be(&numeric(1)));
        assert!(!x.may_be(&numeric(2)));
        let guarantees = implied_with(context(), &parse("x IN (1, NULL)"), Outcomes::FALSE);
        assert!(guarantees.is_impossible());
        let guarantees = implied_with(context(), &parse("x IN (1, NULL)"), Outcomes::NULL);
        let x = column(&guarantees, "x");
        assert!(x.may_be_null());
        assert!(!x.may_be(&numeric(1)));
        assert!(x.may_be(&numeric(2)));
        // `NOT IN` with a `NULL` member is never true.
        let guarantees = implied_with(context(), &parse("x NOT IN (1, NULL)"), Outcomes::TRUE);
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn an_in_list_with_an_unlisted_member_keeps_no_values() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("x IN (y)"),
            Outcomes::TRUE,
        );
        assert!(!column(&guarantees, "x").may_be_null());
        let x = column(&guarantees, "x");
        assert!(matches!(x.values(), Values::Unlisted(_)));
    }

    #[test]
    fn an_in_unnest_keeps_no_value_restriction() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x IN UNNEST(ARRAY[1, 2])"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn an_in_of_a_never_null_value_is_impossible_under_the_generic_dialect() {
        // PostgreSQL prunes the form to `NULL` first; the generic dialect
        // keeps the boolean unknown, and the `NULL` value admits no member.
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            true,
            Raises::Never,
            Values::none(),
        );
        let guarantees = implied_generic(
            ColumnContext::new().with_column("x", x),
            &parse("x IN (1)"),
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn an_in_subquery_over_no_rows_admits_only_the_false_outcome() {
        let no_rows = Rows { none: true, one: false, many: false };
        let guarantees = quantified_over(
            no_rows,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            "x IN (SELECT v FROM q)",
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
        // With no row the predicate is `FALSE` everywhere, constraining
        // nothing.
        let guarantees = quantified_over(
            no_rows,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            "x IN (SELECT v FROM q)",
            Outcomes::FALSE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
        let guarantees = quantified_over(
            no_rows,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            "x IN (SELECT v FROM q)",
            Outcomes::NULL,
        );
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn an_in_subquery_keeps_the_projected_values() {
        let one = Rows { none: false, one: true, many: false };
        let value = |text: &str| PgValue::Text(text.to_string());
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a"), value("b")])),
        );
        let guarantees = quantified_over(
            one,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            v,
            "x IN (SELECT v FROM q)",
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(x.may_be(&value("a")));
        assert!(!x.may_be(&value("c")));
    }

    #[test]
    fn an_in_subquery_null_outcome_admits_any_side() {
        let many = Rows { none: false, one: false, many: true };
        let value = |text: &str| PgValue::Text(text.to_string());
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            true,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a")])),
        );
        let guarantees = quantified_over(
            many,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            v,
            "x IN (SELECT v FROM q)",
            Outcomes::NULL,
        );
        let x = column(&guarantees, "x");
        assert!(x.may_be_null());
        assert!(x.may_be(&value("b")));
        // A row set holding only the `NULL` row reads `NULL` for `a` too.
        assert!(x.may_be(&value("a")));
    }

    #[test]
    fn an_in_subquery_with_no_admitted_side_is_impossible() {
        let many = Rows { none: false, one: false, many: true };
        let value = |text: &str| PgValue::Text(text.to_string());
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a")])),
        );
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a")])),
        );
        let guarantees = quantified_over(many, x, v, "x IN (SELECT v FROM q)", Outcomes::NULL);
        assert!(guarantees.is_impossible());
    }

    /// The `NULL` outcome of an `IN` subquery whose projection is certain of
    /// being non-`NULL` keeps only the null side.
    #[test]
    fn an_in_subquery_null_outcome_with_a_certainly_non_null_column_keeps_a_null_side() {
        let many = Rows { none: false, one: false, many: true };
        let value = |text: &str| PgValue::Text(text.to_string());
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            true,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a")])),
        );
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a")])),
        );
        let guarantees = quantified_over(many, x, v, "x IN (SELECT v FROM q)", Outcomes::NULL);
        let x = column(&guarantees, "x");
        assert!(x.may_be_null());
        assert!(!x.may_be(&value("a")));
    }

    /// The `NULL` outcome of a quantified comparison against a certainly
    /// non-`NULL` column keeps only the null side.
    #[test]
    fn a_quantified_null_outcome_with_a_certainly_non_null_column_keeps_a_null_side() {
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            true,
            Raises::Never,
            Values::none(),
        );
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(3)])),
        );
        let guarantees = quantified(x, v, "x < ANY (SELECT v FROM q)", Outcomes::NULL);
        let x = column(&guarantees, "x");
        assert!(x.may_be_null());
    }

    #[test]
    fn an_in_subquery_without_query_information_keeps_nothing() {
        // The context answers nothing about the query, so no restriction
        // stands.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("x IN (SELECT v FROM q)"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn an_empty_array_any_reads_as_false_and_an_empty_array_all_as_true() {
        let context = || {
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))))
        };
        // PostgreSQL reads `ANY` over an empty array as `FALSE` everywhere and
        // `ALL` over an empty array as `TRUE` everywhere.
        let guarantees = implied_with(context(), &parse("x = ANY (ARRAY[])"), Outcomes::TRUE);
        assert!(guarantees.is_impossible());
        let guarantees = implied_with(context(), &parse("x = ANY (ARRAY[])"), Outcomes::FALSE);
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
        let guarantees = implied_with(context(), &parse("x = ANY (ARRAY[])"), Outcomes::NULL);
        assert!(guarantees.is_impossible());
        let guarantees = implied_with(context(), &parse("x = ALL (ARRAY[])"), Outcomes::TRUE);
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
        let guarantees = implied_with(context(), &parse("x = ALL (ARRAY[])"), Outcomes::FALSE);
        assert!(guarantees.is_impossible());
        let guarantees = implied_with(context(), &parse("x = ALL (ARRAY[])"), Outcomes::NULL);
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn a_null_only_array_keeps_only_the_null_outcome() {
        let context = || {
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
        };
        // `ANY` over `NULL` alone is `NULL` everywhere.
        let guarantees = implied_with(context(), &parse("x = ANY (ARRAY[NULL])"), Outcomes::TRUE);
        assert!(guarantees.is_impossible());
        let guarantees = implied_with(context(), &parse("x = ANY (ARRAY[NULL])"), Outcomes::NULL);
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
        // `ALL` over `NULL` alone is `NULL` where `x` is `NULL` and `NULL`
        // otherwise: never a value.
        let guarantees = implied_with(context(), &parse("x = ALL (ARRAY[NULL])"), Outcomes::TRUE);
        assert!(guarantees.is_impossible());
        let guarantees = implied_with(context(), &parse("x = ALL (ARRAY[NULL])"), Outcomes::NULL);
        assert!(!guarantees.is_impossible());
    }

    #[test]
    fn a_cast_array_keeps_the_members_the_cast_folds() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x = ANY ((ARRAY[1])::int[])"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Listed(listed) = x.values() else { panic!("x is listed") };
        let expected: BTreeSet<PgValue> = [PgValue::Numeric(PgNumeric::from(1))].into();
        assert_eq!(listed, &expected);
    }

    #[test]
    fn a_valueless_cast_array_keeps_only_its_null_outcome() {
        // `(ARRAY[NULL])::text[]` holds no non-`NULL` member.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("x = ANY ((ARRAY[NULL])::text[])"),
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("x = ANY ((ARRAY[NULL])::text[])"),
            Outcomes::NULL,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn an_any_over_a_plain_column_keeps_no_value_restriction() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::TextArray)))),
            &parse("x = ANY (y)"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::TextArray)))),
            &parse("x = ALL (y)"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    /// A boolean operator other than a comparison, such as a pattern match,
    /// answers `TRUE` for some values and `FALSE` for others against an
    /// array or a subquery, as PostgreSQL 18 reads `'a'` and `'b'`.
    #[test]
    fn a_pattern_any_keeps_both_truth_values() {
        let text = || unknown_column(Some(Type::Builtin(BuiltinType::Text)));
        for sql in [
            "x ~~ ANY (ARRAY['a'])",
            "x !~~ ANY (ARRAY['a'])",
            "x ~~* ALL (ARRAY['a', 'A'])",
            "x ~ ANY (ARRAY['^a'])",
            "x ~~ ANY ('{a}'::text[])",
            "x ~~ ANY (SELECT v FROM q)",
        ] {
            for outcomes in [Outcomes::TRUE, Outcomes::FALSE] {
                let context = ColumnContext::new()
                    .with_column("x", text())
                    .with_query(Rows { none: false, one: false, many: true }, text());
                let guarantees = implied_with(context, &parse(sql), outcomes);
                assert!(!guarantees.is_impossible(), "{sql} {outcomes:?}");
            }
        }
    }

    /// `~~` is not a value comparison, so the `NULL` outcome of `~~ ANY`
    /// narrows nothing.
    #[test]
    fn a_pattern_any_null_outcome_narrows_nothing() {
        // `NULL ~~ ANY (ARRAY['a', NULL])` reads `NULL` in PostgreSQL.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("x ~~ ANY (ARRAY['a', NULL])"),
            Outcomes::NULL,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn an_any_over_no_rows_reads_as_false_and_an_all_as_true() {
        // With no row, `ANY` is `FALSE` everywhere and `ALL` is `TRUE`.
        let no_rows = Rows { none: true, one: false, many: false };
        let guarantees = quantified_over(
            no_rows,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            "x = ANY (SELECT v FROM q)",
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
        let guarantees = quantified_over(
            no_rows,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            "x = ANY (SELECT v FROM q)",
            Outcomes::FALSE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
        let guarantees = quantified_over(
            no_rows,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            "x = ANY (SELECT v FROM q)",
            Outcomes::NULL,
        );
        assert!(guarantees.is_impossible());
        let guarantees = quantified_over(
            no_rows,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            "x = ALL (SELECT v FROM q)",
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
        let guarantees = quantified_over(
            no_rows,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            "x = ALL (SELECT v FROM q)",
            Outcomes::FALSE,
        );
        assert!(guarantees.is_impossible());
        let guarantees = quantified_over(
            no_rows,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            "x = ALL (SELECT v FROM q)",
            Outcomes::NULL,
        );
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn a_null_any_over_a_null_member_keeps_a_null_or_an_apart_side() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x = ANY (ARRAY[1, NULL])"),
            Outcomes::NULL,
        );
        let x = column(&guarantees, "x");
        assert!(x.may_be_null());
        assert!(x.may_be(&PgValue::Numeric(PgNumeric::from(2))));
        assert!(!x.may_be(&PgValue::Numeric(PgNumeric::from(1))));
    }

    #[test]
    fn a_quantified_outcome_over_an_unbounded_column_admits_every_value() {
        let many = Rows { none: false, one: false, many: true };
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        // A row set may hold one value of an unbounded `v`, and every `x`
        // finds one on the side each reading needs.
        let guarantees = quantified_over(
            many,
            unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))),
            v.clone(),
            "x < ANY (SELECT v FROM q)",
            Outcomes::FALSE,
        );
        assert!(!guarantees.is_impossible());
        let guarantees = quantified_over(
            many,
            unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))),
            v.clone(),
            "x > ANY (SELECT v FROM q)",
            Outcomes::FALSE,
        );
        assert!(!guarantees.is_impossible());
        let guarantees = quantified_over(
            many,
            unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))),
            v.clone(),
            "x < ALL (SELECT v FROM q)",
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        let guarantees = quantified_over(
            many,
            unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))),
            v,
            "x > ALL (SELECT v FROM q)",
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
    }

    #[test]
    fn a_listed_quantified_equality_restricts_the_side() {
        let many = Rows { none: false, one: false, many: true };
        let value = |text: &str| PgValue::Text(text.to_string());
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a"), value("b")])),
        );
        let guarantees = quantified_over(
            many,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            v.clone(),
            "x = ANY (SELECT v FROM q)",
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(x.may_be(&value("a")));
        assert!(!x.may_be(&value("c")));
        let guarantees = quantified_over(
            many,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            v.clone(),
            "x = ANY (SELECT v FROM q)",
            Outcomes::FALSE,
        );
        let x = column(&guarantees, "x");
        // A row set holding only `b` reads `a` as false.
        assert!(x.may_be(&value("a")));
        assert!(x.may_be(&value("c")));
        let guarantees = quantified_over(
            many,
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            v,
            "x <> ALL (SELECT v FROM q)",
            Outcomes::FALSE,
        );
        let x = column(&guarantees, "x");
        assert!(x.may_be(&value("a")));
        assert!(!x.may_be(&value("c")));
    }

    #[test]
    fn a_quantified_null_outcome_admits_any_non_null_side() {
        // `x = ANY (SELECT v)` is `NULL` when `x` is `NULL`, or when a row
        // set holds only `NULL` rows, which any `x` meets.
        let many = Rows { none: false, one: false, many: true };
        let guarantees = quantified_over(
            many,
            unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))),
            Evaluation::<core::convert::Infallible>::new(
                Some(Type::Builtin(BuiltinType::Numeric(None))),
                true,
                Raises::Never,
                Values::Listed(BTreeSet::from([PgValue::Numeric(PgNumeric::from(1))])),
            ),
            "x = ANY (SELECT v FROM q)",
            Outcomes::NULL,
        );
        let x = column(&guarantees, "x");
        assert!(x.may_be_null());
        assert!(x.may_be(&PgValue::Numeric(PgNumeric::from(2))));
        assert!(x.may_be(&PgValue::Numeric(PgNumeric::from(1))));
    }

    #[test]
    fn a_quantified_outcome_with_a_never_admitted_side_is_impossible_under_the_generic_dialect() {
        // PostgreSQL prunes the form to `NULL` first; the generic dialect
        // keeps it an unknown boolean, and the certainly-`NULL` side admits
        // no member.
        let many = Rows { none: false, one: false, many: true };
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            true,
            Raises::Never,
            Values::none(),
        );
        let context = ColumnContext::new().with_column("x", x).with_query(
            many,
            Evaluation::<core::convert::Infallible>::new(
                Some(Type::Builtin(BuiltinType::Numeric(None))),
                false,
                Raises::Never,
                Values::Unlisted(Unlisted::any()),
            ),
        );
        let guarantees =
            implied_generic(context, &parse("x = ANY (SELECT v FROM q)"), Outcomes::TRUE);
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn a_not_between_true_keeps_the_apart_values() {
        let values: BTreeSet<PgValue> = [
            PgValue::Numeric(PgNumeric::from(0)),
            PgValue::Numeric(PgNumeric::from(5)),
            PgValue::Numeric(PgNumeric::from(20)),
        ]
        .into();
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            false,
            Raises::Never,
            Values::Listed(values),
        );
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x),
            &parse("x NOT BETWEEN 1 AND 10"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(x.may_be(&PgValue::Numeric(PgNumeric::from(0))));
        assert!(!x.may_be(&PgValue::Numeric(PgNumeric::from(5))));
        assert!(x.may_be(&PgValue::Numeric(PgNumeric::from(20))));
    }

    #[test]
    fn a_null_between_with_constant_bounds_keeps_only_null() {
        // With both bounds non-`NULL`, the predicate is `NULL` only when
        // `x` is.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x BETWEEN 1 AND 10"),
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "x").is_always_null());
    }

    #[test]
    fn a_cast_to_a_non_boolean_type_keeps_the_outcome_on_the_operand() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("CAST(x AS boolean)"),
            Outcomes::TRUE,
        );
        assert!(!column(&guarantees, "x").may_be_null());
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("CAST(x AS boolean)"),
            Outcomes::FALSE,
        );
        assert!(!column(&guarantees, "x").may_be_null());
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("CAST(x AS boolean)"),
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "x").is_always_null());
    }

    #[test]
    fn a_boolean_cast_passes_the_outcome_to_the_column() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("CAST(x AS boolean)"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(x.may_be_true());
        assert!(!x.may_be_false());
    }

    #[test]
    fn an_unbounded_varchar_cast_passes_the_restriction_to_the_column() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("v", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("CAST(v AS VARCHAR) = 'a'"),
            Outcomes::TRUE,
        );
        let v = column(&guarantees, "v");
        assert!(!v.may_be_null());
        let Values::Listed(listed) = v.values() else { panic!("v is listed") };
        let expected: BTreeSet<PgValue> = [PgValue::Text("a".to_string())].into();
        assert_eq!(listed, &expected);
    }

    #[test]
    fn a_window_call_keeps_no_input_restriction() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee(
                    "f",
                    crate::test_context::strict_callee(Some(Type::Builtin(BuiltinType::Boolean))),
                ),
            &parse("f(x) OVER ()"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn a_coalesce_null_points_at_every_argument() {
        // PostgreSQL: `coalesce` is `NULL` exactly when every argument is.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("coalesce(x, y)"),
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "x").is_always_null());
        assert!(column(&guarantees, "y").is_always_null());
        // A true `coalesce` may come from either argument, so neither is
        // constrained.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("coalesce(x, y)"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
        assert!(guarantees.reference(&"y".to_string()).is_none());
        // The name reads case-insensitively.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("COALESCE(x, y)"),
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "x").is_always_null());
        assert!(column(&guarantees, "y").is_always_null());
    }

    #[test]
    fn a_strict_call_true_keeps_the_argument_non_null() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee(
                    "f",
                    crate::test_context::strict_callee(Some(Type::Builtin(BuiltinType::Boolean))),
                ),
            &parse("f(x)"),
            Outcomes::TRUE,
        );
        assert!(!column(&guarantees, "x").may_be_null());
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee(
                    "f",
                    crate::test_context::strict_callee(Some(Type::Builtin(BuiltinType::Boolean))),
                ),
            &parse("f(x)"),
            Outcomes::FALSE,
        );
        assert!(!column(&guarantees, "x").may_be_null());
    }

    #[test]
    fn a_call_making_several_routines_keeps_the_argument_when_each_routine_nulls_it() {
        let called_on_null = called_on_null(vec![0]);
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee(
                    "f",
                    crate::test_context::strict_callee(Some(Type::Builtin(BuiltinType::Boolean))),
                )
                .with_callee("f", called_on_null),
            &parse("f(x)"),
            Outcomes::TRUE,
        );
        assert!(!column(&guarantees, "x").may_be_null());
    }

    #[test]
    fn a_null_only_on_null_input_call_null_points_at_the_argument() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee(
                    "f",
                    only_on_null_input(strict_callee(Some(Type::Builtin(BuiltinType::Boolean)))),
                ),
            &parse("f(x)"),
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "x").is_always_null());
    }

    /// A `NULL` comparison with a strict call that answers `NULL` only on a
    /// `NULL` argument points that argument at `NULL` when the other side
    /// is never `NULL`.
    #[test]
    fn a_comparison_null_points_at_the_argument_of_a_null_only_on_null_input_call() {
        // PostgreSQL reads `NULL < 'b'` as `NULL`.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", plain_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee(
                    "f",
                    only_on_null_input(strict_callee(Some(Type::Builtin(BuiltinType::Text)))),
                ),
            &parse("f(x) < y"),
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "x").is_always_null());
    }

    /// A `NULL` comparison with a call that returns `NULL` on any input
    /// reads the call as `NULL` and points at no argument.
    #[test]
    fn a_comparison_null_with_an_any_input_call_points_at_no_argument() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", plain_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("f", strict_callee(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("f(x) < y"),
            Outcomes::NULL,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn a_null_only_on_null_input_called_on_null_callee_null_points_at_its_position() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("g", only_on_null_input(called_on_null(vec![1]))),
            &parse("g(x, y)"),
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "y").is_always_null());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn a_called_on_null_callee_returning_null_on_any_input_points_at_nothing() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("g", called_on_null(vec![0])),
            &parse("g(x)"),
            Outcomes::NULL,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    /// A `NULL` result of a call reaching a strict and a called-on-null
    /// routine comes from any argument the strict one is `NULL` on.
    #[test]
    fn a_null_result_of_strict_and_called_on_null_routines_points_at_every_argument() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee(
                    "f",
                    only_on_null_input(strict_callee(Some(Type::Builtin(BuiltinType::Boolean)))),
                )
                .with_callee("f", only_on_null_input(called_on_null(vec![0]))),
            &parse("f(x, y)"),
            Outcomes::NULL,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
        assert!(guarantees.reference(&"y".to_string()).is_none());
    }

    #[test]
    fn a_call_null_over_no_argument_keeps_nothing() {
        // The routine may answer `NULL` however it likes, so no argument is
        // pointed at.
        let guarantees = implied_with(
            ColumnContext::new().with_callee("g", called_on_null(Vec::new())),
            &parse("g()"),
            Outcomes::NULL,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.references().next().is_none());
    }

    /// A call with no nulling argument that returns `NULL` only on `NULL`
    /// input, such as `now()`, is never `NULL`.
    #[test]
    fn a_null_only_on_null_input_call_over_no_argument_is_never_null() {
        let context = || {
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("g", only_on_null_input(called_on_null(Vec::new())))
                .with_callee(
                    "now",
                    only_on_null_input(strict_callee(Some(Type::Builtin(BuiltinType::Boolean)))),
                )
        };
        for sql in ["g()", "g(x)", "now()", "now() IS NULL"] {
            let outcomes = if sql.ends_with("IS NULL") { Outcomes::TRUE } else { Outcomes::NULL };
            assert!(implied_with(context(), &parse(sql), outcomes).is_impossible(), "{sql}");
        }
    }

    #[test]
    fn a_length_call_null_keeps_no_argument_restriction() {
        // PostgreSQL reads `length(x)` `NULL` only for a `NULL` `x`; a
        // non-boolean call carries no expression subject, so the backward
        // pass states the conservative nothing on the argument.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("length", length_callee()),
            &parse("length(x)"),
            Outcomes::NULL,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn a_named_argument_keeps_its_subject_non_null() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee(
                    "f",
                    crate::test_context::strict_callee(Some(Type::Builtin(BuiltinType::Boolean))),
                ),
            &parse("f(a => x)"),
            Outcomes::TRUE,
        );
        assert!(!column(&guarantees, "x").may_be_null());
    }

    #[test]
    fn a_wildcard_argument_keeps_no_subject() {
        let guarantees = implied_with(
            ColumnContext::new().with_callee(
                "f",
                crate::test_context::strict_callee(Some(Type::Builtin(BuiltinType::Boolean))),
            ),
            &parse("f(*)"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.references().next().is_none());
    }

    #[test]
    fn a_out_of_range_called_on_null_position_keeps_no_subject() {
        // The routine nulls its second argument, which the call holds no.
        let called_on_null = called_on_null(vec![1]);
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("g", called_on_null),
            &parse("g(x)"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn a_null_call_comparison_points_at_the_call_and_the_other_side() {
        // `f(1)` carries no column and never raises, so its `NULL` reading
        // stands on the call alone.
        let never_raises = crate::Callee {
            error: false,
            ..crate::test_context::strict_callee(Some(Type::Builtin(BuiltinType::Boolean)))
        };
        let guarantees = implied_with(
            ColumnContext::new().with_callee("f", never_raises),
            &parse("f(1) IS NULL"),
            Outcomes::TRUE,
        );
        let call = guarantees.expression(&parse("f(1)"), &[]).expect("the call is guaranteed");
        assert!(call.is_always_null());
        // A `NULL` equality with a strict call side reads the call as
        // `NULL`, or the other side as `NULL`.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee(
                    "f",
                    crate::test_context::strict_callee(Some(Type::Builtin(BuiltinType::Text))),
                ),
            &parse("f(x) = x"),
            Outcomes::NULL,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn a_length_call_null_equality_points_at_the_argument() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("length", length_callee()),
            &parse("length(x) = 5"),
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "x").is_always_null());
    }

    #[test]
    fn an_exists_keeps_no_column_restriction() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("v", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_query(
                    Rows { none: false, one: false, many: true },
                    Evaluation::<core::convert::Infallible>::new(
                        Some(Type::Builtin(BuiltinType::Text)),
                        false,
                        Raises::Never,
                        Values::Unlisted(Unlisted::any()),
                    ),
                ),
            &parse("EXISTS (SELECT v FROM q)"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
    }

    #[test]
    fn a_length_equality_keeps_the_values_of_that_length() {
        let value = |text: &str| PgValue::Text(text.to_string());
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([value("a"), value("bb")])),
        );
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x).with_callee("length", length_callee()),
            &parse("length(x) = 2"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Listed(listed) = x.values() else { panic!("x is listed") };
        let expected: BTreeSet<PgValue> = [value("bb")].into();
        assert_eq!(listed, &expected);
    }

    #[test]
    fn a_length_inequality_keeps_no_argument_restriction() {
        // PostgreSQL admits every `x` whose length is not `5`, `NULL`
        // among them; the length range model keeps no single interval for
        // a `<>` outcome, so the argument stays unconstrained.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("length", length_callee()),
            &parse("length(x) <> 5"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    #[test]
    fn a_length_bound_meets_the_known_length_range() {
        let long = Unlisted {
            excluded: BTreeSet::new(),
            numbers: Interval::unbounded(),
            length: Interval { low: Bound::Excluded(5), high: Bound::Unbounded },
        };
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Unlisted(long),
        );
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x).with_callee("length", length_callee()),
            &parse("length(x) < 10"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.length.low, Bound::Excluded(5));
        assert_eq!(unlisted.length.high, Bound::Excluded(10));
    }

    #[test]
    fn a_length_bound_widens_a_range_past_the_numeric_range() {
        // A character count past `i64` reads no numeric bound.
        let huge = Unlisted {
            excluded: BTreeSet::new(),
            numbers: Interval::unbounded(),
            length: Interval { low: Bound::Included(u64::MAX), high: Bound::Unbounded },
        };
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Unlisted(huge),
        );
        let guarantees = implied_with(
            ColumnContext::new().with_column("x", x).with_callee("length", length_callee()),
            &parse("length(x) <= 10"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.length.high, Bound::Included(10));
        // A character length is never negative, so the range reads from
        // `0`.
        assert_eq!(unlisted.length.low, Bound::Included(0));
    }

    #[test]
    fn a_negative_length_bound_meets_to_nothing() {
        // A character length is never negative.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("length", length_callee()),
            &parse("length(x) <= -3"),
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
    }

    #[test]
    fn a_fractional_length_bound_keeps_no_high_bound() {
        // PostgreSQL: a character length below `5.5` is at most `5`; the
        // crate reads a non-integral bound as no character count, keeping
        // the sound open end, while a length is never negative.
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("length", length_callee()),
            &parse("length(x) < 5.5"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.length.low, Bound::Included(0));
        assert_eq!(unlisted.length.high, Bound::Unbounded);
    }

    #[test]
    fn a_counting_dialect_reads_the_first_argument_as_the_length() {
        let guarantees = implied_counting(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee(
                    "f",
                    crate::test_context::strict_callee(Some(Type::Builtin(BuiltinType::Integer))),
                ),
            &parse("f(x) < 10"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.length.high, Bound::Excluded(10));
    }

    #[test]
    fn a_counting_dialect_over_an_unlisted_argument_keeps_nothing_when_it_conflicts() {
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Text)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval::unbounded(),
                length: Interval { low: Bound::Included(1), high: Bound::Included(2) },
            }),
        );
        let guarantees = implied_counting(
            ColumnContext::new().with_column("x", x).with_callee(
                "f",
                crate::test_context::strict_callee(Some(Type::Builtin(BuiltinType::Integer))),
            ),
            &parse("f(x) < 1"),
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
    }

    /// A non-value comparison under `ANY` narrows no input.
    #[test]
    fn a_pattern_match_any_narrows_nothing() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("x LIKE ANY (ARRAY['a%'])"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    /// An unregistered subquery yields no output column, so `ANY` narrows no
    /// input.
    #[test]
    fn an_unregistered_subquery_any_narrows_nothing() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x = ANY (SELECT v FROM q)"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    /// `ALL` over a possibly-empty subquery reading true narrows no input
    /// value.
    #[test]
    fn a_possibly_empty_all_true_narrows_nothing() {
        let rows = Rows { none: true, one: true, many: false };
        let guarantees = quantified_over(
            rows,
            unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))),
            unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))),
            "x = ALL (SELECT v FROM q)",
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    /// A cast of an array that folds to no listed value narrows no input.
    #[test]
    fn a_non_listed_cast_array_narrows_nothing() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x = ANY ((ARRAY[y])::numeric[])"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    /// An empty cast array reads `FALSE` to `ANY` and `TRUE` to `ALL`, for
    /// every input.
    #[test]
    fn an_empty_cast_array_reads_the_empty_set_outcomes() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x = ANY ((ARRAY[])::numeric[])"),
            Outcomes::FALSE,
        );
        assert!(!guarantees.is_impossible());
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x = ALL ((ARRAY[])::numeric[])"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x = ANY ((ARRAY[])::numeric[])"),
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
    }

    /// A `NULL` `IN` with a non-listed member admits a `NULL` subject.
    #[test]
    fn an_in_with_a_non_listed_member_keeps_the_null_subject() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("x IN (y, 'a')"),
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "x").may_be_null());
    }

    /// A `NULL` `= ALL` over a nullable column admits a `NULL` subject.
    #[test]
    fn an_all_null_over_a_nullable_column_keeps_the_null_subject() {
        let guarantees = quantified(
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            unknown_column(Some(Type::Builtin(BuiltinType::Text))),
            "x = ALL (SELECT v FROM q)",
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "x").may_be_null());
    }

    /// Two routines nulling the same argument still point at it once.
    #[test]
    fn two_routines_nulling_one_argument_keep_it_non_null() {
        let called_on_null = called_on_null(vec![0]);
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("f", called_on_null.clone())
                .with_callee("f", called_on_null),
            &parse("f(x)"),
            Outcomes::TRUE,
        );
        assert!(!column(&guarantees, "x").may_be_null());
    }

    /// Two routines nulling the same argument point a `NULL` result at it once.
    #[test]
    fn two_routines_nulling_one_argument_keep_the_null_subject() {
        let called_on_null = only_on_null_input(called_on_null(vec![0]));
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("f", called_on_null.clone())
                .with_callee("f", called_on_null),
            &parse("f(x)"),
            Outcomes::NULL,
        );
        assert!(column(&guarantees, "x").is_always_null());
    }

    /// A routine nulling an argument past the written ones, which a default
    /// fills, points a `NULL` result at nothing.
    #[test]
    fn an_out_of_range_null_position_keeps_no_subject() {
        let called_on_null = only_on_null_input(called_on_null(vec![5]));
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("f", called_on_null),
            &parse("f(x)"),
            Outcomes::NULL,
        );
        assert!(!guarantees.is_impossible());
        assert!(guarantees.reference(&"x".to_string()).is_none());
    }

    /// A `NULL` result of a wildcard call points at no argument.
    #[test]
    fn a_wildcard_call_null_keeps_no_subject() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                .with_callee(
                    "f",
                    only_on_null_input(strict_callee(Some(Type::Builtin(BuiltinType::Boolean)))),
                ),
            &parse("f(*) = x"),
            Outcomes::NULL,
        );
        assert!(!guarantees.is_impossible());
        assert!(nullable(&guarantees, "x"));
    }

    /// A `NULL` subject to an argument-less call narrows nothing.
    #[test]
    fn an_argument_less_call_null_keeps_no_subject() {
        let guarantees =
            implied_with(ColumnContext::new(), &parse("current_user = x"), Outcomes::NULL);
        assert!(!guarantees.is_impossible());
    }

    /// A value-preserving text cast of a `TRY_CAST` carries no value
    /// restriction.
    #[test]
    fn a_try_cast_carries_no_value_restriction() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("TRY_CAST(x AS text) = 'a'"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
    }

    /// A `varchar` typmod with a limit keeps the cast from passing its values
    /// through.
    #[test]
    fn a_limited_string_cast_carries_no_value_restriction() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("x::string(3) = 'a'"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
    }

    /// `IS NULL` never reads `NULL`, so a `NULL` outcome is impossible.
    #[test]
    fn is_null_admits_no_null_outcome() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("x IS NULL"),
            Outcomes::NULL,
        );
        assert!(guarantees.is_impossible());
    }

    /// `IS TRUE` never reads `NULL`, so a `NULL` outcome is impossible.
    #[test]
    fn is_true_admits_no_null_outcome() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
            &parse("x IS TRUE"),
            Outcomes::NULL,
        );
        assert!(guarantees.is_impossible());
    }

    /// A length bound on the right side of a comparison bounds the right's
    /// argument.
    #[test]
    fn a_length_on_the_right_bounds_its_argument() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("char_length", length_callee()),
            &parse("3 < char_length(x)"),
            Outcomes::TRUE,
        );
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        let Values::Unlisted(unlisted) = x.values() else { panic!("x stays unlisted") };
        assert_eq!(unlisted.length.low, Bound::Excluded(3));
    }

    /// A `NULL` subject to a nested comparison keeps every operand nullable.
    #[test]
    fn a_null_nested_comparison_keeps_every_operand_nullable() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))))
                .with_column("z", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x = (y > z)"),
            Outcomes::NULL,
        );
        assert!(nullable(&guarantees, "x"));
        assert!(nullable(&guarantees, "y"));
        assert!(nullable(&guarantees, "z"));
    }

    /// An `IN` over an always-`NULL` member is impossible to read true.
    #[test]
    fn an_in_over_an_always_null_member_is_impossible_to_read_true() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column(
                    "y",
                    Evaluation::<core::convert::Infallible>::null(Some(Type::Builtin(
                        BuiltinType::Text,
                    ))),
                ),
            &parse("x IN (y)"),
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
    }

    /// `= ALL` over two distinct values is impossible to read true.
    #[test]
    fn an_all_over_two_values_is_impossible_to_read_true() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None))))),
            &parse("x = ALL (ARRAY[1, 2])"),
            Outcomes::TRUE,
        );
        assert!(guarantees.is_impossible());
    }

    /// `> ANY` reading false over an unbounded value needs `x` at most one
    /// row's value, which every `x` finds.
    #[test]
    fn a_greater_any_reading_false_over_an_unbounded_value_admits_every_value() {
        let guarantees = quantified(
            unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))),
            unknown_column(Some(Type::Builtin(BuiltinType::Numeric(None)))),
            "x > ANY (SELECT v FROM q)",
            Outcomes::FALSE,
        );
        assert!(!guarantees.is_impossible());
    }

    /// A text ordering under a non-byte collation admits no value restriction.
    #[test]
    fn a_non_byte_text_ordering_is_unrestricted() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Text)))),
            &parse("x < y"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(!column(&guarantees, "x").may_be_null());
    }

    /// A date ordering over an unlisted date admits no value restriction.
    #[test]
    fn a_date_ordering_over_an_unlisted_date_is_unrestricted() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Date))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Date)))),
            &parse("x < y"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
        assert!(!column(&guarantees, "x").may_be_null());
    }

    /// A listed date `ANY` reading false bounds the value from above.
    #[test]
    fn a_listed_date_any_reading_false_bounds_above() {
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Date)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Date(sql_values::postgres::parse_date("2020-01-01").expect("a date")),
                PgValue::Date(sql_values::postgres::parse_date("2020-01-03").expect("a date")),
            ])),
        );
        let guarantees = quantified_over(
            Rows::ANY,
            unknown_column(Some(Type::Builtin(BuiltinType::Date))),
            v,
            "x < ANY (SELECT v FROM q)",
            Outcomes::FALSE,
        );
        assert!(!guarantees.is_impossible());
    }

    /// A listed date `ALL` reading true bounds the value from above.
    #[test]
    fn a_listed_date_all_reading_true_bounds_above() {
        let v = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Date)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([
                PgValue::Date(sql_values::postgres::parse_date("2020-01-01").expect("a date")),
                PgValue::Date(sql_values::postgres::parse_date("2020-01-03").expect("a date")),
            ])),
        );
        let guarantees = quantified_over(
            Rows::ANY,
            unknown_column(Some(Type::Builtin(BuiltinType::Date))),
            v,
            "x > ALL (SELECT v FROM q)",
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
    }

    /// A numeric value in a closed range that no admitted value meets is
    /// impossible.
    #[test]
    fn a_range_that_no_value_meets_is_impossible() {
        let x = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval {
                    low: Bound::Included(PgNumeric::from(10)),
                    high: Bound::Included(PgNumeric::from(20)),
                },
                length: Interval::unbounded(),
            }),
        );
        let guarantees =
            implied_with(ColumnContext::new().with_column("x", x), &parse("x < 5"), Outcomes::TRUE);
        assert!(guarantees.is_impossible());
    }

    /// A text ordering over an unlisted value keeps the value untouched.
    #[test]
    fn a_text_ordering_over_an_unlisted_value_keeps_it() {
        let guarantees = implied_with(
            ColumnContext::new().with_column(
                "x",
                unknown_column(Some(Type::Builtin(BuiltinType::Text))).with_collation(TextRules::C),
            ),
            &parse("x < 'b'"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
    }

    /// An argument-less call read as a length bounds no argument.
    #[test]
    fn an_argument_less_call_read_as_a_length_bounds_nothing() {
        let guarantees =
            implied_counting(ColumnContext::new(), &parse("current_user < 10"), Outcomes::TRUE);
        assert!(!guarantees.is_impossible());
    }

    /// A wildcard call read as a length bounds no argument.
    #[test]
    fn a_wildcard_call_read_as_a_length_bounds_nothing() {
        let guarantees = implied_counting(
            ColumnContext::new().with_callee(
                "f",
                crate::test_context::strict_callee(Some(Type::Builtin(BuiltinType::Integer))),
            ),
            &parse("f(*) < 10"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
    }

    /// A length over a typed value other than text counts what the engine
    /// makes of it, as SQLite counts the digits of an integer.
    #[test]
    fn a_length_over_a_non_text_value_bounds_nothing() {
        let guarantees = implied_under(
            &sqlparser::dialect::SQLiteDialect {},
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Integer)))),
            "length(x) = 3",
        );
        assert!(!guarantees.is_impossible());
    }

    /// A length over a type the evaluator does not model, such as a
    /// `char(n)` cast, bounds nothing.
    #[test]
    fn a_length_over_an_unmodelled_value_bounds_nothing() {
        for (ty, sql) in [
            (Some(Type::Builtin(BuiltinType::Date)), "char_length(x::char(2)) < 5"),
            (Some(Type::Builtin(BuiltinType::Bpchar(None))), "char_length(x) < 5"),
            (None, "char_length(x) < 5"),
        ] {
            let guarantees = implied_with(
                ColumnContext::new()
                    .with_column("x", unknown_column(ty))
                    .with_callee("char_length", length_callee()),
                &parse(sql),
                Outcomes::TRUE,
            );
            assert!(!guarantees.is_impossible(), "{sql}");
        }
    }

    /// A context that names a text column `x` and reads a `text` cast as
    /// unknown, like the forward pass does.
    #[derive(Default)]
    struct RemappedText;

    impl Context for RemappedText {
        type Type = core::convert::Infallible;
        type Reference = String;
        type Operator = core::convert::Infallible;
        type Function = core::convert::Infallible;
        type Cast = core::convert::Infallible;
        type OperatorFamily = core::convert::Infallible;
        type Error = core::convert::Infallible;

        fn reference(
            &mut self,
            expression: &Expr,
        ) -> Result<Option<crate::context::Resolved<String>>, Self::Error> {
            let Expr::Identifier(sqlparser::ast::Ident { value, .. }) = expression else {
                return Ok(None);
            };
            Ok((value.as_str() == "x").then(|| {
                crate::context::Resolved {
                    reference: "x".to_string(),
                    evaluation: unknown_column(Some(Type::Builtin(BuiltinType::Text))),
                }
            }))
        }

        fn callees(
            &mut self,
            _call: &sqlparser::ast::Function,
        ) -> Result<alloc::vec::Vec<crate::Callee>, Self::Error> {
            Ok(alloc::vec::Vec::new())
        }

        fn data_type(&self, data_type: &sqlparser::ast::DataType) -> Option<Type> {
            if matches!(data_type, sqlparser::ast::DataType::Text) {
                None
            } else {
                crate::data_type::builtin_type(data_type).map(Type::Builtin)
            }
        }
    }

    /// A cast's backward narrowing reads its target type from the context's
    /// `data_type`, the way the forward pass does.
    #[test]
    fn a_cast_reads_its_target_type_from_the_context() {
        let mut context = RemappedText;
        let guarantees = implied(
            &parse("x::text"),
            Outcomes::TRUE,
            &PostgreSqlDialect {},
            &mut context,
            &Guarantees::new(),
        )
        .expect("the context resolves");
        assert!(!guarantees.is_impossible());
        let x = column(&guarantees, "x");
        assert!(!x.may_be_null());
        assert!(context.reference(&number("1")).unwrap().is_none());
        assert!(
            context
                .callees(&sqlparser::ast::Function {
                    name: sqlparser::ast::ObjectName(vec![
                        sqlparser::ast::ObjectNamePart::Identifier(sqlparser::ast::Ident::new(
                            "length"
                        ),)
                    ]),
                    uses_odbc_syntax: false,
                    parameters: sqlparser::ast::FunctionArguments::None,
                    args: sqlparser::ast::FunctionArguments::None,
                    within_group: vec![],
                    filter: None,
                    keep: None,
                    null_treatment: None,
                    over: None,
                })
                .unwrap()
                .is_empty()
        );
        assert_eq!(
            context.data_type(&sqlparser::ast::DataType::Integer(None)),
            Some(Type::Builtin(BuiltinType::Integer))
        );
    }

    use sqlparser::{
        ast::{BinaryOperator, Expr, Ident, UnaryOperator, Value, ValueWithSpan},
        tokenizer::Span,
    };

    /// The boolean column `name` as a read expression.
    fn column_expr(name: &str) -> Expr {
        Expr::Identifier(Ident::new(name.to_string()))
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

    /// Runs `implied` under `NOT_FALSE` on a 2 MiB thread and returns the
    /// guarantees. The deep expression is leaked: a left-nested tree's
    /// recursive destructor would itself overflow the small stack, so it must
    /// not run there.
    fn implied_on_small_stack(expression: Expr, mut context: ColumnContext) -> Guarantees<String> {
        std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(move || {
                let result = implied(
                    &expression,
                    Outcomes::NOT_FALSE,
                    &PostgreSqlDialect {},
                    &mut context,
                    &Guarantees::new(),
                );
                std::mem::forget(expression);
                result
            })
            .expect("the thread starts")
            .join()
            .expect("the thread keeps the stack small")
            .expect("the context resolves")
    }

    #[test]
    fn a_5_672_term_and_chain_narrows_on_a_small_stack() {
        let terms = DEPTH;
        let mut expression = column_expr("c0");
        for i in 1..terms {
            expression = Expr::BinaryOp {
                left: Box::new(expression),
                op: BinaryOperator::And,
                right: Box::new(column_expr(&format!("c{i}"))),
            };
        }
        let mut context = ColumnContext::new();
        for i in 0..terms {
            context = context.with_column(
                &format!("c{i}"),
                unknown_column(Some(Type::Builtin(BuiltinType::Boolean))),
            );
        }
        let guarantees = implied_on_small_stack(expression, context);
        assert!(!guarantees.is_impossible());
        // A conjunction that is not false leaves no term free to be false.
        let c0 = guarantees.reference(&"c0".to_string()).expect("c0 is narrowed");
        assert!(!c0.may_be_false());
        assert!(c0.may_be_true());
    }

    #[test]
    fn a_5_672_term_or_chain_narrows_on_a_small_stack() {
        let terms = DEPTH;
        let mut expression = column_expr("c0");
        for i in 1..terms {
            expression = Expr::BinaryOp {
                left: Box::new(expression),
                op: BinaryOperator::Or,
                right: Box::new(column_expr(&format!("c{i}"))),
            };
        }
        let mut context = ColumnContext::new();
        for i in 0..terms {
            context = context.with_column(
                &format!("c{i}"),
                unknown_column(Some(Type::Builtin(BuiltinType::Boolean))),
            );
        }
        let guarantees = implied_on_small_stack(expression, context);
        assert!(!guarantees.is_impossible());
    }

    #[test]
    fn a_5_672_nested_nots_narrow_on_a_small_stack() {
        let mut expression = column_expr("x");
        for _ in 0..DEPTH {
            expression = Expr::UnaryOp { op: UnaryOperator::Not, expr: Box::new(expression) };
        }
        let guarantees = implied_on_small_stack(
            expression,
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
        );
        assert!(!guarantees.is_impossible());
    }

    #[test]
    fn a_5_672_nested_parentheses_narrow_on_a_small_stack() {
        let mut expression = column_expr("x");
        for _ in 0..DEPTH {
            expression = Expr::Nested(Box::new(expression));
        }
        let guarantees = implied_on_small_stack(
            expression,
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
        );
        assert!(!guarantees.is_impossible());
    }

    #[test]
    fn a_5_672_nested_additions_narrow_on_a_small_stack() {
        let one = number("1");
        let mut expression = column_expr("x");
        for _ in 0..DEPTH {
            expression = Expr::BinaryOp {
                left: Box::new(expression),
                op: BinaryOperator::Plus,
                right: Box::new(one.clone()),
            };
        }
        let guarantees = implied_on_small_stack(
            expression,
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Integer)))),
        );
        assert!(!guarantees.is_impossible());
    }

    #[test]
    fn a_5_672_nested_negations_narrow_on_a_small_stack() {
        let mut expression = column_expr("x");
        for _ in 0..DEPTH {
            expression = Expr::UnaryOp { op: UnaryOperator::Minus, expr: Box::new(expression) };
        }
        let guarantees = implied_on_small_stack(
            expression,
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Integer)))),
        );
        assert!(!guarantees.is_impossible());
    }

    /// A qualified or quoted `coalesce` names a routine, which may return
    /// `NULL` on non-`NULL` input, so its `NULL` outcome narrows nothing.
    #[test]
    fn a_qualified_coalesce_narrows_nothing() {
        for sql in ["rv.coalesce(x, y)", "\"coalesce\"(x, y)"] {
            let guarantees = implied_with(
                ColumnContext::new()
                    .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Boolean))))
                    .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Boolean)))),
                &parse(sql),
                Outcomes::NULL,
            );
            assert!(guarantees.reference(&"x".to_string()).is_none(), "{sql}");
            assert!(guarantees.reference(&"y".to_string()).is_none(), "{sql}");
        }
    }
    struct CatalogColumn;

    impl Context for CatalogColumn {
        type Reference = &'static str;
        type Type = u32;
        type Operator = core::convert::Infallible;
        type Function = core::convert::Infallible;
        type Cast = core::convert::Infallible;
        type OperatorFamily = core::convert::Infallible;
        type Error = core::convert::Infallible;

        fn reference(
            &mut self,
            expression: &Expr,
        ) -> Result<Option<crate::Resolved<&'static str, u32>>, Self::Error> {
            Ok(matches!(expression, Expr::Identifier(identifier) if identifier.value == "x").then(
                || {
                    crate::Resolved {
                        reference: "x",
                        evaluation: Evaluation::new(
                            Type::Catalog(41),
                            true,
                            Raises::Never,
                            Values::Unlisted(Unlisted::any()),
                        )
                        .with_collation(TextRules::C),
                    }
                },
            ))
        }

        fn callees(&mut self, _call: &Function) -> Result<Vec<Callee<u32>>, Self::Error> {
            Ok(Vec::new())
        }
        fn domain_base(&self, handle: &u32) -> Option<Type<u32>> {
            (*handle == 41).then_some(Type::Builtin(BuiltinType::Text))
        }
    }

    #[test]
    fn unresolved_call_preserves_catalog_column_nullability() {
        let guarantees = implied(
            &parse("mystery(x) IS NULL"),
            Outcomes::TRUE,
            &PostgreSqlDialect {},
            &mut CatalogColumn,
            &Guarantees::new(),
        )
        .unwrap();
        assert!(guarantees.reference(&"x").is_none());
    }

    #[test]
    fn unlimited_text_cast_preserves_null_restriction() {
        let guarantees = implied(
            &parse("x::text"),
            Outcomes::NULL,
            &PostgreSqlDialect {},
            &mut CatalogColumn,
            &Guarantees::new(),
        )
        .unwrap();
        assert!(guarantees.reference(&"x").unwrap().is_always_null());
    }

    #[test]
    fn generic_text_cast_condition_requires_non_null_input() {
        let guarantees = implied(
            &parse("x::text"),
            Outcomes::TRUE,
            &sqlparser::dialect::GenericDialect,
            &mut CatalogColumn,
            &Guarantees::new(),
        )
        .unwrap();
        assert!(!guarantees.reference(&"x").unwrap().may_be_null());
    }

    #[test]
    fn text_cast_restriction_keeps_catalog_identity_and_collation() {
        let guarantees = implied(
            &parse("x::text = 'a'"),
            Outcomes::TRUE,
            &PostgreSqlDialect {},
            &mut CatalogColumn,
            &Guarantees::new(),
        )
        .unwrap();
        let narrowed = guarantees.reference(&"x").unwrap();
        assert_eq!(narrowed.ty(), Some(&Type::Catalog(41)));
        assert_eq!(narrowed.collation(), TextRules::C);
        assert_eq!(narrowed.constant(), Some(&PgValue::Text("a".into())));
    }

    #[test]
    fn restrictions_keep_unrelated_catalog_types_apart() {
        let left = Evaluation::known(PgValue::Text("a".into()), Type::Catalog(42));
        let right = Evaluation::known(PgValue::Text("a".into()), Type::Catalog(43));
        assert!(matches!(
            restriction(Family::Single, CmpOp::Eq, true, &right, &left, &CatalogColumn),
            Restriction::Skip
        ));
    }

    /// PostgreSQL's `octet_length(text)`.
    fn octet_length_callee() -> crate::Callee {
        crate::Callee { builtin: Some(Builtin::OctetLength), ..length_callee() }
    }

    /// The character-count interval `guarantees` leave on `name`.
    fn length_of(guarantees: &Guarantees<String>, name: &str) -> Interval<u64> {
        column(guarantees, name).length_range()
    }

    /// A length compared with another length takes that one's range, the
    /// count past an excluded one included.
    #[test]
    fn a_length_against_another_length_takes_its_range() {
        let context = || {
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_column("y", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("length", length_callee())
        };
        let below = implied_with(
            context(),
            &parse("length(y) < 10 AND length(x) < length(y)"),
            Outcomes::TRUE,
        );
        assert_eq!(length_of(&below, "x").high, Bound::Excluded(9));
        let above = implied_with(
            context(),
            &parse("length(y) > 10 AND length(x) > length(y)"),
            Outcomes::TRUE,
        );
        assert_eq!(length_of(&above, "x").low, Bound::Excluded(11));
    }

    /// A byte count bounds the characters from above as it stands and from
    /// below at a quarter of itself.
    #[test]
    fn an_octet_length_bounds_the_characters() {
        let context = || {
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
                .with_callee("octet_length", octet_length_callee())
        };
        for (condition, low, high) in [
            ("octet_length(x) < 10", Bound::Included(0), Bound::Excluded(10)),
            ("octet_length(x) > 10", Bound::Included(3), Bound::Unbounded),
            ("12 = octet_length(x)", Bound::Included(3), Bound::Included(12)),
            ("octet_length(x) >= 1", Bound::Included(1), Bound::Unbounded),
        ] {
            let guarantees = implied_with(context(), &parse(condition), Outcomes::TRUE);
            assert!(!column(&guarantees, "x").may_be_null(), "{condition}");
            assert_eq!(length_of(&guarantees, "x"), Interval { low, high }, "{condition}");
        }
    }

    /// The bytes of a `bytea` say nothing about characters.
    #[test]
    fn an_octet_length_over_bytes_keeps_its_argument_possible() {
        let guarantees = implied_with(
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Bytea))))
                .with_callee("octet_length", octet_length_callee()),
            &parse("octet_length(x) < 10"),
            Outcomes::TRUE,
        );
        assert!(!guarantees.is_impossible());
    }

    /// The guarantees `expression` takes `outcomes` under `dialect`.
    fn implied_under(
        dialect: &dyn EvalDialect<ColumnContext>,
        context: ColumnContext,
        expression: &str,
    ) -> Guarantees<String> {
        let mut context = context;
        implied(&parse(expression), Outcomes::TRUE, dialect, &mut context, &Guarantees::new())
            .expect("the context resolves")
    }

    /// An engine without its own reading may count bytes with any length
    /// function, so the count bounds the characters as bytes do.
    #[test]
    fn an_undeclared_length_counts_bytes_under_any_engine() {
        let text = || {
            ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
        };
        for (dialect, condition) in [
            ("generic", "length(x) BETWEEN 10 AND 20"),
            ("generic", "CHAR_LENGTH(x) BETWEEN 10 AND 20"),
            ("generic", "character_length(x) BETWEEN 10 AND 20"),
            ("mysql", "octet_length(x) BETWEEN 10 AND 20"),
            ("mysql", "LENGTH(x) BETWEEN 10 AND 20"),
        ] {
            let guarantees = match dialect {
                "generic" => {
                    implied_under(&sqlparser::dialect::GenericDialect {}, text(), condition)
                }
                _ => implied_under(&sqlparser::dialect::MySqlDialect {}, text(), condition),
            };
            assert!(!column(&guarantees, "x").may_be_null(), "{condition}");
            assert_eq!(
                length_of(&guarantees, "x"),
                Interval { low: Bound::Included(3), high: Bound::Included(20) },
                "{condition}"
            );
        }
    }

    /// A declared function of a length function's name, a qualified name, a
    /// second argument, a call without arguments and `len`, which drops
    /// trailing spaces, count nothing known.
    #[test]
    fn other_length_calls_bound_nothing_under_any_engine() {
        let context = |declared: bool| {
            let context = ColumnContext::new()
                .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))));
            if declared { context.with_callee("length", called_on_null(vec![0])) } else { context }
        };
        for (declared, condition) in [
            (true, "length(x) < 10"),
            (false, "s.length(x) < 10"),
            (false, "length(x, 'UTF8') < 10"),
            (false, "current_user < 'b'"),
            (false, "len(x) < 10"),
        ] {
            for guarantees in [
                implied_under(&sqlparser::dialect::GenericDialect {}, context(declared), condition),
                implied_under(&sqlparser::dialect::SQLiteDialect {}, context(declared), condition),
            ] {
                let x = guarantees.reference(&String::from("x"));
                assert!(x.is_none_or(|x| x.length_range().is_unbounded()), "{condition}");
            }
        }
    }

    /// SQLite's `length` counts the characters of text and `octet_length`
    /// its bytes, and an untyped column keeps its values other than text.
    #[test]
    fn sqlite_counts_characters_with_length_and_bytes_with_octet_length() {
        let untyped = || ColumnContext::new().with_column("x", unknown_column(None));
        for (condition, low, high) in [
            ("length(x) BETWEEN 10 AND 20", Bound::Included(10), Bound::Included(20)),
            ("octet_length(x) BETWEEN 10 AND 20", Bound::Included(3), Bound::Included(20)),
        ] {
            let guarantees =
                implied_under(&sqlparser::dialect::SQLiteDialect {}, untyped(), condition);
            let x = column(&guarantees, "x");
            assert!(!x.may_be_null(), "{condition}");
            assert_eq!(length_of(&guarantees, "x"), Interval { low, high }, "{condition}");
            let Values::Unlisted(unlisted) = x.values() else { panic!("{condition}") };
            assert!(unlisted.admits(&PgValue::Integer(1)), "{condition}");
        }
        let listed = ColumnContext::new().with_column(
            "x",
            unknown_column(None).with_values(Values::Listed(BTreeSet::from([
                PgValue::Integer(7),
                PgValue::Text("ab".into()),
                PgValue::Text("abcd".into()),
            ]))),
        );
        let guarantees =
            implied_under(&sqlparser::dialect::SQLiteDialect {}, listed, "length(x) > 3");
        let Values::Listed(kept) = column(&guarantees, "x").values() else { panic!() };
        assert_eq!(*kept, BTreeSet::from([PgValue::Integer(7), PgValue::Text("abcd".into())]));
        let none = implied_under(
            &sqlparser::dialect::SQLiteDialect {},
            ColumnContext::new().with_column("x", unknown_column(None)),
            "length(x) < 0",
        );
        assert!(!none.is_impossible());
    }

    /// `expression` as SQLite parses it, which alone reads `GLOB`.
    fn parse_sqlite(expression: &str) -> Expr {
        crate::test_context::parse_statement_in(
            &sqlparser::dialect::SQLiteDialect {},
            &format!("SELECT {expression}"),
        )
    }

    /// The length interval `guarantees` leave on `x`, unbounded when they
    /// keep no restriction on it.
    fn x_lengths(guarantees: &Guarantees<String>) -> Interval<u64> {
        guarantees
            .reference(&String::from("x"))
            .map_or(Interval { low: Bound::Unbounded, high: Bound::Unbounded }, |x| {
                x.length_range()
            })
    }

    fn lengths(low: u64, high: Option<u64>) -> Interval<u64> {
        Interval { low: Bound::Included(low), high: high.map_or(Bound::Unbounded, Bound::Included) }
    }

    fn text_x() -> ColumnContext {
        ColumnContext::new()
            .with_column("x", unknown_column(Some(Type::Builtin(BuiltinType::Text))))
    }

    /// A matched `LIKE` holds its subject to the width of the pattern,
    /// read as each dialect reads it: PostgreSQL escapes with `\` by
    /// default and reads `[` as itself, SQLite has no default escape, and a
    /// dialect without its own reading reads neither character.
    #[test]
    fn a_matched_like_bounds_the_length_as_the_dialect_reads_the_pattern() {
        let any = Interval { low: Bound::Unbounded, high: Bound::Unbounded };
        for (condition, outcomes, postgres, sqlite, generic) in [
            ("x LIKE '____-__-__'", Outcomes::TRUE, lengths(10, Some(10)), None, None),
            ("x LIKE 'ab%'", Outcomes::TRUE, lengths(2, None), None, None),
            ("x LIKE 'a#%b' ESCAPE '#'", Outcomes::TRUE, lengths(3, Some(3)), None, None),
            (
                r"x LIKE 'a\_b'",
                Outcomes::TRUE,
                lengths(3, Some(3)),
                Some(lengths(4, Some(4))),
                Some(any.clone()),
            ),
            ("x LIKE '[0-9]'", Outcomes::TRUE, lengths(5, Some(5)), None, Some(any.clone())),
            (
                r"x LIKE 'a\b' ESCAPE ''",
                Outcomes::TRUE,
                lengths(3, Some(3)),
                Some(any.clone()),
                Some(any.clone()),
            ),
            ("x NOT LIKE '__'", Outcomes::FALSE, lengths(2, Some(2)), None, None),
            ("x NOT LIKE '__'", Outcomes::TRUE, any.clone(), None, None),
            ("x LIKE '__'", Outcomes::FALSE, any.clone(), None, None),
            ("x ILIKE '__'", Outcomes::TRUE, any.clone(), None, None),
            ("x LIKE '__' ESCAPE '##'", Outcomes::TRUE, any.clone(), None, None),
            ("x LIKE 'ab#' ESCAPE '#'", Outcomes::TRUE, any.clone(), None, None),
            ("x LIKE '__' ESCAPE x", Outcomes::TRUE, any.clone(), None, None),
        ] {
            let mut context = text_x();
            let guarantees = implied(
                &parse(condition),
                outcomes,
                &PostgreSqlDialect {},
                &mut context,
                &Guarantees::new(),
            )
            .expect("the context resolves");
            assert_eq!(x_lengths(&guarantees), postgres, "PostgreSQL {condition}");
            if outcomes != Outcomes::TRUE {
                continue;
            }
            let sqlite_guarantees =
                implied_under(&sqlparser::dialect::SQLiteDialect {}, text_x(), condition);
            let sqlite = sqlite.unwrap_or_else(|| postgres.clone());
            assert_eq!(x_lengths(&sqlite_guarantees), sqlite, "SQLite {condition}");
            let generic_guarantees =
                implied_under(&sqlparser::dialect::GenericDialect {}, text_x(), condition);
            let generic = generic.unwrap_or(postgres);
            assert_eq!(x_lengths(&generic_guarantees), generic, "generic {condition}");
        }
    }

    /// A matched pattern bounds the length of text compared by identity,
    /// which text under a collation that may equate distinct strings and a
    /// value of another type are not.
    #[test]
    fn a_pattern_bounds_only_text_compared_by_identity() {
        for (column, expected) in [
            (
                unknown_column(Some(Type::Builtin(BuiltinType::Text)))
                    .with_collation(TextRules::UNKNOWN),
                None,
            ),
            (unknown_column(Some(Type::Builtin(BuiltinType::Integer))), None),
            (unknown_column(None), Some(lengths(2, Some(2)))),
        ] {
            let context = ColumnContext::new().with_column("x", column);
            let guarantees = implied_with(context, &parse("x LIKE '__'"), Outcomes::TRUE);
            match expected {
                Some(expected) => assert_eq!(x_lengths(&guarantees), expected),
                None => assert!(x_lengths(&guarantees).is_unbounded()),
            }
        }
    }

    /// `~~`, `~~*`, `!~~` and `!~~*`, the operators PostgreSQL stores for
    /// `LIKE`, `ILIKE`, `NOT LIKE` and `NOT ILIKE`, read as the keyword forms
    /// read and leave their subject what the keyword forms leave it under
    /// every outcome.
    #[test]
    fn a_like_operator_bounds_its_subject_as_its_keyword_form() {
        for (operator, keyword) in [
            ("x ~~ 'https://%'::text", "x LIKE 'https://%'"),
            ("x ~~ 'https://%'", "x LIKE 'https://%'"),
            (r"x ~~ 'a\_b'", r"x LIKE 'a\_b'"),
            ("x !~~ '__'", "x NOT LIKE '__'"),
            ("x ~~* '__'", "x ILIKE '__'"),
            ("x !~~* '__'", "x NOT ILIKE '__'"),
            ("x ~~ NULL", "x LIKE NULL"),
            (r"x ~~ 'a\'", r"x LIKE 'a\'"),
        ] {
            let reading = |condition| {
                crate::evaluate(
                    &parse(condition),
                    &PostgreSqlDialect {},
                    &mut text_x(),
                    &Guarantees::new(),
                )
                .expect("the context resolves")
            };
            assert_eq!(reading(operator), reading(keyword), "{operator}");
            for outcomes in [Outcomes::TRUE, Outcomes::FALSE, Outcomes::NOT_FALSE] {
                let subject = |condition| {
                    let guarantees = implied(
                        &parse(condition),
                        outcomes,
                        &PostgreSqlDialect {},
                        &mut text_x(),
                        &Guarantees::new(),
                    )
                    .expect("the context resolves");
                    guarantees.reference(&String::from("x")).cloned()
                };
                assert_eq!(subject(operator), subject(keyword), "{operator} {outcomes:?}");
            }
        }
        let guarantees = implied_under(&PostgreSqlDialect {}, text_x(), "x ~~ 'https://%'::text");
        assert_eq!(x_lengths(&guarantees), lengths(8, None));
    }

    /// The guarantees `expression`, parsed by SQLite, takes when true under
    /// `dialect`.
    fn implied_sqlite_syntax(
        dialect: &dyn EvalDialect<ColumnContext>,
        expression: &str,
    ) -> Guarantees<String> {
        let mut context = text_x();
        implied(
            &parse_sqlite(expression),
            Outcomes::TRUE,
            dialect,
            &mut context,
            &Guarantees::new(),
        )
        .expect("the context resolves")
    }

    /// A matched SQLite `GLOB` reads a bracket expression as one character,
    /// and an unclosed one bounds nothing. No other dialect reads `GLOB`.
    #[test]
    fn a_matched_glob_bounds_the_length_under_sqlite() {
        let sqlite = sqlparser::dialect::SQLiteDialect {};
        for (condition, expected) in [
            ("x GLOB '[0-9][0-9][0-9][0-9]-[0-9][0-9]-[0-9][0-9]'", lengths(10, Some(10))),
            ("x GLOB '[^]a]??'", lengths(3, Some(3))),
            ("x GLOB 'ab*'", lengths(2, None)),
            ("x GLOB '[]]'", lengths(1, Some(1))),
        ] {
            let guarantees = implied_sqlite_syntax(&sqlite, condition);
            assert_eq!(x_lengths(&guarantees), expected, "{condition}");
            assert!(!column(&guarantees, "x").may_be_null(), "{condition}");
        }
        assert!(x_lengths(&implied_sqlite_syntax(&sqlite, "x GLOB '[0-9'")).is_unbounded());
        let generic = sqlparser::dialect::GenericDialect {};
        assert!(x_lengths(&implied_sqlite_syntax(&generic, "x GLOB '??'")).is_unbounded());
    }

    /// SQLite's one-argument `date`, `time` and `datetime` answer text of
    /// their width or `NULL`, unless a declared function of the name answers
    /// the call.
    #[test]
    fn sqlite_date_formatting_answers_text_of_its_width() {
        let evaluate = |call: &str, mut context: ColumnContext| {
            crate::evaluate(
                &parse(call),
                &sqlparser::dialect::SQLiteDialect {},
                &mut context,
                &Guarantees::new(),
            )
            .expect("the context resolves")
        };
        for (call, expected) in [
            ("date(x)", Some(lengths(10, Some(11)))),
            ("TIME(x)", Some(lengths(8, Some(8)))),
            ("datetime(x)", Some(lengths(19, Some(20)))),
            ("date(x, 'subsec')", None),
            ("lower(x)", None),
        ] {
            let evaluation = evaluate(call, text_x());
            match expected {
                Some(expected) => {
                    assert!(evaluation.may_be_null(), "{call}");
                    assert_eq!(evaluation.length_range(), expected, "{call}");
                }
                None => assert_eq!(evaluation.length_range().high, Bound::Unbounded, "{call}"),
            }
        }
        let declared = text_x().with_callee("date", called_on_null(vec![0]));
        assert_eq!(evaluate("date(x)", declared).length_range().high, Bound::Unbounded);
        let impossible = ColumnContext::new()
            .with_column("x", Evaluation::impossible(Some(Type::Builtin(BuiltinType::Text))));
        assert!(evaluate("date(x)", impossible).is_impossible());
    }

    /// SQLite's `GLOB` of an impossible operand is impossible.
    #[test]
    fn sqlite_glob_of_an_impossible_operand_is_impossible() {
        for expression in ["x GLOB 'a'", "'a' GLOB x"] {
            let mut context = ColumnContext::new()
                .with_column("x", Evaluation::impossible(Some(Type::Builtin(BuiltinType::Text))));
            let evaluation = crate::evaluate(
                &parse_sqlite(expression),
                &sqlparser::dialect::SQLiteDialect {},
                &mut context,
                &Guarantees::new(),
            )
            .expect("the context resolves");
            assert!(evaluation.is_impossible(), "{expression}");
        }
    }

    /// A check admits a row where its pattern match is `NULL`, which over a
    /// constant pattern only a `NULL` subject makes, so the subject keeps the
    /// pattern's width or is `NULL`.
    #[test]
    fn a_pattern_check_bounds_the_length_of_every_value_it_admits() {
        for (dialect_is_sqlite, condition, expected) in [
            (false, "x LIKE 'ab'", Some(lengths(2, Some(2)))),
            (false, "x NOT LIKE 'ab'", None),
            (false, "x LIKE NULL", None),
            (true, "x GLOB '??'", Some(lengths(2, Some(2)))),
        ] {
            let mut context = text_x();
            let guarantees = if dialect_is_sqlite {
                implied(
                    &parse_sqlite(condition),
                    Outcomes::NOT_FALSE,
                    &sqlparser::dialect::SQLiteDialect {},
                    &mut context,
                    &Guarantees::new(),
                )
            } else {
                implied(
                    &parse(condition),
                    Outcomes::NOT_FALSE,
                    &PostgreSqlDialect {},
                    &mut context,
                    &Guarantees::new(),
                )
            }
            .expect("the context resolves");
            match expected {
                Some(expected) => {
                    assert_eq!(x_lengths(&guarantees), expected, "{condition}");
                    assert!(column(&guarantees, "x").may_be_null(), "{condition}");
                }
                None => assert_eq!(x_lengths(&guarantees).high, Bound::Unbounded, "{condition}"),
            }
        }
    }

    /// SQLite's `x IS y` is `x IS NOT DISTINCT FROM y`, so a column a check
    /// holds to a formatted copy of itself takes the format's width. `=`
    /// admits the rows the copy is `NULL` on, which bounds nothing.
    #[test]
    fn sqlite_is_reads_as_is_not_distinct_from() {
        for (condition, expected) in [
            ("date(x) IS x", Some(lengths(10, Some(11)))),
            ("x IS time(x)", Some(lengths(8, Some(8)))),
            ("date(x) = x", None),
            ("date(x) IS NOT x", None),
        ] {
            let mut context = text_x();
            let guarantees = implied(
                &parse_sqlite(condition),
                Outcomes::NOT_FALSE,
                &sqlparser::dialect::SQLiteDialect {},
                &mut context,
                &Guarantees::new(),
            )
            .expect("the context resolves");
            match expected {
                Some(expected) => assert_eq!(x_lengths(&guarantees), expected, "{condition}"),
                None => assert_eq!(x_lengths(&guarantees).high, Bound::Unbounded, "{condition}"),
            }
        }
        let mut context = ColumnContext::new()
            .with_column("x", plain_column(Some(Type::Builtin(BuiltinType::Text))));
        let evaluation = crate::evaluate(
            &parse_sqlite("x IS 'a'"),
            &sqlparser::dialect::SQLiteDialect {},
            &mut context,
            &Guarantees::new(),
        )
        .expect("the context resolves");
        assert!(!evaluation.may_be_null());
    }

    /// Text equal to text of bounded length holds as many characters, but
    /// `character` drops its padding before it compares, so a padded side
    /// bounds nothing.
    #[test]
    fn equal_text_takes_the_length_of_the_other_side() {
        use sql_values::postgres::CharLength;
        let sized = |builtin: fn(Option<CharLength>) -> BuiltinType, length| {
            unknown_column(Some(Type::Builtin(builtin(CharLength::new(length)))))
        };
        for (condition, expected) in [
            ("length(y) <= 2 AND x = y", Some(lengths(0, Some(2)))),
            ("length(y) <= 2 AND NOT x <> y", Some(lengths(0, Some(2)))),
            ("length(y) <= 2 AND x <> y", None),
            ("length(y) <= 2 AND x = ANY (ARRAY[y])", None),
        ] {
            let context = text_x()
                .with_column("y", sized(BuiltinType::Varchar, 5))
                .with_callee("length", length_callee());
            let guarantees = implied_with(context, &parse(condition), Outcomes::TRUE);
            match expected {
                Some(expected) => assert_eq!(x_lengths(&guarantees), expected, "{condition}"),
                None => assert_eq!(x_lengths(&guarantees).high, Bound::Unbounded, "{condition}"),
            }
        }
        // PostgreSQL 18 reads 'ab  '::varchar(5) = 'ab'::char(3) as true.
        let bounded = column(
            &implied_with(
                ColumnContext::new()
                    .with_column("y", sized(BuiltinType::Varchar, 5))
                    .with_callee("length", length_callee()),
                &parse("length(y) <= 2"),
                Outcomes::TRUE,
            ),
            "y",
        )
        .clone();
        for (y, expected) in [
            (BuiltinType::Varchar(CharLength::new(5)), Bound::Included(2)),
            (BuiltinType::Bpchar(CharLength::new(3)), Bound::Unbounded),
        ] {
            let mut prior = Guarantees::new();
            prior.restrict(
                crate::Subject::Reference(String::from("y")),
                bounded.clone().with_type(Type::Builtin(y)),
            );
            let mut context = ColumnContext::new()
                .with_column("x", sized(BuiltinType::Varchar, 5))
                .with_column("y", unknown_column(Some(Type::Builtin(y))));
            let guarantees = implied(
                &parse("x = y"),
                Outcomes::TRUE,
                &PostgreSqlDialect {},
                &mut context,
                &prior,
            )
            .expect("the context resolves");
            assert_eq!(x_lengths(&guarantees).high, expected, "{y:?}");
        }
    }

    /// The guarantees `x` matched against `values` takes `outcomes` under,
    /// and the positions whose plan the match asked for.
    fn matched(
        column: Evaluation,
        values: &[&str],
        outcomes: Outcomes,
    ) -> (Guarantees<String>, Vec<usize>) {
        let mut context = ColumnContext::new().with_column("x", column);
        let values: Vec<Expr> = values.iter().map(|value| parse(value)).collect();
        let mut asked = Vec::new();
        let guarantees = implied_match(
            &parse("x"),
            &values,
            |_: &mut ColumnContext, position| {
                asked.push(position);
                Ok(None)
            },
            outcomes,
            &PostgreSqlDialect {},
            &mut context,
            &Guarantees::new(),
        )
        .expect("the context resolves");
        (guarantees, asked)
    }

    /// A value list matches when its subject equals a value, fails when it
    /// differs from every value and is `NULL` otherwise.
    #[test]
    fn a_value_list_match_reads_as_its_equalities_joined_by_or() {
        let x = || unknown_column(Some(Type::Builtin(BuiltinType::Integer)));
        let admits = |guarantees: &Guarantees<String>, value: Option<i64>| {
            !guarantees.is_impossible()
                && guarantees.reference(&"x".to_string()).is_none_or(|x| {
                    match value {
                        Some(value) => x.may_be(&PgValue::Integer(value)),
                        None => x.may_be_null(),
                    }
                })
        };
        for (values, outcomes, admitted, refused) in [
            (&["1", "2"][..], Outcomes::TRUE, &[Some(1), Some(2)][..], &[Some(3), None][..]),
            (&["1", "2"], Outcomes::FALSE, &[Some(3)], &[Some(1), Some(2), None]),
            (&["1", "2"], Outcomes::NULL, &[None], &[Some(1), Some(3)]),
            (&["1", "NULL"], Outcomes::TRUE, &[Some(1)], &[Some(3), None]),
            (&["1", "NULL"], Outcomes::NULL, &[Some(3), None], &[Some(1)]),
        ] {
            let (guarantees, asked) = matched(x(), values, outcomes);
            assert_eq!(asked, [0, 1], "{values:?}");
            for value in admitted {
                assert!(admits(&guarantees, *value), "{values:?} {outcomes:?} {value:?}");
            }
            for value in refused {
                assert!(!admits(&guarantees, *value), "{values:?} {outcomes:?} {value:?}");
            }
        }
        let (never_false, _) = matched(x(), &["1", "NULL"], Outcomes::FALSE);
        assert!(never_false.is_impossible());
        // A subject equal to the first value on every row asks for no later
        // plan.
        let x_itself = plain_column(Some(Type::Builtin(BuiltinType::Integer)));
        let (guarantees, asked) = matched(x_itself, &["x", "1"], Outcomes::TRUE);
        assert!(!guarantees.is_impossible());
        assert_eq!(asked, [0]);
    }

    /// A value list match may raise where a comparison it reaches may raise,
    /// and reaches no comparison past a value the subject always equals.
    #[test]
    fn a_value_list_match_raises_only_through_a_comparison_it_reaches() {
        let one = Evaluation::<core::convert::Infallible>::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(1)])),
        );
        for (column, values, raises, reached) in [
            (unknown_column(Some(Type::Builtin(BuiltinType::Integer))), ["1", "1 / 0"], true, 2),
            (unknown_column(Some(Type::Builtin(BuiltinType::Integer))), ["1", "2"], false, 2),
            (one, ["1", "1 / 0"], false, 1),
        ] {
            let mut context = ColumnContext::new().with_column("x", column);
            let values: Vec<Expr> = values.iter().map(|value| parse(value)).collect();
            let mut asked = Vec::new();
            let may_raise = may_raise_match(
                &parse("x"),
                &values,
                |_: &mut ColumnContext, position| {
                    asked.push(position);
                    Ok(None)
                },
                &PostgreSqlDialect {},
                &mut context,
                &Guarantees::new(),
            )
            .expect("the context resolves");
            assert_eq!(may_raise, raises, "{values:?}");
            assert_eq!(asked.len(), reached, "{values:?}");
        }
    }
}
