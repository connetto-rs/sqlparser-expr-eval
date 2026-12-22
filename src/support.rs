//! Helpers shared by the forward and the backward evaluation passes.

use alloc::{collections::BTreeSet, string::String, vec::Vec};
use core::ops::{Bound, ControlFlow};

use sql_values::postgres::{BuiltinType, PgArray, PgNumeric, PgValue};
use sqlparser::ast::{
    BinaryOperator, CastKind, Expr, Function, FunctionArg, FunctionArgExpr, FunctionArgumentList,
    FunctionArguments, InTarget, ObjectName, Query, SetExpr, Statement, TableFactor,
    TableFunctionArgs, Value, Visitor,
};
use sqlstate::pg;

use super::{
    context::{Callee, CalleeKind, Context, Planning, Resolved, Volatility},
    dialect::EvalDialect,
    domain::{Evaluation, Interval, Outcomes, Values},
    forward::DEPTH_LIMIT,
    guarantees::Subject,
    scalar::{ScalarType, Type},
    syntax::{argument_expression, is_reference, plain_arguments, unnest},
};
use crate::{ContextFreeDialect, Raises, predicate::is_row_call};

/// Resolves `expression` through the context when it is a reference,
/// `None` otherwise.
pub(crate) fn resolve_reference<Reference, Handle, Error>(
    context: &mut impl Context<Reference = Reference, Type = Handle, Error = Error>,
    expression: &Expr,
) -> Result<Option<Resolved<Reference, Handle>>, Error> {
    if is_reference(expression) { context.reference(expression) } else { Ok(None) }
}

/// The subject a guarantee about `expression` is keyed under, asking the
/// context to resolve a reference, `None` when no guarantee may be keyed
/// under it.
///
/// An expression other than a reference is a subject when it takes one
/// value on a row of one statement. Its calls are ordinary functions no
/// more volatile than stable, or calls the dialect recognises as immutable
/// by name, the names it reads outside its subqueries resolve through the
/// context, and its subqueries read no outer column. Two calls of
/// `random()` differ. The subject holds the references the names resolve
/// to, so an expression spelled alike in a nested query, where a name may
/// read another column, is another subject.
pub(crate) fn subject<C: Context>(
    dialect: &dyn EvalDialect<C>,
    context: &mut C,
    expression: &Expr,
) -> Result<Option<Subject<C::Reference>>, C::Error> {
    let expression = unnest(expression);
    if let Some(resolved) = resolve_reference(context, expression)? {
        return Ok(Some(Subject::Reference(resolved.reference)));
    }
    let mut walk = SubjectWalk { dialect, context, references: Vec::new() };
    let mut stack = vec![(expression, 0)];
    while let Some((node, depth)) = stack.pop() {
        // A subject is copied and compared by recursion, so one deeper than
        // the passes read is none.
        if depth >= DEPTH_LIMIT {
            return Ok(None);
        }
        let mut operands = Deeper { stack: &mut stack, depth: depth + 1 };
        if !stable_node(&mut walk, node, Some(depth), &mut operands)? {
            return Ok(None);
        }
    }
    Ok(Some(Subject::Expression { expression: expression.clone(), references: walk.references }))
}

/// The dialect and the context [`subject`] reads an
/// expression under, with the references its names resolved to so far.
struct SubjectWalk<'a, C: Context> {
    dialect: &'a dyn EvalDialect<C>,
    context: &'a mut C,
    references: Vec<C::Reference>,
}

/// Whether `node` keeps the expression it stands in one value on a row of
/// one statement as [`subject`] reads it, extending `operands` with the
/// operands that must as well and the walk's references with what its name
/// resolves to. `depth` is how deep `node` stands in the subject, `None` in
/// a subquery, whose own relations may hold a column of any name, so it
/// names none, and whose nested queries the caller walks itself.
fn stable_node<'a, C: Context>(
    walk: &mut SubjectWalk<'_, C>,
    node: &'a Expr,
    depth: Option<u32>,
    operands: &mut impl Extend<&'a Expr>,
) -> Result<bool, C::Error> {
    if crate::resolution_effects::volatility(walk.context, node)? > Volatility::Stable {
        return Ok(false);
    }
    if is_reference(node) {
        // A positional parameter is no column, so a subquery never hides
        // one, and one the context leaves unbound holds one value per
        // statement.
        let parameter = matches!(node, Expr::Value(_));
        if depth.is_none() && !parameter {
            return Ok(false);
        }
        return Ok(match walk.context.reference(node)? {
            Some(resolved) => {
                walk.references.push(resolved.reference);
                true
            }
            None => parameter,
        });
    }
    let query = |walk: &mut SubjectWalk<'_, C>, subquery: &Query| {
        depth.map_or(Ok(true), |depth| stable_query(walk, subquery, depth))
    };
    Ok(match node {
        Expr::Function(call) if walk.context.has_catalog() => {
            let arguments = plain_arguments(call);
            operands.extend(arguments.into_iter().flatten().filter_map(argument_expression));
            arguments.is_some()
        }
        Expr::Function(call)
            if simple_name(&call.name)
                .is_some_and(|name| walk.dialect.named_call_is_immutable(&name)) =>
        {
            let arguments = plain_arguments(call);
            operands.extend(arguments.into_iter().flatten().filter_map(argument_expression));
            arguments.is_some()
        }
        Expr::Function(call) => {
            push_call_arguments(walk.context, operands, call, |callee| {
                callee.volatility <= Volatility::Stable
            })?
        }
        Expr::Exists { subquery, .. } | Expr::Subquery(subquery) => query(walk, subquery)?,
        Expr::In { expr, target: InTarget::Subquery(subquery), .. } => {
            operands.extend([&**expr]);
            query(walk, subquery)?
        }
        Expr::AnyOp { left, right, .. } | Expr::AllOp { left, right, .. } => {
            operands.extend([&**left, &**right]);
            true
        }
        _ => push_operands(operands, node),
    })
}

/// The stack of the walk of [`subject`], taking operands one level below
/// the node that extends it.
struct Deeper<'s, 'a> {
    stack: &'s mut Vec<(&'a Expr, u32)>,
    depth: u32,
}

impl<'a> Extend<&'a Expr> for Deeper<'_, 'a> {
    fn extend<I: IntoIterator<Item = &'a Expr>>(&mut self, operands: I) {
        let depth = self.depth;
        self.stack.extend(operands.into_iter().map(|operand| (operand, depth)));
    }
}

/// Whether two readings of `query` in one statement return the same rows.
/// The query names no column, since any may be an outer one, reads no table
/// or view, since a view may run a volatile function, and takes no rows by
/// an order that may change between two scans. Each node holds what
/// [`stable_node`] asks of a nested one, and the walk's references gain
/// what its parameters resolve to. The query stands `depth` deep in the
/// subject.
fn stable_query<C: Context>(
    walk: &mut SubjectWalk<'_, C>,
    query: &Query,
    depth: u32,
) -> Result<bool, C::Error> {
    match sqlparser_walk::walk(query, &mut StableQuery { walk, depth }) {
        ControlFlow::Continue(()) => Ok(true),
        ControlFlow::Break(None) => Ok(false),
        ControlFlow::Break(Some(error)) => Err(error),
    }
}

/// The walk of [`stable_query`], breaking with `None` at the first part
/// that may differ between two readings and with the context's error.
struct StableQuery<'w, 'a, C: Context> {
    walk: &'w mut SubjectWalk<'a, C>,
    /// How deep the walk stands in the subject.
    depth: u32,
}

impl<C: Context> StableQuery<'_, '_, C> {
    /// Continues when `stable` holds, breaking as [`StableQuery`] does.
    fn proceed(stable: Result<bool, C::Error>) -> ControlFlow<Option<C::Error>> {
        match stable {
            Ok(true) => ControlFlow::Continue(()),
            Ok(false) => ControlFlow::Break(None),
            Err(error) => ControlFlow::Break(Some(error)),
        }
    }

    /// Steps one level deeper, breaking past the depth [`subject`] reads.
    fn descend(&mut self) -> ControlFlow<Option<C::Error>> {
        self.depth += 1;
        Self::proceed(Ok(self.depth < DEPTH_LIMIT))
    }

    /// Whether the set-returning call of `name` over `args` in a `FROM`
    /// list reaches only ordinary functions no more volatile than stable.
    fn stable_call(&mut self, name: &ObjectName, args: &[FunctionArg]) -> Result<bool, C::Error> {
        let call = Function {
            name: name.clone(),
            uses_odbc_syntax: false,
            parameters: FunctionArguments::None,
            args: FunctionArguments::List(FunctionArgumentList {
                duplicate_treatment: None,
                args: args.to_vec(),
                clauses: Vec::new(),
            }),
            filter: None,
            keep: None,
            null_treatment: None,
            over: None,
            within_group: Vec::new(),
        };
        push_call_arguments(self.walk.context, &mut Discard, &call, |callee| {
            callee.volatility <= Volatility::Stable
        })
    }
}

impl<C: Context> Visitor for StableQuery<'_, '_, C> {
    type Break = Option<C::Error>;

    fn pre_visit_query(&mut self, query: &Query) -> ControlFlow<Self::Break> {
        self.descend()?;
        let unordered = query.limit_clause.is_none() && query.fetch.is_none();
        let plain = query.for_clause.is_none()
            && query.settings.is_none()
            && query.format_clause.is_none()
            && query.pipe_operators.is_empty();
        Self::proceed(Ok(unordered && plain && !reads_table(&query.body)))
    }

    fn post_visit_query(&mut self, _query: &Query) -> ControlFlow<Self::Break> {
        self.depth -= 1;
        ControlFlow::Continue(())
    }

    fn pre_visit_statement(&mut self, _statement: &Statement) -> ControlFlow<Self::Break> {
        // A data-modifying statement runs once per reading.
        ControlFlow::Break(None)
    }

    fn pre_visit_table_factor(&mut self, factor: &TableFactor) -> ControlFlow<Self::Break> {
        Self::proceed(match factor {
            TableFactor::Table {
                name,
                args: Some(TableFunctionArgs { args, settings: None }),
                version: None,
                with_ordinality: false,
                sample: None,
                ..
            }
            | TableFactor::Function { name, args, with_ordinality: false, .. } => {
                self.stable_call(name, args)
            }
            TableFactor::Derived { sample: None, .. }
            | TableFactor::NestedJoin { .. }
            | TableFactor::TableFunction { .. }
            | TableFactor::UNNEST { .. } => Ok(true),
            _ => Ok(false),
        })
    }

    fn pre_visit_expr(&mut self, node: &Expr) -> ControlFlow<Self::Break> {
        self.descend()?;
        Self::proceed(stable_node(self.walk, node, None, &mut Discard))
    }

    fn post_visit_expr(&mut self, _node: &Expr) -> ControlFlow<Self::Break> {
        self.depth -= 1;
        ControlFlow::Continue(())
    }
}

/// Whether `body` reads a table through `TABLE name` outside its nested
/// queries.
fn reads_table(body: &SetExpr) -> bool {
    match body {
        SetExpr::Table(_) => true,
        SetExpr::SetOperation { left, right, .. } => reads_table(left) || reads_table(right),
        _ => false,
    }
}

/// A sink dropping the operands a check extends it with, for a walk that
/// visits them itself.
struct Discard;

impl<T> Extend<T> for Discard {
    fn extend<I: IntoIterator<Item = T>>(&mut self, _items: I) {}
}

/// How the context plans `node` when the evaluator does not read it from
/// its parts, as a reference or a node the context answers, `None` for any
/// other node.
pub(crate) fn opaque_planning<C: Context>(
    context: &mut C,
    node: &Expr,
) -> Result<Option<Planning>, C::Error> {
    if is_reference(node) || context.expression(node)?.is_some() {
        context.planning(node).map(Some)
    } else {
        Ok(None)
    }
}

/// Whether `expression` is built from literals, operators, casts,
/// collations, `CASE`, lists, calls of ordinary functions no more volatile
/// than `most_volatile` and references and answered nodes the context plans
/// as constants alone, with no node `excluded` answers `true` for.
pub(crate) fn fixed<C: Context>(
    context: &mut C,
    expression: &Expr,
    most_volatile: Volatility,
    mut excluded: impl FnMut(&mut C, &Expr) -> Result<bool, C::Error>,
) -> Result<bool, C::Error> {
    // The walk keeps its own stack, so a long left-deep chain costs no
    // recursion.
    let mut stack = vec![expression];
    while let Some(node) = stack.pop() {
        let node = unnest(node);
        if let Some(planning) = opaque_planning(context, node)? {
            if planning != Planning::Constant {
                return Ok(false);
            }
            continue;
        }
        if crate::resolution_effects::volatility(context, node)? > most_volatile {
            return Ok(false);
        }
        if excluded(context, node)? {
            return Ok(false);
        }
        let fixed = match node {
            Expr::Function(call) if context.has_catalog() => {
                let arguments = plain_arguments(call);
                stack.extend(arguments.into_iter().flatten().filter_map(argument_expression));
                arguments.is_some()
            }
            Expr::Function(call) => {
                push_call_arguments(context, &mut stack, call, |callee| {
                    callee.volatility <= most_volatile
                })?
            }
            _ => push_operands(&mut stack, node),
        };
        if !fixed {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Pushes the operands of `node` when it is a literal, or an operator, a
/// cast, a collation, a test, a list or a `CASE` over operands, answering
/// `false` for any other node.
pub(crate) fn push_operands<'a>(stack: &mut impl Extend<&'a Expr>, node: &'a Expr) -> bool {
    match node {
        Expr::Value(_) | Expr::TypedString(_) => {}
        Expr::Nested(value)
        | Expr::Cast { expr: value, .. }
        | Expr::Collate { expr: value, .. }
        | Expr::UnaryOp { expr: value, .. }
        | Expr::IsNull { expr: value, .. }
        | Expr::IsNotNull { expr: value, .. }
        | Expr::IsTrue(value)
        | Expr::IsNotTrue(value)
        | Expr::IsFalse(value)
        | Expr::IsNotFalse(value)
        | Expr::IsUnknown(value)
        | Expr::IsNotUnknown(value) => stack.extend([&**value]),
        Expr::BinaryOp { left, right, .. }
        | Expr::IsDistinctFrom(left, right)
        | Expr::IsNotDistinctFrom(left, right) => stack.extend([&**left, &**right]),
        Expr::Between { expr, low, high, .. } => stack.extend([&**expr, &**low, &**high]),
        Expr::In { expr, target: InTarget::List(list), .. } => {
            stack.extend([&**expr]);
            stack.extend(list);
        }
        Expr::Tuple(values) => stack.extend(values),
        Expr::Array(array) => stack.extend(&array.elem),
        Expr::Case { operand, conditions, else_result, .. } => {
            stack.extend(operand.as_deref());
            stack.extend(else_result.as_deref());
            for when in conditions {
                stack.extend([&when.condition, &when.result]);
            }
        }
        _ => return false,
    }
    true
}

/// Pushes the arguments of `call` when it is a plain call whose every callee
/// is an ordinary function the planner neither evaluates nor inlines, so that
/// folding the call folds its arguments alone. The planner evaluates such a
/// call only when the whole call is [`fixed`] over immutable callees.
pub(crate) fn push_unfolded_call<'a, C: Context>(
    context: &mut C,
    stack: &mut Vec<&'a Expr>,
    call: &'a Function,
) -> Result<bool, C::Error> {
    push_call_arguments(context, stack, call, |callee| !callee.inlinable)
}

/// Pushes the arguments of `call` when it is a plain call whose every callee
/// is an ordinary function `admits`, answering `false` with `stack` left as
/// it was otherwise.
fn push_call_arguments<'a, C: Context>(
    context: &mut C,
    stack: &mut impl Extend<&'a Expr>,
    call: &'a Function,
    admits: impl Fn(&Callee<C::Type>) -> bool,
) -> Result<bool, C::Error> {
    let Some(arguments) = plain_arguments(call) else {
        return Ok(false);
    };
    let callees = context.callees(call)?;
    let admitted = !callees.is_empty()
        && callees.iter().all(|callee| callee.kind == CalleeKind::Normal && admits(callee));
    if admitted {
        stack.extend(arguments.iter().filter_map(argument_expression));
    }
    Ok(admitted)
}

/// Whether the planner may fold `expression` to a `NULL` constant, which a
/// tree of resolved run-time references, answered run-time nodes,
/// non-`NULL` literals, casts, unary operators and comparison, arithmetic
/// and `||` operators never does.
pub(crate) fn may_fold_to_null<C: Context>(
    context: &mut C,
    expression: &Expr,
) -> Result<bool, C::Error> {
    let mut stack = vec![expression];
    while let Some(node) = stack.pop() {
        let node = unnest(node);
        if let Some(planning) = opaque_planning(context, node)? {
            let resolved = !is_reference(node) || context.reference(node)?.is_some();
            if planning == Planning::RunTime && resolved {
                continue;
            }
            return Ok(true);
        }
        match node {
            Expr::Value(value) if matches!(value.value, Value::Null) => return Ok(true),
            Expr::Value(_) | Expr::TypedString(_) => {}
            Expr::Cast { kind: CastKind::Cast | CastKind::DoubleColon, expr, .. }
            | Expr::UnaryOp { expr, .. } => stack.push(expr),
            Expr::BinaryOp {
                left,
                op:
                    BinaryOperator::Eq
                    | BinaryOperator::NotEq
                    | BinaryOperator::Lt
                    | BinaryOperator::LtEq
                    | BinaryOperator::Gt
                    | BinaryOperator::GtEq
                    | BinaryOperator::Plus
                    | BinaryOperator::Minus
                    | BinaryOperator::Multiply
                    | BinaryOperator::Divide
                    | BinaryOperator::Modulo
                    | BinaryOperator::StringConcat,
                right,
            } => stack.extend([&**left, &**right]),
            _ => return Ok(true),
        }
    }
    Ok(false)
}

/// The fields of a row constructor, `(a, b)` or a `ROW(...)` call the
/// dialect reads as one, `None` for any other expression.
pub(crate) fn row_fields<'a>(
    dialect: &dyn ContextFreeDialect,
    expression: &'a Expr,
) -> Option<Vec<&'a Expr>> {
    match unnest(expression) {
        Expr::Tuple(fields) => Some(fields.iter().collect()),
        Expr::Function(call) => row_call(dialect, call),
        _ => None,
    }
}

/// The fields of a `ROW(...)` call the dialect reads as a row constructor,
/// `None` for any other call.
pub(crate) fn row_call<'a>(
    dialect: &dyn ContextFreeDialect,
    call: &'a Function,
) -> Option<Vec<&'a Expr>> {
    if dialect.row_keyword_constructs_rows() { row_call_fields(call) } else { None }
}

/// Whether `expression` is a row constructor of an unknown number of fields,
/// one expanding a `*` or a `ROW(...)` call the dialect does not read.
pub(crate) fn is_uncounted_row(dialect: &dyn ContextFreeDialect, expression: &Expr) -> bool {
    match unnest(expression) {
        Expr::Tuple(fields) => {
            fields
                .iter()
                .any(|field| matches!(field, Expr::Wildcard(_) | Expr::QualifiedWildcard(..)))
        }
        Expr::Function(call) => is_named_row(call) && row_call(dialect, call).is_none(),
        _ => false,
    }
}

/// The subquery `right` is, where `left` is a row constructor PostgreSQL
/// compares with its columns.
pub(crate) fn row_against_subquery<'a>(
    dialect: &dyn ContextFreeDialect,
    left: &Expr,
    right: &'a Expr,
) -> Option<&'a Query> {
    let Expr::Subquery(subquery) = unnest(right) else {
        return None;
    };
    (row_fields(dialect, left).is_some() || is_uncounted_row(dialect, left)).then_some(subquery)
}

/// The operand and the subquery of `(field, ...) op (subquery)` or
/// `x LIKE ANY (subquery)`, comparisons read no further than their operands.
pub(crate) fn unread_subquery<'a>(
    dialect: &dyn ContextFreeDialect,
    expression: &'a Expr,
) -> Option<(&'a Expr, &'a Query)> {
    match expression {
        Expr::BinaryOp { op: BinaryOperator::And | BinaryOperator::Or, .. } => None,
        Expr::BinaryOp { left, right, .. } => {
            Some((left, row_against_subquery(dialect, left, right)?))
        }
        Expr::Like { any: true, expr, pattern, .. }
        | Expr::ILike { any: true, expr, pattern, .. } => {
            match unnest(pattern) {
                Expr::Subquery(subquery) => Some((expr, subquery)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The fields of `left` and `right` when both are row constructors, as
/// [`row_fields`] reads them.
pub(crate) fn row_operands<'a>(
    dialect: &dyn ContextFreeDialect,
    left: &'a Expr,
    right: &'a Expr,
) -> Option<(Vec<&'a Expr>, Vec<&'a Expr>)> {
    Some((row_fields(dialect, left)?, row_fields(dialect, right)?))
}

/// [`row_operands`] of `left op right` where `op` is `=` or `<>`, the row
/// comparisons read field by field.
pub(crate) fn row_equality_operands<'a>(
    dialect: &dyn ContextFreeDialect,
    left: &'a Expr,
    op: &BinaryOperator,
    right: &'a Expr,
) -> Option<(Vec<&'a Expr>, Vec<&'a Expr>)> {
    if !matches!(op, BinaryOperator::Eq | BinaryOperator::NotEq) {
        return None;
    }
    row_operands(dialect, left, right)
}

/// Whether `expression` compares two operands spelled as row constructors
/// by `=`, `<>`, `<`, `<=`, `>`, `>=` or `IS [NOT] DISTINCT FROM`, a
/// `ROW(...)` call counted whatever the dialect reads it as.
pub(crate) fn spelled_row_comparison(expression: &Expr) -> bool {
    let spelled =
        |operand: &Expr| matches!(unnest(operand), Expr::Tuple(_)) || is_row_call(operand);
    match expression {
        Expr::BinaryOp {
            left,
            op:
                BinaryOperator::Eq
                | BinaryOperator::NotEq
                | BinaryOperator::Lt
                | BinaryOperator::LtEq
                | BinaryOperator::Gt
                | BinaryOperator::GtEq,
            right,
        }
        | Expr::IsDistinctFrom(left, right)
        | Expr::IsNotDistinctFrom(left, right) => spelled(left) && spelled(right),
        _ => false,
    }
}

/// The fields of an unquoted, unqualified `ROW(...)` call passing plain
/// expressions alone.
fn row_call_fields(call: &Function) -> Option<Vec<&Expr>> {
    Some(row_call_arguments(call)?.iter().filter_map(argument_expression).collect())
}

/// Whether `call` is spelled `ROW(...)`, unquoted and unqualified.
fn is_named_row(call: &Function) -> bool {
    let [name] = call.name.0.as_slice() else {
        return false;
    };
    name.as_ident()
        .is_some_and(|name| name.quote_style.is_none() && name.value.eq_ignore_ascii_case("row"))
}

/// The arguments of an unquoted, unqualified `ROW(...)` call passing plain
/// expressions alone.
pub(crate) fn row_call_arguments(call: &Function) -> Option<&[FunctionArg]> {
    if !is_named_row(call)
        || call.filter.is_some()
        || call.keep.is_some()
        || call.over.is_some()
        || call.null_treatment.is_some()
        || !call.within_group.is_empty()
        || !matches!(call.parameters, FunctionArguments::None)
    {
        return None;
    }
    let FunctionArguments::List(FunctionArgumentList { duplicate_treatment: None, args, clauses }) =
        &call.args
    else {
        return None;
    };
    let plain = !args.is_empty()
        && clauses.is_empty()
        && args
            .iter()
            .all(|argument| matches!(argument, FunctionArg::Unnamed(FunctionArgExpr::Expr(_))));
    plain.then_some(args)
}

/// The evaluation narrowed to the values and the `NULL` possibility that
/// `outcomes` allow, as a condition restricted to them.
#[must_use]
pub(crate) fn prune<C: Context>(
    evaluation: &Evaluation<C::Type>,
    outcomes: Outcomes,
    context: &C,
) -> Evaluation<C::Type> {
    let values = match evaluation.values() {
        Values::Listed(listed) => {
            let kept: BTreeSet<PgValue> = listed
                .iter()
                .filter(|value| {
                    match value {
                        PgValue::Boolean(true) => outcomes.truth,
                        PgValue::Boolean(false) => outcomes.falsity,
                        _ => true,
                    }
                })
                .cloned()
                .collect();
            Values::Listed(kept)
        }
        // A boolean set always lists its members, so an unlisted value
        // keeps its exclusions.
        Values::Unlisted(_) => evaluation.values().clone(),
    };
    let mut pruned = Evaluation::reading(
        evaluation.ty().cloned(),
        evaluation.may_be_null() && outcomes.null,
        evaluation.errors(),
        values,
    )
    .with_collation(evaluation.collation());
    pruned.normalise(context);
    pruned
}

/// The outcomes of `left AND right`, three-valued.
#[must_use]
pub(crate) fn and_outcomes(left: Outcomes, right: Outcomes) -> Outcomes {
    Outcomes {
        truth: left.truth && right.truth,
        falsity: left.falsity || (right.falsity && (left.truth || left.null)),
        null: (left.null && right.truth) || (right.null && left.truth) || (left.null && right.null),
    }
}

/// The outcomes of `left OR right`, three-valued.
#[must_use]
pub(crate) fn or_outcomes(left: Outcomes, right: Outcomes) -> Outcomes {
    Outcomes {
        truth: left.truth || right.truth,
        falsity: left.falsity && right.falsity,
        null: (left.null && right.falsity)
            || (right.null && left.falsity)
            || (left.null && right.null),
    }
}

/// The outcomes of `NOT left`, three-valued.
#[must_use]
pub(crate) fn not_outcomes(left: Outcomes) -> Outcomes {
    Outcomes { truth: left.falsity, falsity: left.truth, null: left.null }
}

/// The one-outcome readings of an outcome set, in reading order.
pub(crate) const OUTCOMES: [Outcomes; 3] = [Outcomes::TRUE, Outcomes::FALSE, Outcomes::NULL];

/// The outcomes of `left AND right` over the outcome sets, three-valued.
#[must_use]
pub(crate) fn and_outcomes_set(left: Outcomes, right: Outcomes) -> Outcomes {
    product_outcomes(Outcomes::NONE, left, right, and_outcomes)
}

/// The outcomes of `left OR right` over the outcome sets, three-valued.
#[must_use]
pub(crate) fn or_outcomes_set(left: Outcomes, right: Outcomes) -> Outcomes {
    product_outcomes(Outcomes::NONE, left, right, or_outcomes)
}

/// The outcomes `combine` gives the members of the two sets, in every
/// pairing.
fn product_outcomes(
    mut out: Outcomes,
    left: Outcomes,
    right: Outcomes,
    combine: fn(Outcomes, Outcomes) -> Outcomes,
) -> Outcomes {
    for a in OUTCOMES {
        if a.intersection(left).is_empty() {
            continue;
        }
        for b in OUTCOMES {
            if b.intersection(right).is_empty() {
                continue;
            }
            out = out.union(combine(a, b));
        }
    }
    out
}

/// Whether two numeric intervals admit no common value.
#[must_use]
pub(crate) fn intervals_disjoint(a: &Interval<PgNumeric>, b: &Interval<PgNumeric>) -> bool {
    a.meet(b).is_empty()
}

/// The smallest and the largest of the listed numeric datums.
fn listed_numbers(values: &BTreeSet<PgValue>) -> (Option<PgNumeric>, Option<PgNumeric>) {
    // The set iterates in ascending datum order, so the numeric value it
    // admits first is its minimum and the one it admits last its maximum.
    let mut low = None;
    let mut high = None;
    for value in values {
        if let Some(number) = value.as_numeric() {
            if low.is_none() {
                low = Some(number.clone());
            }
            high = Some(number);
        }
    }
    (low, high)
}

/// The numeric interval a value set lies in, unbounded when unknown.
#[must_use]
pub(crate) fn number_bounds(values: &Values) -> Interval<PgNumeric> {
    match values {
        Values::Listed(listed) => {
            let (low, high) = listed_numbers(listed);
            Interval {
                low: low.map_or(Bound::Unbounded, Bound::Included),
                high: high.map_or(Bound::Unbounded, Bound::Included),
            }
        }
        Values::Unlisted(unlisted) => unlisted.numbers.clone(),
    }
}

/// The character-length interval a value set's text lies in, unbounded when
/// unknown or when it lists no text.
#[must_use]
pub(crate) fn length_bounds(values: &Values) -> Interval<u64> {
    match values {
        Values::Listed(listed) => {
            let mut lengths = listed.iter().filter_map(crate::scalar::text_length);
            let Some(first) = lengths.next() else {
                return Interval::unbounded();
            };
            let (low, high) = lengths
                .fold((first, first), |(low, high), length| (low.min(length), high.max(length)));
            Interval { low: Bound::Included(low), high: Bound::Included(high) }
        }
        Values::Unlisted(unlisted) => unlisted.length.clone(),
    }
}

/// The unqualified, lowercased name of a call with a single unquoted name
/// segment, the only spelling that names a keyword construct such as
/// `COALESCE`. A qualified or quoted name names a routine of that name.
#[must_use]
pub(crate) fn simple_name(name: &ObjectName) -> Option<String> {
    let [part] = name.0.as_slice() else {
        return None;
    };
    part.as_ident()
        .filter(|ident| ident.quote_style.is_none())
        .map(|ident| ident.value.to_lowercase())
}

/// The argument expressions of a call, in order, `None` where a wildcard or
/// an unsupported form takes the argument's place.
#[must_use]
pub(crate) fn call_arguments(function: &Function) -> Vec<Option<Expr>> {
    let FunctionArguments::List(list) = &function.args else {
        return Vec::new();
    };
    list.args.iter().map(|argument| argument_expression(argument).cloned()).collect()
}

/// Whether `num_nulls`, when `nulls`, or `num_nonnulls` counts an argument
/// read as `argument`, `None` while its nullness is open.
#[must_use]
pub(crate) fn null_counted<Handle: Clone + Ord + core::fmt::Debug>(
    nulls: bool,
    argument: &Evaluation<Handle>,
) -> Option<bool> {
    if !argument.may_be_null() {
        Some(!nulls)
    } else if argument.values().is_empty() {
        Some(nulls)
    } else {
        None
    }
}

/// The numeric value of a character count, `None` past `i64`.
#[must_use]
pub(crate) fn count_numeric(count: u64) -> Option<PgNumeric> {
    i64::try_from(count).ok().map(PgNumeric::from)
}

/// The values of a listed set, admitted by `interval`.
#[must_use]
pub(crate) fn filter_listed_by_interval(
    values: &BTreeSet<PgValue>,
    interval: &Interval<PgNumeric>,
) -> BTreeSet<PgValue> {
    values
        .iter()
        .filter(|value| value.as_numeric().is_some_and(|number| interval.contains(&number)))
        .cloned()
        .collect()
}

/// Whether two value sets could hold a common value on one row.
#[must_use]
pub(crate) fn values_share<C: Context>(
    left: &Evaluation<C::Type>,
    right: &Evaluation<C::Type>,
    context: &C,
) -> bool {
    match (left.values(), right.values()) {
        (Values::Listed(l), Values::Listed(r)) => {
            if l.is_empty() || r.is_empty() {
                return false;
            }
            l.iter().any(|value| r.contains(value))
        }
        (Values::Listed(l), Values::Unlisted(u)) | (Values::Unlisted(u), Values::Listed(l)) => {
            if l.is_empty() {
                return false;
            }
            l.iter().any(|value| u.admits(value))
        }
        (Values::Unlisted(l), Values::Unlisted(r)) => {
            if left.scalar(context).is_number() && right.scalar(context).is_number() {
                !intervals_disjoint(&l.numbers, &r.numbers)
            } else if left.scalar(context).is_text() && right.scalar(context).is_text() {
                !l.length.is_empty() && !r.length.is_empty()
            } else {
                !left.values().is_empty() && !right.values().is_empty()
            }
        }
    }
}

/// Whether the type could stand for a condition.
#[must_use]
pub(crate) fn could_be_boolean(ty: &ScalarType) -> bool {
    matches!(ty, ScalarType::Boolean | ScalarType::Unknown | ScalarType::UnknownLiteral)
}

/// `evaluation` read as a condition: an untyped literal through the
/// `boolean` input, and a value of another type as any `boolean` an engine
/// may coerce it to, or a raise.
#[must_use]
pub(crate) fn as_condition<C: Context>(
    evaluation: Evaluation<C::Type>,
    context: &C,
) -> Evaluation<C::Type> {
    match evaluation.scalar(context) {
        ScalarType::Boolean | ScalarType::Unknown => evaluation,
        _ if evaluation.is_impossible() => {
            Evaluation::impossible(Type::Builtin(BuiltinType::Boolean))
        }
        ScalarType::UnknownLiteral => {
            crate::forward::fold::reinterpret_unknown(
                evaluation,
                Some(&Type::Builtin(BuiltinType::Boolean)),
                context,
            )
        }
        // No engine reads an array as a condition.
        ScalarType::Array => {
            Evaluation::raising(Type::Builtin(BuiltinType::Boolean), Some(pg::DATATYPE_MISMATCH))
        }
        _ => {
            Evaluation::new(
                Type::Builtin(BuiltinType::Boolean),
                evaluation.may_be_null(),
                Raises::Any,
                Values::Unlisted(crate::domain::Unlisted::any()),
            )
        }
    }
}

/// Whether an engine may refuse a unary sign over `evaluation`, as over a
/// non-number type or an untyped `NULL`.
#[must_use]
pub(crate) fn sign_may_raise<C: Context>(evaluation: &Evaluation<C::Type>, context: &C) -> bool {
    let ty = evaluation.scalar(context);
    let untyped_null = evaluation.is_untyped_null();
    untyped_null || !(ty.is_number() || matches!(ty, ScalarType::Float | ScalarType::Unknown))
}

/// The non-`NULL` members of `array`, and whether it holds a `NULL` member.
pub(crate) fn array_members(array: &PgArray) -> (BTreeSet<PgValue>, bool) {
    let (mut values, mut null) = (BTreeSet::new(), false);
    for member in array.elements() {
        if let Some(member) = member {
            values.insert(member.clone());
        } else {
            null = true;
        }
    }
    (values, null)
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeSet;
    use core::ops::Bound;

    use sql_values::postgres::{BuiltinType, PgNumeric, PgValue};
    use sqlparser::{
        ast::{Expr, Function},
        dialect::{GenericDialect, PostgreSqlDialect},
        parser::Parser,
    };

    use super::{and_outcomes, intervals_disjoint, not_outcomes, number_bounds, or_outcomes};
    use crate::{
        Raises,
        context::{Callee, CalleeKind, Context, NullInput, NullResult, Resolved, Volatility},
        domain::{Evaluation, Interval, Outcomes, Unlisted, Values},
        guarantees::Subject,
        scalar::Type,
        syntax::{is_reference, unnest},
        test_context::{ColumnContext, parse, strict_callee},
    };

    /// [`super::subject`] under PostgreSQL.
    fn subject<C: Context>(
        context: &mut C,
        expression: &Expr,
    ) -> Result<Option<Subject<C::Reference>>, C::Error> {
        super::subject(&PostgreSqlDialect {}, context, expression)
    }

    /// A context whose callee lookup always fails.
    struct FailingCallees;

    impl Context for FailingCallees {
        type Reference = String;
        type Type = core::convert::Infallible;
        type Operator = core::convert::Infallible;
        type Function = core::convert::Infallible;
        type Cast = core::convert::Infallible;
        type OperatorFamily = core::convert::Infallible;
        type Error = String;

        fn reference(
            &mut self,
            _expression: &Expr,
        ) -> Result<Option<Resolved<Self::Reference>>, Self::Error> {
            Ok(None)
        }

        fn callees(&mut self, _call: &Function) -> Result<Vec<Callee>, Self::Error> {
            Err("no callee table".to_string())
        }
    }

    fn volatile_callee() -> Callee {
        Callee {
            builtin: None,
            null_input: NullInput::Strict,
            null_result: NullResult::AnyInput,
            volatility: Volatility::Volatile,
            kind: CalleeKind::Normal,
            returns: Some(Type::Builtin(BuiltinType::DoublePrecision)),
            returns_set: false,
            error: false,
            inlinable: false,
            token: 0,
            body_folds: false,
        }
    }

    fn prune(evaluation: &Evaluation, outcomes: Outcomes) -> Evaluation {
        super::prune(evaluation, outcomes, &ColumnContext::new())
    }

    fn values_share(left: &Evaluation, right: &Evaluation) -> bool {
        super::values_share(left, right, &ColumnContext::new())
    }

    fn listed(ty: Type, values: &[PgValue]) -> Evaluation {
        Evaluation::new(ty, false, Raises::Never, Values::Listed(values.iter().cloned().collect()))
    }

    fn integers(values: &[i64]) -> Vec<PgValue> {
        values.iter().map(|value| PgValue::Integer(*value)).collect()
    }

    #[test]
    fn a_reference_subject_comes_from_the_context() {
        let int4 = Type::Builtin(BuiltinType::Integer);
        let mut context =
            ColumnContext::new().with_column("x", Evaluation::known(PgValue::Integer(1), int4));
        assert!(matches!(
            subject(&mut context, &parse("x")).expect("resolves"),
            Some(Subject::Reference(_))
        ));
        // a positional parameter is a reference only when the context names it
        assert!(is_reference(&parse("$1")));
        assert!(matches!(
            subject(&mut context, &parse("$1")).expect("resolves"),
            Some(Subject::Expression { .. })
        ));
        assert!(!is_reference(&parse("1 + 2")));
    }

    #[test]
    fn a_stable_expression_is_a_subject_holding_the_columns_it_reads() {
        let text = Type::Builtin(BuiltinType::Text);
        let mut context = ColumnContext::new().with_callee("upper", strict_callee(text.clone()));
        // a call of a stable function over constants reads no column
        assert!(matches!(
            subject(&mut context, &parse("upper('a') + 1")).expect("resolves"),
            Some(Subject::Expression { references, .. }) if references.is_empty()
        ));
        // the same shape reading a column holds the column it resolves to
        let mut context = context
            .with_column("x", Evaluation::known(PgValue::Text("a".to_string()), text.clone()));
        assert!(matches!(
            subject(&mut context, &parse("upper(x) || x")).expect("resolves"),
            Some(Subject::Expression { references, .. }) if references == ["x", "x"]
        ));
        // a name the context cannot resolve may read any column
        assert!(subject(&mut context, &parse("upper(y)")).expect("resolves").is_none());
        // a volatile callee changes between two evaluations of one statement
        let mut context = ColumnContext::new().with_callee("random", volatile_callee());
        assert!(subject(&mut context, &parse("random()")).expect("resolves").is_none());
        // an aggregate and a window are two values per row, not one
        let aggregate = Callee { kind: CalleeKind::Aggregate, ..volatile_callee() };
        let mut context = ColumnContext::new().with_callee("sum", aggregate);
        assert!(subject(&mut context, &parse("sum(1)")).expect("resolves").is_none());
        let mut context = ColumnContext::new().with_callee("upper", strict_callee(text));
        assert!(subject(&mut context, &parse("upper('a') OVER ()")).expect("resolves").is_none());
        // a callee the context cannot read is no subject
        let mut context = ColumnContext::new();
        assert!(subject(&mut context, &parse("nosuch('a')")).expect("resolves").is_none());
        // a subquery naming a column may read an outer one
        assert!(subject(&mut context, &parse("EXISTS (SELECT x)")).expect("resolves").is_none());
        let mut context = FailingCallees;
        // a reference the context cannot name is still no expression subject
        assert!(subject(&mut context, &parse("x")).expect("resolves").is_none());
        assert!(subject(&mut context, &parse("nosuch('a')")).is_err());
        // a failing lookup inside a subquery fails the walk too
        assert!(subject(&mut context, &parse("EXISTS (SELECT nosuch('a'))")).is_err());
    }

    #[test]
    fn every_constant_form_is_a_subject_and_others_are_not() {
        let text = Type::Builtin(BuiltinType::Text);
        let mut context = ColumnContext::new()
            .with_callee("upper", strict_callee(text.clone()))
            .with_callee("now", strict_callee(text));
        for sql in [
            "DATE '2026-01-01'",
            "CAST(upper('a') AS int)",
            "-1",
            "upper('a') IS NULL",
            "upper('a') IS NOT NULL",
            "upper('a') IS TRUE",
            "upper('a') IS NOT TRUE",
            "upper('a') IS FALSE",
            "upper('a') IS NOT FALSE",
            "upper('a') IS UNKNOWN",
            "upper('a') IS NOT UNKNOWN",
            "1 IS DISTINCT FROM 2",
            "1 IS NOT DISTINCT FROM 2",
            "2 BETWEEN 1 AND 3",
            "1 IN (1, 2)",
            "(1, 2)",
            "ARRAY[1, 2]",
            "CASE 1 WHEN 1 THEN 'a' ELSE 'b' END",
            "CASE WHEN true THEN 'a' END",
            "now()",
            "upper(arg => 'a')",
            "1 IN (SELECT 1)",
            "(SELECT upper('a'))",
            "1 = ANY (SELECT * FROM now() UNION SELECT 2)",
            "1 IN (SELECT * FROM (SELECT 1) AS d)",
        ] {
            assert!(
                matches!(subject(&mut context, &parse(sql)), Ok(Some(Subject::Expression { .. }))),
                "{sql}"
            );
        }
        // every refusal is a shape that may differ between rows or evaluations
        for sql in [
            "1 IN (SELECT 1 LIMIT 1)",
            "(SELECT * FROM t)",
            "EXISTS (TABLE t)",
            "EXISTS (SELECT * FROM now() WITH ORDINALITY)",
            "EXISTS (WITH d AS (INSERT INTO t VALUES (1) RETURNING 1) SELECT 1)",
            "upper('a') FILTER (WHERE true)",
            "upper(DISTINCT 'a')",
            "upper('a' ORDER BY 1)",
            "upper(*)",
            "upper(upper('a') + x)",
            "percentile_cont(0.5) WITHIN GROUP (ORDER BY 1)",
            "1 LIKE 2",
            "array(SELECT 1)",
        ] {
            assert!(matches!(subject(&mut context, &parse(sql)), Ok(None)), "{sql}");
        }
    }

    #[test]
    fn a_call_the_dialect_folds_by_name_is_a_subject_over_stable_arguments() {
        let text = Type::Builtin(BuiltinType::Text);
        let mut context = ColumnContext::new().with_callee("upper", strict_callee(text));
        for sql in [
            "NULLIF(upper('a'), '')",
            "COALESCE(upper('a'), 'b')",
            "GREATEST(1, 2)",
            "LEAST(1, 2)",
            "1 IN (SELECT coalesce(1, 2))",
        ] {
            assert!(
                matches!(subject(&mut context, &parse(sql)), Ok(Some(Subject::Expression { .. }))),
                "{sql}"
            );
        }
        // a quoted or qualified name names a routine the context must know,
        // and every argument must hold one value
        for sql in [
            "\"nullif\"(1, 2)",
            "pg_catalog.coalesce(1, 2)",
            "coalesce(nosuch('a'), 1)",
            "coalesce(1, 2) FILTER (WHERE true)",
        ] {
            assert!(matches!(subject(&mut context, &parse(sql)), Ok(None)), "{sql}");
        }
        // a dialect recognising no call by name asks the context for each
        let generic = super::subject(&GenericDialect, &mut context, &parse("coalesce(1, 2)"));
        assert!(matches!(generic, Ok(None)));
    }

    #[test]
    fn a_call_keeping_its_first_or_last_ranked_rows_is_no_subject() {
        let text = Type::Builtin(BuiltinType::Text);
        let mut context = ColumnContext::new().with_callee("upper", strict_callee(text));
        let mut generic = |sql: &str| {
            let expression = Parser::new(&GenericDialect)
                .try_with_sql(sql)
                .expect("SQL tokenizes")
                .parse_expr()
                .expect("expression parses");
            super::subject(&GenericDialect, &mut context, &expression)
        };
        assert!(matches!(generic("upper('a')"), Ok(Some(Subject::Expression { .. }))));
        assert!(matches!(generic("upper('a') KEEP (DENSE_RANK FIRST ORDER BY 1)"), Ok(None)));
    }

    #[test]
    fn unnest_strips_the_parentheses() {
        assert!(matches!(
            subject(
                &mut ColumnContext::new(),
                &parse("((1 + 2))")
            )
            .expect("resolves"),
            Some(Subject::Expression { expression, .. })
                if matches!(&unnest(&expression), Expr::BinaryOp { .. })
        ));
    }

    #[test]
    fn prune_keeps_only_the_admitted_values() {
        let boolean = Evaluation::new(
            Type::Builtin(BuiltinType::Boolean),
            true,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Boolean(false), PgValue::Boolean(true)])),
        );
        let pruned = prune(&boolean, Outcomes { truth: true, falsity: false, null: true });
        assert_eq!(pruned.values(), &Values::Listed(BTreeSet::from([PgValue::Boolean(true)])));
        assert!(pruned.may_be_null());
        let pruned = prune(&boolean, Outcomes { truth: false, falsity: true, null: false });
        assert_eq!(pruned.values(), &Values::Listed(BTreeSet::from([PgValue::Boolean(false)])));
        assert!(!pruned.may_be_null());
        // a non-boolean listed set keeps its members and only the null
        // possibility is restricted
        let int4 = Type::Builtin(BuiltinType::Integer);
        let numbers = Evaluation::new(
            int4,
            true,
            Raises::Never,
            Values::Listed(integers(&[1, 2]).into_iter().collect()),
        );
        let pruned = prune(&numbers, Outcomes::NULL);
        assert_eq!(pruned.values(), &Values::Listed(integers(&[1, 2]).into_iter().collect()));
        assert!(pruned.may_be_null());
        // an unlisted set keeps its exclusions
        let unlisted = Evaluation::new(
            Type::Builtin(BuiltinType::Numeric(None)),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let pruned = prune(&unlisted, Outcomes::NULL);
        assert!(matches!(pruned.values(), Values::Unlisted(_)));
        assert!(pruned.may_be_null());
    }

    #[test]
    fn the_three_valued_combinators_follow_postgres() {
        assert_eq!(and_outcomes(Outcomes::TRUE, Outcomes::NULL), Outcomes::NULL);
        assert_eq!(
            and_outcomes(Outcomes { truth: true, falsity: true, null: true }, Outcomes::NULL),
            Outcomes { truth: false, falsity: true, null: true }
        );
        assert_eq!(
            or_outcomes(Outcomes { truth: false, falsity: true, null: true }, Outcomes::TRUE),
            Outcomes::TRUE
        );
        assert_eq!(or_outcomes(Outcomes::FALSE, Outcomes::NULL), Outcomes::NULL);
        assert_eq!(or_outcomes(Outcomes::NULL, Outcomes::NULL), Outcomes::NULL);
        assert_eq!(not_outcomes(Outcomes::NULL), Outcomes::NULL);
        assert_eq!(not_outcomes(Outcomes::TRUE), Outcomes::FALSE);
        assert_eq!(
            not_outcomes(Outcomes { truth: false, falsity: true, null: true }),
            Outcomes { truth: true, falsity: false, null: true }
        );
    }

    #[test]
    fn intervals_disjoint_checks_the_meet() {
        let a = Interval {
            low: Bound::Included(PgNumeric::from(1)),
            high: Bound::Included(PgNumeric::from(3)),
        };
        let b = Interval {
            low: Bound::Included(PgNumeric::from(4)),
            high: Bound::Included(PgNumeric::from(5)),
        };
        assert!(intervals_disjoint(&a, &b));
        assert!(!intervals_disjoint(
            &a,
            &Interval { low: Bound::Included(PgNumeric::from(3)), high: Bound::Unbounded }
        ));
        assert!(!intervals_disjoint(&a, &a));
        // an excluded bound inside the other interval still meets it
        let b = Interval {
            low: Bound::Included(PgNumeric::from(0)),
            high: Bound::Included(PgNumeric::from(2)),
        };
        let c = Interval {
            low: Bound::Excluded(PgNumeric::from(1)),
            high: Bound::Excluded(PgNumeric::from(3)),
        };
        assert!(!intervals_disjoint(&b, &c));
        assert_eq!(b.meet(&c).low, Bound::Excluded(PgNumeric::from(1)));
        assert_eq!(b.meet(&c).high, Bound::Included(PgNumeric::from(2)));
    }

    #[test]
    fn number_bounds_reads_the_extremes() {
        let bounds = number_bounds(&Values::Listed(integers(&[2, 5]).into_iter().collect()));
        assert_eq!(bounds.low, Bound::Included(PgNumeric::from(2)));
        assert_eq!(bounds.high, Bound::Included(PgNumeric::from(5)));
        // a listed set without a numeric member admits no bound
        let text = Values::Listed(BTreeSet::from([PgValue::Text("a".to_string())]));
        let bounds = number_bounds(&text);
        assert_eq!(bounds.low, Bound::Unbounded);
        assert_eq!(bounds.high, Bound::Unbounded);
        // an unlisted set passes its interval through
        let interval =
            Interval { low: Bound::Excluded(PgNumeric::from(1)), high: Bound::Unbounded };
        let unlisted = Values::Unlisted(Unlisted { numbers: interval.clone(), ..Unlisted::any() });
        assert_eq!(number_bounds(&unlisted), interval);
    }

    #[test]
    fn values_share_matches_the_common_value() {
        let int4 = Type::Builtin(BuiltinType::Integer);
        assert!(values_share(
            &listed(int4.clone(), &integers(&[1, 2])),
            &listed(int4.clone(), &integers(&[2, 3]))
        ));
        assert!(!values_share(
            &listed(int4.clone(), &integers(&[1, 2])),
            &listed(int4.clone(), &integers(&[3, 4]))
        ));
        let empty = listed(int4.clone(), &[]);
        assert!(!values_share(&empty, &listed(int4.clone(), &integers(&[1]))));
        // a listed value is admitted by an unlisted set only inside its
        // interval, not at an excluded bound
        let interval = |low: i64, high: i64| {
            Interval {
                low: Bound::Included(PgNumeric::from(low)),
                high: Bound::Included(PgNumeric::from(high)),
            }
        };
        let unlisted = Evaluation::new(
            Type::Builtin(BuiltinType::Numeric(None)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted { numbers: interval(2, 3), ..Unlisted::any() }),
        );
        assert!(values_share(&listed(int4.clone(), &integers(&[1, 2])), &unlisted));
        let excluded = Evaluation::new(
            Type::Builtin(BuiltinType::Numeric(None)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                numbers: Interval {
                    low: Bound::Excluded(PgNumeric::from(2)),
                    high: Bound::Unbounded,
                },
                ..Unlisted::any()
            }),
        );
        assert!(!values_share(&listed(int4, &integers(&[1, 2])), &excluded));
        // two unlisted number sets share a value when their intervals meet
        let number = |low: i64, high: i64| {
            Evaluation::new(
                Type::Builtin(BuiltinType::Numeric(None)),
                false,
                Raises::Never,
                Values::Unlisted(Unlisted { numbers: interval(low, high), ..Unlisted::any() }),
            )
        };
        assert!(values_share(&number(1, 3), &number(3, 5)));
        assert!(!values_share(&number(1, 2), &number(3, 5)));
        // two unlisted text sets share a value when both may hold some text
        let text = Type::Builtin(BuiltinType::Text);
        let text_set =
            Evaluation::new(text.clone(), false, Raises::Never, Values::Unlisted(Unlisted::any()));
        let empty_text = Evaluation::new(
            text,
            false,
            Raises::Never,
            Values::Unlisted(Unlisted {
                length: Interval { low: Bound::Included(5), high: Bound::Included(3) },
                ..Unlisted::any()
            }),
        );
        assert!(values_share(&text_set, &text_set));
        assert!(!values_share(&text_set, &empty_text));
        // two unlisted date sets share a value when neither is empty
        let date = Evaluation::new(
            Type::Builtin(BuiltinType::Date),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        assert!(values_share(&date, &date));
        let empty_date = Evaluation::impossible(Type::Builtin(BuiltinType::Date));
        assert!(!values_share(&date, &empty_date));
    }

    fn call(sql: &str) -> Function {
        let Expr::Function(function) = parse(sql) else { panic!("expected a call") };
        function
    }

    /// Only an unqualified, unquoted name is the keyword construct.
    #[test]
    fn simple_name_reads_one_unquoted_segment() {
        assert_eq!(super::simple_name(&call("NULLIF(1, 1)").name).as_deref(), Some("nullif"));
        assert_eq!(super::simple_name(&call("rv.nullif(1, 1)").name), None);
        assert_eq!(super::simple_name(&call("\"nullif\"(1, 1)").name), None);
    }

    /// A named argument of either spelling reads its expression.
    #[test]
    fn call_arguments_read_every_named_spelling() {
        let arguments = super::call_arguments(&call("f(1, a => 2, *)"));
        assert_eq!(arguments.len(), 3);
        assert!(arguments[0].is_some() && arguments[1].is_some() && arguments[2].is_none());
    }

    /// A listed set holding no text bounds no length.
    #[test]
    fn a_set_without_text_bounds_no_length() {
        let numbers = Values::Listed(BTreeSet::from([PgValue::Integer(1)]));
        assert_eq!(super::length_bounds(&numbers), Interval::unbounded());
    }

    /// A literal reads through the `boolean` input and another type stays open.
    #[test]
    fn as_condition_reads_the_literals() {
        use crate::{domain::Evaluation, scalar::Type};
        let literal = |text: &str| {
            Evaluation::known(PgValue::Text(text.into()), Type::Builtin(BuiltinType::Unknown))
        };
        let truth = super::as_condition(literal("t"), &ColumnContext::new());
        assert!(truth.may_be_true() && !truth.may_be_false() && !truth.may_raise());
        assert!(super::as_condition(literal("a"), &ColumnContext::new()).always_raises());
        let any = Values::Unlisted(Unlisted::any());
        let unlisted =
            Evaluation::new(Type::Builtin(BuiltinType::Unknown), false, Raises::Never, any);
        assert!(super::as_condition(unlisted, &ColumnContext::new()).may_raise());
        let impossible = Evaluation::impossible(Type::Builtin(BuiltinType::Integer));
        assert!(super::as_condition(impossible, &ColumnContext::new()).is_impossible());
    }
}

#[cfg(test)]
mod catalog_tests {
    use core::convert::Infallible;

    use sqlparser::{dialect::PostgreSqlDialect, parser::Parser};

    use super::*;
    use crate::{CallResolution, Coercion};

    struct Catalog(bool);

    impl Context for Catalog {
        type Reference = String;
        type Type = u32;
        type Operator = u32;
        type Function = u32;
        type Cast = u32;
        type OperatorFamily = u32;
        type Error = Infallible;

        fn has_catalog(&self) -> bool {
            self.0
        }

        fn reference(
            &mut self,
            expression: &Expr,
        ) -> Result<Option<Resolved<String, u32>>, Infallible> {
            Ok(if let Expr::Identifier(identifier) = expression {
                Some(Resolved {
                    reference: identifier.value.clone(),
                    evaluation: Evaluation::unknown(Type::Builtin(BuiltinType::Integer)),
                })
            } else {
                None
            })
        }

        fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Infallible> {
            Ok(Vec::new())
        }

        fn call_resolution(
            &mut self,
            _: &Expr,
        ) -> Result<Option<CallResolution<u32, u32, u32>>, Infallible> {
            Ok(Some(CallResolution::Coercion(Coercion {
                target: Type::Builtin(BuiltinType::Integer),
                steps: Vec::new(),
            })))
        }
    }

    #[test]
    fn immutable_catalog_call_tracks_references_and_constant_arguments() {
        let dialect = PostgreSqlDialect {};
        let parse =
            |source| Parser::new(&dialect).try_with_sql(source).unwrap().parse_expr().unwrap();
        let expression = parse("catalog_cast(column_name)");
        assert_eq!(
            subject(&dialect, &mut Catalog(true), &expression).unwrap(),
            Some(Subject::Expression {
                expression: expression.clone(),
                references: vec!["column_name".to_owned()],
            }),
        );
        assert!(
            subject(&dialect, &mut Catalog(true), &parse("other.column_name")).unwrap().is_none()
        );
        assert!(
            !fixed(&mut Catalog(true), &expression, Volatility::Immutable, |_, _| Ok(false))
                .unwrap()
        );
        assert!(
            fixed(&mut Catalog(true), &parse("catalog_cast(7)"), Volatility::Immutable, |_, _| {
                Ok(false)
            })
            .unwrap()
        );
        assert!(
            !fixed(
                &mut Catalog(false),
                &parse("catalog_cast(7)"),
                Volatility::Immutable,
                |_, _| Ok(false)
            )
            .unwrap()
        );
    }
}
