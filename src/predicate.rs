//! Structural predicate implication over resolved, repeatable expressions.

use alloc::{
    borrow::Cow,
    boxed::Box,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::{convert::Infallible, iter, mem, ops::ControlFlow, ptr, slice};

use sql_values::postgres::PgValue;
use sqlparser::{
    ast::{
        AccessExpr, BinaryOperator, CastKind, DataType, Distinct, Expr, Function, FunctionArg,
        FunctionArgExpr, FunctionArgumentList, FunctionArguments, GroupByExpr, Ident, InTarget,
        JoinConstraint, JoinOperator, LikeKind, LimitClause, ObjectName, ObjectNamePart, Query,
        Select, SelectFlavor, SelectItem, SetExpr, TableAlias, TableFactor, UnaryOperator, Value,
        Visitor, VisitorMut, WildcardAdditionalOptions,
    },
    dialect::{Dialect, PostgreSqlDialect},
};
use sqlparser_walk::{Walk, WalkMut, walk, walk_expressions, walk_expressions_mut, walk_mut};

use crate::{
    Context, Evaluation, Unresolved, bare_literals, call_arguments,
    forward::evaluate,
    guarantees::Guarantees,
    minimal_parentheses, stored_forms, stored_predicates,
    support::row_call_arguments,
    syntax::{ArgumentNames, unnest},
};

/// What a name a filter writes like a column's stands for.
pub enum Term {
    /// The column of this stored name.
    Column(String),
    /// The input parameter at this position, counted from zero, of the
    /// function whose body holds the filter.
    Parameter(usize),
}

/// The values an input parameter of an enum or boolean type may hold.
pub struct ParameterValues {
    /// Each label of the enum as a string literal, or `true` and `false`.
    pub literals: Vec<Expr>,
    /// Whether the parameter may also be `NULL`, as in a function that runs
    /// on `NULL` input.
    pub null: bool,
}

/// One value of the row a policy condition tests against a set.
pub enum Operand<'e, T> {
    /// The condition columns this column names.
    Tested(T),
    /// A value that reads no column, met as written.
    Value(&'e Expr),
}

/// The row a condition tests against a set, value by value, and the
/// expression yielding the members of the set.
type TestedSet<'e, T> = (Vec<Operand<'e, T>>, Cow<'e, Expr>);

/// How the columns a policy condition tests map onto those a filter tests.
pub trait Columns {
    /// The condition columns a set membership tests.
    type Tested;
    /// A lookup failure.
    type Error;

    /// Whether every value the set expression `narrower` yields, `NULL`
    /// included, is one `wider` yields.
    ///
    /// # Errors
    ///
    /// Returns the lookup error reading what either expression yields raised.
    fn is_set_within(&self, narrower: &Expr, wider: &Expr) -> Result<bool, Self::Error>;

    /// The condition columns `column` names, when it names one the filter can
    /// test.
    fn tested(&self, column: &Expr) -> Option<Self::Tested>;

    /// Whether the filter column `column` is one of `tested`.
    fn tests(&self, column: &Expr, tested: &Self::Tested) -> bool;

    /// The name the filter gives the condition column stored as `column`,
    /// by default its stored name.
    fn rename(&self, column: Cow<'_, str>) -> Option<String> {
        Some(column.into_owned())
    }

    /// The stored table `name` names in a subquery of a condition, `None`
    /// for any other relation, whose columns are unknown.
    fn relation(&self, name: &ObjectName) -> Option<StoredRelation> {
        let _ = name;
        None
    }

    /// The value a policy's `call` returns, written so that it reads alike
    /// wherever it stands, `None` for a call kept as written.
    fn inlined(&self, call: &Function) -> Option<Expr> {
        let _ = call;
        None
    }

    /// Whether `clause` alone meets every condition.
    ///
    /// # Errors
    ///
    /// Returns the lookup error reading what the clause leaves raised.
    fn settles(&self, clause: &Expr) -> Result<bool, Self::Error> {
        let _ = clause;
        Ok(false)
    }

    /// The values the input parameter at `ordinal` may hold, `None` for one
    /// whose type is neither an enum nor a boolean.
    fn parameter_values(&self, ordinal: usize) -> Option<&ParameterValues> {
        let _ = ordinal;
        None
    }

    /// Whether `data_type` names an enum type, which PostgreSQL compares
    /// only with values of that same enum.
    fn is_enum(&self, data_type: &DataType) -> bool {
        let _ = data_type;
        false
    }

    /// Whether every function `call` may reach returns `NULL` when its
    /// positional argument at `index`, counted from zero, is `NULL`.
    fn returns_null_on_null_argument(&self, call: &Function, index: usize) -> bool {
        let _ = (call, index);
        false
    }

    /// The catalog resolving the calls and columns a condition or a clause
    /// names, `None` when none resolves. [`clause_implies`] asks its
    /// [`Context::call_resolution`] whether a call runs the same function on
    /// the same value with a string literal argument written without its
    /// cast, and its [`Context::reference`] for the type of the column a
    /// literal or an array is compared with, inside a subquery through
    /// [`Context::enter_select`]. Both name the columns of the tested row and
    /// of a subquery's relations as [`renamed`] does, or in a set expression
    /// as written. A call or a column that does not resolve keeps the casts
    /// beside it.
    fn call_context(&self) -> Option<impl Context<Error = Infallible>> {
        None::<Unresolved>
    }

    /// Whether every row meeting each condition `beside` gives meets
    /// `condition`, by what the constraints of the row's table hold of its
    /// columns, both naming those columns as [`renamed`] does.
    ///
    /// # Errors
    ///
    /// Returns the lookup error reading the table's constraints raised.
    fn constrained(
        &self,
        condition: &Expr,
        beside: impl FnOnce() -> Vec<Expr>,
    ) -> Result<bool, Self::Error> {
        let _ = (condition, beside);
        Ok(false)
    }

    /// Whether `clause` draws the row it tests from rows that each meet
    /// `condition`, when the row also meets every one of `context`.
    ///
    /// # Errors
    ///
    /// Returns the lookup error reading the rows' source raised.
    fn draws_implied(
        &self,
        clause: &Expr,
        condition: &Condition<'_, Self::Tested>,
        context: &[&Expr],
    ) -> Result<bool, Self::Error> {
        let _ = (clause, condition, context);
        Ok(false)
    }
}

/// A policy condition as a filter would state it.
pub struct Condition<'e, T> {
    /// The condition as the policy writes it.
    pub original: &'e Expr,
    /// The condition with each column it tests named as the filter names it,
    /// when the filter names every one.
    renamed: Option<Expr>,
    /// `renamed` with every setting read without `missing_ok` read with it,
    /// when it reads one and the condition is never true while that setting
    /// is unset and so `NULL` with `missing_ok`. Where the setting is unset
    /// the condition read without `missing_ok` raises an error, and a filter
    /// implying this form admits no row.
    relaxed: Option<Expr>,
    /// The row the condition tests against a set, value by value, and the
    /// expression yielding the members of the set.
    pub membership: Option<TestedSet<'e, T>>,
    /// The row the condition keeps out of a set, as [`exclusion`] reads it.
    exclusion: Option<TestedSet<'e, T>>,
    /// The conjuncts of an `AND`, each implied for the whole.
    pub parts: Vec<Self>,
    /// The arms of an `OR`, one implied for the whole.
    arms: Vec<Self>,
}

impl<'e, T> Condition<'e, T> {
    /// `condition` as a filter naming columns as `columns` does would state
    /// it, split into its conjuncts and arms.
    pub fn new<C: Columns<Tested = T>>(columns: &C, condition: &'e Expr) -> Self {
        let condition = unnest(condition);
        let split = |operands: Vec<&'e Expr>| {
            if operands.len() > 1 {
                operands.into_iter().map(|operand| Self::new(columns, operand)).collect()
            } else {
                Vec::new()
            }
        };
        let tested = |(row, members): (&'e [Expr], Cow<'e, Expr>)| {
            let operands = row
                .iter()
                .map(|operand| {
                    if is_column(operand) {
                        columns.tested(operand).map(Operand::Tested)
                    } else {
                        Some(Operand::Value(operand))
                    }
                })
                .collect::<Option<Vec<_>>>()?;
            Some((operands, members))
        };
        let renamed = stated(columns, condition);
        Self {
            original: condition,
            relaxed: renamed.as_ref().and_then(missing_ok).filter(|_| rejects_unset(condition)),
            renamed,
            membership: membership(condition).and_then(tested),
            exclusion: exclusion(condition).and_then(tested),
            parts: split(conjuncts(condition)),
            arms: split(disjuncts(condition)),
        }
    }
}

/// `condition` with each column it tests named as a filter naming columns
/// as `columns` does names it, each call `columns` inlines written as its
/// value, each enum label written bare where the other operand fixes its
/// type and each spelling PostgreSQL stores as another written one way, or
/// `None` when the filter names some column it tests by no name.
pub fn stated<C: Columns>(columns: &C, condition: &Expr) -> Option<Expr> {
    renamed(
        condition,
        |column| stored_name(column).and_then(|name| columns.rename(name)).map(Term::Column),
        |name| columns.relation(name),
        |_| None,
        |call| columns.inlined(call),
    )
    .map(|renamed| one_spelling(columns, renamed))
}

/// Whether every row `clause` admits meets `condition`, when the row also
/// meets every one of `context`. That holds when the clause settles it,
/// states it, finds rows only where the condition's subquery finds one,
/// tests the same row against a set within the condition's, keeps the same
/// row out of a set the condition's lies within, or draws its row from rows
/// meeting it, when it implies the condition in every arm or
/// for every value it lists or in one of its conjuncts, or when it implies
/// each conjunct, one arm or the equality with one value `condition` lists.
/// A list is written `x IN (v, ...)` or `x = ANY (ARRAY[v, ...])`.
///
/// Both read alike as written and as PostgreSQL stores them, a range as its
/// two comparisons, `NOT LIKE` as `!~~` and a literal with the cast
/// PostgreSQL gives it where [`Columns::call_context`] resolves the call or
/// the operand it stands beside.
///
/// # Errors
///
/// Returns the lookup error [`Columns::settles`], [`Columns::constrained`],
/// [`Columns::draws_implied`] or [`Columns::is_set_within`] raised.
pub fn clause_implies<C: Columns>(
    columns: &C,
    clause: &Expr,
    condition: &Condition<'_, C::Tested>,
    context: &[&Expr],
) -> Result<bool, C::Error> {
    let clause = unnest(clause);
    if columns.settles(clause)? {
        return Ok(true);
    }
    let set_within = |narrower: &Expr, wider: &Expr| columns.is_set_within(narrower, wider);
    if let Some(stated) = &condition.renamed
        && let Some(written) = as_written(columns, clause)
        && (states(&written, stated, condition.relaxed.as_ref())
            || finds_within(&set_within, &written, stated)?)
    {
        return Ok(true);
    }
    if let Some(stated) = &condition.renamed
        && references_column(stated)
        && columns.constrained(stated, || row_conditions(columns, clause, context))?
    {
        return Ok(true);
    }
    if let Some((operands, wider)) = &condition.membership
        && let Some((row, members)) = membership(clause)
        && row.len() == operands.len()
        && row_meets(columns, row, operands, context)
        && is_within(columns, &bare_set(columns, &members), &bare_set(columns, wider))?
    {
        return Ok(true);
    }
    if let Some((operands, narrower)) = &condition.exclusion
        && let Some((row, excluded)) = exclusion(clause)
        && row.len() == operands.len()
        && row_meets(columns, row, operands, context)
        && columns.is_set_within(&bare_set(columns, narrower), &bare_set(columns, &excluded))?
    {
        return Ok(true);
    }
    if columns.draws_implied(clause, condition, context)? {
        return Ok(true);
    }
    let arms = disjuncts(clause);
    if arms.len() > 1 && every(&arms, |arm| clause_implies(columns, arm, condition, context))? {
        return Ok(true);
    }
    if let Some((operand, values)) = listed(clause)
        && every(&equalities(operand, values), |arm| {
            clause_implies(columns, arm, condition, context)
        })?
    {
        return Ok(true);
    }
    if let Some(comparisons) = comparisons(clause)
        && clause_implies(columns, &comparisons, condition, context)?
    {
        return Ok(true);
    }
    if let Some(comparisons) = comparisons(condition.original)
        && clause_implies(columns, clause, &Condition::new(columns, &comparisons), context)?
    {
        return Ok(true);
    }
    if !condition.parts.is_empty()
        && every(&condition.parts, |part| clause_implies(columns, clause, part, context))?
    {
        return Ok(true);
    }
    let parts = conjuncts(clause);
    if parts.len() > 1 {
        for (index, part) in parts.iter().enumerate() {
            let mut beside = context.to_vec();
            beside.extend(
                parts
                    .iter()
                    .enumerate()
                    .filter(|(other, _)| *other != index)
                    .flat_map(|(_, other)| conjuncts(other)),
            );
            if clause_implies(columns, part, condition, &beside)? {
                return Ok(true);
            }
        }
    }
    for arm in &condition.arms {
        if clause_implies(columns, clause, arm, context)? {
            return Ok(true);
        }
    }
    if let Some((operand, values)) = listed(condition.original) {
        for equality in equalities(operand, values) {
            if clause_implies(columns, clause, &Condition::new(columns, &equality), context)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// `clause` with each column of the tested row named by its stored name,
/// each enum label written bare where the other operand fixes its type and
/// each spelling PostgreSQL stores as another written one way, as
/// [`clause_implies`] compares it with a stated condition.
fn as_written<C: Columns>(columns: &C, clause: &Expr) -> Option<Expr> {
    renamed(
        clause,
        |column| stored_name(column).map(|name| Term::Column(name.into_owned())),
        |name| columns.relation(name),
        |_| None,
        |_| None,
    )
    .map(|written| one_spelling(columns, written))
}

/// `expression`, written by [`renamed`], with each spelling PostgreSQL stores
/// as another written one way, its parentheses aside.
///
/// Beside what [`bare_literals`] and [`stored_forms()`] write, `x ~~ p` and the
/// other operators [`pattern_match`] reads are written as their keyword,
/// `NOT (x IN ...)` as `x NOT IN ...`, and a subquery's output column loses
/// its alias.
fn one_spelling<C: Columns>(columns: &C, expression: Expr) -> Expr {
    let mut expression = bare_arguments(columns, expression);
    expression = if stores_type(&expression)
        && let Some(mut context) = columns.call_context()
    {
        let Ok(bare) = bare_literals(expression, None, &mut context);
        bare
    } else {
        stored_forms(expression)
    };
    expression = untyped_labels(expression, columns);
    let _ = walk_expressions_mut(&mut expression, |node| {
        match node {
            Expr::BinaryOp { .. } => spell_pattern(node),
            Expr::UnaryOp { op: UnaryOperator::Not, expr } => {
                let mut operand = expr.as_mut();
                while let Expr::Nested(inner) = operand {
                    operand = inner;
                }
                if let Expr::In { negated: negated @ false, .. } = operand {
                    *negated = true;
                    *node = mem::replace(operand, Expr::Value(Value::Null.into()));
                }
            }
            _ => {}
        }
        if let Expr::Subquery(query)
        | Expr::Exists { subquery: query, .. }
        | Expr::In { target: InTarget::Subquery(query), .. }
        | Expr::Function(Function { args: FunctionArguments::Subquery(query), .. }) = node
        {
            unalias(query);
        }
        ControlFlow::<Infallible>::Continue(())
    });
    expression
}

/// Whether `expression` holds a cast of a literal or of a cast, or a
/// quantified array, which [`bare_literals`] reads by the types beside it.
fn stores_type(expression: &Expr) -> bool {
    walk_expressions(expression, |node| {
        let typed = match node {
            Expr::Cast { expr, .. } => {
                matches!(unnest(expr), Expr::Value(_) | Expr::UnaryOp { .. } | Expr::Cast { .. })
            }
            Expr::AnyOp { .. } | Expr::AllOp { .. } => true,
            _ => false,
        };
        if typed { ControlFlow::Break(()) } else { ControlFlow::Continue(()) }
    })
    .is_break()
}

/// Writes the pattern match `node` states through an operator as its keyword.
fn spell_pattern(node: &mut Expr) {
    let Some(PatternMatch { matching, negated, escape, .. }) = pattern_match(node) else { return };
    let called = escape.is_some() || matching == Matching::SimilarTo;
    let Expr::BinaryOp { left, right, .. } = node else { return };
    let take =
        |operand: &mut Expr| Box::new(mem::replace(operand, Expr::Value(Value::Null.into())));
    let mut operand = right.as_mut();
    while called && let Expr::Nested(inner) = operand {
        operand = inner;
    }
    let (pattern, escape_char) = match operand {
        Expr::Function(Function { args: FunctionArguments::List(list), .. }) if called => {
            let mut passed = list.args.iter_mut().filter_map(|argument| {
                match argument {
                    FunctionArg::Unnamed(FunctionArgExpr::Expr(value)) => Some(take(value)),
                    _ => None,
                }
            });
            let Some(pattern) = passed.next() else { return };
            (pattern, passed.next())
        }
        operand => (take(operand), None),
    };
    let expr = take(left);
    *node = match matching {
        Matching::Like => {
            Expr::Like { negated, any: false, kind: LikeKind::Like, expr, pattern, escape_char }
        }
        Matching::ILike => Expr::ILike { negated, any: false, expr, pattern, escape_char },
        Matching::SimilarTo => Expr::SimilarTo { negated, expr, pattern, escape_char },
    };
}

/// Drops the alias of each output column of `query`, a subquery of an
/// expression, where no clause of it can name one.
fn unalias(query: &mut Query) {
    if query.order_by.is_some() {
        return;
    }
    if let SetExpr::Select(select) = query.body.as_mut()
        && matches!(&select.group_by, GroupByExpr::Expressions(keys, _) if keys.is_empty())
        && !matches!(select.distinct, Some(Distinct::On(_)))
    {
        for item in &mut select.projection {
            if let SelectItem::ExprWithAlias { expr, .. } = item {
                let expr = mem::replace(expr, Expr::Value(Value::Null.into()));
                *item = SelectItem::UnnamedExpr(expr);
            }
        }
    }
}

/// Whether `written` reads as `stated`, or, with `missing_ok` passed to every
/// setting, as `relaxed` when the condition has that form.
fn states(written: &Expr, stated: &Expr, relaxed: Option<&Expr>) -> bool {
    if reads_alike(written, stated) {
        return true;
    }
    let passed = missing_ok(written);
    (passed.is_some() || relaxed.is_some())
        && reads_alike(passed.as_ref().unwrap_or(written), relaxed.unwrap_or(stated))
}

/// Whether `left` and `right` are one expression, once each loses the
/// parentheses PostgreSQL's grammar reads it alike without.
fn reads_alike(left: &Expr, right: &Expr) -> bool {
    left == right
        || (is_parenthesised(left) || is_parenthesised(right))
            && unparenthesised(left) == unparenthesised(right)
            && minimal_parentheses(left.clone()) == minimal_parentheses(right.clone())
}

/// Whether `expression` holds a pair of parentheses.
fn is_parenthesised(expression: &Expr) -> bool {
    walk_expressions(expression, |node| {
        if matches!(node, Expr::Nested(_)) {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_break()
}

/// `expression` with no parentheses at all, which two expressions
/// [`minimal_parentheses`] writes alike share.
fn unparenthesised(expression: &Expr) -> Expr {
    let mut bare = expression.clone();
    let _ = walk_expressions_mut(&mut bare, |node| {
        while let Expr::Nested(inner) = node {
            *node = mem::replace(inner.as_mut(), Expr::Value(Value::Null.into()));
        }
        ControlFlow::<Infallible>::Continue(())
    });
    bare
}

/// The comparisons PostgreSQL stores `expression` as, when it is a range or a
/// list it stores so.
fn comparisons(expression: &Expr) -> Option<Expr> {
    let expression = unnest(expression);
    if !matches!(expression, Expr::Between { .. } | Expr::In { target: InTarget::List(_), .. }) {
        return None;
    }
    let mut compared = expression.clone();
    stored_predicates::compare(&mut compared);
    (compared != *expression).then_some(compared)
}

/// `expression` with the cast of each string literal argument dropped where
/// [`call_arguments::bare`] drops it under [`Columns::call_context`].
fn bare_arguments<C: Columns>(columns: &C, mut expression: Expr) -> Expr {
    if casts_literal(&expression)
        && let Some(mut context) = columns.call_context()
    {
        let _ = walk_expressions_mut(&mut expression, |node| {
            let Ok(()) = call_arguments::bare(node, &mut context);
            ControlFlow::<Infallible>::Continue(())
        });
    }
    expression
}

/// The set expression `set` as [`bare_arguments`] writes it.
fn bare_set<'e, C: Columns>(columns: &C, set: &'e Expr) -> Cow<'e, Expr> {
    if casts_literal(set) {
        Cow::Owned(bare_arguments(columns, set.clone()))
    } else {
        Cow::Borrowed(set)
    }
}

/// Whether `expression` casts a string literal anywhere.
fn casts_literal(expression: &Expr) -> bool {
    walk_expressions(expression, |node| {
        if let Expr::Cast { expr, .. } = node
            && let Expr::Value(value) = unnest(expr)
            && string_value(&value.value).is_some()
        {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_break()
}

/// The conjuncts of `clause` and `context`, each naming the tested row's
/// columns as [`renamed`] names them.
fn row_conditions<C: Columns>(columns: &C, clause: &Expr, context: &[&Expr]) -> Vec<Expr> {
    iter::once(clause)
        .chain(context.iter().copied())
        .flat_map(conjuncts)
        .filter_map(|conjunct| {
            renamed(
                conjunct,
                |column| stored_name(column).map(|name| Term::Column(name.into_owned())),
                |name| columns.relation(name),
                |_| None,
                |_| None,
            )
        })
        .collect()
}

/// Whether casting `label` to `data_type` writes a string literal as a
/// label of an enum type.
fn is_enum_label<C: Columns>(columns: &C, label: &Expr, data_type: &DataType) -> bool {
    matches!(label, Expr::Value(value) if string_value(&value.value).is_some())
        && columns.is_enum(data_type)
}

/// `expression` with each string literal cast to an enum type and compared
/// with a column or parameter, listed beside one, or tested in a row against a
/// subquery, written as the bare literal. The comparison resolves only where
/// the other operand, or the column of the subquery, is of that enum, whose
/// type the bare literal then takes, so both spellings compare alike.
fn untyped_labels<C: Columns>(mut expression: Expr, columns: &C) -> Expr {
    let untyped = |operand: &mut Expr| {
        let mut cast = &mut *operand;
        while let Expr::Nested(inner) = cast {
            cast = inner;
        }
        if let Expr::Cast { expr, data_type, format: None, .. } = cast
            && is_enum_label(columns, expr, data_type)
        {
            let label = mem::replace(expr.as_mut(), Expr::Value(Value::Null.into()));
            *operand = label;
        }
    };
    let _ = walk_expressions_mut(&mut expression, |node| {
        match node {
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
            } => {
                if is_column_reference(unnest(left)) {
                    untyped(right);
                }
                if is_column_reference(unnest(right)) {
                    untyped(left);
                }
            }
            Expr::In { expr, target: InTarget::Subquery(_), .. } => {
                if let Expr::Tuple(values) = expr.as_mut() {
                    for value in values {
                        untyped(value);
                    }
                }
            }
            Expr::In { expr, target: InTarget::List(values), .. }
                if is_column_reference(unnest(expr)) =>
            {
                for value in values {
                    untyped(value);
                }
            }
            _ => {}
        }
        ControlFlow::<Infallible>::Continue(())
    });
    expression
}

/// The operand `expression` tests and the values it lists, when it is
/// `x IN (v, ...)` or `x = ANY (ARRAY[v, ...])`, the array read through
/// [`through_kept_casts`], either of which holds, fails or is `NULL` where
/// the `OR` of `x = v` over the values does.
#[must_use]
pub fn listed(expression: &Expr) -> Option<(&Expr, &[Expr])> {
    match expression {
        Expr::In { expr, target: InTarget::List(values), negated: false, .. } => {
            Some((expr, values))
        }
        Expr::AnyOp { left, compare_op: BinaryOperator::Eq, right, .. } => {
            Some((left, array_elements(right)?))
        }
        _ => None,
    }
}

/// The operand `expression` tests and the values it lists, when it is
/// `x NOT IN (v, ...)` or `x <> ALL (ARRAY[v, ...])`, the array read through
/// [`through_kept_casts`], either of which holds, fails or is `NULL` where
/// the `AND` of `x <> v` over the values does.
#[must_use]
pub fn unlisted(expression: &Expr) -> Option<(&Expr, &[Expr])> {
    match expression {
        Expr::In { expr, target: InTarget::List(values), negated: true, .. } => {
            Some((expr, values))
        }
        Expr::AllOp { left, compare_op: BinaryOperator::NotEq, right, .. } => {
            Some((left, array_elements(right)?))
        }
        _ => None,
    }
}

/// The elements of `array` read through [`through_kept_casts`], when it is
/// written `ARRAY[...]`.
fn array_elements(array: &Expr) -> Option<&[Expr]> {
    match through_kept_casts(array) {
        Expr::Array(array) => Some(&array.elem),
        _ => None,
    }
}

/// The language a pattern match reads its pattern in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Matching {
    /// `LIKE`, which PostgreSQL stores as `~~`.
    Like,
    /// `ILIKE`, which PostgreSQL stores as `~~*`.
    ILike,
    /// `SIMILAR TO`, which PostgreSQL stores as `~` over `similar_to_escape`.
    SimilarTo,
}

/// The matching `operator` reads its pattern in and whether it is negated,
/// when it is `~~`, `~~*`, `!~~` or `!~~*`, the operators PostgreSQL stores
/// `LIKE`, `ILIKE`, `NOT LIKE` and `NOT ILIKE` as.
#[must_use]
pub fn like_operator(operator: &BinaryOperator) -> Option<(Matching, bool)> {
    Some(match operator {
        BinaryOperator::PGLikeMatch => (Matching::Like, false),
        BinaryOperator::PGILikeMatch => (Matching::ILike, false),
        BinaryOperator::PGNotLikeMatch => (Matching::Like, true),
        BinaryOperator::PGNotILikeMatch => (Matching::ILike, true),
        _ => return None,
    })
}

/// A pattern match read as its written form.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct PatternMatch<'e> {
    /// The text matched.
    pub subject: &'e Expr,
    /// The language of the pattern.
    pub matching: Matching,
    /// Whether the match is written with `NOT`.
    pub negated: bool,
    /// The pattern.
    pub pattern: &'e Expr,
    /// The escape character, `None` for the default backslash.
    pub escape: Option<&'e Expr>,
}

/// The pattern match `expression` is, when it is `x [NOT] LIKE p`,
/// `x [NOT] ILIKE p` or `x [NOT] SIMILAR TO p`, each with or without
/// `ESCAPE e`, or one of the forms PostgreSQL prints them as. Those are
/// `x ~~ p`, `x ~~* p`, `x !~~ p` and `x !~~* p` with `like_escape(p, e)` as
/// the pattern of an `ESCAPE` clause, and `x ~ similar_to_escape(p[, e])` or
/// `x !~ similar_to_escape(p[, e])`.
#[must_use]
pub fn pattern_match(expression: &Expr) -> Option<PatternMatch<'_>> {
    let (subject, matching, negated, pattern, escape) = match expression {
        Expr::Like { negated, any: false, kind: LikeKind::Like, expr, pattern, escape_char } => {
            (expr, Matching::Like, negated, pattern, escape_char)
        }
        Expr::ILike { negated, any: false, expr, pattern, escape_char } => {
            (expr, Matching::ILike, negated, pattern, escape_char)
        }
        Expr::SimilarTo { negated, expr, pattern, escape_char } => {
            (expr, Matching::SimilarTo, negated, pattern, escape_char)
        }
        Expr::BinaryOp { left, op, right } => return printed_pattern_match(left, op, right),
        _ => return None,
    };
    Some(PatternMatch { subject, matching, negated: *negated, pattern, escape: escape.as_deref() })
}

/// The pattern match `left op right` is when PostgreSQL prints a `LIKE`,
/// `ILIKE` or `SIMILAR TO` as it.
fn printed_pattern_match<'e>(
    left: &'e Expr,
    op: &BinaryOperator,
    right: &'e Expr,
) -> Option<PatternMatch<'e>> {
    let (matching, negated, pattern, escape) = match op {
        BinaryOperator::PGRegexMatch | BinaryOperator::PGRegexNotMatch => {
            let (pattern, escape) = escape_call(right, "similar_to_escape")?;
            let negated = *op == BinaryOperator::PGRegexNotMatch;
            (Matching::SimilarTo, negated, pattern, escape)
        }
        _ => {
            let (matching, negated) = like_operator(op)?;
            match escape_call(right, "like_escape") {
                Some((pattern, Some(escape))) => (matching, negated, pattern, Some(escape)),
                _ => (matching, negated, right, None),
            }
        }
    };
    Some(PatternMatch { subject: left, matching, negated, pattern, escape })
}

/// Whether a quantified pattern match holds when one pattern matches or
/// when every one does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quantifier {
    /// `ANY`, also written `SOME`.
    Any,
    /// `ALL`.
    All,
}

/// A match of one subject against each pattern of an array, read as its
/// written form.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct QuantifiedPatternMatch<'e> {
    /// The text matched.
    pub subject: &'e Expr,
    /// The language of the patterns.
    pub matching: Matching,
    /// Whether each match is written with `NOT`, as in `x NOT LIKE ANY (a)`.
    pub negated: bool,
    /// Whether one match or every match must hold.
    pub quantifier: Quantifier,
    /// The array of patterns.
    pub array: &'e Expr,
}

impl<'e> QuantifiedPatternMatch<'e> {
    /// The patterns, when [`Self::array`] is written `ARRAY[...]`, the array
    /// read through [`through_kept_casts`].
    #[must_use]
    pub fn elements(&self) -> Option<&'e [Expr]> {
        array_elements(self.array)
    }
}

/// Whether `expression`, through its parentheses, is `ROW(...)` passing one
/// or more plain expressions, which PostgreSQL reads as a row constructor
/// and never as a function call, as it prints the row in `(a, b) < (1, 2)`.
/// A quoted `"row"(...)` or a qualified `pg_catalog.row(...)` names a routine
/// and answers `false`. `ROW()`, `ROW(t.*)` and a bare `(a, b)`, rows with
/// no plain field list, answer `false` too.
#[must_use]
pub fn is_row_call(expression: &Expr) -> bool {
    matches!(unnest(expression), Expr::Function(call) if row_call_arguments(call).is_some())
}

/// The quantified pattern match `expression` is, when it is
/// `x [NOT] LIKE ANY (a)`, `x [NOT] ILIKE ANY (a)` or one of the forms
/// PostgreSQL prints these and `LIKE ALL` and `ILIKE ALL` as, which are
/// `x ~~ ANY (a)`, `x ~~* ANY (a)`, `x !~~ ANY (a)` and `x !~~* ANY (a)`, the
/// same under `SOME` and under `ALL`. A subquery in place of the array is
/// not read.
#[must_use]
pub fn quantified_pattern_match(expression: &Expr) -> Option<QuantifiedPatternMatch<'_>> {
    let (subject, (matching, negated), quantifier, array) = match expression {
        Expr::Like {
            negated,
            any: true,
            kind: LikeKind::Like,
            expr,
            pattern,
            escape_char: None,
        } => (expr, (Matching::Like, *negated), Quantifier::Any, parenthesised(pattern)?),
        Expr::ILike { negated, any: true, expr, pattern, escape_char: None } => {
            (expr, (Matching::ILike, *negated), Quantifier::Any, parenthesised(pattern)?)
        }
        Expr::AnyOp { left, compare_op, right, .. } => {
            (left, like_operator(compare_op)?, Quantifier::Any, &**right)
        }
        Expr::AllOp { left, compare_op, right } => {
            (left, like_operator(compare_op)?, Quantifier::All, &**right)
        }
        _ => return None,
    };
    (!matches!(array, Expr::Subquery(_))).then_some(QuantifiedPatternMatch {
        subject,
        matching,
        negated,
        quantifier,
        array,
    })
}

/// The expression `expression` holds in parentheses.
fn parenthesised(expression: &Expr) -> Option<&Expr> {
    match expression {
        Expr::Nested(inner) => Some(inner),
        _ => None,
    }
}

/// The pattern and the escape, when passed, of a call of the `pg_catalog`
/// function `name` under parentheses taking a pattern and an optional escape.
fn escape_call<'e>(expression: &'e Expr, name: &str) -> Option<(&'e Expr, Option<&'e Expr>)> {
    let Expr::Function(call) = unnest(expression) else {
        return None;
    };
    let FunctionArguments::List(FunctionArgumentList { duplicate_treatment: None, args, clauses }) =
        &call.args
    else {
        return None;
    };
    if !calls_catalog_function(call, name) || !clauses.is_empty() {
        return None;
    }
    let positional = |argument: &'e FunctionArg| {
        match argument {
            FunctionArg::Unnamed(FunctionArgExpr::Expr(value)) => Some(value),
            _ => None,
        }
    };
    match args.as_slice() {
        [pattern] => Some((positional(pattern)?, None)),
        [pattern, escape] => Some((positional(pattern)?, Some(positional(escape)?))),
        _ => None,
    }
}

/// Whether `call` names the `pg_catalog` function `name`, bare or qualified.
fn calls_catalog_function(call: &Function, name: &str) -> bool {
    let names = |part: &ObjectNamePart, expected: &str| {
        part.as_ident().is_some_and(|ident| {
            normalize_identifier(&ident.value, ident.quote_style.is_some()) == expected
        })
    };
    call.name.0.split_last().is_some_and(|(function, schema)| {
        names(function, name)
            && schema.len() <= 1
            && schema.iter().all(|part| names(part, "pg_catalog"))
    })
}

/// `operand = value` for each of `values`.
#[must_use]
pub fn equalities(operand: &Expr, values: &[Expr]) -> Vec<Expr> {
    values
        .iter()
        .map(|value| {
            Expr::BinaryOp {
                left: Box::new(operand.clone()),
                op: BinaryOperator::Eq,
                right: Box::new(value.clone()),
            }
        })
        .collect()
}

/// The name and the `missing_ok` argument, when passed, of a call of
/// `current_setting`.
fn setting_read(expression: &Expr) -> Option<(&Expr, Option<&Expr>)> {
    let Expr::Function(call) = expression else {
        return None;
    };
    if !calls_catalog_function(call, "current_setting") {
        return None;
    }
    let arguments = listed_arguments(call)?;
    let setting = *arguments.first()?;
    (arguments.len() <= 2).then(|| (setting, arguments.get(1).copied()))
}

/// The name of the setting `expression` reads through `current_setting`
/// without `missing_ok`, raising an error where the setting is unset.
#[must_use]
pub fn erroring_setting(expression: &Expr) -> Option<&Expr> {
    match setting_read(expression)? {
        (setting, None) => Some(setting),
        (setting, Some(Expr::Value(value))) if value.value == Value::Boolean(false) => {
            Some(setting)
        }
        _ => None,
    }
}

/// `expression` with every setting [`erroring_setting`] reads passed
/// `missing_ok` as `true`, when it reads one.
#[must_use]
pub fn missing_ok(expression: &Expr) -> Option<Expr> {
    walk_expressions(expression, |expression| {
        if erroring_setting(expression).is_some() {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_break()
    .then(|| {
        let mut written = expression.clone();
        let _ = walk_expressions_mut(&mut written, |expression| {
            if erroring_setting(expression).is_some()
                && let Expr::Function(Function { args: FunctionArguments::List(list), .. }) =
                    expression
            {
                list.args.truncate(1);
                list.args.push(FunctionArg::Unnamed(FunctionArgExpr::Expr(Expr::Value(
                    Value::Boolean(true).into(),
                ))));
            }
            ControlFlow::<()>::Continue(())
        });
        written
    })
}

/// Whether `condition` is never true while a setting [`erroring_setting`]
/// finds in it is `NULL`, since for each such setting [`rejected`] holds.
fn rejects_unset(condition: &Expr) -> bool {
    walk_expressions(condition, |expression| {
        match erroring_setting(expression) {
            Some(setting) if !rejected(condition, setting) => ControlFlow::Break(()),
            _ => ControlFlow::Continue(()),
        }
    })
    .is_continue()
}

/// Whether a conjunct of `condition` compares the setting `setting` reads
/// with a strict comparison, alone or as a field of a row-value equality, or
/// tests it with `IN`, so that the conjunct is not true while the setting
/// is `NULL`.
fn rejected(condition: &Expr, setting: &Expr) -> bool {
    let reads =
        |operand: &Expr| setting_read(unwrapped(operand)).is_some_and(|(read, _)| read == setting);
    conjuncts(condition).into_iter().any(|conjunct| {
        match unnest(conjunct) {
            equality @ Expr::BinaryOp { op: BinaryOperator::Eq, .. } => {
                equated(equality).into_iter().any(|(left, right)| reads(left) || reads(right))
            }
            Expr::BinaryOp {
                left,
                op:
                    BinaryOperator::NotEq
                    | BinaryOperator::Lt
                    | BinaryOperator::LtEq
                    | BinaryOperator::Gt
                    | BinaryOperator::GtEq,
                right,
            } => reads(left) || reads(right),
            Expr::In { expr, negated: false, .. } => reads(expr),
            _ => false,
        }
    })
}

/// Whether `holds` accepts every one of `items`, stopping at the first it
/// refuses or the first error it raises.
fn every<T, E>(items: &[T], mut holds: impl FnMut(&T) -> Result<bool, E>) -> Result<bool, E> {
    for item in items {
        if !holds(item)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `expression` is a column reference, bare or qualified.
#[must_use]
pub fn is_column(expression: &Expr) -> bool {
    is_column_reference(unwrapped(expression))
}

/// Stops at the first expression `sought` accepts, passing over the names
/// arguments are passed under.
struct Search<F> {
    sought: F,
    names: ArgumentNames,
}

impl<F: Fn(&Expr) -> bool> Visitor for Search<F> {
    type Break = ();

    fn pre_visit_expr(&mut self, expression: &Expr) -> ControlFlow<()> {
        if self.names.meets(expression) {
            return ControlFlow::Continue(());
        }
        if let Expr::Function(call) = expression {
            self.names.enter_call(call);
        }
        if (self.sought)(expression) { ControlFlow::Break(()) } else { ControlFlow::Continue(()) }
    }

    fn pre_visit_table_factor(&mut self, factor: &TableFactor) -> ControlFlow<()> {
        self.names.enter_factor(factor);
        ControlFlow::Continue(())
    }
}

/// Whether `expression` mentions a column, which in a policy can be one of
/// the row's.
fn references_column(expression: &Expr) -> bool {
    walk(expression, &mut Search { sought: is_column, names: ArgumentNames::default() }).is_break()
}

/// Whether `expression` is a column or an input parameter read as `$n`.
fn is_column_or_parameter(expression: &Expr) -> bool {
    is_column(expression) || parameter_ordinal(expression).is_some()
}

/// Whether `expression` mentions a column or reads an input parameter as
/// `$n`, either of which may hold another value where it is read again.
#[must_use]
pub fn reads_column_or_parameter(expression: &Expr) -> bool {
    walk(
        expression,
        &mut Search { sought: is_column_or_parameter, names: ArgumentNames::default() },
    )
    .is_break()
}

/// Whether `call` mentions a column or reads an input parameter, as
/// [`reads_column_or_parameter`] tells of an expression.
#[must_use]
pub fn call_reads_column_or_parameter(call: &Function) -> bool {
    let mut names = ArgumentNames::default();
    names.enter_call(call);
    walk(call, &mut Search { sought: is_column_or_parameter, names }).is_break()
}

/// The numbered placeholder `$n` PostgreSQL reads as the input parameter at
/// `ordinal`, counted from zero.
#[must_use]
pub fn parameter(ordinal: usize) -> Expr {
    Expr::Value(Value::Placeholder(format!("${}", ordinal + 1)).into())
}

/// The position, counted from zero, of the input parameter `expression`
/// reads as `$n`.
#[must_use]
pub fn parameter_ordinal(expression: &Expr) -> Option<usize> {
    let Expr::Value(value) = expression else {
        return None;
    };
    let Value::Placeholder(placeholder) = &value.value else {
        return None;
    };
    let digits = placeholder.strip_prefix('$')?;
    digits.parse::<usize>().ok()?.checked_sub(1)
}

/// A stored table a subquery of a condition reads, as [`renamed`] names it.
pub struct StoredRelation {
    /// The schema-qualified name the table resolves to.
    pub name: ObjectName,
    /// The stored names of the table's columns.
    pub columns: Vec<String>,
}

/// `node`, an expression or a query, with every column reference of the row
/// it tests named, quoted, by the column `rename` resolves it to, every
/// parameter reference written as `$n`, every call `inline` resolves
/// replaced by the value it returns,
/// every scalar subquery that reads no relation, such as
/// `(SELECT auth.uid())`, replaced by the value it projects, and every
/// comparison with `TRUE` or `FALSE` written as its operand or `NOT` of it,
/// whichever agrees with it on every row, `NULL` included. A subquery
/// reading stored tables, which `relation` resolves, and calls under an
/// alias listing their columns reads each under its resolved name and the
/// alias `"depth.position"`, names their columns through that alias and the
/// columns of the tested row through `"0"`, so that two spellings of one
/// subquery rename alike and renaming the result again yields it unchanged.
/// The arguments of a call see only the relations before it, and the name an
/// argument is passed under is kept as written. A bare reference to no
/// column of a query reading such a call does not resolve, since the list
/// may name fewer columns than the call returns. A subquery
/// yielding every row of a `WITH` item, whose body `item` resolves its name
/// to, is written as that body, renamed alike, when no query around it
/// inside `node` declares a `WITH` of its own and the body reads no column
/// from outside itself and only stored tables `relation` resolves or calls,
/// which name the same relations where the subquery stands. `rename` is
/// called on the references resolving to no relation of a subquery. `None`
/// when `rename` resolves a reference to nothing, a reference is ambiguous,
/// or a reference other than a parameter is read inside a subquery that
/// reads anything but stored tables and such calls or may name its output
/// where a column is expected.
pub fn renamed<'q, N: Walk + WalkMut + Clone>(
    node: &N,
    rename: impl Fn(&Expr) -> Option<Term>,
    relation: impl Fn(&ObjectName) -> Option<StoredRelation>,
    item: impl Fn(&ObjectName) -> Option<&'q Query>,
    inline: impl Fn(&Function) -> Option<Expr>,
) -> Option<N> {
    Resolver::new(&rename, &relation, &item, &inline, 0).renamed(node)
}

/// The relation `query` yields every row of, unchanged and in no order,
/// written `SELECT * FROM name`.
#[must_use]
pub fn every_row_of(query: &Query) -> Option<&ObjectName> {
    let select = unfiltered(query)?;
    if query.order_by.is_some()
        || select.distinct.is_some()
        || !matches!(&select.group_by, GroupByExpr::Expressions(grouped, _) if grouped.is_empty())
        || !select.lateral_views.is_empty()
    {
        return None;
    }
    let ([SelectItem::Wildcard(options)], [from]) =
        (select.projection.as_slice(), select.from.as_slice())
    else {
        return None;
    };
    if *options != WildcardAdditionalOptions::default() || !from.joins.is_empty() {
        return None;
    }
    match &from.relation {
        TableFactor::Table {
            name,
            args: None,
            with_hints,
            version: None,
            with_ordinality: false,
            partitions,
            json_path: None,
            sample: None,
            index_directives,
            ..
        } if with_hints.is_empty() && partitions.is_empty() && index_directives.is_empty() => {
            Some(name)
        }
        _ => None,
    }
}

/// A query around a node of a renamed condition.
struct Scope {
    /// The stored tables the query reads, each under the name its references
    /// qualify it by, or `None` when a column read inside does not resolve.
    bound: Option<Vec<Bound>>,
    /// How many of `bound` the walk has met.
    met: usize,
    /// The position in `bound` of the call whose arguments the walk is in,
    /// which see only the relations before it.
    calling: Option<usize>,
    /// Whether the query is a scalar subquery reading nothing, which renames
    /// to the value it projects.
    inlined: bool,
    /// Whether the query declares a `WITH`, whose items may shadow the
    /// names a `WITH` item around the condition reads.
    declares_with: bool,
}

/// A stored table or a call a subquery reads.
struct Bound {
    /// The alias, or the table's own name without its schema, normalized.
    name: String,
    /// The resolved name of the stored table, `None` for a call.
    stored: Option<ObjectName>,
    /// The stored names of the table's columns, or those the alias of a
    /// call lists.
    columns: Vec<String>,
    /// The alias the renamed subquery reads the relation under.
    alias: Ident,
}

/// The stored tables and the calls under an alias listing their columns
/// `query`, nested `depth` queries deep, reads in its `FROM` list, when it
/// reads nothing else, has no `WITH`, names no output column where
/// PostgreSQL also looks for a column, as `ORDER BY`, `GROUP BY` and
/// `DISTINCT ON` do, and reads no relation under [`KEPT`].
fn bound(
    query: &Query,
    depth: usize,
    relation: impl Fn(&ObjectName) -> Option<StoredRelation>,
) -> Option<Vec<Bound>> {
    let SetExpr::Select(select) = query.body.as_ref() else {
        return None;
    };
    if query.with.is_some()
        || query.order_by.is_some()
        || !query.pipe_operators.is_empty()
        || matches!(select.distinct, Some(Distinct::On(_)))
        || !matches!(&select.group_by, GroupByExpr::Expressions(grouped, _) if grouped.is_empty())
        || !select.lateral_views.is_empty()
        || select.projection.iter().any(|item| matches!(item, SelectItem::QualifiedWildcard(..)))
    {
        return None;
    }
    let mut bound = Vec::new();
    for from in &select.from {
        for factor in iter::once(&from.relation).chain(from.joins.iter().map(|join| &join.relation))
        {
            let (alias, stored) = match factor {
                TableFactor::Table {
                    name,
                    alias,
                    args,
                    with_hints,
                    version: None,
                    with_ordinality: false,
                    partitions,
                    json_path: None,
                    sample: None,
                    index_directives,
                    ..
                } if with_hints.is_empty()
                    && partitions.is_empty()
                    && index_directives.is_empty()
                    && args.as_ref().is_none_or(|args| args.settings.is_none()) =>
                {
                    (alias.as_ref(), args.is_none().then_some(name))
                }
                TableFactor::Function { with_ordinality: false, alias, .. } => {
                    (alias.as_ref(), None)
                }
                _ => return None,
            };
            if alias.is_some_and(|alias| {
                alias.columns.is_empty() == stored.is_none()
                    || (alias.name.quote_style == Some('"') && alias.name.value == KEPT)
            }) {
                return None;
            }
            let (named, stored, columns) = match (stored, alias) {
                (Some(name), _) => {
                    let StoredRelation { name: stored, columns } = relation(name)?;
                    let named = match alias {
                        Some(alias) => &alias.name,
                        None => name.0.last()?.as_ident()?,
                    };
                    (named, Some(stored), columns)
                }
                (None, Some(alias)) => {
                    let columns = alias
                        .columns
                        .iter()
                        .map(|column| {
                            normalize_identifier(
                                &column.name.value,
                                column.name.quote_style.is_some(),
                            )
                            .into_owned()
                        })
                        .collect();
                    (&alias.name, None, columns)
                }
                (None, None) => return None,
            };
            bound.push(Bound {
                name: normalize_identifier(&named.value, named.quote_style.is_some()).into_owned(),
                stored,
                columns,
                alias: Ident::with_quote('"', format!("{depth}.{}", bound.len())),
            });
        }
    }
    Some(bound)
}

/// Resolves each reference, relation, call and `WITH` item of a subquery,
/// in the order [`Renamer`] meets them.
struct Resolver<'r, 'q> {
    rename: &'r dyn Fn(&Expr) -> Option<Term>,
    relation: &'r dyn Fn(&ObjectName) -> Option<StoredRelation>,
    item: &'r dyn Fn(&ObjectName) -> Option<&'q Query>,
    inline: &'r dyn Fn(&Function) -> Option<Expr>,
    /// How many queries stand around the renamed node outside it.
    outer: usize,
    /// Whether every relation the node reads has to be a stored table
    /// `relation` resolves or a call, as in the body of a `WITH` item
    /// renamed where a subquery reads it.
    stored_only: bool,
    /// The queries around the walked node, innermost last.
    scopes: Vec<Scope>,
    /// The scalar subquery about to be walked, when it reads nothing and
    /// renames to the value it projects.
    inlining: Option<*const Query>,
    /// The names arguments are passed under, which resolve to themselves.
    names: ArgumentNames,
    resolved: Vec<Expr>,
    /// The stored name and alias each table factor renames to, with no
    /// stored name for a call, `None` for one left as written.
    relations: Vec<Option<(Option<ObjectName>, Ident)>>,
    /// The value each call returns, `None` for one left as written.
    inlined: Vec<Option<Expr>>,
    /// The renamed body of the `WITH` item each query yields every row of,
    /// `None` for one left as written.
    substituted: Vec<Option<Query>>,
}

impl<'r, 'q> Resolver<'r, 'q> {
    fn new(
        rename: &'r dyn Fn(&Expr) -> Option<Term>,
        relation: &'r dyn Fn(&ObjectName) -> Option<StoredRelation>,
        item: &'r dyn Fn(&ObjectName) -> Option<&'q Query>,
        inline: &'r dyn Fn(&Function) -> Option<Expr>,
        outer: usize,
    ) -> Self {
        Self {
            rename,
            relation,
            item,
            inline,
            outer,
            stored_only: false,
            scopes: Vec::new(),
            inlining: None,
            names: ArgumentNames::default(),
            resolved: Vec::new(),
            relations: Vec::new(),
            inlined: Vec::new(),
            substituted: Vec::new(),
        }
    }

    /// `node` renamed, or `None` when a reference does not resolve.
    fn renamed<N: Walk + WalkMut + Clone>(mut self, node: &N) -> Option<N> {
        if walk(node, &mut self).is_break() {
            return None;
        }
        let mut renamed = node.clone();
        let ControlFlow::Continue(()) = walk_mut(
            &mut renamed,
            &mut Renamer {
                resolved: self.resolved.into_iter(),
                relations: self.relations.into_iter(),
                inlined: self.inlined.into_iter(),
                substituted: self.substituted.into_iter(),
                pending: Vec::new(),
            },
        );
        Some(renamed)
    }

    /// The body of the `WITH` item `query` yields every row of, renamed as
    /// it reads standing `depth` queries deep, when no query around `query`
    /// inside the renamed node declares a `WITH` of its own.
    fn substituted(&self, query: &Query, depth: usize) -> Option<Query> {
        if self.stored_only || self.scopes.iter().any(|scope| scope.declares_with) {
            return None;
        }
        let body = (self.item)(every_row_of(query)?)?;
        let rename = |reference: &Expr| {
            (self.rename)(reference).filter(|term| matches!(term, Term::Parameter(_)))
        };
        let mut resolver = Resolver::new(&rename, self.relation, &|_| None, self.inline, depth - 1);
        resolver.stored_only = true;
        resolver.renamed(body)
    }

    /// `reference`, written as `parts`, as the renamed condition writes it,
    /// resolved first against the tables of the innermost query and last
    /// against the tested row.
    fn resolve(&self, reference: &Expr, parts: &[Ident]) -> Option<Expr> {
        fn normalized(name: &Ident) -> Cow<'_, str> {
            normalize_identifier(&name.value, name.quote_style.is_some())
        }
        if self.scopes.is_empty() {
            return self.outer(reference);
        }
        let (qualifier, column) = match parts {
            [column] => (None, normalized(column)),
            [qualifier, column] => (Some(normalized(qualifier)), normalized(column)),
            _ => return None,
        };
        for scope in self.scopes.iter().rev() {
            let Some(bound) = &scope.bound else {
                return match (self.rename)(reference)? {
                    Term::Parameter(ordinal) => Some(parameter(ordinal)),
                    Term::Column(_) => None,
                };
            };
            let visible = &bound[..scope.calling.unwrap_or(bound.len())];
            let mut found = visible.iter().filter(|bound| {
                match &qualifier {
                    Some(qualifier) => bound.name == *qualifier,
                    None => bound.columns.iter().any(|stored| *stored == column),
                }
            });
            if let Some(bound) = found.next() {
                return (found.next().is_none()
                    && bound.columns.iter().any(|stored| *stored == column))
                .then(|| {
                    Expr::CompoundIdentifier(vec![
                        bound.alias.clone(),
                        Ident::with_quote('"', column.into_owned()),
                    ])
                });
            }
            if qualifier.is_none() && visible.iter().any(|bound| bound.stored.is_none()) {
                return None;
            }
        }
        self.outer(reference)
    }

    /// How many queries around the walked node remain once the scalar
    /// subqueries are inlined.
    fn depth(&self) -> usize {
        self.outer + self.scopes.iter().filter(|scope| !scope.inlined).count()
    }

    /// `reference`, resolving to no relation of a subquery, as `rename`
    /// resolves it, qualified by `"0"` inside a subquery.
    fn outer(&self, reference: &Expr) -> Option<Expr> {
        Some(match (self.rename)(reference)? {
            Term::Column(name) if self.depth() == 0 => {
                Expr::Identifier(Ident::with_quote('"', name))
            }
            Term::Column(name) => {
                Expr::CompoundIdentifier(vec![
                    Ident::with_quote('"', "0"),
                    Ident::with_quote('"', name),
                ])
            }
            Term::Parameter(ordinal) => parameter(ordinal),
        })
    }
}

impl Visitor for Resolver<'_, '_> {
    type Break = ();

    fn pre_visit_expr(&mut self, expression: &Expr) -> ControlFlow<()> {
        if let Expr::Subquery(query) = expression
            && unfiltered(query).and_then(sole_item).is_some()
        {
            self.inlining = Some(ptr::from_ref(query.as_ref()));
        }
        if let Expr::Function(call) = expression {
            self.names.enter_call(call);
        }
        ControlFlow::Continue(())
    }

    fn pre_visit_query(&mut self, query: &Query) -> ControlFlow<()> {
        let inlined = self.inlining.is_some_and(|inlining| ptr::eq(inlining, query));
        let depth = self.depth() + usize::from(!inlined);
        let substituted = self.substituted(query, depth);
        self.substituted.push(substituted);
        let bound = bound(query, depth, self.relation);
        self.scopes.push(Scope {
            bound,
            met: 0,
            calling: None,
            inlined,
            declares_with: query.with.is_some(),
        });
        ControlFlow::Continue(())
    }

    fn post_visit_query(&mut self, _query: &Query) -> ControlFlow<()> {
        self.scopes.pop();
        ControlFlow::Continue(())
    }

    fn pre_visit_table_factor(&mut self, factor: &TableFactor) -> ControlFlow<()> {
        if self.stored_only
            && let TableFactor::Table { name, args: None, .. } = factor
            && (self.relation)(name).is_none()
        {
            return ControlFlow::Break(());
        }
        self.names.enter_factor(factor);
        let renamed = self.scopes.last_mut().and_then(|scope| {
            let bound = scope.bound.as_ref()?.get(scope.met)?;
            if bound.stored.is_none() {
                scope.calling = Some(scope.met);
            }
            scope.met += 1;
            Some((bound.stored.clone(), bound.alias.clone()))
        });
        self.relations.push(renamed);
        ControlFlow::Continue(())
    }

    fn post_visit_table_factor(&mut self, _factor: &TableFactor) -> ControlFlow<()> {
        if let Some(scope) = self.scopes.last_mut()
            && scope.calling.is_some()
        {
            scope.calling = None;
        }
        ControlFlow::Continue(())
    }

    fn post_visit_expr(&mut self, expression: &Expr) -> ControlFlow<()> {
        if self.names.meets(expression) {
            self.resolved.push(expression.clone());
            return ControlFlow::Continue(());
        }
        let parts = match expression {
            Expr::Identifier(column) => slice::from_ref(column),
            Expr::CompoundIdentifier(parts) => parts.as_slice(),
            Expr::Function(call) => {
                self.inlined.push((self.inline)(call));
                return ControlFlow::Continue(());
            }
            _ => return ControlFlow::Continue(()),
        };
        let Some(resolved) = self.resolve(expression, parts) else {
            return ControlFlow::Break(());
        };
        self.resolved.push(resolved);
        ControlFlow::Continue(())
    }
}

/// Writes the resolved references, relations, calls and `WITH` item bodies
/// and inlines the scalar subqueries.
struct Renamer<E, T, C, S> {
    resolved: E,
    relations: T,
    inlined: C,
    substituted: S,
    /// The item body each query around the walked node is written as, met
    /// in the order [`Resolver`] met them and written once the walk leaves
    /// the query, innermost last.
    pending: Vec<Option<Query>>,
}

impl<
    E: Iterator<Item = Expr>,
    T: Iterator<Item = Option<(Option<ObjectName>, Ident)>>,
    C: Iterator<Item = Option<Expr>>,
    S: Iterator<Item = Option<Query>>,
> VisitorMut for Renamer<E, T, C, S>
{
    type Break = Infallible;

    fn pre_visit_query(&mut self, _query: &mut Query) -> ControlFlow<Infallible> {
        self.pending.push(self.substituted.next().flatten());
        ControlFlow::Continue(())
    }

    fn post_visit_query(&mut self, query: &mut Query) -> ControlFlow<Infallible> {
        if let Some(Some(body)) = self.pending.pop() {
            *query = body;
        }
        ControlFlow::Continue(())
    }

    fn pre_visit_table_factor(&mut self, factor: &mut TableFactor) -> ControlFlow<Infallible> {
        let Some(Some((stored, renamed))) = self.relations.next() else {
            return ControlFlow::Continue(());
        };
        if let TableFactor::Table { name, alias, .. } = factor
            && let Some(stored) = stored
        {
            *name = stored;
            *alias =
                Some(TableAlias { explicit: true, name: renamed, columns: Vec::new(), at: None });
        } else if let TableFactor::Table { alias: Some(alias), .. }
        | TableFactor::Function { alias: Some(alias), .. } = factor
        {
            alias.explicit = true;
            alias.name = renamed;
            for column in &mut alias.columns {
                let listed =
                    normalize_identifier(&column.name.value, column.name.quote_style.is_some())
                        .into_owned();
                column.name = Ident::with_quote('"', listed);
            }
        }
        ControlFlow::Continue(())
    }

    fn post_visit_expr(&mut self, expression: &mut Expr) -> ControlFlow<Infallible> {
        if let Expr::Subquery(query) = expression
            && unfiltered(query).and_then(sole_item).is_some()
            && let SetExpr::Select(select) = query.body.as_mut()
            && let [SelectItem::UnnamedExpr(value) | SelectItem::ExprWithAlias { expr: value, .. }] =
                select.projection.as_mut_slice()
        {
            *expression = mem::replace(value, Expr::Value(Value::Null.into()));
        } else if matches!(expression, Expr::Function(_))
            && let Some(Some(value)) = self.inlined.next()
        {
            *expression = value;
        } else if is_column_reference(expression)
            && let Some(resolved) = self.resolved.next()
        {
            *expression = resolved;
        } else if let Some(compared) = compared_with_boolean(expression) {
            *expression = compared;
        }
        ControlFlow::Continue(())
    }
}

/// The operand `expression` compares with `TRUE` or `FALSE` through `=` or
/// `<>`, or `NOT` of it, whichever agrees with the comparison on every row,
/// `NULL` included.
fn compared_with_boolean(expression: &mut Expr) -> Option<Expr> {
    let Expr::BinaryOp { left, op: op @ (BinaryOperator::Eq | BinaryOperator::NotEq), right } =
        expression
    else {
        return None;
    };
    let truth = |operand: &Expr| {
        match operand {
            Expr::Value(value) => {
                match value.value {
                    Value::Boolean(truth) => Some(truth),
                    _ => None,
                }
            }
            _ => None,
        }
    };
    let (operand, truth) = match (truth(left), truth(right)) {
        (_, Some(truth)) => (left, truth),
        (Some(truth), None) => (right, truth),
        (None, None) => return None,
    };
    let kept = (*op == BinaryOperator::Eq) == truth;
    let operand = mem::replace(operand.as_mut(), Expr::Value(Value::Null.into()));
    Some(if kept {
        operand
    } else {
        Expr::UnaryOp { op: UnaryOperator::Not, expr: Box::new(operand) }
    })
}

/// The `SELECT` of `query` each row of which comes from a row of its `FROM`
/// passing its `WHERE`, with no row when none passes, projecting columns,
/// constants or `*`.
#[must_use]
pub fn witnessed(query: &Query) -> Option<&Select> {
    let SetExpr::Select(select) = query.body.as_ref() else {
        return None;
    };
    (query.order_by.is_none() && yields_per_row(select)).then_some(select)
}

/// Whether each row of `select` comes from a row of its `FROM` passing its
/// `WHERE`, with no row when none passes, projecting columns, constants or
/// `*`.
#[must_use]
pub fn yields_per_row(select: &Select) -> bool {
    plain(select)
        && select.projection.iter().all(|item| {
            match item {
                SelectItem::UnnamedExpr(projected)
                | SelectItem::ExprWithAlias { expr: projected, .. } => {
                    matches!(
                        projected,
                        Expr::Identifier(_) | Expr::CompoundIdentifier(_) | Expr::Value(_)
                    )
                }
                _ => matches!(item, SelectItem::Wildcard(_) | SelectItem::QualifiedWildcard(..)),
            }
        })
}

/// Joins the alias of a renamed reference to its column in [`flattened`].
/// No PostgreSQL identifier holds it, so a joined name never meets a
/// written one.
const SEPARATOR: char = '\0';

/// The alias [`renamed`] refuses to resolve a subquery through, for a row
/// only the owner of a function finds, so that no renamed condition a
/// caller evaluates follows from it.
pub const KEPT: &str = "0.kept";

/// Bounds the maps of a condition's subquery relations onto a clause's
/// that [`finds_within`] tries.
const MAPS: usize = 256;

/// `renamed`, written by [`renamed`], with each reference one quoted
/// identifier, its alias and column joined by [`SEPARATOR`], a column of
/// the tested row read outside any subquery under the alias `0` as within
/// one, and the operands of each `=` and `<>` between two references in
/// order, so that the conjuncts of two subqueries compare alike and
/// [`clause_implies`] tells their references apart by name.
fn flattened(renamed: &Expr) -> Expr {
    let mut flattened = renamed.clone();
    let _ = walk_expressions_mut(&mut flattened, |expression| {
        match expression {
            Expr::CompoundIdentifier(parts) if parts.len() == 2 => {
                *expression = Expr::Identifier(Ident::with_quote(
                    '"',
                    format!("{}{SEPARATOR}{}", parts[0].value, parts[1].value),
                ));
            }
            Expr::Identifier(column) if !column.value.contains(SEPARATOR) => {
                column.value = format!("0{SEPARATOR}{}", column.value);
            }
            Expr::BinaryOp { left, op: BinaryOperator::Eq | BinaryOperator::NotEq, right }
                if matches!(
                    (left.as_ref(), right.as_ref()),
                    (Expr::Identifier(left), Expr::Identifier(right)) if left.value > right.value
                ) =>
            {
                mem::swap(left, right);
            }
            _ => {}
        }
        ControlFlow::<()>::Continue(())
    });
    flattened
}

/// The rows a non-negated `EXISTS` or `IN` of a [`flattened`] condition
/// looks for, one combination of rows of `relations` meeting `conjuncts`.
struct Sought<'q> {
    /// The stored table each relation reads and the alias [`renamed`]
    /// gave it.
    relations: Vec<(&'q ObjectName, &'q str)>,
    conjuncts: Vec<Cow<'q, Expr>>,
}

/// What `condition`, flattened, looks for, when it holds exactly when a
/// combination of rows of the stored tables its subquery inner-joins meets
/// the `ON` and `WHERE` of the subquery and, for `IN`, yields the tested
/// value. That subquery projects columns or constants, and an `EXISTS`
/// over it may limit it to a positive number of rows, while an `IN` limits
/// nothing. A `NULL` and a false `IN` both reject a row, so the two agree
/// on every row admitted.
fn sought(condition: &Expr) -> Option<Sought<'_>> {
    let (query, tested) = match unnest(condition) {
        Expr::Exists { subquery, negated: false } if keeps_existence(subquery) => (subquery, None),
        Expr::In { expr, target: InTarget::Subquery(subquery), negated: false, .. }
            if subquery.limit_clause.is_none() =>
        {
            (subquery, Some(expr))
        }
        _ => return None,
    };
    let select = witnessed(query).filter(|_| {
        query.with.is_none() && query.fetch.is_none() && query.pipe_operators.is_empty()
    })?;
    let mut relations = Vec::new();
    let mut met = Vec::new();
    for from in &select.from {
        for factor in iter::once(&from.relation).chain(from.joins.iter().map(|join| &join.relation))
        {
            let TableFactor::Table { name, alias: Some(alias), args: None, .. } = factor else {
                return None;
            };
            (alias.name.quote_style == Some('"') && is_renamed_alias(&alias.name.value))
                .then_some(())?;
            relations.push((name, alias.name.value.as_str()));
        }
        for join in &from.joins {
            match &join.join_operator {
                JoinOperator::Join(JoinConstraint::On(on))
                | JoinOperator::Inner(JoinConstraint::On(on))
                | JoinOperator::CrossJoin(JoinConstraint::On(on)) => {
                    met.extend(conjuncts(on).into_iter().map(Cow::Borrowed));
                }
                JoinOperator::Join(JoinConstraint::None)
                | JoinOperator::Inner(JoinConstraint::None)
                | JoinOperator::CrossJoin(JoinConstraint::None) => {}
                _ => return None,
            }
        }
    }
    met.extend(select.selection.iter().flat_map(conjuncts).map(Cow::Borrowed));
    if let Some(tested) = tested {
        let [
            SelectItem::UnnamedExpr(projected) | SelectItem::ExprWithAlias { expr: projected, .. },
        ] = select.projection.as_slice()
        else {
            return None;
        };
        met.push(Cow::Owned(flattened(&Expr::BinaryOp {
            left: Box::new(projected.clone()),
            op: BinaryOperator::Eq,
            right: tested.clone(),
        })));
    }
    Some(Sought { relations, conjuncts: met })
}

/// Whether `alias` is one [`renamed`] gives a stored table it resolved,
/// its depth and position joined by a dot.
fn is_renamed_alias(alias: &str) -> bool {
    alias.split_once('.').is_some_and(|(depth, position)| {
        [depth, position]
            .iter()
            .all(|part| !part.is_empty() && part.bytes().all(|byte| byte.is_ascii_digit()))
    })
}

/// Whether `query` yields a row exactly when it would without its `LIMIT`,
/// as when it has none, or one without an offset whose count folds, as
/// PostgreSQL casts it to `bigint`, to a positive number or to `NULL`,
/// which limits nothing.
#[must_use]
pub fn keeps_existence(query: &Query) -> bool {
    query.limit_clause.as_ref().is_none_or(|clause| {
        matches!(clause, LimitClause::LimitOffset { limit, offset: None, limit_by }
            if limit_by.is_empty() && limit.as_ref().is_none_or(keeps_a_row))
    })
}

/// Whether `LIMIT count` keeps a row of any it is given.
fn keeps_a_row(count: &Expr) -> bool {
    let folded = folded(&Expr::Cast {
        kind: CastKind::Cast,
        expr: Box::new(count.clone()),
        data_type: DataType::BigInt(None),
        format: None,
    });
    !folded.may_raise()
        && (folded.is_always_null()
            || matches!(folded.constant(), Some(PgValue::Integer(rows)) if *rows > 0))
}

/// `expression` through parentheses and each cast that folds to the same
/// constant as its operand, as `'a'::varchar` and
/// `ARRAY['a'::varchar]::text[]` do and `1.5::int` does not. A cast of a
/// value that does not fold, such as a subquery, is kept.
#[must_use]
pub fn through_kept_casts(mut expression: &Expr) -> &Expr {
    loop {
        match expression {
            Expr::Nested(inner) => expression = inner,
            Expr::Cast { expr: operand, .. } if keeps_value(expression, operand) => {
                expression = operand;
            }
            _ => return expression,
        }
    }
}

/// Whether `cast` folds to the constant `operand` folds to.
fn keeps_value(cast: &Expr, operand: &Expr) -> bool {
    if reads_column_or_parameter(operand) {
        return false;
    }
    let cast = folded(cast);
    if cast.may_raise() || cast.constant().is_none() {
        return false;
    }
    let operand = folded(operand);
    !operand.may_raise() && operand.constant().is_some() && operand.constant() == cast.constant()
}

/// What `expression` folds to with no reference or call resolved.
fn folded(expression: &Expr) -> Evaluation {
    let Ok(folded) =
        evaluate(expression, &PostgreSqlDialect {}, &mut Unresolved, &Guarantees::new());
    folded
}

/// Whether every value one expression yields is one another yields, as
/// [`Columns::is_set_within`] tells.
pub type SetWithin<'s, E> = dyn Fn(&Expr, &Expr) -> Result<bool, E> + 's;

/// Whether the renamed `clause` finds a row only where the renamed
/// `condition` does, both being a non-negated `EXISTS` or `IN` over stored
/// tables. That holds when some map sends each relation of the condition's
/// subquery to one of the clause's on the same stored table, two possibly
/// to one, so that the clause's conjuncts imply each of the condition's
/// read through the map, as conjunctive queries contain each other.
fn finds_within<E>(
    set_within: &SetWithin<'_, E>,
    clause: &Expr,
    condition: &Expr,
) -> Result<bool, E> {
    let (clause, condition) = (flattened(clause), flattened(condition));
    let (Some(found), Some(wanted)) = (sought(&clause), sought(&condition)) else {
        return Ok(false);
    };
    let candidates: Vec<Vec<&str>> = wanted
        .relations
        .iter()
        .map(|(table, _)| {
            found
                .relations
                .iter()
                .filter(|(other, _)| other == table)
                .map(|(_, alias)| *alias)
                .collect()
        })
        .collect();
    if candidates
        .iter()
        .try_fold(1_usize, |maps, images| maps.checked_mul(images.len()))
        .is_none_or(|maps| maps == 0 || maps > MAPS)
    {
        return Ok(false);
    }
    let flat = Flattened(set_within);
    let mut choice = vec![0; candidates.len()];
    loop {
        let images: Vec<(&str, &str)> = wanted
            .relations
            .iter()
            .zip(&candidates)
            .zip(&choice)
            .map(|(((_, alias), images), &chosen)| (*alias, images[chosen]))
            .collect();
        if every(&wanted.conjuncts, |conjunct| {
            conjunct_implied(&flat, &found.conjuncts, &relabelled(conjunct, &images))
        })? {
            return Ok(true);
        }
        let Some(position) =
            (0..choice.len()).find(|&position| choice[position] + 1 < candidates[position].len())
        else {
            return Ok(false);
        };
        choice[position] += 1;
        choice[..position].fill(0);
    }
}

/// `conjunct` with each reference through an alias of `images` read
/// through the alias it maps to.
fn relabelled(conjunct: &Expr, images: &[(&str, &str)]) -> Expr {
    let mut relabelled = conjunct.clone();
    let _ = walk_expressions_mut(&mut relabelled, |expression| {
        if let Expr::Identifier(reference) = expression
            && let Some((alias, column)) = reference.value.split_once(SEPARATOR)
            && let Some((_, image)) = images.iter().find(|(from, _)| *from == alias)
        {
            reference.value = format!("{image}{SEPARATOR}{column}");
        }
        ControlFlow::<()>::Continue(())
    });
    relabelled
}

/// Whether the flattened conjuncts `found` imply the flattened `conjunct`,
/// one of them stating it, finding rows only where it does, or implying it
/// together.
fn conjunct_implied<E>(
    flat: &Flattened<'_, E>,
    found: &[Cow<'_, Expr>],
    conjunct: &Expr,
) -> Result<bool, E> {
    if found.iter().any(|clause| clause.as_ref() == conjunct) {
        return Ok(true);
    }
    for clause in found {
        if finds_within(flat.0, clause, conjunct)? {
            return Ok(true);
        }
    }
    found
        .iter()
        .map(|clause| clause.as_ref().clone())
        .reduce(|left, right| {
            Expr::BinaryOp { left: Box::new(left), op: BinaryOperator::And, right: Box::new(right) }
        })
        .map_or(Ok(false), |together| {
            clause_implies(flat, &together, &Condition::new(flat, conjunct), &[])
        })
}

/// The columns of conditions [`renamed`] wrote and joined each reference of
/// into one identifier, each named by that identifier, testing sets as the
/// [`Columns`] the conditions came from.
pub struct Flattened<'s, E>(pub &'s SetWithin<'s, E>);

impl<E> Columns for Flattened<'_, E> {
    type Tested = String;
    type Error = E;

    fn is_set_within(&self, narrower: &Expr, wider: &Expr) -> Result<bool, E> {
        (self.0)(narrower, wider)
    }

    fn tested(&self, column: &Expr) -> Option<String> {
        stored_name(column).map(Cow::into_owned)
    }

    fn tests(&self, column: &Expr, tested: &String) -> bool {
        stored_name(column).is_some_and(|name| name == *tested)
    }
}

/// Whether `row`, tested against a set by a clause, holds the values each
/// of `operands` asks of a condition's row, a column matching a column the
/// condition tests, a value matching it as written, and a column `context`
/// fixes to a literal matching that literal either way, each read through
/// the casts that keep its value.
fn row_meets<C: Columns>(
    columns: &C,
    row: &[Expr],
    operands: &[Operand<'_, C::Tested>],
    context: &[&Expr],
) -> bool {
    row.iter().zip(operands).all(|(value, operand)| {
        match operand {
            Operand::Tested(tested) => {
                if is_column(value) {
                    columns.tests(value, tested)
                } else {
                    pinnable(columns, value)
                        .is_some_and(|fixed| pinned(columns, context, tested, fixed))
                }
            }
            Operand::Value(stated) => {
                bare_set(columns, unnest(value)) == bare_set(columns, unnest(stated))
                    || is_column(value)
                        && columns.tested(value).is_some_and(|tested| {
                            pinnable(columns, stated)
                                .is_some_and(|fixed| pinned(columns, context, &tested, fixed))
                        })
            }
        }
    })
}

/// Whether a conjunct of `context` fixes a column `columns` reads as
/// `tested` to the literal `fixed` with `=`, written on either side, alone
/// or as a field of a row value, its value read as [`pinnable`] reads it.
fn pinned<C: Columns>(columns: &C, context: &[&Expr], tested: &C::Tested, fixed: &Expr) -> bool {
    context
        .iter()
        .copied()
        .flat_map(equated)
        .flat_map(|(left, right)| [(left, right), (right, left)])
        .any(|(column, value)| {
            is_column(column)
                && columns.tests(column, tested)
                && pinnable(columns, value) == Some(fixed)
        })
}

/// The literal `expression` stands for through [`through_kept_casts`] and
/// through a cast of a string literal to an enum type, so `'a'::text` and
/// `'a'::mood` read as `'a'` and `'abc'::varchar(1)` reads as no literal.
fn pinnable<'e, C: Columns>(columns: &C, expression: &'e Expr) -> Option<&'e Expr> {
    let literal = match through_kept_casts(expression) {
        Expr::Cast { expr: label, data_type, format: None, .. }
            if is_enum_label(columns, label, data_type) =>
        {
            label
        }
        literal => literal,
    };
    matches!(literal, Expr::Value(_) | Expr::TypedString(_)).then_some(literal)
}

/// Whether every value `narrower` yields is one `wider` yields, whatever
/// value each input parameter it reads holds. A parameter of an enum type
/// takes each label in turn and one of a boolean type `true` and `false`,
/// and a `NULL` one passes only to a call returning `NULL` on `NULL` input,
/// which yields no value. A parameter of any other type proves nothing.
///
/// # Errors
///
/// Returns the lookup error [`Columns::is_set_within`] raised.
pub fn is_within<C: Columns>(columns: &C, narrower: &Expr, wider: &Expr) -> Result<bool, C::Error> {
    let mut ordinals = Vec::new();
    let _ = walk_expressions(narrower, |expression| {
        if let Some(ordinal) = parameter_ordinal(expression)
            && !ordinals.contains(&ordinal)
        {
            ordinals.push(ordinal);
        }
        ControlFlow::<()>::Continue(())
    });
    if ordinals.is_empty() {
        return columns.is_set_within(narrower, wider);
    }
    let Some(values) = ordinals
        .iter()
        .map(|&ordinal| columns.parameter_values(ordinal))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(false);
    };
    if ordinals
        .iter()
        .zip(&values)
        .any(|(&ordinal, values)| values.null && !nothing_on_null(columns, narrower, ordinal))
    {
        return Ok(false);
    }
    let mut choice = vec![0; ordinals.len()];
    loop {
        let mut expanded = narrower.clone();
        let _ = walk_expressions_mut(&mut expanded, |expression| {
            if let Some(ordinal) = parameter_ordinal(expression)
                && let Some(position) = ordinals.iter().position(|&seen| seen == ordinal)
                && let Some(literal) = values[position].literals.get(choice[position])
            {
                *expression = literal.clone();
            }
            ControlFlow::<()>::Continue(())
        });
        if !columns.is_set_within(&expanded, wider)? {
            return Ok(false);
        }
        let Some(position) = (0..choice.len())
            .find(|&position| choice[position] + 1 < values[position].literals.len())
        else {
            return Ok(true);
        };
        choice[position] += 1;
        choice[..position].fill(0);
    }
}

/// Whether `narrower` yields no value while the input parameter at
/// `ordinal` is `NULL`, as a call does that takes it, through parentheses
/// and casts, as a positional argument it returns `NULL` for.
fn nothing_on_null<C: Columns>(columns: &C, narrower: &Expr, ordinal: usize) -> bool {
    let Expr::Function(call @ Function { args: FunctionArguments::List(list), .. }) =
        unwrapped(narrower)
    else {
        return false;
    };
    list.args.iter().enumerate().any(|(index, argument)| {
        matches!(
            argument,
            FunctionArg::Unnamed(FunctionArgExpr::Expr(argument))
                if parameter_ordinal(unwrapped(argument)) == Some(ordinal)
        ) && columns.returns_null_on_null_argument(call, index)
    })
}

/// The expression yielding the values `value` holds as the operand of `=`,
/// when it reads no column.
fn value_members(value: &Expr) -> Option<Cow<'_, Expr>> {
    match through_kept_casts(value) {
        Expr::Subquery(query) => query_members(query),
        value => (!references_column(value)).then_some(Cow::Borrowed(value)),
    }
}

/// The expression yielding the rows of `query`, when the query projects it
/// alone, selects every column of one call, one column of one call or a row
/// of several, and filters and limits nothing. Every column of one call may
/// be selected through an alias list naming them, as [`select_members`]
/// reads it.
#[must_use]
pub fn query_members(query: &Query) -> Option<Cow<'_, Expr>> {
    match query.body.as_ref() {
        SetExpr::Select(select) if query.with.is_none() && limits_nothing(query) => {
            select_members(select).or_else(|| projected_row(select).map(Cow::Owned))
        }
        _ => None,
    }
}

/// The expression yielding the rows of `select`, when it projects it alone,
/// selects every column of one call or one column of one call, and filters
/// nothing. Projecting each column an alias list names, once and in list
/// order, selects every column of the call, as PostgreSQL prints `SELECT *`
/// of a call with the complete list.
#[must_use]
pub fn select_members(select: &Select) -> Option<Cow<'_, Expr>> {
    if !filters_nothing(select) {
        return None;
    }
    match sole_item(select) {
        Some(value) => value_members(value),
        None => {
            sole_call(select)
                .or_else(|| listed_outputs(select))
                .or_else(|| sole_column(select))
                .map(Cow::Owned)
        }
    }
}

/// Whether `query` limits none of the rows its body yields.
#[must_use]
pub fn limits_nothing(query: &Query) -> bool {
    query.limit_clause.is_none() && query.fetch.is_none() && query.pipe_operators.is_empty()
}

/// Whether `select` filters and draws on nothing and keeps every distinct
/// row, so it yields every row its `FROM` list does.
#[must_use]
pub fn filters_nothing(select: &Select) -> bool {
    !matches!(select.distinct, Some(Distinct::On(_)))
        && select.top.is_none()
        && select.prewhere.is_none()
        && select.selection.is_none()
        && select.connect_by.is_empty()
        && select.having.is_none()
        && select.qualify.is_none()
}

/// The `SELECT` of `query`, when it declares no `WITH`, limits nothing and
/// filters nothing.
fn unfiltered(query: &Query) -> Option<&Select> {
    match query.body.as_ref() {
        SetExpr::Select(select)
            if query.with.is_none() && limits_nothing(query) && filters_nothing(select) =>
        {
            Some(select)
        }
        _ => None,
    }
}

/// The one expression `select` projects, when it reads nothing, so it
/// yields that value in one row.
fn sole_item(select: &Select) -> Option<&Expr> {
    if let [SelectItem::UnnamedExpr(value) | SelectItem::ExprWithAlias { expr: value, .. }] =
        select.projection.as_slice()
        && select.from.is_empty()
    {
        Some(value)
    } else {
        None
    }
}

/// The call `select` selects every column of, written as an expression, when
/// it reads that call alone, without ordinality, so it yields every row of
/// the call.
fn sole_call(select: &Select) -> Option<Expr> {
    let [SelectItem::Wildcard(options)] = select.projection.as_slice() else {
        return None;
    };
    if *options != WildcardAdditionalOptions::default() {
        return None;
    }
    sole_relation_call(select).map(|(call, _)| Expr::Function(call))
}

/// The call `select` reads alone under an alias list, written as an
/// expression, when it projects each column the list names through the
/// alias once and in list order. The list names the outputs of the call by
/// position, so the projection yields every row of the call when the list
/// names each output.
fn listed_outputs(select: &Select) -> Option<Expr> {
    let (call, alias, columns) = projected_columns(select)?;
    (!alias.columns.is_empty()
        && alias.columns.len() == columns.len()
        && alias.columns.iter().zip(&columns).all(|(listed, projected)| {
            normalize_identifier(&listed.name.value, listed.name.quote_style.is_some())
                == projected.as_str()
        }))
    .then_some(Expr::Function(call))
}

/// The column of one call `select` projects, written `(call).column`, when
/// it reads that call alone under an alias renaming no column and names the
/// column through the alias, so it yields every value of the column.
fn sole_column(select: &Select) -> Option<Expr> {
    let (call, alias, columns) = aliased_columns(select)?;
    let [column] = columns.as_slice() else {
        return None;
    };
    alias.columns.is_empty().then(|| column_of(Expr::Function(call), column))
}

/// The row of the columns of one call `select` projects, written
/// `((call).column, ...)`, when it projects several, reads that call alone
/// under an alias renaming no column, names each column through the alias
/// and filters nothing. It yields those columns of every row of the call,
/// the values of one row together.
#[must_use]
pub fn projected_row(select: &Select) -> Option<Expr> {
    if !filters_nothing(select) {
        return None;
    }
    let (call, alias, columns) = aliased_columns(select)?;
    if columns.len() < 2 || !alias.columns.is_empty() {
        return None;
    }
    let call = Expr::Function(call);
    Some(Expr::Tuple(columns.iter().map(|column| column_of(call.clone(), column)).collect()))
}

/// The call `select` reads alone, with its alias and the stored name of
/// each column it projects through that alias, when it projects nothing
/// else. The call reads no column or parameter, which could stand for
/// another row's value.
#[must_use]
pub fn aliased_columns(select: &Select) -> Option<(Function, &TableAlias, Vec<String>)> {
    projected_columns(select).filter(|(call, ..)| !call_reads_column_or_parameter(call))
}

/// The call `select` reads alone, with its alias and the stored name of
/// each column it projects through that alias, when it projects nothing
/// else.
fn projected_columns(select: &Select) -> Option<(Function, &TableAlias, Vec<String>)> {
    let mut relations = Vec::with_capacity(select.projection.len());
    let mut columns = Vec::with_capacity(select.projection.len());
    for item in &select.projection {
        let (SelectItem::UnnamedExpr(Expr::CompoundIdentifier(parts))
        | SelectItem::ExprWithAlias { expr: Expr::CompoundIdentifier(parts), .. }) = item
        else {
            return None;
        };
        let [relation, column] = parts.as_slice() else {
            return None;
        };
        relations.push(relation);
        columns
            .push(normalize_identifier(&column.value, column.quote_style.is_some()).into_owned());
    }
    let (call, Some(alias)) = sole_relation_call(select)? else {
        return None;
    };
    let exposed = normalize_identifier(&alias.name.value, alias.name.quote_style.is_some());
    relations
        .iter()
        .all(|relation| {
            normalize_identifier(&relation.value, relation.quote_style.is_some()) == exposed
        })
        .then_some((call, alias, columns))
}

/// Projects a stored column name from a call's rows.
#[must_use]
pub fn column_of(call: Expr, column: &str) -> Expr {
    let dialect = PostgreSqlDialect {};
    let mut characters = column.chars();
    let unquoted = !column.bytes().any(|byte| byte.is_ascii_uppercase())
        && characters.next().is_some_and(|character| dialect.is_identifier_start(character))
        && characters.all(|character| dialect.is_identifier_part(character));
    let field = if unquoted { Ident::new(column) } else { Ident::with_quote('"', column) };
    Expr::CompoundFieldAccess {
        root: Box::new(Expr::Nested(Box::new(call))),
        access_chain: vec![AccessExpr::Dot(Expr::Identifier(field))],
    }
}

/// The call `select` reads alone, without ordinality, with the alias it
/// reads the call under.
fn sole_relation_call(select: &Select) -> Option<(Function, Option<&TableAlias>)> {
    let [from] = select.from.as_slice() else {
        return None;
    };
    if !from.joins.is_empty() {
        return None;
    }
    let (name, args, alias) = match &from.relation {
        TableFactor::Table {
            name,
            args: Some(args),
            with_ordinality: false,
            sample: None,
            alias,
            ..
        } if args.settings.is_none() => (name, &args.args, alias),
        TableFactor::Function { name, args, with_ordinality: false, alias, .. } => {
            (name, args, alias)
        }
        _ => return None,
    };
    let call = Function {
        name: name.clone(),
        uses_odbc_syntax: false,
        parameters: FunctionArguments::None,
        args: FunctionArguments::List(FunctionArgumentList {
            duplicate_treatment: None,
            args: args.clone(),
            clauses: Vec::new(),
        }),
        filter: None,
        null_treatment: None,
        over: None,
        within_group: Vec::new(),
        keep: None,
    };
    Some((call, alias.as_ref()))
}

/// The expression yielding the elements of `array` as the operand of
/// `= ANY`, when it reads no column.
fn array_members(array: &Expr) -> Option<Cow<'_, Expr>> {
    let array = through_kept_casts(array);
    if let Expr::Function(function) = array
        && function.name.to_string().eq_ignore_ascii_case("array")
        && let FunctionArguments::Subquery(query) = &function.args
    {
        return query_members(query);
    }
    (!references_column(array)).then_some(Cow::Borrowed(array))
}

/// The row `condition` tests against a set with `=`, `= ANY` or `IN`, one
/// column or a row value of columns and values reading none, and the
/// expression yielding the members of the set. Column types keep one
/// expression from yielding a value in one spelling and an array in another.
#[must_use]
pub fn membership(condition: &Expr) -> Option<(&[Expr], Cow<'_, Expr>)> {
    match unwrapped(condition) {
        Expr::BinaryOp { left, op: BinaryOperator::Eq, right } => {
            [(left, right), (right, left)].into_iter().find_map(|(column, value)| {
                if is_column(column) {
                    Some((slice::from_ref(column.as_ref()), value_members(value)?))
                } else {
                    None
                }
            })
        }
        Expr::AnyOp { left, compare_op: BinaryOperator::Eq, right, .. } if is_column(left) => {
            Some((slice::from_ref(left.as_ref()), array_members(right)?))
        }
        Expr::In { expr, target: InTarget::Subquery(query), negated: false, .. } => {
            subquery_membership(expr, query)
        }
        _ => None,
    }
}

/// The row `condition` keeps out of a set, written as `NOT` of a test
/// [`membership`] reads, as `NOT IN (SELECT ...)` or as `<> ALL (...)`, and
/// the expression yielding the members of the set.
#[must_use]
pub fn exclusion(condition: &Expr) -> Option<(&[Expr], Cow<'_, Expr>)> {
    match unwrapped(condition) {
        Expr::UnaryOp { op: UnaryOperator::Not, expr } => membership(expr),
        Expr::In { expr, target: InTarget::Subquery(query), negated: true, .. } => {
            subquery_membership(expr, query)
        }
        Expr::AllOp { left, compare_op: BinaryOperator::NotEq, right } if is_column(left) => {
            Some((slice::from_ref(left.as_ref()), array_members(right)?))
        }
        _ => None,
    }
}

/// The row `expr` tests against the rows of `query` through `IN`, one
/// column or a row value of columns and values reading none, and the
/// expression yielding those rows.
fn subquery_membership<'e>(
    expr: &'e Expr,
    query: &'e Query,
) -> Option<(&'e [Expr], Cow<'e, Expr>)> {
    let row = match unwrapped(expr) {
        Expr::Tuple(values)
            if values.iter().all(|value| is_column(value) || !references_column(value)) =>
        {
            values.as_slice()
        }
        _ if is_column(expr) => slice::from_ref(expr),
        _ => return None,
    };
    Some((row, query_members(query)?))
}

/// Removes parentheses and casts without evaluating them.
#[must_use]
pub fn unwrapped(mut expression: &Expr) -> &Expr {
    loop {
        match expression {
            Expr::Nested(inner) | Expr::Cast { expr: inner, .. } => expression = inner,
            _ => return expression,
        }
    }
}

/// The literal beneath parentheses and casts, without applying the casts.
#[must_use]
pub fn literal(expression: &Expr) -> Option<&Value> {
    match unwrapped(expression) {
        Expr::Value(literal) => Some(&literal.value),
        Expr::TypedString(typed) => Some(&typed.value.value),
        _ => None,
    }
}

/// Whether an expression is a bare or qualified column reference.
#[must_use]
pub fn is_column_reference(expression: &Expr) -> bool {
    matches!(expression, Expr::Identifier(_) | Expr::CompoundIdentifier(_))
}

/// The operands of a conjunction through parentheses.
#[must_use]
pub fn conjuncts(expression: &Expr) -> Vec<&Expr> {
    chain(expression, &BinaryOperator::And)
}

/// The operands of a disjunction through parentheses.
#[must_use]
pub fn disjuncts(expression: &Expr) -> Vec<&Expr> {
    chain(expression, &BinaryOperator::Or)
}

/// Flattens both sides of one Boolean operator.
fn chain<'expression>(
    expression: &'expression Expr,
    operator: &BinaryOperator,
) -> Vec<&'expression Expr> {
    let mut pending = vec![expression];
    let mut operands = Vec::new();
    while let Some(expression) = pending.pop() {
        match unnest(expression) {
            Expr::BinaryOp { left, op: written_operator, right }
                if written_operator == operator =>
            {
                pending.push(right);
                pending.push(left);
            }
            expression => operands.push(expression),
        }
    }
    operands
}

/// The operand pairs the equality `conjunct` equates, one for `left =
/// right` and one per field for a row-value equality `(l1, ..., ln) = (r1,
/// ..., rn)`, which holds exactly when every pair of fields is equal.
/// Empty for any other conjunct.
fn equated(conjunct: &Expr) -> Vec<(&Expr, &Expr)> {
    let mut pairs = Vec::new();
    if let Expr::BinaryOp { left, op: BinaryOperator::Eq, right } = unnest(conjunct) {
        fields(left, right, &mut pairs);
    }
    pairs
}

/// Appends the pairs of fields comparing `left` with `right` compares,
/// through rows of rows.
fn fields<'e>(left: &'e Expr, right: &'e Expr, pairs: &mut Vec<(&'e Expr, &'e Expr)>) {
    match (unnest(left), unnest(right)) {
        (Expr::Tuple(lefts), Expr::Tuple(rights)) if lefts.len() == rights.len() => {
            for (left, right) in lefts.iter().zip(rights) {
                fields(left, right, pairs);
            }
        }
        _ => pairs.push((left, right)),
    }
}

/// The stored name of the column `expression` names under parentheses, bare
/// or qualified.
fn stored_name(expression: &Expr) -> Option<Cow<'_, str>> {
    let name = match unnest(expression) {
        Expr::Identifier(name) => name,
        Expr::CompoundIdentifier(parts) => parts.last()?,
        _ => return None,
    };
    Some(normalize_identifier(&name.value, name.quote_style.is_some()))
}

/// The text of an untyped string literal.
pub(crate) fn string_value(value: &Value) -> Option<&str> {
    match value {
        Value::SingleQuotedString(text)
        | Value::EscapedStringLiteral(text)
        | Value::UnicodeStringLiteral(text) => Some(text),
        Value::DollarQuotedString(quoted) => Some(&quoted.value),
        _ => None,
    }
}

/// The arguments `call` passes, when it passes each positionally, with no
/// `DISTINCT`, `ORDER BY` or other clause among them.
fn listed_arguments(call: &Function) -> Option<Vec<&Expr>> {
    let FunctionArguments::List(list) = &call.args else {
        return None;
    };
    if list.duplicate_treatment.is_some() || !list.clauses.is_empty() {
        return None;
    }
    list.args
        .iter()
        .map(|argument| {
            match argument {
                FunctionArg::Unnamed(FunctionArgExpr::Expr(value)) => Some(value),
                _ => None,
            }
        })
        .collect()
}

/// Whether each row the `FROM` and filters of `select` leave yields at
/// most one row, with no grouping or `DISTINCT ON` choosing among them.
fn plain(select: &Select) -> bool {
    matches!(select.distinct, None | Some(Distinct::All | Distinct::Distinct))
        && select.select_modifiers.is_none()
        && select.top.is_none()
        && select.exclude.is_none()
        && select.into.is_none()
        && select.lateral_views.is_empty()
        && select.prewhere.is_none()
        && select.connect_by.is_empty()
        && matches!(&select.group_by, GroupByExpr::Expressions(grouped, modifiers) if grouped.is_empty() && modifiers.is_empty())
        && select.cluster_by.is_empty()
        && select.distribute_by.is_empty()
        && select.sort_by.is_empty()
        && select.having.is_none()
        && select.named_window.is_empty()
        && select.qualify.is_none()
        && select.value_table_mode.is_none()
        && select.flavor == SelectFlavor::Standard
}

/// Applies PostgreSQL folding to an identifier.
pub(crate) fn normalize_identifier(value: &str, quoted: bool) -> Cow<'_, str> {
    if quoted || !value.bytes().any(|byte| byte.is_ascii_uppercase()) {
        Cow::Borrowed(value)
    } else {
        Cow::Owned(value.to_ascii_lowercase())
    }
}
