//! Spellings PostgreSQL stores alike, written one way.

use core::{convert::Infallible, mem, ops::ControlFlow};

use sqlparser::ast::{
    Expr, InTarget, ObjectName, ObjectNamePart, TableAlias, TableFactor, UnaryOperator, Value,
    VisitorMut,
};
use sqlparser_walk::{WalkMut, walk_mut};

use crate::{builtin_data_type, builtin_type, stored_predicates};

/// `node` with each spelling PostgreSQL stores as another written one way, so
/// that a written expression and the one `pg_get_expr` prints for it compare
/// equal.
///
/// - `NOT (EXISTS (...))` is written `NOT EXISTS (...)`, and `NOT (x IN (SELECT
///   ...))` is written `x NOT IN (SELECT ...)`.
/// - The name of a function called in an expression or in `FROM` is written in
///   lower case, as PostgreSQL folds it, so `COALESCE(k, '')` is written
///   `coalesce(k, '')`. A quoted part of the name keeps its case and quotes.
/// - `x BETWEEN a AND b` is written `((x >= a) AND (x <= b))`, and `x NOT
///   BETWEEN a AND b` is written `((x < a) OR (x > b))`.
/// - `x IN (a, b)` over columns is written `((x = a) OR (x = b))`, and `x NOT
///   IN (a, b)` is written `((x <> a) AND (x <> b))`. Two or more elements that
///   name no column stay one list ahead of the others, as in `((x IN (1, 2)) OR
///   (x = a))`, and a list of such elements alone stays as it is.
/// - `x IS NOT DISTINCT FROM y` is written `(NOT (x IS DISTINCT FROM y))`, and
///   `x IS [NOT] DISTINCT FROM NULL` is written as the null test.
/// - The type of a cast, where it is a built-in one, is written as
///   [`builtin_data_type`] writes it, so `'a'::VARCHAR(3)` is written
///   `'a'::CHARACTER VARYING(3)`.
/// - The alias of an item in `FROM` is written with `AS`, before which every
///   alias parses back.
///
/// A name outside every query, or in a query no expression holds, is read as a
/// column of its own `SELECT` or table. In a subquery only a name qualified by
/// a range of its `FROM` is, and a list whose stored form depends on any other
/// name stays as it is. So does a predicate over row constructors.
///
/// ```
/// use sqlparser::{ast::Expr, dialect::PostgreSqlDialect, parser::Parser};
/// use sqlparser_expr_eval::stored_forms;
///
/// let parse = |sql: &str| -> Result<Expr, sqlparser::parser::ParserError> {
///     Parser::new(&PostgreSqlDialect {}).try_with_sql(sql)?.parse_expr()
/// };
/// let stored = parse("NOT (EXISTS (SELECT 1 FROM docs WHERE LOWER(title) = 'a'))")?;
/// let written = parse("NOT EXISTS (SELECT 1 FROM docs WHERE lower(title) = 'a')")?;
/// assert_eq!(stored_forms(stored), written);
///
/// let range = stored_forms(parse("price BETWEEN low AND high")?);
/// assert_eq!(range.to_string(), "((price >= low) AND (price <= high))");
/// # Ok::<(), sqlparser::parser::ParserError>(())
/// ```
#[must_use]
pub fn stored_forms<N: WalkMut>(mut node: N) -> N {
    stored_predicates::compare(&mut node);
    respell(&mut node);
    node
}

/// Writes each `NOT (EXISTS (...))`, `NOT (x IN (SELECT ...))`, function name,
/// cast type and range alias in `node` as [`stored_forms`] does.
pub(crate) fn respell<N: WalkMut>(node: &mut N) {
    let _ = walk_mut(node, &mut Forms);
}

/// Rewrites each expression and each item in `FROM`.
struct Forms;

impl VisitorMut for Forms {
    type Break = Infallible;

    fn post_visit_table_factor(&mut self, factor: &mut TableFactor) -> ControlFlow<Infallible> {
        if let TableFactor::Table { name, args: Some(_), .. } | TableFactor::Function { name, .. } =
            factor
        {
            fold(name);
        }
        if let Some(alias) = range_alias(factor) {
            alias.explicit = true;
        }
        ControlFlow::Continue(())
    }

    fn post_visit_expr(&mut self, node: &mut Expr) -> ControlFlow<Infallible> {
        match node {
            Expr::Function(call) => fold(&mut call.name),
            Expr::Cast { data_type, .. } => {
                if let Some(builtin) = builtin_type(data_type) {
                    *data_type = builtin_data_type(builtin);
                }
            }
            _ => negate_subquery(node),
        }
        ControlFlow::Continue(())
    }
}

/// The alias `factor` gives its range.
fn range_alias(factor: &mut TableFactor) -> Option<&mut TableAlias> {
    match factor {
        TableFactor::Table { alias, .. }
        | TableFactor::Derived { alias, .. }
        | TableFactor::TableFunction { alias, .. }
        | TableFactor::Function { alias, .. }
        | TableFactor::UNNEST { alias, .. }
        | TableFactor::JsonTable { alias, .. }
        | TableFactor::OpenJsonTable { alias, .. }
        | TableFactor::NestedJoin { alias, .. }
        | TableFactor::Pivot { alias, .. }
        | TableFactor::Unpivot { alias, .. }
        | TableFactor::MatchRecognize { alias, .. }
        | TableFactor::XmlTable { alias, .. }
        | TableFactor::SemanticView { alias, .. } => alias.as_mut(),
        TableFactor::UnpivotExpr { .. } => None,
    }
}

/// Writes `expression`, a `NOT` over an `EXISTS` or an `IN` over a subquery, as
/// the negated `EXISTS` or `IN`.
pub(crate) fn negate_subquery(expression: &mut Expr) {
    let Expr::UnaryOp { op: UnaryOperator::Not, expr } = expression else { return };
    let mut operand = expr.as_mut();
    while let Expr::Nested(inner) = operand {
        operand = inner;
    }
    if let Expr::Exists { negated: negated @ false, .. }
    | Expr::In { target: InTarget::Subquery(_), negated: negated @ false, .. } = operand
    {
        *negated = true;
        *expression = mem::replace(operand, Expr::Value(Value::Null.into()));
    }
}

/// Writes each unquoted part of `name` as PostgreSQL folds it.
fn fold(name: &mut ObjectName) {
    for part in &mut name.0 {
        if let ObjectNamePart::Identifier(part) = part
            && part.quote_style.is_none()
        {
            part.value.make_ascii_lowercase();
        }
    }
}
