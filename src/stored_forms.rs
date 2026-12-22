//! Spellings PostgreSQL stores alike, written one way.

use core::{convert::Infallible, mem, ops::ControlFlow};

use sqlparser::ast::{
    Expr, ObjectName, ObjectNamePart, TableFactor, UnaryOperator, Value, VisitorMut,
};
use sqlparser_walk::{WalkMut, walk_mut};

/// `node` with each spelling PostgreSQL stores as another written one way, so
/// that a written expression and the one `pg_get_expr` prints for it compare
/// equal.
///
/// - `NOT (EXISTS (...))` is written `NOT EXISTS (...)`.
/// - The name of a function called in an expression or in `FROM` is written in
///   lower case, as PostgreSQL folds it, so `COALESCE(k, '')` is written
///   `coalesce(k, '')`. A quoted part of the name keeps its case and quotes.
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
/// # Ok::<(), sqlparser::parser::ParserError>(())
/// ```
#[must_use]
pub fn stored_forms<N: WalkMut>(mut node: N) -> N {
    let _ = walk_mut(&mut node, &mut Forms);
    node
}

/// Rewrites each expression and each function in `FROM`.
struct Forms;

impl VisitorMut for Forms {
    type Break = Infallible;

    fn post_visit_table_factor(&mut self, factor: &mut TableFactor) -> ControlFlow<Infallible> {
        if let TableFactor::Table { name, args: Some(_), .. } | TableFactor::Function { name, .. } =
            factor
        {
            fold(name);
        }
        ControlFlow::Continue(())
    }

    fn post_visit_expr(&mut self, node: &mut Expr) -> ControlFlow<Infallible> {
        if let Expr::Function(call) = node {
            fold(&mut call.name);
        } else {
            negate_exists(node);
        }
        ControlFlow::Continue(())
    }
}

/// Writes `expression`, a `NOT` over a parenthesized `EXISTS`, as the negated
/// `EXISTS`.
pub(crate) fn negate_exists(expression: &mut Expr) {
    let Expr::UnaryOp { op: UnaryOperator::Not, expr } = expression else { return };
    let mut operand = expr.as_mut();
    while let Expr::Nested(inner) = operand {
        operand = inner;
    }
    if let Expr::Exists { negated: negated @ false, .. } = operand {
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
