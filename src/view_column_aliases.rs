//! View bodies read back under the view's output column names.

use core::{convert::Infallible, mem, ops::ControlFlow};

use sqlparser::ast::{
    Distinct, Expr, GroupByExpr, OrderBy, OrderByKind, Query, Select, SelectItem, SetExpr, Value,
};
use sqlparser_walk::walk_expressions;

use crate::literal_casts::folded;

/// `body` without each output alias that gives the column at its position the
/// name `columns` holds for it, the output column names of the view whose body
/// it is as PostgreSQL stores them.
///
/// PostgreSQL stores the name of each output column of a view body as an alias
/// wherever its expression would name the column otherwise, so `CREATE VIEW
/// named_docs (identifier) AS SELECT id FROM docs` and `CREATE VIEW named_docs
/// AS SELECT id AS identifier FROM docs` both store `SELECT id AS identifier
/// FROM docs`. Every branch of the body's set operation drops such an alias. An
/// alias stays where a bare name in `ORDER BY`, `GROUP BY` or `DISTINCT ON`
/// spells it, as such a name may read the alias, and so do the aliases after a
/// wildcard and those of the queries the body nests.
///
/// ```
/// use sqlparser::{
///     ast::{Query, Statement},
///     dialect::PostgreSqlDialect,
///     parser::{Parser, ParserError},
/// };
/// use sqlparser_expr_eval::view_column_aliases;
///
/// let parse = |sql: &str| -> Result<Query, ParserError> {
///     match Parser::parse_sql(&PostgreSqlDialect {}, sql)?.pop() {
///         Some(Statement::Query(query)) => Ok(*query),
///         _ => unreachable!("{sql} is a query"),
///     }
/// };
/// let stored = parse(r#"SELECT id AS identifier, dept AS "Department" FROM docs"#)?;
/// assert_eq!(
///     view_column_aliases(stored, &["identifier", "Department"]),
///     parse("SELECT id, dept FROM docs")?
/// );
/// # Ok::<(), ParserError>(())
/// ```
#[must_use]
pub fn view_column_aliases<S: AsRef<str>>(mut body: Query, columns: &[S]) -> Query {
    let mut read = vec![false; columns.len()];
    read_in_query(&body, columns, &mut read);
    drop_in_branches(&mut body.body, columns, &read);
    body
}

/// Marks in `read` each of `columns` a bare name in an ordering, grouping or
/// `DISTINCT ON` of `query` spells.
fn read_in_query<S: AsRef<str>>(query: &Query, columns: &[S], read: &mut [bool]) {
    if let Some(OrderBy { kind: OrderByKind::Expressions(items), .. }) = &query.order_by {
        for item in items {
            read_in(&item.expr, columns, read);
        }
    }
    read_in_branches(&query.body, columns, read);
}

fn read_in_branches<S: AsRef<str>>(set: &SetExpr, columns: &[S], read: &mut [bool]) {
    match set {
        SetExpr::Select(select) => {
            if let GroupByExpr::Expressions(expressions, _) = &select.group_by {
                for expression in expressions {
                    read_in(expression, columns, read);
                }
            }
            if let Some(Distinct::On(expressions)) = &select.distinct {
                for expression in expressions {
                    read_in(expression, columns, read);
                }
            }
        }
        SetExpr::SetOperation { left, right, .. } => {
            read_in_branches(left, columns, read);
            read_in_branches(right, columns, read);
        }
        SetExpr::Query(query) => read_in_query(query, columns, read),
        _ => {}
    }
}

fn read_in<S: AsRef<str>>(expression: &Expr, columns: &[S], read: &mut [bool]) {
    let _: ControlFlow<Infallible> = walk_expressions(expression, |node| {
        if let Expr::Identifier(name) = node {
            let name = folded(name);
            for (column, seen) in columns.iter().zip(read.iter_mut()) {
                *seen |= column.as_ref() == name;
            }
        }
        ControlFlow::Continue(())
    });
}

fn drop_in_branches<S: AsRef<str>>(set: &mut SetExpr, columns: &[S], read: &[bool]) {
    match set {
        SetExpr::Select(select) => drop_in_select(select, columns, read),
        SetExpr::SetOperation { left, right, .. } => {
            drop_in_branches(left, columns, read);
            drop_in_branches(right, columns, read);
        }
        SetExpr::Query(query) => drop_in_branches(&mut query.body, columns, read),
        _ => {}
    }
}

fn drop_in_select<S: AsRef<str>>(select: &mut Select, columns: &[S], read: &[bool]) {
    for ((item, column), &seen) in select.projection.iter_mut().zip(columns).zip(read) {
        match item {
            SelectItem::ExprWithAlias { expr, alias } => {
                if !seen && folded(alias) == column.as_ref() {
                    let expr = mem::replace(expr, Expr::Value(Value::Null.into()));
                    *item = SelectItem::UnnamedExpr(expr);
                }
            }
            SelectItem::UnnamedExpr(_) => {}
            _ => break,
        }
    }
}
