//! View bodies read back under the view's output column names.

use sqlparser::{
    ast::{Query, Statement},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::view_column_aliases;

fn query(sql: &str) -> Query {
    let statements = Parser::parse_sql(&PostgreSqlDialect {}, sql).expect("parses");
    let [Statement::Query(query)] = statements.as_slice() else {
        panic!("{sql} is one query");
    };
    query.as_ref().clone()
}

fn assert_read(names: &[&str], stored: &str, written: &str) {
    assert_eq!(view_column_aliases(query(stored), names), query(written), "{stored}");
}

/// Each stored body and its output column names are the ones PostgreSQL 18
/// stores for a view written with the written body and a column list, or with
/// the written body's aliases in place of the list.
#[test]
fn an_alias_giving_the_stored_name_at_its_position_is_dropped() {
    for (names, stored, written) in [
        (
            &["identifier", "Department"][..],
            "SELECT id AS identifier, dept AS \"Department\" FROM docs",
            "SELECT id, dept FROM docs",
        ),
        (&["identifier"], "SELECT id AS identifier, dept FROM docs", "SELECT id, dept FROM docs"),
        (&["id", "d"], "SELECT id, dept AS d FROM docs", "SELECT id, dept FROM docs"),
        (&["upper"], "SELECT id AS upper FROM docs", "SELECT id FROM docs"),
        (&["n"], "SELECT count(*) AS n FROM docs", "SELECT count(*) FROM docs"),
        (
            &["a", "b"],
            "SELECT docs.id AS a, docs.dept AS b FROM docs \
             UNION SELECT docs.id AS a, docs.owner AS b FROM docs",
            "SELECT docs.id, docs.dept FROM docs UNION SELECT docs.id, docs.owner FROM docs",
        ),
        (
            &["a"],
            "(SELECT docs.id AS a FROM docs LIMIT 1) UNION SELECT docs.id AS a FROM docs",
            "(SELECT docs.id FROM docs LIMIT 1) UNION SELECT docs.id FROM docs",
        ),
        (
            &["a"],
            "SELECT docs.id AS a FROM docs UNION SELECT docs.id AS a FROM docs ORDER BY 1",
            "SELECT docs.id FROM docs UNION SELECT docs.id FROM docs ORDER BY 1",
        ),
        (
            &["a"],
            "SELECT (id + 1) AS a FROM docs GROUP BY (id + 1) ORDER BY (id + 1)",
            "SELECT (id + 1) FROM docs GROUP BY (id + 1) ORDER BY (id + 1)",
        ),
        (
            &["x"],
            "SELECT id AS x FROM (SELECT docs.id AS x FROM docs) d",
            "SELECT id FROM (SELECT docs.id AS x FROM docs) d",
        ),
        (
            &["a"],
            "WITH c AS (SELECT docs.id AS a FROM docs) SELECT id AS a FROM c",
            "WITH c AS (SELECT docs.id AS a FROM docs) SELECT id FROM c",
        ),
        (&["a"], "VALUES (1)", "VALUES (1)"),
    ] {
        assert_read(names, stored, written);
        assert_read(names, written, written);
    }
}

/// `GROUP BY ALL` groups by each output expression that holds no aggregate and
/// reads no name.
#[test]
fn grouping_by_all_reads_no_alias() {
    assert_read(
        &["a"],
        "SELECT id AS a FROM docs GROUP BY ALL",
        "SELECT id FROM docs GROUP BY ALL",
    );
}

/// Without the alias each of these names its column otherwise or reads another
/// column where the alias stood.
#[test]
fn an_alias_the_names_do_not_give_stays() {
    for (names, body) in [
        (&["a"][..], "SELECT id AS b FROM docs"),
        (&["Department"], "SELECT dept AS department FROM docs"),
        (&["department"], "SELECT dept AS \"Department\" FROM docs"),
        (&["a", "b"], "SELECT *, dept AS b FROM docs"),
        (&["a", "b"], "SELECT docs.*, dept AS b FROM docs"),
        (&["a"], "SELECT id + 1 AS a FROM docs ORDER BY a"),
        (&["a"], "SELECT id + 1 AS a FROM docs GROUP BY a"),
        (&["a"], "SELECT DISTINCT ON (a) id + 1 AS a FROM docs"),
        (&["a"], "SELECT id AS a FROM docs UNION SELECT id FROM docs ORDER BY a"),
    ] {
        assert_read(names, body, body);
    }
}
