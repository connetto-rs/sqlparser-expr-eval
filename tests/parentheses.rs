//! Stored expressions written with the parentheses their grammar needs.

use sqlparser::{
    ast::{Query, Statement},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::minimal_parentheses;

#[expect(dead_code, reason = "the parentheses read no context")]
mod common;

use common::parse;

fn assert_minimal(stored: &str, written: &str) {
    assert_eq!(minimal_parentheses(parse(stored)), parse(written), "{stored}");
}

/// Each stored spelling is the one PostgreSQL 18 prints for the written one.
#[test]
fn parentheses_the_grammar_does_not_need_are_dropped() {
    for (stored, written) in [
        ("((author = 1) AND (id > 0))", "author = 1 AND id > 0"),
        ("((author + 1) = id)", "author + 1 = id"),
        ("((new.author = 1))", "new.author = 1"),
        ("(((a = 1) OR (a = 2)) AND (id > 0))", "(a = 1 OR a = 2) AND id > 0"),
        ("((a - b) - c)", "a - b - c"),
        ("(a)::text", "a::text"),
        ("EXISTS (SELECT 1 FROM t WHERE ((x = 1)))", "EXISTS (SELECT 1 FROM t WHERE x = 1)"),
    ] {
        assert_minimal(stored, written);
        assert_minimal(written, written);
    }
}

/// PostgreSQL 18.7 applies `NOT` last in each of these without the pair.
#[test]
fn a_negated_exists_under_another_operator_keeps_its_parentheses() {
    for kept in [
        "(NOT EXISTS (SELECT 1)) IS NULL",
        "(NOT EXISTS (SELECT 1)) = false",
        "(NOT EXISTS (SELECT 1)) IS DISTINCT FROM a",
        "EXISTS (SELECT 1 WHERE (NOT EXISTS (SELECT 2)) IS NULL)",
        "NOT EXISTS (SELECT 1 WHERE (NOT EXISTS (SELECT 2)) IS NULL)",
    ] {
        assert_minimal(kept, kept);
    }
    for (stored, written) in [
        ("(NOT EXISTS (SELECT 1))", "NOT EXISTS (SELECT 1)"),
        ("(NOT EXISTS (SELECT 1)) AND ((a = 1))", "NOT EXISTS (SELECT 1) AND a = 1"),
        ("(a = 1) OR (NOT EXISTS (SELECT 1))", "a = 1 OR NOT EXISTS (SELECT 1)"),
        ("((NOT EXISTS (SELECT 1))) IS NULL", "(NOT EXISTS (SELECT 1)) IS NULL"),
        ("NOT (NOT EXISTS (SELECT 1))", "NOT NOT EXISTS (SELECT 1)"),
    ] {
        assert_minimal(stored, written);
    }
}

fn query(sql: &str) -> Query {
    let statements = Parser::parse_sql(&PostgreSqlDialect {}, sql).expect("parses");
    let [Statement::Query(query)] = statements.as_slice() else {
        panic!("{sql} is one query");
    };
    query.as_ref().clone()
}

/// Each stored body is the one `pg_get_viewdef` prints on PostgreSQL 18 for
/// the written one, and the join PostgreSQL parenthesizes keeps its own pair.
#[test]
fn every_expression_of_a_view_body_drops_the_parentheses_it_does_not_need() {
    for (stored, written) in [
        (
            "SELECT id, val FROM items_rls WHERE (id IN ( SELECT allowed_a.id FROM allowed_a UNION ALL SELECT allowed_b.id FROM allowed_b))",
            "SELECT id, val FROM items_rls WHERE id IN (SELECT allowed_a.id FROM allowed_a UNION ALL SELECT allowed_b.id FROM allowed_b)",
        ),
        (
            "SELECT key, (score * 2) AS doubled FROM base WHERE (score > 0)",
            "SELECT key, score * 2 AS doubled FROM base WHERE score > 0",
        ),
        (
            "SELECT a.x FROM (a JOIN b ON ((a.id = b.id))) GROUP BY (a.x + 1), a.x ORDER BY (a.x + 1)",
            "SELECT a.x FROM (a JOIN b ON a.id = b.id) GROUP BY a.x + 1, a.x ORDER BY a.x + 1",
        ),
        (
            "SELECT ((a + b) * c) AS d FROM (SELECT (x - 1) AS a, b, c FROM t) s",
            "SELECT (a + b) * c AS d FROM (SELECT x - 1 AS a, b, c FROM t) s",
        ),
    ] {
        assert_eq!(minimal_parentheses(query(stored)), query(written), "{stored}");
        assert_eq!(minimal_parentheses(query(written)), query(written), "{written}");
    }
}

#[test]
fn parentheses_that_group_against_precedence_are_kept() {
    for kept in [
        "(a = 1 OR a = 2) AND id > 0",
        "(a + b) * c",
        "a - (b - c)",
        "(a + b)::text",
        "-(a + b)",
        "NOT (a OR b)",
    ] {
        assert_minimal(kept, kept);
    }
}
