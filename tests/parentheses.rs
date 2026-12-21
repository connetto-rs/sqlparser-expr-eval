//! Stored expressions written with the parentheses their grammar needs.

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
