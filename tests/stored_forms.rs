//! Spellings PostgreSQL stores alike read as one.

use sqlparser::{
    ast::{Query, Statement},
    dialect::{Dialect, PostgreSqlDialect, SnowflakeDialect},
    parser::Parser,
};
use sqlparser_expr_eval::{Unresolved, bare_literals, minimal_parentheses, stored_forms};

#[expect(dead_code, reason = "the forms read no context")]
mod common;

use common::parse;

fn query(dialect: &dyn Dialect, sql: &str) -> Query {
    let statements = Parser::parse_sql(dialect, sql).expect("parses");
    let [Statement::Query(query)] = statements.as_slice() else {
        panic!("{sql} is one query");
    };
    query.as_ref().clone()
}

fn assert_forms(spelled: &str, read: &str) {
    assert_eq!(stored_forms(parse(spelled)), parse(read), "{spelled}");
    assert_eq!(bare_literals(parse(spelled), None, &mut Unresolved), Ok(parse(read)), "{spelled}");
}

/// PostgreSQL 18.7 prints each first spelling for the second.
#[test]
fn a_stored_not_exists_reads_as_the_written_one() {
    for (stored, written) in [
        ("NOT (EXISTS (SELECT 1 FROM e))", "NOT EXISTS (SELECT 1 FROM e)"),
        ("NOT ((EXISTS (SELECT 1 FROM e)))", "NOT EXISTS (SELECT 1 FROM e)"),
        ("(o > 0) AND (NOT (EXISTS (SELECT 1)))", "(o > 0) AND (NOT EXISTS (SELECT 1))"),
        ("NOT (NOT (EXISTS (SELECT 1)))", "NOT (NOT EXISTS (SELECT 1))"),
        ("(NOT (EXISTS (SELECT 1))) IS NULL", "(NOT EXISTS (SELECT 1)) IS NULL"),
        (
            "EXISTS (SELECT 1 FROM e WHERE NOT (EXISTS (SELECT 1 FROM f)))",
            "EXISTS (SELECT 1 FROM e WHERE NOT EXISTS (SELECT 1 FROM f))",
        ),
    ] {
        assert_forms(stored, written);
    }
}

/// PostgreSQL 18.7 stores none of these as the negation of an `EXISTS`.
#[test]
fn a_not_over_more_than_an_exists_stays() {
    for kept in [
        "EXISTS (SELECT 1)",
        "NOT ((EXISTS (SELECT 1)) = true)",
        "NOT ((EXISTS (SELECT 1)) IS NULL)",
        "NOT (EXISTS (SELECT 1) AND a)",
        "NOT (a)",
        "- (a)",
    ] {
        assert_forms(kept, kept);
    }
}

/// PostgreSQL 18.7 runs the same function for both spellings of each pair.
#[test]
fn an_unquoted_function_name_reads_in_lower_case() {
    for (spelled, read) in [
        ("COALESCE(k, '')", "coalesce(k, '')"),
        ("Greatest(LEAST(o, 1), NullIf(o, 1))", "greatest(least(o, 1), nullif(o, 1))"),
        ("CURRENT_USER", "current_user"),
        ("S.F(o)", "s.f(o)"),
        ("\"S\".F(o)", "\"S\".f(o)"),
        ("ÉTÉ(k)", "ÉtÉ(k)"),
        (
            "(SELECT SUM(id) FILTER (WHERE LOWER(k) = 'A') FROM e)",
            "(SELECT sum(id) FILTER (WHERE lower(k) = 'A') FROM e)",
        ),
        (
            "o IN (SELECT Srf.X FROM S.SRF(ABS(1)) AS Srf(X))",
            "o IN (SELECT Srf.X FROM s.srf(abs(1)) AS Srf(X))",
        ),
        ("EXISTS (SELECT 1 FROM LATERAL SRF(1))", "EXISTS (SELECT 1 FROM LATERAL srf(1))"),
    ] {
        assert_forms(spelled, read);
    }
}

/// On PostgreSQL 18.7 `"MixedCase"(k)` and `MixedCase(k)` run two functions.
#[test]
fn a_quoted_function_name_and_any_other_name_keep_their_case() {
    for kept in [
        "\"MixedCase\"(k)",
        "\"S\".f(K)",
        "K = 'A'",
        "EXISTS (SELECT K AS Total FROM Docs AS D)",
        "EXISTS (SELECT 1 FROM \"Srf\"(1))",
        "EXISTS (SELECT 1 FROM LATERAL \"Srf\"(1))",
    ] {
        assert_forms(kept, kept);
    }
}

#[test]
fn every_expression_of_a_query_reads_alike() {
    assert_eq!(
        stored_forms(query(
            &PostgreSqlDialect {},
            "SELECT COALESCE(k, '') FROM d WHERE NOT (EXISTS (SELECT 1 FROM e)) ORDER BY LOWER(k)"
        )),
        query(
            &PostgreSqlDialect {},
            "SELECT coalesce(k, '') FROM d WHERE NOT EXISTS (SELECT 1 FROM e) ORDER BY lower(k)"
        )
    );
}

/// PostgreSQL 18.7 stores `NOT EXISTS (SELECT 1) IS NULL` as
/// `NOT ((EXISTS (SELECT 1)) IS NULL)`, so the pair around the negated
/// `EXISTS` holds the meaning.
#[test]
fn a_negated_exists_that_is_an_operand_keeps_its_parentheses() {
    let written = parse("(NOT EXISTS (SELECT 1)) IS NULL");
    assert_eq!(
        minimal_parentheses(stored_forms(parse("((NOT (EXISTS (SELECT 1))) IS NULL)"))),
        written
    );
}

#[test]
fn a_name_part_a_function_computes_stays() {
    let read = |sql| query(&SnowflakeDialect {}, sql);
    assert_eq!(
        stored_forms(read("SELECT * FROM IDENTIFIER('App').Listed(1)")),
        read("SELECT * FROM IDENTIFIER('App').listed(1)")
    );
}
