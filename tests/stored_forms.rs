//! Spellings PostgreSQL stores alike read as one.

use sql_values::postgres::BuiltinType;
use sqlparser::{
    ast::{Query, Statement},
    dialect::{Dialect, PostgreSqlDialect, RedshiftSqlDialect, SQLiteDialect, SnowflakeDialect},
    parser::Parser,
};
use sqlparser_expr_eval::{Type, Unresolved, bare_literals, minimal_parentheses, stored_forms};

#[expect(dead_code, reason = "the forms read no callee")]
mod common;

use common::{Ctx, column, parse};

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

/// Asserts that `written` reads as `stored`, up to the parentheses its SQL
/// needs none of, and that the result reads as itself.
fn assert_stored(written: &str, stored: &str) {
    let read = minimal_parentheses(stored_forms(parse(written)));
    assert_eq!(read, minimal_parentheses(stored_forms(parse(stored))), "{written}");
    assert_eq!(read, minimal_parentheses(parse(stored)), "{written} reads as stored");
    assert_eq!(parse(&read.to_string()), read, "{written} parses back");
}

/// PostgreSQL 18.7 prints each second spelling for the first.
#[test]
fn a_range_reads_as_the_two_comparisons_postgresql_stores() {
    for (written, stored) in [
        ("first BETWEEN second AND third", "((first >= second) AND (first <= third))"),
        ("first NOT BETWEEN second AND third", "((first < second) OR (first > third))"),
        ("NOT first BETWEEN second AND third", "(NOT ((first >= second) AND (first <= third)))"),
        ("first BETWEEN 1 AND 10", "((first >= 1) AND (first <= 10))"),
        (
            "flag AND first BETWEEN 1 AND 10 AND other",
            "(flag AND ((first >= 1) AND (first <= 10)) AND other)",
        ),
        (
            "flag OR first NOT BETWEEN 1 AND 10 OR other",
            "(flag OR ((first < 1) OR (first > 10)) OR other)",
        ),
        (
            "first + 1 BETWEEN second AND third",
            "(((first + 1) >= second) AND ((first + 1) <= third))",
        ),
        (
            "flag BETWEEN (first = second) AND (first < third)",
            "((flag >= (first = second)) AND (flag <= (first < third)))",
        ),
        ("(first BETWEEN 1 AND 2) IS NULL", "(((first >= 1) AND (first <= 2)) IS NULL)"),
        (
            "first BETWEEN second AND third AND first BETWEEN 1 AND 2",
            "(((first >= second) AND (first <= third)) AND ((first >= 1) AND (first <= 2)))",
        ),
    ] {
        assert_stored(written, stored);
    }
}

/// PostgreSQL 18.7 prints each second spelling for the first.
#[test]
fn a_list_over_columns_reads_as_the_comparisons_postgresql_stores() {
    for (written, stored) in [
        ("first IN (second, third)", "((first = second) OR (first = third))"),
        ("first NOT IN (second, third)", "((first <> second) AND (first <> third))"),
        ("NOT first IN (second, third)", "(NOT ((first = second) OR (first = third)))"),
        ("first IN (second)", "(first = second)"),
        ("first NOT IN (second)", "(first <> second)"),
        ("first IN (1)", "(first = 1)"),
        ("first IN (1, second)", "((first = 1) OR (first = second))"),
        ("first IN (second, 1)", "((first = second) OR (first = 1))"),
        ("first IN (abs(second), 2)", "((first = abs(second)) OR (first = 2))"),
        ("(first) IN ((second), 2)", "((first = second) OR (first = 2))"),
        ("first IN (1+1, 2+second)", "((first = (1 + 1)) OR (first = (2 + second)))"),
        ("flag IN (first = second, other)", "((flag = (first = second)) OR (flag = other))"),
        (
            "flag OR (first IN (second, third) OR other)",
            "(flag OR (((first = second) OR (first = third)) OR other))",
        ),
        ("(first NOT IN (second, 2)) IS NULL", "(((first <> second) AND (first <> 2)) IS NULL)"),
        ("a IN (b, (SELECT max(x) FROM m))", "((a = b) OR (a = (SELECT max(x) FROM m)))"),
        ("a IN (b + (SELECT max(x) FROM m), c)", "((a = (b + (SELECT max(x) FROM m))) OR (a = c))"),
    ] {
        assert_stored(written, stored);
    }
}

/// PostgreSQL 18.7 stores the elements naming no column first, as one array
/// `x IN (1, 2)` is stored as.
#[test]
fn the_elements_naming_no_column_stay_one_list() {
    for (written, read) in [
        ("first IN (1, 2, second)", "(first IN (1, 2)) OR (first = second)"),
        ("first IN (1, second, 2)", "(first IN (1, 2)) OR (first = second)"),
        (
            "first IN (second, 1, 2, third)",
            "((first IN (1, 2)) OR (first = second)) OR (first = third)",
        ),
        (
            "first NOT IN (1, 2, second, third)",
            "((first NOT IN (1, 2)) AND (first <> second)) AND (first <> third)",
        ),
    ] {
        assert_stored(written, read);
    }
}

/// PostgreSQL 18.7 prints each second spelling for the first.
#[test]
fn a_null_safe_equality_reads_as_the_negation_postgresql_stores() {
    for (written, stored) in [
        ("first IS NOT DISTINCT FROM second", "(NOT (first IS DISTINCT FROM second))"),
        ("NOT first IS NOT DISTINCT FROM second", "(NOT (NOT (first IS DISTINCT FROM second)))"),
        (
            "(first IS NOT DISTINCT FROM second) IS NULL",
            "((NOT (first IS DISTINCT FROM second)) IS NULL)",
        ),
        (
            "first IS NOT DISTINCT FROM second AND flag",
            "((NOT (first IS DISTINCT FROM second)) AND flag)",
        ),
        (
            "flag IS NOT DISTINCT FROM first BETWEEN 1 AND 2",
            "(NOT (flag IS DISTINCT FROM ((first >= 1) AND (first <= 2))))",
        ),
        ("first IS NOT DISTINCT FROM NULL", "(first IS NULL)"),
        ("(NULL) IS NOT DISTINCT FROM first", "(first IS NULL)"),
        ("first IS DISTINCT FROM NULL", "(first IS NOT NULL)"),
        ("first IS DISTINCT FROM second", "(first IS DISTINCT FROM second)"),
    ] {
        assert_stored(written, stored);
    }
}

/// PostgreSQL 18.7 prints each second spelling for the first.
#[test]
fn a_predicate_beside_a_comparison_reads_as_postgresql_stores_it() {
    for comparison in ["=", "<>", "<", ">", "<=", ">="] {
        for (condition, stored) in [
            ("first BETWEEN second AND third", "((first >= second) AND (first <= third))"),
            ("first NOT BETWEEN second AND third", "((first < second) OR (first > third))"),
            ("first IN (second, third)", "((first = second) OR (first = third))"),
            ("first NOT IN (second, third)", "((first <> second) AND (first <> third))"),
        ] {
            assert_stored(
                &format!("flag {comparison} {condition}"),
                &format!("(flag {comparison} {stored})"),
            );
            assert_stored(
                &format!("{condition} {comparison} flag"),
                &format!("({stored} {comparison} flag)"),
            );
        }
        assert_stored(
            &format!("flag IS NOT DISTINCT FROM other {comparison} last"),
            &format!("(NOT (flag IS DISTINCT FROM (other {comparison} last)))"),
        );
        assert_stored(
            &format!("flag {comparison} other IS NOT DISTINCT FROM last"),
            &format!("(NOT ((flag {comparison} other) IS DISTINCT FROM last))"),
        );
    }
}

/// PostgreSQL 18.7 stores each list of an outer column's names as an array,
/// and each list of the `SELECT`'s own as comparisons.
#[test]
fn a_nested_list_reads_as_comparisons_over_the_columns_of_its_own_select() {
    for (written, stored) in [
        ("m.x IN (m.y, m.id)", "((m.x = m.y) OR (m.x = m.id))"),
        ("m.x IN (public.m.y, m.id)", "((m.x = public.m.y) OR (m.x = m.id))"),
        (
            "m.x IN (M.y, n.id, s.z, f.v, q.w, j.k, u.e)",
            "m.x = M.y OR m.x = n.id OR m.x = s.z OR m.x = f.v OR m.x = q.w OR m.x = j.k OR m.x = u.e",
        ),
        ("m.x IN (other.w, b.k)", "m.x IN (other.w, b.k)"),
        ("m.x IN (m.y, t.k)", "m.x = m.y OR m.x = t.k"),
        ("m.x IN (m.y, docs.a)", "((m.x = m.y) OR (m.x = docs.a))"),
        ("x IN (y, a)", "x IN (y, a)"),
        ("m.user_id IN (docs.owner, docs.editor)", "m.user_id IN (docs.owner, docs.editor)"),
        ("m.x IN (m.y, docs.a, docs.b)", "m.x IN (m.y, docs.a, docs.b)"),
        ("x IN (y)", "x = y"),
    ] {
        let nested = |condition: &str| {
            format!(
                "EXISTS (SELECT 1 FROM m, (other AS q JOIN n ON true) JOIN (SELECT 1 AS z) AS s \
                 ON true, LATERAL f(1), (a CROSS JOIN b) AS j, unnest(ARRAY[1]) AS u(e), \
                 XMLTABLE('/r' PASSING '<r/>' COLUMNS k INT) AS t WHERE {condition})"
            )
        };
        assert_stored(&nested(written), &nested(stored));
    }
}

/// PostgreSQL 18.7 stores the lists of each query so.
#[test]
fn a_bare_name_reads_as_a_column_where_no_query_encloses_its_own() {
    for (written, stored) in [
        ("SELECT x FROM m WHERE x IN (y, z)", "SELECT x FROM m WHERE x = y OR x = z"),
        ("SELECT x FROM m ORDER BY x IN (y, z)", "SELECT x FROM m ORDER BY x = y OR x = z"),
        (
            "WITH c AS (SELECT x FROM m WHERE x IN (y, z)) SELECT x FROM c",
            "WITH c AS (SELECT x FROM m WHERE x = y OR x = z) SELECT x FROM c",
        ),
        (
            "SELECT x FROM (SELECT x FROM m WHERE x IN (y, z)) s",
            "SELECT x FROM (SELECT x FROM m WHERE x = y OR x = z) AS s",
        ),
        (
            "SELECT x FROM m WHERE x IN (y, z) UNION SELECT x FROM n WHERE n.x IN (n.y, z)",
            "SELECT x FROM m WHERE x = y OR x = z UNION SELECT x FROM n WHERE n.x = n.y OR n.x = z",
        ),
        (
            "SELECT 1 FROM s, LATERAL (SELECT 1 FROM m WHERE x IN (y, z) OR m.x IN (m.y, m.z)) l",
            "SELECT 1 FROM s, LATERAL (SELECT 1 FROM m WHERE x IN (y, z) OR (m.x = m.y OR m.x = m.z)) AS l",
        ),
        (
            "SELECT 1 FROM s, LATERAL (SELECT 1 FROM (SELECT 1 FROM m WHERE x IN (y, z)) t) l",
            "SELECT 1 FROM s, LATERAL (SELECT 1 FROM (SELECT 1 FROM m WHERE x IN (y, z)) AS t) AS l",
        ),
    ] {
        let read = |sql| minimal_parentheses(stored_forms(query(&PostgreSqlDialect {}, sql)));
        assert_eq!(read(written), query(&PostgreSqlDialect {}, stored), "{written}");
    }
}

/// PostgreSQL 18.7 stores the first four as arrays and the rows column by
/// column.
#[test]
fn a_list_of_no_column_and_a_row_stay() {
    for kept in [
        "first IN (1, 2)",
        "first NOT IN (1, 2)",
        "first IN (1 + 1, 2)",
        "k IN (current_user, current_schema)",
        "first IN (SELECT x FROM m)",
        "first = ANY (ARRAY[second, third])",
        "(first, second) IN ((second, third), (3, 4))",
        "row(first) IN (row(1), row(second))",
        "(first, second) IS NOT DISTINCT FROM (1, 2)",
        "(first, second) IS DISTINCT FROM (1, 2)",
        "(first, second) BETWEEN (1, 2) AND (3, 4)",
    ] {
        assert_eq!(stored_forms(parse(kept)), parse(kept), "{kept}");
    }
}

#[test]
fn an_empty_list_stays() {
    let read = |sql| query(&SQLiteDialect {}, sql);
    assert_eq!(stored_forms(read("SELECT x IN () FROM m")), read("SELECT x IN () FROM m"));
}

/// PostgreSQL 18.7 prints each second spelling for the first over a `text`
/// column `k`, a `text` column `k2` and a `date` column `dt`.
#[test]
fn the_literals_of_a_written_predicate_read_as_the_stored_ones() {
    let builtin = |ty| column(Type::Builtin(ty), true);
    let read = |sql| {
        let mut table = Ctx::with_columns(vec![
            ("k".to_string(), builtin(BuiltinType::Text)),
            ("k2".to_string(), builtin(BuiltinType::Text)),
            ("dt".to_string(), builtin(BuiltinType::Date)),
        ]);
        minimal_parentheses(bare_literals(parse(sql), None, &mut table).expect("resolves"))
    };
    for (written, stored) in [
        ("k BETWEEN 'a' AND 'b'", "((k >= 'a'::text) AND (k <= 'b'::text))"),
        (
            "dt NOT BETWEEN '2020-01-01'::date AND '2020-02-01'",
            "((dt < '2020-01-01'::date) OR (dt > '2020-02-01'::date))",
        ),
        ("k IN ('a')", "(k = 'a'::text)"),
        ("k IN ('a'::text, k2)", "((k = 'a'::text) OR (k = k2))"),
        ("k IN ('a', k2, 'b')", "((k = ANY (ARRAY['a'::text, 'b'::text])) OR (k = k2))"),
        ("k IS NOT DISTINCT FROM 'a'", "(NOT (k IS DISTINCT FROM 'a'::text))"),
    ] {
        assert_eq!(read(written), read(stored), "{written}");
        assert!(!read(stored).to_string().contains("::"), "{stored}");
    }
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

/// PostgreSQL 18.7 prints each second spelling for the first.
#[test]
fn the_built_in_type_of_a_cast_reads_as_postgresql_prints_it() {
    for (written, stored) in [
        ("'write'::VARCHAR(3)", "'write'::character varying(3)"),
        ("CAST(k AS VARCHAR(3))", "CAST(k AS character varying(3))"),
        ("k::VARCHAR", "(k)::character varying"),
        ("k::CHAR VARYING(3)", "(k)::character varying(3)"),
        ("k::VARCHAR(3)[]", "(k)::character varying(3)[]"),
        ("k::CHAR", "(k)::character(1)"),
        ("k::NCHAR(3)", "(k)::character(3)"),
        ("k::BPCHAR", "(k)::bpchar"),
        ("k::\"char\"", "(k)::\"char\""),
        ("k::INT", "(k)::integer"),
        ("k::pg_catalog.int4", "(k)::integer"),
        ("a::INT8[][]", "(a)::bigint[]"),
        ("k::BOOL", "(k)::boolean"),
        ("n::DECIMAL(10)", "(n)::numeric(10,0)"),
        ("n::DEC(10,2)", "(n)::numeric(10,2)"),
        ("n::FLOAT(10)", "(n)::real"),
        ("n::FLOAT8", "(n)::double precision"),
        ("ts::TIMESTAMP", "(ts)::timestamp without time zone"),
        ("ts::TIMESTAMPTZ(3)", "(ts)::timestamp(3) with time zone"),
        ("k::TIMESTAMP(9)", "(k)::timestamp(6) without time zone"),
        ("ts::TIMETZ", "(ts)::time with time zone"),
        ("k::INTERVAL DAY TO SECOND(3)", "(k)::interval day to second(3)"),
        ("k::VARBIT(3)", "(k)::bit varying(3)"),
        ("(k::VARCHAR(5))::INT", "((k)::character varying(5))::integer"),
        (
            "EXISTS (SELECT 1 FROM e WHERE k = 'write'::VARCHAR(3))",
            "EXISTS (SELECT 1 FROM e WHERE k = 'write'::character varying(3))",
        ),
    ] {
        assert_stored(written, stored);
        assert_eq!(
            bare_literals(parse(written), None, &mut Unresolved).map(minimal_parentheses),
            Ok(minimal_parentheses(parse(stored))),
            "{written}"
        );
    }
}

/// PostgreSQL 18.7 refuses the last two lengths, and the others name a type of
/// the database.
#[test]
fn a_cast_to_any_other_type_stays() {
    for kept in [
        "k::label",
        "k::public.LABEL",
        "k::\"INT4\"",
        "k::public.int4",
        "k::label[]",
        "k::VARCHAR(0)",
        "k::NUMERIC(2000)",
    ] {
        assert_forms(kept, kept);
    }
}

/// PostgreSQL 18.7 prints each range alias without `AS`.
#[test]
fn a_range_alias_reads_alike_with_and_without_as() {
    for (stored, written) in [
        ("shares earlier", "shares AS earlier"),
        ("shares \"Later\"", "shares AS \"Later\""),
        ("ONLY shares o", "ONLY shares AS o"),
        ("shares o TABLESAMPLE system (10)", "shares AS o TABLESAMPLE system (10)"),
        ("(SELECT id FROM shares s) d", "(SELECT id FROM shares AS s) AS d"),
        ("shares, LATERAL (SELECT 1 AS z) l", "shares, LATERAL (SELECT 1 AS z) AS l"),
        ("srf(1) f(x)", "srf(1) AS f(x)"),
        ("shares, LATERAL srf(1) f(x)", "shares, LATERAL srf(1) AS f(x)"),
        ("unnest(ARRAY[1]) u(e)", "unnest(ARRAY[1]) AS u(e)"),
        (
            "(shares s1 JOIN shares s2 ON (true)) j(p)",
            "(shares AS s1 JOIN shares AS s2 ON (true)) AS j(p)",
        ),
        (
            "XMLTABLE('/r' PASSING '<r/>' COLUMNS k integer) t",
            "XMLTABLE('/r' PASSING '<r/>' COLUMNS k integer) AS t",
        ),
        (
            "JSON_TABLE('{}', '$' COLUMNS (jk integer PATH '$')) jt",
            "JSON_TABLE('{}', '$' COLUMNS (jk integer PATH '$')) AS jt",
        ),
    ] {
        let [stored, written] =
            [stored, written].map(|from| format!("EXISTS (SELECT 1 FROM {from})"));
        assert_ne!(parse(&stored), parse(&written));
        assert_forms(&stored, &written);
        assert_forms(&written, &written);
    }
}

/// PostgreSQL 18.7 stores `shares AS key` as `shares key`, and `AS` lets every
/// name it takes parse back.
#[test]
fn a_range_without_an_alias_and_a_keyword_alias_stay() {
    for kept in [
        "EXISTS (SELECT 1 FROM shares)",
        "EXISTS (SELECT 1 FROM shares AS key, shares AS set, shares AS partition)",
    ] {
        assert_forms(kept, kept);
        assert_eq!(parse(&stored_forms(parse(kept)).to_string()), parse(kept), "{kept}");
    }
}

#[test]
fn an_unpivoted_expression_stays() {
    let read = || query(&RedshiftSqlDialect {}, "SELECT 1 FROM t AS c, UNPIVOT c.items AS v AT k");
    assert_eq!(stored_forms(read()), read());
}

#[test]
fn a_name_part_a_function_computes_stays() {
    let read = |sql| query(&SnowflakeDialect {}, sql);
    assert_eq!(
        stored_forms(read("SELECT * FROM IDENTIFIER('App').Listed(1)")),
        read("SELECT * FROM IDENTIFIER('App').listed(1)")
    );
}

/// PostgreSQL 18.7 prints each first spelling for the second.
#[test]
fn a_stored_not_in_over_a_subquery_reads_as_the_written_one() {
    for (stored, written) in [
        ("NOT (id IN (SELECT e.id FROM e))", "id NOT IN (SELECT e.id FROM e)"),
        ("NOT id IN (SELECT e.id FROM e)", "id NOT IN (SELECT e.id FROM e)"),
        (
            "NOT ((org_id, kind) IN (SELECT c.org_id, c.kind FROM authz.capped_kinds() c))",
            "(org_id, kind) NOT IN (SELECT c.org_id, c.kind FROM authz.capped_kinds() AS c)",
        ),
        ("NOT ((id + 1) IN (SELECT e.id FROM e))", "(id + 1) NOT IN (SELECT e.id FROM e)"),
        ("NOT ((NOT a) IN (SELECT true))", "(NOT a) NOT IN (SELECT true)"),
        ("NOT (NOT (id IN (SELECT 1)))", "NOT (id NOT IN (SELECT 1))"),
        ("(NOT (id IN (SELECT 1))) IS NULL", "(id NOT IN (SELECT 1)) IS NULL"),
        (
            "NOT (id IN (SELECT 1 WHERE (NOT (id IN (SELECT 2)))))",
            "id NOT IN (SELECT 1 WHERE (id NOT IN (SELECT 2)))",
        ),
    ] {
        assert_forms(stored, written);
    }
}

/// On PostgreSQL 18.7 each is stored apart from a `NOT IN` over the subquery.
#[test]
fn a_not_over_more_than_an_in_over_a_subquery_stays() {
    for kept in [
        "id IN (SELECT 1)",
        "NOT ((id IN (SELECT 1)) IS NULL)",
        "NOT (id IN (SELECT 1) AND a)",
        "NOT (id <> ANY (SELECT 1))",
        "NOT (id IN (1, 2))",
    ] {
        assert_forms(kept, kept);
    }
}

/// PostgreSQL 18.7 stores each written spelling as the first one, whose
/// parentheses the `NOT IN` needs none of.
#[test]
fn a_not_in_over_a_subquery_that_is_an_operand_needs_no_parentheses() {
    for (stored, written) in [
        ("((NOT (id IN (SELECT 1))) IS NULL)", "id NOT IN (SELECT 1) IS NULL"),
        ("((NOT (id IN (SELECT 1))) = false)", "id NOT IN (SELECT 1) = false"),
        ("(a = (NOT (id IN (SELECT 1))))", "a = id NOT IN (SELECT 1)"),
        ("(NOT ((id = 1) IN (SELECT true)))", "(id = 1) NOT IN (SELECT true)"),
    ] {
        assert_eq!(minimal_parentheses(stored_forms(parse(stored))), parse(written), "{stored}");
    }
}
