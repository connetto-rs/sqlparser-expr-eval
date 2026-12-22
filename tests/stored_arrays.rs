//! Stored `= ANY (ARRAY[...])` and `<> ALL (ARRAY[...])` written back as the
//! `IN` and `NOT IN` lists PostgreSQL stored them from.

use sql_values::postgres::{BuiltinType, CharLength};
use sqlparser_expr_eval::{
    Callee, CalleeKind, NullInput, NullResult, QueryEvaluation, Rows, Type, Volatility,
    bare_literals, minimal_parentheses,
};

#[expect(dead_code, reason = "the arrays fold no callee")]
mod common;

use common::{Ctx, column, parse};

fn table() -> Ctx {
    let mut context = Ctx::with_columns(
        [
            ("first", BuiltinType::Integer),
            ("second", BuiltinType::Integer),
            ("b", BuiltinType::Bigint),
            ("n", BuiltinType::Numeric(None)),
            ("r", BuiltinType::Real),
            ("d", BuiltinType::DoublePrecision),
            ("k", BuiltinType::Text),
            ("nm", BuiltinType::Name),
            ("v", BuiltinType::Varchar(CharLength::new(10))),
            ("v3", BuiltinType::Varchar(CharLength::new(3))),
            ("c", BuiltinType::Bpchar(CharLength::new(3))),
            ("dt", BuiltinType::Date),
            ("flag", BuiltinType::Boolean),
            ("j", BuiltinType::Jsonb),
            ("ci", BuiltinType::Cidr),
            ("ip", BuiltinType::Inet),
        ]
        .map(|(name, ty)| (name.to_string(), column(Type::Builtin(ty), true)))
        .into(),
    );
    context.columns.push(("m".into(), column(Type::Catalog("mood".into()), true)));
    context.enums.push(("mood".into(), vec!["sad".into(), "ok".into()]));
    for (name, domain, base) in [
        ("dv", "short_text", BuiltinType::Varchar(CharLength::new(4))),
        ("dc", "padded", BuiltinType::Bpchar(CharLength::new(4))),
    ] {
        context.columns.push((name.into(), column(Type::Catalog(domain.into()), true)));
        context.domains.push((domain.into(), Type::Builtin(base)));
    }
    for (name, returns) in [
        ("abs", BuiltinType::Integer),
        ("fb", BuiltinType::Bigint),
        ("fv", BuiltinType::Varchar(None)),
        ("current_setting", BuiltinType::Text),
        ("current_user", BuiltinType::Name),
        ("session_user", BuiltinType::Name),
        ("current_date", BuiltinType::Date),
        ("current_timestamp", BuiltinType::TimestampTz(None)),
        ("random", BuiltinType::DoublePrecision),
    ] {
        context = context.with_callee(name, callee(returns));
    }
    context
}

fn callee(returns: BuiltinType) -> Callee<String> {
    Callee::new(
        None,
        NullInput::Strict,
        NullResult::AnyInput,
        Volatility::Stable,
        CalleeKind::Normal,
        Type::Builtin(returns),
        false,
        true,
        false,
        0,
    )
}

/// `sql` read back, without redundant parentheses.
fn read_in(context: &mut Ctx, sql: &str) -> String {
    let bare = bare_literals(parse(sql), None, context).expect("the operands resolve");
    minimal_parentheses(bare).to_string()
}

/// Asserts that `stored` reads as `list`, which reads as itself.
fn assert_list(stored: &str, list: &str) {
    assert_eq!(read_in(&mut table(), stored), list, "{stored}");
    assert_eq!(read_in(&mut table(), list), list, "{list} reads as itself");
}

/// PostgreSQL 18.7 prints each first spelling for the second.
#[test]
fn a_stored_array_naming_no_column_reads_back_as_the_written_list() {
    for (stored, list) in [
        ("(first = ANY (ARRAY[abs(1), 2]))", "first IN (abs(1), 2)"),
        ("(first <> ALL (ARRAY[abs(1), 2]))", "first NOT IN (abs(1), 2)"),
        ("(first = ANY (ARRAY[(1 + 1), 2]))", "first IN (1 + 1, 2)"),
        ("(first = ANY (ARRAY[abs(1), '-2'::integer]))", "first IN (abs(1), -2)"),
        ("(first = ANY (ARRAY[fb(), (1)::bigint]))", "first IN (fb(), 1)"),
        ("(b <> ALL (ARRAY[fb(), (2)::bigint]))", "b NOT IN (fb(), 2)"),
        ("(d = ANY (ARRAY[random(), (0.5)::double precision]))", "d IN (random(), 0.5)"),
        ("(k = ANY (ARRAY[current_setting('a'), 'x'::text]))", "k IN (current_setting('a'), 'x')"),
        (
            "(k <> ALL (ARRAY[current_setting('a'), 'x'::text]))",
            "k NOT IN (current_setting('a'), 'x')",
        ),
        ("(nm = ANY (ARRAY[CURRENT_USER, 'x'::name]))", "nm IN (current_user, 'x')"),
        (
            "(CURRENT_USER = ANY (ARRAY[SESSION_USER, 'b'::name]))",
            "current_user IN (session_user, 'b')",
        ),
        (
            "(dt = ANY (ARRAY[CURRENT_DATE, '2020-01-02'::date]))",
            "dt IN (current_date, '2020-01-02')",
        ),
        ("(flag = ANY (ARRAY[true, false]))", "flag IN (true, false)"),
        ("(j = ANY (ARRAY['1'::jsonb, '2'::jsonb]))", "j IN ('1', '2')"),
        (
            "((first = ANY (ARRAY[abs(1), 2])) OR (first = second))",
            "first IN (abs(1), 2) OR first = second",
        ),
    ] {
        assert_list(stored, list);
    }
}

/// PostgreSQL 18.7 prints each first spelling for the second.
#[test]
fn a_stored_literal_exclusion_reads_back_as_the_written_not_in_list() {
    for (stored, list) in [
        ("(k <> ALL (ARRAY['a'::text, 'b'::text]))", "k NOT IN ('a', 'b')"),
        ("(first <> ALL (ARRAY[1, 2]))", "first NOT IN (1, 2)"),
        ("(b <> ALL (ARRAY[(1)::bigint, (2)::bigint]))", "b NOT IN (1, 2)"),
        ("(c <> ALL (ARRAY['a'::bpchar, 'b'::bpchar]))", "c NOT IN ('a', 'b')"),
        (
            "((first <> ALL (ARRAY[1, 2])) AND (first <> second))",
            "first NOT IN (1, 2) AND first <> second",
        ),
    ] {
        assert_list(stored, list);
    }
}

/// PostgreSQL 18.7 stores each list as the array, the list without the kept
/// cast included.
#[test]
fn a_cast_of_anything_but_a_literal_or_a_cast_stays_in_the_list() {
    for (stored, list) in [
        ("(k = ANY (ARRAY[(CURRENT_USER)::text, 'x'::text]))", "k IN (current_user::text, 'x')"),
        (
            "(k = ANY (ARRAY[(CURRENT_USER)::text, (SESSION_USER)::text]))",
            "k IN (current_user::text, session_user::text)",
        ),
        (
            "(k = ANY (ARRAY[('a'::character varying(3))::text, 'b'::text]))",
            "k IN ('a'::character varying(3), 'b')",
        ),
        (
            "(ip = ANY (ARRAY[('10.0.0.0/8'::cidr)::inet, '11.0.0.0/8'::inet]))",
            "ip IN ('10.0.0.0/8'::cidr, '11.0.0.0/8')",
        ),
        ("(first = ANY (ARRAY[NULL::integer, 1]))", "first IN (NULL::integer, 1)"),
        ("(b <> ALL (ARRAY[(abs(1))::bigint, (2)::bigint]))", "b NOT IN (abs(1)::bigint, 2)"),
        ("(m = ANY (ARRAY['sad'::mood, 'ok'::mood]))", "m IN ('sad'::mood, 'ok'::mood)"),
        (
            "(dt = ANY (ARRAY[(CURRENT_DATE)::timestamp with time zone, CURRENT_TIMESTAMP]))",
            "dt IN (current_date::TIMESTAMP WITH TIME ZONE, current_timestamp)",
        ),
    ] {
        let read = read_in(&mut table(), stored);
        assert_eq!(read.to_lowercase(), list.to_lowercase(), "{stored}");
        assert_eq!(read_in(&mut table(), &read), read, "{read} reads as itself");
    }
}

/// PostgreSQL 18.7 prints each first spelling for the second.
#[test]
fn a_relabelled_array_reads_back_as_the_list_over_the_bare_operand() {
    for (stored, list) in [
        (
            "((v)::text = ANY ((ARRAY['a'::character varying, 'b'::character varying])::text[]))",
            "v IN ('a', 'b')",
        ),
        (
            "((v)::text <> ALL ((ARRAY['a'::character varying, 'b'::character varying])::text[]))",
            "v NOT IN ('a', 'b')",
        ),
        ("((v)::text = ANY ((ARRAY[fv(), 'x'::character varying])::text[]))", "v IN (fv(), 'x')"),
        (
            "((ci)::inet = ANY ((ARRAY['10.0.0.0/8'::cidr, '11.0.0.0/8'::cidr])::inet[]))",
            "ci IN ('10.0.0.0/8', '11.0.0.0/8')",
        ),
    ] {
        assert_list(stored, list);
    }
}

/// PostgreSQL 18.7 compares a `varchar` or a `char(n)` with a `name` as a
/// `text`, and prints each first spelling for the second.
#[test]
fn an_array_of_names_reads_back_as_the_list_over_the_bare_operand() {
    for (stored, list) in [
        ("((v)::text = ANY (ARRAY[CURRENT_USER, 'x'::name]))", "v IN (current_user, 'x')"),
        ("((v3)::text <> ALL (ARRAY[CURRENT_USER, 'x'::name]))", "v3 NOT IN (current_user, 'x')"),
        ("((c)::text = ANY (ARRAY[CURRENT_USER, 'x'::name]))", "c IN (current_user, 'x')"),
        ("((dv)::text = ANY (ARRAY[CURRENT_USER, 'x'::name]))", "dv IN (current_user, 'x')"),
        ("((dc)::text <> ALL (ARRAY[CURRENT_USER, 'x'::name]))", "dc NOT IN (current_user, 'x')"),
    ] {
        assert_list(stored, list);
    }
}

/// PostgreSQL 18.7 gives an untyped literal of each array the type of the
/// other elements, or `text` without one, and stores it as the list.
#[test]
fn a_written_array_reads_as_its_stored_form() {
    for (written, list) in [
        ("k = ANY (ARRAY[current_setting('a'), 'x'])", "k IN (current_setting('a'), 'x')"),
        ("first <> ALL (ARRAY[NULL, 1])", "first NOT IN (NULL, 1)"),
        ("k = ANY (ARRAY['a', 'b'])", "k IN ('a', 'b')"),
    ] {
        assert_list(written, list);
    }
}

/// PostgreSQL 18.7 stores each array and its list alike, since `name` is the
/// common type of a `varchar` or a `char(n)` and a `name`.
#[test]
fn an_array_of_names_reads_as_the_list_over_another_string() {
    for (written, list) in [
        ("v = ANY (ARRAY[current_user, 'x'::name])", "v IN (current_user, 'x')"),
        ("c <> ALL (ARRAY[current_user, 'x'::name])", "c NOT IN (current_user, 'x')"),
    ] {
        assert_list(written, list);
    }
}

#[test]
fn a_subquery_naming_no_column_reads_as_a_list_element() {
    let mut context = table();
    context.query = Some(QueryEvaluation::new(
        Rows::ONE,
        Some(vec![column(Type::Builtin(BuiltinType::Text), true)]),
        false,
    ));
    for (stored, list) in [
        (
            "((SELECT f()) <> ALL (ARRAY['authenticated'::text, 'delegated'::text]))",
            "(SELECT f()) NOT IN ('authenticated', 'delegated')",
        ),
        ("(k = ANY (ARRAY[(SELECT f()), 'x'::text]))", "k IN ((SELECT f()), 'x')"),
    ] {
        assert_eq!(read_in(&mut context, stored), list, "{stored}");
    }
}

/// PostgreSQL 18.7 stores each array alike with and without the casts.
#[test]
fn an_array_that_is_no_list_loses_its_literal_casts() {
    for (stored, written) in [
        ("k = ANY (ARRAY[current_user, 'x'::NAME])", "k = ANY (ARRAY[current_user, 'x'])"),
        (
            "nm = ANY (ARRAY[current_setting('a'), 'x'::TEXT])",
            "nm = ANY (ARRAY[current_setting('a'), 'x'])",
        ),
        (
            "v = ANY (ARRAY[current_setting('a'), 'x'::TEXT])",
            "v = ANY (ARRAY[current_setting('a'), 'x'])",
        ),
        (
            "c = ANY (ARRAY[current_setting('a'), 'x'::TEXT])",
            "c = ANY (ARRAY[current_setting('a'), 'x'])",
        ),
        (
            "unknown_column = ANY (ARRAY[current_setting('a'), 'x'::TEXT])",
            "unknown_column = ANY (ARRAY[current_setting('a'), 'x'])",
        ),
        (
            "k <> ANY (ARRAY[current_setting('a'), 'x'::TEXT])",
            "k <> ANY (ARRAY[current_setting('a'), 'x'])",
        ),
        (
            "k = ALL (ARRAY[current_setting('a'), 'x'::TEXT])",
            "k = ALL (ARRAY[current_setting('a'), 'x'])",
        ),
        (
            "nm::TEXT = ANY (ARRAY[current_user, 'x'::NAME])",
            "nm::TEXT = ANY (ARRAY[current_user, 'x'])",
        ),
        (
            "k::TEXT = ANY (ARRAY[current_user, 'x'::NAME])",
            "k::TEXT = ANY (ARRAY[current_user, 'x'])",
        ),
        ("v::TEXT = ANY (ARRAY['a'::NAME, 'x'::NAME])", "v::TEXT = ANY (ARRAY['a'::name, 'x'])"),
        (
            "c::TEXT = ANY (ARRAY['a'::bpchar, 'x'::bpchar])",
            "c::TEXT = ANY (ARRAY['a'::bpchar, 'x'])",
        ),
    ] {
        for sql in [stored, written] {
            let expected = minimal_parentheses(parse(written)).to_string();
            assert_eq!(read_in(&mut table(), sql), expected, "{sql}");
        }
    }
}

/// On PostgreSQL 18.7 the list of each reads another array than the stored
/// one, reads as comparisons, or depends on whose column a name is, or the
/// array is one it refuses or stores with casts it does not hold.
#[test]
fn an_array_whose_list_reads_otherwise_stays() {
    for kept in [
        "b = ANY (ARRAY[1, abs(1)])",
        "first = ANY (ARRAY[random(), 1])",
        "r <> ALL (ARRAY[(0.5)::DOUBLE PRECISION, (1)::DOUBLE PRECISION])",
        "j = ANY (ARRAY[abs(1), 2])",
        "k = ANY (ARRAY[current_setting('a')])",
        "k = ANY (ARRAY[unknown_function(), 'x'::TEXT])",
        "first = ANY (ARRAY[second, 1])",
        "first <> ALL (ARRAY[second, t.second])",
        "k = ANY (ARRAY[(SELECT x FROM m), 'x'::TEXT])",
        "k <> ALL (current_setting('a')::TEXT[])",
        "(first, second) = ANY (ARRAY[row(1, 2), row(3, 4)])",
        "v = ANY (ARRAY['a'::CHARACTER VARYING, 'b'::CHARACTER VARYING]::TEXT[])",
        "v::CHARACTER VARYING = ANY (ARRAY['a'::CHARACTER VARYING, 'b'::CHARACTER VARYING]::TEXT[])",
        "k::TEXT = ANY (ARRAY['a'::CHARACTER VARYING, 'b'::CHARACTER VARYING]::TEXT[])",
        "v::TEXT = ANY (ARRAY['a'::TEXT, 'b'::TEXT]::TEXT[])",
        "v::TEXT = ANY (ARRAY['a'::CHARACTER VARYING, 'b'::CHARACTER VARYING]::TEXT[]::TEXT[])",
        "m = ANY (ARRAY['sad'::CHARACTER VARYING, 'ok'::CHARACTER VARYING]::mood[])",
    ] {
        let written = minimal_parentheses(parse(kept)).to_string();
        assert_eq!(read_in(&mut table(), kept), written, "{kept}");
    }
}
