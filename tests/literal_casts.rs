//! Literal casts written back as the bare literals PostgreSQL resolves to them.

use core::convert::Infallible;

use sql_values::postgres::{BuiltinType, CharLength};
use sqlparser::{
    ast::{DataType, Expr, Function},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    Callee, CalleeKind, Context, NullInput, NullResult, Resolved, Type, Volatility, bare_literals,
};

#[expect(dead_code, reason = "the casts read no built-in callee")]
mod common;

use common::{Ctx, column, parse};

fn charms() -> Ctx {
    let builtin = |ty| column(Type::Builtin(ty), true);
    Ctx::with_columns(vec![
        ("luck".to_string(), builtin(BuiltinType::DoublePrecision)),
        ("r".to_string(), builtin(BuiltinType::Real)),
        ("n".to_string(), builtin(BuiltinType::Numeric(None))),
        ("i".to_string(), builtin(BuiltinType::Integer)),
        ("b".to_string(), builtin(BuiltinType::Bigint)),
        ("t".to_string(), builtin(BuiltinType::Text)),
        ("v".to_string(), builtin(BuiltinType::Varchar(CharLength::new(10)))),
        ("c".to_string(), builtin(BuiltinType::Bpchar(CharLength::new(3)))),
        ("ip".to_string(), builtin(BuiltinType::Inet)),
    ])
    .with_callee(
        "string_agg",
        Callee::new(
            None,
            NullInput::Strict,
            NullResult::AnyInput,
            Volatility::Immutable,
            CalleeKind::Aggregate,
            Type::Builtin(BuiltinType::Text),
            false,
            false,
            false,
            0,
        ),
    )
}

fn data_type(spelled: &str) -> DataType {
    Parser::new(&PostgreSqlDialect {})
        .try_with_sql(spelled)
        .and_then(|mut parser| parser.parse_data_type())
        .expect("the type parses")
}

/// `stored` as `bare_literals` writes it, assigned to `destination` when
/// one is named.
fn bare(stored: &str, destination: Option<&str>) -> String {
    let destination = destination.map(data_type);
    bare_literals(parse(stored), destination.as_ref(), &mut charms())
        .expect("the columns resolve")
        .to_string()
}

fn assert_bare(stored: &str, written: &str) {
    assert_eq!(bare(stored, None), parse(written).to_string(), "{stored}");
}

/// Each stored spelling is the one PostgreSQL 16 prints for the written one.
#[test]
fn casts_the_bare_literal_resolves_to_are_dropped() {
    for (stored, written) in [
        ("luck > (0.5)::double precision", "luck > 0.5"),
        ("luck > ('-0.5'::numeric)::double precision", "luck > -0.5"),
        ("luck > (1)::double precision", "luck > 1"),
        ("r > (0.5)::double precision", "r > 0.5"),
        ("r > (1)::double precision", "r > 1"),
        ("luck > '0.5'::double precision", "luck > '0.5'"),
        ("n > '-0.5'::numeric", "n > -0.5"),
        ("t = 'eng'::text", "t = 'eng'"),
        ("t ~~* 'a%'::text", "t ~~* 'a%'"),
        ("t !~~ '%*'::text", "t !~~ '%*'"),
        ("t ILIKE 'a%'::text", "t ILIKE 'a%'"),
        ("t IS DISTINCT FROM 'q'::text", "t IS DISTINCT FROM 'q'"),
        ("c = 'x'::bpchar", "c = 'x'"),
        ("b = '5'::bigint", "b = '5'"),
        ("'eng'::text = t", "'eng' = t"),
        (
            "CASE t WHEN 'forward'::text THEN 1 ELSE NULL::integer END",
            "CASE t WHEN 'forward' THEN 1 ELSE NULL::integer END",
        ),
        (
            "string_agg(t, ','::text ORDER BY CASE WHEN (t = 'forward'::text) THEN 1 ELSE NULL::integer END) = 'a,b'::text",
            "string_agg(t, ',' ORDER BY CASE WHEN (t = 'forward') THEN 1 ELSE NULL::integer END) = 'a,b'",
        ),
    ] {
        assert_bare(stored, written);
    }
}

#[test]
fn casts_changing_the_value_or_the_operator_are_kept() {
    for kept in [
        "t = 'writer'::varchar(3)",
        "i = 1.5::integer",
        "b = 5::bigint",
        "n > '1.50'::numeric(5,2)",
        "luck > (0.5)::real",
        "n > (0.5)::double precision",
        "(v)::text = 'x'::character varying",
        "unknown_column = 'x'::text",
        "string_agg(t, 5::text) = 'a'",
        "string_agg(t) = 'a'::character varying",
        "EXISTS (SELECT 1 FROM charms WHERE luck > (0.5)::double precision)",
    ] {
        assert_bare(kept, kept);
    }
}

/// PostgreSQL relabels a `varchar` compared with a `text` as `text`, and the
/// written `varchar(3)` truncating the literal stays.
#[test]
fn a_relabel_over_a_kept_cast_is_dropped() {
    assert_bare("t = ('writer'::character varying(3))::text", "t = 'writer'::character varying(3)");
    assert_bare("('writer'::character varying(3))::text = t", "'writer'::character varying(3) = t");
    assert_bare("ip = ('10.0.0.0/8'::cidr)::inet", "ip = '10.0.0.0/8'::cidr");
}

/// Bare, a `text` compared with a `char(3)` reads it as `text` through the
/// cast that drops its trailing spaces, and a `text` cast to `varchar(2)`
/// truncates it.
#[test]
fn a_cast_over_a_kept_cast_changing_the_operator_or_the_value_stays() {
    for kept in [
        "c = ('x '::text)::bpchar",
        "v = ('writer'::text)::varchar(2)",
        "i = ('5'::text)::integer",
        "(v)::text = 'x'",
    ] {
        assert_bare(kept, kept);
    }
}

/// Dropping both casts would compare two untyped literals as `text`.
#[test]
fn of_two_cast_literals_one_keeps_its_cast() {
    assert_bare("'2020-1-1'::date = '2020-01-01'::date", "'2020-1-1'::date = '2020-01-01'");
}

/// A context failing every reference.
struct Unreadable;

impl Context for Unreadable {
    type Reference = String;
    type Type = Infallible;
    type Operator = Infallible;
    type Function = Infallible;
    type Cast = Infallible;
    type OperatorFamily = Infallible;
    type Error = &'static str;

    fn reference(&mut self, _expression: &Expr) -> Result<Option<Resolved<String>>, &'static str> {
        Err("unreadable")
    }

    fn callees(&mut self, _call: &Function) -> Result<Vec<Callee>, &'static str> {
        Ok(Vec::new())
    }
}

#[test]
fn an_operand_the_context_fails_to_read_fails_the_rewrite() {
    assert_eq!(bare_literals(parse("t = 'x'::text"), None, &mut Unreadable), Err("unreadable"));
}

#[test]
fn a_number_spelled_as_its_own_type_is_written_as_the_number() {
    assert_bare("'3000000000'::bigint", "3000000000");
    assert_bare("'-7'::integer", "-7");
    assert_bare("'7'::bigint", "'7'::bigint");
    assert_bare("'0x1F'::integer", "'0x1F'::integer");
}

#[test]
fn a_default_loses_the_cast_to_its_destination_type() {
    for (stored, destination, written) in [
        ("''::text", "text", "''"),
        ("'x'::character varying", "varchar(10)", "'x'"),
        ("(0.5)::double precision", "double precision", "0.5"),
        ("'writer'::varchar(3)", "varchar(10)", "'writer'::varchar(3)"),
        ("'x'::text", "varchar(10)", "'x'::text"),
        ("5::text", "text", "5::text"),
    ] {
        assert_eq!(bare(stored, Some(destination)), parse(written).to_string(), "{stored}");
    }
}
