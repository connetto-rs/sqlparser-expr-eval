//! PostgreSQL character values in ordinary expression evaluation.

use sqlparser::dialect::PostgreSqlDialect;
use sqlparser_expr_eval::{
    Builtin, Evaluation, Guarantees, Raises, TextRules, Type, evaluate,
    sql_values::postgres::{BuiltinType, PgJsonb, PgValue},
    sqlstate::pg,
};

mod common;

use common::{Ctx, builtin_callee, column, parse};

fn read(expression: &str) -> Evaluation<String> {
    let mut context = Ctx::with_columns(vec![(
        "character_value".into(),
        column(Type::Builtin(BuiltinType::Bpchar(None)), true),
    )])
    .with_callee("length", builtin_callee(Builtin::Length, Type::Builtin(BuiltinType::Integer)))
    .with_callee(
        "octet_length",
        builtin_callee(Builtin::OctetLength, Type::Builtin(BuiltinType::Integer)),
    );
    context.collations.push(("C".into(), TextRules::C));
    evaluate(&parse(expression), &PostgreSqlDialect {}, &mut context, &Guarantees::new())
        .expect("the context resolves")
}

#[test]
fn comparison_with_unknown() {
    assert_eq!(read("CAST('a ' AS char(3)) = 'a'").constant(), Some(&PgValue::Boolean(true)));
}

#[test]
fn comparison_with_text() {
    assert_eq!(read("CAST('a ' AS char(3)) = 'a'::text").constant(), Some(&PgValue::Boolean(true)));
}

#[test]
fn comparison_with_varchar() {
    assert_eq!(
        read("CAST('a ' AS char(3)) = 'a '::varchar").constant(),
        Some(&PgValue::Boolean(true))
    );
}

#[test]
fn comparison_with_internal_char_admits_postgres_answer() {
    for expression in
        ["CAST('a' AS char(1)) = 'a'::\"char\"", "'a'::\"char\" = CAST('a' AS char(1))"]
    {
        assert!(read(expression).may_be_true(), "{expression}");
    }
}

#[test]
fn jsonb_subtraction_admits_postgres_answer() {
    let expected = PgValue::Jsonb(PgJsonb::parse("{}").expect("json object"));
    for expression in
        ["'{\"a\":1}'::jsonb - CAST('a' AS char(1))", "'{\"a\":1}' - CAST('a' AS char(1))"]
    {
        assert!(read(expression).values().admits(&expected), "{expression}");
    }
}

#[test]
fn concatenation() {
    let evaluation = read("CAST('a ' AS char(3)) || 'b'");
    assert_eq!(evaluation.constant(), Some(&PgValue::Text("ab".into())));
    assert_eq!(evaluation.ty(), Some(&Type::Builtin(BuiltinType::Text)));
    assert_eq!(evaluation.raises(), Raises::Never);
}

#[test]
fn character_length() {
    assert_eq!(read("length(CAST('a ' AS char(3)))").constant(), Some(&PgValue::Integer(1)));
}

#[test]
fn byte_length() {
    assert_eq!(read("octet_length(CAST('ab ' AS char(3)))").constant(), Some(&PgValue::Integer(3)));
}

#[test]
fn comparisons_keep_significant_text_and_order() {
    for (expression, expected) in [
        ("CAST('a ' AS char(3)) = 'b'", false),
        ("CAST('a ' AS char(3)) = 'a '::text", false),
        ("CAST('a ' AS char(3)) < 'b' COLLATE \"C\"", true),
    ] {
        assert_eq!(read(expression).constant(), Some(&PgValue::Boolean(expected)), "{expression}");
    }
}

#[test]
fn nullable_character_arithmetic_refuses() {
    let evaluation = read("character_value + 1");
    assert!(evaluation.always_raises());
    assert_eq!(evaluation.raises(), Raises::Only(pg::UNDEFINED_FUNCTION));
}

#[test]
fn arithmetic_refuses() {
    let evaluation = read("CAST('1' AS char(3)) + 1");
    assert!(evaluation.always_raises());
    assert_eq!(evaluation.raises(), Raises::Only(pg::UNDEFINED_FUNCTION));
}

#[test]
fn clock_comparison_refuses() {
    let evaluation = read("now() = CAST('2024-01-01' AS char(10))");
    assert!(evaluation.always_raises());
    assert_eq!(evaluation.raises(), Raises::Only(pg::UNDEFINED_FUNCTION));
}
