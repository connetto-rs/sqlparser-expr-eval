//! The conservative answers every non-PostgreSQL dialect shares, read
//! through the public API.

extern crate alloc;

use alloc::collections::BTreeSet;

use sqlparser_expr_eval::{
    Builtin, Callee, CalleeKind, Collation, Evaluation, Guarantees, NullInput, NullResult,
    Outcomes, Raises, TextRules, Type, Unlisted, Values, Volatility, evaluate, implied,
    sql_values::postgres::{BuiltinType, PgValue},
    syntax,
};

mod common;

use common::{Ctx, builtin_callee, column, parse};

/// Reads `sql` under the conservative generic dialect, with no settings.
fn read(mut context: Ctx, sql: &str) -> Evaluation<String> {
    evaluate(&parse(sql), &sqlparser::dialect::GenericDialect, &mut context, &Guarantees::new())
        .expect("the context resolves")
}

/// A context with a nullable integer `x`.
fn context() -> Ctx {
    Ctx::with_columns(vec![("x".into(), column(Type::Builtin(BuiltinType::Integer), true))])
}

/// Reads `sql`'s guarantee under the given outcomes, in the conservative
/// dialect.
fn imply(mut context: Ctx, sql: &str, outcomes: Outcomes) -> Guarantees<String, String> {
    implied(
        &parse(sql),
        outcomes,
        &sqlparser::dialect::GenericDialect,
        &mut context,
        &Guarantees::new(),
    )
    .expect("the context resolves")
}

/// A strict callee returning `returns` with `NULL` results from `null_result`,
/// which may raise.
fn strict_callee(returns: Type<String>, null_result: NullResult) -> Callee<String> {
    Callee::new(
        None,
        NullInput::Strict,
        null_result,
        Volatility::Immutable,
        CalleeKind::Normal,
        returns,
        false,
        true,
        false,
        0,
    )
}

#[test]
fn arithmetic_stays_unknown_but_may_raise() {
    let evaluation = read(context(), "1 + 2");
    assert!(evaluation.may_raise());
    assert!(!evaluation.may_be_null());
    assert!(matches!(evaluation.values(), Values::Unlisted(_)));
}

/// Only an engine known to fold a deciding constant before it runs the
/// chain drops the raise of the other terms.
#[test]
fn a_deciding_constant_keeps_the_raise_of_the_other_terms() {
    let evaluation = read(context(), "x + 1 = 2 OR true");
    assert_eq!(evaluation.outcomes(), Outcomes::TRUE);
    assert!(evaluation.may_raise());
}

#[test]
fn a_constant_division_by_zero_may_be_null_and_may_raise() {
    let evaluation = read(context(), "1 / 0");
    assert!(evaluation.may_be_null());
    assert!(evaluation.may_raise());
}

#[test]
fn a_constant_modulo_by_zero_may_be_null_and_may_raise() {
    let evaluation = read(context(), "1 % 0");
    assert!(evaluation.may_be_null());
    assert!(evaluation.may_raise());
}

#[test]
fn text_concatenation_folds_nothing() {
    let evaluation = read(context(), "'a' || 'b'");
    assert!(matches!(evaluation.values(), Values::Unlisted(_)));
}

#[test]
fn a_text_literal_against_a_number_is_unknown() {
    let evaluation = read(context(), "'1' = 1");
    assert!(evaluation.may_be_true());
    assert!(evaluation.may_be_false());
}

#[test]
fn boolean_literals_compare_by_value() {
    let evaluation = read(context(), "true = false");
    assert!(evaluation.may_be_false());
    assert!(!evaluation.may_be_true());
    assert!(!evaluation.may_be_null());
}

#[test]
fn an_integer_cast_of_a_number_keeps_the_value_unknown() {
    let evaluation = read(context(), "x::int");
    assert!(matches!(evaluation.values(), Values::Unlisted(_)));
    assert!(evaluation.may_be_null());
}

#[test]
fn a_positive_sign_keeps_the_inner_unknown() {
    let evaluation = read(context(), "+1");
    assert!(matches!(evaluation.values(), Values::Unlisted(_)));
}

#[test]
fn a_null_cast_keeps_no_value() {
    // The default cast of a `NULL` source is `NULL`, raising nothing
    let evaluation = read(context(), "NULL::int");
    assert!(evaluation.is_always_null());
    assert!(!evaluation.may_raise());
}

#[test]
fn null_in_a_comparison_reads_as_null() {
    // The conservative dialect reads `x = NULL` as a comparison with a
    // `NULL` literal, which is always `NULL`
    let evaluation = read(context(), "x = NULL");
    assert!(evaluation.is_always_null());
}

#[test]
fn a_call_with_no_callees_reads_unknown() {
    let evaluation = read(context(), "f('a')");
    assert!(matches!(evaluation.values(), Values::Unlisted(_)));
    assert!(evaluation.may_raise());
}

#[test]
fn a_strict_boolean_call_nulls_for_no_input_reason() {
    // `f` may return `NULL` on any input, so a `NULL` result says nothing
    // about `x`
    let guarantees = imply(
        context().with_callee(
            "f",
            strict_callee(Type::Builtin(BuiltinType::Boolean), NullResult::AnyInput),
        ),
        "f(x)",
        Outcomes::NULL,
    );
    assert_eq!(guarantees.reference(&"x".to_string()), None);
}

#[test]
fn a_null_only_on_null_input_call_nulls_for_a_null_argument_under_any_dialect() {
    let guarantees = imply(
        context().with_callee(
            "f",
            strict_callee(Type::Builtin(BuiltinType::Boolean), NullResult::OnlyOnNullInput),
        ),
        "f(x)",
        Outcomes::NULL,
    );
    let x = guarantees.reference(&"x".to_string()).expect("the result names x");
    assert!(x.is_always_null());
}

#[test]
fn a_length_comparison_counts_nothing() {
    // The conservative dialect counts no argument, so the comparison says
    // nothing about `x`
    let guarantees = imply(
        context().with_callee(
            "length",
            builtin_callee(Builtin::Length, Type::Builtin(BuiltinType::Integer)),
        ),
        "length(x) = 3",
        Outcomes::TRUE,
    );
    assert_eq!(guarantees.reference(&"x".to_string()), None);
}

/// `= ALL` over a `NULL` member reads `NULL` when the value equals the rest,
/// never `FALSE`.
#[test]
fn an_all_over_a_null_member_reads_null_when_it_equals_the_rest() {
    let listed = |value: i64| {
        Evaluation::new(
            Type::Builtin(BuiltinType::Integer),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(value)])),
        )
    };
    let context = Ctx::with_columns(vec![("x".to_string(), listed(1))]);
    let result = read(context, "x = ALL (ARRAY[1, NULL])");
    assert!(result.is_always_null());
}

/// `= ANY` over a `NULL` member reads exactly `NULL`, never `TRUE`, when the
/// value is apart from the rest.
#[test]
fn an_any_over_a_null_member_reads_null_when_it_is_apart() {
    let listed = |value: i64| {
        Evaluation::new(
            Type::Builtin(BuiltinType::Integer),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(value)])),
        )
    };
    let context = Ctx::with_columns(vec![("x".to_string(), listed(2))]);
    let result = read(context, "x = ANY (ARRAY[1, NULL])");
    assert!(result.is_always_null());
}

/// A cast to a bounded `numeric` may refuse a value past its precision.
#[test]
fn a_bounded_numeric_cast_may_raise() {
    assert!(read(context(), "1.5::numeric(4,1)").may_raise());
    assert!(!read(context(), "1.5::numeric").may_raise());
}

/// A typed `NULL` cast to another type may name a cast that does not exist.
#[test]
fn a_typed_null_cast_may_raise() {
    assert!(read(context(), "NULL::int::date").may_raise());
    assert!(!read(context(), "NULL::date").may_raise());
}

/// A non-strict cast may answer `NULL` where the conversion fails.
#[test]
fn a_try_cast_may_be_null() {
    let evaluation = read(context(), "TRY_CAST(1 AS date)");
    assert!(evaluation.may_be_null() && evaluation.may_raise());
}

/// The strings `check` lists for the untyped `x` compared under `rules`, `None`
/// when unlisted.
fn untyped_listed(rules: TextRules, check: &str) -> Option<BTreeSet<PgValue>> {
    let x = Evaluation::new(None, true, Raises::Never, Values::Unlisted(Unlisted::any()))
        .with_collation(rules);
    let guarantees = imply(Ctx::with_columns(vec![("x".into(), x)]), check, Outcomes::NOT_FALSE);
    let Values::Listed(listed) = guarantees.reference(&"x".to_owned())?.values() else {
        return None;
    };
    Some(listed.clone())
}

/// SQLite's `RTRIM` equates `'read  '` with `'read'`, so an untyped value it
/// compares stays unlisted.
#[test]
fn an_untyped_value_under_a_collation_equating_distinct_strings_keeps_its_values() {
    let trailing_spaces_ignored = TextRules {
        identity_equality: false,
        collation: Collation::Named(0),
        ..TextRules::DEFAULT
    };
    let listed = BTreeSet::from([PgValue::Text("read".into()), PgValue::Text("write".into())]);
    for check in ["x IN ('read', 'write')", "x = 'read' OR x = 'write'"] {
        assert_eq!(untyped_listed(TextRules::DEFAULT, check), Some(listed.clone()), "{check}");
        assert_eq!(untyped_listed(trailing_spaces_ignored, check), None, "{check}");
    }
}

/// The expression `sql`, parsed as MySQL.
fn parse_mysql(sql: &str) -> sqlparser::ast::Expr {
    sqlparser::parser::Parser::new(&sqlparser::dialect::MySqlDialect {})
        .try_with_sql(sql)
        .and_then(|mut parser| parser.parse_expr())
        .expect("parses")
}

#[test]
fn a_form_answering_a_boolean_whatever_its_operands_is_boolean_by_construction() {
    for sql in [
        "TRUE",
        "NOT x",
        "x IS NULL",
        "x IS NOT DISTINCT FROM 1",
        "x IS JSON OBJECT",
        "x IS NFC NORMALIZED",
        "x IN (1, 2)",
        "x BETWEEN 1 AND 2",
        "x ILIKE 'a%'",
        "x = ANY(ARRAY[1])",
        "EXISTS (SELECT 1)",
        "CAST(x AS BOOLEAN)",
        "x <= 1",
        "x OR y",
        "bool_or(x)",
        "pg_catalog.EVERY(x)",
        "(a, b) OVERLAPS (c, d)",
    ] {
        assert!(syntax::boolean_by_construction(&parse(sql)), "{sql}");
    }
    for operator in [
        "~", "~*", "!~", "!~*", "~~", "~~*", "!~~", "!~~*", "^@", "@>", "<@", "?", "?|", "?&",
        "@?", "@@", "&<", "&>", "<<|", "|>>", "&<|", "|&>", "<^", ">^", "?#", "?-", "?-|", "?||",
        "~=",
    ] {
        assert!(
            syntax::boolean_by_construction(&parse(&format!("x {operator} y"))),
            "x {operator} y"
        );
    }
    // PostgreSQL answers another type than a boolean for some operands.
    for operator in ["&&", "<<", ">>", "<->", "##", "->", "#-"] {
        assert!(
            !syntax::boolean_by_construction(&parse(&format!("x {operator} y"))),
            "x {operator} y"
        );
    }
    for sql in ["x XOR y", "x RLIKE 'a'"] {
        assert!(syntax::boolean_by_construction(&parse_mysql(sql)), "{sql}");
    }
    for sql in ["(TRUE)", "x + 1", "count(x)", "\"bool_or\"(x)", "CAST(x AS INTEGER)", "x"] {
        assert!(!syntax::boolean_by_construction(&parse(sql)), "{sql}");
    }
}

#[test]
fn a_form_the_reading_models_no_further_still_types_as_boolean() {
    let boolean = Some(&Type::Builtin(BuiltinType::Boolean));
    for sql in [
        "x IS JSON",
        "'a' IS NOT NFKC NORMALIZED",
        "x ~ 'a'",
        "x !~ 'a'",
        "x ~* 'a'",
        "x ^@ 'a'",
        "x @> 1",
    ] {
        assert_eq!(read(context(), sql).ty(), boolean, "{sql}");
    }
    for sql in ["x XOR 1", "x RLIKE 'a'"] {
        let evaluation = evaluate(
            &parse_mysql(sql),
            &sqlparser::dialect::MySqlDialect {},
            &mut context(),
            &Guarantees::new(),
        )
        .expect("the context resolves");
        assert_eq!(evaluation.ty(), boolean, "{sql}");
    }
    for sql in ["x # 1", "x && 1"] {
        assert_eq!(read(context(), sql).ty(), None, "{sql}");
    }
}

#[test]
fn a_bitwise_not_stays_open_under_the_conservative_dialect() {
    let evaluation = read(context(), "~x");
    assert_eq!((evaluation.ty(), evaluation.raises()), (None, Raises::Any));
}

/// The conservative dialect leaves the operator of two untyped operands to
/// run time, so only a raise is possible.
#[test]
fn two_untyped_operands_may_raise_under_the_conservative_dialect() {
    for sql in ["'1' + '2'", "NULL * NULL", "-'1'"] {
        let evaluation = read(context(), sql);
        assert!(evaluation.may_raise(), "{sql}");
        assert!(!evaluation.always_raises(), "{sql}");
    }
}
