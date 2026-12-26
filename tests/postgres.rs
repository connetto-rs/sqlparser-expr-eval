//! PostgreSQL facts read through the public API, the guarantees the
//! backward pass places on the columns a condition names, and the relations
//! it keeps between two compared operands.

use sqlparser::{
    ast::Expr,
    dialect::{GenericDialect, PostgreSqlDialect, SQLiteDialect},
    parser::Parser,
};
use sqlparser_expr_eval::{
    Builtin, Callee, CalleeKind, Collation, Evaluation, Guarantees, Interval, NullInput,
    NullResult, Order, Outcomes, Parsing, Planning, QueryEvaluation, Raises, Relation, Rows,
    Subject, TextRules, Type, Values, Volatility, evaluate, implied,
    sql_values::postgres::{
        BuiltinType, CharLength, IntervalTypmod, PgArray, PgFloat4, PgFloat8, PgJsonb, PgNumeric,
        PgValue, TimePrecision,
    },
    sqlstate::pg,
};

mod common;

use common::{Ctx, builtin_callee, column, parse};

impl Ctx {
    /// The context with the nested query reading as `query`.
    fn with_query(mut self, query: QueryEvaluation<String>) -> Self {
        self.query = Some(query);
        self
    }

    /// The context with the collation `name` carrying `rules`.
    fn with_collation(mut self, name: &str, rules: TextRules) -> Self {
        self.collations.push((name.to_string(), rules));
        self
    }
}

/// Reads `sql` under PostgreSQL with no settings.
fn read(mut context: Ctx, sql: &str) -> Evaluation<String> {
    let dialect = PostgreSqlDialect {};
    evaluate(&parse(sql), &dialect, &mut context, &Guarantees::new()).expect("the context resolves")
}

/// Reads `sql` and returns the guarantee it places under the given outcomes.
fn restrict(mut context: Ctx, sql: &str, outcomes: Outcomes) -> Guarantees<String, String> {
    let dialect = PostgreSqlDialect {};
    implied(&parse(sql), outcomes, &dialect, &mut context, &Guarantees::new())
        .expect("the context resolves")
}

/// A context with a nullable text `x` and a non-null integer `id`.
fn context() -> Ctx {
    Ctx::with_columns(vec![
        ("x".into(), column(Type::Builtin(BuiltinType::Text), true)),
        ("id".into(), column(Type::Builtin(BuiltinType::Integer), false)),
    ])
}

/// Numeric columns with distinct display scales.
fn display_scale_context() -> Ctx {
    let numeric = |precision, scale| {
        Type::Builtin(BuiltinType::Numeric(
            sqlparser_expr_eval::sql_values::postgres::NumericTypmod::new(precision, scale),
        ))
    };
    let mut context = Ctx::with_columns(vec![
        ("amount".into(), column(numeric(10, 2), true)),
        ("other".into(), column(numeric(8, 3), true)),
        ("condition".into(), column(Type::Builtin(BuiltinType::Boolean), false)),
    ]);
    for (name, builtin) in [
        ("abs", Builtin::Abs),
        ("round", Builtin::Round),
        ("trunc", Builtin::Trunc),
        ("ceil", Builtin::Ceil),
        ("floor", Builtin::Floor),
        ("sign", Builtin::Sign),
        ("mod", Builtin::Mod),
        ("sum", Builtin::Sum),
        ("min", Builtin::Min),
        ("max", Builtin::Max),
        ("avg", Builtin::Avg),
        ("sqrt", Builtin::Sqrt),
        ("power", Builtin::Power),
    ] {
        context = context
            .with_callee(name, builtin_callee(builtin, Type::Builtin(BuiltinType::Numeric(None))));
    }
    context
}

#[test]
fn numeric_display_scale_arithmetic() {
    for (expression, scale) in [
        ("amount", Some(2)),
        ("amount + other", Some(3)),
        ("amount - 1.5", Some(2)),
        ("amount % other", Some(3)),
        ("amount * other", Some(5)),
        ("amount * 2", Some(2)),
        ("amount * 1.5", Some(3)),
        ("-amount", Some(2)),
        ("+amount", Some(2)),
        ("amount / other", None),
        ("1.50", Some(2)),
        ("1.50e1", Some(1)),
        ("1.50e-2", Some(4)),
        ("amount::integer::numeric", Some(0)),
        ("amount::numeric", Some(2)),
        ("1::numeric(4,-2)", Some(0)),
        ("1.5::float8::numeric", None),
        ("'NaN'::numeric", None),
        ("'Infinity'::numeric", None),
        ("-1.50", Some(2)),
        ("- -1.50", Some(2)),
        ("0x1e", Some(0)),
        ("1_0.0_0", Some(2)),
        ("'1.50e-2'::numeric", Some(4)),
        ("NUMERIC '1.50'", Some(2)),
        ("round(1.0,10000) * round(1.0,10000)", Some(16383)),
        ("amount + 1::numeric", Some(2)),
        ("amount * NULL::numeric", None),
    ] {
        assert_eq!(
            read(display_scale_context(), expression).numeric_scale(),
            scale,
            "{expression}"
        );
    }
}

#[test]
fn numeric_display_scale_calls() {
    for (expression, scale) in [
        ("abs(amount)", Some(2)),
        ("mod(amount, other)", Some(3)),
        ("round(amount, 1)", Some(1)),
        ("round(amount, 5)", Some(5)),
        ("round(amount, -1)", Some(0)),
        ("round(amount)", Some(0)),
        ("trunc(amount, 1)", Some(1)),
        ("trunc(amount)", Some(0)),
        ("ceil(amount)", Some(0)),
        ("floor(amount)", Some(0)),
        ("sign(amount)", Some(0)),
        ("round(amount, 20000)", Some(16383)),
        ("trunc(amount, 20000)", Some(16383)),
        ("round(amount, amount::int)", None),
        ("sum(amount)", Some(2)),
        ("min(amount)", Some(2)),
        ("max(amount)", Some(2)),
        ("avg(amount)", None),
        ("sqrt(amount)", None),
        ("power(amount, 2)", None),
    ] {
        assert_eq!(
            read(display_scale_context(), expression).numeric_scale(),
            scale,
            "{expression}"
        );
    }
}

#[test]
fn numeric_display_scale_alternatives() {
    for (expression, scale) in [
        ("coalesce(amount, amount)", Some(2)),
        ("coalesce(amount, other)", None),
        ("CASE WHEN condition THEN 1.0 ELSE 1.00 END", None),
        ("CASE WHEN condition THEN amount ELSE amount END", Some(2)),
        ("CASE WHEN condition THEN amount END", Some(2)),
        ("nullif(amount, other)", Some(2)),
        ("CASE WHEN condition THEN 1.50 ELSE 'NaN'::numeric END", Some(2)),
        ("CASE WHEN condition THEN 'Infinity'::numeric ELSE 1.50 END", Some(2)),
        ("coalesce(amount, 'NaN'::numeric)", Some(2)),
    ] {
        assert_eq!(
            read(display_scale_context(), expression).numeric_scale(),
            scale,
            "{expression}"
        );
    }
}

#[test]
fn numeric_display_scale_intersection_keeps_specials() {
    let first = read(display_scale_context(), "1.0");
    let second = read(display_scale_context(), "1.00");
    let nan = read(display_scale_context(), "'NaN'::numeric");
    let intersection = first.join(&nan).meet(&second.join(&nan));
    assert_eq!(intersection.constant_value(), Some(&PgValue::Numeric(PgNumeric::NAN)));
    assert_eq!(intersection.numeric_scale(), None);
    let intersection =
        read(display_scale_context(), "amount").meet(&read(display_scale_context(), "other"));
    assert!(intersection.may_be(&PgValue::Numeric(PgNumeric::NAN)));
    assert_eq!(intersection.numeric_scale(), None);
}

#[test]
fn numeric_display_scale_intervals_survive_equal_values() {
    use core::ops::Bound::Included;
    let first = read(display_scale_context(), "1.0");
    let second = read(display_scale_context(), "1.00");
    let joined = first.join(&second);
    assert_eq!(joined.numeric_scale(), None);
    assert_eq!(joined.numeric_scale_range(), &Interval { low: Included(1), high: Included(2) });
    assert!(first.meet(&second).is_impossible());
    assert_eq!(joined.meet(&first).numeric_scale(), Some(1));
    let null = Evaluation::null(first.ty().cloned());
    assert_eq!(null.join(&first).numeric_scale(), Some(1));
    assert_eq!(first.join(&null).numeric_scale(), Some(1));
    let selected = read(display_scale_context(), "greatest(amount, 2)");
    assert_eq!(selected.numeric_scale_range(), &Interval { low: Included(0), high: Included(2) });
}

#[test]
fn numeric_display_scale_reads_domain_typmods() {
    let numeric = read(context(), "1::numeric(10,2)").ty().cloned().unwrap();
    let mut context = Ctx::with_columns(vec![(
        "domain_value".into(),
        column(Type::Catalog("amount_type".into()), true),
    )]);
    context.domains.push(("amount_type".into(), numeric));
    assert_eq!(read(context, "domain_value").numeric_scale(), Some(2));
}

#[test]
fn numeric_typmods_follow_common_inputs() {
    let first = read(context(), "1::numeric(10,2)").ty().cloned().unwrap();
    let second = read(context(), "1::numeric(8,3)").ty().cloned().unwrap();
    for (sql, expected) in [
        ("coalesce(a,a)", first.clone()),
        ("greatest(a,a)", first.clone()),
        ("least(a,a)", first.clone()),
        ("coalesce(a,b)", Type::Builtin(BuiltinType::Numeric(None))),
        ("coalesce(a,NULL)", Type::Builtin(BuiltinType::Numeric(None))),
        ("coalesce(NULL,a)", Type::Builtin(BuiltinType::Numeric(None))),
        ("greatest(a,NULL)", Type::Builtin(BuiltinType::Numeric(None))),
        ("least(a,b)", Type::Builtin(BuiltinType::Numeric(None))),
        ("nullif(a,b)", first.clone()),
        ("nullif(b,a)", second.clone()),
        ("nullif(a,1)", first.clone()),
        ("nullif(a,'1')", first.clone()),
        ("nullif(a,NULL)", first.clone()),
        ("nullif(a,1::float4)", Type::Builtin(BuiltinType::DoublePrecision)),
        ("nullif(a,1::float8)", Type::Builtin(BuiltinType::DoublePrecision)),
        ("nullif(1,a)", Type::Builtin(BuiltinType::Numeric(None))),
        ("CASE WHEN flag THEN a ELSE a END", first.clone()),
        ("CASE WHEN flag THEN a ELSE b END", Type::Builtin(BuiltinType::Numeric(None))),
        ("CASE WHEN flag THEN a END", Type::Builtin(BuiltinType::Numeric(None))),
        ("CASE WHEN true THEN a END", Type::Builtin(BuiltinType::Numeric(None))),
        ("CASE WHEN flag THEN a ELSE NULL END", Type::Builtin(BuiltinType::Numeric(None))),
        ("CASE WHEN flag THEN NULL ELSE a END", Type::Builtin(BuiltinType::Numeric(None))),
        ("(a)", first.clone()),
    ] {
        let context = Ctx::with_columns(vec![
            ("a".into(), column(first.clone(), true)),
            ("b".into(), column(second.clone(), true)),
            ("flag".into(), column(Type::Builtin(BuiltinType::Boolean), false)),
        ]);
        assert_eq!(read(context, sql).ty(), Some(&expected), "{sql}");
    }
}

/// A date beside a timestamp or a `timestamptz`, and a `time` beside a
/// `timetz`, resolve to the type PostgreSQL 18 resolves them to, without a
/// typmod when the inputs carry different ones.
#[test]
fn datetime_inputs_join_to_the_wider_type() {
    let timestamp = Type::Builtin(BuiltinType::Timestamp(None));
    let timestamptz = Type::Builtin(BuiltinType::TimestampTz(None));
    let time = Type::Builtin(BuiltinType::Time(None));
    let timetz = Type::Builtin(BuiltinType::TimeTz(None));
    for (sql, expected) in [
        ("CASE WHEN flag THEN now() ELSE current_date END", &timestamptz),
        ("CASE WHEN flag THEN localtimestamp ELSE current_date END", &timestamp),
        ("CASE WHEN flag THEN localtimestamp ELSE now() END", &timestamptz),
        ("CASE WHEN flag THEN localtimestamp(3) ELSE localtimestamp END", &timestamp),
        ("CASE WHEN flag THEN localtimestamp(3) ELSE current_date END", &timestamp),
        ("CASE WHEN flag THEN localtime ELSE current_time END", &timetz),
        ("COALESCE(now(), current_date)", &timestamptz),
        ("COALESCE(current_date, localtimestamp, now())", &timestamptz),
        ("COALESCE(localtime, current_time)", &timetz),
        ("COALESCE(localtime(2), localtime)", &time),
        ("GREATEST(current_date, now())", &timestamptz),
    ] {
        let context = Ctx::with_columns(vec![(
            "flag".into(),
            column(Type::Builtin(BuiltinType::Boolean), false),
        )]);
        assert_eq!(read(context, sql).ty(), Some(expected), "{sql}");
    }
}

/// A date and a `time` share no type, nor a `time` and a `timestamptz`.
#[test]
fn unrelated_datetime_inputs_raise() {
    for sql in [
        "CASE WHEN flag THEN current_date ELSE localtime END",
        "CASE WHEN flag THEN localtime ELSE now() END",
        "COALESCE(localtime, now())",
    ] {
        let context = Ctx::with_columns(vec![(
            "flag".into(),
            column(Type::Builtin(BuiltinType::Boolean), false),
        )]);
        assert!(read(context, sql).may_raise(), "{sql}");
    }
}

/// A `CASE` reads its date branch as the timestamp it resolves to, which
/// raises past the timestamp range.
#[test]
fn a_case_reads_a_date_branch_as_a_timestamp() {
    let context = || {
        Ctx::with_columns(vec![("flag".into(), column(Type::Builtin(BuiltinType::Boolean), false))])
    };
    let evaluation = read(
        context(),
        "CASE WHEN flag THEN DATE '2024-01-02' ELSE TIMESTAMP '2024-01-01 10:00' END",
    );
    let expected: std::collections::BTreeSet<PgValue> =
        ["TIMESTAMP '2024-01-02 00:00'", "TIMESTAMP '2024-01-01 10:00'"]
            .into_iter()
            .filter_map(|sql| read(context(), sql).constant().cloned())
            .collect();
    assert_eq!(expected.len(), 2);
    // A date and a timestamp at its midnight compare equal, so the variant
    // is checked apart.
    let Values::Listed(listed) = evaluation.values() else { panic!("listed values") };
    assert_eq!(listed, &expected);
    assert!(listed.iter().all(|value| matches!(value, PgValue::Timestamp(_))), "{listed:?}");
    assert!(!evaluation.may_raise());
    let late = read(
        context(),
        "CASE WHEN flag THEN DATE '294277-01-01' ELSE TIMESTAMP '2024-01-01 10:00' END",
    );
    assert!(late.may_raise());
}

#[test]
fn numeric_array_typmods_follow_every_element() {
    let first = read(context(), "1::numeric(10,2)").ty().cloned().unwrap();
    let second = read(context(), "1::numeric(8,3)").ty().cloned().unwrap();
    let expected = read(context(), "NULL::numeric(10,2)[]").ty().cloned().unwrap();
    for (sql, expected) in [
        ("ARRAY[a,a]", expected.clone()),
        ("nullif(ARRAY[a],ARRAY[b])", expected.clone()),
        ("ARRAY[ARRAY[a,a],ARRAY[a,a]]", expected),
        ("ARRAY[ARRAY[a,a],ARRAY[a,b]]", Type::Builtin(BuiltinType::NumericArray(None))),
        ("coalesce(ARRAY[a,a],ARRAY[b,b])", Type::Builtin(BuiltinType::NumericArray(None))),
        ("ARRAY[a,b]", Type::Builtin(BuiltinType::NumericArray(None))),
        ("ARRAY[a,NULL]", Type::Builtin(BuiltinType::NumericArray(None))),
        ("ARRAY[NULL,a]", Type::Builtin(BuiltinType::NumericArray(None))),
    ] {
        let context = Ctx::with_columns(vec![
            ("a".into(), column(first.clone(), true)),
            ("b".into(), column(second.clone(), true)),
        ]);
        assert_eq!(read(context, sql).ty(), Some(&expected), "{sql}");
    }
}

#[test]
fn numeric_alternatives_preserve_selected_display_scale() {
    for (sql, expected) in [
        ("greatest(1.0,1.00)", Some(1)),
        ("least(1.00,1.0)", Some(2)),
        ("greatest(1.0,2.00)", Some(2)),
        ("coalesce(NULL,1.00)", Some(2)),
        ("nullif(1.00,2.0)", Some(2)),
        ("CASE WHEN true THEN 1.0 ELSE 1.00 END", Some(1)),
        ("-(CASE WHEN flag THEN 1.0 ELSE 1.00 END)", None),
        ("+(CASE WHEN flag THEN 1.0 ELSE 1.00 END)", None),
        ("coalesce(CASE WHEN flag THEN 1.0 ELSE 1.00 END, 2.0)", None),
    ] {
        let context = Ctx::with_columns(vec![(
            "flag".into(),
            column(Type::Builtin(BuiltinType::Boolean), false),
        )]);
        assert_eq!(read(context, sql).numeric_scale(), expected, "{sql}");
    }
}

#[test]
fn numeric_operators_discard_typmods() {
    let numeric = read(context(), "1::numeric(10,2)").ty().cloned().unwrap();
    for sql in ["+a", "-a", "a + a", "a * 2", "a + '1'", "'1' + a"] {
        let context = Ctx::with_columns(vec![("a".into(), column(numeric.clone(), true))]);
        assert_eq!(
            read(context, sql).ty(),
            Some(&Type::Builtin(BuiltinType::Numeric(None))),
            "{sql}"
        );
    }
}

#[test]
fn scalar_subqueries_keep_numeric_typmods() {
    let numeric = read(context(), "1::numeric(10,2)").ty().cloned().unwrap();
    let query = QueryEvaluation::new(
        Rows::new(true, true, false),
        Some(vec![column(numeric.clone(), true)]),
        false,
    );
    assert_eq!(read(context().with_query(query), "(SELECT a)").ty(), Some(&numeric));
}

#[test]
fn postgres_builtin_names_resolve_without_a_catalog() {
    for (names, expected) in [
        (&["length", "char_length", "character_length"][..], Builtin::Length),
        (&["octet_length"][..], Builtin::OctetLength),
        (&["lower"][..], Builtin::Lower),
        (&["upper"][..], Builtin::Upper),
        (&["btrim"][..], Builtin::Btrim),
        (&["abs"][..], Builtin::Abs),
        (&["concat"][..], Builtin::Concat),
        (&["concat_ws"][..], Builtin::ConcatWs),
        (&["num_nonnulls"][..], Builtin::NumNonnulls),
        (&["num_nulls"][..], Builtin::NumNulls),
        (&["string_to_array"][..], Builtin::StringToArray),
        (&["ceil", "ceiling"][..], Builtin::Ceil),
        (&["floor"][..], Builtin::Floor),
        (&["sign"][..], Builtin::Sign),
        (&["mod"][..], Builtin::Mod),
        (&["extract"][..], Builtin::Extract),
        (&["cardinality"][..], Builtin::Cardinality),
        (&["array_length"][..], Builtin::ArrayLength),
        (&["array_lower"][..], Builtin::ArrayLower),
        (&["array_upper"][..], Builtin::ArrayUpper),
        (&["array_ndims"][..], Builtin::ArrayNdims),
        (&["date_trunc"][..], Builtin::DateTrunc),
        (&["left"][..], Builtin::Left),
        (&["right"][..], Builtin::Right),
        (&["substr", "substring"][..], Builtin::Substring),
        (&["strpos", "position"][..], Builtin::Strpos),
        (&["starts_with"][..], Builtin::StartsWith),
        (&["replace"][..], Builtin::Replace),
        (&["round"][..], Builtin::Round),
        (&["trunc"][..], Builtin::Trunc),
        (&["sqrt"][..], Builtin::Sqrt),
        (&["count"][..], Builtin::Count),
        (&["min"][..], Builtin::Min),
        (&["max"][..], Builtin::Max),
        (&["avg"][..], Builtin::Avg),
        (&["sum"][..], Builtin::Sum),
        (&["power", "pow"][..], Builtin::Power),
        (&["make_date"][..], Builtin::MakeDate),
        (&["make_timestamp"][..], Builtin::MakeTimestamp),
        (&["to_timestamp"][..], Builtin::ToTimestamp),
    ] {
        for name in names {
            assert_eq!(Builtin::from_postgres_name(name), Some(expected), "{name}");
        }
    }
    for name in ["unknown_function", "ABS", "public.abs", "pg_catalog.abs", "coalesce"] {
        assert_eq!(Builtin::from_postgres_name(name), None, "{name}");
    }
}

#[test]
fn national_literal_implicit_text_casts_admit_postgres_answers() {
    assert!(read(context(), "'a'::\"char\" = N'a '").may_be_true());
    let expected = PgValue::Jsonb(PgJsonb::parse("{}").expect("json object"));
    for expression in ["'{\"a\":1}'::jsonb - N'a'", "'{\"a\":1}' - N'a'"] {
        assert!(read(context(), expression).values().admits(&expected), "{expression}");
    }
}

#[test]
fn national_literal_type() {
    assert_eq!(read(context(), "N'x'").ty(), Some(&Type::Builtin(BuiltinType::Bpchar(None))));
}

#[test]
fn national_literal_comparison() {
    for expression in ["N'a ' = 'a'", "N'a ' = 'a'::text", "N'a ' = 'a '::varchar"] {
        let evaluation = read(context(), expression);
        assert_eq!(evaluation.constant(), Some(&PgValue::Boolean(true)), "{expression}");
        assert_eq!(evaluation.raises(), Raises::Never, "{expression}");
    }
}

#[test]
fn national_literal_concatenation() {
    let evaluation = read(context(), "N'a ' || 'b'");
    assert_eq!(evaluation.constant(), Some(&PgValue::Text("ab".into())));
    assert_eq!(evaluation.ty(), Some(&Type::Builtin(BuiltinType::Text)));
    assert_eq!(evaluation.raises(), Raises::Never);
}

#[test]
fn national_literal_lengths() {
    for (expression, builtin, expected) in
        [("length(N'a ')", Builtin::Length, 1), ("octet_length(N'ab ')", Builtin::OctetLength, 3)]
    {
        let name = expression.split('(').next().expect("function name");
        let context = context()
            .with_callee(name, builtin_callee(builtin, Type::Builtin(BuiltinType::Integer)));
        let evaluation = read(context, expression);
        assert_eq!(evaluation.constant(), Some(&PgValue::Integer(expected)), "{expression}");
        assert_eq!(evaluation.raises(), Raises::Never, "{expression}");
    }
}

#[test]
fn national_literal_casts() {
    let date = read(context(), "N'2024-01-01'::date");
    assert_eq!(date.constant(), read(context(), "DATE '2024-01-01'").constant());
    assert_eq!(date.ty(), Some(&Type::Builtin(BuiltinType::Date)));
    assert_eq!(date.raises(), Raises::Never);
    let varchar = read(context(), "CAST(N'ab' AS varchar(1))");
    assert_eq!(varchar.constant(), Some(&PgValue::Text("a".into())));
    assert_eq!(varchar.raises(), Raises::Never);
    let invalid = read(context(), "N'x'::int");
    assert!(invalid.always_raises());
    assert_eq!(invalid.raises(), Raises::Only(pg::INVALID_TEXT_REPRESENTATION));
}

#[test]
fn national_literal_arithmetic_refuses() {
    let evaluation = read(context(), "N'1' + 1");
    assert!(evaluation.always_raises());
    assert_eq!(evaluation.raises(), Raises::Only(pg::UNDEFINED_FUNCTION));
}

#[test]
fn national_literal_clock_comparison_refuses() {
    let evaluation = read(context(), "now() = N'2024-01-01'");
    assert!(evaluation.always_raises());
    assert_eq!(evaluation.raises(), Raises::Only(pg::UNDEFINED_FUNCTION));
}

#[test]
fn int4_max_literal_is_typed_int4() {
    let evaluation = read(context(), "2147483647");
    assert_eq!(evaluation.ty(), Some(&Type::Builtin(BuiltinType::Integer)));
    assert!(evaluation.constant().is_some());
    assert!(!evaluation.may_be_null());
}

#[test]
fn an_int4_overflow_literal_is_typed_int8() {
    let evaluation = read(context(), "2147483648");
    assert_eq!(evaluation.ty(), Some(&Type::Builtin(BuiltinType::Bigint)));
}

#[test]
fn an_int4_overflow_always_raises() {
    let evaluation = read(context(), "2147483647 + 1");
    assert!(evaluation.always_raises());
}

#[test]
fn a_constant_division_by_zero_always_raises() {
    let evaluation = read(context(), "1 / 0");
    assert!(evaluation.always_raises());
}

#[test]
fn a_constant_that_always_raises_answers_the_sqlstate_postgresql_raises() {
    for (sql, sqlstate) in [
        ("CAST('abc' AS integer)", pg::INVALID_TEXT_REPRESENTATION),
        ("CAST('99999999999' AS integer)", pg::NUMERIC_VALUE_OUT_OF_RANGE),
        ("2147483647 + 1", pg::NUMERIC_VALUE_OUT_OF_RANGE),
        ("1 / 0", pg::DIVISION_BY_ZERO),
        ("1 / 0 + 1", pg::DIVISION_BY_ZERO),
        ("id / 0 = 1", pg::DIVISION_BY_ZERO),
        ("ARRAY['{{{{{{1}}}}}}'::int[], '{1}'::int[]]", pg::PROGRAM_LIMIT_EXCEEDED),
        ("ARRAY['{{1}}'::int[], '{1}'::int[]]", pg::ARRAY_SUBSCRIPT_ERROR),
        ("9e131071 * 10", pg::NUMERIC_VALUE_OUT_OF_RANGE),
        ("DATE '5874897-12-31' + 1", pg::DATETIME_FIELD_OVERFLOW),
        ("DATE 'infinity' - DATE '2024-01-01'", pg::DATETIME_FIELD_OVERFLOW),
        ("CAST(DATE '5874897-12-31' AS timestamp)", pg::DATETIME_FIELD_OVERFLOW),
        ("INTERVAL 'abc'", pg::INVALID_DATETIME_FORMAT),
    ] {
        let evaluation = read(context(), sql);
        assert!(evaluation.always_raises(), "{sql}");
        assert_eq!(evaluation.raises(), Raises::Only(sqlstate), "{sql}");
    }
}

#[test]
fn a_possible_raise_of_one_sqlstate_names_it() {
    let numeric = || Type::Builtin(BuiltinType::Numeric(None));
    let context = || {
        Ctx::with_columns(vec![
            ("x".into(), column(Type::Builtin(BuiltinType::Text), false)),
            ("id".into(), column(Type::Builtin(BuiltinType::Integer), false)),
            ("d".into(), column(Type::Builtin(BuiltinType::Date), false)),
            ("t".into(), column(Type::Builtin(BuiltinType::Timestamp(None)), false)),
            ("tz".into(), column(Type::Builtin(BuiltinType::TimestampTz(None)), false)),
            ("f".into(), column(Type::Builtin(BuiltinType::DoublePrecision), false)),
            ("n".into(), column(numeric(), false)),
        ])
        .with_callee("round", builtin_callee(Builtin::Round, numeric()))
        .with_callee("ceil", builtin_callee(Builtin::Ceil, numeric()))
        .with_callee("substr", builtin_callee(Builtin::Substring, Type::Builtin(BuiltinType::Text)))
    };
    // Each SQLSTATE is the one PostgreSQL 18 raises for the refused rows.
    for (sql, sqlstate) in [
        ("f + f", pg::NUMERIC_VALUE_OUT_OF_RANGE),
        ("f * n", pg::NUMERIC_VALUE_OUT_OF_RANGE),
        ("round(n)", pg::NUMERIC_VALUE_OUT_OF_RANGE),
        ("round(9.5, id)", pg::NUMERIC_VALUE_OUT_OF_RANGE),
        ("ceil(n)", pg::NUMERIC_VALUE_OUT_OF_RANGE),
        ("substr(x, 1, id)", pg::SUBSTRING_ERROR),
        ("d - d", pg::DATETIME_FIELD_OVERFLOW),
        ("d + id", pg::DATETIME_FIELD_OVERFLOW),
        ("COALESCE(d, t)", pg::DATETIME_FIELD_OVERFLOW),
        ("COALESCE(d, tz)", pg::DATETIME_FIELD_OVERFLOW),
        ("TIMESTAMP '294276-12-31 23:59:59' + INTERVAL '1 day'", pg::DATETIME_FIELD_OVERFLOW),
        ("DATE '5874897-12-31' - TIMESTAMP '2024-01-01'", pg::DATETIME_FIELD_OVERFLOW),
    ] {
        assert_eq!(read(context(), sql).raises(), Raises::Only(sqlstate), "{sql}");
    }
    // Division may also divide by zero.
    assert_eq!(read(context(), "f / f").raises(), Raises::Any);
}

#[test]
fn numeric_arithmetic_raises_where_its_result_may_overflow_numeric() {
    let context = || {
        Ctx::with_columns(vec![
            ("i".into(), column(Type::Builtin(BuiltinType::Integer), false)),
            ("n".into(), column(Type::Builtin(BuiltinType::Numeric(None)), false)),
        ])
    };
    // PostgreSQL 18 raises 22003 for each of these over the largest numeric.
    for sql in ["n + n", "n - i", "i * n", "n * n"] {
        assert_eq!(
            read(context(), sql).raises(),
            Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE),
            "{sql}"
        );
    }
    // Bounded operands keep within the numeric range.
    assert_eq!(read(context(), "1.5 * i").raises(), Raises::Never);
    // A quotient may also overflow when the divisor may be below one.
    for sql in ["n / n", "1e114689 / n"] {
        assert_eq!(read(context(), sql).raises(), Raises::Any, "{sql}");
    }
    // A remainder, a quotient of an integer or over a nonzero integer, and a
    // dividend small enough over the smallest numeric never overflow.
    for sql in ["n % n", "i / n", "n / i", "1e114688 / n"] {
        assert_eq!(read(context(), sql).raises(), Raises::Only(pg::DIVISION_BY_ZERO), "{sql}");
    }
}

#[test]
fn a_comparison_across_datetime_types_never_raises() {
    let context = || {
        Ctx::with_columns(vec![
            ("d".into(), column(Type::Builtin(BuiltinType::Date), false)),
            ("t".into(), column(Type::Builtin(BuiltinType::Timestamp(None)), false)),
            ("tz".into(), column(Type::Builtin(BuiltinType::TimestampTz(None)), false)),
        ])
    };
    // PostgreSQL 18 compares a date past the timestamp range without raising.
    let raising = [
        "d = t",
        "d < t",
        "d <> t",
        "d = tz",
        "t >= tz",
        "d IS DISTINCT FROM t",
        "d BETWEEN t AND tz",
        "d IN (t)",
        "d IN (t, tz)",
        "d = ANY(ARRAY[t])",
        "NULLIF(d, t)",
        "CASE d WHEN t THEN 1 END",
    ]
    .into_iter()
    .filter(|sql| read(context(), sql).may_raise())
    .collect::<Vec<_>>();
    assert_eq!(raising, Vec::<&str>::new());
    // A join of the two types converts the date, which may raise.
    assert_eq!(
        read(context(), "COALESCE(d, t)").raises(),
        Raises::Only(pg::DATETIME_FIELD_OVERFLOW)
    );
}

#[test]
fn a_cross_type_comparison_raises_only_what_its_conversion_raises() {
    let named = TextRules { collation: Collation::Named(0), ..TextRules::DEFAULT };
    let bpchar = || Type::Builtin(BuiltinType::Bpchar(CharLength::new(3)));
    let context = || {
        Ctx::with_columns(vec![
            ("i2".into(), column(Type::Builtin(BuiltinType::Smallint), false)),
            ("i4".into(), column(Type::Builtin(BuiltinType::Integer), false)),
            ("i8".into(), column(Type::Builtin(BuiltinType::Bigint), false)),
            ("o".into(), column(Type::Builtin(BuiltinType::Oid), false)),
            ("c".into(), column(bpchar(), false)),
            ("named_c".into(), column(bpchar(), false).with_collation(named)),
            (
                "other_c".into(),
                column(bpchar(), false)
                    .with_collation(TextRules { collation: Collation::Named(1), ..named }),
            ),
            ("x".into(), column(Type::Builtin(BuiltinType::Text), false)),
            ("v".into(), column(Type::Builtin(BuiltinType::Varchar(None)), false)),
            ("n".into(), column(Type::Builtin(BuiltinType::Name), false)),
            ("tm".into(), column(Type::Builtin(BuiltinType::Time(None)), false)),
            ("ttz".into(), column(Type::Builtin(BuiltinType::TimeTz(None)), false)),
            (
                "iv".into(),
                column(Type::Builtin(BuiltinType::Interval(IntervalTypmod::UNMODIFIED)), false),
            ),
            ("ip".into(), column(Type::Builtin(BuiltinType::Inet), false)),
            ("net".into(), column(Type::Builtin(BuiltinType::Cidr), false)),
        ])
    };
    // Each pair is one PostgreSQL 18 compares through a cross-type operator
    // or an implicit cast that never raises.
    let raising = [
        "i2 = o",
        "o < i4",
        "c = x",
        "v < c",
        "c <= n",
        "tm = ttz",
        "ttz > tm",
        "tm < iv",
        "iv = tm",
        "ip = net",
        "net < ip",
        "c = c",
        "c < named_c",
        "c IN (named_c)",
    ]
    .into_iter()
    .filter(|sql| read(context(), sql).may_raise())
    .collect::<Vec<_>>();
    assert_eq!(raising, Vec::<&str>::new());
    // A `bigint` past the `oid` range raises as it converts.
    assert_eq!(read(context(), "i8 = o").raises(), Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE));
    // Two different collations other than the default leave the comparison
    // without one.
    for sql in ["named_c < n", "named_c < other_c"] {
        assert_eq!(
            read(context(), sql).raises(),
            Raises::Only(pg::INDETERMINATE_COLLATION),
            "{sql}"
        );
    }
}

/// PostgreSQL 18.7 refuses the operator or the cast while it parses, before
/// the operand runs.
#[test]
fn a_refused_operator_or_cast_over_a_raising_operand_raises_its_refusal() {
    for (sql, sqlstate) in [
        ("1 / 0 = true", pg::UNDEFINED_FUNCTION),
        ("1 / 0 + true", pg::UNDEFINED_FUNCTION),
        ("CAST(1 / 0 AS date)", pg::CANNOT_COERCE),
    ] {
        let evaluation = read(context(), sql);
        assert!(evaluation.always_raises(), "{sql}");
        assert_eq!(evaluation.raises(), Raises::Only(sqlstate), "{sql}");
    }
}

#[test]
fn operands_raising_different_sqlstates_leave_none_known() {
    let evaluation = read(context(), "1 / 0 + (2147483647 + 1)");
    assert!(evaluation.always_raises());
    assert_eq!(evaluation.raises().sqlstate(), None);
}

#[test]
fn a_zero_divisor_raises_on_every_row() {
    for sql in ["id / 0", "id % 0", "id / (2 - 2)", "id / 0.0", "id * 1.0 / 0"] {
        assert!(read(context(), sql).always_raises(), "{sql}");
    }
    let comparison = read(context(), "id / 0 = 1");
    assert!(comparison.always_raises());
    assert!(!comparison.may_be_true());
}

#[test]
fn a_zero_divisor_answers_null_for_a_null_operand() {
    for sql in ["n / 0", "x / (n * 0)"] {
        let evaluation = read(integers(), sql);
        assert!(evaluation.may_be_null(), "{sql}");
        assert!(evaluation.may_raise(), "{sql}");
        assert!(evaluation.values().is_empty(), "{sql}");
    }
}

/// A strict call raises with an argument that always raises, save where the
/// planner folds it to `NULL` over a `NULL` constant argument first. A call
/// the planner may inline, or one the context does not name, may skip it.
#[test]
fn a_call_raises_with_an_argument_that_always_raises() {
    let callee = |null_input, inlinable| {
        Callee::new(
            Some(Builtin::Mod),
            null_input,
            NullResult::OnlyOnNullInput,
            Volatility::Immutable,
            CalleeKind::Normal,
            INTEGER,
            false,
            true,
            inlinable,
            0,
        )
    };
    let context = || {
        integers()
            .with_callee("mod", builtin_callee(Builtin::Mod, INTEGER))
            .with_callee("lenient", callee(NullInput::CalledOnNull(Vec::new()), false))
            .with_callee("inlined", callee(NullInput::Strict, true))
    };
    for sql in ["mod(x / 0, y)", "mod(x, y / 0)", "mod(x / 0, n)", "lenient(x / 0, NULL::integer)"]
    {
        assert!(read(context(), sql).always_raises(), "{sql}");
    }
    let folded = read(context(), "mod(x / 0, NULL::integer)");
    assert!(!folded.always_raises());
    assert!(folded.may_be_null());
    for sql in ["inlined(x / 0, y)", "unnamed(x / 0, y)"] {
        let skipped = read(context(), sql);
        assert!(skipped.may_raise() && !skipped.always_raises(), "{sql}");
    }
}

#[test]
fn a_zero_divisor_keeps_a_nan_dividend() {
    let numbers = || {
        Ctx::with_columns(vec![
            ("amount".into(), column(Type::Builtin(BuiltinType::Numeric(None)), false)),
            ("ratio".into(), column(Type::Builtin(BuiltinType::DoublePrecision), false)),
        ])
    };
    let nan = PgValue::Numeric(PgNumeric::NAN);
    let float_nan = PgValue::Float8(PgFloat8::from(f64::NAN));
    let constant = read(numbers(), "CAST('NaN' AS numeric) / 0");
    assert_eq!(constant.constant(), Some(&nan));
    for (sql, nan) in [("amount / 0", &nan), ("amount % 0", &nan), ("ratio / 0", &float_nan)] {
        let evaluation = read(numbers(), sql);
        assert!(evaluation.may_raise(), "{sql}");
        assert!(evaluation.may_be(nan), "{sql}");
        assert!(!evaluation.may_be(&PgValue::Numeric(PgNumeric::from(1_i64))), "{sql}");
        assert!(!evaluation.may_be(&PgValue::Float8(PgFloat8::from(1.0))), "{sql}");
    }
}

#[test]
fn a_divisor_that_may_be_zero_leaves_the_quotient_open() {
    let evaluation = read(integers(), "x / y");
    assert!(evaluation.may_raise());
    assert!(evaluation.may_be(&PgValue::Integer(1)));
}

#[test]
fn an_integer_division_folds_to_the_floor() {
    let evaluation = read(context(), "7 / 2");
    assert_eq!(evaluation.constant(), Some(&PgValue::Integer(3)));
}

#[test]
fn a_numeric_division_keeps_ten_extra_digits() {
    let evaluation = read(context(), "7.0 / 2");
    let constant = evaluation.constant().expect("a numeric division is a constant");
    let PgValue::Numeric(numeric) = constant else {
        panic!("the constant is numeric");
    };
    assert_eq!(numeric.to_string(), "3.5000000000000000");
}

#[test]
fn a_concat_with_a_null_operand_is_always_null() {
    let evaluation = read(context(), "'a' || NULL");
    assert!(evaluation.is_always_null());
}

#[test]
fn nullif_of_equal_arguments_is_always_null() {
    let evaluation = read(context(), "nullif(1, 1)");
    assert!(evaluation.is_always_null());
}

#[test]
fn or_with_null_keeps_the_truth() {
    let evaluation = read(context(), "true OR NULL");
    assert!(evaluation.may_be_true());
    assert!(!evaluation.may_be_false());
    assert!(!evaluation.may_be_null());
}

#[test]
fn a_case_with_a_null_condition_skips_the_branch() {
    let evaluation = read(context(), "CASE WHEN NULL THEN 1 ELSE 2 END");
    assert_eq!(evaluation.constant(), Some(&PgValue::Integer(2)));
}

#[test]
fn equality_with_a_null_literal_is_always_null() {
    let evaluation = read(context(), "x = NULL");
    assert!(evaluation.is_always_null());
}

#[test]
fn an_in_over_only_a_null_member_is_never_true() {
    let evaluation = read(context(), "x IN (NULL)");
    assert!(!evaluation.may_be_true());
}

#[test]
fn an_equality_true_restriction_keeps_the_value() {
    let guarantees = restrict(context(), "x = 'read'", Outcomes::TRUE);
    let x = guarantees.reference(&"x".to_string()).expect("the condition names x");
    assert!(!x.may_be_null());
    assert_eq!(x.values(), &Values::Listed([PgValue::Text("read".into())].into()));
}

#[test]
fn an_in_true_restriction_keeps_the_members() {
    let guarantees = restrict(context(), "x IN ('read', 'write')", Outcomes::TRUE);
    let x = guarantees.reference(&"x".to_string()).expect("the condition names x");
    assert!(!x.may_be_null());
    let Values::Listed(listed) = x.values() else {
        panic!("the restriction lists the members");
    };
    assert_eq!(listed.len(), 2);
}

#[test]
fn an_is_null_true_restriction_keeps_only_null() {
    let guarantees = restrict(context(), "x IS NULL", Outcomes::TRUE);
    let x = guarantees.reference(&"x".to_string()).expect("the condition names x");
    assert!(x.may_be_null());
}

#[test]
fn an_is_not_null_true_restriction_drops_null() {
    let guarantees = restrict(context(), "x IS NOT NULL", Outcomes::TRUE);
    let x = guarantees.reference(&"x".to_string()).expect("the condition names x");
    assert!(!x.may_be_null());
}

#[test]
fn a_postfix_null_test_reads_like_its_infix_spelling() {
    for (postfix, infix) in
        [("x ISNULL", "x IS NULL"), ("x NOTNULL", "x IS NOT NULL"), ("x NOT NULL", "x IS NOT NULL")]
    {
        assert_eq!(read(context(), postfix), read(context(), infix), "{postfix}");
        for outcomes in [Outcomes::TRUE, Outcomes::FALSE] {
            let written = restrict(context(), postfix, outcomes);
            let canonical = restrict(context(), infix, outcomes);
            let x = "x".to_string();
            assert_eq!(written.reference(&x), canonical.reference(&x), "{postfix}");
            assert!(written.reference(&x).is_some(), "{postfix}");
        }
    }
}

#[test]
fn a_scalar_subquery_over_one_row_keeps_the_value_unknown() {
    let evaluation = column(Type::Builtin(BuiltinType::Text), false);
    let context =
        Ctx::with_columns(vec![("x".into(), column(Type::Builtin(BuiltinType::Text), true))])
            .with_query(QueryEvaluation::new(Rows::ONE, Some(vec![evaluation]), false));
    let evaluation = read(context, "(SELECT note FROM t) = 'read'");
    assert!(evaluation.may_be_true());
    assert!(evaluation.may_be_false());
}

fn length_callee() -> Callee<String> {
    builtin_callee(Builtin::Length, Type::Builtin(BuiltinType::Integer))
}

#[test]
fn a_length_comparison_counts_the_characters() {
    // `length(x) = 3` holds only for three-character `x`, which are not
    // `NULL`
    let guarantees =
        restrict(context().with_callee("length", length_callee()), "length(x) = 3", Outcomes::TRUE);
    let x = guarantees.reference(&"x".to_string()).expect("the condition names x");
    assert!(!x.may_be_null());
    let Values::Unlisted(unlisted) = x.values() else {
        panic!("the restriction stays unlisted");
    };
    assert_eq!(
        unlisted.length,
        Interval { low: core::ops::Bound::Included(3), high: core::ops::Bound::Included(3) }
    );
    assert!(unlisted.numbers.is_unbounded());
}

#[test]
fn a_window_length_comparison_counts_nothing() {
    // A windowed call does not count its argument, so `x` is left alone
    let guarantees = restrict(
        context().with_callee("length", length_callee()),
        "length(x) OVER () = 3",
        Outcomes::TRUE,
    );
    assert_eq!(guarantees.reference(&"x".to_string()), None);
}

#[test]
fn a_call_with_no_arguments_counts_nothing() {
    // `current_timestamp` spells no argument list to count
    let guarantees = restrict(context(), "current_timestamp = x", Outcomes::TRUE);
    let x = guarantees.reference(&"x".to_string()).expect("the condition names x");
    assert!(!x.may_be_null());
    let Values::Unlisted(unlisted) = x.values() else {
        panic!("the restriction stays unlisted");
    };
    // No length constraint: the hull a fresh text reading carries
    assert_eq!(
        unlisted.length,
        Interval { low: core::ops::Bound::Included(0), high: core::ops::Bound::Unbounded }
    );
}

#[test]
fn a_length_with_two_arguments_counts_nothing() {
    // More than one argument is not the `length(text)` form
    let guarantees = restrict(
        context().with_callee("length", length_callee()),
        "length(x, 'a') = 3",
        Outcomes::TRUE,
    );
    assert_eq!(guarantees.reference(&"x".to_string()), None);
}

#[test]
fn a_null_upper_result_comes_from_a_null_input() {
    // `upper(x) = 'A'` being `NULL` with a non-`NULL` right side means
    // `upper(x)` was `NULL`, and PostgreSQL's `upper` returns `NULL` exactly
    // on a `NULL` argument, so `x` was `NULL`
    let guarantees = restrict(
        context()
            .with_callee("upper", builtin_callee(Builtin::Upper, Type::Builtin(BuiltinType::Text))),
        "upper(x) = 'A'",
        Outcomes::NULL,
    );
    let x = guarantees.reference(&"x".to_string()).expect("the result names x");
    assert!(x.may_be_null());
    assert!(x.values().is_empty());
}

/// A catalog function the context declares to return `NULL` only on a
/// `NULL` argument and never to raise, such as `now()`, which takes none.
fn now_callee() -> Callee<String> {
    Callee::new(
        None,
        NullInput::Strict,
        NullResult::OnlyOnNullInput,
        Volatility::Stable,
        CalleeKind::Normal,
        Type::Builtin(BuiltinType::TimestampTz(None)),
        false,
        false,
        false,
        0,
    )
}

#[test]
fn a_function_returning_null_only_on_null_input_without_arguments_is_never_null() {
    for sql in ["now() IS NULL", "pg_catalog.now() IS NULL", "CURRENT_TIMESTAMP IS NULL"] {
        let context = context().with_callee("now", now_callee());
        assert_eq!(read(context, sql).outcomes(), Outcomes::FALSE, "{sql}");
    }
    let guarantees =
        restrict(context().with_callee("now", now_callee()), "now() IS NULL", Outcomes::TRUE);
    assert!(guarantees.is_impossible());
}

/// `builtin`, `num_nonnulls` or `num_nulls`, as `pg_proc` declares it, called
/// on `NULL` input with nothing in the declaration bounding its `NULL`
/// results or its errors.
fn null_count_callee(builtin: Builtin) -> Callee<String> {
    Callee::new(
        Some(builtin),
        NullInput::CalledOnNull(vec![]),
        NullResult::AnyInput,
        Volatility::Immutable,
        CalleeKind::Normal,
        Type::Builtin(BuiltinType::Integer),
        false,
        true,
        false,
        0,
    )
}

/// The nullable integers `a` and `b`, the non-`NULL` integer `id`,
/// `num_nonnulls` and `num_nulls`.
fn null_counting() -> Ctx {
    Ctx::with_columns(vec![
        ("a".into(), column(Type::Builtin(BuiltinType::Integer), true)),
        ("b".into(), column(Type::Builtin(BuiltinType::Integer), true)),
        ("id".into(), column(Type::Builtin(BuiltinType::Integer), false)),
    ])
    .with_callee("num_nonnulls", null_count_callee(Builtin::NumNonnulls))
    .with_callee("num_nulls", null_count_callee(Builtin::NumNulls))
}

/// The outcomes `asked` may take on the rows where `held` is true.
fn truth_under(held: &str, asked: &str) -> Outcomes {
    let dialect = PostgreSqlDialect {};
    let guarantees = restrict(null_counting(), held, Outcomes::TRUE);
    evaluate(&parse(asked), &dialect, &mut null_counting(), &guarantees)
        .expect("the context resolves")
        .outcomes()
}

#[test]
fn null_counts_read_every_count_the_nullness_admits() {
    let integers =
        |counts: &[i64]| Values::Listed(counts.iter().copied().map(PgValue::Integer).collect());
    for (sql, counts) in [
        ("num_nonnulls(a, b)", integers(&[0, 1, 2])),
        ("num_nulls(a, b)", integers(&[0, 1, 2])),
        ("num_nonnulls(id, NULL)", integers(&[1])),
        ("num_nulls(id, NULL, NULL)", integers(&[2])),
        ("num_nonnulls(a, id, NULL)", integers(&[1, 2])),
        ("num_nulls(a, id, NULL)", integers(&[1, 2])),
    ] {
        let evaluation = read(null_counting(), sql);
        assert_eq!(evaluation.values(), &counts, "{sql}");
        assert!(!evaluation.may_be_null(), "{sql}");
        assert_eq!(evaluation.ty(), Some(&Type::Builtin(BuiltinType::Integer)), "{sql}");
    }
    assert!(!read(null_counting(), "num_nonnulls(a, b)").may_raise());
    assert!(read(null_counting(), "num_nonnulls(a, id / 0)").may_raise());
}

#[test]
fn a_null_count_comparison_reads_the_counts_the_nullness_admits() {
    assert_eq!(truth_under("a IS NULL", "num_nonnulls(a, b) <= 1"), Outcomes::TRUE);
    assert_eq!(truth_under("a IS NULL", "num_nulls(a, b) >= 1"), Outcomes::TRUE);
    assert_eq!(truth_under("num_nonnulls(id, NULL) = 1", "id IS NULL"), Outcomes::FALSE);
    let unbounded = read(null_counting(), "num_nonnulls(a, b) <= 2");
    assert_eq!(unbounded.outcomes(), Outcomes::TRUE);
    assert!(!unbounded.may_raise());
}

#[test]
fn an_extreme_null_count_forces_every_argument() {
    for (held, asked, outcomes) in [
        ("a IS NULL AND (num_nonnulls(a, b) = 0 OR num_nonnulls(a, b) = 2)", "b IS NULL", true),
        (
            "a IS NOT NULL AND (num_nonnulls(a, b) = 0 OR num_nonnulls(a, b) = 2)",
            "b IS NULL",
            false,
        ),
        ("a IS NULL AND (num_nulls(a, b) = 0 OR num_nulls(a, b) = 2)", "b IS NULL", true),
        ("a IS NOT NULL AND (num_nulls(a, b) = 0 OR num_nulls(a, b) = 2)", "b IS NULL", false),
        ("num_nonnulls(a, b) < 1", "a IS NULL AND b IS NULL", true),
        ("num_nonnulls(a, b, id) >= 3", "a IS NULL OR b IS NULL", false),
        ("num_nulls(a, b) IN (2)", "a IS NULL AND b IS NULL", true),
        // Only the other argument reaches the count once `a`'s nullness is
        // known.
        ("a IS NULL AND num_nonnulls(a, b) = 1", "b IS NULL", false),
        ("a IS NOT NULL AND num_nulls(a, b) = 1", "b IS NULL", true),
    ] {
        let expected = if outcomes { Outcomes::TRUE } else { Outcomes::FALSE };
        assert_eq!(truth_under(held, asked), expected, "{held} / {asked}");
    }
}

#[test]
fn an_intermediate_null_count_forces_no_argument() {
    for held in ["num_nonnulls(a, b) = 1", "num_nulls(a, b) = 1", "num_nonnulls(a, b) IN (0, 2)"] {
        for asked in ["a IS NULL", "b IS NULL"] {
            assert_eq!(
                truth_under(held, asked),
                Outcomes::TRUE.union(Outcomes::FALSE),
                "{held} / {asked}"
            );
        }
    }
}

#[test]
fn an_unreachable_null_count_is_impossible() {
    for held in
        ["a IS NULL AND num_nonnulls(a, b) = 2", "num_nulls(id, a) = 2", "num_nonnulls(a) = 2"]
    {
        assert!(restrict(null_counting(), held, Outcomes::TRUE).is_impossible(), "{held}");
    }
}

/// `string_to_array` as `pg_proc` declares it, called on `NULL` input,
/// `NULL` exactly on a `NULL` string, and never raising.
fn string_to_array_callee() -> Callee<String> {
    Callee::new(
        Some(Builtin::StringToArray),
        NullInput::CalledOnNull(vec![0]),
        NullResult::OnlyOnNullInput,
        Volatility::Immutable,
        CalleeKind::Normal,
        Type::Builtin(BuiltinType::TextArray),
        false,
        false,
        false,
        0,
    )
}

/// The nullable text `x`, `string_to_array`, and `"ci"`, a collation that
/// compares case-insensitively and so does not decide `=` by identity.
fn splitting() -> Ctx {
    let case_insensitive = TextRules {
        identity_equality: false,
        collation: Collation::Named(7),
        ..TextRules::DEFAULT
    };
    context()
        .with_callee("string_to_array", string_to_array_callee())
        .with_collation("ci", case_insensitive)
}

/// The array `sql` always reads as, printed as PostgreSQL prints it, or
/// `"NULL"` when it is always `NULL`.
fn folded_array(sql: &str) -> Option<String> {
    let evaluation = read(splitting(), sql);
    if evaluation.is_always_null() {
        return Some("NULL".into());
    }
    match evaluation.constant() {
        Some(PgValue::Array(array)) => Some(array.to_string()),
        _ => None,
    }
}

#[test]
fn string_to_array_of_constants_folds_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, expected) in [
        ("string_to_array(NULL, ',')", "NULL"),
        ("string_to_array(CAST(NULL AS TEXT), NULL)", "NULL"),
        ("string_to_array('', ',')", "{}"),
        ("string_to_array('', NULL)", "{}"),
        ("string_to_array('', '')", "{}"),
        ("string_to_array('abc', NULL)", "{a,b,c}"),
        ("string_to_array('àé', NULL)", "{à,é}"),
        ("string_to_array('abc', NULL, 'b')", "{a,NULL,c}"),
        ("string_to_array('a,b', '')", r#"{"a,b"}"#),
        ("string_to_array('a,b', '', 'a,b')", "{NULL}"),
        ("string_to_array(CAST('notes:read,docs:read' AS TEXT), ',')", "{notes:read,docs:read}"),
        ("string_to_array('a,b,', ',')", r#"{a,b,""}"#),
        ("string_to_array(',a', ',')", r#"{"",a}"#),
        ("string_to_array(',', ',')", r#"{"",""}"#),
        ("string_to_array('a<>b<>c', '<>')", "{a,b,c}"),
        ("string_to_array('aaa', 'aa')", r#"{"",a}"#),
        ("string_to_array('a,*,c', ',', '*')", "{a,NULL,c}"),
        ("string_to_array('a,,c', ',', NULL)", r#"{a,"",c}"#),
        ("string_to_array('a,,c', ',', '')", "{a,NULL,c}"),
        ("string_to_array('x', ',', 'x')", "{NULL}"),
    ] {
        assert_eq!(folded_array(sql).as_deref(), Some(expected), "{sql}");
    }
}

#[test]
fn string_to_array_of_an_unsettled_argument_stays_unknown() {
    for sql in [
        "string_to_array(x, ',')",
        "string_to_array('a,b', x)",
        "string_to_array('a,b', ',', x)",
        // PostgreSQL 18.7 answers `{NULL,b}`, matching the `NULL` string
        // case-insensitively.
        r#"string_to_array('A,b' COLLATE "ci", ',', 'a')"#,
        "string_to_array('a,b')",
        "string_to_array('a,b', ',', '*', '*')",
    ] {
        assert_eq!(folded_array(sql), None, "{sql}");
    }
}

#[test]
fn string_to_array_of_a_null_string_is_null_when_the_context_names_no_nulling_argument() {
    // A context reading `pg_proc` alone knows the function runs on `NULL`
    // input but not which argument nulls the result.
    let callee = Callee::new(
        Some(Builtin::StringToArray),
        NullInput::CalledOnNull(Vec::new()),
        NullResult::AnyInput,
        Volatility::Immutable,
        CalleeKind::Normal,
        Type::Builtin(BuiltinType::TextArray),
        false,
        false,
        false,
        0,
    );
    let evaluation = read(
        context().with_callee("string_to_array", callee),
        "string_to_array(CAST(NULL AS TEXT), ',')",
    );
    assert!(evaluation.is_always_null());
    assert!(!evaluation.may_raise());
}

#[test]
fn a_quantified_comparison_over_string_to_array_settles() {
    // Each answer is PostgreSQL 18.7's.
    let setting = |text: &str| format!("string_to_array(CAST({text} AS TEXT), ',')");
    let members = setting("'notes:read,docs:read'");
    for (sql, expected) in [
        (format!("'docs:read' = ANY({members})"), Outcomes::TRUE),
        (format!("'docs:write' = ANY({members})"), Outcomes::FALSE),
        (format!("'docs:read' = ANY({})", setting("''")), Outcomes::FALSE),
        (format!("'docs:read' = ANY({})", setting("NULL")), Outcomes::NULL),
        (format!("'docs:read' <> ALL({members})"), Outcomes::FALSE),
        (format!("'docs:write' <> ALL({members})"), Outcomes::TRUE),
        (format!("'docs:read' <> ALL({})", setting("''")), Outcomes::TRUE),
        (format!("'docs:read' <> ALL({})", setting("NULL")), Outcomes::NULL),
        ("'z' = ANY(string_to_array('a,*', ',', '*'))".into(), Outcomes::NULL),
        ("'a' = ANY(string_to_array('a,*', ',', '*'))".into(), Outcomes::TRUE),
    ] {
        assert_eq!(outcomes(splitting(), &sql), expected, "{sql}");
    }
}

/// The `left`, `right`, `substr` and `substring` builtins, strict and
/// returning `text`, raising only where their fold does.
fn slicing() -> Ctx {
    context()
        .with_callee("left", builtin_callee(Builtin::Left, Type::Builtin(BuiltinType::Text)))
        .with_callee("right", builtin_callee(Builtin::Right, Type::Builtin(BuiltinType::Text)))
        .with_callee("substr", builtin_callee(Builtin::Substring, Type::Builtin(BuiltinType::Text)))
        .with_callee(
            "substring",
            builtin_callee(Builtin::Substring, Type::Builtin(BuiltinType::Text)),
        )
}

#[test]
fn left_right_and_substring_of_constants_fold_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, expected) in [
        ("left('abcdef', 2)", "ab"),
        ("left('abcdef', -2)", "abcd"),
        ("left('abcdef', 0)", ""),
        ("left('abcdef', 10)", "abcdef"),
        ("left('héllo', 2)", "hé"),
        ("left(NULL::text, 2)", "NULL"),
        ("left('abc', NULL)", "NULL"),
        ("right('abcdef', 2)", "ef"),
        ("right('abcdef', -2)", "cdef"),
        ("right('héllo', 3)", "llo"),
        ("pg_catalog.substr('abcdef', 2, 3)", "bcd"),
        ("pg_catalog.substr('abcdef', 2)", "bcdef"),
        ("pg_catalog.substr('abcdef', 0, 3)", "ab"),
        ("pg_catalog.substr('abcdef', -1, 3)", "a"),
        ("pg_catalog.substr('abcdef', 10)", ""),
        ("pg_catalog.substr('héllo', 2, 2)", "él"),
        ("pg_catalog.substr('abcdef', 2, -1)", "ERROR"),
        ("pg_catalog.substr('abcdef', 2, 2147483647)", "bcdef"),
        ("pg_catalog.substring('abcdef', 2, 3)", "bcd"),
        ("pg_catalog.substring('abcdef', 2)", "bcdef"),
    ] {
        assert_eq!(folded_text(slicing(), sql).as_deref(), Some(expected), "{sql}");
    }
}

#[test]
fn a_text_slice_at_the_range_extremes_folds_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, expected) in [
        ("left('abcdef', -2147483648)", ""),
        ("right('abcdef', -2147483648)", ""),
        ("left('abcdef', 2147483647)", "abcdef"),
        ("right('abcdef', 2147483647)", "abcdef"),
        ("left('', 2)", ""),
        ("left('', -2)", ""),
        ("right('', 2)", ""),
        ("right('', -2)", ""),
        ("pg_catalog.substr('abcdef', -2, 5)", "ab"),
        ("pg_catalog.substr('abcdef', -6, 3)", ""),
        ("pg_catalog.substr('abcdef', -2147483648, 3)", ""),
        ("pg_catalog.substr('abcdef', -2147483648, 2147483647)", ""),
        ("pg_catalog.substr('abcdef', 2147483647, 2147483647)", ""),
        ("pg_catalog.substr('abcdef', 1, 0)", ""),
        ("pg_catalog.substr('abcdef', 2147483647)", ""),
        ("pg_catalog.substr('abcdef', -1)", "abcdef"),
        ("pg_catalog.substr('abcdef', -2147483648)", "abcdef"),
        ("pg_catalog.substr('', 2, 3)", ""),
        ("pg_catalog.substr('日本語のテキスト', 2, 3)", "本語の"),
    ] {
        assert_eq!(folded_text(slicing(), sql).as_deref(), Some(expected), "{sql}");
    }
}

#[test]
fn a_substring_over_a_non_constant_count_may_raise() {
    // A count that is not a constant may be negative, which PostgreSQL
    // refuses.
    let evaluation = read(slicing(), "pg_catalog.substr('abcdef', 2, id)");
    assert!(evaluation.may_raise());
    assert_eq!(evaluation.constant(), None);
}

#[test]
fn a_substring_over_a_constant_pattern_may_raise() {
    // The regular-expression overload's pattern is not an integer, and a
    // pattern is read through a type input that may refuse it.
    let evaluation = read(slicing(), "pg_catalog.substr('abcdef', 'x')");
    assert!(evaluation.may_raise());
}

#[test]
fn a_slice_over_an_untyped_literal_count_may_raise() {
    // An untyped quoted literal is read through the integer input, which
    // may refuse it. PostgreSQL 18.7 refuses left('abcdef', 'x') as
    // invalid input syntax for type integer.
    for sql in
        ["left('abcdef', 'x')", "right('abcdef', 'x')", "pg_catalog.substr('abcdef', 2, 'x')"]
    {
        let evaluation = read(slicing(), sql);
        assert!(evaluation.may_raise(), "{sql}");
        assert_eq!(evaluation.constant(), None, "{sql}");
    }
}

#[test]
fn a_malformed_text_slice_stays_unknown_without_raising() {
    // PostgreSQL refuses a wrong-arity call and a text count at parse
    // time, which the fold does not model, so the call stays unknown.
    for sql in [
        "left('abcdef')",
        "left('abcdef', 2, 3)",
        "pg_catalog.substr('abcdef', 2, 3, 4)",
        "left('abcdef', CAST('x' AS TEXT))",
    ] {
        let evaluation = read(slicing(), sql);
        assert!(!evaluation.may_raise(), "{sql}");
        assert_eq!(evaluation.constant(), None, "{sql}");
    }
}

#[test]
fn a_text_slice_never_raises_over_a_non_constant_argument() {
    // `left` and `right` never raise, and `substr` raises only on a negative
    // count, so every other unsettled argument stays unknown without
    // raising.
    for sql in [
        "left('abcdef', id)",
        "right(x, 2)",
        "left(x, 2)",
        "pg_catalog.substr(x, 2)",
        "pg_catalog.substr('abcdef', id)",
        "pg_catalog.substr('abcdef', id, 3)",
        "pg_catalog.substr(x, 2, 3)",
        "pg_catalog.substring(x, 2)",
    ] {
        let evaluation = read(slicing(), sql);
        assert!(!evaluation.may_raise(), "{sql}");
        assert_eq!(evaluation.constant(), None, "{sql}");
    }
}

/// What PostgreSQL 18.7 answers a folded call with, in the shapes the
/// folds carry.
#[derive(Clone, Copy)]
enum Folded {
    /// A constant value, printed as PostgreSQL prints it.
    Value(&'static str),
    /// Always `NULL`.
    Null,
    /// Always raises `division by zero`.
    Raises,
}

/// Reads `sql` under `context` and checks it answers as PostgreSQL 18.7
/// does.
fn folds_as(context: Ctx, sql: &str, folded: Folded) {
    let evaluation = read(context, sql);
    match folded {
        Folded::Value(text) => {
            assert_eq!(
                evaluation.constant().map(ToString::to_string).as_deref(),
                Some(text),
                "{sql}"
            );
        }
        Folded::Null => assert!(evaluation.is_always_null(), "{sql}"),
        Folded::Raises => assert!(evaluation.always_raises(), "{sql}"),
    }
}

#[test]
fn mod_of_constants_folds_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, folded) in [
        ("mod(7, 3)", Folded::Value("1")),
        ("mod(-7, 3)", Folded::Value("-1")),
        ("mod(7, -3)", Folded::Value("1")),
        ("mod(-2147483648, -1)", Folded::Value("0")),
        ("mod(7, 0)", Folded::Raises),
        ("mod(5, NULL)", Folded::Null),
    ] {
        folds_as(context().with_callee("mod", builtin_callee(Builtin::Mod, INTEGER)), sql, folded);
    }
    for (sql, folded) in [
        ("mod(CAST(7 AS BIGINT), 3)", Folded::Value("1")),
        ("mod(CAST(-9223372036854775807 - 1 AS BIGINT), -1)", Folded::Value("0")),
        ("mod(5, CAST(3 AS BIGINT))", Folded::Value("2")),
    ] {
        folds_as(
            context().with_callee(
                "mod",
                builtin_callee(Builtin::Mod, Type::Builtin(BuiltinType::Bigint)),
            ),
            sql,
            folded,
        );
    }
    let smallint = builtin_callee(Builtin::Mod, Type::Builtin(BuiltinType::Smallint));
    folds_as(
        context().with_callee("mod", smallint),
        "mod(CAST(7 AS SMALLINT), CAST(3 AS SMALLINT))",
        Folded::Value("1"),
    );
    for (sql, folded) in [
        ("mod(7.5, 2)", Folded::Value("1.5")),
        ("mod(-7.5, 2)", Folded::Value("-1.5")),
        ("mod(7, 2.5)", Folded::Value("2.0")),
        ("mod(1.0, 0.3)", Folded::Value("0.1")),
        ("mod(CAST('Infinity' AS NUMERIC), 3)", Folded::Value("NaN")),
        ("mod(CAST(5 AS NUMERIC), CAST('Infinity' AS NUMERIC))", Folded::Value("5")),
        ("mod(7.5, 0)", Folded::Raises),
    ] {
        folds_as(
            context().with_callee(
                "mod",
                builtin_callee(Builtin::Mod, Type::Builtin(BuiltinType::Numeric(None))),
            ),
            sql,
            folded,
        );
    }
}

/// The context with `date_trunc` returning `timestamp`.
fn truncating_timestamps() -> Ctx {
    context().with_callee(
        "date_trunc",
        builtin_callee(Builtin::DateTrunc, Type::Builtin(BuiltinType::Timestamp(None))),
    )
}

/// The context with `date_trunc` returning `interval`.
fn truncating_intervals() -> Ctx {
    context().with_callee(
        "date_trunc",
        builtin_callee(
            Builtin::DateTrunc,
            Type::Builtin(BuiltinType::Interval(IntervalTypmod::UNMODIFIED)),
        ),
    )
}

/// The context with `date_trunc` of a `timestamptz`, reading the session
/// `TimeZone` in its two-argument form.
fn truncating_instants() -> Ctx {
    context().with_callee(
        "date_trunc",
        builtin_callee(Builtin::DateTrunc, Type::Builtin(BuiltinType::TimestampTz(None))),
    )
}

/// The text `sql` always reads as, printed as PostgreSQL prints it, or
/// `"ERROR"` when it always raises and `"NULL"` when it is always `NULL`.
fn folded_text(context: Ctx, sql: &str) -> Option<String> {
    let evaluation = read(context, sql);
    if evaluation.always_raises() {
        return Some("ERROR".into());
    }
    if evaluation.is_always_null() {
        return Some("NULL".into());
    }
    evaluation.constant().map(ToString::to_string)
}

#[test]
fn date_trunc_of_a_constant_timestamp_folds_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, expected) in [
        ("date_trunc('day', TIMESTAMP '2026-12-06 13:45:30.5')", "2026-12-06 00:00:00"),
        ("date_trunc('hour', TIMESTAMP '2026-12-06 13:45:30.5')", "2026-12-06 13:00:00"),
        ("date_trunc('week', TIMESTAMP '2026-12-06 13:45:30')", "2026-11-30 00:00:00"),
        ("date_trunc('month', TIMESTAMP '2026-12-06 13:45:30')", "2026-12-01 00:00:00"),
        ("date_trunc('quarter', TIMESTAMP '2026-12-06 13:45:30')", "2026-10-01 00:00:00"),
        ("date_trunc('MONTH', TIMESTAMP '2026-12-06 13:45:30')", "2026-12-01 00:00:00"),
        ("date_trunc('day', TIMESTAMP 'infinity')", "infinity"),
        ("date_trunc(NULL, TIMESTAMP '2026-12-06')", "NULL"),
    ] {
        assert_eq!(folded_text(truncating_timestamps(), sql).as_deref(), Some(expected), "{sql}");
    }
}

#[test]
fn sign_of_constants_folds_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, folded) in [
        ("sign(-3.5)", Folded::Value("-1")),
        ("sign(0.0)", Folded::Value("0")),
        ("sign(2.50)", Folded::Value("1")),
        ("sign(CAST(-5 AS NUMERIC))", Folded::Value("-1")),
        ("sign(CAST('NaN' AS NUMERIC))", Folded::Value("NaN")),
        ("sign(CAST('-Infinity' AS NUMERIC))", Folded::Value("-1")),
        ("sign(CAST(NULL AS NUMERIC))", Folded::Null),
    ] {
        folds_as(
            context().with_callee(
                "sign",
                builtin_callee(Builtin::Sign, Type::Builtin(BuiltinType::Numeric(None))),
            ),
            sql,
            folded,
        );
    }
}

#[test]
fn date_trunc_of_a_constant_interval_folds_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, expected) in [
        ("date_trunc('hour', INTERVAL '1 day 26 hours 30 minutes')", "1 day 26:00:00"),
        ("date_trunc('day', INTERVAL '40 days 3 hours')", "40 days"),
        ("date_trunc('month', INTERVAL '14 months 3 days')", "1 year 2 mons"),
    ] {
        assert_eq!(folded_text(truncating_intervals(), sql).as_deref(), Some(expected), "{sql}");
    }
}

#[test]
fn a_sign_of_an_untyped_literal_stays_unknown() {
    // PostgreSQL reads the literal through `numeric`'s input function,
    // which may refuse it.
    let numeric = builtin_callee(Builtin::Sign, Type::Builtin(BuiltinType::Numeric(None)));
    let evaluation = read(context().with_callee("sign", numeric), "sign('3.5')");
    assert_eq!(evaluation.constant(), None);
    assert!(evaluation.may_raise());
}

#[test]
fn a_mod_by_a_zero_divisor_may_raise_but_by_three_does_not() {
    let modded =
        |sql: &str| read(integers().with_callee("mod", builtin_callee(Builtin::Mod, INTEGER)), sql);
    assert!(modded("mod(n, 0)").may_raise());
    assert!(!modded("mod(n, 3)").may_raise());
}

/// The five array-size functions as `pg_proc` declares them, each returning
/// `integer`, over a nullable `integer[]` column `a`.
fn array_sizes() -> Ctx {
    Ctx::with_columns(vec![("a".into(), column(Type::Builtin(BuiltinType::IntegerArray), true))])
        .with_callee(
            "cardinality",
            builtin_callee(Builtin::Cardinality, Type::Builtin(BuiltinType::Integer)),
        )
        .with_callee(
            "array_length",
            builtin_callee(Builtin::ArrayLength, Type::Builtin(BuiltinType::Integer)),
        )
        .with_callee(
            "array_lower",
            builtin_callee(Builtin::ArrayLower, Type::Builtin(BuiltinType::Integer)),
        )
        .with_callee(
            "array_upper",
            builtin_callee(Builtin::ArrayUpper, Type::Builtin(BuiltinType::Integer)),
        )
        .with_callee(
            "array_ndims",
            builtin_callee(Builtin::ArrayNdims, Type::Builtin(BuiltinType::Integer)),
        )
}

/// The answer `sql` folds to, printed as PostgreSQL prints an integer, or
/// `"NULL"` when the call is always `NULL`.
fn folded_size(sql: &str) -> Option<String> {
    let evaluation = read(array_sizes(), sql);
    if evaluation.is_always_null() {
        return Some("NULL".into());
    }
    evaluation.constant().map(ToString::to_string)
}

#[test]
fn array_size_functions_fold_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, expected) in [
        ("cardinality(ARRAY[1,2,3])", "3"),
        ("cardinality(CAST('{}' AS INT[]))", "0"),
        ("cardinality(ARRAY[[1,2],[3,4],[5,6]])", "6"),
        ("cardinality(ARRAY[NULL,NULL]::int[])", "2"),
        ("cardinality(NULL::int[])", "NULL"),
        ("array_length(ARRAY[1,2,3], 1)", "3"),
        ("array_length(ARRAY[1,2,3], 2)", "NULL"),
        ("array_length(ARRAY[1,2,3], 0)", "NULL"),
        ("array_length(CAST('{}' AS INT[]), 1)", "NULL"),
        ("array_length(ARRAY[[1,2],[3,4],[5,6]], 2)", "2"),
        ("array_length(ARRAY[1,2,3], NULL)", "NULL"),
        ("array_length(CAST('[0:2]={7,8,9}' AS INT[]), 1)", "3"),
        ("array_lower(CAST('[0:2]={7,8,9}' AS INT[]), 1)", "0"),
        ("array_upper(CAST('[0:2]={7,8,9}' AS INT[]), 1)", "2"),
        ("array_lower(CAST('{}' AS INT[]), 1)", "NULL"),
        ("array_upper(ARRAY[1,2,3], 1)", "3"),
        ("array_ndims(ARRAY[[1,2],[3,4]])", "2"),
        ("array_ndims(CAST('{}' AS INT[]))", "NULL"),
    ] {
        assert_eq!(folded_size(sql).as_deref(), Some(expected), "{sql}");
    }
}

#[test]
fn date_trunc_of_an_instant_in_a_fixed_zone_folds_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's, read in the zero-offset zone.
    for (sql, expected) in [
        (
            "date_trunc('day', TIMESTAMP WITH TIME ZONE '2026-12-06 23:45:30+00', 'GMT')",
            "2026-12-06 00:00:00+00",
        ),
        (
            "date_trunc('hour', TIMESTAMP WITH TIME ZONE '2026-12-06 23:45:30+00', 'GMT')",
            "2026-12-06 23:00:00+00",
        ),
    ] {
        assert_eq!(folded_text(truncating_instants(), sql).as_deref(), Some(expected), "{sql}");
    }
}

/// `round` as `pg_proc` declares its `numeric` overload: strict, immutable,
/// ordinary, and raising only where its fold does.
fn round_callee() -> Callee<String> {
    builtin_callee(Builtin::Round, Type::Builtin(BuiltinType::Numeric(None)))
}

/// `trunc` as `pg_proc` declares its `numeric` overload.
fn trunc_callee() -> Callee<String> {
    builtin_callee(Builtin::Trunc, Type::Builtin(BuiltinType::Numeric(None)))
}

/// The number `sql` always reads as under `context`, printed as PostgreSQL
/// prints it, or `"NULL"` when it is always `NULL`.
fn folded_number(context: Ctx, sql: &str) -> Option<String> {
    let evaluation = read(context, sql);
    if evaluation.is_always_null() {
        return Some("NULL".into());
    }
    evaluation.constant().map(ToString::to_string)
}

#[test]
fn round_of_constants_folds_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, expected) in [
        ("round(2.5)", "3"),
        ("round(-2.5)", "-3"),
        ("round(2.4)", "2"),
        ("round(0.0)", "0"),
        ("round(1.2345, 2)", "1.23"),
        ("round(1.235, 2)", "1.24"),
        ("round(-1.235, 2)", "-1.24"),
        ("round(1234.5678, -2)", "1200"),
        ("round(1234.5678, 0)", "1235"),
        ("round(1.5, 5)", "1.50000"),
        ("round(9.9, -1)", "10"),
        ("round(99999.5, -5)", "100000"),
        ("round(5.5, -1000)", "0"),
        ("round(5, 1)", "5.0"),
        ("round(CAST(1.23 AS NUMERIC(5,2)), 1)", "1.2"),
        ("round(CAST('NaN' AS NUMERIC))", "NaN"),
        ("round(CAST('Infinity' AS NUMERIC), 2)", "Infinity"),
        ("round(CAST(NULL AS NUMERIC))", "NULL"),
        ("round(1.5, NULL)", "NULL"),
    ] {
        let context = context().with_callee("round", round_callee());
        assert_eq!(folded_number(context, sql).as_deref(), Some(expected), "{sql}");
    }
}

#[test]
fn cardinality_of_a_column_stays_unknown_and_never_raises() {
    let evaluation = read(array_sizes(), "cardinality(a)");
    assert!(evaluation.constant().is_none());
    assert!(!evaluation.may_raise());
}

#[test]
fn array_size_of_an_untyped_literal_stays_unknown_and_may_raise() {
    // The literal reads through the array type's input function, which may
    // refuse it, so the call keeps its raise and its value stays unknown.
    let evaluation = read(array_sizes(), "cardinality('{1,2,3}')");
    assert!(evaluation.constant().is_none());
    assert!(evaluation.may_raise());
    // An untyped literal at the dimension reads through the integer input
    // function, which may refuse it, so the call keeps its raise.
    let evaluation = read(array_sizes(), "array_length(ARRAY[1,2,3], 'x')");
    assert!(evaluation.constant().is_none());
    assert!(evaluation.may_raise());
    // A quoted dimension over a nullable array column keeps the column's
    // nullability, because the functions are strict.
    let evaluation = read(array_sizes(), "array_length(a, '1')");
    assert!(evaluation.constant().is_none());
    assert!(evaluation.may_be_null());
    assert!(evaluation.may_raise());
}

#[test]
fn date_trunc_of_a_refused_unit_raises() {
    // Each refusal is PostgreSQL 18.7's.
    let fortnight =
        read(truncating_timestamps(), "date_trunc('fortnight', TIMESTAMP '2026-12-06')");
    assert!(fortnight.always_raises());
    let week = read(truncating_intervals(), "date_trunc('week', INTERVAL '40 days')");
    assert!(week.always_raises());
}

#[test]
fn date_trunc_beyond_the_timestamp_range_raises() {
    // Each refusal is PostgreSQL 18.7's.
    let timestamp =
        read(truncating_timestamps(), "date_trunc('century', TIMESTAMP '4713-01-01 BC')");
    assert!(timestamp.always_raises());
    let instant = read(
        truncating_instants(),
        "date_trunc('century', TIMESTAMP WITH TIME ZONE '4713-01-01 00:00:00 BC+01', '+01')",
    );
    assert!(instant.always_raises());
}

#[test]
fn date_trunc_of_a_zone_the_crate_cannot_read_stays_unknown() {
    // The options carry no `TimeZone`, and IANA zones need the `tzdb` feature.
    for sql in [
        "date_trunc('day', TIMESTAMP WITH TIME ZONE '2026-12-06 13:45:30+00')",
        "date_trunc('day', DATE '2026-12-06')",
        "date_trunc('day', TIMESTAMP WITH TIME ZONE '2026-12-06 13:45:30+00', 'Europe/Rome')",
        "date_trunc('day', TIMESTAMP WITH TIME ZONE '2026-12-06 23:45:30+00', 'Europe/Rome')",
        "date_trunc('day', TIMESTAMP WITH TIME ZONE '2026-12-06 13:45:30+00', x)",
    ] {
        let evaluation = read(truncating_instants(), sql);
        assert!(evaluation.constant().is_none(), "{sql}");
        assert!(evaluation.may_raise(), "{sql}");
    }
}

#[test]
fn date_trunc_of_an_unsettled_argument_stays_unknown() {
    for sql in [
        "date_trunc(x, TIMESTAMP '2026-12-06')",
        "date_trunc('day', x)",
        "date_trunc('day', TIMESTAMP '2026-12-06', x)",
        "date_trunc('day', '2026-12-06')",
    ] {
        let evaluation = read(truncating_timestamps(), sql);
        assert!(evaluation.constant().is_none(), "{sql}");
        assert!(evaluation.may_raise(), "{sql}");
    }
}

#[test]
fn date_trunc_of_the_wrong_number_of_arguments_stays_unknown() {
    for sql in ["date_trunc('day')", "date_trunc('day', TIMESTAMP '2026-12-06', '+01', 'extra')"] {
        let evaluation = read(truncating_timestamps(), sql);
        assert!(evaluation.constant().is_none(), "{sql}");
    }
}

#[test]
fn position_of_two_arguments_parses_as_a_call() {
    // `POSITION(a IN b)` parses into `Expr::Position`, while the function
    // form parses into `Expr::Function`.
    assert!(matches!(
        parse("pg_catalog.position('SMP-0042', '-')"),
        sqlparser::ast::Expr::Function(_)
    ));
}

#[test]
fn text_search_of_an_unsettled_argument_stays_unknown() {
    for sql in [
        "strpos(x, '-')",
        "strpos('SMP-0042', x)",
        "starts_with(x, 'SMP-')",
        "replace(x, '-', '+')",
        "replace('a-b-c', '-', x)",
    ] {
        let evaluation = read(text_search(), sql);
        assert!(evaluation.constant().is_none(), "{sql}");
        assert!(!evaluation.may_raise(), "{sql}");
    }
}

#[test]
fn text_search_of_a_wrong_arity_call_stays_unknown() {
    for sql in ["strpos('SMP-0042')", "starts_with('SMP')", "replace('a-b-c', '-')"] {
        let evaluation = read(text_search(), sql);
        assert!(evaluation.constant().is_none(), "{sql}");
        assert!(!evaluation.may_raise(), "{sql}");
    }
}

/// `strpos`, `position`, `starts_with` and `replace` as `pg_proc` declares
/// them, strict and immutable.
fn text_search() -> Ctx {
    context()
        .with_callee("strpos", builtin_callee(Builtin::Strpos, INTEGER))
        .with_callee("position", builtin_callee(Builtin::Strpos, INTEGER))
        .with_callee(
            "starts_with",
            builtin_callee(Builtin::StartsWith, Type::Builtin(BuiltinType::Boolean)),
        )
        .with_callee("replace", builtin_callee(Builtin::Replace, Type::Builtin(BuiltinType::Text)))
}

#[test]
fn text_search_of_constants_folds_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, expected) in [
        ("starts_with('SMP-0042', 'SMP-')", PgValue::Boolean(true)),
        ("starts_with('SMP-0042', 'smp-')", PgValue::Boolean(false)),
        ("starts_with('SMP', '')", PgValue::Boolean(true)),
        ("starts_with('', 'a')", PgValue::Boolean(false)),
        ("strpos('SMP-0042', '-')", PgValue::Integer(4)),
        ("strpos('SMP-0042', 'x')", PgValue::Integer(0)),
        ("strpos('SMP-0042', '')", PgValue::Integer(1)),
        ("strpos('héllo', 'l')", PgValue::Integer(3)),
        ("pg_catalog.position('SMP-0042', '-')", PgValue::Integer(4)),
        ("replace('a-b-c', '-', '+')", PgValue::Text("a+b+c".into())),
        ("replace('abc', '', 'x')", PgValue::Text("abc".into())),
        ("replace('aaa', 'aa', 'b')", PgValue::Text("ba".into())),
    ] {
        let evaluation = read(text_search(), sql);
        assert_eq!(evaluation.constant(), Some(&expected), "{sql}");
    }
}

#[test]
fn trunc_of_constants_folds_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, expected) in [
        ("trunc(2.7)", "2"),
        ("trunc(-2.7)", "-2"),
        ("trunc(-0.5)", "0"),
        ("trunc(1.2399, 2)", "1.23"),
        ("trunc(1234.5678, -2)", "1200"),
        ("trunc(5, 1)", "5.0"),
        ("trunc(CAST('NaN' AS NUMERIC))", "NaN"),
        ("trunc(CAST('-Infinity' AS NUMERIC))", "-Infinity"),
        ("trunc(1.5, NULL)", "NULL"),
    ] {
        let context = context().with_callee("trunc", trunc_callee());
        assert_eq!(folded_number(context, sql).as_deref(), Some(expected), "{sql}");
    }
}

#[test]
fn text_search_under_a_nondeterministic_collation_stays_unknown_and_may_raise() {
    // PostgreSQL 18.7 may refuse the call under a collation that does not
    // decide `=` by identity, so the fold names no value and may raise.
    let case_insensitive = TextRules {
        identity_equality: false,
        collation: Collation::Named(7),
        ..TextRules::DEFAULT
    };
    for sql in [
        r#"strpos('A-b' COLLATE "ci", 'a')"#,
        r#"starts_with('SMP' COLLATE "ci", 'smp')"#,
        r#"replace('A-b' COLLATE "ci", 'A', 'x')"#,
    ] {
        let evaluation = read(text_search().with_collation("ci", case_insensitive), sql);
        assert_eq!(evaluation.constant(), None, "{sql}");
        assert!(evaluation.may_raise(), "{sql}");
    }
}

#[test]
fn round_and_trunc_of_a_null_are_always_null() {
    for (name, builtin, sql) in [
        ("round", Builtin::Round, "round(CAST(NULL AS NUMERIC))"),
        ("round", Builtin::Round, "round(1.5, NULL)"),
        ("trunc", Builtin::Trunc, "trunc(CAST(NULL AS NUMERIC))"),
        ("trunc", Builtin::Trunc, "trunc(1.5, NULL)"),
    ] {
        let callee = builtin_callee(builtin, Type::Builtin(BuiltinType::Numeric(None)));
        let evaluation = read(context().with_callee(name, callee), sql);
        assert!(evaluation.is_always_null(), "{sql}");
    }
}

/// The `double precision` overloads of the numeric builtins as `pg_proc`
/// declares them, with `power`, which the evaluator does not fold.
fn floats() -> Ctx {
    let float = || Type::Builtin(BuiltinType::DoublePrecision);
    let power = Callee::new(
        None,
        NullInput::Strict,
        NullResult::OnlyOnNullInput,
        Volatility::Immutable,
        CalleeKind::Normal,
        float(),
        false,
        true,
        false,
        0,
    );
    context()
        .with_callee("abs", builtin_callee(Builtin::Abs, float()))
        .with_callee("round", builtin_callee(Builtin::Round, float()))
        .with_callee("ceil", builtin_callee(Builtin::Ceil, float()))
        .with_callee("ceiling", builtin_callee(Builtin::Ceil, float()))
        .with_callee("floor", builtin_callee(Builtin::Floor, float()))
        .with_callee("trunc", builtin_callee(Builtin::Trunc, float()))
        .with_callee("sign", builtin_callee(Builtin::Sign, float()))
        .with_callee("sqrt", builtin_callee(Builtin::Sqrt, float()))
        .with_callee("power", power)
}

/// The value as PostgreSQL's `::text` prints it.
fn pg_text(value: &PgValue) -> String {
    match value {
        PgValue::Boolean(truth) => truth.to_string(),
        value => value.to_string(),
    }
}

#[test]
fn double_precision_folds_as_postgresql_does() {
    let float = Type::Builtin(BuiltinType::DoublePrecision);
    let boolean = Type::Builtin(BuiltinType::Boolean);
    let numeric = Type::Builtin(BuiltinType::Numeric(None));
    // Each answer and type is PostgreSQL 18.7's.
    for (sql, expected, ty) in [
        ("abs(CAST(12.35 AS FLOAT8) - CAST(12.30 AS FLOAT8)) < 0.1", "true", &boolean),
        ("CAST(0.1 AS FLOAT8) + CAST(0.2 AS FLOAT8)", "0.30000000000000004", &float),
        ("CAST(0.1 AS FLOAT8) + CAST(0.2 AS FLOAT8) = CAST(0.3 AS FLOAT8)", "false", &boolean),
        ("CAST(0.1 AS FLOAT8) = 0.1", "true", &boolean),
        ("CAST(0.1 AS FLOAT8) < CAST(0.1 AS NUMERIC)", "false", &boolean),
        ("CAST(9007199254740992 AS FLOAT8) = 9007199254740993", "true", &boolean),
        ("CAST(2.5 AS FLOAT8) = CAST(2.5 AS NUMERIC)", "true", &boolean),
        ("CAST(1.5 AS NUMERIC) + CAST(1 AS FLOAT8)", "2.5", &float),
        ("5 * CAST(1.5 AS FLOAT8)", "7.5", &float),
        ("-CAST(1.5 AS FLOAT8)", "-1.5", &float),
        ("-CAST('Infinity' AS FLOAT8)", "-Infinity", &float),
        ("CAST('NaN' AS FLOAT8) / 0", "NaN", &float),
        ("CAST('Infinity' AS FLOAT8) - CAST('Infinity' AS FLOAT8)", "NaN", &float),
        ("CAST('NaN' AS FLOAT8) > CAST('Infinity' AS FLOAT8)", "true", &boolean),
        ("CAST('NaN' AS FLOAT8) = CAST('NaN' AS FLOAT8)", "true", &boolean),
        ("CAST('-0' AS FLOAT8) = 0", "true", &boolean),
        ("0 * CAST(-1 AS FLOAT8)", "-0", &float),
        ("CAST(1 AS FLOAT8) IN (1, 2.0)", "true", &boolean),
        ("CAST(0.1 AS FLOAT8) IN (0.1, 0.2)", "true", &boolean),
        (
            "CAST(0.3 AS FLOAT8) BETWEEN 0.1 AND CAST(0.1 AS FLOAT8) + CAST(0.2 AS FLOAT8)",
            "true",
            &boolean,
        ),
        ("CASE WHEN true THEN CAST(1.5 AS FLOAT8) ELSE 2 END", "1.5", &float),
        ("CASE WHEN false THEN CAST(1.5 AS FLOAT8) ELSE 2 END", "2", &float),
        ("CAST(CAST(0.1234567890123456789 AS FLOAT8) AS NUMERIC)", "0.123456789012346", &numeric),
        ("CAST(CAST(2.5 AS FLOAT8) AS INTEGER)", "2", &Type::Builtin(BuiltinType::Integer)),
        ("CAST(' 1.5 ' AS FLOAT8)", "1.5", &float),
        ("'1.5'::float8", "1.5", &float),
        ("FLOAT8 '1.5'", "1.5", &float),
        ("abs(CAST(-0.5 AS FLOAT8))", "0.5", &float),
        ("round(CAST(2.5 AS FLOAT8))", "2", &float),
        ("round(CAST(-0.5 AS FLOAT8))", "-0", &float),
        ("round(5)", "5", &float),
        ("pg_catalog.ceil(CAST(-0.5 AS FLOAT8))", "-0", &float),
        ("pg_catalog.ceiling(CAST(-0.5 AS FLOAT8))", "-0", &float),
        ("pg_catalog.floor(CAST(-0.5 AS FLOAT8))", "-1", &float),
        ("trunc(CAST(-1.7 AS FLOAT8))", "-1", &float),
        ("sign(CAST(-2 AS FLOAT8))", "-1", &float),
        ("sign(5)", "1", &float),
        ("sqrt(CAST(2 AS FLOAT8))", "1.4142135623730951", &float),
        ("sqrt(2)", "1.4142135623730951", &float),
        ("sqrt('4')", "2", &float),
    ] {
        let evaluation = read(floats(), sql);
        assert_eq!(evaluation.constant().map(pg_text).as_deref(), Some(expected), "{sql}");
        assert_eq!(evaluation.ty(), Some(ty), "{sql}");
        assert!(!evaluation.may_raise(), "{sql}");
    }
}

#[test]
fn real_compares_as_postgresql_widens_it() {
    let real =
        Evaluation::known(PgValue::Float4(PgFloat4::from(2.0)), Type::Builtin(BuiltinType::Real));
    // Each answer is PostgreSQL 18.7's, with `r` a `real` column holding 2.
    // An `IN` list of two or more members reading no column casts them to
    // the common type, `real` here, and compares any other member alone.
    for (sql, expected) in [
        ("CAST('0.1' AS real) = 0.1", false),
        ("CAST('0.1' AS real) > 0.1", true),
        ("CAST('0.1' AS real) = CAST('0.1' AS real)", true),
        ("CAST('0.1' AS real) = CAST(0.1 AS double precision)", false),
        ("CAST(16777217 AS real) = CAST(16777216 AS bigint)", true),
        ("CAST('16777217' AS real) = 16777217", false),
        ("CAST('-0' AS real) = 0", true),
        ("CAST('1.5' AS real) = CAST('1.5' AS numeric)", true),
        ("CAST('NaN' AS real) = CAST('NaN' AS double precision)", true),
        ("CAST('NaN' AS real) > CAST('Infinity' AS real)", true),
        ("CAST('0.1' AS real) IN (0.1)", false),
        ("CAST('0.1' AS real) IN (0.1, 2)", true),
        ("CAST('0.1' AS real) NOT IN (0.1, 2)", false),
        ("CAST('0.1' AS real) IN ('0.1', 2)", true),
        ("CAST('0.1' AS real) IN (CAST(0.1 AS double precision), 2)", false),
        ("0.1 IN (CAST('0.1' AS real), 0.2)", false),
        ("CAST('0.1' AS real) IN (r, 0.1)", false),
        ("CAST('0.1' AS real) IN (r, 0.1, 0.2)", true),
        ("CAST('0.1' AS real) = ANY(ARRAY[0.1])", false),
        ("CAST('0.1' AS real) = ANY(ARRAY[0.1, CAST('0.1' AS real)])", true),
        ("CASE WHEN false THEN CAST('1.5' AS real) ELSE 0.1 END = CAST('0.1' AS real)", true),
        (
            "CASE WHEN false THEN CAST('1.5' AS real) ELSE CAST(0.1 AS double precision) END = CAST(0.1 AS double precision)",
            true,
        ),
        (
            "COALESCE(CAST(NULL AS real), CAST(0.1 AS double precision)) = CAST(0.1 AS double precision)",
            true,
        ),
    ] {
        let evaluation = read(Ctx::with_columns(vec![("r".into(), real.clone())]), sql);
        assert_eq!(evaluation.constant(), Some(&PgValue::Boolean(expected)), "{sql}");
        assert!(!evaluation.may_raise(), "{sql}");
    }
    // The name an argument is passed under is no column the member reads.
    for (member, expected) in [("f(r => 1)", Outcomes::TRUE), ("f(k => r)", Outcomes::FALSE)] {
        let sql = format!("CAST('0.1' AS real) IN (0.1, CASE WHEN {member} THEN 2 ELSE 3 END)");
        let context = Ctx::with_columns(vec![("r".into(), real.clone())]);
        assert_eq!(read(context, &sql).outcomes(), expected, "{sql}");
    }
    // PostgreSQL 18.7 refuses `1e39` as it casts the list to `real`.
    assert!(read(context(), "CAST(1 AS real) IN (1e39, 1)").may_raise());
}

#[test]
fn real_arithmetic_with_another_number_is_double_precision() {
    let real = Type::Builtin(BuiltinType::Real);
    let double = Type::Builtin(BuiltinType::DoublePrecision);
    let context = || Ctx::with_columns(vec![("r".into(), column(real.clone(), false))]);
    // Each value and type is PostgreSQL 18.7's.
    for (sql, expected) in [
        ("CAST(1e6 AS real) * 3", "3000000"),
        ("CAST('0.1' AS real) * 3", "0.30000000447034836"),
        ("CAST(3 AS smallint) + CAST(1 AS real)", "4"),
        ("CAST(1 AS real) / CAST(3 AS bigint)", "0.3333333333333333"),
        ("CAST(1 AS real) - 0.5", "0.5"),
    ] {
        let evaluation = read(context(), sql);
        assert_eq!(evaluation.constant().map(pg_text).as_deref(), Some(expected), "{sql}");
        assert_eq!(evaluation.ty(), Some(&double), "{sql}");
        assert!(!evaluation.may_raise(), "{sql}");
    }
    for (sql, expected) in [
        ("r * 3", &double),
        ("0.5 - r", &double),
        ("r * CAST(NULL AS integer)", &double),
        ("r * r", &real),
        ("r * '3'", &real),
        ("r * NULL", &real),
        ("CASE WHEN r > 1 THEN r ELSE 3 END", &real),
        ("COALESCE(0.5, r)", &real),
        ("COALESCE(r, CAST(1 AS double precision))", &double),
    ] {
        assert_eq!(read(context(), sql).ty(), Some(expected), "{sql}");
    }
    for sql in ["CAST(1 AS real) / 0", "CAST(1 AS real) * 1e400", "CAST(1 AS real) % 2"] {
        assert!(read(context(), sql).always_raises(), "{sql}");
    }
}

#[test]
fn a_real_column_in_a_list_of_reals_holds_one_of_them() {
    let context =
        || Ctx::with_columns(vec![("r".into(), column(Type::Builtin(BuiltinType::Real), false))]);
    let guarantees =
        restrict(context(), "r IN (CAST('0.1' AS real), CAST('2' AS real))", Outcomes::TRUE);
    // PostgreSQL 18.7 answers each for `r` holding either member.
    assert_eq!(outcomes_under(context(), "r = 0.1", &guarantees), Outcomes::FALSE);
    assert_eq!(outcomes_under(context(), "r < 3", &guarantees), Outcomes::TRUE);
}

#[test]
fn two_nested_queries_in_a_list_leave_it_open() {
    // PostgreSQL 18.7 answers `true`, casting both uncorrelated members to
    // `real`, which a correlated one would have kept from the cast.
    let evaluation = read(context(), "CAST('0.1' AS real) IN ((SELECT 0.1), (SELECT 0.2))");
    assert!(evaluation.outcomes().truth);
    assert!(evaluation.outcomes().falsity);
}

#[test]
fn a_refused_double_precision_operation_always_raises() {
    // Each refusal is PostgreSQL 18.7's.
    for sql in [
        "CAST(1e308 AS FLOAT8) * 10",
        "CAST(1e-308 AS FLOAT8) * CAST(1e-308 AS FLOAT8)",
        "CAST(1 AS FLOAT8) / 0",
        "CAST(1 AS FLOAT8) % 2",
        "CAST(1e400 AS NUMERIC) = CAST(1 AS FLOAT8)",
        "-CAST(1e400 AS NUMERIC) < CAST(1 AS FLOAT8)",
        "CAST(CAST(1e20 AS FLOAT8) AS BIGINT)",
        "CAST(CAST('NaN' AS FLOAT8) AS INTEGER)",
        "CAST('abc' AS FLOAT8)",
        "sqrt(CAST(-1 AS FLOAT8))",
        "sqrt('abc')",
        "CAST(1.5 AS FLOAT8) + CAST(1e400 AS NUMERIC)",
    ] {
        let evaluation = read(floats(), sql);
        assert_eq!(evaluation.constant(), None, "{sql}");
        assert!(evaluation.always_raises(), "{sql}");
    }
    for (sql, sqlstate) in [
        ("CAST(1e308 AS FLOAT8) * 10", pg::NUMERIC_VALUE_OUT_OF_RANGE),
        ("sqrt(CAST(-1 AS FLOAT8))", pg::INVALID_ARGUMENT_FOR_POWER_FUNCTION),
    ] {
        assert_eq!(read(floats(), sql).raises(), Raises::Only(sqlstate), "{sql}");
    }
    // PostgreSQL 18.7 refuses the member as it builds the list, which the
    // reading keeps as a possible raise.
    assert!(read(floats(), "CAST(1.5 AS FLOAT8) IN (1, CAST(1e400 AS NUMERIC))").may_raise());
}

#[test]
fn real_power_and_double_precision_text_stay_unknown() {
    // PostgreSQL 18.7 answers `2.5`, `1.4142135623730951`, `4` and `1e+20`,
    // which `real` rounding, the C library's last bit and the
    // `extra_float_digits` setting keep from a fold.
    for sql in [
        "CAST(1.5 AS REAL) + CAST(1 AS REAL)",
        "power(CAST(2 AS FLOAT8), CAST(0.5 AS FLOAT8))",
        "CAST(2 AS FLOAT8) ^ CAST(2 AS FLOAT8)",
        "CAST(CAST(1e20 AS FLOAT8) AS TEXT)",
    ] {
        let evaluation = read(floats(), sql);
        assert_eq!(evaluation.constant(), None, "{sql}");
    }
}

#[test]
fn a_double_precision_builtin_refuses_calls_no_pg_proc_overload_takes() {
    for sql in ["ceil(1, 2)", "sqrt(CAST('4' AS TEXT))"] {
        let evaluation = read(floats(), sql);
        assert_eq!(evaluation.constant(), None, "{sql}");
    }
    // PostgreSQL 18.7 answers `1.414213562373095` through the `numeric`
    // overload, which the evaluator does not fold.
    let numeric = builtin_callee(Builtin::Sqrt, Type::Builtin(BuiltinType::Numeric(None)));
    assert_eq!(read(context().with_callee("sqrt", numeric), "sqrt(2.0)").constant(), None);
}

/// The `double precision` builtins with a `double precision` column `mass`
/// and a `real` column `weight`.
fn measured() -> Ctx {
    let mut context = floats();
    context.columns.extend([
        ("mass".into(), column(Type::Builtin(BuiltinType::DoublePrecision), false)),
        ("weight".into(), column(Type::Builtin(BuiltinType::Real), false)),
    ]);
    context
}

#[test]
fn a_double_precision_builtin_of_a_column_raises_only_where_it_refuses_a_value() {
    for (sql, raises) in [("abs(mass)", false), ("round(mass)", false), ("sqrt(mass)", true)] {
        let evaluation = read(measured(), sql);
        assert_eq!(evaluation.constant(), None, "{sql}");
        assert_eq!(evaluation.may_raise(), raises, "{sql}");
    }
}

#[test]
fn sqrt_raises_only_on_a_negative_argument() {
    let context = |returns: BuiltinType| {
        Ctx::with_columns(vec![
            ("i".into(), column(Type::Builtin(BuiltinType::Integer), false)),
            ("r".into(), column(Type::Builtin(BuiltinType::Real), false)),
            ("f".into(), column(Type::Builtin(BuiltinType::DoublePrecision), false)),
            ("n".into(), column(Type::Builtin(BuiltinType::Numeric(None)), false)),
        ])
        .with_callee("sqrt", builtin_callee(Builtin::Sqrt, Type::Builtin(returns)))
    };
    let negative = Raises::Only(pg::INVALID_ARGUMENT_FOR_POWER_FUNCTION);
    for sql in ["sqrt(i)", "sqrt(r)", "sqrt(f)"] {
        assert_eq!(read(context(BuiltinType::DoublePrecision), sql).raises(), negative, "{sql}");
    }
    let numeric = || context(BuiltinType::Numeric(None));
    assert_eq!(read(numeric(), "sqrt(n)").raises(), negative);
    let nonnegative = restrict(numeric(), "n >= 0", Outcomes::TRUE);
    let evaluation =
        evaluate(&parse("sqrt(n)"), &PostgreSqlDialect {}, &mut numeric(), &nonnegative)
            .expect("the context resolves");
    assert_eq!(evaluation.raises(), Raises::Never);
    // An untyped literal is read through the numeric input, which may refuse
    // it.
    assert_eq!(read(numeric(), "sqrt('4')").raises(), Raises::Any);
    assert_eq!(read(numeric(), "sqrt(CAST(4 AS NUMERIC))").raises(), Raises::Never);
    let refused = read(numeric(), "sqrt(CAST(-1 AS NUMERIC))");
    assert!(refused.always_raises());
    assert_eq!(refused.raises(), negative);
}

#[test]
fn a_prefix_operator_raises_only_what_postgresql_raises_for_its_operand_type() {
    let context = || {
        Ctx::with_columns(vec![
            ("i".into(), column(Type::Builtin(BuiltinType::Integer), false)),
            ("n".into(), column(Type::Builtin(BuiltinType::Numeric(None)), false)),
            ("r".into(), column(Type::Builtin(BuiltinType::Real), false)),
            ("f".into(), column(Type::Builtin(BuiltinType::DoublePrecision), false)),
            ("x".into(), column(Type::Builtin(BuiltinType::Text), false)),
            ("j".into(), column(Type::Builtin(BuiltinType::Integer), true)),
        ])
    };
    let integer = Type::Builtin(BuiltinType::Integer);
    let numeric = Type::Builtin(BuiltinType::Numeric(None));
    let real = Type::Builtin(BuiltinType::Real);
    let double = Type::Builtin(BuiltinType::DoublePrecision);
    let overflow = Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE);
    let negative = Raises::Only(pg::INVALID_ARGUMENT_FOR_POWER_FUNCTION);
    // Each reading is the one PostgreSQL 18 gives the operator over the type.
    for (sql, ty, raises) in [
        ("@i", &integer, overflow),
        ("@n", &numeric, Raises::Never),
        ("@r", &real, Raises::Never),
        ("@f", &double, Raises::Never),
        ("|/i", &double, negative),
        ("|/r", &double, negative),
        ("|/f", &double, negative),
        ("|/n", &double, Raises::Any),
        ("||/i", &double, Raises::Never),
        ("||/r", &double, Raises::Never),
        ("||/f", &double, Raises::Never),
        ("||/n", &double, overflow),
        ("~i", &integer, Raises::Never),
    ] {
        let evaluation = read(context(), sql);
        assert_eq!(evaluation.ty(), Some(ty), "{sql}");
        assert_eq!(evaluation.raises(), raises, "{sql}");
        assert!(!evaluation.may_be_null(), "{sql}");
    }
    // The operators are strict.
    for sql in ["@j", "|/j", "||/j", "~j"] {
        assert!(read(context(), sql).may_be_null(), "{sql}");
    }
    let null = read(context(), "|/CAST(NULL AS integer)");
    assert!(null.is_always_null());
    assert_eq!(null.raises(), Raises::Never);
    assert_eq!(read(context(), "@CAST(-5 AS integer)").constant(), Some(&PgValue::Integer(5)));
    // An interval's operators are not modelled, so the reading stays open.
    let interval = read(context(), "@CAST(x AS interval)");
    assert_eq!((interval.ty(), interval.raises()), (None, Raises::Any));
    for sql in ["@x", "|/x", "||/x", "~x", "~n", "~f"] {
        let evaluation = read(context(), sql);
        assert!(evaluation.always_raises(), "{sql}");
        assert_eq!(evaluation.raises(), Raises::Only(pg::UNDEFINED_FUNCTION), "{sql}");
    }
}

/// Each reading is the one PostgreSQL 18 gives the operator over the types.
#[test]
fn a_bitwise_operator_types_and_refuses_as_postgresql_does() {
    let context = || {
        let mut context = Ctx::with_columns(vec![
            ("s".into(), column(Type::Builtin(BuiltinType::Smallint), false)),
            ("i".into(), column(Type::Builtin(BuiltinType::Integer), false)),
            ("b".into(), column(Type::Builtin(BuiltinType::Bigint), false)),
            ("d".into(), column(Type::Catalog("small".into()), false)),
            ("n".into(), column(Type::Builtin(BuiltinType::Numeric(None)), false)),
            ("x".into(), column(Type::Builtin(BuiltinType::Text), false)),
            ("ip".into(), column(Type::Builtin(BuiltinType::Inet), false)),
            ("j".into(), column(Type::Builtin(BuiltinType::Integer), true)),
            ("never".into(), Evaluation::impossible(Type::Builtin(BuiltinType::Integer))),
        ]);
        context.domains.push(("small".into(), Type::Builtin(BuiltinType::Smallint)));
        context
    };
    for (sql, ty) in [
        ("s & s", BuiltinType::Smallint),
        ("s | i", BuiltinType::Integer),
        ("b # s", BuiltinType::Bigint),
        ("d & s", BuiltinType::Smallint),
        ("d & '5'", BuiltinType::Smallint),
        ("s & '5'", BuiltinType::Smallint),
        ("'5' | b", BuiltinType::Bigint),
        ("s << i", BuiltinType::Smallint),
        ("b >> s", BuiltinType::Bigint),
        ("d << 1", BuiltinType::Smallint),
        ("s << '99999'", BuiltinType::Smallint),
        ("'5' << i", BuiltinType::Integer),
        ("1 << 40", BuiltinType::Integer),
        ("i & 1 | b # 2", BuiltinType::Bigint),
        ("~d", BuiltinType::Smallint),
    ] {
        let evaluation = read(context(), sql);
        assert_eq!(evaluation.ty(), Some(&Type::Builtin(ty)), "{sql}");
        assert_eq!(evaluation.raises(), Raises::Never, "{sql}");
        assert!(!evaluation.may_be_null(), "{sql}");
    }
    // The operators are strict.
    assert!(read(context(), "i & j").may_be_null());
    assert!(read(context(), "i & never").is_impossible());
    for (sql, ty) in [
        ("b & NULL", BuiltinType::Bigint),
        ("NULL << i", BuiltinType::Integer),
        ("CAST(NULL AS smallint) << i", BuiltinType::Smallint),
    ] {
        let null = read(context(), sql);
        assert!(null.is_always_null(), "{sql}");
        assert_eq!(null.ty(), Some(&Type::Builtin(ty)), "{sql}");
        assert_eq!(null.raises(), Raises::Never, "{sql}");
    }
    let raising = read(context(), "i & (1 / 0)");
    assert!(raising.always_raises());
    assert_eq!(raising.raises(), Raises::Only(pg::DIVISION_BY_ZERO));
    for (sql, sqlstate) in [
        ("i << b", pg::UNDEFINED_FUNCTION),
        ("(1 / 0) << b", pg::UNDEFINED_FUNCTION),
        ("'5' << b", pg::UNDEFINED_FUNCTION),
        ("i & n", pg::UNDEFINED_FUNCTION),
        ("x | x", pg::UNDEFINED_FUNCTION),
        ("NULL & x", pg::UNDEFINED_FUNCTION),
        ("n # '5'", pg::UNDEFINED_FUNCTION),
        ("'5' << s", pg::AMBIGUOUS_FUNCTION),
        ("NULL & NULL", pg::AMBIGUOUS_FUNCTION),
        ("i & 'x'", pg::INVALID_TEXT_REPRESENTATION),
        ("s & '99999'", pg::NUMERIC_VALUE_OUT_OF_RANGE),
    ] {
        let refusal = read(context(), sql).parse_refusal();
        assert_eq!(refusal, Some(Raises::Only(sqlstate)), "{sql}");
    }
    // An `inet` has the operators, which are not modelled.
    let address = read(context(), "ip & ip");
    assert_eq!((address.ty(), address.raises()), (None, Raises::Any));
    assert_eq!(address.parse_refusal(), None);
}

#[test]
fn a_real_column_compares_raising_only_past_the_double_precision_range() {
    assert!(!read(measured(), "weight < 2").may_raise());
    // PostgreSQL 18.7 refuses `1e400` as it reads it as `double precision`.
    assert!(read(measured(), "weight < CAST(1e400 AS NUMERIC)").may_raise());
}

#[test]
fn double_precision_members_narrow_their_column() {
    let guarantees =
        restrict(measured(), "mass IN (CAST(1.5 AS FLOAT8), CAST(2 AS FLOAT8))", Outcomes::TRUE);
    assert_eq!(outcomes_under(measured(), "-mass > -3", &guarantees), Outcomes::TRUE);
    assert_eq!(outcomes_under(measured(), "mass = 3", &guarantees), Outcomes::FALSE);
}

#[test]
fn round_of_a_nullable_column_may_raise_and_trunc_does_not() {
    let nullable_numeric = || {
        Ctx::with_columns(vec![(
            "x".into(),
            column(Type::Builtin(BuiltinType::Numeric(None)), true),
        )])
    };
    let round = read(nullable_numeric().with_callee("round", round_callee()), "round(x)");
    assert!(round.may_raise());
    let trunc = read(nullable_numeric().with_callee("trunc", trunc_callee()), "trunc(x)");
    assert!(!trunc.may_raise());
}

#[test]
fn rounding_an_untyped_literal_may_raise() {
    // PostgreSQL 18.7 refuses both literals at its numeric and integer inputs.
    for sql in ["round('abc', 2)", "round(1.5, 'abc')"] {
        let evaluation = read(context().with_callee("round", round_callee()), sql);
        assert!(evaluation.may_raise(), "{sql}");
        assert!(evaluation.constant().is_none(), "{sql}");
    }
}

#[test]
fn round_refuses_calls_no_pg_proc_overload_takes() {
    for sql in [
        "round(1, 2, 3)",
        "round(CAST('1.5' AS TEXT))",
        "round(1.5, 3000000000)",
        "round(1.5, 2.0)",
    ] {
        let evaluation = read(context().with_callee("round", round_callee()), sql);
        assert!(evaluation.constant().is_none(), "{sql}");
    }
}

#[test]
fn rounding_over_a_column_scale_raises_for_a_numeric_constant_alone() {
    // A constant numeric may still carry past storage at a scale the fold
    // cannot read.
    let context = || {
        Ctx::with_columns(vec![("n".into(), column(Type::Builtin(BuiltinType::Integer), false))])
    };
    let round = read(context().with_callee("round", round_callee()), "round(1.5, n)");
    assert!(round.may_raise());
    let trunc = read(context().with_callee("trunc", trunc_callee()), "trunc(1.5, n)");
    assert!(!trunc.may_raise());
    assert!(trunc.constant().is_none());
    let round_of_an_integer = read(context().with_callee("round", round_callee()), "round(5, n)");
    assert!(!round_of_an_integer.may_raise());
    assert!(round_of_an_integer.constant().is_none());
}

const INTEGER: Type<String> = Type::Builtin(BuiltinType::Integer);

/// Integers `x`, `y` and `z` that are never `NULL` and a nullable integer
/// `n`.
fn integers() -> Ctx {
    Ctx::with_columns(vec![
        ("x".into(), column(INTEGER, false)),
        ("y".into(), column(INTEGER, false)),
        ("z".into(), column(INTEGER, false)),
        ("n".into(), column(INTEGER, true)),
    ])
}

/// The outcomes `sql` may take under `guarantees`.
fn outcomes_under(
    mut context: Ctx,
    sql: &str,
    guarantees: &Guarantees<String, String>,
) -> Outcomes {
    let dialect = PostgreSqlDialect {};
    evaluate(&parse(sql), &dialect, &mut context, guarantees)
        .expect("the context resolves")
        .outcomes()
}

/// The outcomes `sql` may take with nothing guaranteed.
fn outcomes(context: Ctx, sql: &str) -> Outcomes {
    outcomes_under(context, sql, &Guarantees::new())
}

fn reference(name: &str) -> Subject<String> {
    Subject::Reference(name.to_string())
}

#[test]
fn contradicting_comparisons_of_one_pair_are_decided() {
    for (sql, expected) in [
        ("x < y AND y < x", Outcomes::FALSE),
        ("x < y AND x >= y", Outcomes::FALSE),
        ("x = y AND x <> y", Outcomes::FALSE),
        ("x <= y AND x >= y AND x <> y", Outcomes::FALSE),
        ("x < y OR x >= y", Outcomes::TRUE),
        ("x < n OR x >= n", Outcomes::NOT_FALSE),
        ("NOT (x < y) AND y > x", Outcomes::FALSE),
        ("x < x", Outcomes::FALSE),
        ("n < n", Outcomes::NOT_TRUE),
        ("n <> n", Outcomes::NOT_TRUE),
        ("n IS NOT NULL AND n <> n", Outcomes::FALSE),
        ("n <= n", Outcomes::NOT_FALSE),
        ("x BETWEEN y AND z AND z < y", Outcomes::FALSE),
    ] {
        assert_eq!(outcomes(integers(), sql), expected, "{sql}");
    }
}

#[test]
fn an_operand_computed_from_columns_keeps_no_relation() {
    // `y + z` is a subject of its own that nothing relates to `y` or `z`,
    // and a negative `z` makes the conjunction true.
    assert!(outcomes(integers(), "x < y AND y + z < x").truth);
}

#[test]
fn a_check_guarantee_decides_a_later_comparison() {
    let check = restrict(integers(), "x < y", Outcomes::NOT_FALSE);
    assert_eq!(outcomes_under(integers(), "x >= y", &check), Outcomes::FALSE);
    assert_eq!(outcomes_under(integers(), "y > x", &check), Outcomes::TRUE);
}

/// A strict, non-raising ordinary function returning `returns`, a set of
/// them when `returns_set`.
fn routine(volatility: Volatility, returns: Type<String>, returns_set: bool) -> Callee<String> {
    Callee::new(
        None,
        NullInput::Strict,
        NullResult::AnyInput,
        volatility,
        CalleeKind::Normal,
        returns,
        returns_set,
        false,
        false,
        0,
    )
}

/// A nullable integer `o` and parameter `$1`, the stable functions `g`, a
/// condition, `f`, a set of integers, and `t`, a text, and their volatile
/// counterparts `v` and `r`.
fn atoms() -> Ctx {
    Ctx::with_columns(vec![
        ("o".into(), column(INTEGER, true)),
        ("$1".into(), column(INTEGER, true)),
    ])
    .with_callee("g", routine(Volatility::Stable, Type::Builtin(BuiltinType::Boolean), false))
    .with_callee("f", routine(Volatility::Stable, INTEGER, true))
    .with_callee("t", routine(Volatility::Stable, Type::Builtin(BuiltinType::Text), false))
    .with_callee("v", routine(Volatility::Volatile, Type::Builtin(BuiltinType::Boolean), false))
    .with_callee("r", routine(Volatility::Volatile, INTEGER, true))
    .with_callee(
        "random",
        routine(Volatility::Volatile, Type::Builtin(BuiltinType::DoublePrecision), false),
    )
}

#[test]
fn a_stable_atom_reads_as_it_was_assumed() {
    for atom in [
        "g(o)",
        "o IN (SELECT * FROM f(1))",
        "(o, 1) IN (SELECT * FROM f(1))",
        "o = ANY (SELECT * FROM f($1))",
        "NOT EXISTS (SELECT g(1))",
    ] {
        let truth = restrict(atoms(), atom, Outcomes::TRUE);
        assert_eq!(outcomes_under(atoms(), atom, &truth), Outcomes::TRUE, "{atom}");
        let negated = format!("NOT ({atom})");
        assert_eq!(outcomes_under(atoms(), &negated, &truth), Outcomes::FALSE, "{atom}");
        let falsity = restrict(atoms(), atom, Outcomes::FALSE);
        assert_eq!(outcomes_under(atoms(), atom, &falsity), Outcomes::FALSE, "{atom}");
        let known = restrict(atoms(), &format!("({atom}) IS NOT NULL"), Outcomes::TRUE);
        assert!(!outcomes_under(atoms(), atom, &known).null, "{atom}");
    }
    let null = restrict(atoms(), "(SELECT g(1)) IS NULL", Outcomes::TRUE);
    assert_eq!(outcomes_under(atoms(), "(SELECT g(1)) IS NOT NULL", &null), Outcomes::FALSE);
}

#[test]
fn a_call_recognised_by_name_over_stable_atoms_reads_as_it_was_assumed() {
    for atom in [
        "NULLIF(t(1), '') IS NULL",
        "NULLIF(t(1), '') IS NOT NULL",
        "NULLIF(t(1), '') = 'x'",
        "COALESCE(t(1), '') = ''",
        "GREATEST(t(1), 'a') = 'b'",
        "LEAST(o, 1) = 0",
    ] {
        let truth = restrict(atoms(), atom, Outcomes::TRUE);
        assert_eq!(outcomes_under(atoms(), atom, &truth), Outcomes::TRUE, "{atom}");
    }
    let null = restrict(atoms(), "NULLIF(t(1), '') IS NULL", Outcomes::TRUE);
    assert_eq!(outcomes_under(atoms(), "NULLIF(t(1), '') IS NOT NULL", &null), Outcomes::FALSE);
}

#[test]
fn an_atom_that_may_change_between_readings_keeps_nothing_assumed() {
    for atom in [
        "random() < 0.5",
        "v(o)",
        "g(p)",
        "o IN (SELECT * FROM r())",
        "o IN (SELECT o FROM f(1))",
        "o IN (SELECT * FROM f(1) LIMIT 1)",
        "o IN (SELECT * FROM t)",
        "o IN (SELECT * FROM f(1) WITH ORDINALITY)",
        "NULLIF(v(o), TRUE)",
        "COALESCE(random(), 0) < 0.5",
    ] {
        let truth = restrict(atoms(), atom, Outcomes::TRUE);
        assert!(outcomes_under(atoms(), atom, &truth).falsity, "{atom}");
    }
}

#[test]
fn an_atom_spelled_alike_in_another_scope_keeps_nothing_assumed() {
    for atom in ["g(o)", "o IN (SELECT * FROM f(1))", "1 IN (SELECT * FROM f($1))"] {
        let truth = restrict(atoms(), atom, Outcomes::TRUE);
        let nested = Ctx { scope: Some("nested".into()), ..atoms() };
        assert!(outcomes_under(nested, atom, &truth).falsity, "{atom}");
    }
}

#[test]
fn a_relation_alone_narrows_no_values() {
    // `numeric` has no type bounds for the comparison to narrow towards.
    let numbers = || {
        Ctx::with_columns(vec![
            ("p".into(), column(Type::Builtin(BuiltinType::Numeric(None)), false)),
            ("q".into(), column(Type::Builtin(BuiltinType::Numeric(None)), false)),
        ])
    };
    let guarantees = restrict(numbers(), "p < q", Outcomes::TRUE);
    for name in ["p", "q"] {
        let evaluation = guarantees.reference(&name.to_string()).expect("the comparison names it");
        assert!(evaluation.number_range().is_unbounded(), "{name}");
    }
    assert_eq!(
        guarantees.relation(Order::Number, &reference("p"), &reference("q")),
        Relation { less: true, equal: false, greater: false }
    );
    assert_eq!(outcomes_under(numbers(), "q > p", &guarantees), Outcomes::TRUE);
}

#[test]
fn relations_compose_along_a_chain() {
    assert_eq!(outcomes(integers(), "x < y AND y < z AND z < x"), Outcomes::FALSE);
    let chain = restrict(integers(), "x < y AND y <= z", Outcomes::TRUE);
    assert_eq!(outcomes_under(integers(), "x < z", &chain), Outcomes::TRUE);
    let both_ways = restrict(integers(), "x <= y AND y <= x", Outcomes::TRUE);
    assert_eq!(outcomes_under(integers(), "x = y", &both_ways), Outcomes::TRUE);
}

/// What a comparison operator answers on two values.
type Holds = fn(&i32, &i32) -> bool;

/// The six comparison operators with what each answers on two values.
const OPERATORS: [(&str, Holds); 6] = [
    ("<", i32::lt),
    ("<=", i32::le),
    ("=", i32::eq),
    ("<>", i32::ne),
    (">=", i32::ge),
    (">", i32::gt),
];

/// The outcome of `left AND right`, or of `left OR right`, in three-valued
/// logic.
fn combine(left: Option<bool>, right: Option<bool>, and: bool) -> Option<bool> {
    match (left, right) {
        (Some(left), Some(right)) => Some(if and { left && right } else { left || right }),
        (Some(decided), None) | (None, Some(decided)) if decided != and => Some(decided),
        _ => None,
    }
}

#[test]
fn every_pair_of_comparisons_takes_the_outcomes_of_every_row() {
    for (left_null, right_null) in [(false, false), (true, false), (false, true), (true, true)] {
        let context = || {
            Ctx::with_columns(vec![
                ("a".into(), column(INTEGER, left_null)),
                ("b".into(), column(INTEGER, right_null)),
            ])
        };
        let values =
            |null: bool| [Some(1), Some(2), Some(3)].into_iter().chain(null.then_some(None));
        for (first, first_holds) in OPERATORS {
            for (second, second_holds) in OPERATORS {
                for and in [true, false] {
                    let mut expected = Outcomes::NONE;
                    for a in values(left_null) {
                        for b in values(right_null) {
                            let compare = |holds: Holds| a.zip(b).map(|(a, b)| holds(&a, &b));
                            expected = expected.union(
                                match combine(compare(first_holds), compare(second_holds), and) {
                                    Some(true) => Outcomes::TRUE,
                                    Some(false) => Outcomes::FALSE,
                                    None => Outcomes::NULL,
                                },
                            );
                        }
                    }
                    let connective = if and { "AND" } else { "OR" };
                    let sql = format!("a {first} b {connective} a {second} b");
                    assert_eq!(
                        outcomes(context(), &sql),
                        expected,
                        "{sql} with a nullable {left_null} and b nullable {right_null}"
                    );
                }
            }
        }
    }
}

/// Text columns `a`, `b` and `c` under the default collation and `named`
/// under another one, none of them ever `NULL`.
fn texts() -> Ctx {
    let named = TextRules { collation: Collation::Named(1), ..TextRules::DEFAULT };
    Ctx::with_columns(vec![
        ("a".into(), column(Type::Builtin(BuiltinType::Text), false)),
        ("b".into(), column(Type::Builtin(BuiltinType::Text), false)),
        ("c".into(), column(Type::Builtin(BuiltinType::Text), false)),
        ("named".into(), column(Type::Builtin(BuiltinType::Text), false).with_collation(named)),
    ])
}

#[test]
fn text_relations_compose_only_under_one_collation() {
    assert_eq!(outcomes(texts(), "a < b AND b < c AND c < a"), Outcomes::FALSE);
    // `named < a` and `c <= named` compare under the named collation and
    // `a < c` under the default one, and two collations may order one pair
    // of strings either way.
    assert!(outcomes(texts(), "named < a AND a < c AND c <= named").truth);
    // Under "C" 'B' sorts before 'a', and under a linguistic default after.
    assert!(outcomes(texts(), r#"a COLLATE "C" < b AND b < a"#).truth);
}

/// Text columns `icu` and `bytes` under two different collations other than
/// the default, `nullable` under the collation of `bytes` and `plain` under
/// the default, and `unknown` under a collation the context cannot identify.
/// The collation `"und-x-icu"` is the one of `icu`, `"POSIX"` the one of
/// `bytes`, and `"C"` the built-in one.
fn conflicting_texts() -> Ctx {
    let icu = TextRules { collation: Collation::Named(0), ..TextRules::DEFAULT };
    let bytes = TextRules {
        identity_equality: true,
        byte_order: true,
        collation: Collation::Named(1),
        explicit: false,
    };
    Ctx::with_columns(vec![
        ("icu".into(), column(Type::Builtin(BuiltinType::Text), false).with_collation(icu)),
        ("bytes".into(), column(Type::Builtin(BuiltinType::Text), false).with_collation(bytes)),
        ("nullable".into(), column(Type::Builtin(BuiltinType::Text), true).with_collation(bytes)),
        ("plain".into(), column(Type::Builtin(BuiltinType::Text), false)),
        (
            "unknown".into(),
            column(Type::Builtin(BuiltinType::Text), false).with_collation(TextRules::UNKNOWN),
        ),
    ])
    .with_collation("und-x-icu", icu)
    .with_collation("POSIX", bytes)
    .with_collation("C", TextRules::C)
}

#[test]
fn comparing_two_implicit_collations_raises() {
    // PostgreSQL cannot determine the collation of a comparison between two
    // different implicit collations and raises on every pair of values.
    for sql in [
        "icu < bytes AND bytes < icu",
        "icu = bytes",
        "icu <> bytes",
        "icu BETWEEN bytes AND bytes",
        "icu IN (bytes)",
        "icu IS DISTINCT FROM bytes",
    ] {
        let evaluation = read(conflicting_texts(), sql);
        assert!(evaluation.may_raise(), "{sql}");
        assert!(!evaluation.may_be_true() && !evaluation.may_be_false(), "{sql}");
    }
    // An array whose members the evaluator does not list may hold none to
    // compare, but any member it holds raises.
    assert!(read(conflicting_texts(), "icu = ANY (ARRAY[bytes])").may_raise());
    // A nullable operand raises on the rows where it holds a value and
    // reads `NULL` on the others.
    let evaluation = read(conflicting_texts(), "icu < nullable");
    assert!(evaluation.may_raise());
    assert_eq!(evaluation.outcomes(), Outcomes::NULL);
    // The default collation and an untyped literal each settle the
    // comparison's collation, and an unknown collation may be either side's.
    for sql in ["icu < plain", "icu < 'x'", "icu < unknown"] {
        assert!(!read(conflicting_texts(), sql).may_raise(), "{sql}");
    }
}

#[test]
fn sql_value_functions_take_their_type_and_never_raise() {
    let name = || Type::Builtin(BuiltinType::Name);
    let three = Some(TimePrecision::new(3));
    let six = Some(TimePrecision::new(6));
    for (sql, ty, null) in [
        ("current_user", name(), false),
        ("CURRENT_ROLE", name(), false),
        ("session_user", name(), false),
        ("user", name(), false),
        ("current_catalog", name(), false),
        ("current_schema", name(), true),
        ("system_user", Type::Builtin(BuiltinType::Text), true),
        ("current_date", Type::Builtin(BuiltinType::Date), false),
        ("current_time", Type::Builtin(BuiltinType::TimeTz(None)), false),
        ("current_time(3)", Type::Builtin(BuiltinType::TimeTz(three)), false),
        ("current_timestamp", Type::Builtin(BuiltinType::TimestampTz(None)), false),
        ("current_timestamp(3)", Type::Builtin(BuiltinType::TimestampTz(three)), false),
        ("localtime", Type::Builtin(BuiltinType::Time(None)), false),
        ("localtime(3)", Type::Builtin(BuiltinType::Time(three)), false),
        ("localtime(7)", Type::Builtin(BuiltinType::Time(six)), false),
        ("localtimestamp", Type::Builtin(BuiltinType::Timestamp(None)), false),
        ("localtimestamp(3)", Type::Builtin(BuiltinType::Timestamp(three)), false),
        ("now()", Type::Builtin(BuiltinType::TimestampTz(None)), false),
        ("clock_timestamp()", Type::Builtin(BuiltinType::TimestampTz(None)), false),
        ("timeofday()", Type::Builtin(BuiltinType::Text), false),
    ] {
        let evaluation = read(context(), sql);
        assert_eq!(evaluation.ty(), Some(&ty), "{sql}");
        assert_eq!(evaluation.may_be_null(), null, "{sql}");
        assert!(!evaluation.may_raise(), "{sql}");
    }
}

#[test]
fn clock_functions_reject_unaccepted_arguments() {
    for text in ["now(1)", "clock_timestamp(1)", "timeofday(1)"] {
        assert!(read(context(), text).ty().is_none(), "{text}");
    }
}

#[test]
fn a_text_column_compares_with_the_current_user_without_raising() {
    let compared = read(context(), "x = current_user");
    assert!(!compared.may_raise());
    let admitted = read(context(), "x = current_user OR true");
    assert_eq!(admitted.outcomes(), Outcomes::TRUE);
    assert!(!admitted.may_raise());
}

#[test]
fn the_current_user_raises_against_another_named_collation() {
    // `name` carries the "C" collation, which conflicts with any other
    // implicit collation but the default.
    assert!(read(conflicting_texts(), "icu = current_user").may_raise());
    assert!(read(conflicting_texts(), "current_user < bytes").may_raise());
    assert!(!read(conflicting_texts(), "plain = current_user").may_raise());
}

#[test]
fn an_explicit_collation_settles_the_comparison() {
    // An explicit collation wins over the implicit one of the other operand,
    // so the comparison has a collation, even under a collation the context
    // cannot identify, which raises only where it names none.
    for (sql, raises) in [
        (r#"icu < bytes COLLATE "C""#, Raises::Never),
        (r#"icu COLLATE "C" < bytes"#, Raises::Never),
        (r#"icu COLLATE "und-x-icu" = bytes"#, Raises::Never),
        (r#"icu < bytes COLLATE "unlisted""#, Raises::Only(pg::UNDEFINED_OBJECT)),
    ] {
        let evaluation = read(conflicting_texts(), sql);
        assert_eq!(evaluation.raises(), raises, "{sql}");
        assert_eq!(evaluation.outcomes(), Outcomes { null: false, ..Outcomes::ANY }, "{sql}");
    }
    let evaluation = read(conflicting_texts(), r#"(icu < bytes COLLATE "C") IS NOT NULL"#);
    assert_eq!((evaluation.outcomes(), evaluation.may_raise()), (Outcomes::TRUE, false));
    // PostgreSQL refuses two different explicit collations.
    let mismatch = r#"icu COLLATE "und-x-icu" < bytes COLLATE "C""#;
    assert!(read(conflicting_texts(), mismatch).always_raises());
    // The comparison runs under the explicit collation, which orders by
    // byte here although the other side carries the default collation.
    let ordered = read(conflicting_texts(), r#"'B' COLLATE "C" < CAST('a' AS TEXT)"#);
    assert_eq!((ordered.outcomes(), ordered.may_raise()), (Outcomes::TRUE, false));
}

#[test]
fn a_collation_applies_to_text_alone() {
    let null = read(conflicting_texts(), r#"NULL COLLATE "C""#);
    assert!(null.is_always_null());
    assert!(null.collation().explicit);
    let literal = read(conflicting_texts(), r#"'a' COLLATE "C""#);
    assert_eq!(literal.constant(), Some(&PgValue::Text("a".into())));
    assert!(!literal.may_raise());
    assert!(read(conflicting_texts(), r#"1 COLLATE "C""#).may_raise());
}

/// PostgreSQL 18.7 refuses a `COLLATE` naming no collation with `42704`, and
/// a name the context cannot identify may name one.
#[test]
fn an_unidentified_collation_may_name_none() {
    let literal = read(conflicting_texts(), r#"'a' COLLATE "nope""#);
    assert_eq!(literal.raises(), Raises::Only(pg::UNDEFINED_OBJECT));
    assert!(literal.may_be(&PgValue::Text("a".into())) && !literal.may_be_null());
    for sql in [r#"'a' COLLATE "nope" = 'b'"#, r#"'a'::text COLLATE "nope" = 'b'::text"#] {
        let evaluation = read(conflicting_texts(), sql);
        assert_eq!(evaluation.raises(), Raises::Only(pg::UNDEFINED_OBJECT), "{sql}");
        assert!(!evaluation.always_raises(), "{sql}");
    }
    // A collation that exists may still differ from the other explicit one.
    for sql in [
        r#"'a' COLLATE "C" = 'b' COLLATE "nope""#,
        r#"'a' COLLATE "nope" || 'b' COLLATE "C""#,
        r#"('a' COLLATE "nope" || 'b') || 'c' COLLATE "C""#,
    ] {
        let evaluation = read(conflicting_texts(), sql);
        assert_eq!(evaluation.raises(), Raises::Any, "{sql}");
        assert!(!evaluation.always_raises(), "{sql}");
    }
}

/// PostgreSQL 18.7 refuses with `42P21` every expression in which two
/// different explicit collations meet, while it parses the expression.
#[test]
fn two_explicit_collations_meeting_always_raise() {
    for sql in [
        r#"'a' COLLATE "C" || 'b' COLLATE "POSIX""#,
        r#"'a' COLLATE "C" || 'b' COLLATE "POSIX" = 'ab'"#,
        r#"('a' COLLATE "C" || 'b' COLLATE "POSIX") IS NULL"#,
        r#"'a' COLLATE "C" || NULL COLLATE "POSIX""#,
        r#"nullable COLLATE "C" = 'b' COLLATE "POSIX""#,
        r#"ARRAY['a' COLLATE "C", 'b' COLLATE "POSIX"]"#,
        r#"ARRAY['a'] COLLATE "C" = ARRAY['b'] COLLATE "POSIX""#,
        r#"CASE WHEN plain = 'a' THEN 'a' COLLATE "C" ELSE 'b' COLLATE "POSIX" END"#,
        r#"'a' COLLATE "C" LIKE 'b' COLLATE "POSIX""#,
        r#"'a' LIKE 'b' COLLATE "C" ESCAPE '#' COLLATE "POSIX""#,
        r#"'a' IN ('b' COLLATE "C", 'c' COLLATE "POSIX")"#,
        r#"'a' = ANY(ARRAY['b' COLLATE "C", 'c' COLLATE "POSIX"])"#,
        r#"coalesce('a' COLLATE "C", 'b' COLLATE "POSIX")"#,
        r#"greatest('a' COLLATE "C", 'b' COLLATE "POSIX")"#,
        r#"'a' COLLATE "C" ~ 'b' COLLATE "POSIX""#,
        r#"(1 / 0)::text COLLATE "C" || 'b' COLLATE "POSIX""#,
    ] {
        let evaluation = read(conflicting_texts(), sql);
        assert!(evaluation.always_raises(), "{sql}");
        assert_eq!(evaluation.raises(), Raises::Only(pg::COLLATION_MISMATCH), "{sql}");
    }
    // A comparison's result carries no collation, and an `IN` compares a
    // member that reads a column by itself.
    for sql in [
        r#"('a' COLLATE "C" = 'x') AND ('b' COLLATE "POSIX" = 'y')"#,
        r#"'a' IN ('b' COLLATE "C", plain COLLATE "POSIX")"#,
        r#"'a' COLLATE "C" COLLATE "POSIX" || 'b' COLLATE "POSIX""#,
    ] {
        assert!(!read(conflicting_texts(), sql).may_raise(), "{sql}");
    }
    // A row keeps the collation of each field.
    let row = read(conflicting_texts(), r#"ROW('a' COLLATE "C", 'b' COLLATE "POSIX") IS NULL"#);
    assert!(!row.always_raises());
}

/// PostgreSQL 18.7 compares a simple `CASE` operand with each `WHEN` value
/// under the operand's collation carried implicitly, and the operand meets
/// no result.
#[test]
fn a_simple_case_operand_meets_no_other_collation() {
    for sql in [
        r#"CASE 'a' COLLATE "C" WHEN 'b' COLLATE "POSIX" THEN 1 ELSE 0 END"#,
        r#"CASE 'a' COLLATE "C" WHEN 'b' COLLATE "POSIX" THEN 'x' COLLATE "POSIX" ELSE 'y' END"#,
        r#"CASE 'a' WHEN 'b' COLLATE "C" THEN 1 WHEN 'c' COLLATE "POSIX" THEN 2 END"#,
        r#"(CASE 'a' COLLATE "C" WHEN 'b' THEN 'x' END) || 'y' COLLATE "POSIX""#,
    ] {
        assert!(!read(conflicting_texts(), sql).may_raise(), "{sql}");
    }
    let result = read(
        conflicting_texts(),
        r#"(CASE 'a' WHEN 'b' THEN 'x' COLLATE "C" END) || 'y' COLLATE "POSIX""#,
    );
    assert_eq!(result.raises(), Raises::Only(pg::COLLATION_MISMATCH));
    assert!(result.always_raises());
}

/// PostgreSQL 18.7 casts text to a collatable type under the operand's
/// collation, explicit or implicit, and a type without one drops it.
#[test]
fn a_cast_to_text_keeps_the_collation_of_its_operand() {
    for sql in [
        r#"CAST('a' COLLATE "C" AS text) || 'b' COLLATE "POSIX""#,
        r#"('a' COLLATE "C")::varchar || 'b' COLLATE "POSIX""#,
        r#"(('a' COLLATE "C")::text)::varchar(3) || 'b' COLLATE "POSIX""#,
        r#"CAST(NULL COLLATE "C" AS text) || 'b' COLLATE "POSIX""#,
    ] {
        let evaluation = read(conflicting_texts(), sql);
        assert!(evaluation.always_raises(), "{sql}");
        assert_eq!(evaluation.raises(), Raises::Only(pg::COLLATION_MISMATCH), "{sql}");
    }
    for sql in [
        r#"CAST('a' COLLATE "C" AS text) COLLATE "POSIX" || 'b' COLLATE "POSIX""#,
        r#"CAST(CAST('1' COLLATE "C" AS integer) AS text) || 'b' COLLATE "POSIX""#,
    ] {
        assert!(!read(conflicting_texts(), sql).may_raise(), "{sql}");
    }
    let implicit = read(conflicting_texts(), "CAST(icu AS text) < bytes");
    assert_eq!(implicit.raises(), Raises::Only(pg::INDETERMINATE_COLLATION));
}

/// PostgreSQL 18.7 reads a subquery's output under an implicit collation, so
/// `(SELECT 'a' COLLATE "C") || 'b' COLLATE "POSIX"` is `'ab'`.
#[test]
fn a_subquery_output_carries_its_collation_implicitly() {
    let explicit = TextRules { explicit: true, ..TextRules::C };
    let column = Evaluation::known(PgValue::Text("a".into()), Type::Builtin(BuiltinType::Text))
        .with_collation(explicit);
    let query = QueryEvaluation::new(Rows::ONE, Some(vec![column]), false);
    for sql in [
        r#"(SELECT a) || 'b' COLLATE "POSIX""#,
        r#"'b' COLLATE "POSIX" < ALL(SELECT a)"#,
        r#"'b' COLLATE "POSIX" IN (SELECT a)"#,
    ] {
        let evaluation = read(conflicting_texts().with_query(query.clone()), sql);
        assert!(!evaluation.may_raise(), "{sql}");
    }
}

/// SQLite lets two explicit collations meet, the left one winning.
#[test]
fn sqlite_lets_two_explicit_collations_meet() {
    let dialect = sqlparser::dialect::SQLiteDialect {};
    let evaluation = evaluate(
        &parse(r#"'a' COLLATE "C" || 'b' COLLATE "POSIX""#),
        &dialect,
        &mut conflicting_texts(),
        &Guarantees::new(),
    )
    .expect("the context resolves");
    assert!(!evaluation.always_raises());
}

#[test]
fn a_deciding_constant_folds_the_chain_before_it_runs() {
    // PostgreSQL's planner reduces a chain holding `true` under `OR`, or
    // `false` under `AND`, to that constant, so the other terms never run.
    for (sql, decided) in [
        ("icu < bytes OR true", Outcomes::TRUE),
        ("true OR icu < bytes", Outcomes::TRUE),
        ("icu < bytes OR 1 = 1", Outcomes::TRUE),
        ("icu < bytes OR (plain < icu OR NOT false)", Outcomes::TRUE),
        ("icu < bytes AND false", Outcomes::FALSE),
    ] {
        let evaluation = read(conflicting_texts(), sql);
        assert_eq!((evaluation.outcomes(), evaluation.may_raise()), (decided, false), "{sql}");
    }
    // The planner folds every constant before the deciding one, and a
    // constant that raises raises there, but never reaches one after it.
    assert!(read(context(), "1 / 0 = 1 OR true").may_raise());
    assert!(read(context(), "id > 1 / 0 OR true").may_raise());
    assert!(!read(context(), "true OR 1 / 0 = 1").may_raise());
    // A term that reads a column is not folded, whatever it evaluates to.
    assert!(read(conflicting_texts(), "icu < bytes OR plain = plain").may_raise());
}

/// PostgreSQL 18.7 raises what it raises while it parses a term, whichever
/// term decides the chain.
#[test]
fn a_deciding_constant_keeps_what_parsing_raises() {
    for sql in [
        r#"false AND ('a' COLLATE "C" = 'b' COLLATE "POSIX")"#,
        r#"true OR ('a' COLLATE "C" = 'b' COLLATE "POSIX")"#,
        r#"('a' COLLATE "C" = 'b' COLLATE "POSIX") AND false"#,
        r#"plain = 'a' AND false AND ('a' COLLATE "C" || 'b' COLLATE "POSIX") = 'ab'"#,
        r#"plain = 'a' OR ('a' COLLATE "C" = 'b' COLLATE "POSIX")"#,
    ] {
        let evaluation = read(conflicting_texts(), sql);
        assert!(evaluation.always_raises(), "{sql}");
        assert_eq!(evaluation.raises(), Raises::Only(pg::COLLATION_MISMATCH), "{sql}");
    }
    let unidentified = read(conflicting_texts(), r#"false AND ('a' COLLATE "nope" = 'b')"#);
    assert_eq!(unidentified.outcomes(), Outcomes::FALSE);
    assert_eq!(unidentified.raises(), Raises::Only(pg::UNDEFINED_OBJECT));
}

/// PostgreSQL 18.7 picks every operator and reads every untyped literal
/// while it parses, so the error of an operator it cannot pick or of a
/// literal the other side's type cannot read raises whichever term decides
/// the expression.
#[test]
fn operator_resolution_raises_while_parsing() {
    let misread = [
        ("NULL + NULL", pg::AMBIGUOUS_FUNCTION),
        ("'2024-01-31' + NULL", pg::AMBIGUOUS_FUNCTION),
        ("'1' + '2'", pg::AMBIGUOUS_FUNCTION),
        ("TRUE OR ('2024-01-31' + NULL) = ('2024-01-31' + NULL)", pg::AMBIGUOUS_FUNCTION),
        ("TRUE OR ('1' + '2') = 3", pg::AMBIGUOUS_FUNCTION),
        ("FALSE AND (NULL - NULL) IS NULL", pg::AMBIGUOUS_FUNCTION),
        ("id = 1 OR NULL + NULL IS NULL", pg::AMBIGUOUS_FUNCTION),
        ("CASE WHEN TRUE THEN 1 ELSE NULL * NULL END", pg::AMBIGUOUS_FUNCTION),
        ("TRUE OR -NULL IS NULL", pg::AMBIGUOUS_FUNCTION),
        ("TRUE OR -'1' = 1", pg::AMBIGUOUS_FUNCTION),
        ("TRUE OR ~ NULL IS NULL", pg::AMBIGUOUS_FUNCTION),
        (
            "('2024-03-31 00:30:00+00' > timestamptz '2024-01-31 23:00:00+00') \
             OR (('2024-01-31' + NULL) = ('2024-01-31' + NULL))",
            pg::AMBIGUOUS_FUNCTION,
        ),
        ("TRUE OR (1 + TRUE) = 3", pg::UNDEFINED_FUNCTION),
        ("TRUE OR (1 + TRUE) + 2 = 3", pg::UNDEFINED_FUNCTION),
        ("FALSE AND id + TRUE = 1", pg::UNDEFINED_FUNCTION),
        ("TRUE OR 1 = TRUE", pg::UNDEFINED_FUNCTION),
        ("TRUE OR x = 5", pg::UNDEFINED_FUNCTION),
        ("TRUE OR x + 1 = 2", pg::UNDEFINED_FUNCTION),
        ("TRUE OR date '2024-01-01' + 1::bigint = date '2024-01-02'", pg::UNDEFINED_FUNCTION),
        ("TRUE OR |/ TRUE = 1", pg::UNDEFINED_FUNCTION),
        ("TRUE OR nullif(1, TRUE) = 1", pg::UNDEFINED_FUNCTION),
        ("TRUE OR coalesce(1, TRUE) = 1", pg::DATATYPE_MISMATCH),
        ("TRUE OR coalesce(1, 'a') = 1", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR 5 IN (1, 'a')", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR 'x' IN (1, 2)", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR CASE WHEN FALSE THEN 1 ELSE 'a' END = 1", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR 1 = ANY(ARRAY[1, 'a'])", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR 1 BETWEEN 'a' AND 2", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR 5 = 'a'", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR 'a' = 5", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR id = 'a'", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR TRUE = 'maybe'", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR 1.5 + 'x' = 1", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR 5 = '99999999999'", pg::NUMERIC_VALUE_OUT_OF_RANGE),
        ("TRUE OR 'maybe'", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE AND NOT 'maybe'", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR CASE WHEN 'maybe' THEN TRUE END", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR 'a' IS TRUE", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR 'a' IS UNKNOWN", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR CAST(1 / 0 AS date) IS NULL", pg::CANNOT_COERCE),
        ("TRUE OR CAST(1 AS date) IS NULL", pg::CANNOT_COERCE),
        ("TRUE OR CAST(1::smallint AS boolean)", pg::CANNOT_COERCE),
        ("TRUE OR CAST(TRUE AS date) IS NULL", pg::CANNOT_COERCE),
        ("TRUE OR CAST(ARRAY[1] AS date) IS NULL", pg::CANNOT_COERCE),
        ("TRUE OR 'abc'::int = 1", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR CAST('x' AS int[]) IS NULL", pg::INVALID_TEXT_REPRESENTATION),
        ("TRUE OR date 'x' IS NULL", pg::INVALID_DATETIME_FORMAT),
        ("TRUE OR INTERVAL 'x' IS NULL", pg::INVALID_DATETIME_FORMAT),
        ("TRUE OR 'x'::varchar(0) = 'a'", pg::INVALID_PARAMETER_VALUE),
        ("TRUE OR varchar(0) 'x' = 'a'", pg::INVALID_PARAMETER_VALUE),
    ]
    .into_iter()
    .map(|(sql, sqlstate)| (sql, sqlstate, read(context(), sql)))
    .filter(|(_, sqlstate, evaluation)| {
        !evaluation.always_raises() || evaluation.raises() != Raises::Only(*sqlstate)
    })
    .collect::<Vec<_>>();
    assert!(misread.is_empty(), "{misread:#?}");
    for sql in [
        "TRUE OR '1' + 2 = 3",
        "TRUE OR NULL = 5",
        "TRUE OR 'a' < 'b'",
        "TRUE OR 1 = NULL",
        "TRUE OR 'abc'::text::int = 1",
        "TRUE OR CAST(NULL AS date) IS NULL",
        "TRUE OR CAST(NULL::boolean AS int) IS NULL",
        "TRUE OR '12345'::numeric(3,0) = 1",
        "TRUE OR numeric(3,0) '12345' = 1",
        "TRUE OR 'abc'::varchar(2) = 'ab'",
        "TRUE OR 'a' IS NULL",
    ] {
        let evaluation = read(context(), sql);
        assert_eq!(evaluation.outcomes(), Outcomes::TRUE, "{sql}");
        assert!(!evaluation.may_raise(), "{sql}");
    }
}

/// PostgreSQL 18.7 refuses each of these over an empty table, a condition
/// of another type than `boolean`, constructs whose inputs fall in different
/// type categories and literals a column's type cannot read, and runs each
/// sibling without its refused term.
#[test]
fn parse_refusals_hold_whatever_the_rows() {
    let numeric = sqlparser_expr_eval::sql_values::postgres::NumericTypmod::new(3, 1);
    let context = || {
        Ctx::with_columns(vec![
            ("n".into(), column(Type::Builtin(BuiltinType::Bigint), true)),
            ("s".into(), column(Type::Builtin(BuiltinType::Text), true)),
            ("b".into(), column(Type::Builtin(BuiltinType::Boolean), true)),
            ("d".into(), column(Type::Builtin(BuiltinType::Date), true)),
            ("ts".into(), column(Type::Builtin(BuiltinType::Timestamp(None)), true)),
            ("tz".into(), column(Type::Builtin(BuiltinType::TimestampTz(None)), true)),
            ("nu".into(), column(Type::Builtin(BuiltinType::Numeric(numeric)), true)),
        ])
    };
    let misread = [
        ("COALESCE(n, TRUE) = 1", pg::DATATYPE_MISMATCH),
        ("b OR n", pg::DATATYPE_MISMATCH),
        ("n > 0 OR n", pg::DATATYPE_MISMATCH),
        ("n > 0 OR NOT n", pg::DATATYPE_MISMATCH),
        ("n > 0 OR n IS TRUE", pg::DATATYPE_MISMATCH),
        ("n > 0 OR CASE WHEN n THEN TRUE END", pg::DATATYPE_MISMATCH),
        ("n > 0 OR (tz OR b)", pg::DATATYPE_MISMATCH),
        ("n > 0 OR GREATEST(n, b) IS NULL", pg::DATATYPE_MISMATCH),
        ("n > 0 OR ARRAY[n, b] IS NULL", pg::DATATYPE_MISMATCH),
        ("n > 0 OR COALESCE(s, d) IS NULL", pg::DATATYPE_MISMATCH),
        ("n > 0 OR CASE WHEN b THEN n ELSE s END IS NULL", pg::DATATYPE_MISMATCH),
        ("CASE WHEN n > 0 THEN 1 ELSE 'x' END = 1", pg::INVALID_TEXT_REPRESENTATION),
        ("COALESCE(n, 'x') = 1", pg::INVALID_TEXT_REPRESENTATION),
        (
            "(timestamptz '2024-01-31 23:00:00+00' IS NOT NULL) OR (n = 'abc')",
            pg::INVALID_TEXT_REPRESENTATION,
        ),
        ("n > 0 OR n = 'abc'", pg::INVALID_TEXT_REPRESENTATION),
        ("n > 0 OR d = 'garbage'", pg::INVALID_DATETIME_FORMAT),
        ("n > 0 OR ts = '2024-13-45'", pg::DATETIME_FIELD_OVERFLOW),
        ("n > 0 OR 1 = TRUE", pg::UNDEFINED_FUNCTION),
    ]
    .into_iter()
    .map(|(sql, sqlstate)| (sql, sqlstate, read(context(), sql).parse_refusal()))
    .filter(|(_, sqlstate, refusal)| *refusal != Some(Raises::Only(*sqlstate)))
    .collect::<Vec<_>>();
    assert!(misread.is_empty(), "{misread:#?}");
    for sql in [
        "COALESCE(n, 1) = 1",
        "b OR n > 0",
        "n > 0 OR n = '5'",
        "n > 0 OR GREATEST(n, 1.5) IS NULL",
        "n > 0 OR COALESCE(d, ts) IS NULL",
        "n > 0 OR nu = '12345'",
        "n / 0 = 1",
    ] {
        let evaluation = read(context(), sql);
        assert_eq!(evaluation.parse_refusal(), None, "{sql}");
        assert!(evaluation.may_be_null() || evaluation.may_be_true(), "{sql}");
    }
    assert_eq!(read(context(), "n / 0 = 1").raises(), Raises::Only(pg::DIVISION_BY_ZERO));
    // A `timestamptz` written without an offset raises nothing while it is
    // read, unless a `TimeZone` far enough out moves it past the range.
    assert_eq!(
        read(context(), "s = 'a' OR (tz > '2024-01-01' AND (NULL + NULL) IS NULL)").parse_refusal(),
        Some(Raises::Only(pg::AMBIGUOUS_FUNCTION))
    );
    for sql in ["tz > '2024-01-01'", "timestamptz '2024-01-01' IS NOT NULL"] {
        assert!(!read(context(), sql).may_raise(), "{sql}");
    }
    let edge = read(context(), "n > 0 OR tz > '294276-12-31 23:00'");
    assert_eq!((edge.parse_refusal(), edge.may_raise()), (None, true));
    // The literal compares as `numeric`, the modifier left to assignments.
    assert!(!read(context(), "nu = '12345'").may_raise());
}

/// The SQLSTATE and message PostgreSQL 18.7 reports for each of these over an
/// empty table, and `None` where it runs.
const PARSE_REFUSALS: &[(&str, Option<(&str, &str)>)] = &[
    ("n = CAST('abc' AS bigint)", Some(("22P02", "invalid input syntax for type bigint: \"abc\""))),
    ("(NULL + NULL) IS NULL", Some(("42725", "operator is not unique: unknown + unknown"))),
    ("(- NULL) IS NULL", Some(("42725", "operator is not unique: - unknown"))),
    ("payload > '{}'", Some(("42883", "operator does not exist: json > unknown"))),
    ("payload = '{}'", Some(("42883", "operator does not exist: json = unknown"))),
    (
        "payload IS NOT DISTINCT FROM '{}'",
        Some(("42883", "operator does not exist: json = unknown")),
    ),
    ("payload IS DISTINCT FROM payload", Some(("42883", "operator does not exist: json = json"))),
    ("payload IS NOT DISTINCT FROM NULL", None),
    ("NULL IS DISTINCT FROM payload", None),
    ("bin IS NOT DISTINCT FROM '{}'", None),
    ("bin IS NOT DISTINCT FROM '{'", Some(("22P02", "invalid input syntax for type json"))),
    ("payload IN ('{}')", Some(("42883", "operator does not exist: json = unknown"))),
    ("payload NOT IN ('{}')", Some(("42883", "operator does not exist: json <> unknown"))),
    ("NULLIF(payload, '{}') IS NULL", Some(("42883", "operator does not exist: json = unknown"))),
    ("n = ANY(ARRAY[NULL])", Some(("42883", "operator does not exist: bigint = text"))),
    ("n = ANY(ARRAY[n, b])", Some(("42804", "ARRAY types bigint and boolean cannot be matched"))),
    ("n = ANY(n)", Some(("42809", "op ANY/ALL (array) requires array on right side"))),
    (
        "CAST(CAST(NULL AS bigint) AS json) IS NULL",
        Some(("42846", "cannot cast type bigint to json")),
    ),
    (
        "CAST(n AS varchar(0)) IS NULL",
        Some(("22023", "length for type varchar must be at least 1")),
    ),
    (
        "n = 'abc' OR payload = '{}'",
        Some(("22P02", "invalid input syntax for type bigint: \"abc\"")),
    ),
    ("payload = '{}' OR n = 'abc'", Some(("42883", "operator does not exist: json = unknown"))),
    ("n BETWEEN b AND 'abc'", Some(("42883", "operator does not exist: bigint >= boolean"))),
    (
        "n = TRUE AND CAST(n AS json) IS NULL",
        Some(("42883", "operator does not exist: bigint = boolean")),
    ),
    (
        "CASE WHEN payload = '{}' THEN 1 ELSE b END IS NULL",
        Some(("42883", "operator does not exist: json = unknown")),
    ),
    (
        "COALESCE(n, payload = '{}') IS NULL",
        Some(("42883", "operator does not exist: json = unknown")),
    ),
    (
        "COALESCE(n, TRUE) = 1",
        Some(("42804", "COALESCE types bigint and boolean cannot be matched")),
    ),
    ("b OR n", Some(("42804", "argument of OR must be type boolean, not type bigint"))),
    ("n > 0 OR NOT n", Some(("42804", "argument of NOT must be type boolean, not type bigint"))),
    (
        "n > 0 OR n IS TRUE",
        Some(("42804", "argument of IS TRUE must be type boolean, not type bigint")),
    ),
    (
        "n > 0 OR CASE WHEN n THEN TRUE END",
        Some(("42804", "argument of CASE/WHEN must be type boolean, not type bigint")),
    ),
    (
        "n > 0 OR GREATEST(n, b) IS NULL",
        Some(("42804", "GREATEST types bigint and boolean cannot be matched")),
    ),
    (
        "n > 0 OR ARRAY[n, b] IS NULL",
        Some(("42804", "ARRAY types bigint and boolean cannot be matched")),
    ),
    (
        "n > 0 OR COALESCE(s, d) IS NULL",
        Some(("42804", "COALESCE types text and date cannot be matched")),
    ),
    (
        "n > 0 OR CASE WHEN b THEN n ELSE s END IS NULL",
        Some(("42804", "CASE types text and bigint cannot be matched")),
    ),
    (
        "CASE WHEN n > 0 THEN 1 ELSE 'x' END = 1",
        Some(("22P02", "invalid input syntax for type integer: \"x\"")),
    ),
    ("COALESCE(n, 'x') = 1", Some(("22P02", "invalid input syntax for type bigint: \"x\""))),
    ("n > 0 OR d = 'garbage'", Some(("22007", "invalid input syntax for type date: \"garbage\""))),
    (
        "n > 0 OR ts = '2024-13-45'",
        Some(("22008", "date/time field value out of range: \"2024-13-45\"")),
    ),
    ("n > 0 OR 1 = TRUE", Some(("42883", "operator does not exist: integer = boolean"))),
    // The planner folds the cast, after parsing.
    ("si = CAST(40000 AS smallint)", None),
    ("f % 'x' IS NULL", Some(("42883", "operator does not exist: double precision % unknown"))),
    ("'x' % f IS NULL", Some(("42883", "operator does not exist: unknown % double precision"))),
    (
        "COALESCE(si, n, b) IS NULL",
        Some(("42804", "COALESCE types bigint and boolean cannot be matched")),
    ),
    (
        "COALESCE(n, n, b) IS NULL",
        Some(("42804", "COALESCE types bigint and boolean cannot be matched")),
    ),
    (
        "COALESCE(n, si, b) IS NULL",
        Some(("42804", "COALESCE types bigint and boolean cannot be matched")),
    ),
    (
        "CAST(s AS varchar(10485761)) IS NULL",
        Some(("22023", "length for type varchar cannot exceed 10485760")),
    ),
    (
        "CAST(s AS varchar(0)[]) IS NULL",
        Some(("22023", "length for type varchar must be at least 1")),
    ),
    (
        "CAST(s AS numeric(0)) IS NULL",
        Some(("22023", "NUMERIC precision 0 must be between 1 and 1000")),
    ),
    (
        "CAST(s AS numeric(5, 2000)) IS NULL",
        Some(("22023", "NUMERIC scale 2000 must be between -1000 and 1000")),
    ),
    (
        "CAST('{1,x}' AS int[]) IS NULL",
        Some(("22P02", "invalid input syntax for type integer: \"x\"")),
    ),
    ("CAST('{1' AS int[]) IS NULL", Some(("22P02", "malformed array literal: \"{1\""))),
    ("CAST('{' AS jsonb) IS NULL", Some(("22P02", "invalid input syntax for type json"))),
    (
        "n = '99999999999999999999'",
        Some(("22003", "value \"99999999999999999999\" is out of range for type bigint")),
    ),
    ("f = '1e400'", Some(("22003", "\"1e400\" is out of range for type double precision"))),
    ("CAST('1e200000' AS numeric) IS NULL", Some(("22003", "value overflows numeric format"))),
    (
        "CAST('99999999999 years' AS interval) IS NULL",
        Some(("22015", "interval field value out of range: \"99999999999 years\"")),
    ),
    (
        "interval '99999999999 years' IS NULL",
        Some(("22015", "interval field value out of range: \"99999999999 years\"")),
    ),
    ("NULLIF(n, 1) IS NULL", None),
    ("s = ANY(ARRAY[NULL])", None),
    ("n = ANY(ARRAY['1'])", Some(("42883", "operator does not exist: bigint = text"))),
    ("f + '1' IS NULL", None),
    ("f + 'x' IS NULL", Some(("22P02", "invalid input syntax for type double precision: \"x\""))),
    ("COALESCE(CAST(NULL AS numeric(5, 2)), 0.125) = 0.125", None),
    (
        "n = 'abc' OR TRUE OR payload = '{}'",
        Some(("22P02", "invalid input syntax for type bigint: \"abc\"")),
    ),
    (
        "payload = '{}' OR 1 = 1 OR n = 'abc'",
        Some(("42883", "operator does not exist: json = unknown")),
    ),
    (
        "1 = TRUE OR n = 'abc' OR TRUE",
        Some(("42883", "operator does not exist: integer = boolean")),
    ),
    ("n BETWEEN 'abc' AND b", Some(("22P02", "invalid input syntax for type bigint: \"abc\""))),
    (
        "COALESCE(n, b, payload = '{}') IS NULL",
        Some(("42883", "operator does not exist: json = unknown")),
    ),
    (
        "n = 'abc' OR s COLLATE \"C\" = s COLLATE \"POSIX\"",
        Some(("22P02", "invalid input syntax for type bigint: \"abc\"")),
    ),
    ("n IN (1, 'abc', b)", Some(("22P02", "invalid input syntax for type bigint: \"abc\""))),
    (
        "CAST(s AS varchar(0)[][]) IS NULL",
        Some(("22023", "length for type varchar must be at least 1")),
    ),
    ("n << n IS NULL", Some(("42883", "operator does not exist: bigint << bigint"))),
    ("(1 / 0) << n IS NULL", Some(("42883", "operator does not exist: integer << bigint"))),
    ("'5' << n IS NULL", Some(("42883", "operator does not exist: unknown << bigint"))),
    ("s | s IS NULL", Some(("42883", "operator does not exist: text | text"))),
    ("NULL & s IS NULL", Some(("42883", "operator does not exist: unknown & text"))),
    ("f # '5' IS NULL", Some(("42883", "operator does not exist: double precision # unknown"))),
    ("'5' << si IS NULL", Some(("42725", "operator is not unique: unknown << smallint"))),
    ("(NULL & NULL) IS NULL", Some(("42725", "operator is not unique: unknown & unknown"))),
    ("n & 'x' IS NULL", Some(("22P02", "invalid input syntax for type bigint: \"x\""))),
    ("si & '99999' IS NULL", Some(("22003", "value \"99999\" is out of range for type smallint"))),
    ("n & si IS NULL", None),
];

#[test]
fn a_parse_refusal_answers_the_message_postgresql_reports() {
    let columns = || {
        Ctx::with_columns(
            [
                ("n", BuiltinType::Bigint),
                ("s", BuiltinType::Text),
                ("b", BuiltinType::Boolean),
                ("d", BuiltinType::Date),
                ("ts", BuiltinType::Timestamp(None)),
                ("f", BuiltinType::DoublePrecision),
                ("si", BuiltinType::Smallint),
                ("payload", BuiltinType::Json),
                ("bin", BuiltinType::Jsonb),
            ]
            .into_iter()
            .map(|(name, ty)| (name.into(), column(Type::Builtin(ty), true)))
            .collect(),
        )
    };
    let misread = PARSE_REFUSALS
        .iter()
        .filter_map(|&(sql, expected)| {
            let evaluation = read(columns(), sql);
            let sqlstate = evaluation.parse_refusal().map(|raises| {
                raises.sqlstate().map_or("any".into(), |sqlstate| sqlstate.to_string())
            });
            let message = evaluation.parse_refusal_message();
            (sqlstate.as_deref() != expected.map(|(sqlstate, _)| sqlstate)
                || message != expected.map(|(_, message)| message))
            .then(|| format!("{sql}: {sqlstate:?} {message:?}"))
        })
        .collect::<Vec<_>>();
    assert!(misread.is_empty(), "{misread:#?}");
    // Refused, with a message the reading does not word.
    for sql in ["CAST(s AS numeric(99999999999)) IS NULL", "CAST('{\"x\"}' AS int[]) IS NULL"] {
        let evaluation = read(columns(), sql);
        assert!(evaluation.parse_refusal().is_some(), "{sql}");
        assert_eq!(evaluation.parse_refusal_message(), None, "{sql}");
    }
    let absent = read(columns(), "COALESCE(CAST(NULL AS numeric(5, 2)), 0.125) = 0.125");
    assert_eq!(absent.outcomes(), Outcomes::TRUE);
    // Several errors possible, no message.
    let either = read(columns(), "s COLLATE \"C\" = s COLLATE \"POSIX\" OR n = 'abc'");
    assert_eq!(either.parse_refusal_message(), None);
}

/// PostgreSQL parses a subquery before the operand it is compared with, and
/// raises what running the subquery raises only once it accepts both.
#[test]
fn a_subquery_error_hides_a_refusal_only_where_parsing_may_raise_it() {
    let columns = || {
        Ctx::with_columns(vec![
            ("n".into(), column(Type::Builtin(BuiltinType::Bigint), true)),
            ("s".into(), column(Type::Builtin(BuiltinType::Text), true)),
        ])
    };
    let query = |width: usize| {
        let columns = vec![column(Type::Builtin(BuiltinType::Bigint), true); width];
        QueryEvaluation::new(Rows::ANY, Some(columns), true)
    };
    let misread = read(columns(), "n = 'abc'");
    for (sql, width, message) in [
        ("s IN (SELECT n)", 1, "operator does not exist: text = bigint"),
        ("s = ANY (SELECT n)", 1, "operator does not exist: text = bigint"),
        ("s < ALL (SELECT n)", 1, "operator does not exist: text < bigint"),
        ("s = (SELECT n)", 1, "operator does not exist: text = bigint"),
        ("(n, s) IN (SELECT n, n)", 2, "operator does not exist: text = bigint"),
        ("EXISTS (SELECT n) OR s = n", 1, "operator does not exist: text = bigint"),
    ] {
        let unknown = read(columns().with_query(query(width)), sql);
        assert_eq!(unknown.parse_refusal(), Some(Raises::Any), "{sql}");
        let parsed = query(width).with_parsing(Parsing::default());
        let refused = read(columns().with_query(parsed), sql);
        assert_eq!(refused.parse_refusal(), Some(Raises::Only(pg::UNDEFINED_FUNCTION)), "{sql}");
        assert_eq!(refused.parse_refusal_message(), Some(message), "{sql}");
    }
    for sql in [
        "s IN (SELECT n)",
        "(s + s) IN (SELECT n)",
        "(s + s) = ANY (SELECT n)",
        "(s + s, n) IN (SELECT n, n)",
        "EXISTS (SELECT n) OR s = n",
    ] {
        let width = if sql.contains("n, n") { 2 } else { 1 };
        let refused = query(width).with_parsing(misread.parsing().clone());
        let evaluation = read(columns().with_query(refused), sql);
        assert_eq!(evaluation.parse_refusal(), misread.parse_refusal(), "{sql}");
        assert_eq!(evaluation.parse_refusal_message(), misread.parse_refusal_message(), "{sql}");
    }
}

/// A context whose nested queries parse to `width` columns.
fn querying(width: usize) -> Ctx {
    let columns = vec![column(Type::Builtin(BuiltinType::Bigint), true); width];
    context().with_query(
        QueryEvaluation::new(Rows::ANY, Some(columns), false).with_parsing(Parsing::default()),
    )
}

/// PostgreSQL 18.7 refuses each expression with the message beside it.
#[test]
fn a_subquery_of_the_wrong_width_is_refused_while_parsing() {
    let (many, few, one) = (
        "subquery has too many columns",
        "subquery has too few columns",
        "subquery must return only one column",
    );
    for (width, sql, message) in [
        (2, "id IN (SELECT q)", many),
        (2, "id NOT IN (SELECT q)", many),
        (0, "id IN (SELECT q)", few),
        (2, "id = ANY (SELECT q)", many),
        (2, "id <> ALL (SELECT q)", many),
        (2, "id + ANY (SELECT q)", many),
        (2, "id LIKE ANY (SELECT q)", many),
        (2, "x NOT ILIKE ANY ((SELECT q))", many),
        (1, "(id, x) IN (SELECT q)", few),
        (3, "(id, x) NOT IN (SELECT q)", many),
        (1, "ROW(id, x) = ANY (SELECT q)", few),
        (3, "(id, x) < ALL (SELECT q)", many),
        (1, "(id, x) = (SELECT q)", few),
        (3, "(id, x) < (SELECT q)", many),
        (2, "ROW(id) = (SELECT q)", many),
        (2, "(SELECT q) = 1", one),
        (0, "(SELECT q) = 1", one),
        (2, "id = (SELECT q)", one),
        (2, "(SELECT q) = (id, x)", one),
        (2, "(SELECT q) IN (SELECT q)", one),
        (2, "id IS DISTINCT FROM (SELECT q)", one),
        (2, "id IN ((SELECT q), 3)", one),
        (2, "id BETWEEN (SELECT q) AND 3", one),
        (2, "CASE WHEN true THEN 1 ELSE (SELECT q) END = 1", one),
        (2, "ARRAY(SELECT q) = ARRAY[1]", one),
    ] {
        for sql in [sql.to_owned(), format!("{sql} OR x = id")] {
            let refused = read(querying(width), &sql);
            assert_eq!(refused.parse_refusal(), Some(Raises::Only(pg::SYNTAX_ERROR)), "{sql}");
            assert_eq!(refused.parse_refusal_message(), Some(message), "{sql}");
        }
    }
}

#[test]
fn a_subquery_of_the_right_or_an_unknown_width_is_not_refused() {
    for (width, sql) in [
        (1, "id IN (SELECT q)"),
        (2, "(id, id) IN (SELECT q)"),
        (2, "(id, id) = (SELECT q)"),
        (2, "ROW(id, id) <= (SELECT q)"),
        (2, "((id, id)) = ((SELECT q))"),
        (1, "x LIKE ANY (SELECT q)"),
        (1, "ARRAY(SELECT q) = ARRAY[1]"),
        (2, "EXISTS (SELECT q)"),
        (3, "ROW(t.*) IN (SELECT q)"),
        (3, "(t.*, id) IN (SELECT q)"),
        (2, "(t.*, id) IN (SELECT q)"),
        (3, "(t.*, id) = (SELECT q)"),
    ] {
        let evaluation = read(querying(width), sql);
        assert_eq!(evaluation.parse_refusal(), None, "{sql}");
        assert!(evaluation.may_be_true(), "{sql}");
    }
    // PostgreSQL may refuse the operator of a row it compares with a subquery.
    let open = read(querying(2), "(id, x) = (SELECT q) OR x = id");
    assert_eq!(open.parse_refusal(), Some(Raises::Any));
    // What PostgreSQL refuses inside a row that is not compared stays unread.
    let distinct = read(querying(2), "(id, id) IS DISTINCT FROM (SELECT q)");
    assert_eq!(distinct.parse_refusal(), Some(Raises::Any));
}

/// PostgreSQL parses the subquery, then the operand, and only then counts
/// the columns.
#[test]
fn a_refusal_inside_either_operand_precedes_the_width() {
    let operator = "operator does not exist: text = integer";
    for sql in [
        "(x = id) IN (SELECT q)",
        "(x = id) = ANY (SELECT q)",
        "(id, x = id, id) IN (SELECT q)",
        "(id, x = id, id) = (SELECT q)",
        "(x = id) IS DISTINCT FROM (SELECT q)",
        "x = id OR id IN (SELECT q)",
    ] {
        let refused = read(querying(2), sql);
        assert_eq!(refused.parse_refusal_message(), Some(operator), "{sql}");
    }
    let misread = read(context(), "x = id");
    let columns = vec![column(Type::Builtin(BuiltinType::Bigint), true); 2];
    let query = QueryEvaluation::new(Rows::ANY, Some(columns), false)
        .with_parsing(misread.parsing().clone());
    for sql in ["id IN (SELECT q)", "(id, x, x) = (SELECT q)", "id = (SELECT q)"] {
        let refused = read(context().with_query(query.clone()), sql);
        assert_eq!(refused.parse_refusal_message(), Some(operator), "{sql}");
    }
}

/// SQLite reads a subquery of several columns as a row on either side.
#[test]
fn sqlite_raises_only_where_the_two_rows_differ_in_width() {
    let read = |sql| {
        evaluate(&parse(sql), &SQLiteDialect {}, &mut querying(2), &Guarantees::new())
            .expect("the context resolves")
    };
    for sql in ["id IN (SELECT q)", "(id, id, id) = (SELECT q)"] {
        assert_eq!(read(sql).raises(), Raises::Only(pg::SYNTAX_ERROR), "{sql}");
        assert!(read(sql).always_raises(), "{sql}");
    }
    for sql in ["(id, id) = (SELECT q)", "(SELECT q) = (id, id)"] {
        assert!(!read(sql).always_raises(), "{sql}");
    }
}

#[test]
fn a_row_equal_to_a_subquery_of_its_width_stays_possible() {
    for outcomes in [Outcomes::TRUE, Outcomes::FALSE, Outcomes::NULL] {
        let implied = restrict(querying(2), "(id, id) = (SELECT q)", outcomes);
        assert!(!implied.is_impossible(), "{outcomes:?}");
    }
}

#[test]
fn a_membership_of_an_operand_no_row_holds_has_no_outcome() {
    let integer = Type::Builtin(BuiltinType::Integer);
    for sql in ["never IN (SELECT n)", "never = ANY (SELECT n)", "never IN UNNEST(ARRAY[1])"] {
        let query =
            QueryEvaluation::new(Rows::ANY, Some(vec![column(integer.clone(), true)]), false);
        let context =
            Ctx::with_columns(vec![("never".into(), Evaluation::impossible(integer.clone()))])
                .with_query(query);
        assert!(read(context, sql).is_impossible(), "{sql}");
    }
}

/// Constants PostgreSQL 18.7 raises for, each compared with the column named
/// beside it, and the SQLSTATE and message it reports.
const RAISING_CONSTANTS: &[(&str, &str, &str, &str)] = &[
    ("si", "CAST(40000 AS smallint)", "22003", "smallint out of range"),
    ("n", "CAST(123.45 AS numeric(3,1))", "22003", "numeric field overflow"),
    ("i", "CAST(CAST('NaN' AS numeric) AS integer)", "0A000", "cannot convert NaN to integer"),
    (
        "i",
        "CAST(CAST('Infinity' AS numeric) AS integer)",
        "0A000",
        "cannot convert infinity to integer",
    ),
    (
        "t",
        "CAST(CAST('infinity' AS interval) AS time)",
        "22008",
        "cannot convert infinite interval to time",
    ),
    ("ts", "CAST(DATE '5874897-01-01' AS timestamp)", "22008", "date out of range for timestamp"),
    ("i", "CAST('\"a\"'::jsonb AS integer)", "22023", "cannot cast jsonb string to type integer"),
    (
        "ints",
        "string_to_array(CAST('1,x' AS text), ',')::integer[]",
        "22P02",
        "invalid input syntax for type integer: \"x\"",
    ),
    (
        "ints",
        "string_to_array(CAST('1,,2' AS text), ',')::integer[]",
        "22P02",
        "invalid input syntax for type integer: \"\"",
    ),
    (
        "i",
        "CAST('abc' AS text)::integer",
        "22P02",
        "invalid input syntax for type integer: \"abc\"",
    ),
    (
        "i",
        "'99999999999'::text::integer",
        "22003",
        "value \"99999999999\" is out of range for type integer",
    ),
    (
        "j",
        "CAST(CAST('\"\\u0000\"' AS text) AS jsonb)",
        "22P05",
        "unsupported Unicode escape sequence",
    ),
    ("iv", "INTERVAL '178956970 years 12 months'", "22008", "interval out of range"),
    ("i", "1 / 0", "22012", "division by zero"),
    ("n", "1.0 / 0", "22012", "division by zero"),
    ("i", "5 % 0", "22012", "division by zero"),
    ("i", "2147483647 + 1", "22003", "integer out of range"),
    ("b", "9223372036854775807 * 2", "22003", "bigint out of range"),
    ("i", "-((-2147483648)::int)", "22003", "integer out of range"),
    ("i", "abs((-2147483648)::int)", "22003", "integer out of range"),
    ("f", "sqrt((-1)::float8)", "2201F", "cannot take square root of a negative number"),
    ("s", "substring('abc' from 1 for -1)", "22011", "negative substring length not allowed"),
    (
        "n",
        "pg_catalog.extract('Hours', DATE '2020-01-01')",
        "0A000",
        "unit \"hours\" not supported for type date",
    ),
    (
        "f",
        "CAST(CAST(' 1e400 ' AS text) AS double precision)",
        "22003",
        "\"1e400\" is out of range for type double precision",
    ),
    (
        "n",
        "pg_catalog.extract('hour', DATE '2020-01-01')",
        "0A000",
        "unit \"hour\" not supported for type date",
    ),
    (
        "ints",
        "ARRAY[ARRAY[1], ARRAY[1, 2]]",
        "2202E",
        "multidimensional arrays must have array expressions with matching dimensions",
    ),
    (
        "ints",
        "ARRAY['{{{{{{1}}}}}}'::int[]]",
        "54000",
        "number of array dimensions (7) exceeds the maximum allowed (6)",
    ),
];

#[test]
fn a_constant_that_always_raises_answers_the_message_postgresql_reports() {
    let columns = || {
        Ctx::with_columns(
            [
                ("si", Type::Builtin(BuiltinType::Smallint)),
                ("i", Type::Builtin(BuiltinType::Integer)),
                ("b", Type::Builtin(BuiltinType::Bigint)),
                ("n", Type::Builtin(BuiltinType::Numeric(None))),
                ("f", Type::Builtin(BuiltinType::DoublePrecision)),
                ("s", Type::Builtin(BuiltinType::Text)),
                ("t", Type::Builtin(BuiltinType::Time(None))),
                ("ts", Type::Builtin(BuiltinType::Timestamp(None))),
                ("j", Type::Builtin(BuiltinType::Jsonb)),
                ("iv", Type::Builtin(BuiltinType::Interval(IntervalTypmod::UNMODIFIED))),
                ("ints", Type::Builtin(BuiltinType::IntegerArray)),
            ]
            .into_iter()
            .map(|(name, ty)| (name.into(), column(ty, true)))
            .collect(),
        )
        .with_callee("string_to_array", string_to_array_callee())
        .with_callee("abs", builtin_callee(Builtin::Abs, INTEGER))
        .with_callee(
            "sqrt",
            builtin_callee(Builtin::Sqrt, Type::Builtin(BuiltinType::DoublePrecision)),
        )
        .with_callee(
            "extract",
            builtin_callee(Builtin::Extract, Type::Builtin(BuiltinType::Numeric(None))),
        )
        .with_callee(
            "substring",
            builtin_callee(Builtin::Substring, Type::Builtin(BuiltinType::Text)),
        )
    };
    let misread = RAISING_CONSTANTS
        .iter()
        .flat_map(|&(column, constant, sqlstate, message)| {
            [constant.to_string(), format!("{column} = {constant}")].map(|sql| {
                let evaluation = read(columns(), &sql);
                let answered = evaluation.raises().sqlstate().map(|sqlstate| sqlstate.to_string());
                (answered.as_deref() != Some(sqlstate)
                    || evaluation.raises_message() != Some(message))
                .then(|| format!("{sql}: {answered:?} {:?}", evaluation.raises_message()))
            })
        })
        .flatten()
        .collect::<Vec<_>>();
    assert!(misread.is_empty(), "{misread:#?}");
    // One SQLSTATE under two messages, an error of an unlisted value, no error
    // at all, and a unit PostgreSQL cuts to 63 bytes.
    for sql in [
        "CASE WHEN i = 1 THEN CAST(40000 AS smallint) = 1 ELSE 2147483647 + 1 = 1 END",
        "CAST(i AS smallint) = 1",
        "i = 1",
        "pg_catalog.extract('microseconds of every hour, minute and second there is in the day', DATE '2020-01-01')",
    ] {
        assert_eq!(read(columns(), sql).raises_message(), None, "{sql}");
    }
    let refused = read(columns(), "i = 'abc'");
    assert_eq!(refused.raises_message(), refused.parse_refusal_message());
}

/// An engine that takes a row after `ANY` reads its untyped side as the type
/// of the other, where PostgreSQL refuses the row.
#[test]
fn a_row_after_any_types_the_untyped_side() {
    let context =
        || Ctx::with_columns(vec![("n".into(), column(Type::Builtin(BuiltinType::Bigint), false))]);
    for (sql, outcomes) in [
        ("'1' = ANY((1, 2))", Outcomes::TRUE),
        ("'3' = ANY((1, 2))", Outcomes::FALSE),
        ("n = ANY(('1', '2'))", Outcomes::TRUE.union(Outcomes::FALSE)),
    ] {
        let evaluation = read(context(), sql);
        assert_eq!((evaluation.outcomes(), evaluation.raises()), (outcomes, Raises::Any), "{sql}");
    }
}

/// PostgreSQL 18.7 refuses `ANY` and `ALL` over a typed operand of another
/// type than an array, and reads an untyped one as an array.
#[test]
fn any_and_all_take_an_array_on_their_right() {
    let context = || {
        Ctx::with_columns(vec![
            ("n".into(), column(Type::Builtin(BuiltinType::Bigint), true)),
            ("s".into(), column(Type::Builtin(BuiltinType::Text), true)),
        ])
    };
    for (sql, refusal) in [
        ("n = ANY(CAST(1 AS integer))", Some(Raises::Only(pg::WRONG_OBJECT_TYPE))),
        ("n = ANY(CAST(NULL AS integer))", Some(Raises::Only(pg::WRONG_OBJECT_TYPE))),
        ("n = ALL(n)", Some(Raises::Only(pg::WRONG_OBJECT_TYPE))),
        ("n = SOME(1)", Some(Raises::Only(pg::WRONG_OBJECT_TYPE))),
        ("n > 0 OR s = ANY(s)", Some(Raises::Only(pg::WRONG_OBJECT_TYPE))),
        ("n = ANY('x')", Some(Raises::Only(pg::INVALID_TEXT_REPRESENTATION))),
        ("n = ANY(NULL)", None),
        ("n = ANY('{1,2}')", None),
        ("n = ANY(ARRAY[1])", None),
        ("n = ANY(NULL::bigint[])", None),
    ] {
        assert_eq!(read(context(), sql).parse_refusal(), refusal, "{sql}");
    }
    let refusal = read(kinds(None), "kind = ANY(kind)").parse_refusal();
    assert_eq!(refusal, Some(Raises::Only(pg::WRONG_OBJECT_TYPE)));
    let expression = Parser::new(&GenericDialect {})
        .try_with_sql("n = ANY(n)")
        .expect("parses")
        .parse_expr()
        .expect("parses");
    let evaluation = evaluate(&expression, &GenericDialect {}, &mut context(), &Guarantees::new())
        .expect("the context resolves");
    assert_eq!(evaluation.parse_refusal(), None);
    assert!(evaluation.may_raise());
}

/// PostgreSQL 18.7 joins two enums, or two arrays of different elements,
/// into no common type, refusing the join with a failed coercion, and reads
/// an enum as a condition through a cast to `boolean` its owner may create.
#[test]
fn one_category_joins_only_through_a_conversion() {
    for sql in [
        "COALESCE(ARRAY[1], ARRAY[TRUE]) IS NULL",
        "CASE WHEN TRUE THEN ARRAY[1] ELSE ARRAY[TRUE] END IS NULL",
        "COALESCE(kind, mirror) IS NULL",
        "GREATEST(kind, mirror) IS NULL",
        "CASE WHEN TRUE THEN kind ELSE mirror END IS NULL",
        "ARRAY[kind, mirror] IS NULL",
    ] {
        let refusal = read(kinds(None), sql).parse_refusal();
        assert_eq!(refusal, Some(Raises::Only(pg::CANNOT_COERCE)), "{sql}");
    }
    for sql in ["CASE WHEN TRUE THEN kind ELSE kind END IS NULL", "kind AND TRUE"] {
        assert_eq!(read(kinds(None), sql).parse_refusal(), None, "{sql}");
    }
}

/// PostgreSQL 18.7 names an enum by the name `format_type` gives it.
#[test]
fn a_refusal_names_the_enums_the_context_names() {
    for (sql, message) in [
        ("kind = 'missing'", "invalid input value for enum resource_kind: \"missing\""),
        (
            "COALESCE(kind, mirror) IS NULL",
            "COALESCE could not convert type mirror_kind to resource_kind",
        ),
        (
            "CASE WHEN TRUE THEN kind ELSE mirror END IS NULL",
            "CASE/WHEN could not convert type resource_kind to mirror_kind",
        ),
        (
            "ARRAY[kind, kind, mirror] IS NULL",
            "ARRAY could not convert type mirror_kind to resource_kind",
        ),
        (
            "ARRAY[kind, mirror, kind] IS NULL",
            "ARRAY could not convert type mirror_kind to resource_kind",
        ),
        (
            "COALESCE(ARRAY[1], ARRAY[TRUE]) IS NULL",
            "COALESCE could not convert type boolean[] to integer[]",
        ),
    ] {
        assert_eq!(read(kinds(None), sql).parse_refusal_message(), Some(message), "{sql}");
    }
    // A third type may change the type the first two would convert to.
    for (sql, sqlstate) in [
        ("ARRAY[kind, mirror, ARRAY[1]] IS NULL", pg::DATATYPE_MISMATCH),
        ("COALESCE(ARRAY[1], ARRAY[TRUE], ARRAY[1.5]) IS NULL", pg::CANNOT_COERCE),
    ] {
        let evaluation = read(kinds(None), sql);
        assert_eq!(evaluation.parse_refusal(), Some(Raises::Only(sqlstate)), "{sql}");
        assert_eq!(evaluation.parse_refusal_message(), None, "{sql}");
    }
}

/// A catalog function the context declares to raise wherever it runs, such
/// as `current_setting(text, boolean)`, which the planner may inline when
/// `inlinable`.
fn setting_callee(inlinable: bool) -> Callee<String> {
    Callee::new(
        None,
        NullInput::Strict,
        NullResult::AnyInput,
        Volatility::Stable,
        CalleeKind::Normal,
        Type::Builtin(BuiltinType::Text),
        false,
        true,
        inlinable,
        0,
    )
}

#[test]
fn the_planner_folds_the_arguments_of_a_call_it_does_not_evaluate() {
    // PostgreSQL leaves a stable call for run time, so a deciding constant
    // drops it unrun, but it folds the call's arguments first.
    let settings = || context().with_callee("current_setting", setting_callee(false));
    for (sql, decided) in [
        ("x = current_setting('app.user_id', true) OR true", Outcomes::TRUE),
        ("x = current_setting('app.user_id', true) AND false", Outcomes::FALSE),
        ("current_setting(x) = 'a' OR true", Outcomes::TRUE),
    ] {
        let evaluation = read(settings(), sql);
        assert_eq!((evaluation.outcomes(), evaluation.may_raise()), (decided, false), "{sql}");
    }
    assert!(read(settings(), "x = current_setting((1 / 0)::text) OR true").may_raise());
    // The planner folds the body of a `LANGUAGE sql` function it inlines,
    // and a callee the context does not know may be one.
    let inlined = context().with_callee("current_setting", setting_callee(true));
    assert!(read(inlined, "x = current_setting('app.user_id', true) OR true").may_raise());
    assert!(read(context(), "x = current_setting('app.user_id', true) OR true").may_raise());
}

/// A non-raising text that is `value`.
fn text_constant(value: &str) -> Evaluation<String> {
    Evaluation::new(
        Type::Builtin(BuiltinType::Text),
        false,
        Raises::Never,
        Values::Listed([PgValue::Text(value.into())].into()),
    )
}

#[test]
fn a_node_the_context_answers_decides_a_chain_only_when_planned_as_a_constant() {
    // An inlined helper's argument stands where its parameter was, and the
    // planner folds it only when the argument is immutable, so a stable one
    // leaves the left operand to run first.
    let sql = "current_setting('app.missing') = 'a' AND CAST($1 AS TEXT) = 'bob'";
    let answering = |planning: Option<Planning>| {
        let mut context = context().with_callee("current_setting", setting_callee(false));
        context.answers = vec![("CAST($1 AS TEXT)".into(), text_constant("alice"))];
        context.plannings =
            planning.map(|stated| ("CAST($1 AS TEXT)".into(), stated)).into_iter().collect();
        context
    };
    for (planning, raises) in [
        (None, true),
        (Some(Planning::RunTime), true),
        (Some(Planning::MaybeConstant), true),
        (Some(Planning::Constant), false),
    ] {
        let evaluation = read(answering(planning), sql);
        assert_eq!((evaluation.outcomes(), evaluation.may_raise()), (Outcomes::FALSE, raises));
    }
}

#[test]
fn a_positional_parameter_decides_a_chain_only_when_planned_as_a_constant() {
    let sql = "current_setting('app.missing') = 'a' AND $1 = 'bob'";
    let parameters = |planning: Option<Planning>| {
        let mut context = context().with_callee("current_setting", setting_callee(false));
        context.columns.push(("$1".into(), text_constant("alice")));
        context.plannings = planning.map(|stated| ("$1".into(), stated)).into_iter().collect();
        context
    };
    for (planning, raises) in
        [(None, true), (Some(Planning::MaybeConstant), true), (Some(Planning::Constant), false)]
    {
        let evaluation = read(parameters(planning), sql);
        assert_eq!((evaluation.outcomes(), evaluation.may_raise()), (Outcomes::FALSE, raises));
    }
}

#[test]
fn an_answered_node_before_a_deciding_constant_keeps_its_raise() {
    // The answer hides which of the node's parts the planner folds, so a
    // node that may raise may raise as the planner folds the chain.
    let mut answering = context();
    answering.answers =
        vec![("CAST($1 AS TEXT)".into(), text_constant("alice").with_raises(Raises::Any))];
    let evaluation = read(answering, "CAST($1 AS TEXT) = 'a' OR true");
    assert_eq!((evaluation.outcomes(), evaluation.may_raise()), (Outcomes::TRUE, true));
    let mut quiet = context();
    quiet.answers = vec![("CAST($1 AS TEXT)".into(), text_constant("alice"))];
    let evaluation = read(quiet, "CAST($1 AS TEXT) = 'a' OR true");
    assert_eq!((evaluation.outcomes(), evaluation.may_raise()), (Outcomes::TRUE, false));
}

#[test]
fn an_answered_node_planned_at_run_time_never_folds_to_null() {
    // A strict operator over an operand that always raises and one the
    // planner leaves to run time runs the raising one.
    let answering = |planning: Planning| {
        let mut context = context();
        context.answers =
            vec![("CAST($1 AS INT)".into(), column(Type::Builtin(BuiltinType::Integer), true))];
        context.plannings = vec![("CAST($1 AS INT)".into(), planning)];
        context
    };
    let sql = "id / 0 > CAST($1 AS INT)";
    assert!(read(answering(Planning::RunTime), sql).always_raises());
    let folded = read(answering(Planning::MaybeConstant), sql);
    assert!(folded.may_be_null() && !folded.always_raises());
}

/// An enum type `name` declaring `project`, `note` and `folder` in that
/// order.
fn kind_type(name: &str) -> Type<String> {
    Type::Catalog(name.into())
}

/// A context typing `resource_kind` and `mirror_kind`, two enums declaring
/// the same labels, with a non-null `kind` of `resource_kind` holding
/// `labels`, every label when `labels` is `None`, and a non-null `mirror`
/// of `mirror_kind`.
fn kinds(labels: Option<&[&str]>) -> Ctx {
    let kind = match labels {
        Some(labels) => {
            let labels = labels.iter().map(|label| PgValue::Text((*label).into())).collect();
            Evaluation::new(
                kind_type("resource_kind"),
                false,
                Raises::Never,
                Values::Listed(labels),
            )
        }
        None => column(kind_type("resource_kind"), false),
    };
    let mut context = Ctx::with_columns(vec![
        ("kind".into(), kind),
        ("mirror".into(), column(kind_type("mirror_kind"), false)),
    ]);
    context.types = vec![
        ("resource_kind".into(), kind_type("resource_kind")),
        ("mirror_kind".into(), kind_type("mirror_kind")),
    ];
    context.enums = ["resource_kind", "mirror_kind"]
        .into_iter()
        .map(|name| (name.into(), ["project", "note", "folder"].map(String::from).to_vec()))
        .collect();
    context
}

#[test]
fn an_enum_column_narrowed_to_one_label_decides_an_equality() {
    let note = || kinds(Some(&["note"]));
    let other = read(note(), "kind = 'project'");
    assert_eq!((other.outcomes(), other.may_raise()), (Outcomes::FALSE, false));
    let same = read(note(), "kind = 'note'");
    assert_eq!((same.outcomes(), same.may_raise()), (Outcomes::TRUE, false));
    let unnarrowed = read(kinds(None), "kind = 'project'");
    assert_eq!(unnarrowed.outcomes(), Outcomes { null: false, ..Outcomes::ANY });
    assert!(!unnarrowed.may_raise());
}

#[test]
fn an_exclusion_decides_every_spelling_of_its_text_value() {
    let spellings = ["'v'", "'v'::text", "CAST('v' AS text)", "'v'::varchar"];
    let exclusions = spellings
        .iter()
        .flat_map(|value| {
            [
                format!("x <> {value}"),
                format!("{value} <> x"),
                format!("NOT (x = {value})"),
                format!("x NOT IN ({value})"),
                format!("x <> ALL (ARRAY[{value}])"),
            ]
        })
        .collect::<Vec<_>>();
    let equalities = spellings.map(|value| format!("x = {value}"));
    let mut cases = Vec::new();
    for assumed in &exclusions {
        cases.extend(exclusions.iter().map(|read| (assumed, read, Outcomes::TRUE)));
        cases.extend(equalities.iter().map(|read| (assumed, read, Outcomes::FALSE)));
    }
    for assumed in &equalities {
        cases.extend(exclusions.iter().map(|read| (assumed, read, Outcomes::FALSE)));
    }
    let misread = cases
        .into_iter()
        .filter(|(assumed, read, decided)| {
            let guarantees = restrict(context(), assumed, Outcomes::TRUE);
            outcomes_under(context(), read, &guarantees) != *decided
        })
        .map(|(assumed, read, _)| format!("{assumed} then {read}"))
        .collect::<Vec<_>>();
    assert_eq!(misread, Vec::<String>::new());
}

#[test]
fn an_enum_check_narrows_the_column_to_its_labels() {
    for check in ["kind = 'project'", "kind IN ('project', 'folder')", "kind <> 'note'"] {
        let guarantees = restrict(kinds(None), check, Outcomes::NOT_FALSE);
        let note = outcomes_under(kinds(None), "kind = 'note'", &guarantees);
        assert_eq!(note, Outcomes::FALSE, "{check}");
    }
}

#[test]
fn an_enum_ordering_check_narrows_the_column_by_declaration() {
    // `project` sorts after `note` as text and before it as a label.
    for (check, filter, decided) in [
        ("kind < 'folder'", "kind >= 'folder'", Outcomes::FALSE),
        ("kind < 'folder'::resource_kind", "kind >= 'folder'::resource_kind", Outcomes::FALSE),
        ("kind <= 'note'", "kind >= 'folder'", Outcomes::FALSE),
        ("kind > 'note'", "kind = 'folder'", Outcomes::TRUE),
        ("kind >= 'note'", "kind = 'project'", Outcomes::FALSE),
        ("'note' > kind", "kind = 'project'", Outcomes::TRUE),
        ("NOT kind >= 'note'", "kind = 'project'", Outcomes::TRUE),
        (
            "kind < ALL (ARRAY['note', 'folder']::resource_kind[])",
            "kind = 'project'",
            Outcomes::TRUE,
        ),
        (
            "kind > ANY (ARRAY['note', 'folder']::resource_kind[])",
            "kind = 'project'",
            Outcomes::FALSE,
        ),
    ] {
        let guarantees = restrict(kinds(None), check, Outcomes::TRUE);
        assert_eq!(outcomes_under(kinds(None), filter, &guarantees), decided, "{check}");
    }
    let contradiction =
        restrict(kinds(None), "kind < 'folder' AND kind >= 'folder'", Outcomes::TRUE);
    assert!(contradiction.is_impossible());
}

#[test]
fn an_enum_cast_reads_a_declared_label_and_raises_on_any_other() {
    let note = read(kinds(None), "'note'::resource_kind");
    assert_eq!(note.constant(), Some(&PgValue::Text("note".into())));
    assert_eq!(note.ty(), Some(&kind_type("resource_kind")));
    assert!(read(kinds(None), "'bogus'::resource_kind").always_raises());
    assert!(read(kinds(None), "kind = 'bogus'").always_raises());
    let printed = read(kinds(Some(&["folder"])), "kind::text");
    assert_eq!(printed.constant(), Some(&PgValue::Text("folder".into())));
    assert!(read(kinds(None), "'note'::resource_kind::mirror_kind").always_raises());
    assert!(read(kinds(None), "1::resource_kind").always_raises());
}

#[test]
fn enum_labels_order_by_declaration() {
    // `project` sorts after `folder` as text and before it as a label.
    let project = || kinds(Some(&["project"]));
    assert_eq!(read(project(), "kind < 'folder'").outcomes(), Outcomes::TRUE);
    assert_eq!(read(project(), "kind > 'note'").outcomes(), Outcomes::FALSE);
    let narrowed = read(kinds(Some(&["note", "folder"])), "kind >= 'note'");
    assert_eq!(narrowed.outcomes(), Outcomes::TRUE);
}

#[test]
fn enum_arrays_order_by_declaration() {
    let project = || kinds(Some(&["project"]));
    for (sql, decided) in [
        ("ARRAY[kind] < ARRAY['folder'::resource_kind]", Outcomes::TRUE),
        ("ARRAY[kind] > ARRAY['folder'::resource_kind]", Outcomes::FALSE),
        ("ARRAY['project'::resource_kind] <= ARRAY['folder'::resource_kind]", Outcomes::TRUE),
        ("ARRAY[kind, 'folder'] < ARRAY['folder'::resource_kind, kind]", Outcomes::TRUE),
        // A `NULL` element sorts after every label.
        ("ARRAY[NULL, kind] > ARRAY['folder'::resource_kind]", Outcomes::TRUE),
        // A shorter array sorts first once its elements match.
        ("ARRAY[kind] < ARRAY[kind, 'project']", Outcomes::TRUE),
    ] {
        let evaluation = read(project(), sql);
        assert_eq!((evaluation.outcomes(), evaluation.may_raise()), (decided, false), "{sql}");
    }
}

#[test]
fn enum_extremum_orders_by_declaration() {
    let folder = PgValue::Text("folder".into());
    let project = PgValue::Text("project".into());
    for (sql, extremum) in [
        ("GREATEST('project'::resource_kind, 'folder')", folder.clone()),
        ("LEAST('project'::resource_kind, 'folder')", project.clone()),
        (
            "GREATEST(ARRAY['project'::resource_kind], ARRAY['folder'::resource_kind])",
            PgValue::Array(PgArray::new(vec![Some(folder)])),
        ),
        (
            "LEAST(ARRAY['project'::resource_kind], ARRAY['folder'::resource_kind])",
            PgValue::Array(PgArray::new(vec![Some(project)])),
        ),
    ] {
        let evaluation = read(kinds(None), sql);
        assert_eq!(evaluation.constant(), Some(&extremum), "{sql}");
    }
}

#[test]
fn a_text_array_extremum_folds_only_under_byte_order() {
    let context = || Ctx::with_columns(Vec::new()).with_collation("C", TextRules::C);
    // The default collation may sort `B` after `a`, as `en_US` does.
    let collated = read(context(), "GREATEST(ARRAY['a'], ARRAY['B'])");
    assert_eq!(collated.constant(), None);
    let bytes = read(context(), "GREATEST(ARRAY['a' COLLATE \"C\"], ARRAY['B' COLLATE \"C\"])");
    let a = PgValue::Array(PgArray::new(vec![Some(PgValue::Text("a".into()))]));
    assert_eq!(bytes.constant(), Some(&a));
}

#[test]
fn a_jsonb_extremum_never_folds() {
    // PostgreSQL 18.7 answers `1`, as `jsonb` orders a number after a string.
    let evaluation = read(context(), r#"GREATEST(CAST('"z"' AS JSONB), CAST('1' AS JSONB))"#);
    assert_eq!(evaluation.constant(), None);
}

#[test]
fn an_enum_compares_with_no_other_type() {
    // PostgreSQL has no operator between two enums or an enum and text, and
    // no implicit cast to reach one.
    assert!(read(kinds(None), "kind = mirror").always_raises());
    assert!(read(kinds(None), "kind = 'note'::text").always_raises());
    assert!(read(kinds(None), "kind = 'note'::resource_kind").outcomes().truth);
}

#[test]
fn an_enum_cast_raises_only_on_text_that_may_hold_no_label() {
    let mut context = kinds(None);
    context.columns.push(("name".into(), column(Type::Builtin(BuiltinType::Text), false)));
    let label = read(context, "name::resource_kind");
    assert!(label.may_raise() && !label.always_raises());
    // Any type the evaluator does not model may declare a cast with an enum.
    let unmodelled = read(kinds(None), "kind::unmodelled_type");
    assert!(!unmodelled.always_raises());
    assert_eq!(unmodelled.constant(), None);
}

#[test]
fn an_enum_too_large_to_list_stays_undecided() {
    let wide = Type::Catalog("wide_kind".to_string());
    let wide_context = || {
        let mut context = Ctx::with_columns(vec![("kind".into(), column(wide.clone(), false))]);
        context.types = vec![("wide_kind".into(), wide.clone())];
        context.enums =
            vec![("wide_kind".into(), (0..65).map(|label| format!("label_{label}")).collect())];
        context
    };
    let equality = read(wide_context(), "kind = 'label_0'");
    assert_eq!(equality.outcomes(), Outcomes { null: false, ..Outcomes::ANY });
    assert!(!read(wide_context(), "kind::wide_kind").may_raise());
}

/// A context with two non-null `uuid` columns, `id` and `other_id`, a
/// non-null `jsonb` `doc`, a nullable `boolean` `flag`, a non-null
/// `geometry` `shape`, and non-null `bpchar`, `bit`, `timestamptz` and
/// `interval` columns named after their types.
fn identified() -> Ctx {
    Ctx::with_columns(vec![
        ("id".into(), column(Type::Builtin(BuiltinType::Uuid), false)),
        ("other_id".into(), column(Type::Builtin(BuiltinType::Uuid), false)),
        ("doc".into(), column(Type::Builtin(BuiltinType::Jsonb), false)),
        ("flag".into(), column(Type::Builtin(BuiltinType::Boolean), true)),
        ("shape".into(), column(Type::Catalog("geometry".into()), false)),
        ("pad".into(), column(Type::Builtin(BuiltinType::Bpchar(None)), false)),
        ("bits".into(), column(Type::Builtin(BuiltinType::Bit(None)), false)),
        ("moment".into(), column(Type::Builtin(BuiltinType::TimestampTz(None)), false)),
        (
            "span".into(),
            column(Type::Builtin(BuiltinType::Interval(IntervalTypmod::UNMODIFIED)), false),
        ),
    ])
}

#[test]
fn one_builtin_type_resolves_alike_however_spelled() {
    let resolve = |spelling| {
        let parsed = sqlparser::parser::Parser::new(&PostgreSqlDialect {})
            .try_with_sql(spelling)
            .unwrap()
            .parse_data_type()
            .unwrap();
        sqlparser_expr_eval::builtin_type(&parsed)
    };
    assert_eq!(resolve("uuid"), Some(BuiltinType::Uuid));
    assert_eq!(resolve("pg_catalog.UUID"), resolve("uuid"));
    assert_ne!(resolve("jsonb"), resolve("uuid"));
}

#[test]
fn an_unmodelled_type_keeps_its_identity_where_values_meet() {
    for sql in ["COALESCE(id, other_id)", "CASE WHEN flag THEN id ELSE other_id END"] {
        let met = read(identified(), sql);
        assert_eq!(met.ty(), Some(&Type::Builtin(BuiltinType::Uuid)), "{sql}");
        assert!(!met.may_raise(), "{sql}");
    }
    // PostgreSQL matches no `uuid` with a `jsonb`.
    for sql in ["COALESCE(id, doc)", "CASE WHEN flag THEN id ELSE doc END"] {
        let met = read(identified(), sql);
        assert_eq!(met.ty(), None, "{sql}");
        assert!(met.may_raise(), "{sql}");
    }
    assert_eq!(
        read(identified(), "'10.0.0.1'::INET").ty(),
        Some(&Type::Builtin(BuiltinType::Inet))
    );
}

#[test]
fn a_cast_of_an_unmodelled_value_to_its_own_type_never_raises() {
    for sql in [
        "id::uuid",
        "id::pg_catalog.UUID",
        "CAST(shape AS geometry)",
        "pad::bpchar",
        "moment::timestamptz(3)",
        "span::interval",
    ] {
        assert!(!read(identified(), sql).may_raise(), "{sql}");
    }
    // Another type, or a length the type may refuse, may raise.
    for sql in [
        "doc::uuid",
        "id::jsonb",
        "shape::geometry(Point, 4326)",
        "pad::char(0)",
        "bits::bit(0)",
        "bits::varbit(0)",
        "span::interval(0)",
    ] {
        assert!(read(identified(), sql).may_raise(), "{sql}");
    }
}

#[test]
fn an_operator_over_a_constant_raising_operand_always_raises() {
    for sql in ["1 / 0 > n", "n < 1 / 0", "(1 / 0) + n > 0", "NULL::int > 1 / 0", "n * 0 + 1 / 0"] {
        assert!(read(integers(), sql).always_raises(), "{sql}");
    }
}

#[test]
fn an_operator_over_a_raising_operand_beside_a_column_always_raises() {
    for sql in [
        "x / 0 > n",
        "n <> x / 0",
        "x / 0 + n",
        "x / 0 + n + 1",
        "x / 0 > n + 1",
        "x / 0 > -n",
        "x / 0 || CAST(n AS text)",
        "CAST(n AS text) || x / 0",
    ] {
        assert!(read(integers(), sql).always_raises(), "{sql}");
    }
}

#[test]
fn an_operator_beside_a_null_constant_folds_to_null() {
    for sql in [
        "x / 0 > NULL::int",
        "NULL::int > x / 0",
        "x / 0 + NULL::int",
        "x / 0 || NULL::text",
        "(x / 0 + NULL) > x / 0",
        "x / 0 > CASE WHEN true THEN NULL ELSE n END",
    ] {
        let evaluation = read(integers(), sql);
        assert!(evaluation.may_be_null(), "{sql}");
        assert!(!evaluation.always_raises(), "{sql}");
    }
}

#[test]
fn an_operator_beside_a_parameter_planned_as_a_constant_folds_to_null() {
    let parameters = || {
        let mut context = integers();
        context.plannings = vec![("n".into(), Planning::MaybeConstant)];
        context
    };
    for sql in ["x / 0 > n", "x / 0 + n * 2"] {
        let evaluation = read(parameters(), sql);
        assert!(evaluation.may_be_null(), "{sql}");
        assert!(!evaluation.always_raises(), "{sql}");
    }
    assert!(read(parameters(), "1 / 0 > n").always_raises());
}

/// `VALUE IS NOT NULL`, which refuses `NULL`.
fn refuse_null(converted: Evaluation<String>) -> Evaluation<String> {
    let raises =
        converted.raises() | Raises::Only(pg::CHECK_VIOLATION).when(converted.may_be_null());
    converted.with_null(false).with_raises(raises)
}

/// `VALUE > 0`, which refuses any value but `NULL` or a known positive one.
fn refuse_non_positive(converted: Evaluation<String>) -> Evaluation<String> {
    let positive = matches!(converted.constant(), Some(PgValue::Integer(value)) if *value > 0);
    if positive || converted.is_always_null() {
        converted
    } else {
        converted.with_raises(Raises::Any)
    }
}

/// [`integers`] with the integer domains `present` checking
/// `VALUE IS NOT NULL`, `positive` checking `VALUE > 0`, `vacuous` checking
/// `true` and `loose` checking nothing.
fn domains() -> Ctx {
    let mut context = integers();
    context.types = ["present", "positive", "vacuous", "loose"]
        .into_iter()
        .map(|name| (name.into(), Type::Catalog(name.into())))
        .collect();
    context.domains = ["present", "positive", "vacuous", "loose"]
        .into_iter()
        .map(|name| (name.into(), INTEGER))
        .collect();
    context.checks = vec![
        ("present".into(), refuse_null),
        ("positive".into(), refuse_non_positive),
        ("vacuous".into(), |converted| converted),
    ];
    context
}

#[test]
fn a_cast_to_a_domain_raises_where_its_checks_refuse_the_value() {
    assert!(read(domains(), "NULL::present").always_raises());
    assert!(read(domains(), "n::present").may_raise());
    assert!(!read(domains(), "x::present").may_raise());
    let null = read(domains(), "NULL::positive");
    assert!(null.is_always_null() && !null.may_raise());
    assert!(!read(domains(), "5::positive").may_raise());
    assert!(read(domains(), "0::positive").may_raise());
    assert!(read(domains(), "positive '0'").may_raise());
    assert!(!read(domains(), "positive '5'").may_raise());
    assert!(read(domains(), "ARRAY[NULL]::present[]").may_raise());
    assert!(read(domains(), "'x'::vacuous").always_raises());
}

#[test]
fn the_planner_leaves_a_checked_cast_for_run_time() {
    for sql in [
        "x / 0 > 0 OR 5::positive > 0",
        "x / 0 > 0 OR 5::vacuous > 0",
        "x / 0 > 0 OR vacuous '5' > 0",
        "x / 0 > 0 OR ARRAY[5]::vacuous[] IS NOT NULL",
        "'x'::vacuous > 0 OR true",
        "vacuous 'x' > 0 OR true",
        "(1 / 0)::vacuous > 0 OR true",
    ] {
        assert!(read(domains(), sql).may_raise(), "{sql}");
    }
    for sql in [
        "x / 0 > 0 OR 5::loose > 0",
        "x / 0 > 0 OR '{5}'::vacuous[] IS NOT NULL",
        "NULL::present IS NULL OR true",
        "x::vacuous > 0 OR true",
        "(x / 0)::vacuous > 0 OR true",
        "vacuous '5' > 0 OR true",
    ] {
        assert!(!read(domains(), sql).may_raise(), "{sql}");
    }
    let beside_null = read(domains(), "NULL::present = NULL::int");
    assert!(beside_null.may_be_null() && !beside_null.always_raises());
}

#[test]
fn an_operator_beside_an_operand_without_outcome_has_none() {
    let mut context = integers();
    context.columns.push(("none".into(), Evaluation::impossible(INTEGER)));
    assert!(read(context, "1 / 0 + none").is_impossible());
}

/// A callee that reads as unknown values of its declared type.
fn declared_callee(returns: Type<String>) -> Callee<String> {
    Callee::new(
        None,
        NullInput::Strict,
        NullResult::OnlyOnNullInput,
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
fn trim_syntax_reaches_the_btrim_fold() {
    // Each answer is PostgreSQL 18.7's.
    for sql in [
        "btrim('xxaxx', 'x')",
        "TRIM(BOTH 'x' FROM 'xxaxx')",
        "TRIM('x' FROM 'xxaxx')",
        "TRIM('xxaxx', 'x')",
    ] {
        let btrim = builtin_callee(Builtin::Btrim, Type::Builtin(BuiltinType::Text));
        assert_eq!(
            read(context().with_callee("btrim", btrim), sql)
                .constant()
                .map(ToString::to_string)
                .as_deref(),
            Some("a"),
            "{sql}",
        );
    }
}

#[test]
fn the_extract_call_form_parses_as_an_ordinary_function() {
    for sql in
        ["pg_catalog.extract('year', DATE '2026-12-06')", "\"extract\"('year', DATE '2026-12-06')"]
    {
        assert!(matches!(parse(sql), Expr::Function(_)), "{sql}");
    }
}

#[test]
fn pg_catalog_ceil_and_floor_parse_as_function_calls() {
    for sql in ["pg_catalog.ceil(2.1)", "pg_catalog.ceiling(2.1)", "pg_catalog.floor(-2.1)"] {
        assert!(matches!(parse(sql), Expr::Function(_)), "{sql}");
    }
}

/// `ceil` and `ceiling` as `pg_proc` declares them, folding to numeric.
fn ceil_callee() -> Callee<String> {
    builtin_callee(Builtin::Ceil, Type::Builtin(BuiltinType::Numeric(None)))
}

/// `floor` as `pg_proc` declares it, folding to numeric.
fn floor_callee() -> Callee<String> {
    builtin_callee(Builtin::Floor, Type::Builtin(BuiltinType::Numeric(None)))
}

/// The nullable numeric `value`, with `ceil` and `ceiling` folded as
/// `Builtin::Ceil`.
fn ceiled() -> Ctx {
    Ctx::with_columns(vec![(
        "value".into(),
        column(Type::Builtin(BuiltinType::Numeric(None)), true),
    )])
    .with_callee("ceil", ceil_callee())
    .with_callee("ceiling", ceil_callee())
}

/// The nullable numeric `value`, with `floor` folded as `Builtin::Floor`.
fn floored() -> Ctx {
    Ctx::with_columns(vec![(
        "value".into(),
        column(Type::Builtin(BuiltinType::Numeric(None)), true),
    )])
    .with_callee("floor", floor_callee())
}

#[test]
fn extract_source_literals_read_as_constants() {
    for (sql, expected) in [
        ("DATE '2026-12-06'", "Date"),
        ("DATE 'infinity'", "Date"),
        ("TIMESTAMP '2026-12-06 13:45:30.5'", "Timestamp"),
        ("TIME '13:45:30'", "Time"),
        ("TIMETZ '13:45:30+02'", "TimeTz"),
        ("TIMESTAMPTZ '2026-12-06 13:45:30+00'", "TimestampTz"),
        ("INTERVAL '1 day 2 hours'", "Interval"),
    ] {
        let evaluation = read(context(), sql);
        let variant = evaluation.constant().map(|value| {
            match value {
                PgValue::Date(_) => "Date",
                PgValue::Timestamp(_) => "Timestamp",
                PgValue::Time(_) => "Time",
                PgValue::TimeTz(_) => "TimeTz",
                PgValue::TimestampTz(_) => "TimestampTz",
                PgValue::Interval(_) => "Interval",
                _ => "other",
            }
        });
        assert_eq!(variant, Some(expected), "{sql}");
    }
}

/// The context registering `extract` as `pg_proc` declares it, over a
/// `numeric` result.
fn extracting() -> Ctx {
    context().with_callee(
        "extract",
        builtin_callee(Builtin::Extract, Type::Builtin(BuiltinType::Numeric(None))),
    )
}

/// The text `pg_catalog.extract` folds to for `sql`, `"NULL"` when it is
/// always `NULL` and `"ERROR"` when it always raises, or `None` when no
/// constant answers.
fn folded_extract(sql: &str) -> Option<String> {
    let evaluation = read(extracting(), sql);
    if evaluation.is_always_null() {
        return Some("NULL".into());
    }
    if evaluation.always_raises() {
        return Some("ERROR".into());
    }
    evaluation.constant().map(ToString::to_string)
}

#[test]
fn an_unsupported_extract_unit_raises_the_sqlstate_postgresql_raises() {
    for (sql, sqlstate) in [
        ("pg_catalog.extract('hour', DATE '2026-12-06')", pg::FEATURE_NOT_SUPPORTED),
        ("pg_catalog.extract('dow', INTERVAL '1 day')", pg::FEATURE_NOT_SUPPORTED),
        ("pg_catalog.extract('foo', DATE '2026-12-06')", pg::INVALID_PARAMETER_VALUE),
    ] {
        assert_eq!(read(extracting(), sql).raises(), Raises::Only(sqlstate), "{sql}");
    }
}

#[test]
fn extract_of_constants_folds_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, expected) in [
        ("pg_catalog.extract('year', DATE '2026-12-06')", "2026"),
        ("pg_catalog.extract('dow', DATE '2026-12-06')", "0"),
        ("pg_catalog.extract('doy', DATE '2026-12-06')", "340"),
        ("pg_catalog.extract('epoch', DATE '2026-12-06')", "1796515200"),
        ("pg_catalog.extract('hour', DATE '2026-12-06')", "ERROR"),
        ("pg_catalog.extract('day', DATE 'infinity')", "NULL"),
        ("pg_catalog.extract('year', DATE 'infinity')", "Infinity"),
        ("pg_catalog.extract('hour', TIMESTAMP '2026-12-06 13:45:30.5')", "13"),
        ("pg_catalog.extract('second', TIMESTAMP '2026-12-06 13:45:30.5')", "30.500000"),
        ("pg_catalog.extract('epoch', TIMESTAMP '2026-12-06 13:45:30.5')", "1796564730.500000"),
        ("pg_catalog.extract('timezone', TIMESTAMP '2026-12-06 13:45:30')", "ERROR"),
        ("pg_catalog.extract('isoyear', TIMESTAMP '2006-01-01')", "2005"),
        ("pg_catalog.extract('week', TIMESTAMP '2026-12-06')", "49"),
        (
            "pg_catalog.extract('julian', TIMESTAMP '2026-12-06')",
            "2461381.0000000000000000000000000000",
        ),
        ("pg_catalog.extract('epoch', INTERVAL '1 day 2 hours')", "93600.000000"),
        ("pg_catalog.extract('hour', INTERVAL '1 day 26 hours')", "26"),
        ("pg_catalog.extract('day', INTERVAL '40 days')", "40"),
        ("pg_catalog.extract('month', INTERVAL '14 months')", "2"),
        ("pg_catalog.extract('dow', INTERVAL '1 day')", "ERROR"),
        ("pg_catalog.extract('minute', TIME '13:45:30')", "45"),
        ("pg_catalog.extract('timezone_hour', TIMETZ '13:45:30+02')", "2"),
        ("pg_catalog.extract('foo', DATE '2026-12-06')", "ERROR"),
        ("pg_catalog.extract('year', NULL::date)", "NULL"),
    ] {
        assert_eq!(folded_extract(sql).as_deref(), Some(expected), "{sql}");
    }
}

#[test]
fn trim_leading_and_trailing_reach_ltrim_and_rtrim() {
    // `Builtin::Btrim` trims both sides, so `ltrim` and `rtrim` are declared
    // without a builtin and only the declared type is asserted.
    for (sql, name) in
        [("TRIM(LEADING 'x' FROM 'xxaxx')", "ltrim"), ("TRIM(TRAILING 'x' FROM 'xxaxx')", "rtrim")]
    {
        let context =
            context().with_callee(name, declared_callee(Type::Builtin(BuiltinType::Text)));
        assert_eq!(read(context, sql).ty(), Some(&Type::Builtin(BuiltinType::Text)), "{sql}");
    }
}

#[test]
fn special_syntax_calls_reach_the_context() {
    // The declared types are `pg_proc`'s.
    assert_eq!(
        read(
            context()
                .with_callee("extract", declared_callee(Type::Builtin(BuiltinType::Numeric(None)))),
            "EXTRACT(YEAR FROM DATE '2026-12-06')",
        )
        .ty(),
        Some(&Type::Builtin(BuiltinType::Numeric(None))),
    );
    assert_eq!(
        read(
            context().with_callee("substring", declared_callee(Type::Builtin(BuiltinType::Text))),
            "SUBSTRING('abcdef' FOR 2)",
        )
        .ty(),
        Some(&Type::Builtin(BuiltinType::Text)),
    );
    assert_eq!(
        read(
            context().with_callee("position", declared_callee(Type::Builtin(BuiltinType::Integer))),
            "POSITION('-' IN 'SMP-0042')",
        )
        .ty(),
        Some(&Type::Builtin(BuiltinType::Integer)),
    );
    assert_eq!(
        read(
            context()
                .with_callee("ceil", declared_callee(Type::Builtin(BuiltinType::Numeric(None)))),
            "CEIL(2.1)",
        )
        .ty(),
        Some(&Type::Builtin(BuiltinType::Numeric(None))),
    );
}

#[test]
fn an_unresolved_special_syntax_call_reads_unknown_and_may_raise() {
    let evaluation = read(context(), "EXTRACT(YEAR FROM DATE '2026-12-06')");
    assert_eq!(evaluation.ty(), None);
    assert!(evaluation.may_raise());
}

#[test]
fn special_syntax_stays_unknown_under_the_generic_dialect() {
    for sql in [
        "TRIM(BOTH 'x' FROM 'xxaxx')",
        "EXTRACT(YEAR FROM DATE '2026-12-06')",
        "SUBSTRING('abcdef' FOR 2)",
        "POSITION('-' IN 'SMP-0042')",
        "CEIL(2.1)",
        "FLOOR(2.9)",
    ] {
        let mut context = context()
            .with_callee("btrim", builtin_callee(Builtin::Btrim, Type::Builtin(BuiltinType::Text)));
        let expression = Parser::new(&GenericDialect {})
            .try_with_sql(sql)
            .expect("parses")
            .parse_expr()
            .expect("parses");
        let evaluation =
            evaluate(&expression, &GenericDialect {}, &mut context, &Guarantees::new())
                .expect("the context resolves");
        assert_eq!(evaluation.ty(), None, "{sql}");
        assert!(evaluation.may_raise(), "{sql}");
    }
}

#[test]
fn an_oracle_character_counting_like_is_read_as_a_form_the_reading_does_not_model() {
    let parse_generic = |sql: &str| {
        Parser::new(&GenericDialect {})
            .try_with_sql(sql)
            .expect("parses")
            .parse_expr()
            .expect("parses")
    };
    let dialect = PostgreSqlDialect {};
    let reading = |sql: &str| {
        evaluate(&parse_generic(sql), &dialect, &mut context(), &Guarantees::new())
            .expect("the context resolves")
    };
    let guarantee = |sql: &str| {
        implied(&parse_generic(sql), Outcomes::TRUE, &dialect, &mut context(), &Guarantees::new())
            .expect("the context resolves")
            .reference(&"x".to_string())
            .cloned()
    };
    assert!(!reading("'abc' LIKE 'a%'").may_be_null());
    assert!(guarantee("x LIKE 'a'").is_some_and(|x| !x.may_be_null()));
    for kind in ["LIKEC", "LIKE2", "LIKE4"] {
        assert!(reading(&format!("'abc' {kind} 'a%'")).may_be_null(), "{kind}");
        assert_eq!(guarantee(&format!("x {kind} 'a'")), None, "{kind}");
    }
}

#[test]
fn extract_of_a_non_constant_source_may_raise() {
    let mut context = extracting();
    context.columns.push(("d".into(), column(Type::Builtin(BuiltinType::Date), true)));
    let evaluation = read(context, "pg_catalog.extract('year', d)");
    assert!(evaluation.may_raise());
    assert!(evaluation.may_be_null());
    assert!(evaluation.constant().is_none());
}

#[test]
fn extract_of_a_constant_timestamptz_stays_unknown_without_raising() {
    let evaluation =
        read(extracting(), "pg_catalog.extract('hour', TIMESTAMPTZ '2026-12-06 13:45:30+00')");
    assert!(evaluation.constant().is_none());
    assert!(!evaluation.may_raise());
    assert!(!evaluation.may_be_null());
}

#[test]
fn extract_of_an_unreadable_field_or_source_stays_unknown_and_may_raise() {
    // A non-constant field names any unit, and PostgreSQL has no `extract`
    // reading a source of another type, so either call may raise.
    for sql in [
        "pg_catalog.extract(x, DATE '2026-12-06')",
        "pg_catalog.extract('year', CAST('2026-12-06' AS TEXT))",
    ] {
        let evaluation = read(extracting(), sql);
        assert!(evaluation.may_raise(), "{sql}");
        assert!(evaluation.constant().is_none(), "{sql}");
    }
}

#[test]
fn extract_of_the_wrong_arity_never_folds() {
    let evaluation = read(extracting(), "pg_catalog.extract('year')");
    assert!(evaluation.constant().is_none());
    assert!(!evaluation.may_raise());
}

#[test]
fn extract_of_a_non_numeric_result_never_folds_to_a_value() {
    // `PgValue` holds no floating-point value, so a call declared to return
    // one stays unknown, and may raise.
    let float_result = context().with_callee(
        "extract",
        builtin_callee(Builtin::Extract, Type::Builtin(BuiltinType::DoublePrecision)),
    );
    let evaluation = read(float_result, "pg_catalog.extract('year', DATE '2026-12-06')");
    assert!(evaluation.may_raise());
    assert!(evaluation.constant().is_none());
}

/// The text `sql` folds to, `"NULL"` when it is always `NULL` and `"ERROR"`
/// when it always raises, or `None` when no constant answers.
fn folded(sql: &str) -> Option<String> {
    let evaluation = read(context(), sql);
    if evaluation.is_always_null() {
        return Some("NULL".into());
    }
    if evaluation.always_raises() {
        return Some("ERROR".into());
    }
    evaluation.constant().map(ToString::to_string)
}

#[test]
fn datetime_and_interval_arithmetic_of_constants_folds_as_postgresql_does() {
    for (sql, expected) in [
        ("TIMESTAMPTZ '2026-12-08 10:40:00+00' - TIMESTAMPTZ '2026-12-08 10:00:00+00'", "00:40:00"),
        (
            "TIMESTAMPTZ '2026-12-08 10:00:00+02' - TIMESTAMPTZ '2026-12-08 10:00:00+00'",
            "-02:00:00",
        ),
        ("TIMESTAMP '2024-03-01 06:00' - TIMESTAMP '2024-02-28 12:00'", "1 day 18:00:00"),
        ("DATE '2024-03-01' - TIMESTAMP '2024-02-28 12:00'", "1 day 12:00:00"),
        ("TIMESTAMP '2024-02-28 12:00' - DATE '2024-03-01'", "-1 days -12:00:00"),
        ("TIMESTAMP 'infinity' - TIMESTAMP '2020-01-01'", "infinity"),
        ("TIMESTAMPTZ '2020-01-01 00:00+00' - TIMESTAMPTZ 'infinity'", "-infinity"),
        ("TIMESTAMP 'infinity' - TIMESTAMP 'infinity'", "ERROR"),
        ("TIMESTAMP '2024-01-31 10:00' + INTERVAL '1 month'", "2024-02-29 10:00:00"),
        ("INTERVAL '1 day' + TIMESTAMP '2024-02-28 23:00'", "2024-02-29 23:00:00"),
        ("TIMESTAMP '2024-03-01 00:30' - INTERVAL '1 hour'", "2024-02-29 23:30:00"),
        ("DATE '2024-02-28' + INTERVAL '1 day 1 hour'", "2024-02-29 01:00:00"),
        ("INTERVAL '1 hour' + DATE '2024-02-28'", "2024-02-28 01:00:00"),
        ("DATE '2024-03-01' - INTERVAL '1 hour'", "2024-02-29 23:00:00"),
        ("TIMESTAMP '294276-12-31 23:59:59' + INTERVAL '1 day'", "ERROR"),
        ("TIMESTAMP 'infinity' + INTERVAL '-infinity'", "ERROR"),
        ("TIMESTAMPTZ '2026-12-08 10:00:00+00' + INTERVAL '30 minutes'", "2026-12-08 10:30:00+00"),
        ("INTERVAL '90 seconds' + TIMESTAMPTZ '2026-12-08 10:00:00+00'", "2026-12-08 10:01:30+00"),
        ("TIMESTAMPTZ '2026-12-08 10:00:00+00' - INTERVAL '48 hours'", "2026-12-06 10:00:00+00"),
        ("TIMESTAMPTZ '2026-12-08 10:00:00+00' + INTERVAL 'infinity'", "infinity"),
        ("CAST(NULL AS timestamptz) - TIMESTAMPTZ '2026-12-08 10:00:00+00'", "NULL"),
        ("TIMESTAMP '2026-12-08 10:00' + CAST(NULL AS interval)", "NULL"),
    ] {
        assert_eq!(folded(sql).as_deref(), Some(expected), "{sql}");
    }
}

#[test]
fn ceil_and_floor_of_constants_fold_as_postgresql_does() {
    // Each answer is PostgreSQL 18.7's.
    for (sql, expected) in [
        ("pg_catalog.ceil(2.1)", "3"),
        ("pg_catalog.ceil(-2.1)", "-2"),
        ("pg_catalog.ceil(-0.5)", "0"),
        ("pg_catalog.ceil(2.0)", "2"),
        ("pg_catalog.ceiling(2.1)", "3"),
        ("pg_catalog.ceil(CAST('NaN' AS NUMERIC))", "NaN"),
        ("pg_catalog.ceil(CAST(NULL AS NUMERIC))", "NULL"),
    ] {
        assert_eq!(folded_number(ceiled(), sql).as_deref(), Some(expected), "{sql}");
    }
    for (sql, expected) in [
        ("pg_catalog.floor(2.9)", "2"),
        ("pg_catalog.floor(-2.1)", "-3"),
        ("pg_catalog.floor(-0.5)", "-1"),
        ("pg_catalog.floor(2.50)", "2"),
        ("pg_catalog.floor(CAST('-Infinity' AS NUMERIC))", "-Infinity"),
    ] {
        assert_eq!(folded_number(floored(), sql).as_deref(), Some(expected), "{sql}");
    }
}

#[test]
fn datetime_arithmetic_reading_the_session_time_zone_stays_unknown() {
    // A month or a day added to a `timestamptz`, and a `timestamptz` meeting
    // a `timestamp` or a `date`, read the session `TimeZone`.
    let interval = Type::Builtin(BuiltinType::Interval(IntervalTypmod::UNMODIFIED));
    let instant = Type::Builtin(BuiltinType::TimestampTz(None));
    for (sql, ty) in [
        ("TIMESTAMPTZ '2026-12-08 10:00:00+00' + INTERVAL '1 day'", &instant),
        ("INTERVAL '1 month' + TIMESTAMPTZ '2026-12-08 10:00:00+00'", &instant),
        ("TIMESTAMPTZ '2026-12-08 10:00:00+00' - INTERVAL '1 day'", &instant),
        ("TIMESTAMP '2026-12-08 10:00' - TIMESTAMPTZ '2026-12-08 10:00:00+00'", &interval),
        ("TIMESTAMPTZ '2026-12-08 10:00:00+00' - DATE '2026-12-08'", &interval),
    ] {
        let evaluation = read(context(), sql);
        assert_eq!(evaluation.ty(), Some(ty), "{sql}");
        assert!(evaluation.constant().is_none(), "{sql}");
        assert!(evaluation.may_raise(), "{sql}");
    }
}

#[test]
fn elapsed_time_between_bound_instants_settles() {
    for (now, elapsed) in [("10:40", true), ("10:20", false)] {
        let mut bound = Ctx::with_columns(vec![
            ("excised_at".into(), read(context(), "TIMESTAMPTZ '2026-12-08 10:00:00+00'")),
            ("now_at".into(), read(context(), &format!("TIMESTAMPTZ '2026-12-08 {now}:00+00'"))),
        ])
        .with_callee(
            "extract",
            builtin_callee(Builtin::Extract, Type::Builtin(BuiltinType::Numeric(None))),
        );
        for sql in [
            "now_at - excised_at > INTERVAL '30 minutes'",
            "now_at > excised_at + INTERVAL '30 minutes'",
            "now_at - INTERVAL '30 minutes' > excised_at",
            "extract(epoch from (now_at - excised_at)) > 1800",
        ] {
            let evaluation =
                evaluate(&parse(sql), &PostgreSqlDialect {}, &mut bound, &Guarantees::new())
                    .expect("the context resolves");
            assert_eq!(evaluation.constant(), Some(&PgValue::Boolean(elapsed)), "{sql}");
            assert!(!evaluation.may_raise(), "{sql}");
            assert!(!evaluation.may_be_null(), "{sql}");
        }
    }
}

#[test]
fn ceil_and_floor_of_a_nullable_numeric_column_may_raise() {
    // A column value the fold never sees stays unknown and may raise.
    for (sql, context) in
        [("pg_catalog.ceil(value)", ceiled()), ("pg_catalog.floor(value)", floored())]
    {
        let evaluation = read(context, sql);
        assert!(evaluation.may_raise(), "{sql}");
        assert!(evaluation.may_be_null(), "{sql}");
        assert!(evaluation.constant().is_none(), "{sql}");
    }
}

#[test]
fn times_of_day_and_zone_shifts_take_postgresql_operator_types() {
    let interval = Type::Builtin(BuiltinType::Interval(IntervalTypmod::UNMODIFIED));
    let time = Type::Builtin(BuiltinType::Time(None));
    let timetz = Type::Builtin(BuiltinType::TimeTz(None));
    let timestamp = Type::Builtin(BuiltinType::Timestamp(None));
    let instant = Type::Builtin(BuiltinType::TimestampTz(None));
    for (sql, ty) in [
        ("DATE '2026-12-08' + TIME '10:00'", &timestamp),
        ("TIME '10:00' + DATE '2026-12-08'", &timestamp),
        ("DATE '2026-12-08' + TIMETZ '10:00+02'", &instant),
        ("TIME '10:00' - INTERVAL '1 hour'", &time),
        ("INTERVAL '1 hour' + TIME '10:00'", &time),
        ("TIMETZ '10:00+02' + INTERVAL '1 hour'", &timetz),
        ("TIME '10:00' - TIME '09:00'", &interval),
        ("INTERVAL '1 hour' - INTERVAL '1 minute'", &interval),
        ("2 * INTERVAL '1 day'", &interval),
        ("INTERVAL '1 day' * 2.5", &interval),
        ("INTERVAL '1 day' / 2", &interval),
        ("TIMESTAMPTZ '2026-12-08 10:00:00+00' AT TIME ZONE 'UTC'", &timestamp),
        ("DATE '2026-12-08' AT TIME ZONE 'UTC'", &instant),
        ("TIMESTAMP '2026-12-08 10:00' AT TIME ZONE 'UTC'", &instant),
        ("TIME '10:00' AT TIME ZONE 'UTC'", &timetz),
    ] {
        let evaluation = read(context(), sql);
        assert_eq!(evaluation.ty(), Some(ty), "{sql}");
        assert!(evaluation.constant().is_none(), "{sql}");
    }
    for sql in [
        "TIMETZ '10:00+02' - TIMETZ '09:00+02'",
        "'10:00' AT TIME ZONE 'UTC'",
        "2 / INTERVAL '1 day'",
    ] {
        assert_eq!(read(context(), sql).ty(), None, "{sql}");
    }
}

#[test]
fn clocks_constructors_and_their_shifts_are_finite() {
    let instant = Type::Builtin(BuiltinType::TimestampTz(None));
    let finite = || {
        Ctx::with_columns(vec![
            ("at".into(), column(instant.clone(), true)),
            ("seconds".into(), column(Type::Builtin(BuiltinType::DoublePrecision), true)),
            ("label".into(), column(Type::Builtin(BuiltinType::Text), true)),
        ])
        .with_callee("date_trunc", builtin_callee(Builtin::DateTrunc, instant.clone()))
        .with_callee(
            "make_date",
            builtin_callee(Builtin::MakeDate, Type::Builtin(BuiltinType::Date)),
        )
        .with_callee("to_timestamp", builtin_callee(Builtin::ToTimestamp, instant.clone()))
    };
    for (sql, infinite) in [
        ("now()", false),
        ("current_date", false),
        ("localtimestamp", false),
        ("now() - INTERVAL '1 day'", false),
        ("current_date + 1", false),
        ("current_date + localtime", false),
        ("now() AT TIME ZONE 'UTC'", false),
        ("current_date::timestamp", false),
        ("date_trunc('day', now())", false),
        ("make_date(2026, 12, 13)", false),
        ("to_timestamp(1792926000)", false),
        ("CASE WHEN at IS NULL THEN now() ELSE current_timestamp END", false),
        ("COALESCE(current_date, localtimestamp)", false),
        ("TIMESTAMP 'infinity'", true),
        ("'infinity'", true),
        ("'-Infinity'", true),
        ("'inf'", true),
        ("'2026-12-13'", false),
        ("at", true),
        ("at + INTERVAL '1 day'", true),
        ("date_trunc('day', at)", true),
        ("at AT TIME ZONE 'UTC'", true),
        ("to_timestamp(seconds)", true),
        ("to_timestamp('Infinity'::float8)", true),
        ("label::date", true),
        ("COALESCE(at, now())", true),
    ] {
        assert_eq!(read(finite(), sql).may_be_infinite(), infinite, "{sql}");
    }
}

/// Every answer is `pg_typeof` of the expression in PostgreSQL 18.7, `None`
/// where it refuses the operand types or a user-defined type decides.
#[test]
fn an_overlap_takes_its_type_from_its_operands() {
    let boolean = Some(Type::Builtin(BuiltinType::Boolean));
    let tsquery = Some(Type::Builtin(BuiltinType::Tsquery));
    let overlaps = || {
        let mut context = Ctx::with_columns(vec![
            ("tags".into(), column(Type::Catalog("tags".into()), true)),
            ("search".into(), column(Type::Catalog("search".into()), true)),
            ("moods".into(), column(Type::Catalog("mood[]".into()), true)),
            ("shape".into(), column(Type::Catalog("geometry".into()), true)),
        ]);
        context.domains = vec![
            ("tags".into(), Type::Builtin(BuiltinType::TextArray)),
            ("search".into(), Type::Builtin(BuiltinType::Tsquery)),
        ];
        context
    };
    for (sql, ty) in [
        ("ARRAY[1] && ARRAY[2]", &boolean),
        ("ARRAY[1] && '{1}'", &boolean),
        ("'{1}' && ARRAY[1]", &boolean),
        ("NULL && ARRAY[1]", &boolean),
        ("(ARRAY[1]) && (ARRAY[2])", &boolean),
        ("'1 2'::int2vector && '1 2'::int2vector", &boolean),
        ("'1 2'::oidvector && '1 2'::oidvector", &boolean),
        ("tags && '{a}'", &boolean),
        ("moods && '{a}'", &boolean),
        ("'[1,2)'::int4range && '[1,2)'", &boolean),
        ("'[1,2)'::int8range && '{[1,2)}'::int8multirange", &boolean),
        ("'{[1,2)}'::nummultirange && '[1,2)'::numrange", &boolean),
        ("'empty'::tsrange && '{}'::tsmultirange", &boolean),
        ("'empty'::tstzrange && 'empty'::tstzrange", &boolean),
        ("'{}'::datemultirange && 'empty'::daterange", &boolean),
        ("'{}'::tstzmultirange && '{}'", &boolean),
        ("'((0,0),(1,1))'::box && '((0,0),(1,1))'", &boolean),
        ("'<(0,0),1>'::circle && '<(0,0),1>'::circle", &boolean),
        ("'((0,0),(1,1))' && '((0,0),(1,1))'::polygon", &boolean),
        ("'10.0.0.1'::inet && '10.0.0.0/8'::cidr", &boolean),
        ("'10.0.0.0/8'::cidr && '10.0.0.0/8'", &boolean),
        ("'a'::tsquery && 'b'::tsquery", &tsquery),
        ("'a'::tsquery && 'b'", &tsquery),
        ("'a' && 'b'::tsquery", &tsquery),
        ("search && 'b'::tsquery", &tsquery),
        ("'a' && 'b'", &None),
        ("1 && 2", &None),
        ("ARRAY[1] && 1", &None),
        ("ARRAY[1] && 'a'::tsquery", &None),
        ("'a'::tsquery && 'b'::text", &None),
        ("'((0,0),(1,1))'::box && '(0,0)'::point", &None),
        ("'((0,0),(1,1))'::path && '((0,0),(1,1))'::path", &None),
        ("shape && shape", &None),
    ] {
        let overlap = read(overlaps(), sql);
        assert_eq!(overlap.ty(), ty.as_ref(), "{sql}");
        assert!(overlap.may_be_null() && overlap.may_raise(), "{sql}");
    }
}
