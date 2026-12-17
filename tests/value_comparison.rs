//! A prepared comparison of two values answers what `evaluate` answers for
//! the same operator between the two values written as literals.

use sqlparser::dialect::PostgreSqlDialect;
use sqlparser_expr_eval::{
    Collation, ComparisonOperator, Evaluation, Guarantees, PreparedComparison, PreparedMembership,
    Quantifier, TextRules, Truth, Type, evaluate,
    sql_values::postgres::{
        BuiltinType, IntervalTypmod, PgBpchar, PgColumnRef, PgInterval, PgTime, PgValue, PgValueRef,
    },
    sqlstate::pg,
};

#[expect(dead_code, reason = "the comparisons read no callee and no unlisted column")]
mod common;

use common::{Ctx, parse};

const OPERATORS: [(&str, ComparisonOperator); 8] = [
    ("=", ComparisonOperator::Eq),
    ("<>", ComparisonOperator::NotEq),
    ("<", ComparisonOperator::Lt),
    ("<=", ComparisonOperator::LtEq),
    (">", ComparisonOperator::Gt),
    (">=", ComparisonOperator::GtEq),
    ("IS DISTINCT FROM", ComparisonOperator::IsDistinctFrom),
    ("IS NOT DISTINCT FROM", ComparisonOperator::IsNotDistinctFrom),
];

/// The implicit collation of the columns `x` and `y`, which conflict.
fn named(identity: u32) -> TextRules {
    TextRules { collation: Collation::Named(identity), ..TextRules::DEFAULT }
}

/// The enum `resource_kind`, the collations `"C"` and the non-deterministic
/// `ci`, and the text columns `x` holding `'a'` and `y` holding `'b'`
/// under two different implicit collations.
fn context() -> Ctx {
    let text = |value: &str, identity| {
        Evaluation::known(PgValue::Text(value.into()), Type::Builtin(BuiltinType::Text))
            .with_collation(named(identity))
    };
    let mut context = Ctx::with_columns(vec![
        ("x".into(), text("a", 1)),
        ("y".into(), text("b", 2)),
        ("z".into(), Evaluation::null(Type::Builtin(BuiltinType::Text)).with_collation(named(2))),
    ]);
    let kind = Type::Catalog("resource_kind".into());
    context.types = vec![("resource_kind".into(), kind)];
    context.enums =
        vec![("resource_kind".into(), ["project", "note", "folder"].map(String::from).to_vec())];
    let case_insensitive = TextRules { identity_equality: false, ..named(7) };
    context.collations = vec![("C".into(), TextRules::C), ("ci".into(), case_insensitive)];
    context
}

fn read(sql: &str) -> Evaluation<String> {
    let mut context = context();
    evaluate(&parse(sql), &PostgreSqlDialect {}, &mut context, &Guarantees::new())
        .expect("the context resolves")
}

/// The type, collation and value `sql` reads as, `None` for `NULL`.
fn operand(sql: &str) -> (Type<String>, TextRules, Option<PgValue>) {
    let evaluation = read(sql);
    let ty = evaluation.ty().cloned().unwrap_or_else(|| panic!("{sql} is typed"));
    let value = if evaluation.is_always_null() {
        None
    } else {
        Some(evaluation.constant().unwrap_or_else(|| panic!("{sql} folds")).clone())
    };
    (ty, evaluation.collation(), value)
}

/// What `evaluate` settles `sql` to, `Truth::Undecided` when it leaves
/// several answers open. Any error reads as the one `truth` names, as
/// `evaluate` does not name errors.
fn evaluated(sql: &str, truth: Truth) -> Truth {
    let evaluation = read(sql);
    if evaluation.always_raises() {
        return match truth {
            Truth::Raises(error) => Truth::Raises(error),
            _ => Truth::Raises(sqlparser_expr_eval::ComparisonError::IndeterminateCollation),
        };
    }
    let outcomes = evaluation.outcomes();
    if evaluation.may_raise() {
        return Truth::Undecided;
    }
    match (outcomes.truth, outcomes.falsity, outcomes.null) {
        (true, false, false) => Truth::True,
        (false, true, false) => Truth::False,
        (false, false, true) => Truth::Null,
        _ => Truth::Undecided,
    }
}

fn prepared(
    (left_type, left_collation): (&Type<String>, TextRules),
    operator: ComparisonOperator,
    (right_type, right_collation): (&Type<String>, TextRules),
) -> PreparedComparison {
    PreparedComparison::new(
        left_type,
        left_collation,
        operator,
        right_type,
        right_collation,
        &context(),
    )
    .unwrap_or_else(|| panic!("{left_type:?} {operator:?} {right_type:?} is a comparison"))
}

#[test]
fn a_prepared_comparison_answers_as_the_literals_evaluate() {
    for (left, right) in [
        // Numbers of mixed scale and width, and double precision.
        ("1", "1.00"),
        ("1.5", "CAST(2 AS bigint)"),
        ("CAST('NaN' AS numeric)", "CAST('NaN' AS numeric)"),
        ("CAST('NaN' AS double precision)", "1"),
        ("0.1", "CAST(0.1 AS double precision)"),
        ("CAST(9007199254740993 AS bigint)", "CAST(9007199254740992 AS double precision)"),
        ("1e400", "CAST(1 AS double precision)"),
        // `real`, widened exactly against a number of another type.
        ("CAST('0.1' AS real)", "0.1"),
        ("CAST('0.1' AS real)", "CAST('0.1' AS real)"),
        ("CAST('0.1' AS real)", "CAST(0.1 AS double precision)"),
        ("CAST(16777217 AS real)", "CAST(16777216 AS bigint)"),
        ("CAST('-0' AS real)", "0"),
        ("CAST('NaN' AS real)", "CAST('Infinity' AS real)"),
        ("1e400", "CAST(1 AS real)"),
        // Booleans.
        ("true", "false"),
        ("false", "false"),
        // Text under the default, `"C"` and a non-deterministic collation,
        // and under two conflicting implicit collations.
        ("CAST('alice' AS text)", "CAST('alice' AS text)"),
        ("CAST('a' AS text)", "CAST('b' AS text)"),
        (r#"CAST('a' AS text) COLLATE "C""#, "CAST('B' AS text)"),
        ("CAST('a' AS text) COLLATE ci", "CAST('A' AS text)"),
        ("CAST('a' AS text) COLLATE ci", "CAST('a' AS text)"),
        ("x", "y"),
        ("x", "z"),
        // Dates and timestamps without and with a zone.
        ("DATE '2024-01-01'", "TIMESTAMP '2024-01-01 00:00:00'"),
        ("TIMESTAMP '2024-01-01 10:00:00'", "TIMESTAMP '2024-01-01 09:00:00'"),
        ("TIMESTAMPTZ '2024-01-01 10:00:00+00'", "TIMESTAMPTZ '2024-01-01 11:00:00+01'"),
        // Enums by declaration order.
        ("CAST('project' AS resource_kind)", "CAST('folder' AS resource_kind)"),
        // Arrays.
        ("ARRAY[1, 2]", "ARRAY[1, 3]"),
        ("ARRAY[CAST(NULL AS integer)]", "ARRAY[1]"),
        ("ARRAY[CAST('a' AS text)]", "ARRAY[CAST('b' AS text)]"),
        ("ARRAY[CAST('project' AS resource_kind)]", "ARRAY[CAST('folder' AS resource_kind)]"),
        // `jsonb` equality.
        (r#"CAST('{"a": 1.0}' AS jsonb)"#, r#"CAST('{"a": 1}' AS jsonb)"#),
        // `NULL` on either side.
        ("CAST(NULL AS integer)", "1"),
        ("1", "CAST(NULL AS integer)"),
        ("CAST(NULL AS text)", "CAST(NULL AS text)"),
    ] {
        let (left_type, left_collation, left_value) = operand(left);
        let (right_type, right_collation, right_value) = operand(right);
        for (spelling, operator) in OPERATORS {
            let sql = format!("{left} {spelling} {right}");
            let comparison =
                prepared((&left_type, left_collation), operator, (&right_type, right_collation));
            let (left_view, right_view) = (
                left_value.as_ref().map(PgValueRef::from),
                right_value.as_ref().map(PgValueRef::from),
            );
            let truth = comparison.apply(left_view.as_ref(), right_view.as_ref());
            assert_eq!(truth, evaluated(&sql, truth), "{sql}");
            if comparison.always_decides() {
                assert_ne!(truth, Truth::Undecided, "{sql}");
            }
        }
    }
}

#[test]
fn a_prepared_membership_answers_as_the_literals_evaluate() {
    for (value, elements) in [
        ("1", &["2", "1"][..]),
        ("1", &["2", "CAST(NULL AS integer)"]),
        ("1", &["CAST(NULL AS integer)", "1"]),
        ("CAST(NULL AS integer)", &["1", "2"]),
        ("1.0", &["CAST(1 AS bigint)", "2.50"]),
        ("CAST('a' AS text)", &["CAST('b' AS text)", "CAST('a' AS text)"]),
        ("CAST('a' AS text) COLLATE ci", &["CAST('A' AS text)", "CAST('b' AS text)"]),
        ("CAST('note' AS resource_kind)", &["CAST('folder' AS resource_kind)"]),
    ] {
        let (value_type, value_collation, value_value) = operand(value);
        let elements: Vec<_> = elements.iter().map(|element| (element, operand(element))).collect();
        let (element_type, element_collation, _) = &elements[0].1;
        let list = elements.iter().map(|(sql, _)| **sql).collect::<Vec<_>>().join(", ");
        for (sql, operator, quantifier) in [
            (format!("{value} IN ({list})"), ComparisonOperator::Eq, Quantifier::Any),
            (format!("{value} NOT IN ({list})"), ComparisonOperator::NotEq, Quantifier::All),
            (format!("{value} = ANY(ARRAY[{list}])"), ComparisonOperator::Eq, Quantifier::Any),
            (format!("{value} <> ALL(ARRAY[{list}])"), ComparisonOperator::NotEq, Quantifier::All),
            (format!("{value} < ANY(ARRAY[{list}])"), ComparisonOperator::Lt, Quantifier::Any),
            (format!("{value} >= ALL(ARRAY[{list}])"), ComparisonOperator::GtEq, Quantifier::All),
        ] {
            let membership = PreparedMembership::new(
                prepared(
                    (&value_type, value_collation),
                    operator,
                    (element_type, *element_collation),
                ),
                quantifier,
                elements.iter().map(|(_, (_, _, element))| element.clone()),
            );
            let truth = membership.apply(value_value.as_ref().map(PgValueRef::from).as_ref());
            assert_eq!(truth, evaluated(&sql, truth), "{sql}");
            if membership.always_decides() {
                assert_ne!(truth, Truth::Undecided, "{sql}");
            }
        }
    }
}

#[test]
fn a_prepared_comparison_says_whether_it_decides_every_pair() {
    let builtin = |ty| (Type::Builtin(ty), TextRules::DEFAULT);
    let text = |rules| (Type::Builtin(BuiltinType::Text), rules);
    let texts = |rules| (Type::Builtin(BuiltinType::TextArray), rules);
    let name = (Type::Builtin(BuiltinType::Name), TextRules::C);
    let case_insensitive = TextRules { identity_equality: false, ..named(7) };
    let (eq, lt) = (ComparisonOperator::Eq, ComparisonOperator::Lt);
    for (left, operator, right, decides) in [
        (builtin(BuiltinType::Integer), lt, builtin(BuiltinType::DoublePrecision), true),
        (builtin(BuiltinType::Real), eq, builtin(BuiltinType::DoublePrecision), true),
        (builtin(BuiltinType::Real), lt, builtin(BuiltinType::Numeric(None)), true),
        (text(TextRules::DEFAULT), eq, text(TextRules::DEFAULT), true),
        (text(TextRules::DEFAULT), ComparisonOperator::IsDistinctFrom, text(TextRules::C), true),
        (text(TextRules::C), lt, text(TextRules::DEFAULT), true),
        (text(named(1)), eq, text(named(2)), true),
        (texts(TextRules::DEFAULT), eq, texts(TextRules::DEFAULT), true),
        (texts(TextRules::C), lt, texts(TextRules::C), true),
        // The database collation orders text in a way the evaluator does not
        // know, and a non-deterministic or unknown collation leaves distinct
        // texts open even under `=`.
        (text(TextRules::DEFAULT), lt, text(TextRules::DEFAULT), false),
        (text(case_insensitive), eq, text(case_insensitive), false),
        (text(TextRules::UNKNOWN), eq, text(TextRules::UNKNOWN), false),
        (texts(TextRules::DEFAULT), lt, texts(TextRules::DEFAULT), false),
        (texts(case_insensitive), eq, texts(case_insensitive), false),
        (builtin(BuiltinType::Inet), eq, builtin(BuiltinType::Inet), false),
        (builtin(BuiltinType::RealArray), eq, builtin(BuiltinType::RealArray), false),
        // A `char(n)` compares with a `text` or a `varchar` as two texts.
        (builtin(BuiltinType::Bpchar(None)), eq, text(TextRules::DEFAULT), true),
        (text(TextRules::DEFAULT), eq, builtin(BuiltinType::Bpchar(None)), true),
        (builtin(BuiltinType::Bpchar(None)), eq, builtin(BuiltinType::Varchar(None)), true),
        (builtin(BuiltinType::Varchar(None)), eq, builtin(BuiltinType::Bpchar(None)), true),
        ((Type::Builtin(BuiltinType::Bpchar(None)), TextRules::C), lt, text(TextRules::C), true),
        (builtin(BuiltinType::Bpchar(None)), lt, builtin(BuiltinType::Varchar(None)), false),
        // A `name` brings its `"C"` collation to a `char(n)`, and a `time`
        // compares with an `interval` as one.
        (builtin(BuiltinType::Bpchar(None)), lt, name, true),
        (
            builtin(BuiltinType::Time(None)),
            lt,
            builtin(BuiltinType::Interval(IntervalTypmod::UNMODIFIED)),
            true,
        ),
        (
            builtin(BuiltinType::Interval(IntervalTypmod::UNMODIFIED)),
            eq,
            builtin(BuiltinType::Time(None)),
            true,
        ),
    ] {
        let comparison = prepared((&left.0, left.1), operator, (&right.0, right.1));
        assert_eq!(comparison.always_decides(), decides, "{left:?} {operator:?} {right:?}");
    }
}

#[test]
fn a_membership_without_a_non_null_element_decides_under_any_comparison() {
    let inet = Type::Builtin(BuiltinType::Inet);
    let open =
        prepared((&inet, TextRules::DEFAULT), ComparisonOperator::Eq, (&inet, TextRules::DEFAULT));
    let membership = |elements: Vec<Option<PgValue>>| {
        PreparedMembership::new(open.clone(), Quantifier::Any, elements)
    };
    assert!(membership(vec![]).always_decides());
    assert!(membership(vec![None, None]).always_decides());
    assert!(!membership(vec![None, Some(PgValue::Text("10.0.0.1".into()))]).always_decides());
}

#[test]
fn a_type_pair_postgresql_cannot_compare_is_refused() {
    let context = context();
    let integer = Type::Builtin(BuiltinType::Integer);
    let text = Type::Builtin(BuiltinType::Text);
    let json = Type::Builtin(BuiltinType::Json);
    let jsonb = Type::Builtin(BuiltinType::Jsonb);
    for (left, right) in
        [(&integer, &text), (&json, &json), (&json, &jsonb), (&jsonb, &json), (&text, &json)]
    {
        for (_, operator) in OPERATORS {
            let refused = PreparedComparison::new(
                left,
                TextRules::DEFAULT,
                operator,
                right,
                TextRules::DEFAULT,
                &context,
            );
            assert_eq!(refused, None, "{left:?} {operator:?} {right:?}");
        }
    }
}

/// PostgreSQL 18.7 refuses two different explicit collations with `42P21`
/// while it parses the comparison, so a `NULL` operand raises too.
#[test]
fn two_explicit_collations_refuse_every_pair() {
    let text = Type::Builtin(BuiltinType::Text);
    let explicit = |identity| TextRules { explicit: true, ..named(identity) };
    let refused = prepared((&text, explicit(1)), ComparisonOperator::Eq, (&text, explicit(2)));
    let value = PgValueRef::Text("a");
    for (left, right) in [(Some(&value), Some(&value)), (None, Some(&value)), (None, None)] {
        let truth = refused.apply(left, right);
        assert!(
            matches!(truth, Truth::Raises(error) if error.sqlstate() == pg::COLLATION_MISMATCH),
            "{left:?} {right:?} {truth:?}"
        );
    }
    let column = [value.clone(), value.clone()];
    let mut out = [Truth::Undecided; 2];
    for constant in [Some(&value), None] {
        refused.apply_column(
            &PgColumnRef::Values(&column),
            Some(&[false, true]),
            constant,
            &mut out,
        );
        assert_eq!(out, [refused.apply(Some(&value), Some(&value)); 2], "{constant:?}");
    }
    let implicit = prepared((&text, named(1)), ComparisonOperator::Eq, (&text, explicit(1)));
    assert_eq!(implicit.apply(Some(&value), Some(&value)), Truth::True);
}

#[test]
fn char_values_compare_without_trailing_spaces() {
    let bpchar = Type::Builtin(BuiltinType::Bpchar(None));
    let padded = |text| PgValueRef::Bpchar(PgBpchar::new(text));
    for (left, rules, operator, right, expected) in [
        ("ab  ", TextRules::DEFAULT, ComparisonOperator::Eq, "ab", Truth::True),
        ("ab  ", TextRules::DEFAULT, ComparisonOperator::Lt, "ab", Truth::False),
        ("ab ", TextRules::DEFAULT, ComparisonOperator::Lt, "b", Truth::Undecided),
        ("ab ", TextRules::C, ComparisonOperator::Lt, "b", Truth::True),
        ("B", TextRules::C, ComparisonOperator::Lt, "a ", Truth::True),
    ] {
        let comparison = prepared((&bpchar, rules), operator, (&bpchar, rules));
        assert_eq!(
            comparison.apply(Some(&padded(left)), Some(&padded(right))),
            expected,
            "{left:?} {operator:?} {right:?} under {rules:?}"
        );
    }
    let conflicting = prepared((&bpchar, named(1)), ComparisonOperator::Eq, (&bpchar, named(2)));
    let truth = conflicting.apply(Some(&padded("a")), Some(&padded("a")));
    assert_eq!(truth, Truth::Raises(sqlparser_expr_eval::ComparisonError::IndeterminateCollation));
    assert!(
        matches!(truth, Truth::Raises(error) if error.sqlstate() == pg::INDETERMINATE_COLLATION)
    );
    assert_eq!(conflicting.apply(None, Some(&padded("a"))), Truth::Null);
}

/// The answers PostgreSQL 18.7 gives. A `char(n)` meets a `name` as it meets
/// a `text`, its trailing spaces dropped, under the `"C"` collation the
/// `name` brings.
#[test]
fn a_char_value_compares_with_a_name_as_postgresql_does() {
    let bpchar = Type::Builtin(BuiltinType::Bpchar(None));
    let name = Type::Builtin(BuiltinType::Name);
    let padded = |value| PgValueRef::Bpchar(PgBpchar::new(value));
    let plain = PgValueRef::Text;
    let (default, bytes) = (TextRules::DEFAULT, TextRules::C);
    let (eq, lt) = (ComparisonOperator::Eq, ComparisonOperator::Lt);
    for (left, operator, right, expected) in [
        ((&bpchar, default, padded("ab  ")), eq, (&name, bytes, plain("ab")), true),
        ((&bpchar, default, padded("ab  ")), eq, (&name, bytes, plain("ab ")), false),
        ((&name, bytes, plain("ab ")), eq, (&bpchar, default, padded("ab")), false),
        ((&name, bytes, plain("a")), lt, (&bpchar, default, padded("B ")), false),
        ((&bpchar, default, padded("B ")), lt, (&name, bytes, plain("a")), true),
    ] {
        let ((left_type, left_rules, left_value), (right_type, right_rules, right_value)) =
            (left, right);
        let comparison = prepared((left_type, left_rules), operator, (right_type, right_rules));
        let expected = if expected { Truth::True } else { Truth::False };
        assert_eq!(
            comparison.apply(Some(&left_value), Some(&right_value)),
            expected,
            "{left_value:?} {operator:?} {right_value:?}"
        );
        assert!(comparison.always_decides(), "{left_type:?} {operator:?} {right_type:?}");
    }
}

/// The answers PostgreSQL 18.7 gives, the `time` cast to an `interval` and
/// the two spans compared with a month as 30 days and a day as 24 hours.
#[test]
fn a_time_compares_with_an_interval_as_postgresql_does() {
    let time = Type::Builtin(BuiltinType::Time(None));
    let interval = Type::Builtin(BuiltinType::Interval(IntervalTypmod::UNMODIFIED));
    let clock = |hour, minute, second, microsecond| {
        PgValueRef::Time(PgTime::from_hms_micro(hour, minute, second, microsecond).expect("a time"))
    };
    let span = |months, days, microseconds| {
        PgValueRef::Interval(PgInterval { months, days, microseconds })
    };
    let hour = 3_600_000_000;
    let (infinity, negative_infinity) = (
        PgValueRef::Interval(PgInterval::INFINITY),
        PgValueRef::Interval(PgInterval::NEG_INFINITY),
    );
    let (eq, lt, gt) = (ComparisonOperator::Eq, ComparisonOperator::Lt, ComparisonOperator::Gt);
    for (left, operator, right, expected) in [
        ((&time, clock(1, 0, 0, 0)), eq, (&interval, span(0, 0, hour)), true),
        ((&time, clock(1, 0, 0, 0)), eq, (&interval, span(0, 0, 25 * hour)), false),
        ((&time, clock(1, 0, 0, 0)), lt, (&interval, span(0, 1, 0)), true),
        ((&time, clock(24, 0, 0, 0)), eq, (&interval, span(0, 1, 0)), true),
        ((&time, clock(12, 0, 0, 0)), eq, (&interval, span(1, -29, -12 * hour)), true),
        ((&time, clock(1, 0, 0, 0)), gt, (&interval, span(0, -1, 0)), true),
        ((&time, clock(0, 0, 0, 500_000)), lt, (&interval, span(0, 0, 1_000_000)), true),
        ((&time, clock(23, 59, 0, 0)), lt, (&interval, infinity), true),
        ((&time, clock(0, 0, 0, 0)), gt, (&interval, negative_infinity), true),
        ((&interval, span(0, 0, hour)), eq, (&time, clock(1, 0, 0, 0)), true),
    ] {
        let ((left_type, left_value), (right_type, right_value)) = (left, right);
        let comparison =
            prepared((left_type, TextRules::DEFAULT), operator, (right_type, TextRules::DEFAULT));
        let expected = if expected { Truth::True } else { Truth::False };
        assert_eq!(
            comparison.apply(Some(&left_value), Some(&right_value)),
            expected,
            "{left_value:?} {operator:?} {right_value:?}"
        );
        assert!(comparison.always_decides(), "{left_type:?} {operator:?} {right_type:?}");
    }
}

/// The answers PostgreSQL 18.7 gives. The cast of a `char(n)` to `text`
/// drops its trailing spaces and leaves the `text` side as it is, while a
/// `varchar` compares with a `char(n)` as one, both without trailing spaces.
#[test]
fn a_char_value_compares_with_text_and_varchar_as_postgresql_does() {
    let bpchar = Type::Builtin(BuiltinType::Bpchar(None));
    let text = Type::Builtin(BuiltinType::Text);
    let varchar = Type::Builtin(BuiltinType::Varchar(None));
    let padded = |value| PgValueRef::Bpchar(PgBpchar::new(value));
    let plain = PgValueRef::Text;
    let (default, bytes) = (TextRules::DEFAULT, TextRules::C);
    let (eq, lt, gt, gt_eq) = (
        ComparisonOperator::Eq,
        ComparisonOperator::Lt,
        ComparisonOperator::Gt,
        ComparisonOperator::GtEq,
    );
    for (left, operator, right, rules, expected) in [
        ((&bpchar, padded("ab  ")), eq, (&text, plain("ab ")), default, false),
        ((&bpchar, padded("ab  ")), eq, (&text, plain("ab")), default, true),
        ((&text, plain("ab ")), eq, (&bpchar, padded("ab  ")), default, false),
        ((&bpchar, padded("ab  ")), lt, (&text, plain("ab ")), bytes, true),
        ((&bpchar, padded("B ")), lt, (&text, plain("a")), bytes, true),
        ((&bpchar, padded("ab  ")), eq, (&varchar, plain("ab  ")), default, true),
        ((&varchar, plain("ab  ")), eq, (&bpchar, padded("ab")), default, true),
        ((&bpchar, padded("ab  ")), eq, (&varchar, plain("ab\t")), default, false),
        ((&bpchar, padded("ab  ")), gt, (&varchar, plain("ab ")), bytes, false),
        ((&bpchar, padded("ab  ")), gt_eq, (&varchar, plain("ab ")), bytes, true),
        ((&bpchar, padded("a ")), lt, (&varchar, plain("a b")), bytes, true),
    ] {
        let ((left_type, left_value), (right_type, right_value)) = (left, right);
        let comparison = prepared((left_type, rules), operator, (right_type, rules));
        let expected = if expected { Truth::True } else { Truth::False };
        assert_eq!(
            comparison.apply(Some(&left_value), Some(&right_value)),
            expected,
            "{left_value:?} {operator:?} {right_value:?} under {rules:?}"
        );
        assert!(comparison.always_decides(), "{left_type:?} {operator:?} {right_type:?}");
    }
}
