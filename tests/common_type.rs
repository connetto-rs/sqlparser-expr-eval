//! The common type of string inputs, each answer as PostgreSQL 18.7 gives it.

use sqlparser::dialect::PostgreSqlDialect;
use sqlparser_expr_eval::{
    Builtin, Collation, Evaluation, Guarantees, Raises, TextRules, Type, Values, evaluate,
    sql_values::postgres::{BuiltinType, CharLength, IntervalTypmod, PgValue},
    sqlstate::pg,
};

mod common;

use common::{Ctx, builtin_callee, column, parse};

const TEXT: BuiltinType = BuiltinType::Text;
const VARCHAR: BuiltinType = BuiltinType::Varchar(None);
const BPCHAR: BuiltinType = BuiltinType::Bpchar(None);
const NAME: BuiltinType = BuiltinType::Name;

fn table() -> Ctx {
    let builtin = |ty| column(Type::Builtin(ty), true);
    let mut context = Ctx::with_columns(vec![
        ("x".to_string(), builtin(TEXT)),
        ("v".to_string(), builtin(VARCHAR)),
        ("v3".to_string(), builtin(BuiltinType::Varchar(CharLength::new(3)))),
        ("c5".to_string(), builtin(BuiltinType::Bpchar(CharLength::new(5)))),
        ("n".to_string(), builtin(NAME)),
        ("flag".to_string(), builtin(BuiltinType::Boolean)),
        ("dv".to_string(), column(Type::Catalog("short_text".to_string()), true)),
        ("dc".to_string(), column(Type::Catalog("padded".to_string()), true)),
    ])
    .with_callee(
        "octet_length",
        builtin_callee(Builtin::OctetLength, Type::Builtin(BuiltinType::Integer)),
    );
    context.domains = vec![
        ("short_text".to_string(), Type::Builtin(BuiltinType::Varchar(CharLength::new(4)))),
        ("padded".to_string(), Type::Builtin(BuiltinType::Bpchar(CharLength::new(4)))),
    ];
    context
}

fn read(sql: &str) -> Evaluation<String> {
    evaluate(&parse(sql), &PostgreSqlDialect {}, &mut table(), &Guarantees::new())
        .expect("the columns resolve")
}

fn assert_type(sql: &str, expected: BuiltinType) {
    assert_eq!(read(sql).ty(), Some(&Type::Builtin(expected)), "{sql}");
}

fn array(element: BuiltinType) -> BuiltinType {
    match element {
        BuiltinType::Text => BuiltinType::TextArray,
        BuiltinType::Varchar(length) => BuiltinType::VarcharArray(length),
        BuiltinType::Bpchar(length) => BuiltinType::BpcharArray(length),
        _ => BuiltinType::NameArray,
    }
}

/// Two inputs, the type they join to in this order and in the other one.
const PAIRS: [(&str, &str, BuiltinType, BuiltinType); 15] = [
    ("x", "v", TEXT, VARCHAR),
    ("x", "v3", TEXT, VARCHAR),
    ("x", "c5", TEXT, BPCHAR),
    ("x", "n", TEXT, NAME),
    ("x", "'a'", TEXT, TEXT),
    ("v", "v3", VARCHAR, VARCHAR),
    ("v", "c5", VARCHAR, BPCHAR),
    ("v", "n", NAME, NAME),
    ("v", "'a'", VARCHAR, VARCHAR),
    ("v3", "c5", VARCHAR, BPCHAR),
    ("v3", "n", NAME, NAME),
    ("v3", "'a'", VARCHAR, VARCHAR),
    ("c5", "n", NAME, NAME),
    ("c5", "'a'", BPCHAR, BPCHAR),
    ("n", "'a'", NAME, NAME),
];

#[test]
fn the_first_of_two_string_types_wins_unless_only_it_converts() {
    for (left, right, forward, backward) in PAIRS {
        for (first, second, expected) in [(left, right, forward), (right, left, backward)] {
            for call in ["coalesce", "greatest", "least"] {
                assert_type(&format!("{call}({first}, {second})"), expected);
            }
            assert_type(&format!("ARRAY[{first}, {second}]"), array(expected));
            // `CASE` considers its `ELSE` first.
            assert_type(&format!("CASE WHEN flag THEN {second} ELSE {first} END"), expected);
            assert_type(
                &format!("CASE WHEN flag THEN {first} WHEN NOT flag THEN {second} END"),
                expected,
            );
        }
    }
}

#[test]
fn joining_string_types_never_raises() {
    for (first, second, ..) in PAIRS {
        if [first, second].contains(&"n") {
            continue;
        }
        for sql in [
            format!("coalesce({first}, {second})"),
            format!("CASE WHEN flag THEN {first} ELSE {second} END"),
            format!("ARRAY[{first}, {second}]"),
            format!("{first} IN ({second}, 'b')"),
        ] {
            assert_eq!(read(&sql).raises(), Raises::Never, "{sql}");
        }
    }
}

#[test]
fn later_inputs_join_the_type_chosen_so_far() {
    for (sql, expected) in [
        ("coalesce(v, n, x)", NAME),
        ("coalesce(v, x, n)", NAME),
        ("coalesce(c5, v, x, n)", NAME),
        ("coalesce('q', v, x)", VARCHAR),
        ("CASE WHEN flag THEN n WHEN flag THEN x ELSE v END", NAME),
    ] {
        assert_type(sql, expected);
    }
}

#[test]
fn a_modifier_stays_only_on_inputs_that_all_carry_it() {
    let short = BuiltinType::Varchar(CharLength::new(3));
    for (sql, expected) in [
        ("coalesce(v3, v3)", short),
        ("CASE WHEN flag THEN v3 ELSE v3 END", short),
        ("CASE WHEN flag THEN v3 END", VARCHAR),
        ("coalesce(v3, NULL)", VARCHAR),
        ("coalesce(v3, 'a'::varchar(4))", VARCHAR),
        ("coalesce(ARRAY[v3], ARRAY[v3])", array(short)),
        ("coalesce('2020-01-01'::timestamp(3), '2020-01-02')", BuiltinType::Timestamp(None)),
    ] {
        assert_type(sql, expected);
    }
}

#[test]
fn a_domain_joins_another_type_as_its_base() {
    for (sql, expected) in [
        ("coalesce(dv, x)", VARCHAR),
        ("coalesce(x, dv)", TEXT),
        ("coalesce(dv, 'a')", VARCHAR),
        ("coalesce('a', dv)", VARCHAR),
        ("coalesce(dv, v)", VARCHAR),
        ("coalesce(dc, v)", BPCHAR),
        ("CASE WHEN flag THEN x ELSE dv END", VARCHAR),
        ("nullif(dv, x)", TEXT),
        ("nullif(dv, dv)", TEXT),
    ] {
        assert_type(sql, expected);
    }
    let kept = read("coalesce(dv, dv)");
    assert_eq!(kept.ty(), Some(&Type::Catalog("short_text".to_string())));
}

#[test]
fn string_arrays_join_by_their_elements() {
    for (sql, expected) in [
        ("coalesce(ARRAY[v], ARRAY[x])", VARCHAR),
        ("coalesce(ARRAY[x], ARRAY[v])", TEXT),
        ("coalesce(ARRAY[c5], ARRAY[n])", NAME),
        ("c5 || ARRAY[x]", BPCHAR),
        ("ARRAY[ARRAY[v], ARRAY[x]]", VARCHAR),
        ("CASE WHEN flag THEN ARRAY[x] ELSE ARRAY[v] END", VARCHAR),
        ("ARRAY[v] || ARRAY[x]", VARCHAR),
        ("ARRAY[x] || ARRAY[v]", TEXT),
        ("ARRAY[v] || x", VARCHAR),
        ("x || ARRAY[v]", TEXT),
        ("ARRAY[v] || n", NAME),
        ("n || ARRAY[v]", NAME),
        ("ARRAY[c5] || x", BPCHAR),
        ("ARRAY[v3] || v3", VARCHAR),
        ("ARRAY[v3] || ARRAY[v3]", VARCHAR),
    ] {
        assert_type(sql, array(expected));
    }
}

/// `NULLIF` takes the type its left argument is compared as.
#[test]
fn nullif_takes_the_left_type_of_its_equality() {
    let padded = BuiltinType::Bpchar(CharLength::new(5));
    for (sql, expected) in [
        ("nullif(x, v)", TEXT),
        ("nullif(x, c5)", TEXT),
        ("nullif(x, n)", TEXT),
        ("nullif(v, x)", TEXT),
        ("nullif(v, v)", TEXT),
        ("nullif(v3, v3)", TEXT),
        ("nullif(v3, 'a')", TEXT),
        ("nullif(v, c5)", BPCHAR),
        ("nullif(v, n)", TEXT),
        ("nullif(c5, x)", TEXT),
        ("nullif(c5, v)", padded),
        ("nullif(c5, c5)", padded),
        ("nullif(c5, 'a')", padded),
        ("nullif(c5, n)", TEXT),
        ("nullif(n, x)", NAME),
        ("nullif(n, v)", NAME),
        ("nullif(n, c5)", NAME),
        ("nullif(n, n)", NAME),
        ("nullif(n, 'a')", NAME),
        ("nullif('a', x)", TEXT),
        ("nullif('a', v)", TEXT),
        ("nullif('a', c5)", BPCHAR),
        ("nullif('a', n)", NAME),
        ("nullif('a', 'b')", TEXT),
    ] {
        assert_type(sql, expected);
    }
}

#[test]
fn each_input_is_read_as_the_common_type() {
    for (sql, expected) in [
        ("coalesce('ab '::char(3), 'x'::text) = 'ab  '", true),
        ("coalesce('x'::text, 'ab'::char(3)) = 'x '", false),
        ("CASE WHEN true THEN 'ab '::char(3) ELSE 'x'::text END = 'ab '", false),
        ("CASE WHEN true THEN 'ab '::text ELSE 'x'::char(3) END = 'ab'", true),
        ("'ab '::text = ANY (ARRAY['ab'::char(3), 'x'::text])", false),
        ("'ab '::text IN ('ab'::char(3), 'x'::text)", false),
        ("'ab'::text IN ('ab'::char(3), 'x'::text)", true),
        ("'ab '::char(3) IN ('ab  '::text, 'x'::text)", true),
        ("'ab '::char(3) IN ('ab  '::text)", false),
        ("'ab '::varchar IN ('ab'::char(3), 'x'::text)", false),
        ("nullif('ab '::text, 'ab'::char(3)) IS NULL", false),
        ("nullif('ab '::char(3), 'ab'::text) IS NULL", true),
        ("nullif('ab '::varchar, 'ab'::char(3)) IS NULL", true),
        ("octet_length(coalesce(NULL::char(5), 'ab   '::varchar)) = 5", true),
        ("octet_length(coalesce(NULL::varchar, 'ab   '::char(5))) = 2", true),
        ("coalesce(NULL::varchar(3), 'abcdef') = 'abcdef'", true),
    ] {
        assert_eq!(read(sql).constant(), Some(&PgValue::Boolean(expected)), "{sql}");
    }
}

#[test]
fn array_elements_are_read_as_the_common_type() {
    for (sql, expected) in [
        ("ARRAY['ab '::char(3)] || 'x '::text", "{\"ab \",\"x \"}"),
        ("ARRAY['ab '::text] || 'x '::char(2)", "{\"ab \",x}"),
        ("coalesce(NULL::text[], ARRAY['ab '::char(3)])", "{ab}"),
        ("ARRAY[ARRAY['x'::text], ARRAY['ab '::char(3)]]", "{{x},{ab}}"),
        ("ARRAY['a'::varchar] || 'b'::text", "{a,b}"),
    ] {
        let value = read(sql).constant().map(ToString::to_string);
        assert_eq!(value.as_deref(), Some(expected), "{sql}");
    }
}

#[test]
fn a_text_joined_as_name_is_cut_to_its_length() {
    let joined = read(&format!("coalesce(NULL::name, '{}'::text)", "x".repeat(80)));
    let expected = Values::Listed([PgValue::Text("x".repeat(63))].into());
    assert_eq!(joined.values(), &expected);
}

/// The type may have a `||` of its own beside an array.
#[test]
fn an_array_beside_an_undescribed_type_has_no_type() {
    let mut context = table();
    context.columns.push(("p".to_string(), column(Type::Catalog("point".to_string()), true)));
    for sql in ["ARRAY[x] || p", "p || ARRAY[x]"] {
        let joined = evaluate(&parse(sql), &PostgreSqlDialect {}, &mut context, &Guarantees::new())
            .expect("the columns resolve");
        assert_eq!(joined.ty(), None, "{sql}");
        assert_ne!(joined.raises(), Raises::Never, "{sql}");
    }
}

/// PostgreSQL compares a `name` with a `text` as two texts, the second one
/// uncut.
#[test]
fn nullif_compares_a_name_with_the_whole_text() {
    let long = "x".repeat(80);
    assert!(!read(&format!("nullif('{long}'::name, '{long}'::text)")).may_be_null());
}

/// PostgreSQL stores `coalesce(v, x)` with the cast its common type adds, so
/// both spellings read as one type.
#[test]
fn a_stored_form_reads_as_the_written_one() {
    for (written, stored) in [
        ("coalesce(v, x)", "COALESCE(v, (x)::character varying)"),
        ("coalesce(c5, x)", "COALESCE(c5, (x)::bpchar)"),
        ("coalesce(v, n)", "COALESCE((v)::name, n)"),
        ("CASE WHEN flag THEN v ELSE x END", "CASE WHEN flag THEN (v)::text ELSE x END"),
        ("ARRAY[v, x]", "ARRAY[v, (x)::character varying]"),
        ("coalesce('a', v)", "COALESCE('a'::character varying, v)"),
    ] {
        assert_eq!(read(written).ty(), read(stored).ty(), "{written}");
    }
}

/// PostgreSQL compares a domain as the type it is over.
#[test]
fn a_domain_compares_as_its_base() {
    let mut context = table();
    for (name, base) in [
        ("key", BuiltinType::Uuid),
        ("clock", BuiltinType::Time(None)),
        ("moment", BuiltinType::Timestamp(None)),
        ("big", BuiltinType::Bigint),
        ("body", BuiltinType::Jsonb),
    ] {
        context.domains.push((name.to_string(), Type::Builtin(base)));
        context.types.push((name.to_string(), Type::Catalog(name.to_string())));
    }
    for name in ["short_text", "padded"] {
        context.types.push((name.to_string(), Type::Catalog(name.to_string())));
    }
    for (name, ty) in [
        ("key", Type::Catalog("key".to_string())),
        ("other_key", Type::Builtin(BuiltinType::Uuid)),
        ("clock", Type::Catalog("clock".to_string())),
        ("span", Type::Builtin(BuiltinType::Interval(IntervalTypmod::default()))),
        ("moment", Type::Catalog("moment".to_string())),
        ("zoned", Type::Builtin(BuiltinType::TimestampTz(None))),
        ("body", Type::Catalog("body".to_string())),
        ("document", Type::Builtin(BuiltinType::Jsonb)),
    ] {
        context.columns.push((name.to_string(), column(ty, true)));
    }
    for (sql, expected) in [
        ("'ab'::char(4)::padded = 'ab '::varchar", Some(true)),
        ("'ab '::varchar = 'ab'::char(4)::padded", Some(true)),
        ("'ab'::char(4)::padded = 'ab'::text", Some(true)),
        ("'ab'::char(4)::padded = 'ab  '::text", Some(false)),
        ("'ab '::varchar(4)::short_text = 'ab'::char(3)", Some(true)),
        ("'ab'::char(4)::padded = 'ab'::name", Some(true)),
        ("'ab'::char(4)::padded < 'b'::varchar", None),
        ("nullif('ab'::char(4)::padded, 'ab '::varchar) IS NULL", Some(true)),
        ("nullif('ab '::varchar, 'ab'::char(4)::padded) IS NULL", Some(true)),
        ("dc = v", None),
        ("dc = x", None),
        ("dv = c5", None),
        ("dc = n", None),
        ("key = other_key", None),
        ("clock = span", None),
        ("moment <= zoned", None),
        ("body = document", None),
    ] {
        let compared =
            evaluate(&parse(sql), &PostgreSqlDialect {}, &mut context, &Guarantees::new())
                .expect("the columns resolve");
        if let Some(expected) = expected {
            assert_eq!(compared.constant(), Some(&PgValue::Boolean(expected)), "{sql}");
            continue;
        }
        assert_eq!(compared.raises(), Raises::Never, "{sql}");
        assert!(compared.may_be_true() && compared.may_be_false(), "{sql}");
    }
}

/// PostgreSQL compares the inputs of `GREATEST`, `LEAST` and `NULLIF`, which
/// fails where their implicit collations conflict, and those of `COALESCE`
/// never.
#[test]
fn only_conflicting_collations_raise() {
    let mut context = table();
    let posix = TextRules { collation: Collation::Named(1), ..TextRules::C };
    context.collations.push(("C".to_string(), TextRules::C));
    for (name, rules) in [("p", posix), ("c", TextRules::C), ("u", TextRules::UNKNOWN)] {
        let text = column(Type::Builtin(TEXT), true).with_collation(rules);
        context.columns.push((name.to_string(), text));
    }
    let indeterminate = Raises::Only(pg::INDETERMINATE_COLLATION);
    for (inputs, raises) in [
        ("n, x", Raises::Never),
        ("x, n", Raises::Never),
        ("n, c", Raises::Never),
        ("x, p", Raises::Never),
        ("n, p", indeterminate),
        ("p, n", indeterminate),
        ("n, u", indeterminate),
        ("n, p COLLATE \"C\"", Raises::Never),
    ] {
        for (call, raises) in [
            ("greatest", raises),
            ("least", raises),
            ("nullif", raises),
            ("coalesce", Raises::Never),
        ] {
            let sql = format!("{call}({inputs})");
            let read =
                evaluate(&parse(&sql), &PostgreSqlDialect {}, &mut context, &Guarantees::new())
                    .expect("the columns resolve");
            assert_eq!(read.raises(), raises, "{sql}");
        }
    }
}
