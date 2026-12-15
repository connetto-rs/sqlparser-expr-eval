//! A prepared comparison applied to a column of values against a constant,
//! and a prepared membership against a constant list.
#![expect(
    clippy::expect_used,
    clippy::panic,
    reason = "a benchmark whose comparison or values fail to build measures nothing"
)]

use core::hint::black_box;

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use sqlparser_expr_eval::{
    ComparisonOperator, PreparedComparison, PreparedMembership, Quantifier, TextRules, Truth, Type,
    sql_values::postgres::{BuiltinType, PgNumeric, PgTimestampTz, PgUuid, PgValue, PgValueRef},
};

#[path = "../tests/common/mod.rs"]
#[expect(dead_code, reason = "the comparisons read no expression")]
mod common;

const CELLS: usize = 1024;

/// Measures `apply` under `=` and `<` between values of `ty` under
/// `collation`, each of `cells` against `constant`.
fn measure(
    criterion: &mut Criterion,
    name: &str,
    ty: BuiltinType,
    collation: TextRules,
    cells: &[PgValueRef<'_>],
    constant: &PgValueRef<'_>,
) {
    let mut group = criterion.benchmark_group("prepared/apply");
    group.throughput(Throughput::Elements(
        u64::try_from(cells.len()).expect("a column length fits in u64"),
    ));
    let ty = Type::Builtin(ty);
    let context = common::Ctx::with_columns(Vec::new());
    for (symbol, operator) in [("=", ComparisonOperator::Eq), ("<", ComparisonOperator::Lt)] {
        let comparison =
            PreparedComparison::new(&ty, collation, operator, &ty, collation, &context)
                .expect("the type compares with itself");
        group.bench_with_input(
            BenchmarkId::new(name, symbol),
            &comparison,
            |bencher, comparison| {
                bencher.iter(|| {
                    cells
                        .iter()
                        .filter(|cell| {
                            comparison.apply(Some(black_box(cell)), Some(black_box(constant)))
                                == Truth::True
                        })
                        .count()
                });
            },
        );
    }
    group.finish();
}

fn apply(criterion: &mut Criterion) {
    let keys = || (0..CELLS).map(|index| index % 97);

    let integers: Vec<_> =
        keys().map(|key| PgValueRef::Integer(i64::try_from(key).expect("a small key"))).collect();
    measure(
        criterion,
        "integer",
        BuiltinType::Integer,
        TextRules::DEFAULT,
        &integers,
        &PgValueRef::Integer(48),
    );

    let numerics: Vec<_> =
        keys().map(|key| PgNumeric::parse(&format!("{key}.25")).expect("a numeric")).collect();
    let numeric_constant = PgNumeric::parse("48.25").expect("a numeric");
    measure(
        criterion,
        "numeric",
        BuiltinType::Numeric(None),
        TextRules::DEFAULT,
        &numerics.iter().map(PgValueRef::Numeric).collect::<Vec<_>>(),
        &PgValueRef::Numeric(&numeric_constant),
    );

    let texts: Vec<_> = keys().map(|key| format!("org-{key}")).collect();
    measure(
        criterion,
        "text/C",
        BuiltinType::Text,
        TextRules::C,
        &texts.iter().map(|text| PgValueRef::Text(text)).collect::<Vec<_>>(),
        &PgValueRef::Text("org-48"),
    );

    let uuid = |key| PgUuid::parse(&format!("8f14e45f-ceea-467f-a0e6-{key:012x}")).expect("a uuid");
    measure(
        criterion,
        "uuid",
        BuiltinType::Uuid,
        TextRules::DEFAULT,
        &keys().map(|key| PgValueRef::Uuid(uuid(key))).collect::<Vec<_>>(),
        &PgValueRef::Uuid(uuid(48)),
    );

    let instant = |key: usize| {
        let seconds = i64::try_from(key).expect("a small key");
        PgTimestampTz::from_pg_micros(seconds * 1_000_000).expect("an instant")
    };
    measure(
        criterion,
        "timestamptz",
        BuiltinType::TimestampTz(None),
        TextRules::DEFAULT,
        &keys().map(|key| PgValueRef::TimestampTz(instant(key))).collect::<Vec<_>>(),
        &PgValueRef::TimestampTz(instant(48)),
    );
}

/// Measures `integer IN (...)` and `integer NOT IN (...)` over four
/// elements, each cell of a column against the list.
fn membership(criterion: &mut Criterion) {
    let mut group = criterion.benchmark_group("prepared/membership");
    group.throughput(Throughput::Elements(
        u64::try_from(CELLS).expect("a column length fits in u64"),
    ));
    let cells: Vec<_> = (0..CELLS)
        .map(|index| PgValueRef::Integer(i64::try_from(index % 97).expect("a small key")))
        .collect();
    let integer = Type::Builtin(BuiltinType::Integer);
    let context = common::Ctx::with_columns(Vec::new());
    for (name, operator, quantifier) in [
        ("integer/IN", ComparisonOperator::Eq, Quantifier::Any),
        ("integer/NOT IN", ComparisonOperator::NotEq, Quantifier::All),
    ] {
        let comparison = PreparedComparison::new(
            &integer,
            TextRules::DEFAULT,
            operator,
            &integer,
            TextRules::DEFAULT,
            &context,
        )
        .expect("integer compares with itself");
        let membership = PreparedMembership::new(
            comparison,
            quantifier,
            [3, 17, 48, 90].map(|element| Some(PgValue::Integer(element))),
        );
        group.bench_with_input(BenchmarkId::from_parameter(name), &membership, |bencher, list| {
            bencher.iter(|| {
                cells.iter().filter(|cell| list.apply(Some(black_box(cell))) == Truth::True).count()
            });
        });
    }
    group.finish();
}

criterion_group!(benches, apply, membership);
criterion_main!(benches);
