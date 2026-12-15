//! A prepared comparison applied to a whole column against a constant, and a
//! prepared membership applied to a whole column, reported per value.
#![expect(
    clippy::expect_used,
    clippy::panic,
    reason = "a benchmark whose comparison or values fail to build measures nothing"
)]

use core::hint::black_box;

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use sqlparser_expr_eval::{
    ComparisonOperator, PreparedComparison, PreparedMembership, Quantifier, TextRules, Truth, Type,
    sql_values::postgres::{BuiltinType, PgColumnRef, PgTextColumn, PgUuid, PgValue, PgValueRef},
};

#[path = "../tests/common/mod.rs"]
#[expect(dead_code, reason = "the comparisons read no expression")]
mod common;

const CELLS: usize = 1024;

fn prepared(
    ty: BuiltinType,
    collation: TextRules,
    operator: ComparisonOperator,
) -> PreparedComparison {
    let ty = Type::Builtin(ty);
    PreparedComparison::new(
        &ty,
        collation,
        operator,
        &ty,
        collation,
        &common::Ctx::with_columns(Vec::new()),
    )
    .expect("the type compares with itself")
}

/// Measures `apply_column` under `=` and `<` between values of `ty` under
/// `collation`, the column against `constant`, every seventh value `NULL`.
fn measure(
    criterion: &mut Criterion,
    name: &str,
    ty: BuiltinType,
    collation: TextRules,
    column: &PgColumnRef<'_>,
    constant: &PgValueRef<'_>,
) {
    let mut group = criterion.benchmark_group("prepared/apply_column");
    group.throughput(Throughput::Elements(
        u64::try_from(column.len()).expect("a column length fits in u64"),
    ));
    let nulls: Vec<_> = (0..column.len()).map(|index| index % 7 == 0).collect();
    let mut out = vec![Truth::Undecided; column.len()];
    for (symbol, operator) in [("=", ComparisonOperator::Eq), ("<", ComparisonOperator::Lt)] {
        let comparison = prepared(ty, collation, operator);
        group.bench_with_input(
            BenchmarkId::new(name, symbol),
            &comparison,
            |bencher, comparison| {
                bencher.iter(|| {
                    comparison.apply_column(
                        black_box(column),
                        black_box(Some(&nulls)),
                        black_box(Some(constant)),
                        &mut out,
                    );
                    black_box(&out);
                });
            },
        );
    }
    group.finish();
}

fn keys() -> impl Iterator<Item = i64> {
    (0..CELLS).map(|index| i64::try_from(index % 97).expect("a small key"))
}

fn apply_column(criterion: &mut Criterion) {
    let integers: Vec<_> = keys().collect();
    measure(
        criterion,
        "integer",
        BuiltinType::Integer,
        TextRules::DEFAULT,
        &PgColumnRef::Integer(&integers),
        &PgValueRef::Integer(48),
    );

    let mut texts = PgTextColumn::new();
    for key in keys() {
        texts.push(&format!("org-{key}")).expect("a small column");
    }
    measure(
        criterion,
        "text/C",
        BuiltinType::Text,
        TextRules::C,
        &PgColumnRef::Text(texts.as_texts()),
        &PgValueRef::Text("org-48"),
    );

    let uuid = |key| PgUuid::parse(&format!("8f14e45f-ceea-467f-a0e6-{key:012x}")).expect("a uuid");
    let uuids: Vec<_> = keys().map(uuid).collect();
    measure(
        criterion,
        "uuid",
        BuiltinType::Uuid,
        TextRules::DEFAULT,
        &PgColumnRef::Uuid(&uuids),
        &PgValueRef::Uuid(uuid(48)),
    );
}

/// Measures `integer IN (...)` and `integer NOT IN (...)` over four
/// elements, applied to a whole column.
fn membership(criterion: &mut Criterion) {
    let mut group = criterion.benchmark_group("prepared/membership_column");
    group.throughput(Throughput::Elements(
        u64::try_from(CELLS).expect("a column length fits in u64"),
    ));
    let integers: Vec<_> = keys().collect();
    let column = PgColumnRef::Integer(&integers);
    let mut out = vec![Truth::Undecided; CELLS];
    for (name, operator, quantifier) in [
        ("integer/IN", ComparisonOperator::Eq, Quantifier::Any),
        ("integer/NOT IN", ComparisonOperator::NotEq, Quantifier::All),
    ] {
        let membership = PreparedMembership::new(
            prepared(BuiltinType::Integer, TextRules::DEFAULT, operator),
            quantifier,
            [3, 17, 48, 90].map(|element| Some(PgValue::Integer(element))),
        );
        group.bench_with_input(BenchmarkId::from_parameter(name), &membership, |bencher, list| {
            bencher.iter(|| {
                list.apply_column(black_box(&column), None, &mut out);
                black_box(&out);
            });
        });
    }
    group.finish();
}

criterion_group!(benches, apply_column, membership);
criterion_main!(benches);
