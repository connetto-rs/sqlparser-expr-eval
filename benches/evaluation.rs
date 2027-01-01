//! The forward and backward passes over PostgreSQL expressions that grow in
//! the shapes real conditions take.
#![expect(
    clippy::expect_used,
    clippy::panic,
    reason = "a benchmark whose input fails to parse or resolve measures nothing"
)]

use core::hint::black_box;

use criterion::{BenchmarkId, Criterion, criterion_group, criterion_main};
use sqlparser::dialect::PostgreSqlDialect;
use sqlparser_expr_eval::{
    Builtin, Evaluation, EvaluationSettings, Guarantees, Outcomes, Subject, Type, evaluate,
    evaluate_with_facts, implied, sql_values::postgres::BuiltinType,
};

#[path = "../tests/common/mod.rs"]
mod common;

use common::{Ctx, builtin_callee, column, parse};

const INTEGER: Type<String> = Type::Builtin(BuiltinType::Integer);
const TEXT: Type<String> = Type::Builtin(BuiltinType::Text);

/// The sizes an expression whose cost grows linearly is measured at.
const LINEAR: &[usize] = &[8, 64, 512];
/// The sizes an expression whose cost grows faster is measured at, kept
/// small enough for one run to finish in minutes.
const STEEP: &[usize] = &[8, 16, 32, 64];

/// A context with a nullable integer `x`, a nullable text `s`, the integers
/// `c0` to `c{count - 1}`, nullable when `nullable`, and the text built-ins.
fn context(count: usize, nullable: bool) -> Ctx {
    let mut columns = vec![("x".into(), column(INTEGER, true)), ("s".into(), column(TEXT, true))];
    columns.extend((0..count).map(|index| (format!("c{index}"), column(INTEGER, nullable))));
    Ctx::with_columns(columns)
        .with_callee("length", builtin_callee(Builtin::Length, INTEGER))
        .with_callee("lower", builtin_callee(Builtin::Lower, TEXT))
}

/// The `size` terms `term(0)` to `term(size - 1)` joined by `separator`.
fn joined(size: usize, separator: &str, term: impl Fn(usize) -> String) -> String {
    (0..size).map(term).collect::<Vec<_>>().join(separator)
}

/// Measures `evaluate` on each expression of `group`, built from each of
/// `sizes`.
fn forward_group(
    criterion: &mut Criterion,
    group: &str,
    sizes: &[usize],
    sql: impl Fn(usize) -> String,
) {
    let mut group = criterion.benchmark_group(group);
    for &size in sizes {
        let expression = parse(&sql(size));
        let mut context = context(0, false);
        let guarantees = Guarantees::new();
        group.bench_with_input(
            BenchmarkId::from_parameter(size),
            &expression,
            |bencher, expression| {
                bencher.iter(|| {
                    evaluate(
                        black_box(expression),
                        &PostgreSqlDialect {},
                        &mut context,
                        &guarantees,
                    )
                    .expect("the context resolves")
                });
            },
        );
    }
    group.finish();
}

fn or_chain(criterion: &mut Criterion) {
    forward_group(criterion, "forward/or_chain", STEEP, |size| {
        joined(size, " OR ", |index| format!("x = {index}"))
    });
}

fn in_list(criterion: &mut Criterion) {
    forward_group(criterion, "forward/in_list", LINEAR, |size| {
        format!("x IN ({})", joined(size, ", ", |index| index.to_string()))
    });
}

fn case_branches(criterion: &mut Criterion) {
    forward_group(criterion, "forward/case", STEEP, |size| {
        format!(
            "CASE {} ELSE NULL END",
            joined(size, " ", |index| format!("WHEN x = {index} THEN 'v{index}'"))
        )
    });
}

fn arithmetic_fold(criterion: &mut Criterion) {
    forward_group(criterion, "forward/arithmetic", LINEAR, |size| {
        format!("{} > x", joined(size, " + ", |index| format!("{index} * 3")))
    });
}

fn text_calls(criterion: &mut Criterion) {
    forward_group(criterion, "forward/text_calls", LINEAR, |size| {
        joined(size, " AND ", |index| {
            format!("(lower(s) = 'v{index}' OR length(s) < {index} OR s LIKE 'v{index}%')")
        })
    });
}

fn node_facts(criterion: &mut Criterion) {
    for (name, sql) in [
        ("facts/and_or", joined(8, " OR ", |index| format!("x = {index}"))),
        (
            "facts/text_calls",
            joined(8, " AND ", |index| {
                format!("(lower(s) = 'v{index}' OR length(s) < {index} OR s LIKE 'v{index}%')")
            }),
        ),
    ] {
        let expression = parse(&sql);
        let mut context = context(0, false);
        let guarantees = Guarantees::new();
        let mut counted =
            CountedContext { context: self::context(0, false), references: 0, callees: 0 };
        evaluate_with_facts(
            &expression,
            &PostgreSqlDialect {},
            &mut counted,
            &guarantees,
            EvaluationSettings::default(),
        )
        .expect("the context resolves");
        eprintln!(
            "{name} metadata lookups, references {}, callees {}",
            counted.references, counted.callees,
        );
        criterion.bench_function(name, |bencher| {
            bencher.iter(|| {
                evaluate_with_facts(
                    black_box(&expression),
                    &PostgreSqlDialect {},
                    &mut context,
                    &guarantees,
                    EvaluationSettings::default(),
                )
                .expect("the context resolves")
            });
        });
    }
}

/// Measures `implied` taking `outcomes` for each expression of `group`,
/// built from each of `sizes` over a context holding that many integer
/// columns, nullable when `nullable`.
fn backward_group(
    criterion: &mut Criterion,
    group: &str,
    sizes: &[usize],
    (outcomes, nullable): (Outcomes, bool),
    sql: impl Fn(usize) -> String,
) {
    let mut group = criterion.benchmark_group(group);
    for &size in sizes {
        let expression = parse(&sql(size));
        let mut context = context(size + 1, nullable);
        let guarantees = Guarantees::new();
        group.bench_with_input(
            BenchmarkId::from_parameter(size),
            &expression,
            |bencher, expression| {
                bencher.iter(|| {
                    implied(
                        black_box(expression),
                        outcomes,
                        &PostgreSqlDialect {},
                        &mut context,
                        &guarantees,
                    )
                    .expect("the context resolves")
                });
            },
        );
    }
    group.finish();
}

fn relation_chain(criterion: &mut Criterion) {
    backward_group(criterion, "backward/relation_chain", STEEP, (Outcomes::TRUE, false), |size| {
        joined(size, " AND ", |index| format!("c{index} < c{}", index + 1))
    });
}

fn bounds(criterion: &mut Criterion) {
    backward_group(criterion, "backward/bounds", STEEP, (Outcomes::TRUE, false), |size| {
        joined(size, " AND ", |index| format!("c{index} BETWEEN {index} AND {}", index + 10))
    });
}

fn disjoint_values(criterion: &mut Criterion) {
    backward_group(
        criterion,
        "backward/or_of_equalities",
        LINEAR,
        (Outcomes::TRUE, false),
        |size| joined(size, " OR ", |index| format!("(x = {index} AND c{index} IS NOT NULL)")),
    );
}

/// Measures `implied` taking `NOT_FALSE`, as a check holds, on the
/// disjunction of two conjunctions of `size` terms over nullable columns,
/// each term built by `term` from its column and whether it stands in the
/// first conjunction.
fn disjoint_conjunctions(
    criterion: &mut Criterion,
    group: &str,
    term: impl Fn(usize, bool) -> String,
) {
    backward_group(criterion, group, &[2, 4, 8], (Outcomes::NOT_FALSE, true), |size| {
        format!(
            "({}) OR ({})",
            joined(size, " AND ", |index| term(index, true)),
            joined(size, " AND ", |index| term(index, false))
        )
    });
}

fn null_pairs(criterion: &mut Criterion) {
    disjoint_conjunctions(criterion, "backward/null_pairs", |index, first| {
        format!("c{index} IS {}NULL", if first { "" } else { "NOT " })
    });
}

fn sign_pairs(criterion: &mut Criterion) {
    disjoint_conjunctions(criterion, "backward/sign_pairs", |index, first| {
        format!("c{index} {} 0", if first { ">" } else { "<" })
    });
}

/// Measures `combine` on two sides narrowed from the same guarantees about
/// `size` expressions `sql` writes, those of `null` held `NULL`, where each
/// side holds one more expression `NULL`.
fn combined_group(
    criterion: &mut Criterion,
    group: &str,
    combine: impl Fn(
        &Guarantees<String, String>,
        &Guarantees<String, String>,
    ) -> Guarantees<String, String>,
    null: impl Fn(usize) -> bool,
    sql: impl Fn(usize) -> String,
) {
    let subject = |index: usize| {
        Subject::<String>::Expression { expression: parse(&sql(index)), references: Vec::new() }
    };
    let mut group = criterion.benchmark_group(group);
    for &size in LINEAR {
        let mut shared = Guarantees::<String, String>::new();
        for index in 0..size {
            let evaluation =
                if null(index) { Evaluation::null(TEXT) } else { Evaluation::unknown(TEXT) };
            shared.restrict(subject(index), evaluation);
        }
        let [left, right] = [1, 3].map(|index| {
            let mut side = shared.clone();
            side.restrict(subject(index), Evaluation::null(TEXT));
            side
        });
        group.bench_function(BenchmarkId::from_parameter(size), |bencher| {
            bencher.iter(|| combine(black_box(&left), black_box(&right)));
        });
    }
    group.finish();
}

/// Measures joining sides sharing many small expressions held `NULL`.
fn join_shared(criterion: &mut Criterion) {
    combined_group(
        criterion,
        "guarantees/join_shared",
        Guarantees::join,
        |index| index % 2 == 0,
        |index| format!("current_setting('app.setting_{index:03}')"),
    );
}

/// Measures joining sides sharing large expressions that differ only at their
/// end, none held `NULL`.
fn join_large(criterion: &mut Criterion) {
    let settings = joined(16, ", ", |index| format!("current_setting('app.setting_{index:03}')"));
    combined_group(
        criterion,
        "guarantees/join_large",
        Guarantees::join,
        |_| false,
        |index| format!("concat({settings}, 'suffix_{index:03}')"),
    );
}

/// Measures meeting sides sharing many small expressions held `NULL`.
fn meet_shared(criterion: &mut Criterion) {
    combined_group(
        criterion,
        "guarantees/meet_shared",
        Guarantees::meet,
        |index| index % 2 == 0,
        |index| format!("current_setting('app.setting_{index:03}')"),
    );
}

/// Measures `implied` taking `NULL` for an `OR` of two terms under guarantees
/// about `size` other expressions.
fn or_under_guarantees(criterion: &mut Criterion) {
    let expression = parse("c0 = 1 OR c1 = 2");
    let mut group = criterion.benchmark_group("backward/or_under_guarantees");
    for &size in LINEAR {
        let mut context = context(2, true);
        let mut guarantees = Guarantees::new();
        for index in 0..size {
            guarantees.restrict(
                Subject::Expression {
                    expression: parse(&format!("current_setting('app.setting_{index:03}')")),
                    references: Vec::new(),
                },
                Evaluation::unknown(TEXT),
            );
        }
        group.bench_function(BenchmarkId::from_parameter(size), |bencher| {
            bencher.iter(|| {
                implied(
                    black_box(&expression),
                    Outcomes::NULL,
                    &PostgreSqlDialect {},
                    &mut context,
                    &guarantees,
                )
                .expect("the context resolves")
            });
        });
    }
    group.finish();
}

struct CountedContext {
    context: Ctx,
    references: usize,
    callees: usize,
}

impl sqlparser_expr_eval::Context for CountedContext {
    type Reference = String;
    type Type = String;
    type Operator = core::convert::Infallible;
    type Function = core::convert::Infallible;
    type Cast = core::convert::Infallible;
    type OperatorFamily = core::convert::Infallible;
    type Error = sqlparser::parser::ParserError;

    fn reference(
        &mut self,
        expression: &sqlparser::ast::Expr,
    ) -> Result<Option<sqlparser_expr_eval::Resolved<String, String>>, Self::Error> {
        self.references += 1;
        self.context.reference(expression)
    }

    fn callees(
        &mut self,
        call: &sqlparser::ast::Function,
    ) -> Result<Vec<sqlparser_expr_eval::Callee<String>>, Self::Error> {
        self.callees += 1;
        self.context.callees(call)
    }
}

criterion_group!(
    benches,
    or_chain,
    in_list,
    case_branches,
    arithmetic_fold,
    text_calls,
    node_facts,
    relation_chain,
    bounds,
    disjoint_values,
    null_pairs,
    sign_pairs,
    join_shared,
    join_large,
    meet_shared,
    or_under_guarantees
);
criterion_main!(benches);
