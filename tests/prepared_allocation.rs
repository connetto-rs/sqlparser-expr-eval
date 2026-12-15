//! A prepared comparison applied to borrowed values allocates nothing.

use core::{
    alloc::{GlobalAlloc, Layout},
    cell::Cell,
    hint::black_box,
};
use std::alloc::System;

use sqlparser_expr_eval::{
    ComparisonOperator, PreparedComparison, PreparedMembership, Quantifier, TextRules, Truth, Type,
    sql_values::postgres::{
        BuiltinType, PgArray, PgBpchar, PgColumnRef, PgJsonb, PgNumeric, PgTextColumn, PgValue,
        PgValueRef,
    },
};

#[expect(dead_code, reason = "the comparisons read no expression")]
mod common;

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

/// The allocations the calling thread made, so tests running beside it
/// count none of theirs.
fn allocations() -> usize {
    ALLOCATIONS.with(Cell::get)
}

struct Counting;

// SAFETY: every allocation and deallocation goes to `System` unchanged, so
// `System`'s guarantees hold, and the counter is a const-initialised
// thread-local that never allocates and is skipped once destroyed.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
        // SAFETY: forwarding the unchanged layout to the system allocator.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: forwarding the unchanged pointer and layout to the system
        // allocator.
        unsafe { System.dealloc(pointer, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

fn prepared(
    left: BuiltinType,
    collation: TextRules,
    operator: ComparisonOperator,
    right: BuiltinType,
) -> PreparedComparison {
    PreparedComparison::new(
        &Type::Builtin(left),
        collation,
        operator,
        &Type::Builtin(right),
        collation,
        &common::Ctx::with_columns(Vec::new()),
    )
    .unwrap_or_else(|| panic!("{left:?} {operator:?} {right:?} is a comparison"))
}

#[test]
fn applying_to_borrowed_values_allocates_nothing() {
    use ComparisonOperator::{Eq, Lt};
    let numeric = |text| PgNumeric::parse(text).expect("a numeric");
    let jsonb = |text| PgJsonb::parse(text).expect("a jsonb");
    let integers = |values: &[i64]| {
        PgArray::new(values.iter().map(|value| Some(PgValue::Integer(*value))).collect())
    };
    let (one, one_point_zero) = (numeric("1"), numeric("1.0"));
    let (object, spaced_object) =
        (jsonb(r#"{"a": 1, "b": [true]}"#), jsonb(r#"{"b":[true],"a":1}"#));
    let (pair, same_pair) = (integers(&[1, 2]), integers(&[1, 2]));
    let row = String::from("alice  bob");
    let comparisons = [
        (BuiltinType::Text, TextRules::DEFAULT, Eq, BuiltinType::Text),
        (BuiltinType::Text, TextRules::C, Lt, BuiltinType::Text),
        (BuiltinType::Bpchar(None), TextRules::DEFAULT, Eq, BuiltinType::Bpchar(None)),
        (BuiltinType::Numeric(None), TextRules::DEFAULT, Eq, BuiltinType::Numeric(None)),
        (BuiltinType::Integer, TextRules::DEFAULT, Eq, BuiltinType::Numeric(None)),
        (BuiltinType::Jsonb, TextRules::DEFAULT, Eq, BuiltinType::Jsonb),
        (BuiltinType::Bytea, TextRules::DEFAULT, Lt, BuiltinType::Bytea),
        (BuiltinType::IntegerArray, TextRules::DEFAULT, Eq, BuiltinType::IntegerArray),
    ]
    .map(|(left, collation, operator, right)| prepared(left, collation, operator, right));
    let membership = PreparedMembership::new(
        comparisons[0].clone(),
        Quantifier::Any,
        ["carol", "alice"].map(|name| Some(PgValue::Text(name.into()))),
    );
    let pairs = [
        (PgValueRef::Text(&row[..5]), PgValueRef::Text("alice")),
        (PgValueRef::Text(&row[..5]), PgValueRef::Text(&row[7..])),
        (PgValueRef::Bpchar(PgBpchar::new(&row[..7])), PgValueRef::Bpchar(PgBpchar::new("alice"))),
        (PgValueRef::Numeric(&one), PgValueRef::Numeric(&one_point_zero)),
        (PgValueRef::Integer(1), PgValueRef::Numeric(&one_point_zero)),
        (PgValueRef::Jsonb(&object), PgValueRef::Jsonb(&spaced_object)),
        (PgValueRef::Bytea(&row.as_bytes()[..1]), PgValueRef::Bytea(row.as_bytes())),
        (PgValueRef::Array(&pair), PgValueRef::Array(&same_pair)),
    ];
    let mut truths = Vec::with_capacity(pairs.len() + 1);
    let before = allocations();
    for (comparison, (left, right)) in comparisons.iter().zip(pairs) {
        truths.push(comparison.apply(black_box(Some(&left)), black_box(Some(&right))));
    }
    truths.push(membership.apply(black_box(Some(&PgValueRef::Text(&row[..5])))));
    let allocated = allocations() - before;
    assert_eq!(allocated, 0, "{truths:?}");
    assert!(truths.iter().all(|truth| *truth == Truth::True), "{truths:?}");
}

#[test]
fn applying_to_columns_allocates_nothing() {
    let integer = prepared(
        BuiltinType::Integer,
        TextRules::DEFAULT,
        ComparisonOperator::Lt,
        BuiltinType::Integer,
    );
    let text = prepared(BuiltinType::Text, TextRules::C, ComparisonOperator::Eq, BuiltinType::Text);
    let membership = PreparedMembership::new(
        text.clone(),
        Quantifier::Any,
        ["carol", "alice"].map(|name| Some(PgValue::Text(name.into()))),
    );
    let integers = [1, 5, 9];
    let mut names = PgTextColumn::new();
    for name in ["alice", "bob", "alice"] {
        names.push(name).expect("a small column");
    }
    let (integers, names) = (PgColumnRef::Integer(&integers), PgColumnRef::Text(names.as_texts()));
    let nulls = [false, true, false];
    let mut truths = [[Truth::Undecided; 3]; 4];
    let before = allocations();
    integer.apply_column(
        black_box(&integers),
        Some(&nulls),
        Some(&PgValueRef::Integer(6)),
        &mut truths[0],
    );
    integer.apply_columns(black_box(&integers), None, &integers, Some(&nulls), &mut truths[1]);
    text.apply_column(black_box(&names), None, Some(&PgValueRef::Text("alice")), &mut truths[2]);
    membership.apply_column(black_box(&names), Some(&nulls), &mut truths[3]);
    let allocated = allocations() - before;
    assert_eq!(allocated, 0, "{truths:?}");
    let (yes, no, null) = (Truth::True, Truth::False, Truth::Null);
    assert_eq!(truths, [[yes, null, no], [no, null, no], [yes, no, yes], [yes, null, yes]]);
}
