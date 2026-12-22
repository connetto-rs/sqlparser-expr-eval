# sqlparser-expr-eval

[![CI](https://github.com/connetto-rs/sqlparser-expr-eval/actions/workflows/ci.yml/badge.svg)](https://github.com/connetto-rs/sqlparser-expr-eval/actions/workflows/ci.yml)
[![codecov](https://codecov.io/gh/connetto-rs/sqlparser-expr-eval/graph/badge.svg)](https://codecov.io/gh/connetto-rs/sqlparser-expr-eval)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](https://github.com/connetto-rs/sqlparser-expr-eval/blob/main/LICENSE)
[![crates.io](https://img.shields.io/crates/v/sqlparser-expr-eval.svg)](https://crates.io/crates/sqlparser-expr-eval)
[![docs.rs](https://docs.rs/sqlparser-expr-eval/badge.svg)](https://docs.rs/sqlparser-expr-eval)

Reads a [`sqlparser`](https://docs.rs/sqlparser) expression into what it can evaluate to over every row: whether it can be `NULL`, which values it can take, and whether it can raise. Every answer over-approximates, so unknown is always a safe answer. [`answerability`] tells whether every binding of the references settles the expression to one value, `NULL` or a raise, and names the nodes that may stay open. Values and their PostgreSQL rules come from [`sql-values`](https://docs.rs/sql-values), re-exported as [`sql_values`]. The crate is `no_std`, needing only `alloc`.

A [`Context`] resolves columns, calls, collations, domain checks and subqueries. [`builtin_type`] resolves PostgreSQL type syntax to a [`BuiltinType`](sql_values::postgres::BuiltinType) with its modifiers, and [`builtin_data_type`] builds the one node PostgreSQL prints for it. [`Type`] preserves built-in identities and caller-owned catalog handles, while [`ScalarType`] exposes evaluation categories.

[`PreparedComparison`] resolves a comparison operator against two operand types once, then answers what PostgreSQL gives for each pair of borrowed [`PgValueRef`](sql_values::postgres::PgValueRef)s without a [`Context`], and [`PreparedMembership`] does the same for `IN` and `ANY`/`ALL` over a constant list. Both also answer a whole [`PgColumnRef`](sql_values::postgres::PgColumnRef) in one call.

[`infer_units`] reads the unit of measure of every number an expression reads and computes, from the units a [`Units`] context gives its references and the [`UnitAlgebra`] it computes with. It reports each comparison or sum of numbers in different units with the node and both units, and lists the pairs of references that operators compare or add.

```rust
use sqlparser::{
    ast::{Expr, Function, FunctionArguments, Ident, ObjectName, ObjectNamePart},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    Callee, Context, Evaluation, Guarantees, Outcomes, Raises, Resolved, Type, Unlisted, Values,
    evaluate, implied,
    sql_values::postgres::BuiltinType,
};

/// `id INT NOT NULL` and `note TEXT`.
struct Teams;

impl Context for Teams {
    type Type = core::convert::Infallible;
    type Reference = &'static str;
    type Operator = core::convert::Infallible;
    type Function = core::convert::Infallible;
    type Cast = core::convert::Infallible;
    type OperatorFamily = core::convert::Infallible;
    type Error = core::convert::Infallible;

    fn reference(&mut self, expression: &Expr) -> Result<Option<Resolved<&'static str>>, Self::Error> {
        let Expr::Identifier(name) = expression else { return Ok(None) };
        let (reference, ty, null) = match name.value.as_str() {
            "id" => ("id", Type::Builtin(BuiltinType::Integer), false),
            "note" => ("note", Type::Builtin(BuiltinType::Text), true),
            _ => return Ok(None),
        };
        let evaluation = Evaluation::new(ty, null, Raises::Never, Values::Unlisted(Unlisted::any()));
        Ok(Some(Resolved { reference, evaluation }))
    }

    fn callees(&mut self, _call: &Function) -> Result<Vec<Callee>, Self::Error> {
        Ok(Vec::new())
    }
}

let dialect = PostgreSqlDialect {};
let parse = |sql: &str| Parser::new(&dialect).try_with_sql(sql)?.parse_expr();
let read = |sql: &str| {
    let Ok(evaluation) = evaluate(&parse(sql)?, &dialect, &mut Teams, &Guarantees::new());
    Ok::<_, sqlparser::parser::ParserError>(evaluation)
};

assert!(!read("id NOT IN (1, NULL)")?.may_be_true());
assert!(read("note = NULL")?.is_always_null());
assert!(read("2147483647 + 1")?.always_raises());
assert_eq!(read("2147483647 + 1")?.raises_message(), Some("integer out of range"));
assert_eq!(
    read("id = 'abc'")?.parse_refusal_message(),
    Some("invalid input syntax for type integer: \"abc\""),
);
assert_eq!(read("7.0 / 2")?.constant().map(ToString::to_string).as_deref(), Some("3.5000000000000000"));

let Ok(guarantees) = implied(
    &parse("note IN ('read', 'write')")?,
    Outcomes::TRUE,
    &dialect,
    &mut Teams,
    &Guarantees::new(),
);
let note = guarantees.reference(&"note").expect("the condition restricts note");
assert!(!note.may_be_null());
assert!(matches!(note.values(), Values::Listed(listed) if listed.len() == 2));

// A name the scope does not hold and a call it does not declare admit nothing.
let mut scope = Teams;
assert!(scope
    .reference(&Expr::Identifier(Ident::new("other")))
    .unwrap()
    .is_none());
assert!(scope.callees(&Function {
    name: ObjectName(vec![ObjectNamePart::Identifier(Ident::new("length"))]),
    uses_odbc_syntax: false,
    parameters: FunctionArguments::None,
    args: FunctionArguments::None,
    within_group: vec![],
    filter: None,
    keep: None,
    null_treatment: None,
    over: None,
})
.unwrap()
.is_empty());
# Ok::<(), sqlparser::parser::ParserError>(())
```

Under [`PostgreSqlDialect`](sqlparser::dialect::PostgreSqlDialect) the evaluator folds with PostgreSQL's literal typing, overflow, numeric scale, casts and built-ins. Every other dialect keeps only what every dialect shares, three-valued logic and `NULL` propagation, and leaves values unknown. The evaluator takes the dialect as a `&dyn EvalDialect<C>`, so it is compiled once per context however many dialects a program chooses from at run time, as in this engine that runs a query under PostgreSQL or the generic reading:

```rust
use sqlparser::{
    ast::{Expr, Function},
    dialect::{GenericDialect, PostgreSqlDialect},
    parser::Parser,
};
use sqlparser_expr_eval::{Callee, Context, EvalDialect, Guarantees, Resolved, Type, evaluate};

/// A query with no columns of its own.
struct Empty;
impl Context for Empty {
    type Type = core::convert::Infallible;
    type Reference = ();
    type Operator = core::convert::Infallible;
    type Function = core::convert::Infallible;
    type Cast = core::convert::Infallible;
    type OperatorFamily = core::convert::Infallible;
    type Error = sqlparser::parser::ParserError;
    fn reference(&mut self, _expression: &Expr) -> Result<Option<Resolved<()>>, Self::Error> {
        Ok(None)
    }
    fn callees(&mut self, _call: &Function) -> Result<Vec<Callee>, Self::Error> {
        Ok(Vec::new())
    }
}

/// The dialect of the engine a query runs under.
fn engine(name: &str) -> &'static dyn EvalDialect<Empty> {
    match name {
        "postgres" => &PostgreSqlDialect {},
        _ => &GenericDialect,
    }
}

let parse = |sql: &str| Parser::new(&GenericDialect).try_with_sql(sql)?.parse_expr();
let postgres = |sql: &str| evaluate(&parse(sql)?, engine("postgres"), &mut Empty, &Guarantees::new());
let generic = |sql: &str| evaluate(&parse(sql)?, engine("generic"), &mut Empty, &Guarantees::new());
// The same expressions, read under the two engines.
assert!(postgres("2147483647 + 1")?.always_raises());
assert!(generic("1 + 2")?.may_raise());
assert!(postgres("1 = 1")?.may_be_true());
assert!(generic("1 = 1")?.may_be_true());
assert_eq!(postgres("'a' || 'b'")?.constant().map(ToString::to_string).as_deref(), Some("ab"));
assert!(!generic("'a' || 'b'")?.may_raise());
assert!(!postgres("'ab' ~ '^a'")?.may_raise());
assert!(generic("'ab' ~ '^a'")?.may_raise());
assert_eq!(postgres("+1")?.constant().map(ToString::to_string).as_deref(), Some("1"));
assert!(!generic("+1")?.may_be_null());
assert!(postgres("1::text")?.ty() == Some(&Type::Builtin(sqlparser_expr_eval::sql_values::postgres::BuiltinType::Text)));
assert!(generic("1::text")?.ty() == Some(&Type::Builtin(sqlparser_expr_eval::sql_values::postgres::BuiltinType::Text)));
assert!(!postgres("coalesce(1)")?.may_be_null());
assert!(generic("coalesce(1)")?.may_be_null());
assert!(postgres("1 = NULL")?.is_always_null());
assert!(generic("1 = NULL")?.is_always_null());
let open = postgres("x = 1")?;
assert!(open.may_be_null());
assert!(generic("x = 1")?.may_be_null());

# Ok::<(), sqlparser::parser::ParserError>(())
```
