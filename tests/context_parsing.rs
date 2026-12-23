//! A context hands on what PostgreSQL raises while it parses, both from the
//! values it converts and from the expressions it answers.
use core::convert::Infallible;

use sqlparser::{
    ast::{Expr, Function},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    Callee, Coercion, CoercionStep, Context, Evaluation, Guarantees, Parsing, Raises, Resolved,
    Type, Unlisted, Values, coerce, evaluate, sql_values::postgres::BuiltinType, sqlstate::pg,
};

const BIGINT: Type = Type::Builtin(BuiltinType::Bigint);

/// Answers `ARRAY(query)` as an `integer[]` whose query raises `parsing`
/// while PostgreSQL parses it.
#[derive(Default)]
struct Arrays {
    parsing: Parsing,
}

fn column(ty: BuiltinType) -> Evaluation {
    Evaluation::new(Type::Builtin(ty), true, Raises::Never, Values::Unlisted(Unlisted::any()))
}

impl Context for Arrays {
    type Reference = String;
    type Type = Infallible;
    type Operator = Infallible;
    type Function = Infallible;
    type Cast = Infallible;
    type OperatorFamily = Infallible;
    type Error = Infallible;

    fn reference(&mut self, name: &Expr) -> Result<Option<Resolved<String>>, Infallible> {
        let reference = name.to_string();
        let ty = if reference == "title" { BuiltinType::Text } else { BuiltinType::Integer };
        Ok(Some(Resolved { reference, evaluation: column(ty) }))
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee>, Infallible> {
        Ok(Vec::new())
    }

    fn expression(&mut self, expression: &Expr) -> Result<Option<Evaluation>, Infallible> {
        let array = matches!(expression, Expr::Function(call) if call.name.to_string() == "ARRAY");
        Ok(array.then(|| column(BuiltinType::IntegerArray).with_parsing(self.parsing.clone())))
    }
}

fn read(parsing: Parsing, sql: &str) -> Evaluation {
    let dialect = &PostgreSqlDialect {};
    let expression = Parser::new(dialect).try_with_sql(sql).unwrap().parse_expr().unwrap();
    evaluate(&expression, dialect, &mut Arrays { parsing }, &Guarantees::new()).unwrap()
}

fn to_bigint(value: Evaluation) -> Evaluation {
    let steps = vec![CoercionStep::LiteralInput { type_name: BIGINT }];
    coerce(&mut Arrays::default(), value, &Coercion { target: BIGINT, steps }).unwrap()
}

fn assert_refused(evaluation: &Evaluation, message: &str) {
    assert_eq!(
        (evaluation.parse_refusal(), evaluation.parse_refusal_message()),
        (Some(Raises::Only(pg::INVALID_TEXT_REPRESENTATION)), Some(message)),
    );
    assert!(evaluation.always_raises());
}

#[test]
fn a_conversion_refuses_the_literal_its_type_cannot_read() {
    let refused = to_bigint(read(Parsing::default(), "'x'"));
    assert_refused(&refused, "invalid input syntax for type bigint: \"x\"");
    assert_eq!(refused.ty(), Some(&BIGINT));

    let accepted = to_bigint(read(Parsing::default(), "'7'"));
    assert_eq!(accepted.parsing(), &Parsing::default());
    assert!(accepted.constant().is_some());
}

/// Converting a value keeps the refusal it already carries.
#[test]
fn a_conversion_keeps_the_refusal_of_its_input() {
    let refused = to_bigint(read(Parsing::default(), "CAST('x' AS INTEGER)"));
    assert_refused(&refused, "invalid input syntax for type integer: \"x\"");
}

/// PostgreSQL 18 parses `ARRAY(SELECT project_id FROM m WHERE project_id =
/// 'x')` before the operator around it and before what follows it.
#[test]
fn an_answered_expression_refuses_before_what_surrounds_it() {
    let refused = read(Parsing::default(), "CAST('x' AS INTEGER)");
    for sql in [
        "title = ANY (ARRAY(SELECT project_id FROM m WHERE project_id = 'x'))",
        "ARRAY(SELECT project_id FROM m WHERE project_id = 'x') IS NULL OR title = project_id",
    ] {
        let evaluation = read(refused.parsing().clone(), sql);
        assert_refused(&evaluation, "invalid input syntax for type integer: \"x\"");
    }
    let accepted = read(Parsing::default(), "id = ANY (ARRAY(SELECT project_id FROM m))");
    assert_eq!(accepted.parse_refusal(), None);
}
