//! PostgreSQL parses a `CASE` in the order it is written, and joins its
//! results last.
#![cfg(test)]

use core::convert::Infallible;

use sqlparser::{
    ast::{BinaryOperator, Expr, Function, Value},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    Callee, Coercion, CoercionStep, CommonType, CommonTypeKind, Context, Evaluation, Guarantees,
    OperatorCoercions, OperatorDescription, Raises, Resolved, Type, evaluate,
    sql_values::postgres::BuiltinType,
    sqlstate::{SqlState, pg},
};

/// The catalog of `CREATE TABLE t (id INT PRIMARY KEY, opaque UUID)`, which
/// cannot tell whether PostgreSQL compares `opaque` with another type.
struct Catalog;

fn is_opaque(expression: &Expr) -> bool {
    matches!(expression, Expr::Identifier(name) if name.value == "opaque")
}

/// The type of `expression`, `None` for an untyped literal, for `opaque`
/// and for a name `t` does not hold.
fn type_of(expression: &Expr) -> Option<BuiltinType> {
    match expression {
        Expr::Identifier(name) if name.value == "id" => Some(BuiltinType::Integer),
        Expr::Value(value) => {
            match value.value {
                Value::Number(..) => Some(BuiltinType::Integer),
                Value::Boolean(_) => Some(BuiltinType::Boolean),
                _ => None,
            }
        }
        _ => None,
    }
}

/// `expression` read as `target`, an untyped literal through its input
/// function.
fn conversion(expression: &Expr, target: BuiltinType) -> Coercion<Infallible, Infallible> {
    let target = Type::Builtin(target);
    let literal = matches!(expression, Expr::Value(value) if matches!(value.value, Value::SingleQuotedString(_)));
    let steps = if literal {
        vec![CoercionStep::LiteralInput { type_name: target.clone() }]
    } else {
        Vec::new()
    };
    Coercion { target, steps }
}

/// The tested value and the condition at `position` of the `CASE`
/// `expression`.
fn arm(expression: &Expr, position: usize) -> Option<(&Expr, &Expr)> {
    let Expr::Case { operand: Some(tested), conditions, .. } = expression else { return None };
    Some((tested, &conditions.get(position)?.condition))
}

/// The type a `CASE` compares its tested value under, `text` for an untyped
/// literal.
fn tested_type(tested: &Expr) -> BuiltinType {
    type_of(tested).unwrap_or(BuiltinType::Text)
}

/// Whether PostgreSQL has no `=` for the tested value and a condition.
fn incomparable(tested: &Expr, condition: &Expr) -> bool {
    type_of(condition).is_some_and(|ty| ty != tested_type(tested))
}

impl Context for Catalog {
    type Reference = String;
    type Type = Infallible;
    type Operator = ();
    type Function = Infallible;
    type Cast = Infallible;
    type OperatorFamily = Infallible;
    type Error = Infallible;

    fn has_catalog(&self) -> bool {
        true
    }

    fn reference(&mut self, name: &Expr) -> Result<Option<Resolved<String>>, Infallible> {
        let ty = if is_opaque(name) { Some(BuiltinType::Uuid) } else { type_of(name) };
        Ok(ty.map(|ty| {
            Resolved {
                reference: name.to_string(),
                evaluation: Evaluation::unknown(Type::Builtin(ty)).with_raises(Raises::Never),
            }
        }))
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee>, Infallible> {
        Ok(Vec::new())
    }

    fn parse_refusal(&mut self, expression: &Expr) -> Result<Option<SqlState>, Infallible> {
        Ok(match expression {
            Expr::Identifier(_) => Some(pg::UNDEFINED_COLUMN),
            Expr::Case { conditions, .. } => {
                (0..conditions.len())
                    .filter_map(|position| arm(expression, position))
                    .any(|(tested, condition)| incomparable(tested, condition))
                    .then_some(pg::UNDEFINED_FUNCTION)
            }
            _ => None,
        })
    }

    fn parse_refusal_message(&mut self, expression: &Expr) -> Result<Option<String>, Infallible> {
        Ok(match expression {
            Expr::Identifier(name) => Some(format!("column \"{name}\" does not exist")),
            _ => None,
        })
    }

    fn case_comparison(
        &mut self,
        expression: &Expr,
        position: usize,
    ) -> Result<Option<OperatorCoercions<(), Infallible, Infallible>>, Infallible> {
        let Some((tested, condition)) = arm(expression, position) else { return Ok(None) };
        if incomparable(tested, condition) || is_opaque(condition) {
            return Ok(None);
        }
        let target = tested_type(tested);
        Ok(Some(OperatorCoercions {
            operator: (),
            left: Some(conversion(tested, target)),
            right: Some(conversion(condition, target)),
        }))
    }

    fn operator(
        &mut self,
        (): &(),
    ) -> Result<Option<OperatorDescription<(), Infallible, Infallible, Infallible>>, Infallible>
    {
        Ok(Some(OperatorDescription::builtin(
            BinaryOperator::Eq,
            Type::Builtin(BuiltinType::Boolean),
        )))
    }

    fn common_type(
        &mut self,
        _: CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<CommonType<Infallible, Infallible>>, Infallible> {
        let mut types = inputs.iter().filter_map(|input| type_of(input));
        let target = types.next().unwrap_or(BuiltinType::Text);
        if types.any(|ty| ty != target) {
            return Ok(None);
        }
        Ok(Some(CommonType {
            target: Type::Builtin(target),
            inputs: inputs.iter().map(|input| conversion(input, target)).collect(),
        }))
    }
}

fn read(sql: &str) -> Evaluation {
    let dialect = &PostgreSqlDialect {};
    let expression = Parser::new(dialect)
        .try_with_sql(sql)
        .expect("SQL tokenizes")
        .parse_expr()
        .expect("expression parses");
    let Ok(evaluation) = evaluate(&expression, dialect, &mut Catalog, &Guarantees::new());
    evaluation
}

/// The SQLSTATE and message PostgreSQL 18.7 answers for each `CASE` over `t`.
#[test]
fn a_case_answers_the_refusal_postgresql_meets_first() {
    let nosuch = "column \"nosuch\" does not exist";
    for (sql, sqlstate, message) in [
        ("CASE nosuch WHEN zz THEN 1 END", pg::UNDEFINED_COLUMN, nosuch),
        ("CASE id WHEN nosuch THEN zz END", pg::UNDEFINED_COLUMN, nosuch),
        ("CASE WHEN nosuch THEN zz END", pg::UNDEFINED_COLUMN, nosuch),
        ("CASE WHEN true THEN nosuch ELSE zz END", pg::UNDEFINED_COLUMN, nosuch),
        ("CASE WHEN true THEN nosuch WHEN zz THEN 1 END", pg::UNDEFINED_COLUMN, nosuch),
        // The results are joined and converted once everything is read.
        ("CASE WHEN true THEN 'x' WHEN nosuch THEN 1 END", pg::UNDEFINED_COLUMN, nosuch),
        ("CASE WHEN nosuch THEN 1 ELSE true END", pg::UNDEFINED_COLUMN, nosuch),
        // The condition of an arm is compared or converted before its result.
        (
            "CASE id WHEN 'x' THEN nosuch END",
            pg::INVALID_TEXT_REPRESENTATION,
            "invalid input syntax for type integer: \"x\"",
        ),
        (
            "CASE WHEN id THEN nosuch END",
            pg::DATATYPE_MISMATCH,
            "argument of CASE/WHEN must be type boolean, not type integer",
        ),
        (
            "CASE WHEN true THEN id WHEN 'x' THEN true END",
            pg::INVALID_TEXT_REPRESENTATION,
            "invalid input syntax for type boolean: \"x\"",
        ),
        (
            "CASE id WHEN 'x' THEN 1 ELSE true END",
            pg::INVALID_TEXT_REPRESENTATION,
            "invalid input syntax for type integer: \"x\"",
        ),
        // A comparison PostgreSQL has no operator for is refused at its arm.
        (
            "CASE id WHEN true THEN nosuch END",
            pg::UNDEFINED_FUNCTION,
            "operator does not exist: integer = boolean",
        ),
        (
            "CASE 'x' WHEN 1 THEN nosuch END",
            pg::UNDEFINED_FUNCTION,
            "operator does not exist: text = integer",
        ),
        ("CASE id WHEN 1 THEN nosuch WHEN true THEN 1 END", pg::UNDEFINED_COLUMN, nosuch),
        (
            "CASE id WHEN true THEN 1 ELSE true END",
            pg::UNDEFINED_FUNCTION,
            "operator does not exist: integer = boolean",
        ),
        (
            "CASE id WHEN 1 THEN 1 ELSE true END",
            pg::DATATYPE_MISMATCH,
            "CASE types boolean and integer cannot be matched",
        ),
        // `ELSE` is converted first, then the results in order.
        (
            "CASE WHEN true THEN 1 WHEN true THEN 'x' ELSE 'y' END",
            pg::INVALID_TEXT_REPRESENTATION,
            "invalid input syntax for type integer: \"y\"",
        ),
        (
            "CASE WHEN true THEN 'x' WHEN true THEN 'y' ELSE id END",
            pg::INVALID_TEXT_REPRESENTATION,
            "invalid input syntax for type integer: \"x\"",
        ),
    ] {
        let evaluation = read(sql);
        assert_eq!(
            (evaluation.parse_refusal(), evaluation.parse_refusal_message()),
            (Some(Raises::Only(sqlstate)), Some(message)),
            "{sql}"
        );
    }
    for sql in ["CASE id WHEN 1 THEN 2 ELSE 3 END", "CASE WHEN true THEN '1' ELSE id END"] {
        assert_eq!(read(sql).parse_refusal(), None, "{sql}");
    }
}

/// PostgreSQL may refuse the comparison of an arm the catalog leaves
/// unresolved before it reads the rest of the `CASE`.
#[test]
fn an_unresolved_comparison_leaves_later_refusals_uncertain() {
    let nosuch = Some("column \"nosuch\" does not exist");
    let undefined = Some(Raises::Only(pg::UNDEFINED_COLUMN));
    for (sql, refusal, message) in [
        ("CASE id WHEN opaque THEN nosuch END", Some(Raises::Any), None),
        ("CASE id WHEN opaque THEN 1 ELSE true END", Some(Raises::Any), None),
        ("CASE id WHEN opaque THEN 1 END", None, None),
        // What PostgreSQL reads before that comparison stays certain.
        ("CASE nosuch WHEN opaque THEN zz END", undefined, nosuch),
        ("CASE id WHEN 1 THEN nosuch WHEN opaque THEN zz END", undefined, nosuch),
    ] {
        let evaluation = read(sql);
        assert_eq!(
            (evaluation.parse_refusal(), evaluation.parse_refusal_message()),
            (refusal, message),
            "{sql}"
        );
    }
}
