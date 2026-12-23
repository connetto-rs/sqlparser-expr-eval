//! The refusals PostgreSQL 18.7 reports for comparisons a catalog resolves
//! no operator for.
#![cfg(test)]

use core::convert::Infallible;

use sql_values::postgres::BuiltinType;
use sqlparser::{
    ast::{
        BinaryOperator, Expr, Function, InTarget, Query, SelectItem, SetExpr, UnaryOperator, Value,
    },
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    Callee, Coercion, CoercionStep, Context, Evaluation, Guarantees, OperatorCoercions,
    OperatorDescription, Parsing, QueryEvaluation, Raises, Resolved, Rows, Type, evaluate,
};
use sqlstate::{SqlState, pg};

/// The columns `b bigint`, `s text` and `by bytea` of a catalog that compares
/// two operands of one type, two integers, or an untyped literal with
/// anything, and words no message.
struct Columns;

type Coercions = OperatorCoercions<bool, u32, u32>;

fn column_type(expression: &Expr) -> Option<BuiltinType> {
    let Expr::Identifier(name) = expression else { return None };
    match name.value.as_str() {
        "b" => Some(BuiltinType::Bigint),
        "s" => Some(BuiltinType::Text),
        "by" => Some(BuiltinType::Bytea),
        _ => None,
    }
}

/// The type of a column or a literal, `None` for an untyped literal.
fn operand_type(expression: &Expr) -> Option<BuiltinType> {
    let Expr::Value(value) = expression else { return column_type(expression) };
    match value.value {
        Value::Number(..) => Some(BuiltinType::Integer),
        Value::HexStringLiteral(_) => Some(BuiltinType::Bit(None)),
        _ => None,
    }
}

fn conversion(expression: &Expr, target: BuiltinType) -> Coercion<u32, u32> {
    let target = Type::Builtin(target);
    let steps = if operand_type(expression).is_none() {
        vec![CoercionStep::LiteralInput { type_name: target.clone() }]
    } else {
        Vec::new()
    };
    Coercion { target, steps }
}

/// The comparison of `left` with `right`, `None` where PostgreSQL has none.
fn comparison(left: &Expr, greater: bool, right: &Expr) -> Option<Coercions> {
    let integer = |ty| matches!(ty, BuiltinType::Bigint | BuiltinType::Integer);
    let target = match (operand_type(left), operand_type(right)) {
        (Some(left), Some(right)) if left == right || (integer(left) && integer(right)) => left,
        (Some(_), Some(_)) => return None,
        (left, right) => left.or(right).unwrap_or(BuiltinType::Text),
    };
    Some(OperatorCoercions {
        operator: greater,
        left: Some(conversion(left, target)),
        right: Some(conversion(right, target)),
    })
}

fn fields(expression: &Expr) -> Option<Vec<&Expr>> {
    match expression {
        Expr::Tuple(fields) => Some(fields.iter().collect()),
        _ => None,
    }
}

/// The only expression `query` projects.
fn projected(query: &Query) -> Option<&Expr> {
    let SetExpr::Select(select) = query.body.as_ref() else { return None };
    match select.projection.as_slice() {
        [SelectItem::UnnamedExpr(expression)] => Some(expression),
        _ => None,
    }
}

/// The comparison of each field pair, one pair for operands that are no rows.
fn comparisons(expression: &Expr) -> Option<Vec<Option<Coercions>>> {
    let (left, greater, right) = match expression {
        Expr::In { expr, target: InTarget::Subquery(query), .. } => {
            return Some(vec![comparison(expr, false, projected(query)?)]);
        }
        Expr::BinaryOp { op: BinaryOperator::And | BinaryOperator::Or, .. } => return None,
        Expr::BinaryOp { left, op, right } => (left, *op == BinaryOperator::Gt, right),
        Expr::IsDistinctFrom(left, right) | Expr::IsNotDistinctFrom(left, right) => {
            (left, false, right)
        }
        _ => return None,
    };
    Some(match (fields(left), fields(right)) {
        (Some(left), Some(right)) => {
            left.iter().zip(right).map(|(left, right)| comparison(left, greater, right)).collect()
        }
        _ => vec![comparison(left, greater, right)],
    })
}

impl Context for Columns {
    type Reference = String;
    type Type = u32;
    type Operator = bool;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = Infallible;
    type Error = Infallible;

    fn has_catalog(&self) -> bool {
        true
    }

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<Self::Reference, Self::Type>>, Self::Error> {
        Ok(column_type(expression).map(|ty| {
            Resolved {
                reference: expression.to_string(),
                evaluation: Evaluation::unknown(Type::Builtin(ty)).with_raises(Raises::Never),
            }
        }))
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<Self::Type>>, Self::Error> {
        Ok(Vec::new())
    }

    fn operator_coercions(&mut self, expression: &Expr) -> Result<Option<Coercions>, Self::Error> {
        let comparisons = comparisons(expression).unwrap_or_default();
        Ok(<[_; 1]>::try_from(comparisons).ok().and_then(|[only]| only))
    }

    fn row_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Vec<Option<Coercions>>>, Self::Error> {
        Ok(comparisons(expression))
    }

    fn operator(
        &mut self,
        greater: &bool,
    ) -> Result<Option<OperatorDescription<bool, u32, Infallible, u32>>, Self::Error> {
        let operator = if *greater { BinaryOperator::Gt } else { BinaryOperator::Eq };
        Ok(Some(OperatorDescription::builtin(operator, Type::Builtin(BuiltinType::Boolean))))
    }

    /// Any number of rows of a table no role may read, which PostgreSQL
    /// reports once it runs the query, after any error in its `WHERE`.
    fn query(
        &mut self,
        query: &Query,
        guarantees: &Guarantees<String, u32>,
    ) -> Result<QueryEvaluation<u32>, Self::Error> {
        let SetExpr::Select(select) = query.body.as_ref() else {
            return Ok(QueryEvaluation::unknown());
        };
        let dialect = PostgreSqlDialect {};
        let mut parsing = Parsing::default();
        let mut columns = Vec::new();
        for expression in projected(query).into_iter().chain(&select.selection) {
            let evaluation = evaluate(expression, &dialect, self, guarantees)?;
            parsing = parsing.then(evaluation.parsing().clone());
            columns.push(evaluation);
        }
        columns.truncate(1);
        Ok(QueryEvaluation::new(Rows::ANY, Some(columns), true).with_parsing(parsing))
    }

    fn parse_refusal(&mut self, expression: &Expr) -> Result<Option<SqlState>, Self::Error> {
        let refused = match expression {
            Expr::Like { expr, .. } => operand_type(expr) != Some(BuiltinType::Text),
            Expr::UnaryOp { op: UnaryOperator::Minus, expr } => {
                operand_type(expr) == Some(BuiltinType::Text)
            }
            _ => comparisons(expression).is_some_and(|all| all.iter().any(Option::is_none)),
        };
        Ok(refused.then_some(pg::UNDEFINED_FUNCTION))
    }
}

/// A quantified comparison the catalog resolves no operator for is still
/// refused for the width of its subquery.
#[test]
fn an_unresolved_quantifier_counts_the_columns_of_its_subquery() {
    for sql in ["(b, s) = ANY (SELECT b)", "(b, s) <> ALL (SELECT b)", "(b, s) = (SELECT b)"] {
        for sql in [sql.to_owned(), format!("{sql} OR s = b")] {
            let refused = read(&sql);
            assert_eq!(refused.parse_refusal(), Some(Raises::Only(pg::SYNTAX_ERROR)), "{sql}");
            assert_eq!(
                refused.parse_refusal_message(),
                Some("subquery has too few columns"),
                "{sql}"
            );
        }
    }
    assert_eq!(read("b = ANY (SELECT b)").parse_refusal(), None);
}

#[test]
fn a_refused_operator_gives_way_to_the_width_of_its_subquery() {
    let refusal = |sql| read(sql).parse_refusal();
    assert_eq!(refusal("b LIKE ANY (SELECT s)"), Some(Raises::Only(pg::UNDEFINED_FUNCTION)));
    assert_eq!(refusal("(b, s) LIKE ANY (SELECT s)"), Some(Raises::Only(pg::SYNTAX_ERROR)));
}

fn read(sql: &str) -> Evaluation<u32> {
    let dialect = PostgreSqlDialect {};
    let expression = Parser::new(&dialect)
        .try_with_sql(sql)
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    evaluate(&expression, &dialect, &mut Columns, &Guarantees::new()).expect("infallible")
}

#[track_caller]
fn refuses(cases: &[(&str, SqlState, &str)]) {
    for (sql, sqlstate, message) in cases {
        let evaluation = read(sql);
        assert_eq!(evaluation.parse_refusal(), Some(Raises::Only(*sqlstate)), "{sql}");
        assert_eq!(evaluation.parse_refusal_message(), Some(*message), "{sql}");
    }
}

#[test]
fn a_distinct_test_of_types_no_operator_compares_names_them() {
    let missing = "operator does not exist: bytea = bit";
    refuses(&[
        ("by IS DISTINCT FROM X'00'", pg::UNDEFINED_FUNCTION, missing),
        ("by IS NOT DISTINCT FROM X'00'", pg::UNDEFINED_FUNCTION, missing),
        ("b > 0 OR by IS DISTINCT FROM X'00'", pg::UNDEFINED_FUNCTION, missing),
        ("by = X'00'", pg::UNDEFINED_FUNCTION, missing),
        ("s IS DISTINCT FROM b", pg::UNDEFINED_FUNCTION, "operator does not exist: text = bigint"),
    ]);
}

#[test]
fn a_row_comparison_names_the_first_fields_no_operator_compares() {
    let text = "operator does not exist: text = integer";
    let bytes = "operator does not exist: bytea = bit";
    refuses(&[
        ("(b, s) = (1, 2)", pg::UNDEFINED_FUNCTION, text),
        ("b > 0 OR (b, s) = (1, 2)", pg::UNDEFINED_FUNCTION, text),
        ("(b, s) <> (1, 2)", pg::UNDEFINED_FUNCTION, "operator does not exist: text <> integer"),
        ("(b, s) < (1, 2)", pg::UNDEFINED_FUNCTION, "operator does not exist: text < integer"),
        ("(b, s) = (NULL, 2)", pg::UNDEFINED_FUNCTION, text),
        ("(s, by) = (1, X'00')", pg::UNDEFINED_FUNCTION, text),
        ("(b, s, by) = (1, 'a', X'00')", pg::UNDEFINED_FUNCTION, bytes),
        ("(b, by) IS DISTINCT FROM (1, X'00')", pg::UNDEFINED_FUNCTION, bytes),
        ("(b, by) IS NOT DISTINCT FROM (1, X'00')", pg::UNDEFINED_FUNCTION, bytes),
    ]);
}

/// PostgreSQL parses the left row, then the right one, then compares the
/// fields in order, reading an untyped literal as it compares its field.
#[test]
fn a_row_comparison_reports_the_refusal_postgresql_meets_first() {
    let negated = "operator does not exist: - text";
    let input = "invalid input syntax for type bigint: \"x\"";
    refuses(&[
        ("(s, -s) = (1, 2)", pg::UNDEFINED_FUNCTION, negated),
        ("(s, 1) = (1, -s)", pg::UNDEFINED_FUNCTION, negated),
        ("(b, by) = ('x', X'00')", pg::INVALID_TEXT_REPRESENTATION, input),
        ("(b, by) IS DISTINCT FROM ('x', X'00')", pg::INVALID_TEXT_REPRESENTATION, input),
        ("(by, b) = (X'00', 'x')", pg::UNDEFINED_FUNCTION, "operator does not exist: bytea = bit"),
    ]);
}

/// PostgreSQL parses the subquery, then the operand, then compares it with
/// the subquery's column, and checks privileges once it runs the query.
#[test]
fn a_subquery_membership_reports_the_refusal_postgresql_meets_first() {
    let missing = "operator does not exist: text = bigint";
    let input = "invalid input syntax for type bigint: \"x\"";
    refuses(&[
        ("s IN (SELECT b FROM t)", pg::UNDEFINED_FUNCTION, missing),
        ("s NOT IN (SELECT b FROM t)", pg::UNDEFINED_FUNCTION, missing),
        ("s IN (SELECT b FROM t WHERE b > 0)", pg::UNDEFINED_FUNCTION, missing),
        ("b > 0 OR s IN (SELECT b FROM t)", pg::UNDEFINED_FUNCTION, missing),
        ("s IN (SELECT b FROM t WHERE b = 'x')", pg::INVALID_TEXT_REPRESENTATION, input),
        ("(-s) IN (SELECT b FROM t WHERE b = 'x')", pg::INVALID_TEXT_REPRESENTATION, input),
        ("b IN (SELECT b FROM t WHERE b = 'x')", pg::INVALID_TEXT_REPRESENTATION, input),
        ("(-s) IN (SELECT b FROM t)", pg::UNDEFINED_FUNCTION, "operator does not exist: - text"),
    ]);
    let resolved = read("b IN (SELECT b FROM t)");
    assert_eq!(resolved.parse_refusal(), None);
    assert!(resolved.may_raise());
}

#[test]
fn a_comparison_the_catalog_resolves_is_not_refused() {
    for sql in ["(b, s) = (1, 'a')", "(b, by) IS DISTINCT FROM (1, by)", "by IS DISTINCT FROM by"] {
        assert_eq!(read(sql).parse_refusal(), None, "{sql}");
    }
}
