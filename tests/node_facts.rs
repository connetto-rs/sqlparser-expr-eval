#![cfg(test)]
//! Per-occurrence readings preserve the caller's guarantees.

use sqlparser::{ast::Expr, dialect::PostgreSqlDialect};
use sqlparser_expr_eval::{
    EvaluationSettings, Guarantees, Outcomes, PostgreSqlOptions, Type, evaluate,
    evaluate_with_facts, sql_values::postgres::BuiltinType,
};

mod common;
use common::{Ctx, column, parse};

#[test]
fn nested_nodes_have_base_readings() {
    let expression = parse("NOT (x > 3 AND CASE WHEN x > 5 THEN TRUE ELSE FALSE END)");
    let mut context =
        Ctx::with_columns(vec![("x".into(), column(Type::Builtin(BuiltinType::Integer), true))]);
    let guarantees = Guarantees::new();
    let facts = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &guarantees,
        EvaluationSettings::default(),
    )
    .expect("context resolves");
    let expected = evaluate(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &guarantees,
    )
    .expect("context resolves");
    assert_eq!(facts.evaluation(), &expected);
    assert_eq!(facts.get(&expression).expect("root is visited").base(), &expected);
    let Expr::UnaryOp { expr, .. } = &expression else { panic!("expected NOT") };
    assert!(facts.get(expr).is_some());
    let unrelated = expression.clone();
    assert!(facts.get(&unrelated).is_none());
}

#[test]
fn leave_one_out_exists_without_correlation() {
    for sql in ["x > 3 AND x > 5", "x > 5 AND x > 3"] {
        let expression = parse(sql);
        let mut context = Ctx::with_columns(vec![(
            "x".into(),
            column(Type::Builtin(BuiltinType::Integer), true),
        )]);
        let facts = evaluate_with_facts(
            &expression,
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            &mut context,
            &Guarantees::new(),
            EvaluationSettings { correlation_budget: 0 },
        )
        .expect("context resolves");
        let Expr::BinaryOp { left, right, .. } = &expression else { panic!("expected AND") };
        let weaker = if left.to_string() == "x > 3" { left } else { right };
        let readings =
            facts.get(weaker).expect("term is visited").term().expect("term has peer readings");
        assert_eq!(readings.decisive().outcomes(), Outcomes::TRUE);
        assert_eq!(readings.non_deciding().outcomes(), Outcomes::NOT_FALSE);
    }
}

#[test]
fn grouping_preserves_leaf_readings() {
    let mut expected = None;
    for sql in ["(x > 3 AND x > 5) AND x IS NOT NULL", "x > 3 AND (x > 5 AND x IS NOT NULL)"] {
        let expression = parse(sql);
        let mut context = Ctx::with_columns(vec![(
            "x".into(),
            column(Type::Builtin(BuiltinType::Integer), true),
        )]);
        let facts = evaluate_with_facts(
            &expression,
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            &mut context,
            &Guarantees::new(),
            EvaluationSettings::default(),
        )
        .expect("context resolves");
        let mut pending = vec![&expression];
        let mut leaves = Vec::new();
        while let Some(node) = pending.pop() {
            assert!(facts.get(node).is_some(), "missing {node}");
            match node {
                Expr::Nested(inner) => pending.push(inner),
                Expr::BinaryOp { left, op: sqlparser::ast::BinaryOperator::And, right } => {
                    pending.extend([left.as_ref(), right.as_ref()]);
                }
                _ => {
                    leaves.push((
                        node.to_string(),
                        facts.get(node).expect("leaf is visited").clone(),
                    ));
                }
            }
        }
        leaves.sort_by(|left, right| left.0.cmp(&right.0));
        if let Some(expected) = &expected {
            assert_eq!(&leaves, expected);
        } else {
            expected = Some(leaves);
        }
    }
}

#[test]
fn deciding_constant_skips_later_occurrences() {
    let expression = parse("FALSE AND x > 3");
    let mut context =
        Ctx::with_columns(vec![("x".into(), column(Type::Builtin(BuiltinType::Integer), true))]);
    let facts = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &Guarantees::new(),
        EvaluationSettings::default(),
    )
    .expect("context resolves");
    let Expr::BinaryOp { left, right, .. } = &expression else { panic!("expected AND") };
    assert!(facts.get(left).is_some());
    assert!(facts.get(right).is_none());
    assert_eq!(facts.evaluation().outcomes(), Outcomes::FALSE);
}

#[test]
fn depth_limit_has_no_entry() {
    let mut expression = parse("TRUE");
    for _ in 0..40 {
        expression =
            Expr::UnaryOp { op: sqlparser::ast::UnaryOperator::Not, expr: Box::new(expression) };
    }
    let mut context = Ctx::with_columns(Vec::new());
    let facts = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &Guarantees::new(),
        EvaluationSettings::default(),
    )
    .expect("context resolves");
    assert_eq!(
        facts.get(&expression).expect("root is visited").volatility(),
        sqlparser_expr_eval::Volatility::Volatile,
    );
    let mut node = &expression;
    for _ in 0..32 {
        assert!(facts.get(node).is_some());
        let Expr::UnaryOp { expr, .. } = node else { panic!("expected NOT") };
        node = expr;
    }
    assert!(facts.get(node).is_none());
}

#[test]
fn plain_evaluation_matches_collected_root() {
    let context = || {
        Ctx::with_columns(vec![
            ("x".into(), column(Type::Builtin(BuiltinType::Integer), true)),
            ("s".into(), column(Type::Builtin(BuiltinType::Text), true)),
        ])
        .with_callee(
            "lower",
            common::builtin_callee(
                sqlparser_expr_eval::Builtin::Lower,
                Type::Builtin(BuiltinType::Text),
            ),
        )
    };
    for sql in [
        "x > 3 AND x < 1",
        "x = 3 OR x IS NULL",
        "NOT (x > 3 AND (x > 5 OR x IS NULL))",
        "CASE WHEN x > 3 THEN lower(s) ELSE 'other' END",
        "FALSE AND (1 / 0 > 1)",
        "x > 3 AND (x > 5 AND x IS NOT NULL)",
    ] {
        let expression = parse(sql);
        let guarantees = Guarantees::new();
        let expected = evaluate(
            &expression,
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            &mut context(),
            &guarantees,
        )
        .expect("context resolves");
        let facts = evaluate_with_facts(
            &expression,
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            &mut context(),
            &guarantees,
            EvaluationSettings::default(),
        )
        .expect("context resolves");
        assert_eq!(facts.evaluation(), &expected, "{sql}");
    }
}

#[test]
fn all_chain_permutations_have_identical_readings() {
    for operator in ["AND", "OR"] {
        let terms = ["x > 3", "x > 5", "x IS NOT NULL"];
        let mut expected = None;
        for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
            let expression = parse(&order.map(|index| terms[index]).join(&format!(" {operator} ")));
            let mut context = Ctx::with_columns(vec![(
                "x".into(),
                column(Type::Builtin(BuiltinType::Integer), true),
            )]);
            let facts = evaluate_with_facts(
                &expression,
                &PostgreSqlDialect {},
                &PostgreSqlOptions::default(),
                &mut context,
                &Guarantees::new(),
                EvaluationSettings::default(),
            )
            .expect("context resolves");
            let Expr::BinaryOp { left, right, .. } = &expression else { panic!("expected chain") };
            let Expr::BinaryOp { left: first, right: second, .. } = left.as_ref() else {
                panic!("expected prefix")
            };
            let mut readings = [first, second, right]
                .map(|term| (term.to_string(), facts.get(term).expect("term is visited").clone()));
            readings.sort_by(|left, right| left.0.cmp(&right.0));
            if let Some(expected) = &expected {
                assert_eq!(&readings, expected);
            } else {
                expected = Some(readings);
            }
        }
    }
}

#[test]
fn budget_controls_root_correlation() {
    let expression = parse("x > 3 AND x < 1");
    let mut context =
        Ctx::with_columns(vec![("x".into(), column(Type::Builtin(BuiltinType::Integer), false))]);
    let without = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &Guarantees::new(),
        EvaluationSettings { correlation_budget: 0 },
    )
    .expect("context resolves");
    let with = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &Guarantees::new(),
        EvaluationSettings { correlation_budget: 64 },
    )
    .expect("context resolves");
    assert!(without.evaluation().outcomes().truth);
    assert_eq!(with.evaluation().outcomes(), Outcomes::FALSE);
}

#[test]
fn unlike_chain_term_keeps_correlated_base() {
    let expression = parse("(x > 0 AND x < 0) OR x = 3");
    let mut context =
        Ctx::with_columns(vec![("x".into(), column(Type::Builtin(BuiltinType::Integer), false))]);
    let facts = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &Guarantees::new(),
        EvaluationSettings::default(),
    )
    .expect("context resolves");
    let Expr::BinaryOp { left, .. } = &expression else { panic!("expected OR") };
    assert_eq!(facts.get(left).expect("term is visited").base().outcomes(), Outcomes::FALSE);
}

#[test]
fn uncorrelated_peer_reading_can_miss_disjunctive_implication() {
    let expression = parse("y = 1 AND ((x = 1 AND y = 1) OR (x = 2 AND y = 3)) AND x = 1");
    let mut context = Ctx::with_columns(
        ["x", "y"]
            .map(|name| (name.into(), column(Type::Builtin(BuiltinType::Integer), false)))
            .into(),
    );
    let facts = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &Guarantees::new(),
        EvaluationSettings::default(),
    )
    .expect("context resolves");
    let Expr::BinaryOp { left, .. } = &expression else { panic!("expected AND") };
    let Expr::BinaryOp { left, .. } = left.as_ref() else { panic!("expected prefix") };
    let term = facts.get(left).expect("term is visited").term().expect("term has peer readings");
    assert!(term.decisive().outcomes().falsity);
}

#[test]
fn call_arguments_keep_original_occurrence_addresses() {
    let expression = parse("lower(s)");
    let mut context =
        Ctx::with_columns(vec![("s".into(), column(Type::Builtin(BuiltinType::Text), true))])
            .with_callee(
                "lower",
                common::builtin_callee(
                    sqlparser_expr_eval::Builtin::Lower,
                    Type::Builtin(BuiltinType::Text),
                ),
            );
    let facts = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &Guarantees::new(),
        EvaluationSettings::default(),
    )
    .expect("context resolves");
    let Expr::Function(function) = &expression else { panic!("expected call") };
    let sqlparser::ast::FunctionArguments::List(arguments) = &function.args else {
        panic!("expected arguments")
    };
    let sqlparser::ast::FunctionArg::Unnamed(sqlparser::ast::FunctionArgExpr::Expr(argument)) =
        &arguments.args[0]
    else {
        panic!("expected argument")
    };
    assert!(facts.get(argument).is_some());
}

struct Answered;

impl sqlparser_expr_eval::Context for Answered {
    type Reference = String;
    type Type = String;
    type Operator = core::convert::Infallible;
    type Function = core::convert::Infallible;
    type Cast = core::convert::Infallible;
    type OperatorFamily = core::convert::Infallible;
    type Error = core::convert::Infallible;

    fn reference(
        &mut self,
        _: &Expr,
    ) -> Result<Option<sqlparser_expr_eval::Resolved<String, String>>, Self::Error> {
        Ok(None)
    }

    fn callees(
        &mut self,
        _: &sqlparser::ast::Function,
    ) -> Result<Vec<sqlparser_expr_eval::Callee<String>>, Self::Error> {
        Ok(Vec::new())
    }

    fn expression(
        &mut self,
        _: &Expr,
    ) -> Result<Option<sqlparser_expr_eval::Evaluation<String>>, Self::Error> {
        Ok(Some(sqlparser_expr_eval::Evaluation::condition(Outcomes::TRUE, false)))
    }
}

#[test]
fn context_answered_nodes_have_facts_without_reading_children() {
    let expression = parse("NOT FALSE");
    let facts = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut Answered,
        &Guarantees::new(),
        EvaluationSettings::default(),
    )
    .expect("context resolves");
    assert_eq!(facts.get(&expression).expect("provider fact").base(), facts.evaluation());
    let Expr::UnaryOp { expr, .. } = &expression else { panic!("expected NOT") };
    assert!(facts.get(expr).is_none());
    assert_eq!(facts.evaluation().outcomes(), Outcomes::TRUE);
}

#[test]
fn arithmetic_prefixes_and_signed_literals_have_facts() {
    for sql in ["(1 + 1) + x", "-(-(-2147483648))", "(1 || 2) || 'x'"] {
        let expression = parse(sql);
        let mut context = Ctx::with_columns(vec![(
            "x".into(),
            column(Type::Builtin(BuiltinType::Integer), false),
        )]);
        let facts = evaluate_with_facts(
            &expression,
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            &mut context,
            &Guarantees::new(),
            EvaluationSettings::default(),
        )
        .expect("context resolves");
        let mut pending = vec![&expression];
        while let Some(node) = pending.pop() {
            let expected = evaluate(
                node,
                &PostgreSqlDialect {},
                &PostgreSqlOptions::default(),
                &mut context,
                &Guarantees::new(),
            )
            .expect("context resolves");
            assert_eq!(
                facts.get(node).map(sqlparser_expr_eval::NodeFacts::base),
                Some(&expected),
                "{node}"
            );
            match node {
                Expr::BinaryOp { left, right, .. } => {
                    pending.extend([left.as_ref(), right.as_ref()]);
                }
                Expr::Nested(inner) | Expr::UnaryOp { expr: inner, .. } => pending.push(inner),
                _ => {}
            }
        }
    }
}

#[test]
fn deciding_constant_retains_peer_readings_through_parentheses() {
    let expression = parse("((FALSE)) AND x > 3");
    let mut context = Ctx::with_columns(Vec::new());
    let facts = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &Guarantees::new(),
        EvaluationSettings::default(),
    )
    .expect("context resolves");
    let Expr::BinaryOp { left, right, .. } = &expression else { panic!("expected AND") };
    assert!(facts.get(right).is_none());
    let mut term = left.as_ref();
    loop {
        let readings = facts
            .get(term)
            .expect("constant is visited")
            .term()
            .expect("constant has peer readings");
        assert_eq!(readings.decisive().outcomes(), Outcomes::FALSE);
        assert_eq!(readings.non_deciding().outcomes(), Outcomes::FALSE);
        let Expr::Nested(inner) = term else { break };
        term = inner;
    }
}

#[test]
fn subtree_volatility_includes_calls_and_skipped_terms() {
    use sqlparser_expr_eval::{Builtin, Volatility};

    for (sql, expected) in [
        ("(1 + 2) + 3", Volatility::Immutable),
        ("lower('X') = 'x' AND TRUE", Volatility::Stable),
        ("TRUE OR lower('X') = 'x'", Volatility::Stable),
        ("missing(1)", Volatility::Volatile),
        ("$1", Volatility::Volatile),
    ] {
        let expression = parse(sql);
        let mut callee = common::builtin_callee(Builtin::Lower, Type::Builtin(BuiltinType::Text));
        callee.volatility = Volatility::Stable;
        let mut context = Ctx::with_columns(Vec::new()).with_callee("lower", callee);
        let facts = evaluate_with_facts(
            &expression,
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            &mut context,
            &Guarantees::new(),
            EvaluationSettings::default(),
        )
        .expect("context resolves");
        assert_eq!(facts.get(&expression).expect("root is visited").volatility(), expected);
    }
}

#[test]
fn unsupported_interval_value_has_unknown_volatility() {
    let mut expression = parse("INTERVAL '1 second'");
    let Expr::Interval(interval) = &mut expression else { panic!("expected interval") };
    *interval.value = parse("missing()");
    let facts = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut Ctx::with_columns(Vec::new()),
        &Guarantees::new(),
        EvaluationSettings::default(),
    )
    .expect("context resolves");
    assert_eq!(
        facts.get(&expression).expect("root is visited").volatility(),
        sqlparser_expr_eval::Volatility::Volatile,
    );
}
