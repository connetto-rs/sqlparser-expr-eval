//! Catalog-resolved evaluation agrees with built-in semantics.
#![cfg(test)]

extern crate alloc;

use alloc::collections::BTreeSet;
use core::{convert::Infallible, ops::ControlFlow};

use sql_values::postgres::{BuiltinType, PgValue};
use sqlparser::{
    ast::{BinaryOperator, Expr, Function, FunctionArg, FunctionArguments, InTarget},
    dialect::{Dialect, GenericDialect, PostgreSqlDialect},
    parser::Parser,
};
use sqlparser_expr_eval::{
    Builtin, CallArgument, CallCoercions, CallResolution, Callee, CalleeKind, Coercion,
    CoercionStep, Context, Evaluation, Guarantees, MembershipCoercions, MembershipElement,
    NullInput, NullResult, OperatorCoercions, OperatorDescription, PostgreSqlOptions, Raises,
    RangeCoercions, Resolved, TextRules, Type, Volatility, evaluate,
};

struct Catalog(bool, BTreeSet<usize>, [String; 3]);

fn callee(name: &str) -> Callee<u32> {
    if name == "count" {
        return Callee::new(
            Some(Builtin::Count),
            NullInput::CalledOnNull(Vec::new()),
            NullResult::OnlyOnNullInput,
            Volatility::Immutable,
            CalleeKind::Aggregate,
            Type::Builtin(BuiltinType::Bigint),
            false,
            true,
            false,
            0,
        );
    }
    Callee::new(
        matches!(name, "abs" | "int4").then_some(Builtin::Abs),
        NullInput::Strict,
        NullResult::OnlyOnNullInput,
        if name == "stable_echo" { Volatility::Stable } else { Volatility::Immutable },
        CalleeKind::Normal,
        Type::Builtin(BuiltinType::Integer),
        false,
        true,
        false,
        usize::from(!matches!(name, "abs" | "int4")),
    )
}

impl Context for Catalog {
    type Reference = String;
    type Type = u32;
    type Operator = BinaryOperator;
    type Function = String;
    type Cast = u32;
    type OperatorFamily = Infallible;
    type Error = Infallible;

    fn common_type(
        &mut self,
        _: sqlparser_expr_eval::CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<sqlparser_expr_eval::CommonType<u32, u32>>, Self::Error> {
        let target = Type::Builtin(BuiltinType::Integer);
        Ok(Some(sqlparser_expr_eval::CommonType {
            target: target.clone(),
            inputs: inputs
                .iter()
                .map(|_| Coercion { target: target.clone(), steps: Vec::new() })
                .collect(),
        }))
    }
    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, u32>>, Self::Error> {
        Ok(match expression {
            Expr::Identifier(identifier) if ["a", "c"].contains(&identifier.value.as_str()) => {
                Some(Resolved {
                    reference: identifier.value.clone(),
                    evaluation: Evaluation::unknown(Type::Builtin(BuiltinType::Integer))
                        .with_null(identifier.value == "c")
                        .with_raises(Raises::Never),
                })
            }
            Expr::Identifier(identifier) if identifier.value == "plain" => {
                Some(Resolved {
                    reference: identifier.value.clone(),
                    evaluation: Evaluation::unknown(Type::Builtin(BuiltinType::Text))
                        .with_null(false)
                        .with_raises(Raises::Never)
                        .with_collation(TextRules::C),
                })
            }
            Expr::Identifier(identifier) if identifier.value == "kind" => {
                Some(Resolved {
                    reference: identifier.value.clone(),
                    evaluation: Evaluation::unknown(Type::Catalog(1))
                        .with_null(false)
                        .with_raises(Raises::Never),
                })
            }
            _ => None,
        })
    }
    fn has_catalog(&self) -> bool {
        self.0
    }
    fn enum_labels(&self, handle: &u32) -> Option<&[String]> {
        (*handle == 1).then_some(self.2.as_slice())
    }
    fn callees(&mut self, function: &Function) -> Result<Vec<Callee<u32>>, Self::Error> {
        Ok(vec![callee(&function.name.to_string())])
    }
    fn function(&mut self, handle: &String) -> Result<Option<Callee<u32>>, Self::Error> {
        Ok(Some(callee(handle)))
    }
    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<OperatorCoercions<BinaryOperator, u32, u32>>, Self::Error> {
        if !self.1.contains(&core::ptr::from_ref(expression).addr()) {
            return Ok(None);
        }
        Ok(match expression {
            Expr::BinaryOp { op, left, right } => {
                let target = if matches!(left.as_ref(), Expr::Identifier(name) if name.value == "kind")
                {
                    Type::Catalog(1)
                } else {
                    Type::Builtin(BuiltinType::Text)
                };
                let conversion = matches!(
                    right.as_ref(),
                    Expr::Value(value) if matches!(value.value, sqlparser::ast::Value::SingleQuotedString(_))
                ).then(|| Coercion {
                    target: target.clone(),
                    steps: vec![CoercionStep::LiteralInput { type_name: target }],
                });
                Some(OperatorCoercions { operator: op.clone(), left: None, right: conversion })
            }
            Expr::Function(function) if function.name.to_string() == "NULLIF" => {
                let conversion =
                    Coercion { target: Type::Builtin(BuiltinType::Integer), steps: Vec::new() };
                Some(OperatorCoercions {
                    operator: BinaryOperator::Eq,
                    left: Some(conversion.clone()),
                    right: Some(conversion),
                })
            }
            _ => None,
        })
    }
    fn operator(
        &mut self,
        handle: &BinaryOperator,
    ) -> Result<Option<OperatorDescription<BinaryOperator, String, Infallible, u32>>, Self::Error>
    {
        let returns = if matches!(handle, BinaryOperator::Divide) {
            BuiltinType::Integer
        } else {
            BuiltinType::Boolean
        };
        Ok(Some(OperatorDescription::builtin(handle.clone(), Type::Builtin(returns))))
    }
    fn range_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<RangeCoercions<BinaryOperator, u32, u32>>, Self::Error> {
        let Expr::Between { negated, .. } = expression else { return Ok(None) };
        Ok(Some(RangeCoercions {
            low: OperatorCoercions {
                operator: if *negated { BinaryOperator::Lt } else { BinaryOperator::GtEq },
                left: None,
                right: None,
            },
            high: OperatorCoercions {
                operator: if *negated { BinaryOperator::Gt } else { BinaryOperator::LtEq },
                left: None,
                right: None,
            },
        }))
    }
    fn membership_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<MembershipCoercions<BinaryOperator, u32, u32>>, Self::Error> {
        let Expr::In { target: InTarget::List(list), negated, .. } = expression else {
            return Ok(None);
        };
        Ok(Some(MembershipCoercions {
            array: None,
            elements: list
                .iter()
                .map(|_| {
                    MembershipElement::Comparison(OperatorCoercions {
                        operator: if *negated { BinaryOperator::NotEq } else { BinaryOperator::Eq },
                        left: None,
                        right: None,
                    })
                })
                .collect(),
        }))
    }
    fn call_resolution(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<CallResolution<String, u32, u32>>, Self::Error> {
        let Expr::Function(function) = expression else { return Ok(None) };
        let FunctionArguments::List(arguments) = &function.args else {
            panic!("grammar value functions do not resolve catalog calls")
        };
        let name = function.name.to_string();
        if name == "int4"
            && matches!(arguments.args.as_slice(), [FunctionArg::Unnamed(sqlparser::ast::FunctionArgExpr::Expr(Expr::Value(value)))] if matches!(value.value, sqlparser::ast::Value::SingleQuotedString(_)))
        {
            let target = Type::Builtin(BuiltinType::Integer);
            return Ok(Some(CallResolution::Coercion(Coercion {
                target: target.clone(),
                steps: vec![CoercionStep::LiteralInput { type_name: target }],
            })));
        }
        let named =
            arguments.args.iter().any(|argument| !matches!(argument, FunctionArg::Unnamed(_)));
        let parameters = if named && name == "first" {
            let mut positions = [None, None];
            for (position, argument) in arguments.args.iter().enumerate() {
                let parameter = match argument {
                    FunctionArg::Named { name, .. }
                    | FunctionArg::ExprNamed { name: Expr::Identifier(name), .. } => {
                        usize::from(name.value == "right")
                    }
                    _ => position,
                };
                positions[parameter] = Some(position);
            }
            Some(
                positions
                    .into_iter()
                    .map(|position| {
                        position.map_or_else(
                            || {
                                CallArgument::Default(Evaluation::known(
                                    PgValue::Integer(7),
                                    Type::Builtin(BuiltinType::Integer),
                                ))
                            },
                            CallArgument::Written,
                        )
                    })
                    .collect(),
            )
        } else {
            None
        };
        Ok(Some(CallResolution::Function(CallCoercions {
            function: name,
            arguments: vec![None; arguments.args.len()],
            parameters,
        })))
    }
    fn evaluate_body(
        &mut self,
        callee: &Callee<u32>,
        arguments: &[Evaluation<u32>],
    ) -> Result<Option<Evaluation<u32>>, Self::Error> {
        Ok((callee.token == 1).then(|| arguments[0].clone()))
    }
}

fn read(text: &str, catalog: bool) -> Evaluation<u32> {
    read_spelled(&PostgreSqlDialect {}, text, catalog)
}

/// [`read`] of `text` as `spelling` parses it.
fn read_spelled(spelling: &dyn Dialect, text: &str, catalog: bool) -> Evaluation<u32> {
    let dialect = PostgreSqlDialect {};
    let expression = Parser::new(spelling)
        .try_with_sql(text)
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    let mut occurrences = BTreeSet::new();
    let _ = sqlparser_walk::walk_expressions(&expression, |expression| {
        occurrences.insert(core::ptr::from_ref(expression).addr());
        ControlFlow::<()>::Continue(())
    });
    let mut context =
        Catalog(catalog, occurrences, ["project".into(), "note".into(), "folder".into()]);
    let evaluation = evaluate(
        &expression,
        &dialect,
        &PostgreSqlOptions::default(),
        &mut context,
        &Guarantees::new(),
    )
    .expect("infallible catalog");
    let facts = sqlparser_expr_eval::evaluate_with_facts(
        &expression,
        &dialect,
        &PostgreSqlOptions::default(),
        &mut context,
        &Guarantees::new(),
        sqlparser_expr_eval::EvaluationSettings::default(),
    )
    .expect("infallible catalog");
    assert_eq!(facts.evaluation(), &evaluation);
    evaluation
}

#[test]
fn signed_literals_fold_before_operator_resolution() {
    for expression in ["abs(-3)", "-2147483648", "-(-3)", "abs(+3)", "+(-3)"] {
        assert_eq!(read(expression, true), read(expression, false), "{expression}");
    }
}

#[test]
fn grammar_value_functions_bypass_catalog_calls() {
    for expression in [
        "CURRENT_TIMESTAMP",
        "CURRENT_DATE",
        "CURRENT_USER",
        "LOCALTIME",
        "LOCALTIMESTAMP",
        "CURRENT_TIMESTAMP = CURRENT_TIMESTAMP",
    ] {
        assert_eq!(read(expression, true), read(expression, false), "{expression}");
    }
}

#[test]
fn comparisons_preserve_always_raising_operands() {
    let expression = "a / 0 > c";
    assert!(read(expression, false).always_raises());
    assert_eq!(read(expression, true), read(expression, false));
}

#[test]
fn comparisons_preserve_relational_narrowing() {
    let expression = "a < c AND a >= c";
    assert_eq!(read(expression, true), read(expression, false));
}

#[test]
fn stable_function_bodies_refine_results() {
    assert_eq!(read("stable_echo(3)", true), read("stable_echo(3)", false));
}

#[test]
fn named_and_mixed_arguments_follow_parameter_order() {
    for expression in ["first(right => 2, left => 1)", "first(1, right => 2)"] {
        assert_eq!(read(expression, true).constant(), Some(&PgValue::Integer(1)), "{expression}");
    }
    assert_eq!(read("first(right => 2)", true).constant(), Some(&PgValue::Integer(7)));
}

#[test]
fn named_arguments_without_mapping_are_unknown() {
    assert!(read("unmapped(right => 2, left => 1)", true).constant().is_none());
}

#[test]
fn a_call_keeping_its_first_or_last_ranked_rows_is_unknown() {
    assert_eq!(read("first(1, 2)", true).constant(), Some(&PgValue::Integer(1)));
    let kept =
        read_spelled(&GenericDialect {}, "first(1, 2) KEEP (DENSE_RANK LAST ORDER BY 1)", true);
    assert!(kept.constant().is_none());
}

#[test]
fn definite_null_predicates_compare_without_correlation() {
    for expression in [
        "(a IS NULL) <> (a IS NULL)",
        "(NULL IS NULL) <> (NULL IS NULL)",
        "(a IS NULL) <> (NULL IS NULL)",
    ] {
        assert_eq!(read(expression, true), read(expression, false), "{expression}");
    }
}

#[test]
fn nullif_uses_its_selected_equality() {
    for expression in ["NULLIF(1, 1)", "NULLIF(1, 2)", "NULLIF(NULL, 1)", "NULLIF(1, NULL)"] {
        assert_eq!(read(expression, true), read(expression, false), "{expression}");
    }
}

#[test]
fn aggregate_wildcards_keep_declared_nullness() {
    assert_eq!(read("count(*)", true), read("count(*)", false));
}

#[test]
fn range_and_membership_preserve_narrowing() {
    for expression in [
        "a BETWEEN 1 AND 10 AND a IN (20, 30)",
        "a IN (1, 2) AND a BETWEEN 20 AND 30",
        "a NOT BETWEEN 1 AND 10 AND a IN (2, 3)",
    ] {
        assert_eq!(read(expression, true), read(expression, false), "{expression}");
    }
}

#[test]
fn text_literal_input_preserves_narrowing() {
    let expression = "plain = 'a' AND plain = 'A'";
    assert_eq!(read(expression, true), read(expression, false));
}

#[test]
fn greatest_and_least_use_common_type_grammar() {
    for expression in ["GREATEST(1, 2)", "LEAST(1, 2)", "GREATEST(NULL, 2)", "LEAST(NULL, 2)"] {
        assert_eq!(read(expression, true), read(expression, false), "{expression}");
    }
}

#[test]
fn enum_literal_input_preserves_narrowing() {
    let expression = "kind = 'project' AND kind = 'note'";
    assert_eq!(read(expression, true), read(expression, false));
}

#[test]
fn current_user_compares_under_its_c_collation() {
    let expression = "plain = current_user";
    let evaluation = read(expression, true);
    assert!(!evaluation.may_raise(), "{evaluation:?}");
    assert_eq!(evaluation, read(expression, false));
}

#[test]
fn borrowed_comparisons_share_forward_and_backward_rules() {
    let dialect = PostgreSqlDialect {};
    let options = PostgreSqlOptions::default();
    for text in ["a = 1", "a = c", "a / 0 = c", "a <> c", "a < c", "c = NULL"] {
        let expression = Parser::new(&dialect)
            .try_with_sql(text)
            .expect("SQL parses")
            .parse_expr()
            .expect("expression parses");
        let Expr::BinaryOp { left, op, right } = &expression else {
            panic!("binary comparison");
        };
        let mut occurrences = BTreeSet::new();
        let _ = sqlparser_walk::walk_expressions(&expression, |expression| {
            occurrences.insert(core::ptr::from_ref(expression).addr());
            ControlFlow::<()>::Continue(())
        });
        let mut context = Catalog(true, occurrences, Default::default());
        let plan = OperatorCoercions { operator: op.clone(), left: None, right: None };
        let guarantees = Guarantees::new();
        let expected = evaluate(&expression, &dialect, &options, &mut context, &guarantees)
            .expect("infallible catalog");
        for outcomes in [
            sqlparser_expr_eval::Outcomes::TRUE,
            sqlparser_expr_eval::Outcomes::FALSE,
            sqlparser_expr_eval::Outcomes::NULL,
            sqlparser_expr_eval::Outcomes::FALSE.union(sqlparser_expr_eval::Outcomes::NULL),
            sqlparser_expr_eval::Outcomes::NONE,
        ] {
            let expected = sqlparser_expr_eval::implied(
                &expression,
                outcomes,
                &dialect,
                &options,
                &mut context,
                &guarantees,
            )
            .expect("infallible catalog");
            let actual = sqlparser_expr_eval::implied_comparison(
                left,
                right,
                Some(&plan),
                outcomes,
                &dialect,
                &options,
                &mut context,
                &guarantees,
            )
            .expect("infallible catalog");
            assert_eq!(actual.is_impossible(), expected.is_impossible(), "{text} {outcomes:?}");
            for operand in [left.as_ref(), right.as_ref()] {
                assert_eq!(
                    evaluate(operand, &dialect, &options, &mut context, &actual)
                        .expect("infallible catalog"),
                    evaluate(operand, &dialect, &options, &mut context, &expected)
                        .expect("infallible catalog"),
                    "{text} {outcomes:?}",
                );
            }
            assert_eq!(
                sqlparser_expr_eval::evaluate_comparison(
                    left,
                    right,
                    Some(&plan),
                    &dialect,
                    &options,
                    &mut context,
                    &actual,
                )
                .expect("infallible catalog"),
                sqlparser_expr_eval::evaluate_comparison(
                    left,
                    right,
                    Some(&plan),
                    &dialect,
                    &options,
                    &mut context,
                    &expected,
                )
                .expect("infallible catalog"),
                "{text} {outcomes:?}",
            );
        }
        context.1.remove(&core::ptr::from_ref(&expression).addr());
        assert_eq!(
            sqlparser_expr_eval::evaluate_comparison(
                left,
                right,
                Some(&plan),
                &dialect,
                &options,
                &mut context,
                &guarantees,
            )
            .expect("infallible catalog"),
            expected,
        );
    }
}

#[test]
fn borrowed_comparison_without_plan_respects_catalog_boundary() {
    let dialect = PostgreSqlDialect {};
    let expression = Parser::new(&dialect)
        .try_with_sql("1 = 1")
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    let Expr::BinaryOp { left, right, .. } = &expression else { panic!("comparison") };
    for catalog in [false, true] {
        let mut context = Catalog(catalog, BTreeSet::new(), Default::default());
        let guarantees = Guarantees::new();
        let evaluation = sqlparser_expr_eval::evaluate_comparison(
            left,
            right,
            None,
            &dialect,
            &PostgreSqlOptions::default(),
            &mut context,
            &guarantees,
        )
        .expect("infallible catalog");
        if catalog {
            assert!(evaluation.is_uninformative());
        } else {
            assert_eq!(evaluation.outcomes(), sqlparser_expr_eval::Outcomes::TRUE);
        }
        let narrowed = sqlparser_expr_eval::implied_comparison(
            left,
            right,
            None,
            sqlparser_expr_eval::Outcomes::FALSE,
            &dialect,
            &PostgreSqlOptions::default(),
            &mut context,
            &guarantees,
        )
        .expect("infallible catalog");
        assert_eq!(narrowed.is_impossible(), !catalog);
    }
}

#[test]
fn type_name_call_uses_catalog_coercion_or_exact_function() {
    let dialect = PostgreSqlDialect {};
    for (text, expected) in [("int4('7')", 7), ("int4(-9)", 9)] {
        let expression = Parser::new(&dialect)
            .try_with_sql(text)
            .expect("SQL")
            .parse_expr()
            .expect("expression");
        let evaluation = evaluate(
            &expression,
            &dialect,
            &PostgreSqlOptions::default(),
            &mut Catalog(true, BTreeSet::new(), Default::default()),
            &Guarantees::new(),
        )
        .expect("infallible");
        assert_eq!(evaluation.constant(), Some(&PgValue::Integer(expected)), "{text}");
    }
}
