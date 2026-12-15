//! Catalog plans at original expression and arm occurrences.
#![cfg(test)]

use core::convert::Infallible;

use sqlparser::{
    ast::{BinaryOperator, Expr, Function},
    dialect::PostgreSqlDialect,
};
use sqlparser_expr_eval::{
    Callee, CalleeKind, CastDescription, CastFunctionArity, Coercion, CoercionStep, CommonType,
    CommonTypeKind, Context, Evaluation, EvaluationSettings, Guarantees, NullInput, NullResult,
    OperatorCoercions, OperatorDescription, Outcomes, PostgreSqlOptions, Raises, Resolved, Type,
    Volatility, evaluate, evaluate_with_facts, implied,
    sql_values::postgres::{BuiltinType, PgValue},
};

mod common;

struct Catalog {
    root: usize,
    conversion: Option<Coercion<u32, u32>>,
    comparison: Option<BinaryOperator>,
    root_lookups: usize,
    arms: Vec<usize>,
}

impl Catalog {
    fn new(root: &Expr) -> Self {
        Self {
            root: core::ptr::from_ref(root).addr(),
            conversion: None,
            comparison: Some(BinaryOperator::Eq),
            root_lookups: 0,
            arms: Vec::new(),
        }
    }
}

impl Context for Catalog {
    type Reference = String;
    type Type = u32;
    type Operator = BinaryOperator;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = Infallible;
    type Error = Infallible;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, u32>>, Infallible> {
        let Expr::Identifier(identifier) = expression else { return Ok(None) };
        let identity = match identifier.value.as_str() {
            "s" => BuiltinType::Varchar(None),
            "flag" => BuiltinType::Boolean,
            _ => BuiltinType::Integer,
        };
        Ok(Some(Resolved {
            reference: identifier.value.clone(),
            evaluation: Evaluation::unknown(Type::Builtin(identity)).with_raises(Raises::Never),
        }))
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Infallible> {
        Ok(Vec::new())
    }

    fn has_catalog(&self) -> bool {
        true
    }

    fn root_conversion(&mut self, root: &Expr) -> Result<Option<Coercion<u32, u32>>, Infallible> {
        assert_eq!(core::ptr::from_ref(root).addr(), self.root);
        self.root_lookups += 1;
        Ok(self.conversion.clone())
    }

    fn case_comparison(
        &mut self,
        expression: &Expr,
        position: usize,
    ) -> Result<Option<OperatorCoercions<BinaryOperator, u32, u32>>, Infallible> {
        assert_eq!(core::ptr::from_ref(expression).addr(), self.root);
        let Expr::Case { conditions, .. } = expression else { panic!("CASE occurrence") };
        assert!(position < conditions.len());
        self.arms.push(position);
        let conversion = Coercion {
            target: Type::Builtin(BuiltinType::Integer),
            steps: vec![CoercionStep::LiteralInput {
                type_name: Type::Builtin(BuiltinType::Integer),
            }],
        };
        Ok(self.comparison.clone().map(|operator| {
            OperatorCoercions { operator, left: Some(conversion.clone()), right: Some(conversion) }
        }))
    }

    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<OperatorCoercions<BinaryOperator, u32, u32>>, Infallible> {
        Ok(match expression {
            Expr::BinaryOp { op, .. } => {
                Some(OperatorCoercions { operator: op.clone(), left: None, right: None })
            }
            _ => None,
        })
    }

    fn operator(
        &mut self,
        operator: &BinaryOperator,
    ) -> Result<Option<OperatorDescription<BinaryOperator, u32, Infallible, u32>>, Infallible> {
        let returns = if matches!(operator, BinaryOperator::Plus) {
            BuiltinType::Integer
        } else {
            BuiltinType::Boolean
        };
        Ok(Some(OperatorDescription::builtin(operator.clone(), Type::Builtin(returns))))
    }

    fn common_type(
        &mut self,
        _: CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<CommonType<u32, u32>>, Infallible> {
        let target = Type::Builtin(BuiltinType::Integer);
        Ok(Some(CommonType {
            target: target.clone(),
            inputs: inputs
                .iter()
                .map(|_| Coercion { target: target.clone(), steps: Vec::new() })
                .collect(),
        }))
    }

    fn cast(
        &mut self,
        handle: &u32,
        _: Option<i32>,
    ) -> Result<Option<CastDescription<u32>>, Infallible> {
        if *handle == 0 {
            return Ok(Some(CastDescription::Builtin {
                source: BuiltinType::Text,
                target: BuiltinType::Varchar(None),
            }));
        }
        Ok(Some(CastDescription::Function {
            function: *handle,
            arity: CastFunctionArity::ValueTypeModifierAndExplicitFlag,
        }))
    }

    fn function(&mut self, handle: &u32) -> Result<Option<Callee<u32>>, Infallible> {
        let volatility = match handle {
            2 => Volatility::Stable,
            3 => Volatility::Volatile,
            _ => Volatility::Immutable,
        };
        Ok(Some(Callee::new(
            None,
            NullInput::Strict,
            NullResult::OnlyOnNullInput,
            volatility,
            CalleeKind::Normal,
            Type::Builtin(BuiltinType::Boolean),
            false,
            true,
            false,
            0,
        )))
    }

    fn evaluate_body(
        &mut self,
        _: &Callee<u32>,
        arguments: &[Evaluation<u32>],
    ) -> Result<Option<Evaluation<u32>>, Infallible> {
        assert_eq!(arguments.len(), 3);
        assert_eq!(arguments[2].constant(), Some(&PgValue::Boolean(false)));
        Ok(Some(Evaluation::known(PgValue::Boolean(true), Type::Builtin(BuiltinType::Boolean))))
    }
}

#[test]
fn simple_case_uses_arm_plans_and_preserves_operand_plans() {
    for (sql, operator, expected) in [
        ("CASE 2 WHEN 1 + 1 THEN 7 ELSE 9 END", BinaryOperator::Eq, 7),
        ("CASE 2 WHEN 1 + 1 THEN 7 ELSE 9 END", BinaryOperator::NotEq, 9),
        ("CASE '02' WHEN '2' THEN 7 ELSE 9 END", BinaryOperator::Eq, 7),
        ("CASE 2 WHEN 0 THEN 3 WHEN 1 + 1 THEN 7 ELSE 9 END", BinaryOperator::Eq, 7),
    ] {
        let expression = common::parse(sql);
        let mut context = Catalog::new(&expression);
        context.comparison = Some(operator);
        let value = evaluate(
            &expression,
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            &mut context,
            &Guarantees::new(),
        )
        .expect("catalog resolves");
        assert_eq!(value.constant(), Some(&PgValue::Integer(expected)), "{sql}");
        assert_eq!(context.arms[0], 0);
        if sql.contains("WHEN 0") {
            assert!(context.arms.contains(&1));
        }
    }
}

#[test]
fn missing_case_comparison_is_unknown() {
    let expression = common::parse("CASE 2 WHEN 1 + 1 THEN 7 ELSE 9 END");
    let mut context = Catalog::new(&expression);
    context.comparison = None;
    let value = evaluate(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &Guarantees::new(),
    )
    .expect("catalog resolves");
    assert!(value.constant().is_none());
}

#[test]
fn root_cast_function_is_applied_once_and_blocks_narrowing() {
    let expression = common::parse("x = 1");
    let mut context = Catalog::new(&expression);
    context.conversion = Some(Coercion {
        target: Type::Builtin(BuiltinType::Boolean),
        steps: vec![CoercionStep::Function(1)],
    });
    let guarantees = Guarantees::new();
    let expected = evaluate(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &guarantees,
    )
    .expect("catalog resolves");
    assert!(!expected.may_be_false());
    assert_eq!(context.root_lookups, 1);
    let facts = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &guarantees,
        EvaluationSettings::default(),
    )
    .expect("catalog resolves");
    assert_eq!(facts.evaluation(), &expected);
    assert_eq!(facts.get(&expression).expect("root facts").base(), &expected);
    assert_eq!(context.root_lookups, 2);
    let narrowed = implied(
        &expression,
        Outcomes::NOT_FALSE,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &guarantees,
    )
    .expect("catalog resolves");
    assert!(narrowed.reference(&"x".to_owned()).is_none());
    assert_eq!(context.root_lookups, 3);
}

#[test]
fn root_relabel_preserves_null_inference() {
    let expression = common::parse("s");
    let mut context = Catalog::new(&expression);
    context.conversion = Some(Coercion {
        target: Type::Builtin(BuiltinType::Text),
        steps: vec![CoercionStep::Relabel(2)],
    });
    let narrowed = implied(
        &expression,
        Outcomes::NULL,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &Guarantees::new(),
    )
    .expect("catalog resolves");
    assert!(narrowed.reference(&"s".to_owned()).expect("reference narrowed").is_always_null());
    assert_eq!(context.root_lookups, 1);
}

#[test]
fn no_root_conversion_preserves_builtin_inference() {
    let expression = common::parse("s = 'x' AND lower('X') = 'x'");
    let mut context = common::Ctx::with_columns(vec![(
        "s".to_owned(),
        common::column(Type::Builtin(BuiltinType::Text), false),
    )])
    .with_callee(
        "lower",
        common::builtin_callee(
            sqlparser_expr_eval::Builtin::Lower,
            Type::Builtin(BuiltinType::Text),
        ),
    );
    let guarantees = Guarantees::new();
    let expected = evaluate(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &guarantees,
    )
    .expect("context resolves");
    let facts = evaluate_with_facts(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &guarantees,
        EvaluationSettings::default(),
    )
    .expect("context resolves");
    assert_eq!(facts.evaluation(), &expected);
    let narrowed = implied(
        &expression,
        Outcomes::NOT_FALSE,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut context,
        &guarantees,
    )
    .expect("context resolves");
    assert_eq!(
        narrowed.reference(&"s".to_owned()).expect("reference narrowed").constant(),
        Some(&PgValue::Text("x".to_owned())),
    );
}

#[test]
fn coercion_volatility_classifies_catalog_functions_and_builtins() {
    let expression = common::parse("TRUE");
    let mut context = Catalog::new(&expression);
    for (handle, expected) in [
        (0, Volatility::Immutable),
        (1, Volatility::Immutable),
        (2, Volatility::Stable),
        (3, Volatility::Volatile),
    ] {
        let conversion = Coercion {
            target: Type::Builtin(BuiltinType::Boolean),
            steps: vec![CoercionStep::Function(handle)],
        };
        assert_eq!(
            sqlparser_expr_eval::coercion_volatility(&mut context, &conversion)
                .expect("catalog resolves"),
            expected,
        );
    }
}

#[test]
fn coercion_volatility_bounds_nested_array_plans() {
    let expression = common::parse("TRUE");
    let mut context = Catalog::new(&expression);
    let mut conversion =
        Coercion { target: Type::Builtin(BuiltinType::Integer), steps: Vec::new() };
    for _ in 0..200 {
        conversion = Coercion {
            target: Type::Builtin(BuiltinType::Integer),
            steps: vec![CoercionStep::Array { element: conversion }],
        };
    }
    assert_eq!(
        sqlparser_expr_eval::coercion_volatility(&mut context, &conversion)
            .expect("catalog resolves"),
        Volatility::Volatile,
    );
}
