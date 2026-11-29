//! Catalog plans at original expression and arm occurrences.
#![cfg(test)]

use core::convert::Infallible;

use sqlparser::{
    ast::{BinaryOperator, Expr, Function},
};
use sqlparser_expr_eval::{
    Callee, CalleeKind, CastDescription, CastFunctionArity, Coercion, CoercionStep, CommonType,
    CommonTypeKind, Context, Evaluation, NullInput, NullResult,
    OperatorCoercions, OperatorDescription, Resolved, Type,
    Volatility,
    sql_values::postgres::{BuiltinType, PgValue},
};

struct Catalog;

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
            evaluation: Evaluation::unknown(Type::Builtin(identity)).with_error(false),
        }))
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Infallible> {
        Ok(Vec::new())
    }

    fn has_catalog(&self) -> bool {
        true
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
fn coercion_volatility_classifies_catalog_functions_and_builtins() {
    let mut context = Catalog;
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
    let mut context = Catalog;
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
