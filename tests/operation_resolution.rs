//! Catalog-selected conversions applied before expression folding.
#![cfg(test)]

use core::convert::Infallible;

use sql_values::postgres::{BuiltinType, PgValue};
use sqlparser::{
    ast::{Expr, Function},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    Callee, CastDescription, Coercion, CoercionStep, Context, Guarantees, OperatorCoercions,
    OperatorDescription, Resolved, Type, evaluate,
};

struct Catalog;

impl Context for Catalog {
    type Reference = &'static str;
    type Type = u32;
    type Operator = u32;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = Infallible;
    type Error = Infallible;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<Self::Reference, Self::Type>>, Self::Error> {
        if matches!(expression, Expr::Identifier(identifier) if identifier.value == "items") {
            return Ok(Some(Resolved {
                reference: "items",
                evaluation: sqlparser_expr_eval::Evaluation::unknown(
                    Type::Builtin(BuiltinType::Integer).array(self),
                )
                .with_error(false),
            }));
        }
        Ok(matches!(expression, Expr::Identifier(identifier) if identifier.value == "x").then(
            || {
                Resolved {
                    reference: "x",
                    evaluation: sqlparser_expr_eval::Evaluation::unknown(Type::Builtin(
                        BuiltinType::Integer,
                    ))
                    .with_error(false),
                }
            },
        ))
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<Self::Type>>, Self::Error> {
        Ok(Vec::new())
    }

    fn has_catalog(&self) -> bool {
        true
    }

    fn explicit_cast(
        &mut self,
        expression: &Expr,
        _: &Type<Self::Type>,
    ) -> Result<Option<Coercion<Self::Cast, Self::Type>>, Self::Error> {
        let Expr::Cast { data_type, .. } = expression else { return Ok(None) };
        Ok(self.data_type(data_type).map(|target| {
            Coercion {
                steps: vec![CoercionStep::LiteralInput { type_name: target.clone() }],
                target,
            }
        }))
    }

    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<OperatorCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error>
    {
        if matches!(expression, Expr::BinaryOp { left, .. } if matches!(&**left, Expr::Identifier(_)))
        {
            return Ok(Some(OperatorCoercions {
                operator: 1,
                left: Some(bigint_conversion()),
                right: Some(Coercion { target: Type::Builtin(BuiltinType::Bigint), steps: vec![] }),
            }));
        }
        if matches!(expression, Expr::BinaryOp { .. }) {
            Ok(Some(OperatorCoercions {
                operator: 1,
                left: Some(Coercion {
                    target: Type::Builtin(BuiltinType::Integer),
                    steps: vec![CoercionStep::LiteralInput {
                        type_name: Type::Builtin(BuiltinType::Integer),
                    }],
                }),
                right: Some(Coercion {
                    target: Type::Builtin(BuiltinType::Integer),
                    steps: vec![],
                }),
            }))
        } else {
            Ok(None)
        }
    }

    fn operator(
        &mut self,
        _: &Self::Operator,
    ) -> Result<
        Option<
            OperatorDescription<Self::Operator, Self::Function, Self::OperatorFamily, Self::Type>,
        >,
        Self::Error,
    > {
        Ok(Some(OperatorDescription::builtin(
            sqlparser::ast::BinaryOperator::Eq,
            Type::Builtin(BuiltinType::Boolean),
        )))
    }

    fn cast(
        &mut self,
        handle: &Self::Cast,
        _: Option<i32>,
    ) -> Result<Option<CastDescription<Self::Function>>, Self::Error> {
        use sqlparser_expr_eval::CastFunctionArity;
        if let Some(arity) = match handle {
            10 => Some(CastFunctionArity::Value),
            11 => Some(CastFunctionArity::ValueAndTypeModifier),
            12 => Some(CastFunctionArity::ValueTypeModifierAndExplicitFlag),
            _ => None,
        } {
            return Ok(Some(CastDescription::Function { function: *handle, arity }));
        }
        Ok(Some(if *handle == 3 {
            CastDescription::Builtin {
                source: BuiltinType::Varchar(None),
                target: BuiltinType::Varchar(sql_values::postgres::CharLength::new(3)),
            }
        } else if *handle == 2 {
            CastDescription::Builtin {
                source: BuiltinType::Varchar(None),
                target: BuiltinType::Text,
            }
        } else {
            CastDescription::Builtin { source: BuiltinType::Integer, target: BuiltinType::Bigint }
        }))
    }

    fn function(
        &mut self,
        handle: &Self::Function,
    ) -> Result<Option<Callee<Self::Type>>, Self::Error> {
        use sqlparser_expr_eval::{Builtin, CalleeKind, NullInput, NullResult, Volatility};
        if (10..=12).contains(handle) {
            return Ok(Some(Callee::new(
                None,
                NullInput::CalledOnNull(vec![usize::try_from(*handle - 10).expect("small index")]),
                NullResult::OnlyOnNullInput,
                Volatility::Immutable,
                CalleeKind::Normal,
                Type::Builtin(BuiltinType::Integer),
                false,
                false,
                false,
                0,
            )));
        }
        Ok(Some(Callee::new(
            Some(Builtin::Length),
            NullInput::Strict,
            NullResult::OnlyOnNullInput,
            Volatility::Immutable,
            CalleeKind::Normal,
            Type::Builtin(BuiltinType::Integer),
            false,
            true,
            false,
            0,
        )))
    }

    fn call_resolution(
        &mut self,
        _: &Expr,
    ) -> Result<
        Option<sqlparser_expr_eval::CallResolution<Self::Function, Self::Cast, Self::Type>>,
        Self::Error,
    > {
        Ok(Some(sqlparser_expr_eval::CallResolution::Function(
            sqlparser_expr_eval::CallCoercions {
                parameters: None,
                function: 1,
                arguments: vec![Some(Coercion {
                    target: Type::Builtin(BuiltinType::Text),
                    steps: vec![CoercionStep::Function(2)],
                })],
            },
        )))
    }

    fn common_type(
        &mut self,
        _: sqlparser_expr_eval::CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<sqlparser_expr_eval::CommonType<Self::Cast, Self::Type>>, Self::Error> {
        Ok(Some(sqlparser_expr_eval::CommonType {
            target: Type::Builtin(BuiltinType::Bigint),
            inputs: inputs.iter().map(|_| bigint_conversion()).collect(),
        }))
    }

    fn domain_base(&self, _: &Self::Type) -> Option<Type<Self::Type>> {
        Some(Type::Builtin(BuiltinType::Integer))
    }

    fn cast_checks(&mut self, _: &Self::Type) -> Result<bool, Self::Error> {
        Ok(true)
    }

    fn checked_cast(
        &mut self,
        _: &Self::Type,
        converted: sqlparser_expr_eval::Evaluation<Self::Type>,
    ) -> Result<sqlparser_expr_eval::Evaluation<Self::Type>, Self::Error> {
        if converted
            .constant()
            .is_some_and(|value| matches!(value, PgValue::Integer(value) if *value <= 0))
        {
            Ok(sqlparser_expr_eval::Evaluation::raising(Type::Catalog(1)))
        } else {
            Ok(converted)
        }
    }

    fn membership_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<
        Option<sqlparser_expr_eval::MembershipCoercions<Self::Operator, Self::Cast, Self::Type>>,
        Self::Error,
    > {
        let Expr::In { target: sqlparser::ast::InTarget::List(list), .. } = expression else {
            return Ok(None);
        };
        Ok(Some(sqlparser_expr_eval::MembershipCoercions {
            array: Some(sqlparser_expr_eval::ArrayCoercions {
                comparison: comparison(),
                array: None,
            }),
            elements: list
                .iter()
                .map(|_| sqlparser_expr_eval::MembershipElement::Array(Some(integer_input())))
                .collect(),
        }))
    }

    fn quantified_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<
        Option<sqlparser_expr_eval::QuantifiedCoercions<Self::Operator, Self::Cast, Self::Type>>,
        Self::Error,
    > {
        Ok(Some(sqlparser_expr_eval::QuantifiedCoercions {
            comparison: comparison(),
            elements: sqlparser_expr_eval::QuantifiedElements::Whole,
            array: None,
        }))
    }
}

struct FailingCast;

impl Context for FailingCast {
    type Reference = &'static str;
    type Type = u32;
    type Operator = u32;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = Infallible;
    type Error = &'static str;

    fn reference(
        &mut self,
        _: &Expr,
    ) -> Result<Option<Resolved<Self::Reference, Self::Type>>, Self::Error> {
        Ok(None)
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<Self::Type>>, Self::Error> {
        Ok(Vec::new())
    }

    fn has_catalog(&self) -> bool {
        true
    }

    fn operator_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<OperatorCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error>
    {
        Ok(Some(OperatorCoercions { operator: 1, left: Some(bigint_conversion()), right: None }))
    }

    fn cast(
        &mut self,
        _: &Self::Cast,
        _: Option<i32>,
    ) -> Result<Option<CastDescription<Self::Function>>, Self::Error> {
        Err("cast lookup failed")
    }
}

#[test]
fn cast_description_error_reaches_evaluate() {
    let dialect = PostgreSqlDialect {};
    let expression = Parser::new(&dialect)
        .try_with_sql("1 = 1")
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    let result = evaluate(
        &expression,
        &dialect,
        &sqlparser_expr_eval::PostgreSqlOptions::default(),
        &mut FailingCast,
        &Guarantees::new(),
    );
    assert_eq!(result, Err("cast lookup failed"));
    let facts = sqlparser_expr_eval::evaluate_with_facts(
        &expression,
        &dialect,
        &sqlparser_expr_eval::PostgreSqlOptions::default(),
        &mut FailingCast,
        &Guarantees::new(),
        sqlparser_expr_eval::EvaluationSettings::default(),
    );
    assert_eq!(facts.expect_err("cast lookup fails"), "cast lookup failed");
    let Expr::BinaryOp { left, right, .. } = &expression else { panic!("comparison") };
    let plan = OperatorCoercions { operator: 1, left: Some(bigint_conversion()), right: None };
    for (left, right, plan) in
        [(left.as_ref(), right.as_ref(), Some(&plan)), (&expression, right.as_ref(), None)]
    {
        assert_eq!(
            sqlparser_expr_eval::evaluate_comparison(
                left,
                right,
                plan,
                &dialect,
                &sqlparser_expr_eval::PostgreSqlOptions::default(),
                &mut FailingCast,
                &Guarantees::new(),
            ),
            Err("cast lookup failed"),
        );
        assert_eq!(
            sqlparser_expr_eval::implied_comparison(
                left,
                right,
                plan,
                sqlparser_expr_eval::Outcomes::TRUE,
                &dialect,
                &sqlparser_expr_eval::PostgreSqlOptions::default(),
                &mut FailingCast,
                &Guarantees::new(),
            ),
            Err("cast lookup failed"),
        );
    }
}

#[test]
fn comparison_folds_after_literal_input() {
    let dialect = PostgreSqlDialect {};
    let expression = Parser::new(&dialect)
        .try_with_sql("'01' = 1")
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    let evaluation = evaluate(
        &expression,
        &dialect,
        &sqlparser_expr_eval::PostgreSqlOptions::default(),
        &mut Catalog,
        &Guarantees::new(),
    )
    .expect("resolution is infallible");
    assert_eq!(evaluation.constant(), Some(&PgValue::Boolean(true)));
    assert!(!evaluation.may_raise());
}

fn bigint_conversion() -> Coercion<u32, u32> {
    Coercion { target: Type::Builtin(BuiltinType::Bigint), steps: vec![CoercionStep::Function(1)] }
}

fn read(sql: &str) -> sqlparser_expr_eval::Evaluation<u32> {
    let dialect = PostgreSqlDialect {};
    let expression = Parser::new(&dialect)
        .try_with_sql(sql)
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    evaluate(
        &expression,
        &dialect,
        &sqlparser_expr_eval::PostgreSqlOptions::default(),
        &mut Catalog,
        &Guarantees::new(),
    )
    .expect("resolution is infallible")
}

#[test]
fn call_folds_after_implicit_builtin_cast() {
    let value = read("length('abc'::varchar)");
    assert_eq!(value.constant(), Some(&PgValue::Integer(3)));
    assert_eq!(value.ty(), Some(&Type::Builtin(BuiltinType::Integer)));
    assert!(!value.may_raise());
}

#[test]
fn conditional_and_coalesce_use_catalog_common_type() {
    for expression in ["CASE WHEN TRUE THEN 1 ELSE 2 END", "COALESCE(NULL, 1, 2)"] {
        let value = read(expression);
        assert_eq!(value.constant(), Some(&PgValue::Integer(1)));
        assert_eq!(value.ty(), Some(&Type::Builtin(BuiltinType::Bigint)));
        assert!(!value.may_raise());
    }
}

#[test]
fn assignment_plan_applies_domain_check_after_input() {
    use sqlparser_expr_eval::{Evaluation, coerce};
    let conversion = Coercion {
        target: Type::Catalog(1),
        steps: vec![
            CoercionStep::LiteralInput { type_name: Type::Builtin(BuiltinType::Integer) },
            CoercionStep::DomainCheck { domain: 1 },
        ],
    };
    for (literal, refuses) in [("2", false), ("-1", true)] {
        let input =
            Evaluation::known(PgValue::Text(literal.into()), Type::Builtin(BuiltinType::Unknown));
        let value =
            coerce(&mut Catalog, input, &conversion).expect("domain resolution is infallible");
        assert_eq!(value.always_raises(), refuses);
        assert_eq!(value.ty(), Some(&Type::Catalog(1)));
    }
}

fn integer_input() -> Coercion<u32, u32> {
    Coercion {
        target: Type::Builtin(BuiltinType::Integer),
        steps: vec![CoercionStep::LiteralInput { type_name: Type::Builtin(BuiltinType::Integer) }],
    }
}

fn comparison() -> OperatorCoercions<u32, u32, u32> {
    OperatorCoercions { operator: 1, left: Some(integer_input()), right: Some(integer_input()) }
}

#[test]
fn membership_and_quantified_comparisons_use_element_conversions() {
    for expression in ["1 IN ('01', '02')", "1 = ANY(ARRAY[1, 2])", "1 = ALL(ARRAY[1])"] {
        let value = read(expression);
        assert_eq!(value.constant(), Some(&PgValue::Boolean(true)));
        assert!(!value.may_raise());
    }
}

#[test]
fn set_operation_common_type_preserves_input_order() {
    use sqlparser_expr_eval::CommonTypeKind;
    let dialect = PostgreSqlDialect {};
    let first = Parser::new(&dialect)
        .try_with_sql("1::smallint")
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    let second = Parser::new(&dialect)
        .try_with_sql("2::bigint")
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    let resolution = Catalog
        .common_type(CommonTypeKind::SetOperation, &[&first, &second])
        .expect("resolution is infallible")
        .expect("common type exists");
    assert_eq!(resolution.target, Type::Builtin(BuiltinType::Bigint));
    assert_eq!(resolution.inputs.len(), 2);
}

#[test]
fn injective_integer_widening_keeps_backward_narrowing() {
    use sqlparser_expr_eval::{Outcomes, implied};
    let dialect = PostgreSqlDialect {};
    let expression = Parser::new(&dialect)
        .try_with_sql("x = 5::bigint")
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    let guarantees = implied(
        &expression,
        Outcomes::TRUE,
        &dialect,
        &sqlparser_expr_eval::PostgreSqlOptions::default(),
        &mut Catalog,
        &Guarantees::new(),
    )
    .expect("resolution is infallible");
    assert_eq!(
        guarantees.reference(&"x").and_then(sqlparser_expr_eval::Evaluation::constant),
        Some(&PgValue::Integer(5))
    );
}

#[test]
fn array_constructor_uses_catalog_common_type() {
    let evaluation = read("ARRAY[1::smallint, 2::smallint]");
    let target = Type::Builtin(BuiltinType::Bigint).array(&Catalog);
    assert_eq!(evaluation.ty(), target.as_ref());
    assert!(!evaluation.may_raise());
}

#[test]
fn assignment_length_coercion_rejects_explicit_truncation() {
    use sqlparser_expr_eval::{Evaluation, coerce};
    let conversion = Coercion {
        target: Type::Builtin(BuiltinType::Varchar(sql_values::postgres::CharLength::new(3))),
        steps: vec![CoercionStep::LengthCoercion { cast: 3, typmod: 7 }],
    };
    for (text, raises) in [("abcd", true), ("abc ", false), ("éééé", true), ("ééé ", false)]
    {
        let input = Evaluation::known(
            PgValue::Text(text.into()),
            Type::Builtin(BuiltinType::Varchar(None)),
        );
        let output = coerce(&mut Catalog, input, &conversion).expect("resolution is infallible");
        assert_eq!(output.always_raises(), raises, "{text:?}");
    }
    let explicit = read("'abcd'::varchar(3)");
    assert_eq!(explicit.constant(), Some(&PgValue::Text("abc".into())));
    assert!(!explicit.may_raise());
}

#[test]
fn cast_function_injected_arguments_are_non_null() {
    use sqlparser_expr_eval::{Evaluation, coerce};
    for handle in [10, 11, 12] {
        let conversion = Coercion {
            target: Type::Builtin(BuiltinType::Integer),
            steps: vec![CoercionStep::LengthCoercion { cast: handle, typmod: 7 }],
        };
        let input = Evaluation::null(Type::Builtin(BuiltinType::Integer));
        let output = coerce(&mut Catalog, input, &conversion).expect("resolution is infallible");
        assert_eq!(output.may_be_null(), handle == 10);
        assert!(!output.may_raise());
    }
}

#[test]
fn unlisted_array_comparisons_keep_total_operator_effects() {
    for expression in ["x = ANY(items)", "x = ALL(items)"] {
        assert!(!read(expression).may_raise(), "{expression}");
    }
}

struct MissingPlans;

impl Context for MissingPlans {
    type Reference = &'static str;
    type Type = u32;
    type Operator = u32;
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
        Ok(matches!(expression, Expr::CompoundIdentifier(_)).then(|| {
            Resolved {
                reference: "missing",
                evaluation: sqlparser_expr_eval::Evaluation::raising(None),
            }
        }))
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<Self::Type>>, Self::Error> {
        Ok(Vec::new())
    }
}

#[test]
fn missing_plans_preserve_eager_operand_failures() {
    let dialect = PostgreSqlDialect {};
    for text in [
        "-r.missing",
        "r.missing > 0",
        "0 > r.missing",
        "f(r.missing)",
        "ARRAY[r.missing]",
        "GREATEST(1, r.missing)",
        "LEAST(1, r.missing)",
        "r.missing BETWEEN 1 AND 2",
        "1 BETWEEN r.missing AND 2",
        "r.missing IN (1)",
        "1 IN (r.missing)",
        "r.missing = ANY(ARRAY[1])",
        "1 = ANY(ARRAY[r.missing])",
        "r.missing LIKE 'x'",
        "'x' LIKE r.missing",
        "CAST(r.missing AS int)",
        "COALESCE(r.missing, 1)",
        "NULLIF(r.missing, 1)",
    ] {
        let expression = Parser::new(&dialect)
            .try_with_sql(text)
            .expect("SQL")
            .parse_expr()
            .expect("expression");
        let evaluation = evaluate(
            &expression,
            &dialect,
            &sqlparser_expr_eval::PostgreSqlOptions::default(),
            &mut MissingPlans,
            &Guarantees::new(),
        )
        .expect("infallible");
        assert!(evaluation.always_raises(), "{text}: {evaluation:?}");
    }
}

#[test]
fn missing_plans_do_not_promote_skipped_operand_failures() {
    let dialect = PostgreSqlDialect {};
    for text in [
        "CASE WHEN TRUE THEN 1 ELSE r.missing END",
        "COALESCE(1, r.missing)",
        "FALSE AND r.missing",
        "TRUE OR r.missing",
        "NULLIF(NULL, r.missing)",
        "f(1)",
        "1 > 0",
    ] {
        let expression = Parser::new(&dialect)
            .try_with_sql(text)
            .expect("SQL")
            .parse_expr()
            .expect("expression");
        let evaluation = evaluate(
            &expression,
            &dialect,
            &sqlparser_expr_eval::PostgreSqlOptions::default(),
            &mut MissingPlans,
            &Guarantees::new(),
        )
        .expect("infallible");
        assert!(!evaluation.always_raises(), "{text}: {evaluation:?}");
    }
}
