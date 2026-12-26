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
    Callee, CastDescription, CastResolution, Coercion, CoercionStep, Context, Guarantees,
    OperatorCoercions, OperatorDescription, Raises, Resolved, Type, evaluate,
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
                .with_raises(Raises::Never),
            }));
        }
        Ok(matches!(expression, Expr::Identifier(identifier) if identifier.value == "x").then(
            || {
                Resolved {
                    reference: "x",
                    evaluation: sqlparser_expr_eval::Evaluation::unknown(Type::Builtin(
                        BuiltinType::Integer,
                    ))
                    .with_raises(Raises::Never),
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
    ) -> Result<CastResolution<Self::Cast, Self::Type>, Self::Error> {
        let Expr::Cast { data_type, .. } = expression else {
            return Ok(CastResolution::Unresolved);
        };
        Ok(self.data_type(data_type).map_or(CastResolution::Unresolved, |target| {
            CastResolution::Coercion(Coercion {
                steps: vec![CoercionStep::LiteralInput { type_name: target.clone() }],
                target,
            })
        }))
    }

    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<OperatorCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error>
    {
        let operator = selected_operator(expression);
        if matches!(expression, Expr::BinaryOp { left, .. } if matches!(&**left, Expr::Identifier(_)))
        {
            return Ok(Some(OperatorCoercions {
                operator,
                left: Some(bigint_conversion()),
                right: Some(Coercion { target: Type::Builtin(BuiltinType::Bigint), steps: vec![] }),
            }));
        }
        if matches!(expression, Expr::BinaryOp { .. }) {
            Ok(Some(OperatorCoercions {
                operator,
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
        handle: &Self::Operator,
    ) -> Result<
        Option<
            OperatorDescription<Self::Operator, Self::Function, Self::OperatorFamily, Self::Type>,
        >,
        Self::Error,
    > {
        let mut description = OperatorDescription::builtin(
            sqlparser::ast::BinaryOperator::Eq,
            Type::Builtin(BuiltinType::Boolean),
        );
        if *handle == 2 {
            description.builtin = None;
            description.function = Some(20);
        }
        Ok(Some(description))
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
        if *handle == 20 {
            return Ok(Some(Callee::new(
                None,
                NullInput::Strict,
                NullResult::OnlyOnNullInput,
                Volatility::Immutable,
                CalleeKind::Normal,
                Type::Builtin(BuiltinType::Boolean),
                false,
                false,
                false,
                20,
            )));
        }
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
            Ok(sqlparser_expr_eval::Evaluation::raising(
                Type::Catalog(1),
                Some(sqlparser_expr_eval::sqlstate::pg::CHECK_VIOLATION),
            ))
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
        expression: &Expr,
    ) -> Result<
        Option<sqlparser_expr_eval::QuantifiedCoercions<Self::Operator, Self::Cast, Self::Type>>,
        Self::Error,
    > {
        let comparison = match expression {
            Expr::AnyOp { left, .. } | Expr::AllOp { left, .. }
                if matches!(left.as_ref(), Expr::Identifier(_)) =>
            {
                OperatorCoercions {
                    operator: selected_operator(expression),
                    left: Some(bigint_conversion()),
                    right: None,
                }
            }
            _ => comparison(),
        };
        Ok(Some(sqlparser_expr_eval::QuantifiedCoercions::Scalar {
            comparison,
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
    let result = evaluate(&expression, &dialect, &mut FailingCast, &Guarantees::new());
    assert_eq!(result, Err("cast lookup failed"));
    let facts = sqlparser_expr_eval::evaluate_with_facts(
        &expression,
        &dialect,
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
    let evaluation = evaluate(&expression, &dialect, &mut Catalog, &Guarantees::new())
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
    evaluate(&expression, &dialect, &mut Catalog, &Guarantees::new())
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
    let guarantees =
        implied(&expression, Outcomes::TRUE, &dialect, &mut Catalog, &Guarantees::new())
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
                evaluation: sqlparser_expr_eval::Evaluation::raising(None, None),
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
        let evaluation = evaluate(&expression, &dialect, &mut MissingPlans, &Guarantees::new())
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
        let evaluation = evaluate(&expression, &dialect, &mut MissingPlans, &Guarantees::new())
            .expect("infallible");
        assert!(!evaluation.always_raises(), "{text}: {evaluation:?}");
    }
}

/// A catalog that resolves no operator and reports PostgreSQL's refusal of
/// `+` when `refuses` holds.
struct AmbiguousPlus {
    refuses: bool,
    message: Option<&'static str>,
}

impl Context for AmbiguousPlus {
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
        _: &Expr,
    ) -> Result<Option<Resolved<Self::Reference, Self::Type>>, Self::Error> {
        Ok(None)
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<Self::Type>>, Self::Error> {
        Ok(Vec::new())
    }

    fn parse_refusal(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<sqlstate::SqlState>, Self::Error> {
        Ok(matches!(expression, Expr::BinaryOp { op: sqlparser::ast::BinaryOperator::Plus, .. })
            .then_some(sqlstate::pg::AMBIGUOUS_FUNCTION)
            .filter(|_| self.refuses))
    }

    fn parse_refusal_message(&mut self, _: &Expr) -> Result<Option<String>, Self::Error> {
        Ok(self.message.map(Into::into))
    }
}

#[test]
fn a_catalog_refusal_raises_whatever_decides_the_expression() {
    let dialect = PostgreSqlDialect {};
    let expression = Parser::new(&dialect)
        .try_with_sql("TRUE OR '2024-01-31' + NULL = '2024-02-01'")
        .expect("SQL")
        .parse_expr()
        .expect("expression");
    let refused = evaluate(
        &expression,
        &dialect,
        &mut AmbiguousPlus { refuses: true, message: None },
        &Guarantees::new(),
    )
    .expect("infallible");
    assert!(refused.always_raises(), "{refused:?}");
    assert_eq!(refused.raises(), Raises::Only(sqlstate::pg::AMBIGUOUS_FUNCTION));
    assert_eq!(refused.parse_refusal_message(), Some("operator is not unique: unknown + unknown"),);
    let mut catalog = AmbiguousPlus { refuses: true, message: Some("the catalog's message") };
    let worded = evaluate(&expression, &dialect, &mut catalog, &Guarantees::new());
    let worded = worded.expect("infallible");
    assert_eq!(worded.parse_refusal_message(), Some("the catalog's message"));
    let resolved = evaluate(
        &expression,
        &dialect,
        &mut AmbiguousPlus { refuses: false, message: None },
        &Guarantees::new(),
    )
    .expect("infallible");
    assert_eq!(resolved.outcomes(), sqlparser_expr_eval::Outcomes::TRUE);
}

/// A catalog of typed columns that refuses every operator and call with the
/// SQLSTATE it holds and words no message.
struct Refusing(sqlstate::SqlState);

impl Context for Refusing {
    type Reference = String;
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
        let Expr::Identifier(name) = expression else { return Ok(None) };
        let ty = match name.value.as_str() {
            "n" => BuiltinType::Bigint,
            "s" => BuiltinType::Text,
            "b" => BuiltinType::Boolean,
            "d" => BuiltinType::Date,
            "payload" => BuiltinType::Json,
            "bin" => BuiltinType::Jsonb,
            _ => return Ok(None),
        };
        let evaluation =
            sqlparser_expr_eval::Evaluation::unknown(Type::Builtin(ty)).with_raises(Raises::Never);
        Ok(Some(Resolved { reference: name.value.clone(), evaluation }))
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<Self::Type>>, Self::Error> {
        Ok(Vec::new())
    }

    fn parse_refusal(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<sqlstate::SqlState>, Self::Error> {
        Ok((!matches!(expression, Expr::Identifier(_))).then_some(self.0))
    }
}

/// The messages PostgreSQL 18.7 reports, worded from the operand types of an
/// operator the catalog refuses.
#[test]
fn a_catalog_refusal_names_the_operator_and_its_operand_types() {
    let read = |sqlstate, sql: &str| {
        let dialect = PostgreSqlDialect {};
        let expression = Parser::new(&dialect)
            .try_with_sql(sql)
            .expect("SQL parses")
            .parse_expr()
            .expect("expression parses");
        evaluate(&expression, &dialect, &mut Refusing(sqlstate), &Guarantees::new())
            .expect("infallible")
    };
    for (sql, message) in [
        ("n LIKE s", "operator does not exist: bigint ~~ text"),
        ("n NOT LIKE s", "operator does not exist: bigint !~~ text"),
        ("n ILIKE s", "operator does not exist: bigint ~~* text"),
        ("n NOT ILIKE s", "operator does not exist: bigint !~~* text"),
        ("n || b", "operator does not exist: bigint || boolean"),
        ("- b", "operator does not exist: - boolean"),
        ("payload = payload", "operator does not exist: json = json"),
        ("payload IS DISTINCT FROM payload", "operator does not exist: json = json"),
        ("payload IS NOT DISTINCT FROM payload", "operator does not exist: json = json"),
        ("NULLIF(d, bin)", "operator does not exist: date = jsonb"),
        ("n IS DISTINCT FROM n", "operator does not exist: bigint = bigint"),
        ("n ### s", "operator does not exist: bigint ### text"),
    ] {
        let evaluation = read(sqlstate::pg::UNDEFINED_FUNCTION, sql);
        assert_eq!(evaluation.parse_refusal_message(), Some(message), "{sql}");
    }
    // No operator, a qualified one, a row whose refused field is unknown, and
    // a SQLSTATE of another refusal.
    for (sqlstate, sql) in [
        (sqlstate::pg::UNDEFINED_FUNCTION, "lower(n)"),
        (sqlstate::pg::UNDEFINED_FUNCTION, "n SIMILAR TO s"),
        (sqlstate::pg::UNDEFINED_FUNCTION, "n OPERATOR(pg_catalog.+) b"),
        (sqlstate::pg::UNDEFINED_FUNCTION, "(n, s) = (n, d)"),
        (sqlstate::pg::DATATYPE_MISMATCH, "n || b"),
        (sqlstate::pg::DATATYPE_MISMATCH, "b AND b"),
    ] {
        let evaluation = read(sqlstate, sql);
        assert_eq!(evaluation.parse_refusal(), Some(Raises::Only(sqlstate)), "{sql}");
        assert_eq!(evaluation.parse_refusal_message(), None, "{sql}");
    }
}

/// The columns `n bigint`, `b boolean`, `d date`, `ts timestamp`,
/// `tz timestamptz` and the enum `m` of a catalog that compares through the
/// column's type, reading an untyped literal through that type's input
/// function, joins only inputs of one type, reads a literal root as
/// `numeric(3,1)`, resolves no range, list or `NULLIF`, refuses `- NULL`,
/// `NULL + NULL` and a range over `n` whose lower bound is `b`, and knows `%`
/// to divide by zero as it runs.
struct Table;

/// The enum type of `m`.
const MOOD: u32 = 7;

static MOODS: std::sync::LazyLock<[String; 2]> =
    std::sync::LazyLock::new(|| ["sad".into(), "happy".into()]);

impl Context for Table {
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
        Ok(column(expression).map(|(reference, ty)| {
            Resolved {
                reference,
                evaluation: sqlparser_expr_eval::Evaluation::unknown(ty).with_raises(Raises::Never),
            }
        }))
    }

    fn enum_labels(&self, handle: &u32) -> Option<&[String]> {
        (*handle == MOOD).then_some(MOODS.as_slice())
    }

    fn expression(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<sqlparser_expr_eval::Evaluation<u32>>, Self::Error> {
        Ok(matches!(expression, Expr::BinaryOp { op: sqlparser::ast::BinaryOperator::Modulo, .. })
            .then(|| {
                sqlparser_expr_eval::Evaluation::raising(
                    Type::Builtin(BuiltinType::Bigint),
                    Some(sqlstate::pg::DIVISION_BY_ZERO),
                )
            }))
    }

    fn parse_refusal(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<sqlstate::SqlState>, Self::Error> {
        let null = |operand: &Expr| matches!(operand, Expr::Value(value) if value.value == sqlparser::ast::Value::Null);
        Ok(match expression {
            Expr::UnaryOp { op: sqlparser::ast::UnaryOperator::Minus, expr } => {
                null(expr).then_some(sqlstate::pg::AMBIGUOUS_FUNCTION)
            }
            Expr::BinaryOp { left, op: sqlparser::ast::BinaryOperator::Plus, right } => {
                (null(left) && null(right)).then_some(sqlstate::pg::AMBIGUOUS_FUNCTION)
            }
            Expr::Between { low, .. } => {
                (column_type(low) == Some(BuiltinType::Boolean))
                    .then_some(sqlstate::pg::UNDEFINED_FUNCTION)
            }
            _ => None,
        })
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<Self::Type>>, Self::Error> {
        Ok(Vec::new())
    }

    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<OperatorCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error>
    {
        let Expr::BinaryOp { left, op, right } = expression else { return Ok(None) };
        let target =
            column_type(left).or_else(|| column_type(right)).unwrap_or(BuiltinType::Bigint);
        Ok(Some(OperatorCoercions {
            operator: u32::from(*op == sqlparser::ast::BinaryOperator::Gt),
            left: Some(input_conversion(left, target)),
            right: Some(input_conversion(right, target)),
        }))
    }

    fn case_comparison(
        &mut self,
        expression: &Expr,
        position: usize,
    ) -> Result<Option<OperatorCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error>
    {
        let Expr::Case { operand: Some(tested), conditions, .. } = expression else {
            return Ok(None);
        };
        let target = column_type(tested).unwrap_or(BuiltinType::Bigint);
        Ok(conditions.get(position).map(|branch| {
            OperatorCoercions {
                operator: 0,
                left: Some(input_conversion(tested, target)),
                right: Some(input_conversion(&branch.condition, target)),
            }
        }))
    }

    fn operator(
        &mut self,
        handle: &Self::Operator,
    ) -> Result<
        Option<
            OperatorDescription<Self::Operator, Self::Function, Self::OperatorFamily, Self::Type>,
        >,
        Self::Error,
    > {
        let operator = if *handle == 1 {
            sqlparser::ast::BinaryOperator::Gt
        } else {
            sqlparser::ast::BinaryOperator::Eq
        };
        Ok(Some(OperatorDescription::builtin(operator, Type::Builtin(BuiltinType::Boolean))))
    }

    fn common_type(
        &mut self,
        _: sqlparser_expr_eval::CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<sqlparser_expr_eval::CommonType<Self::Cast, Self::Type>>, Self::Error> {
        let mut types = inputs.iter().filter_map(|input| input_type(input));
        let Some(target) = types.next() else { return Ok(None) };
        if types.any(|ty| ty != target) {
            return Ok(None);
        }
        Ok(Some(sqlparser_expr_eval::CommonType {
            target: Type::Builtin(target),
            inputs: inputs.iter().map(|input| input_conversion(input, target)).collect(),
        }))
    }

    fn root_conversion(
        &mut self,
        root: &Expr,
    ) -> Result<Option<Coercion<Self::Cast, Self::Type>>, Self::Error> {
        let numeric =
            Type::Builtin(BuiltinType::Numeric(sql_values::postgres::NumericTypmod::new(3, 1)));
        Ok(untyped(root).then(|| {
            Coercion {
                steps: vec![CoercionStep::LiteralInput { type_name: numeric.clone() }],
                target: numeric,
            }
        }))
    }
}

fn column(expression: &Expr) -> Option<(&'static str, Type<u32>)> {
    let Expr::Identifier(identifier) = expression else { return None };
    let (name, builtin) = match identifier.value.as_str() {
        "n" => ("n", BuiltinType::Bigint),
        "b" => ("b", BuiltinType::Boolean),
        "d" => ("d", BuiltinType::Date),
        "ts" => ("ts", BuiltinType::Timestamp(None)),
        "tz" => ("tz", BuiltinType::TimestampTz(None)),
        "m" => return Some(("m", Type::Catalog(MOOD))),
        _ => return None,
    };
    Some((name, Type::Builtin(builtin)))
}

fn column_type(expression: &Expr) -> Option<BuiltinType> {
    column(expression).and_then(|(_, ty)| ty.builtin())
}

fn untyped(expression: &Expr) -> bool {
    matches!(
        expression,
        Expr::Value(sqlparser::ast::ValueWithSpan {
            value: sqlparser::ast::Value::SingleQuotedString(_),
            ..
        })
    )
}

/// The type of `expression`, `None` for an untyped literal.
fn input_type(expression: &Expr) -> Option<BuiltinType> {
    match expression {
        Expr::Value(value) => {
            match value.value {
                sqlparser::ast::Value::Number(..) => Some(BuiltinType::Integer),
                sqlparser::ast::Value::Boolean(_) => Some(BuiltinType::Boolean),
                _ => None,
            }
        }
        _ => column_type(expression),
    }
}

/// `expression` read as `target`, an untyped literal through its input
/// function.
fn input_conversion(expression: &Expr, target: BuiltinType) -> Coercion<u32, u32> {
    let target = Type::Builtin(target);
    let steps = if untyped(expression) {
        vec![CoercionStep::LiteralInput { type_name: target.clone() }]
    } else {
        Vec::new()
    };
    Coercion { target, steps }
}

/// `sql` read over [`Table`] under `dialect`.
fn read_table(
    dialect: &dyn sqlparser_expr_eval::EvalDialect<Table>,
    sql: &str,
) -> sqlparser_expr_eval::Evaluation<u32> {
    let expression = Parser::new(&PostgreSqlDialect {})
        .try_with_sql(sql)
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    evaluate(&expression, dialect, &mut Table, &Guarantees::new()).expect("infallible")
}

/// PostgreSQL 18.7 refuses each of these over an empty table while it parses
/// it, and runs each sibling without the refused term.
#[test]
fn a_catalog_reads_parse_refusals_whatever_the_rows() {
    let postgres = PostgreSqlDialect {};
    let pg = |sqlstate| Some(Raises::Only(sqlstate));
    for (sql, refusal) in [
        ("COALESCE(n, TRUE) = 1", pg(sqlstate::pg::DATATYPE_MISMATCH)),
        ("n > 0 OR ARRAY[n, TRUE] IS NULL", pg(sqlstate::pg::DATATYPE_MISMATCH)),
        ("CASE n WHEN 1 THEN 1 ELSE TRUE END IS NULL", pg(sqlstate::pg::DATATYPE_MISMATCH)),
        ("b OR n", pg(sqlstate::pg::DATATYPE_MISMATCH)),
        ("n > 0 OR n", pg(sqlstate::pg::DATATYPE_MISMATCH)),
        ("CASE WHEN n > 0 THEN 1 ELSE 'x' END = 1", pg(sqlstate::pg::INVALID_TEXT_REPRESENTATION)),
        ("COALESCE(n, 'x') = 1", pg(sqlstate::pg::INVALID_TEXT_REPRESENTATION)),
        ("TRUE OR n = 'abc'", pg(sqlstate::pg::INVALID_TEXT_REPRESENTATION)),
        ("n > 0 OR n = 'abc'", pg(sqlstate::pg::INVALID_TEXT_REPRESENTATION)),
        ("n > 0 OR d = 'garbage'", pg(sqlstate::pg::INVALID_DATETIME_FORMAT)),
        ("n > 0 OR ts = '2024-13-45'", pg(sqlstate::pg::DATETIME_FIELD_OVERFLOW)),
        (
            "n > 0 OR (tz > '2024-01-01' AND n = 'abc')",
            pg(sqlstate::pg::INVALID_TEXT_REPRESENTATION),
        ),
        (
            "(timestamptz '2024-01-31 23:00:00+00' IS NOT NULL) OR (n = 'abc')",
            pg(sqlstate::pg::INVALID_TEXT_REPRESENTATION),
        ),
        ("'abc'", pg(sqlstate::pg::INVALID_TEXT_REPRESENTATION)),
        ("COALESCE(n, 1) = 1", None),
        ("b OR n > 0", None),
        ("n > 0 OR n = '5'", None),
        ("COALESCE(n, '5') = 1", None),
        // The owner of an enum may create its cast to `boolean`.
        ("n > 0 OR m", None),
        ("n > 0 OR n = ANY(n)", pg(sqlstate::pg::WRONG_OBJECT_TYPE)),
        ("n = ANY(ARRAY[n])", None),
        ("n = ANY(SELECT n)", None),
    ] {
        assert_eq!(read_table(&postgres, sql).parse_refusal(), refusal, "{sql}");
    }
    for (sql, message) in [
        ("COALESCE(n, TRUE) = 1", "COALESCE types bigint and boolean cannot be matched"),
        ("b OR n", "argument of OR must be type boolean, not type bigint"),
        ("n > 0 OR n = 'abc'", "invalid input syntax for type bigint: \"abc\""),
        ("n > 0 OR n = ANY(n)", "op ANY/ALL (array) requires array on right side"),
    ] {
        assert_eq!(read_table(&postgres, sql).parse_refusal_message(), Some(message), "{sql}");
    }
    // PostgreSQL reads `n = 'abc'` before it joins the results.
    let case =
        read_table(&postgres, "CASE WHEN n = 'abc' THEN 1 ELSE TRUE END = 1").parse_refusal();
    assert!(case.is_some_and(|raises| raises != Raises::Only(sqlstate::pg::DATATYPE_MISMATCH)));
    // The input function reads the root without its modifier, which the
    // assignment checks as it runs.
    let overflow = read_table(&postgres, "'12345'");
    assert_eq!(overflow.parse_refusal(), None);
    assert_eq!(overflow.raises(), Raises::Only(sqlstate::pg::NUMERIC_VALUE_OUT_OF_RANGE));
    let generic = sqlparser::dialect::GenericDialect {};
    for sql in [
        "n = ANY(n)",
        "n > 0 OR n = 'abc'",
        "b OR n",
        "COALESCE(n, TRUE) = 1",
        "ARRAY[n, TRUE] IS NULL",
        "'abc'",
    ] {
        assert_eq!(read_table(&generic, sql).parse_refusal(), None, "{sql}");
    }
}

fn selected_operator(expression: &Expr) -> u32 {
    let (Expr::BinaryOp { op: operator, .. }
    | Expr::AnyOp { compare_op: operator, .. }
    | Expr::AllOp { compare_op: operator, .. }) = expression
    else {
        return 1;
    };
    if matches!(operator, sqlparser::ast::BinaryOperator::PGCustomBinaryOperator(parts)
        if parts.first().is_some_and(|schema| schema == "app"))
    {
        2
    } else {
        1
    }
}

#[test]
fn qualified_builtin_equality_premise_narrows() {
    let dialect = PostgreSqlDialect {};
    for sql in ["x OPERATOR(pg_catalog.=) 5::bigint", "x > 5::bigint"] {
        let expression = Parser::new(&dialect)
            .try_with_sql(sql)
            .expect("SQL parses")
            .parse_expr()
            .expect("expression parses");
        let guarantees = sqlparser_expr_eval::implied(
            &expression,
            sqlparser_expr_eval::Outcomes::TRUE,
            &dialect,
            &mut Catalog,
            &Guarantees::new(),
        )
        .expect("resolution is infallible");
        assert_eq!(
            guarantees.reference(&"x").and_then(sqlparser_expr_eval::Evaluation::constant),
            Some(&PgValue::Integer(5)),
            "{sql}",
        );
    }
}

#[test]
fn qualified_user_operator_does_not_narrow() {
    let dialect = PostgreSqlDialect {};
    for sql in
        ["x OPERATOR(app.=) 5::bigint", "x = ANY (ARRAY[5::bigint])", "x = ALL (ARRAY[5::bigint])"]
    {
        let mut expression = Parser::new(&dialect)
            .try_with_sql(sql)
            .expect("SQL parses")
            .parse_expr()
            .expect("expression parses");
        if let Expr::AnyOp { compare_op, .. } | Expr::AllOp { compare_op, .. } = &mut expression {
            *compare_op = sqlparser::ast::BinaryOperator::PGCustomBinaryOperator(vec![
                "app".into(),
                "=".into(),
            ]);
        }
        let guarantees = sqlparser_expr_eval::implied(
            &expression,
            sqlparser_expr_eval::Outcomes::TRUE,
            &dialect,
            &mut Catalog,
            &Guarantees::new(),
        )
        .expect("resolution is infallible");
        assert!(guarantees.reference(&"x").is_none(), "{sql}");
        assert!(!guarantees.is_impossible(), "{sql}");
    }
}

#[test]
fn qualified_quantified_builtin_equality_narrows() {
    let dialect = PostgreSqlDialect {};
    for sql in ["x = ANY (ARRAY[5::bigint])", "x = ALL (ARRAY[5::bigint])"] {
        let mut expression = Parser::new(&dialect)
            .try_with_sql(sql)
            .expect("SQL parses")
            .parse_expr()
            .expect("expression parses");
        let (Expr::AnyOp { compare_op, .. } | Expr::AllOp { compare_op, .. }) = &mut expression
        else {
            panic!("expected quantified comparison");
        };
        *compare_op = sqlparser::ast::BinaryOperator::PGCustomBinaryOperator(vec![
            "pg_catalog".into(),
            "=".into(),
        ]);
        let guarantees = sqlparser_expr_eval::implied(
            &expression,
            sqlparser_expr_eval::Outcomes::TRUE,
            &dialect,
            &mut Catalog,
            &Guarantees::new(),
        )
        .expect("resolution is infallible");
        assert_eq!(
            guarantees.reference(&"x").and_then(sqlparser_expr_eval::Evaluation::constant),
            Some(&PgValue::Integer(5)),
            "{sql}",
        );
    }
}

#[test]
fn qualified_operator_forward_uses_selected_builtin() {
    let dialect = PostgreSqlDialect {};
    for (sql, expected) in [
        ("'5' OPERATOR(pg_catalog.=) 5::int", Some(PgValue::Boolean(true))),
        ("'5' OPERATOR(pg_catalog.>) 5::int", Some(PgValue::Boolean(true))),
        ("'5' OPERATOR(app.=) 5::int", None),
    ] {
        let expression = Parser::new(&dialect)
            .try_with_sql(sql)
            .expect("SQL parses")
            .parse_expr()
            .expect("expression parses");
        let evaluation = evaluate(&expression, &dialect, &mut Catalog, &Guarantees::new())
            .expect("resolution is infallible");
        assert_eq!(evaluation.constant(), expected.as_ref(), "{sql}");
    }
}

struct RowCatalog {
    missing: bool,
}

impl Context for RowCatalog {
    type Reference = &'static str;
    type Type = u32;
    type Operator = u32;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = Infallible;
    type Error = Infallible;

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

    fn operator(
        &mut self,
        handle: &Self::Operator,
    ) -> Result<
        Option<
            OperatorDescription<Self::Operator, Self::Function, Self::OperatorFamily, Self::Type>,
        >,
        Self::Error,
    > {
        let mut description = Catalog.operator(handle)?;
        if *handle == NOT_EQUAL
            && let Some(description) = description.as_mut()
        {
            description.builtin = Some(sqlparser::ast::BinaryOperator::NotEq);
        }
        Ok(description)
    }

    fn row_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<
        Option<Vec<Option<OperatorCoercions<Self::Operator, Self::Cast, Self::Type>>>>,
        Self::Error,
    > {
        let operator = match expression {
            Expr::BinaryOp { op: sqlparser::ast::BinaryOperator::NotEq, .. } => NOT_EQUAL,
            _ => 1,
        };
        let field = || OperatorCoercions { operator, left: Some(integer_input()), right: None };
        Ok(Some(vec![Some(field()), (!self.missing).then(field)]))
    }

    fn quantified_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<
        Option<sqlparser_expr_eval::QuantifiedCoercions<Self::Operator, Self::Cast, Self::Type>>,
        Self::Error,
    > {
        Ok(Some(sqlparser_expr_eval::QuantifiedCoercions::Row(vec![
            Some(OperatorCoercions { operator: 1, left: Some(integer_input()), right: None }),
            (!self.missing).then_some(OperatorCoercions {
                operator: 1,
                left: Some(integer_input()),
                right: None,
            }),
        ])))
    }

    fn query(
        &mut self,
        _: &sqlparser::ast::Query,
        _: &Guarantees<Self::Reference, Self::Type>,
    ) -> Result<sqlparser_expr_eval::QueryEvaluation<Self::Type>, Self::Error> {
        Ok(sqlparser_expr_eval::QueryEvaluation::new(
            sqlparser_expr_eval::Rows::new(false, true, false),
            Some(
                [1, 2]
                    .into_iter()
                    .map(|value| {
                        sqlparser_expr_eval::Evaluation::known(
                            PgValue::Integer(value),
                            Type::Builtin(BuiltinType::Integer),
                        )
                    })
                    .collect(),
            ),
            false,
        ))
    }
}

const NOT_EQUAL: u32 = 6;

/// `sql` read under PostgreSQL through `context`.
fn read_under<C: Context<Reference = &'static str, Type = u32, Error = Infallible>>(
    sql: &str,
    context: &mut C,
) -> sqlparser_expr_eval::Evaluation<u32> {
    let dialect = PostgreSqlDialect {};
    let expression = Parser::new(&dialect)
        .try_with_sql(sql)
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    let Ok(evaluation) = evaluate(&expression, &dialect, context, &Guarantees::new());
    evaluation
}

#[test]
fn row_comparison_plans_apply_each_field_conversion() {
    for (sql, expected) in [
        ("('1', '2') = (1, 2)", true),
        ("ROW('1', '2') = ROW(1, 2)", true),
        ("('1', '2') <> (1, 2)", false),
        ("('1', '3') = (1, 2)", false),
        ("('1', '3') <> (1, 2)", true),
    ] {
        let evaluation = read_under(sql, &mut RowCatalog { missing: false });
        assert_eq!(evaluation.constant(), Some(&PgValue::Boolean(expected)), "{sql}");
        assert!(!evaluation.may_raise(), "{sql}");
    }
    for sql in ["('1', '2') = (1, 2)", "('1', '2') <> (1, 2)"] {
        assert!(read_under(sql, &mut RowCatalog { missing: true }).constant().is_none(), "{sql}");
        let unanswered = read_under(sql, &mut Catalog);
        assert!(unanswered.constant().is_none() && unanswered.may_raise(), "{sql}");
    }
    let unequal = read_under("('1', '2') = (1, 2, 3)", &mut RowCatalog { missing: false });
    assert!(unequal.always_raises());
    let miscounted = read_under("('1', '2', '3') = (1, 2, 3)", &mut RowCatalog { missing: false });
    assert!(miscounted.constant().is_none() && !miscounted.always_raises());
}

#[test]
fn row_subquery_plans_apply_each_field_conversion() {
    for sql in [
        "('1', '2') = ANY (SELECT 1, 2)",
        "ROW('1', '2') = ALL (SELECT 1, 2)",
        "('1', '2') IN (SELECT 1, 2)",
        "('1', '2') NOT IN (SELECT 1, 2)",
    ] {
        let dialect = PostgreSqlDialect {};
        let expression = Parser::new(&dialect)
            .try_with_sql(sql)
            .expect("SQL parses")
            .parse_expr()
            .expect("expression parses");
        let evaluation =
            evaluate(&expression, &dialect, &mut RowCatalog { missing: false }, &Guarantees::new())
                .expect("resolution is infallible");
        assert_eq!(
            evaluation.constant(),
            Some(&PgValue::Boolean(!sql.contains("NOT IN"))),
            "{sql}"
        );
        assert!(!evaluation.may_raise(), "{sql}");
        let unresolved =
            evaluate(&expression, &dialect, &mut RowCatalog { missing: true }, &Guarantees::new())
                .expect("resolution is infallible");
        assert!(unresolved.constant().is_none(), "{sql}");
        assert!(unresolved.may_raise(), "{sql}");
    }
}

/// PostgreSQL 18.7 parses every operand of a range, a list, `NULLIF` and
/// `CASE`, those a row may leave unread included.
#[test]
fn an_unresolved_operation_reads_the_refusals_of_operands_it_may_skip() {
    let postgres = PostgreSqlDialect {};
    let pg = |sqlstate| Some(Raises::Only(sqlstate));
    for (sql, refusal) in [
        ("n BETWEEN (- NULL) AND 1", pg(sqlstate::pg::AMBIGUOUS_FUNCTION)),
        ("(- NULL) BETWEEN n AND 1", pg(sqlstate::pg::AMBIGUOUS_FUNCTION)),
        ("n BETWEEN 1 AND (- NULL)", pg(sqlstate::pg::AMBIGUOUS_FUNCTION)),
        ("n BETWEEN NULL AND (- NULL)", pg(sqlstate::pg::AMBIGUOUS_FUNCTION)),
        ("n NOT BETWEEN 1 AND (- NULL)", pg(sqlstate::pg::AMBIGUOUS_FUNCTION)),
        ("NOT (n BETWEEN NULL AND (- NULL))", pg(sqlstate::pg::AMBIGUOUS_FUNCTION)),
        ("NOT (n BETWEEN 1 AND (NULL + NULL))", pg(sqlstate::pg::AMBIGUOUS_FUNCTION)),
        ("n IN (1, NULL + NULL)", pg(sqlstate::pg::AMBIGUOUS_FUNCTION)),
        // PostgreSQL resolves `n >= b` before it reads the upper bound.
        ("n BETWEEN b AND (- NULL)", pg(sqlstate::pg::UNDEFINED_FUNCTION)),
        ("n BETWEEN 1 AND 2", None),
        ("n % 0 BETWEEN 1 AND (- NULL)", pg(sqlstate::pg::AMBIGUOUS_FUNCTION)),
        ("n IN (1, - NULL)", pg(sqlstate::pg::AMBIGUOUS_FUNCTION)),
        ("n NOT IN (1, 2, - NULL)", pg(sqlstate::pg::AMBIGUOUS_FUNCTION)),
        ("n IN (1, 2)", None),
        ("NULLIF(n, - NULL) IS NULL", pg(sqlstate::pg::AMBIGUOUS_FUNCTION)),
        ("NULLIF(n, 1) IS NULL", None),
        (
            "CASE WHEN b THEN d WHEN (- NULL) IS NULL THEN ts END IS NULL",
            pg(sqlstate::pg::AMBIGUOUS_FUNCTION),
        ),
        (
            "CASE n WHEN 1 THEN d WHEN - NULL THEN ts END IS NULL",
            pg(sqlstate::pg::AMBIGUOUS_FUNCTION),
        ),
        ("CASE WHEN b THEN d WHEN n THEN ts END IS NULL", pg(sqlstate::pg::DATATYPE_MISMATCH)),
        ("CASE WHEN b THEN d WHEN b THEN ts END IS NULL", None),
    ] {
        assert_eq!(read_table(&postgres, sql).parse_refusal(), refusal, "{sql}");
    }
    for (sql, message) in [
        ("n BETWEEN 1 AND (- NULL)", "operator is not unique: - unknown"),
        ("n NOT BETWEEN 1 AND (- NULL)", "operator is not unique: - unknown"),
        ("n BETWEEN 1 AND (NULL + NULL)", "operator is not unique: unknown + unknown"),
    ] {
        assert_eq!(read_table(&postgres, sql).parse_refusal_message(), Some(message), "{sql}");
    }
    // An operand the operation may skip raises only where it runs.
    for (sql, always_raises) in [
        ("n % 0 BETWEEN 1 AND 2", true),
        ("n BETWEEN n % 0 AND 2", true),
        ("n BETWEEN 1 AND n % 0", false),
        ("n IN (n % 0, 1)", true),
        ("n IN (1, n % 0)", false),
        ("CASE n % 0 WHEN 1 THEN d WHEN 2 THEN ts END", true),
        ("CASE n WHEN 1 THEN d WHEN n % 0 THEN ts END", false),
    ] {
        assert_eq!(read_table(&postgres, sql).always_raises(), always_raises, "{sql}");
    }
}
