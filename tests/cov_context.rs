//! Partial catalog inference and root conversions.
use core::convert::Infallible;

use sqlparser::{
    ast::{Expr, Function},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    CallCoercions, CallResolution, Callee, Coercion, CoercionStep, Context, Evaluation, Guarantees,
    OperatorCoercions, Outcomes, PostgreSqlOptions, Raises, Resolved, TextRules, Type, Volatility,
    coercion_volatility, evaluate, implied,
    sql_values::postgres::{BuiltinType, PgValue},
};

struct PartialCatalog;

impl Context for PartialCatalog {
    type Reference = String;
    type Type = u32;
    type Operator = u32;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = u32;
    type Error = Infallible;

    fn has_catalog(&self) -> bool {
        true
    }
    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, u32>>, Infallible> {
        Ok(if let Expr::Identifier(identifier) = expression {
            Some(Resolved {
                reference: identifier.value.clone(),
                evaluation: Evaluation::unknown(Type::Builtin(BuiltinType::Boolean))
                    .with_raises(Raises::Never),
            })
        } else {
            None
        })
    }
    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Infallible> {
        Ok(Vec::new())
    }
    fn operator_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<OperatorCoercions<u32, u32, u32>>, Infallible> {
        Ok(Some(OperatorCoercions { operator: 1, left: None, right: None }))
    }
    fn call_resolution(
        &mut self,
        _: &Expr,
    ) -> Result<Option<CallResolution<u32, u32, u32>>, Infallible> {
        Ok(Some(CallResolution::Function(CallCoercions {
            function: 1,
            arguments: vec![],
            parameters: None,
        })))
    }
    fn common_type(
        &mut self,
        _: sqlparser_expr_eval::CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<sqlparser_expr_eval::CommonType<u32, u32>>, Infallible> {
        let target = Type::Builtin(BuiltinType::Integer);
        Ok(Some(sqlparser_expr_eval::CommonType {
            target: target.clone(),
            inputs: inputs
                .iter()
                .map(|_| Coercion { target: target.clone(), steps: vec![] })
                .collect(),
        }))
    }
}

/// Parses a PostgreSQL expression.
fn parse(source: &str) -> Expr {
    Parser::new(&PostgreSqlDialect {}).try_with_sql(source).unwrap().parse_expr().unwrap()
}

#[test]
fn missing_catalog_metadata_never_folds_as_builtin() {
    for source in
        ["1 = 1", "lower('ABC')", "1::text", "ARRAY[1]::text[]", "CASE 1 WHEN 1 THEN 7 ELSE 9 END"]
    {
        let evaluation = evaluate(
            &parse(source),
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            &mut PartialCatalog,
            &Guarantees::new(),
        )
        .unwrap();
        assert!(evaluation.constant().is_none(), "{source}");
        assert!(evaluation.may_raise(), "{source}");
    }
}

#[test]
fn missing_cast_metadata_has_unknown_effects() {
    let conversion = Coercion {
        target: Type::Builtin(BuiltinType::Text),
        steps: vec![CoercionStep::Function(1)],
    };
    assert_eq!(
        coercion_volatility(&mut PartialCatalog, &conversion).unwrap(),
        Volatility::Volatile
    );
}

struct RootRelabel;
impl Context for RootRelabel {
    type Reference = String;
    type Type = u32;
    type Operator = u32;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = u32;
    type Error = Infallible;
    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, u32>>, Infallible> {
        PartialCatalog.reference(expression)
    }
    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Infallible> {
        Ok(Vec::new())
    }
    fn root_conversion(&mut self, _: &Expr) -> Result<Option<Coercion<u32, u32>>, Infallible> {
        Ok(Some(Coercion { target: Type::Builtin(BuiltinType::Boolean), steps: vec![] }))
    }
}

#[test]
fn root_relabel_rejects_impossible_outcomes_and_narrows_negation() {
    let impossible = implied(
        &parse("TRUE"),
        Outcomes::FALSE,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut RootRelabel,
        &Guarantees::new(),
    )
    .unwrap();
    assert!(impossible.is_impossible());
    let narrowed = implied(
        &parse("NOT flag"),
        Outcomes::TRUE,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut RootRelabel,
        &Guarantees::new(),
    )
    .unwrap();
    assert_eq!(
        narrowed.reference(&"flag".to_owned()).unwrap().constant(),
        Some(&PgValue::Boolean(false))
    );
}

#[test]
fn joining_different_collations_forgets_ordering_rules() {
    let left =
        Evaluation::<u32>::known(PgValue::Text("a".into()), Type::Builtin(BuiltinType::Text))
            .with_collation(TextRules::C);
    let right =
        Evaluation::<u32>::known(PgValue::Text("b".into()), Type::Builtin(BuiltinType::Text))
            .with_collation(TextRules::UNKNOWN);
    assert_eq!(left.join(&right).collation(), TextRules::UNKNOWN);
    assert!(left.join(&right).constant().is_none());
}

struct UntypedCast;

impl Context for UntypedCast {
    type Reference = String;
    type Type = u32;
    type Operator = u32;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = u32;
    type Error = Infallible;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, u32>>, Infallible> {
        PartialCatalog.reference(expression)
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Infallible> {
        Ok(Vec::new())
    }

    fn expression(&mut self, expression: &Expr) -> Result<Option<Evaluation<u32>>, Infallible> {
        Ok(matches!(expression, Expr::Cast { .. })
            .then(|| Evaluation::unknown(None).with_raises(Raises::Never)))
    }
}

#[test]
fn unlimited_text_cast_propagates_outcomes_with_partial_type_information() {
    for (source, expected) in
        [("flag::text", Some(PgValue::Boolean(true))), ("flag::varchar(1)", None)]
    {
        let guarantees = implied(
            &parse(source),
            Outcomes::TRUE,
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            &mut UntypedCast,
            &Guarantees::new(),
        )
        .unwrap();
        let flag = guarantees.reference(&"flag".to_owned()).unwrap();
        assert_eq!(flag.constant(), expected.as_ref(), "{source}");
        assert!(!flag.may_be_null(), "{source}");
    }
}
