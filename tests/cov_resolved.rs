//! Evaluation with catalog plans and incomplete catalog metadata.
#![cfg(test)]

use core::convert::Infallible;

use sql_values::postgres::{BuiltinType, PgValue};
use sqlparser::{
    ast::{BinaryOperator, Expr, Function, UnaryOperator},
    dialect::{OracleDialect, PostgreSqlDialect},
    parser::Parser,
};
use sqlparser_expr_eval::*;

#[derive(Default)]
struct Catalog {
    operator: Option<OperatorDescription<u32, u32, Infallible, u32>>,
    common: Option<CommonType<u32, u32>>,
    call: Option<CallResolution<u32, u32, u32>>,
    callee: Option<Callee<u32>>,
    quantified: Option<QuantifiedCoercions<u32, u32, u32>>,
    pattern: Option<PatternCoercions<u32, u32, u32, u32>>,
    membership: Option<MembershipCoercions<u32, u32, u32>>,
    query: Option<QueryEvaluation<u32>>,
    override_root: bool,
    convert_root: bool,
    texts: Vec<(&'static str, Evaluation<u32>)>,
}

impl Context for Catalog {
    type Reference = String;
    type Type = u32;
    type Operator = u32;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = Infallible;
    type Error = Infallible;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, u32>>, Infallible> {
        Ok(if let Expr::Identifier(identifier) = expression {
            let text = self.texts.iter().find(|(name, _)| *name == identifier.value);
            Some(Resolved {
                reference: identifier.value.clone(),
                evaluation: if let Some((_, text)) = text {
                    text.clone()
                } else if identifier.value == "two" {
                    Evaluation::known(PgValue::Integer(2), Type::Builtin(BuiltinType::Integer))
                } else {
                    Evaluation::unknown(Type::Builtin(BuiltinType::Integer))
                        .with_raises(Raises::Never)
                },
            })
        } else {
            None
        })
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Infallible> {
        Ok(Vec::new())
    }
    fn has_catalog(&self) -> bool {
        true
    }
    fn expression(&mut self, expression: &Expr) -> Result<Option<Evaluation<u32>>, Infallible> {
        Ok((self.override_root
            && matches!(expression, Expr::BinaryOp { op: BinaryOperator::And, .. }))
        .then(|| Evaluation::condition(Outcomes::FALSE, Raises::Never)))
    }
    fn root_conversion(&mut self, _: &Expr) -> Result<Option<Coercion<u32, u32>>, Infallible> {
        Ok(self.convert_root.then(|| conversion(BuiltinType::Boolean)))
    }
    fn operator_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<OperatorCoercions<u32, u32, u32>>, Infallible> {
        Ok(Some(comparison()))
    }
    fn operator(
        &mut self,
        _: &u32,
    ) -> Result<Option<OperatorDescription<u32, u32, Infallible, u32>>, Infallible> {
        Ok(self.operator.clone())
    }
    fn common_type(
        &mut self,
        _: CommonTypeKind,
        _: &[&Expr],
    ) -> Result<Option<CommonType<u32, u32>>, Infallible> {
        Ok(self.common.clone())
    }
    fn call_resolution(
        &mut self,
        _: &Expr,
    ) -> Result<Option<CallResolution<u32, u32, u32>>, Infallible> {
        Ok(self.call.clone())
    }
    fn function(&mut self, _: &u32) -> Result<Option<Callee<u32>>, Infallible> {
        Ok(self.callee.clone())
    }
    fn quantified_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<QuantifiedCoercions<u32, u32, u32>>, Infallible> {
        Ok(self.quantified.clone())
    }
    fn pattern_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<PatternCoercions<u32, u32, u32, u32>>, Infallible> {
        Ok(self.pattern.clone())
    }
    fn membership_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<MembershipCoercions<u32, u32, u32>>, Infallible> {
        Ok(self.membership.clone())
    }
    fn query(
        &mut self,
        _: &sqlparser::ast::Query,
        _: &Guarantees<String, u32>,
    ) -> Result<QueryEvaluation<u32>, Infallible> {
        Ok(self.query.clone().unwrap_or_else(QueryEvaluation::unknown))
    }
}

/// Parses one PostgreSQL expression.
fn expression(source: &str) -> Expr {
    Parser::new(&PostgreSqlDialect {})
        .try_with_sql(source)
        .expect("SQL tokenizes")
        .parse_expr()
        .expect("expression parses")
}

/// Evaluates an expression against the supplied catalog.
fn reading(source: &str, catalog: &mut Catalog) -> Evaluation<u32> {
    evaluate(&expression(source), &PostgreSqlDialect {}, catalog, &Guarantees::new())
        .expect("infallible catalog")
}

/// Builds a literal conversion to a builtin type.
fn conversion(target: BuiltinType) -> Coercion<u32, u32> {
    Coercion {
        target: Type::Builtin(target),
        steps: vec![CoercionStep::LiteralInput { type_name: Type::Builtin(target) }],
    }
}

/// Selects the catalog's comparison operator.
fn comparison() -> OperatorCoercions<u32, u32, u32> {
    OperatorCoercions { operator: 1, left: None, right: None }
}

/// Supplies a common type for a fixed number of inputs.
fn common(target: BuiltinType, count: usize) -> CommonType<u32, u32> {
    CommonType {
        target: Type::Builtin(target),
        inputs: (0..count).map(|_| conversion(target)).collect(),
    }
}

/// Describes a strict catalog function.
fn callee(builtin: Option<Builtin>, returns: BuiltinType) -> Callee<u32> {
    Callee::new(
        builtin,
        NullInput::Strict,
        NullResult::OnlyOnNullInput,
        Volatility::Immutable,
        CalleeKind::Normal,
        Type::Builtin(returns),
        false,
        true,
        false,
        1,
    )
}

/// Supplies a catalog operator description.
fn operator(
    builtin: BinaryOperator,
    returns: BuiltinType,
) -> OperatorDescription<u32, u32, Infallible, u32> {
    OperatorDescription::builtin(builtin, Type::Builtin(returns))
}

#[test]
fn unary_catalog_semantics() {
    let mut catalog = Catalog::default();
    assert!(reading("-two", &mut catalog).constant().is_none());
    for (unary, expected) in [(UnaryOperator::Plus, 2), (UnaryOperator::Minus, -2)] {
        let mut description = operator(BinaryOperator::Plus, BuiltinType::Integer);
        description.unary = Some(unary);
        catalog.operator = Some(description);
        assert_eq!(reading("-two", &mut catalog).constant(), Some(&PgValue::Integer(expected)));
    }
    let mut description = operator(BinaryOperator::Plus, BuiltinType::Integer);
    description.builtin = None;
    description.function = Some(1);
    catalog.operator = Some(description.clone());
    catalog.callee = Some(callee(Some(Builtin::Length), BuiltinType::Integer));
    assert_eq!(reading("-'abcd'", &mut catalog).constant(), Some(&PgValue::Integer(4)));
    catalog.callee = None;
    assert!(reading("-two", &mut catalog).may_raise());
    description.function = None;
    catalog.operator = Some(description);
    assert_eq!(reading("-two", &mut catalog).ty(), Some(&Type::Builtin(BuiltinType::Integer)));
}

#[test]
fn binary_catalog_semantics() {
    let mut catalog = Catalog::default();
    assert!(reading("1 + 2", &mut catalog).constant().is_none());
    catalog.operator = Some(operator(BinaryOperator::StringConcat, BuiltinType::Text));
    assert_eq!(
        reading("'ab' || 'cd'", &mut catalog).constant(),
        Some(&PgValue::Text("abcd".into()))
    );
    assert_eq!(reading("1 || 2", &mut catalog).constant(), Some(&PgValue::Text("12".into())));
    let mut concat = operator(BinaryOperator::StringConcat, BuiltinType::Text);
    concat.function = Some(1);
    catalog.operator = Some(concat.clone());
    catalog.callee = Some(callee(None, BuiltinType::Text));
    for source in ["NULL || 'x'", "'x' || NULL", "NULL || unknown_value"] {
        assert!(reading(source, &mut catalog).is_always_null(), "{source}");
    }
    // `array_append` runs on a `NULL` element, whatever type the catalog
    // declares the operator returning.
    let mut append = callee(None, BuiltinType::IntegerArray);
    append.null_input = NullInput::CalledOnNull(Vec::new());
    append.null_result = NullResult::AnyInput;
    catalog.callee = Some(append);
    assert!(!reading("unknown_value || NULL", &mut catalog).is_always_null());
    catalog.callee = None;
    assert!(!reading("NULL || 'x'", &mut catalog).is_always_null());
    concat.function = None;
    catalog.operator = Some(concat);
    assert!(!reading("NULL || 'x'", &mut catalog).is_always_null());
    catalog.operator = Some(operator(BinaryOperator::BitwiseAnd, BuiltinType::Integer));
    assert!(reading("1 & 2", &mut catalog).constant().is_none());
    let mut description = operator(BinaryOperator::Plus, BuiltinType::Integer);
    description.builtin = None;
    catalog.operator = Some(description);
    assert!(reading("1 + 2", &mut catalog).may_raise());
}

/// A result resolved through the catalog takes the collation PostgreSQL
/// derives from its text operands: `||` directly and through the operator's
/// function, `COALESCE`, `NULLIF`, `CASE` and `ARRAY`.
#[test]
fn resolved_results_derive_their_collation() {
    let text = |rules| Evaluation::unknown(Type::Builtin(BuiltinType::Text)).with_collation(rules);
    let icu = TextRules { collation: Collation::Named(1), ..TextRules::DEFAULT };
    let mut catalog = Catalog {
        texts: vec![("a", text(TextRules::C)), ("d", text(TextRules::DEFAULT)), ("u", text(icu))],
        operator: Some(operator(BinaryOperator::StringConcat, BuiltinType::Text)),
        common: Some(common(BuiltinType::Text, 2)),
        ..Catalog::default()
    };
    let mut through_function = operator(BinaryOperator::StringConcat, BuiltinType::Text);
    through_function.builtin = None;
    through_function.function = Some(1);
    for description in [catalog.operator.clone(), Some(through_function)] {
        catalog.operator = description;
        catalog.callee = Some(callee(None, BuiltinType::Text));
        assert_eq!(reading("a || d", &mut catalog).collation(), TextRules::C);
        assert_eq!(reading("a || u", &mut catalog).collation(), TextRules::UNKNOWN);
    }
    catalog.operator = Some(operator(BinaryOperator::Eq, BuiltinType::Boolean));
    for (source, rules) in [
        ("COALESCE(a, d)", TextRules::C),
        ("COALESCE(a, u)", TextRules::UNKNOWN),
        ("NULLIF(d, a)", TextRules::C),
        ("CASE WHEN two = 2 THEN a ELSE d END", TextRules::C),
        ("ARRAY[d, a]", TextRules::C),
    ] {
        assert_eq!(reading(source, &mut catalog).collation(), rules, "{source}");
    }
}

/// Text without a collation, as a conflicting `UNION ALL` column carries in
/// PostgreSQL 18.7, takes the collation of any operand beside it and keeps
/// none over nothing else.
#[test]
fn an_absent_collation_gives_way_to_its_operands() {
    let text = |rules| Evaluation::unknown(Type::Builtin(BuiltinType::Text)).with_collation(rules);
    let icu = TextRules { collation: Collation::Named(1), ..TextRules::DEFAULT };
    let mut catalog = Catalog {
        texts: vec![
            ("x", text(TextRules::ABSENT)),
            ("u", text(icu)),
            ("d", text(TextRules::DEFAULT)),
        ],
        operator: Some(operator(BinaryOperator::StringConcat, BuiltinType::Text)),
        callee: Some(callee(None, BuiltinType::Text)),
        ..Catalog::default()
    };
    for (source, rules) in [
        ("x || u", icu),
        ("x || d", TextRules::DEFAULT),
        ("x || x", TextRules::ABSENT),
        ("nosuchfn(x, u)", icu),
    ] {
        assert_eq!(reading(source, &mut catalog).collation(), rules, "{source}");
    }
}

/// A call no function of the catalog answers may still return text, which
/// takes the collation its text arguments derive, as `trim(k)` over a
/// collated `k` does in PostgreSQL 18.7.
#[test]
fn an_unresolved_call_derives_the_collation_of_its_text_arguments() {
    let text = |rules| Evaluation::unknown(Type::Builtin(BuiltinType::Text)).with_collation(rules);
    let icu = TextRules { collation: Collation::Named(1), ..TextRules::DEFAULT };
    let mut catalog = Catalog {
        texts: vec![("a", text(TextRules::C)), ("d", text(TextRules::DEFAULT)), ("u", text(icu))],
        ..Catalog::default()
    };
    for (source, rules) in [
        ("nosuchfn(u)", icu),
        ("trim(u)", icu),
        ("substring(u from 1)", icu),
        ("nosuchfn(d, two)", TextRules::DEFAULT),
        ("nosuchfn(a, u)", TextRules::UNKNOWN),
    ] {
        assert_eq!(reading(source, &mut catalog).collation(), rules, "{source}");
    }
}

#[test]
fn common_plans_handle_nulls_unknowns_and_errors() {
    let mut catalog =
        Catalog { common: Some(common(BuiltinType::Integer, 2)), ..Catalog::default() };
    assert!(reading("COALESCE(1)", &mut catalog).constant().is_none());
    assert!(reading("COALESCE(DISTINCT 1, 2)", &mut catalog).constant().is_none());
    assert_eq!(
        reading("ARRAY[1, NULL]", &mut catalog).constant(),
        Some(&PgValue::Array(sql_values::postgres::PgArray::new(vec![
            Some(PgValue::Integer(1)),
            None
        ])))
    );
    assert!(reading("ARRAY[1, 'bad']", &mut catalog).always_raises());
    let unknown = reading("ARRAY[1, unknown_value]", &mut catalog);
    assert!(!unknown.may_be_null());
    assert!(unknown.constant().is_none());
    catalog.common = Some(common(BuiltinType::Text, 2));
    let greatest = reading("GREATEST('a', 'z')", &mut catalog);
    assert_eq!(greatest.ty(), Some(&Type::Builtin(BuiltinType::Text)));
    assert!(greatest.constant().is_none());
    catalog.common = Some(common(BuiltinType::Integer, 1));
    assert!(reading("CASE WHEN false THEN 1 END", &mut catalog).is_always_null());
    assert_eq!(
        reading("CASE WHEN true THEN 1 END", &mut catalog).constant(),
        Some(&PgValue::Integer(1))
    );
}

#[test]
fn malformed_calls_do_not_invent_values() {
    let mut catalog = Catalog::default();
    for source in ["NULLIF(1)", "NULLIF(*, 1)", "f(1) FILTER (WHERE true)"] {
        assert!(reading(source, &mut catalog).constant().is_none(), "{source}");
    }
    catalog.call = Some(CallResolution::Coercion(conversion(BuiltinType::Integer)));
    for source in ["f(1, 2)", "f(*)"] {
        assert!(reading(source, &mut catalog).may_raise(), "{source}");
    }
    catalog.call = Some(CallResolution::Function(CallCoercions {
        function: 1,
        arguments: vec![None],
        parameters: None,
    }));
    assert!(reading("f(1)", &mut catalog).constant().is_none());
    catalog.callee = Some(callee(Some(Builtin::Length), BuiltinType::Integer));
    for source in ["f(1, 2)", "f(*)"] {
        assert!(reading(source, &mut catalog).may_raise(), "{source}");
    }
    catalog.call = Some(CallResolution::Function(CallCoercions {
        function: 1,
        arguments: vec![None],
        parameters: Some(vec![CallArgument::Written(2)]),
    }));
    assert!(reading("f('text')", &mut catalog).constant().is_none());
}

#[test]
fn keyword_calls_fold_through_their_resolution() {
    let mut catalog = Catalog {
        callee: Some(callee(Some(Builtin::Substring), BuiltinType::Text)),
        ..Catalog::default()
    };
    catalog.call = Some(CallResolution::Function(CallCoercions {
        function: 1,
        arguments: vec![
            Some(conversion(BuiltinType::Text)),
            Some(conversion(BuiltinType::Integer)),
            Some(conversion(BuiltinType::Integer)),
        ],
        parameters: None,
    }));
    for source in
        ["substr('abcd', 2, 2)", "substring('abcd', 2, 2)", "SUBSTRING('abcd' FROM 2 FOR 2)"]
    {
        assert_eq!(
            reading(source, &mut catalog).constant(),
            Some(&PgValue::Text("bc".into())),
            "{source}"
        );
    }
    // The resolution is the catalog's only when its arguments are the written
    // operands, so a scale, a lone `FOR` or a mismatched resolution leave the
    // call unevaluated.
    for source in ["substring('abcd' FOR 2)", "substr('abcd', 2)", "ceil(1.25, 1)"] {
        assert!(reading(source, &mut catalog).constant().is_none(), "{source}");
    }
    catalog.call = Some(CallResolution::Coercion(conversion(BuiltinType::Text)));
    assert!(reading("substr('abcd', 2, 2)", &mut catalog).constant().is_none());
    let numeric =
        |value| Some(PgValue::Numeric(sql_values::postgres::PgNumeric::parse(value).unwrap()));
    catalog.call = Some(CallResolution::Function(CallCoercions {
        function: 1,
        arguments: vec![Some(conversion(BuiltinType::Numeric(None)))],
        parameters: None,
    }));
    for (source, builtin, expected) in
        [("ceil(1.25)", Builtin::Ceil, "2"), ("floor(1.25)", Builtin::Floor, "1")]
    {
        catalog.callee = Some(callee(Some(builtin), BuiltinType::Numeric(None)));
        assert_eq!(
            reading(source, &mut catalog).constant().cloned(),
            numeric(expected),
            "{source}"
        );
    }
    catalog.callee = None;
    let unresolved = reading("ceil(1.25)", &mut catalog);
    assert!(unresolved.constant().is_none());
    assert!(!unresolved.always_raises());
}

#[test]
fn subquery_function_arguments_are_not_treated_as_scalar_arguments() {
    let mut call = expression("f()");
    let Expr::Function(function) = &mut call else { panic!("function expression") };
    let Expr::Subquery(query) = expression("(SELECT 1)") else { panic!("subquery expression") };
    function.args = sqlparser::ast::FunctionArguments::Subquery(query);
    let result =
        evaluate(&call, &PostgreSqlDialect {}, &mut Catalog::default(), &Guarantees::new())
            .expect("infallible catalog");
    assert!(result.constant().is_none());
    assert!(result.may_be_null());
    assert!(result.may_raise());
}

#[test]
fn quantified_constructor_plans_apply_element_conversions() {
    let mut catalog = Catalog {
        operator: Some(operator(BinaryOperator::Eq, BuiltinType::Boolean)),
        ..Catalog::default()
    };
    for (source, elements, expected) in [
        (
            "2 = ANY(ARRAY['2', NULL])",
            QuantifiedElements::Constructor(vec![
                Some(conversion(BuiltinType::Integer)),
                Some(conversion(BuiltinType::Integer)),
            ]),
            Outcomes::TRUE,
        ),
        (
            "2 = ALL(ARRAY['2', NULL]::integer[])",
            QuantifiedElements::PushedCast(vec![
                Some(conversion(BuiltinType::Integer)),
                Some(conversion(BuiltinType::Integer)),
            ]),
            Outcomes::NULL,
        ),
    ] {
        catalog.quantified =
            Some(QuantifiedCoercions::Scalar { comparison: comparison(), elements, array: None });
        assert_eq!(reading(source, &mut catalog).outcomes(), expected, "{source}");
    }
    for (source, elements) in [
        ("2 = ANY(ARRAY[2])", QuantifiedElements::PushedCast(vec![None])),
        ("2 = ANY(2)", QuantifiedElements::Constructor(vec![None])),
        ("2 = ANY(ARRAY[2])", QuantifiedElements::Constructor(vec![])),
        ("2 = ANY(ARRAY[unknown_value])", QuantifiedElements::Constructor(vec![None])),
        ("2 = ANY(2)", QuantifiedElements::Whole),
    ] {
        catalog.quantified =
            Some(QuantifiedCoercions::Scalar { comparison: comparison(), elements, array: None });
        assert!(reading(source, &mut catalog).constant().is_none(), "{source}");
    }
}

/// A `NULL` left operand compared through a strict operator makes no element
/// match, so `ANY` over an array of unknown elements is `false` or `NULL` and
/// `ALL` is `true` or `NULL`, `false` and `true` being what an empty array
/// gives.
#[test]
fn quantified_unknown_arrays_keep_a_null_left_operand() {
    let mut catalog = Catalog {
        operator: Some(operator(BinaryOperator::Eq, BuiltinType::Boolean)),
        quantified: Some(QuantifiedCoercions::Scalar {
            comparison: comparison(),
            elements: QuantifiedElements::Whole,
            array: None,
        }),
        ..Catalog::default()
    };
    for (source, expected) in [
        ("NULL = ANY(unknown_value)", Outcomes::NOT_TRUE),
        ("NULL = ALL(unknown_value)", Outcomes::NOT_FALSE),
        ("2 = ANY(unknown_value)", Outcomes::ANY),
    ] {
        assert_eq!(reading(source, &mut catalog).outcomes(), expected, "{source}");
    }
}

/// PostgreSQL 18.7 reads `NULL::int = ANY (SELECT 1 WHERE false)` as `false`,
/// `= ALL` over it as `true`, and `NULL::int = ANY (SELECT 1)` as `NULL`.
#[test]
fn quantified_subqueries_compare_with_their_rows() {
    let integers = Evaluation::unknown(Type::Builtin(BuiltinType::Integer)).with_null(false);
    let mut catalog = Catalog {
        operator: Some(operator(BinaryOperator::Eq, BuiltinType::Boolean)),
        quantified: Some(QuantifiedCoercions::Scalar {
            comparison: comparison(),
            elements: QuantifiedElements::Whole,
            array: None,
        }),
        ..Catalog::default()
    };
    for (rows, source, expected) in [
        (Rows::NONE, "NULL = ANY(SELECT 1)", Outcomes::FALSE),
        (Rows::NONE, "unknown_value = ANY(SELECT 1)", Outcomes::FALSE),
        (Rows::NONE, "NULL = ALL(SELECT 1)", Outcomes::TRUE),
        (Rows::ONE, "NULL = ANY(SELECT 1)", Outcomes::NULL),
        (Rows::ANY, "NULL = ANY(SELECT 1)", Outcomes::NOT_TRUE),
    ] {
        catalog.query = Some(QueryEvaluation::new(rows, Some(vec![integers.clone()]), false));
        assert_eq!(reading(source, &mut catalog).outcomes(), expected, "{source} over {rows:?}");
    }
}

#[test]
fn row_quantified_requires_matching_row_shape() {
    let mut catalog = Catalog {
        quantified: Some(QuantifiedCoercions::Row(vec![Some(comparison()), Some(comparison())])),
        ..Catalog::default()
    };
    for source in ["1 = ANY(ARRAY[1])", "1 = ANY(SELECT 1, 2)", "ROW(1) = ANY(SELECT 1, 2)"] {
        assert!(reading(source, &mut catalog).constant().is_none(), "{source}");
    }
    catalog.quantified = None;
    assert!(reading("1 IN (SELECT 1)", &mut catalog).constant().is_none());
}

#[test]
fn pattern_plans_preserve_null_and_function_results() {
    let mut catalog = Catalog {
        pattern: Some(PatternCoercions {
            operator: 1,
            subject: None,
            pattern: None,
            escape: None,
            escape_function: None,
        }),
        operator: Some(operator(BinaryOperator::Eq, BuiltinType::Boolean)),
        ..Catalog::default()
    };
    assert!(reading("NULL LIKE 'a'", &mut catalog).is_always_null());
    assert!(!reading("'a' LIKE 'a'", &mut catalog).may_be_null());
    for source in ["'a' LIKE 'a' ESCAPE '!'", "'a' SIMILAR TO 'a'"] {
        assert!(reading(source, &mut catalog).constant().is_none());
    }
    catalog.operator = None;
    assert!(reading("'a' LIKE 'a'", &mut catalog).ty().is_none());
    let mut description = operator(BinaryOperator::Eq, BuiltinType::Boolean);
    description.function = Some(1);
    catalog.operator = Some(description);
    catalog.callee = Some(callee(None, BuiltinType::Boolean));
    assert!(reading("NULL LIKE 'a'", &mut catalog).is_always_null());
    catalog.pattern.as_mut().expect("pattern plan").escape_function = Some(1);
    for source in ["NULL LIKE 'a' ESCAPE '!'", "NULL LIKE 'a'"] {
        assert_eq!(reading(source, &mut catalog).outcomes(), Outcomes::NULL, "{source}");
    }
}

#[test]
fn a_pattern_plan_never_reads_an_oracle_character_counting_like() {
    let mut catalog = Catalog {
        pattern: Some(PatternCoercions {
            operator: 1,
            subject: None,
            pattern: None,
            escape: None,
            escape_function: None,
        }),
        operator: Some(operator(BinaryOperator::Eq, BuiltinType::Boolean)),
        ..Catalog::default()
    };
    let reading = |source: &str, catalog: &mut Catalog| {
        let expression = Parser::new(&OracleDialect {})
            .try_with_sql(source)
            .expect("SQL tokenizes")
            .parse_expr()
            .expect("expression parses");
        evaluate(&expression, &PostgreSqlDialect {}, catalog, &Guarantees::new())
            .expect("infallible catalog")
    };
    assert!(reading("NULL LIKE 'a'", &mut catalog).is_always_null());
    for kind in ["LIKEC", "LIKE2", "LIKE4"] {
        assert!(!reading(&format!("NULL {kind} 'a'"), &mut catalog).is_always_null(), "{kind}");
    }
}

/// A catalog selecting the builtin `~~` holds the subject to the pattern's
/// width, and one selecting an operator of no builtin meaning holds nothing.
#[test]
fn a_catalog_like_operator_bounds_its_subject() {
    let subject = |builtin: Option<BinaryOperator>| {
        let mut description = operator(BinaryOperator::PGLikeMatch, BuiltinType::Boolean);
        description.builtin = builtin;
        let mut catalog = Catalog {
            operator: Some(description),
            texts: vec![("x", Evaluation::unknown(Type::Builtin(BuiltinType::Text)))],
            ..Catalog::default()
        };
        implied(
            &expression("x ~~ 'https://%'"),
            Outcomes::TRUE,
            &PostgreSqlDialect {},
            &mut catalog,
            &Guarantees::new(),
        )
        .expect("infallible catalog")
        .reference(&String::from("x"))
        .map(Evaluation::length_range)
    };
    let shortest = subject(Some(BinaryOperator::PGLikeMatch)).map(|lengths| lengths.low);
    assert_eq!(shortest, Some(core::ops::Bound::Included(8)));
    assert!(subject(None).is_none_or(|lengths| lengths.is_unbounded()));
}

#[test]
fn membership_plans_use_not_equal_for_negation() {
    let mut catalog = Catalog {
        operator: Some(operator(BinaryOperator::NotEq, BuiltinType::Boolean)),
        membership: Some(MembershipCoercions {
            elements: vec![
                MembershipElement::Comparison(comparison()),
                MembershipElement::Comparison(comparison()),
            ],
            array: None,
        }),
        ..Catalog::default()
    };
    assert_eq!(reading("1 NOT IN (2, 3)", &mut catalog).outcomes(), Outcomes::TRUE);
    catalog.membership = Some(MembershipCoercions {
        elements: vec![MembershipElement::Array(None), MembershipElement::Array(None)],
        array: Some(ArrayCoercions { comparison: comparison(), array: None }),
    });
    assert_eq!(reading("1 NOT IN (1, 3)", &mut catalog).outcomes(), Outcomes::FALSE);
    catalog.membership.as_mut().expect("membership plan").array = None;
    assert!(reading("1 IN (1, 3)", &mut catalog).constant().is_none());
    assert!(reading("1 IN (1)", &mut catalog).constant().is_none());
}

#[test]
fn chain_collection_rejects_nonchains_overrides_and_deciding_constants() {
    let dialect = PostgreSqlDialect {};
    let mut catalog = Catalog::default();
    for (source, override_root, convert_root) in [
        ("1 + 2", false, false),
        ("left_value AND right_value", true, false),
        ("left_value AND right_value", false, true),
        ("false AND left_value", false, false),
    ] {
        catalog.override_root = override_root;
        catalog.convert_root = convert_root;
        assert!(
            ChainReadings::collect(
                &expression(source),
                &dialect,
                &mut catalog,
                &Guarantees::new(),
                EvaluationSettings::default()
            )
            .expect("infallible catalog")
            .is_none()
        );
    }
}

#[test]
fn retained_chains_have_boolean_identity_and_lazy_singletons() {
    let dialect = PostgreSqlDialect {};
    let mut catalog = Catalog::default();
    let separate = expression("true");
    for (source, identity) in [
        ("left_value AND right_value", Outcomes::TRUE),
        ("left_value OR right_value", Outcomes::FALSE),
    ] {
        let root = expression(source);
        let (facts, mut readings) = ChainReadings::collect(
            &root,
            &dialect,
            &mut catalog,
            &Guarantees::new(),
            EvaluationSettings::default(),
        )
        .expect("infallible catalog")
        .expect("chain");
        let debug = format!("{readings:?}");
        assert!(!debug.contains("left_value"));
        assert!(debug.contains("terms: 2"));
        readings.retain(&[]);
        assert_eq!(
            readings.evaluate(&dialect, &mut catalog).expect("infallible catalog").outcomes(),
            identity
        );
        let mut singleton = ChainReadings::new(
            &[&separate],
            true,
            &Guarantees::new(),
            &facts,
            EvaluationSettings::default(),
        );
        assert_eq!(
            singleton.evaluate(&dialect, &mut catalog).expect("infallible catalog").outcomes(),
            Outcomes::TRUE
        );
    }
}

#[test]
fn repeated_peer_readings_reuse_the_same_guarantees() {
    let dialect = PostgreSqlDialect {};
    let mut catalog = Catalog::default();
    let root = expression("value IS NULL OR value IS NOT NULL");
    let (_, mut readings) = ChainReadings::collect(
        &root,
        &dialect,
        &mut catalog,
        &Guarantees::new(),
        EvaluationSettings::default(),
    )
    .expect("infallible catalog")
    .expect("chain");
    let Expr::BinaryOp { left, .. } = &root else { panic!("binary expression") };
    for _ in 0..2 {
        assert_eq!(
            readings
                .read(left, Outcomes::FALSE, &dialect, &mut catalog)
                .expect("infallible catalog")
                .expect("retained occurrence")
                .outcomes(),
            Outcomes::TRUE
        );
    }
}

#[test]
fn generic_catalog_concatenation_keeps_the_declared_type() {
    let mut catalog = Catalog {
        operator: Some(operator(BinaryOperator::StringConcat, BuiltinType::Text)),
        ..Catalog::default()
    };
    let result = evaluate(
        &expression("'ab' || 'cd'"),
        &sqlparser::dialect::GenericDialect,
        &mut catalog,
        &Guarantees::new(),
    )
    .expect("infallible catalog");
    assert_eq!(result.ty(), Some(&Type::Builtin(BuiltinType::Text)));
    assert!(result.constant().is_none());
    assert!(result.may_be_null());
    assert!(result.may_raise());
}

#[test]
fn catalog_regex_match_folds_and_reads_a_compiling_pattern_as_never_raising() {
    let mut catalog = Catalog {
        operator: Some(operator(BinaryOperator::PGRegexMatch, BuiltinType::Boolean)),
        ..Catalog::default()
    };
    let matching = reading("'x' ~ '^[a-z]$'", &mut catalog);
    assert_eq!(matching.constant(), Some(&PgValue::Boolean(true)));
    assert!(!matching.may_raise());
    assert!(reading("'x' ~ '[z-a]'", &mut catalog).may_raise());
    // An integer operand reaches a `~` the evaluator does not read as a text
    // match.
    assert!(reading("two ~ '^2$'", &mut catalog).may_raise());
    catalog.operator = Some(operator(BinaryOperator::PGRegexNotMatch, BuiltinType::Boolean));
    let negated = reading("'x' !~ '^[a-z]$'", &mut catalog);
    assert_eq!(negated.constant(), Some(&PgValue::Boolean(false)));
    assert!(!negated.may_raise());
}
