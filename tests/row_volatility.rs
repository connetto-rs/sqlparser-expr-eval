//! Volatility of row ordering comparisons and casts of a row to a composite
//! type, read through each field.
#![cfg(test)]

use sql_values::postgres::{BuiltinType, IntervalTypmod};
use sqlparser::{
    ast::{BinaryOperator, DataType, Expr, Function},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    Callee, CalleeKind, CastDescription, CastFunctionArity, CastResolution, Coercion, CoercionStep,
    CommonType, CommonTypeKind, Context, Evaluation, NullInput, NullResult, OperatorCoercions,
    OperatorDescription, QuantifiedCoercions, QuantifiedElements, Raises, Resolved, Type,
    Volatility, builtin_type, function_volatility,
};

const PAIR: u32 = 1;
const SCALAR: u32 = 2;
const BUILTIN_OPERATOR: u32 = 1;
const STABLE_OPERATOR: u32 = 2;
const STABLE_FUNCTION: u32 = 3;
const STABLE_CAST: u32 = 4;

struct Catalog {
    pair: Vec<(String, Type<u32>)>,
    last_field: Option<u32>,
    answers_rows: bool,
}

impl Default for Catalog {
    fn default() -> Self {
        let integer = Type::Builtin(BuiltinType::Integer);
        Self {
            pair: vec![("a".to_owned(), integer.clone()), ("b".to_owned(), integer)],
            last_field: Some(BUILTIN_OPERATOR),
            answers_rows: true,
        }
    }
}

impl Context for Catalog {
    type Reference = &'static str;
    type Type = u32;
    type Operator = u32;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = u32;
    type Error = &'static str;

    fn has_catalog(&self) -> bool {
        true
    }

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<&'static str, u32>>, Self::Error> {
        let Expr::Identifier(identifier) = expression else { return Ok(None) };
        let (reference, builtin) = match identifier.value.as_str() {
            "a" => ("a", BuiltinType::Integer),
            "b" => ("b", BuiltinType::Integer),
            "n" => ("n", BuiltinType::Integer),
            "months" => ("months", BuiltinType::Interval(IntervalTypmod::UNMODIFIED)),
            _ => return Ok(None),
        };
        Ok(Some(Resolved {
            reference,
            evaluation: Evaluation::unknown(Type::Builtin(builtin)).with_raises(Raises::Never),
        }))
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Self::Error> {
        Ok(Vec::new())
    }

    fn operator(
        &mut self,
        handle: &u32,
    ) -> Result<Option<OperatorDescription<u32, u32, u32, u32>>, Self::Error> {
        let mut description =
            OperatorDescription::builtin(BinaryOperator::Lt, Type::Builtin(BuiltinType::Boolean));
        if *handle == STABLE_OPERATOR {
            description.builtin = None;
            description.function = Some(STABLE_FUNCTION);
        }
        Ok(Some(description))
    }

    fn function(&mut self, _: &u32) -> Result<Option<Callee<u32>>, Self::Error> {
        Ok(Some(Callee::new(
            None,
            NullInput::Strict,
            NullResult::OnlyOnNullInput,
            Volatility::Stable,
            CalleeKind::Normal,
            Type::Builtin(BuiltinType::Integer),
            false,
            false,
            false,
            0,
        )))
    }

    fn cast(
        &mut self,
        handle: &u32,
        _: Option<i32>,
    ) -> Result<Option<CastDescription<u32>>, Self::Error> {
        Ok((*handle == STABLE_CAST).then_some(CastDescription::Function {
            function: STABLE_FUNCTION,
            arity: CastFunctionArity::Value,
        }))
    }

    fn explicit_coercion(
        &mut self,
        source: &Type<u32>,
        target: &Type<u32>,
    ) -> Result<CastResolution<u32, u32>, Self::Error> {
        let steps = match (source, target) {
            _ if source == target => vec![],
            (Type::Builtin(BuiltinType::Interval(_)), Type::Builtin(BuiltinType::Integer)) => {
                vec![CoercionStep::Function(STABLE_CAST)]
            }
            _ => return Ok(CastResolution::Missing),
        };
        Ok(CastResolution::Coercion(Coercion { target: target.clone(), steps }))
    }

    fn operator_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<OperatorCoercions<u32, u32, u32>>, Self::Error> {
        Ok(Some(OperatorCoercions { operator: BUILTIN_OPERATOR, left: None, right: None }))
    }

    fn row_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Vec<Option<OperatorCoercions<u32, u32, u32>>>>, Self::Error> {
        let Expr::BinaryOp { left, .. } = expression else { return Ok(None) };
        if !self.answers_rows {
            return Ok(None);
        }
        let width = match left.as_ref() {
            Expr::Tuple(fields) => fields.len(),
            Expr::Function(_) => 2,
            _ => return Ok(None),
        };
        let field = |operator| Some(OperatorCoercions { operator, left: None, right: None });
        let mut fields = vec![field(BUILTIN_OPERATOR); width - 1];
        fields.push(self.last_field.and_then(field));
        Ok(Some(fields))
    }

    fn quantified_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<QuantifiedCoercions<u32, u32, u32>>, Self::Error> {
        Ok(Some(QuantifiedCoercions::Scalar {
            comparison: OperatorCoercions { operator: BUILTIN_OPERATOR, left: None, right: None },
            elements: QuantifiedElements::Whole,
            array: None,
        }))
    }

    fn common_type(
        &mut self,
        _: CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<CommonType<u32, u32>>, Self::Error> {
        let pair = Type::Catalog(PAIR);
        let unchanged = Coercion { target: pair.clone(), steps: vec![] };
        Ok(Some(CommonType { target: pair, inputs: vec![unchanged; inputs.len()] }))
    }

    fn data_type(&self, data_type: &DataType) -> Option<Type<u32>> {
        match data_type {
            DataType::Custom(name, modifiers)
                if modifiers.is_empty() && name.to_string() == "pair" =>
            {
                Some(Type::Catalog(PAIR))
            }
            DataType::Custom(name, modifiers)
                if modifiers.is_empty() && name.to_string() == "scalar" =>
            {
                Some(Type::Catalog(SCALAR))
            }
            _ => builtin_type(data_type).map(Type::Builtin),
        }
    }

    fn composite_fields(&self, handle: &u32) -> Option<&[(String, Type<u32>)]> {
        (*handle == PAIR).then_some(self.pair.as_slice())
    }
}

fn volatility(context: &mut Catalog, sql: &str) -> Result<Volatility, &'static str> {
    let dialect = PostgreSqlDialect {};
    let expression = Parser::new(&dialect)
        .try_with_sql(sql)
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    function_volatility(&expression, &dialect, context)
}

/// PostgreSQL 18 accepts each check in an index predicate, so each runs
/// `IMMUTABLE` functions alone.
#[test]
fn row_ordering_and_composite_cast_checks_are_immutable() {
    for sql in [
        "(a, b) < (10, 20)",
        "(a, b) <= (b, a)",
        "(months, n) < (INTERVAL '30 days', 2)",
        "(a, b)::pair = ANY (ARRAY[(1, 2)::pair, (3, 4)::pair])",
    ] {
        assert_eq!(volatility(&mut Catalog::default(), sql), Ok(Volatility::Immutable), "{sql}");
    }
}

#[test]
fn row_ordering_reads_the_operator_of_each_field() {
    let mut context = Catalog { last_field: Some(STABLE_OPERATOR), ..Catalog::default() };
    for sql in ["(a, b) > (1, 2)", "ROW(a, b) >= ROW(b, a)"] {
        assert_eq!(volatility(&mut context, sql), Ok(Volatility::Stable), "{sql}");
    }
    context.last_field = None;
    assert_eq!(volatility(&mut context, "(a, b) < (1, 2)"), Ok(Volatility::Volatile));
}

/// A context that answers no field comparison for a row comparison is read
/// through the one operator it resolves for it.
#[test]
fn row_comparison_without_field_comparisons_reads_its_operator() {
    let mut context = Catalog { answers_rows: false, ..Catalog::default() };
    for sql in ["ROW(a) < ROW(1)", "ROW(a) = ROW(1)"] {
        assert_eq!(volatility(&mut context, sql), Ok(Volatility::Immutable), "{sql}");
    }
}

#[test]
fn row_cast_reads_the_conversion_of_each_field() {
    let mut context = Catalog::default();
    assert_eq!(volatility(&mut context, "CAST(ROW(a, months) AS pair)"), Ok(Volatility::Stable));
    for sql in [
        "(a, b, n)::pair",
        "(a, 'x'::text)::pair",
        "(a, unread)::pair",
        "(a, b)::scalar",
        "(a, b)::integer",
    ] {
        assert_eq!(volatility(&mut context, sql), Ok(Volatility::Volatile), "{sql}");
    }
}
