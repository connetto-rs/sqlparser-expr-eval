//! Catalog conversions preserve values, nullability, and unresolved results.
use core::convert::Infallible;

use sql_values::postgres::{BuiltinType, CharLength, PgArray, PgBpchar, PgValue};
use sqlparser::{
    ast::{DataType, Expr, Function},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    Callee, CalleeKind, CastDescription, CastFunctionArity, CastResolution, Coercion, CoercionStep,
    Context, Evaluation, Guarantees, NullInput, NullResult, PostgreSqlOptions, Raises, Resolved,
    Type, Values, Volatility, coerce, evaluate,
};

#[derive(Default)]
struct Catalog {
    catalog: bool,
    refuse: bool,
}
impl Context for Catalog {
    type Reference = u32;
    type Type = u32;
    type Operator = u32;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = Infallible;
    type Error = Infallible;
    fn reference(&mut self, expression: &Expr) -> Result<Option<Resolved<u32, u32>>, Infallible> {
        Ok(if let Expr::Identifier(identifier) = expression {
            Some(Resolved {
                reference: 1,
                evaluation: if identifier.value == "impossible" {
                    Evaluation::impossible(None)
                } else {
                    Evaluation::unknown(None)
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
        self.catalog
    }
    fn data_type(&self, definition: &DataType) -> Option<Type<u32>> {
        sqlparser_expr_eval::builtin_type(definition)
            .map(Type::Builtin)
            .or_else(|| matches!(definition, DataType::Custom(..)).then_some(Type::Catalog(3)))
    }
    fn domain_base(&self, handle: &u32) -> Option<Type<u32>> {
        match handle {
            1 => Some(Type::Builtin(BuiltinType::Integer)),
            2 => Some(Type::Catalog(1)),
            3 => Some(Type::Builtin(BuiltinType::IntegerArray)),
            _ => None,
        }
    }
    fn cast(
        &mut self,
        handle: &u32,
        _: Option<i32>,
    ) -> Result<Option<CastDescription<u32>>, Infallible> {
        Ok(match handle {
            1 => {
                Some(CastDescription::Builtin {
                    source: BuiltinType::Integer,
                    target: BuiltinType::Text,
                })
            }
            2 | 3 => {
                Some(CastDescription::Function {
                    function: *handle,
                    arity: CastFunctionArity::Value,
                })
            }
            _ => None,
        })
    }
    fn function(&mut self, handle: &u32) -> Result<Option<Callee<u32>>, Infallible> {
        Ok((*handle == 2).then(|| {
            Callee::new(
                None,
                NullInput::Strict,
                NullResult::OnlyOnNullInput,
                Volatility::Stable,
                CalleeKind::Normal,
                Type::Builtin(BuiltinType::Text),
                false,
                false,
                false,
                0,
            )
        }))
    }
    fn explicit_coercion(
        &mut self,
        _: &Type<u32>,
        target: &Type<u32>,
    ) -> Result<CastResolution<u32, u32>, Infallible> {
        Ok(if self.refuse {
            CastResolution::Unresolved
        } else {
            CastResolution::Coercion(Coercion {
                target: target.clone(),
                steps: vec![CoercionStep::LiteralInput { type_name: target.clone() }],
            })
        })
    }
    fn explicit_cast(
        &mut self,
        expression: &Expr,
        source: &Type<u32>,
    ) -> Result<CastResolution<u32, u32>, Infallible> {
        let Expr::Cast { data_type, .. } = expression else {
            return Ok(CastResolution::Unresolved);
        };
        let Some(target) = self.data_type(data_type) else {
            return Ok(CastResolution::Unresolved);
        };
        self.explicit_coercion(source, &target)
    }
}

/// Applies one catalog conversion step.
fn convert(
    value: Evaluation<u32>,
    target: Type<u32>,
    step: CoercionStep<u32, u32>,
) -> Evaluation<u32> {
    coerce(&mut Catalog::default(), value, &Coercion { target, steps: vec![step] }).unwrap()
}

#[test]
fn relabels_and_opaque_conversions_preserve_only_supported_facts() {
    let source = Evaluation::known(PgValue::Integer(7), Type::Catalog(1));
    let target = Type::Builtin(BuiltinType::Integer);
    let result = convert(
        source.clone(),
        target.clone(),
        CoercionStep::DomainToBase { base: target.clone() },
    );
    assert_eq!(result.constant(), Some(&PgValue::Integer(7)));
    assert_eq!(result.ty(), Some(&target));
    let result = convert(
        Evaluation::known(PgValue::Text("seven".into()), Type::Builtin(BuiltinType::Varchar(None))),
        Type::Builtin(BuiltinType::Text),
        CoercionStep::Relabel(1),
    );
    assert_eq!(result.constant(), Some(&PgValue::Text("seven".into())));
    assert_eq!(result.ty(), Some(&Type::Builtin(BuiltinType::Text)));
    for step in [
        CoercionStep::Relabel(99),
        CoercionStep::Function(99),
        CoercionStep::Function(3),
        CoercionStep::RecordToComposite,
        CoercionStep::CompositeToRecord,
        CoercionStep::Inherited,
    ] {
        let result = convert(source.clone(), target.clone(), step);
        assert!(matches!(result.values(), Values::Unlisted(_)));
        assert_eq!(result.ty(), Some(&target));
    }
    let result = convert(source, Type::Builtin(BuiltinType::Text), CoercionStep::InOut(1));
    assert_eq!(result.constant(), Some(&PgValue::Text("7".into())));
    let result = convert(
        Evaluation::null(None),
        Type::Builtin(BuiltinType::Text),
        CoercionStep::Function(2),
    );
    assert!(result.is_always_null());
    assert!(!result.may_raise());
}

#[test]
fn literal_conversion_tracks_failure_and_unknown_output() {
    let target = Type::Builtin(BuiltinType::Integer);
    let result = convert(
        Evaluation::known(
            PgValue::Jsonb(sql_values::postgres::PgJsonb::parse("null").unwrap()),
            Type::Builtin(BuiltinType::Jsonb),
        ),
        target.clone(),
        CoercionStep::LiteralInput { type_name: target },
    );
    assert!(result.is_always_null());
    for (datum, source, target, raises) in [
        (PgValue::Text("invalid".into()), BuiltinType::Unknown, BuiltinType::Integer, true),
        (
            PgValue::Bpchar(PgBpchar::new("abcd")),
            BuiltinType::Bpchar(None),
            BuiltinType::Varchar(CharLength::new(2)),
            true,
        ),
        (
            PgValue::Integer(7),
            BuiltinType::Integer,
            BuiltinType::Varchar(CharLength::new(2)),
            false,
        ),
    ] {
        let target = Type::Builtin(target);
        let result = convert(
            Evaluation::known(datum, Type::Builtin(source)),
            target.clone(),
            CoercionStep::LiteralInput { type_name: target },
        );
        assert_eq!(result.always_raises(), raises);
        if !raises {
            assert_eq!(result.constant(), Some(&PgValue::Text("7".into())));
        }
    }
    let target = Type::Catalog(99);
    let result = convert(
        Evaluation::known(PgValue::Integer(7), Type::Builtin(BuiltinType::Integer)),
        target.clone(),
        CoercionStep::LiteralInput { type_name: target },
    );
    assert!(matches!(result.values(), Values::Unlisted(_)));
    for source in [BuiltinType::Text, BuiltinType::Unknown] {
        let target = Type::Builtin(BuiltinType::Varchar(None));
        let result = convert(
            Evaluation::unknown(Type::Builtin(source)).with_raises(Raises::Never),
            target.clone(),
            CoercionStep::LiteralInput { type_name: target.clone() },
        );
        assert_eq!(result.ty(), Some(&target));
        assert!(matches!(result.values(), Values::Unlisted(_)));
    }
}

#[test]
fn array_conversion_preserves_nulls_and_propagates_unresolved_elements() {
    let target = Type::Builtin(BuiltinType::TextArray);
    let source = Type::Builtin(BuiltinType::IntegerArray);
    for value in [Evaluation::unknown(source.clone()), Evaluation::known(PgValue::Integer(1), None)]
    {
        let result = convert(
            value,
            target.clone(),
            CoercionStep::Array {
                element: Coercion {
                    target: Type::Builtin(BuiltinType::Text),
                    steps: vec![CoercionStep::InOut(1)],
                },
            },
        );
        assert!(matches!(result.values(), Values::Unlisted(_)));
    }
    let datum = PgValue::Array(PgArray::new(vec![None, Some(PgValue::Integer(7))]));
    let result = convert(
        Evaluation::known(datum.clone(), source.clone()),
        target.clone(),
        CoercionStep::Array {
            element: Coercion {
                target: Type::Builtin(BuiltinType::Text),
                steps: vec![CoercionStep::InOut(1)],
            },
        },
    );
    assert_eq!(
        result.constant(),
        Some(&PgValue::Array(PgArray::new(vec![None, Some(PgValue::Text("7".into()))])))
    );
    let result = convert(
        Evaluation::known(datum, source),
        target,
        CoercionStep::Array {
            element: Coercion {
                target: Type::Builtin(BuiltinType::Text),
                steps: vec![CoercionStep::Function(2)],
            },
        },
    );
    assert!(matches!(result.values(), Values::Unlisted(_)));
}

/// Evaluates an expression through the public entry point.
fn read(text: &str, catalog: &mut Catalog) -> Evaluation<u32> {
    let dialect = PostgreSqlDialect {};
    let expression = Parser::new(&dialect).try_with_sql(text).unwrap().parse_expr().unwrap();
    evaluate(&expression, &dialect, &PostgreSqlOptions::default(), catalog, &Guarantees::new())
        .unwrap()
}

#[test]
fn catalog_casts_keep_unresolved_operands_unknown() {
    let mut catalog = Catalog { catalog: true, refuse: false };
    assert!(read("NULL::integer", &mut catalog).is_always_null());
    for text in
        ["missing::integer", "ARRAY[missing]::integer[]", "ARRAY[ARRAY[missing]]::integer[]"]
    {
        assert!(matches!(read(text, &mut catalog).values(), Values::Unlisted(_)));
    }
    assert_eq!(
        read("ARRAY[1,NULL]::integer[]", &mut catalog).constant(),
        Some(&PgValue::Array(PgArray::new(vec![Some(PgValue::Integer(1)), None])))
    );
    assert_eq!(
        read("ARRAY[1]::domain_array", &mut catalog).constant(),
        Some(&PgValue::Array(PgArray::new(vec![Some(PgValue::Integer(1))])))
    );
    catalog.refuse = true;
    assert!(matches!(read("ARRAY[]::domain_array", &mut catalog).values(), Values::Unlisted(_)));
}

#[test]
fn case_else_retains_text_and_impossible_row_comparisons_have_no_outcome() {
    let mut catalog = Catalog::default();
    assert_eq!(
        read("CASE WHEN false THEN 'first'::text ELSE 'last'::text END", &mut catalog).constant(),
        Some(&PgValue::Text("last".into()))
    );
    assert!(read("(impossible, 1) = ANY (SELECT 1, 1)", &mut catalog).is_impossible());
}

#[test]
fn nested_domains_resolve_their_builtin_and_cast_values() {
    let catalog = Catalog::default();
    let domain = Type::Catalog(2);
    assert_eq!(domain.builtin(), None);
    assert_eq!(domain.base(&catalog).as_ref(), &Type::from(BuiltinType::Integer));
    assert_eq!(domain.composite_fields(&catalog), None);
    let target = Type::Builtin(BuiltinType::Text);
    let result = convert(
        Evaluation::known(PgValue::Integer(7), domain),
        target.clone(),
        CoercionStep::LiteralInput { type_name: target },
    );
    assert_eq!(result.constant(), Some(&PgValue::Text("7".into())));
    for (array, element) in [
        (BuiltinType::BpcharArray(None), BuiltinType::Bpchar(None)),
        (BuiltinType::TimestampTzArray(None), BuiltinType::TimestampTz(None)),
        (BuiltinType::TimeArray(None), BuiltinType::Time(None)),
        (BuiltinType::TimeTzArray(None), BuiltinType::TimeTz(None)),
        (
            BuiltinType::IntervalArray(sql_values::postgres::IntervalTypmod::UNMODIFIED),
            BuiltinType::Interval(sql_values::postgres::IntervalTypmod::UNMODIFIED),
        ),
        (BuiltinType::BitArray(None), BuiltinType::Bit(None)),
        (BuiltinType::VarbitArray(None), BuiltinType::Varbit(None)),
    ] {
        assert_eq!(Type::Builtin(array).element(&catalog), Some(Type::Builtin(element)));
    }
}

#[test]
fn try_cast_is_not_an_identity_fact() {
    let dialect = PostgreSqlDialect {};
    let expression =
        Parser::new(&dialect).try_with_sql("TRY_CAST(1 AS integer)").unwrap().parse_expr().unwrap();
    let facts = sqlparser_expr_eval::evaluate_with_facts(
        &expression,
        &dialect,
        &PostgreSqlOptions::default(),
        &mut Catalog::default(),
        &Guarantees::new(),
        sqlparser_expr_eval::EvaluationSettings::default(),
    )
    .unwrap();
    assert!(!facts.get(&expression).unwrap().identity_cast());
}
