//! Catalog resolution of written casts.
#![cfg(test)]

use core::convert::Infallible;

use sql_values::postgres::{BuiltinType, CharLength, NumericTypmod, PgValue};
use sqlparser::{
    ast::{Expr, Function},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    Callee, CalleeKind, CastDescription, CastFunctionArity, CastResolution, Coercion, CoercionStep,
    Context, Evaluation, Guarantees, NullInput, NullResult, Raises, Resolved, Type, Volatility,
    evaluate, sqlstate::pg,
};

#[derive(Clone, Copy)]
enum Mode {
    NoCatalog,
    Unresolved,
    Missing,
    Opaque,
    Volatile,
    Length,
    Boolean,
}
struct Catalog(Mode, bool);
impl Context for Catalog {
    type Reference = u32;
    type Type = u32;
    type Operator = u32;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = Infallible;
    type Error = Infallible;

    fn reference(&mut self, expression: &Expr) -> Result<Option<Resolved<u32, u32>>, Self::Error> {
        let Expr::Identifier(identifier) = expression else { return Ok(None) };
        Ok(match identifier.value.as_str() {
            "x" => {
                Some(Resolved {
                    reference: 1,
                    evaluation: Evaluation::unknown(Type::Builtin(BuiltinType::Boolean))
                        .with_raises(Raises::Never),
                })
            }
            "raising" => {
                Some(Resolved {
                    reference: 2,
                    evaluation: Evaluation::raising(
                        Type::Builtin(BuiltinType::Integer),
                        Some(pg::DIVISION_BY_ZERO),
                    ),
                })
            }
            _ => None,
        })
    }
    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Self::Error> {
        Ok(Vec::new())
    }
    fn has_catalog(&self) -> bool {
        !matches!(self.0, Mode::NoCatalog)
    }
    fn domain_base(&self, handle: &u32) -> Option<Type<u32>> {
        match handle {
            10 => Some(Type::Builtin(BuiltinType::Integer)),
            12 => Some(Type::Catalog(11)),
            _ => None,
        }
    }
    fn array_element(&self, handle: &u32) -> Option<Type<u32>> {
        (*handle == 11).then_some(Type::Catalog(10))
    }
    fn cast_checks(&mut self, handle: &u32) -> Result<bool, Self::Error> {
        Ok(matches!(handle, 10..=12))
    }
    fn checked_cast(
        &mut self,
        handle: &u32,
        converted: Evaluation<u32>,
    ) -> Result<Evaluation<u32>, Self::Error> {
        if *handle == 11 {
            return Ok(converted.with_raises(Raises::Any));
        }
        if *handle == 12 {
            return Ok(Evaluation::raising(converted.ty().cloned(), Some(pg::CHECK_VIOLATION)));
        }
        if converted.is_always_null()
            || matches!(converted.constant(), Some(PgValue::Integer(value)) if *value <= 0)
        {
            Ok(Evaluation::raising(converted.ty().cloned(), Some(pg::CHECK_VIOLATION)))
        } else {
            Ok(converted)
        }
    }
    fn explicit_cast(
        &mut self,
        expression: &Expr,
        _: &Type<u32>,
    ) -> Result<CastResolution<u32, u32>, Self::Error> {
        assert!(matches!(expression, Expr::Cast { .. }));
        Ok(match self.0 {
            Mode::NoCatalog => panic!("catalog-free evaluation does not resolve casts"),
            Mode::Unresolved => CastResolution::Unresolved,
            Mode::Missing => CastResolution::Missing,
            Mode::Opaque | Mode::Volatile => {
                CastResolution::Coercion(Coercion {
                    target: Type::Builtin(BuiltinType::Uuid),
                    steps: vec![CoercionStep::Function(1)],
                })
            }
            Mode::Length => {
                CastResolution::Coercion(Coercion {
                    target: Type::Builtin(BuiltinType::Varchar(CharLength::new(3))),
                    steps: vec![CoercionStep::LengthCoercion { cast: 1, typmod: 7 }],
                })
            }
            Mode::Boolean => {
                CastResolution::Coercion(Coercion {
                    target: Type::Builtin(BuiltinType::Boolean),
                    steps: vec![CoercionStep::Function(1)],
                })
            }
        })
    }
    fn cast(
        &mut self,
        handle: &u32,
        _: Option<i32>,
    ) -> Result<Option<CastDescription<u32>>, Self::Error> {
        if *handle == 2 {
            return Ok(Some(CastDescription::Builtin {
                source: BuiltinType::Varchar(None),
                target: BuiltinType::Varchar(CharLength::new(2)),
            }));
        }
        if *handle == 3 {
            return Ok(Some(CastDescription::Builtin {
                source: BuiltinType::Numeric(None),
                target: BuiltinType::Numeric(Some(
                    NumericTypmod::new(5, 1).expect("valid modifier"),
                )),
            }));
        }
        Ok(Some(CastDescription::Function {
            function: 1,
            arity: if matches!(self.0, Mode::Length) {
                CastFunctionArity::ValueTypeModifierAndExplicitFlag
            } else {
                CastFunctionArity::Value
            },
        }))
    }
    fn function(&mut self, _: &u32) -> Result<Option<Callee<u32>>, Self::Error> {
        Ok(Some(Callee::new(
            None,
            NullInput::Strict,
            NullResult::OnlyOnNullInput,
            if matches!(self.0, Mode::Volatile) {
                Volatility::Volatile
            } else {
                Volatility::Immutable
            },
            CalleeKind::Normal,
            if matches!(self.0, Mode::Length) {
                Type::Builtin(BuiltinType::Varchar(CharLength::new(3)))
            } else if matches!(self.0, Mode::Boolean) {
                Type::Builtin(BuiltinType::Boolean)
            } else {
                Type::Builtin(BuiltinType::Uuid)
            },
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
    ) -> Result<Option<Evaluation<u32>>, Self::Error> {
        if !matches!(self.0, Mode::Length) {
            return Ok(None);
        }
        assert_eq!(arguments.len(), 3);
        assert_eq!(arguments[1].constant(), Some(&PgValue::Integer(7)));
        self.1 = true;
        if arguments[2].constant() == Some(&PgValue::Boolean(false)) {
            return Ok(Some(Evaluation::raising(
                Type::Builtin(BuiltinType::Varchar(CharLength::new(3))),
                Some(pg::STRING_DATA_RIGHT_TRUNCATION),
            )));
        }
        assert_eq!(arguments[2].constant(), Some(&PgValue::Boolean(true)));
        let Some(PgValue::Text(text)) = arguments[0].constant() else { panic!("text source") };
        Ok(Some(Evaluation::known(
            PgValue::Text(text.chars().take(3).collect()),
            Type::Builtin(BuiltinType::Varchar(CharLength::new(3))),
        )))
    }
}

fn read(text: &str, mode: Mode) -> Evaluation<u32> {
    let dialect = PostgreSqlDialect {};
    let expression = Parser::new(&dialect)
        .try_with_sql(text)
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses");
    let mut context = Catalog(mode, false);
    let evaluation = evaluate(&expression, &dialect, &mut context, &Guarantees::new())
        .expect("infallible catalog");
    if matches!(mode, Mode::Length) {
        assert!(context.1);
    }
    let facts = sqlparser_expr_eval::evaluate_with_facts(
        &expression,
        &dialect,
        &mut context,
        &Guarantees::new(),
        sqlparser_expr_eval::EvaluationSettings::default(),
    )
    .expect("infallible catalog");
    assert_eq!(facts.evaluation(), &evaluation);
    assert_eq!(facts.get(&expression).expect("cast facts").base(), &evaluation);
    if matches!(mode, Mode::Unresolved | Mode::Missing | Mode::Volatile) {
        assert_eq!(facts.get(&expression).expect("cast facts").volatility(), Volatility::Volatile);
    }
    evaluation
}

#[test]
fn catalog_free_cast_keeps_builtin_folding() {
    assert_eq!(
        read("'abcd'::varchar(3)", Mode::NoCatalog).constant(),
        Some(&PgValue::Text("abc".into()))
    );
}

#[test]
fn unresolved_catalog_cast_is_unknown() {
    let value = read("1::integer", Mode::Unresolved);
    assert!(value.constant().is_none());
    assert!(value.may_raise());
}

#[test]
fn a_cast_of_a_raising_source_keeps_its_sqlstate_only_where_the_cast_exists() {
    let cast = read("raising::uuid", Mode::Opaque);
    assert!(cast.always_raises());
    assert_eq!(cast.raises(), Raises::Only(pg::DIVISION_BY_ZERO));
    let unresolved = read("raising::uuid", Mode::Unresolved);
    assert!(unresolved.always_raises());
    assert_eq!(unresolved.raises().sqlstate(), None);
    let missing = read("raising::uuid", Mode::Missing);
    assert!(missing.always_raises());
    assert_eq!(missing.raises(), Raises::Only(pg::CANNOT_COERCE));
}

#[test]
fn a_missing_catalog_cast_always_raises_cannot_coerce() {
    for text in ["CAST(true AS bigint)", "x::bigint"] {
        let value = read(text, Mode::Missing);
        assert!(value.always_raises(), "{text}");
        assert_eq!(value.raises(), Raises::Only(pg::CANNOT_COERCE), "{text}");
        assert_eq!(value.ty(), Some(&Type::Builtin(BuiltinType::Bigint)), "{text}");
    }
}

#[test]
fn a_missing_catalog_cast_raises_as_it_runs_under_a_dialect_that_resolves_while_running() {
    let dialect = sqlparser::dialect::GenericDialect {};
    let read = |text: &str| {
        let expression = Parser::new(&dialect)
            .try_with_sql(text)
            .expect("SQL parses")
            .parse_expr()
            .expect("expression parses");
        evaluate(&expression, &dialect, &mut Catalog(Mode::Missing, false), &Guarantees::new())
            .expect("infallible catalog")
    };
    let cast = read("CAST(true AS bigint)");
    assert!(cast.always_raises());
    assert_eq!(cast.raises(), Raises::Only(pg::CANNOT_COERCE));
    let skipped = read("TRUE OR CAST(true AS bigint) = 1");
    assert_eq!(skipped.outcomes(), sqlparser_expr_eval::Outcomes::TRUE);
}

#[test]
fn catalog_function_replaces_builtin_cast() {
    let value = read("1::uuid", Mode::Opaque);
    assert_eq!(value.ty(), Some(&Type::Builtin(BuiltinType::Uuid)));
    assert!(!value.always_raises());
    assert!(value.constant().is_none());
}

#[test]
fn length_function_receives_explicit_flag() {
    assert_eq!(
        read("'abcd'::varchar(3)", Mode::Length).constant(),
        Some(&PgValue::Text("abc".into()))
    );
}

#[test]
fn inserted_length_function_receives_implicit_flag() {
    let mut context = Catalog(Mode::Length, false);
    let evaluation = sqlparser_expr_eval::coerce(
        &mut context,
        Evaluation::known(PgValue::Text("abcd".into()), Type::Builtin(BuiltinType::Text)),
        &Coercion {
            target: Type::Builtin(BuiltinType::Varchar(CharLength::new(3))),
            steps: vec![CoercionStep::LengthCoercion { cast: 1, typmod: 7 }],
        },
    )
    .expect("infallible catalog");
    assert!(context.1);
    assert!(evaluation.always_raises());
}

#[test]
fn catalog_cast_does_not_narrow_its_source_as_an_identity() {
    assert!(read("x::boolean AND NOT x", Mode::Boolean).outcomes().truth);
}

#[test]
fn output_casts_of_unlisted_builtin_values_do_not_raise() {
    for source in [BuiltinType::Integer, BuiltinType::Name] {
        let value = Evaluation::unknown(Type::Builtin(source)).with_raises(Raises::Never);
        let target = Type::Builtin(BuiltinType::Text);
        let converted = sqlparser_expr_eval::coerce(
            &mut Catalog(Mode::NoCatalog, false),
            value,
            &Coercion {
                target: target.clone(),
                steps: vec![CoercionStep::AutomaticInOut { target }],
            },
        )
        .expect("infallible catalog");
        assert!(!converted.may_raise(), "{source:?}");
    }
}

#[test]
fn assignment_length_coercion_discards_excess_spaces() {
    let value =
        Evaluation::known(PgValue::Text("ab  ".into()), Type::Builtin(BuiltinType::Unknown));
    let converted = sqlparser_expr_eval::coerce(
        &mut Catalog(Mode::NoCatalog, false),
        value,
        &Coercion {
            target: Type::Builtin(BuiltinType::Varchar(CharLength::new(2))),
            steps: vec![
                CoercionStep::LiteralInput { type_name: Type::Builtin(BuiltinType::Varchar(None)) },
                CoercionStep::LengthCoercion { cast: 2, typmod: 6 },
            ],
        },
    )
    .expect("infallible catalog");
    assert_eq!(converted.constant(), Some(&PgValue::Text("ab".into())));
    assert!(!converted.may_raise());
}

#[test]
fn array_input_checks_each_domain_element_including_null() {
    for (text, raises) in [("{1}", false), ("{-1}", true), ("{NULL}", true)] {
        let target = Type::Catalog(11);
        let converted = sqlparser_expr_eval::coerce(
            &mut Catalog(Mode::NoCatalog, false),
            Evaluation::known(PgValue::Text(text.into()), Type::Builtin(BuiltinType::Unknown)),
            &Coercion {
                target: target.clone(),
                steps: vec![CoercionStep::LiteralInput { type_name: target }],
            },
        )
        .expect("infallible catalog");
        assert_eq!(converted.always_raises(), raises, "{text}");
        assert_eq!(converted.may_raise(), raises, "{text}");
    }
}

#[test]
fn numeric_assignment_rounds_to_the_selected_scale() {
    let value = read("1.25", Mode::NoCatalog);
    let target = Type::Builtin(BuiltinType::Numeric(Some(
        NumericTypmod::new(5, 1).expect("valid modifier"),
    )));
    let converted = sqlparser_expr_eval::coerce(
        &mut Catalog(Mode::NoCatalog, false),
        value,
        &Coercion {
            target,
            steps: vec![CoercionStep::LengthCoercion { cast: 3, typmod: 327_685 }],
        },
    )
    .expect("infallible catalog");
    assert_eq!(converted.constant(), read("1.3", Mode::NoCatalog).constant());
    assert!(!converted.may_raise(), "{converted:?}");
}

#[test]
fn array_literal_input_keeps_checks_on_an_outer_domain() {
    let target = Type::Catalog(12);
    let converted = sqlparser_expr_eval::coerce(
        &mut Catalog(Mode::NoCatalog, false),
        Evaluation::known(PgValue::Text("{1}".into()), Type::Builtin(BuiltinType::Unknown)),
        &Coercion {
            target: target.clone(),
            steps: vec![CoercionStep::LiteralInput { type_name: target }],
        },
    )
    .expect("infallible catalog");
    assert!(converted.always_raises(), "{converted:?}");
}

#[test]
fn representation_preserving_input_reuses_owned_text_and_set() {
    for source in [BuiltinType::Unknown, BuiltinType::Text, BuiltinType::Varchar(None)] {
        let value =
            Evaluation::known(PgValue::Text("retained allocation".into()), Type::Builtin(source))
                .with_null(true)
                .with_raises(Raises::Any)
                .with_collation(sqlparser_expr_eval::TextRules {
                    explicit: true,
                    ..sqlparser_expr_eval::TextRules::UNKNOWN
                });
        let sqlparser_expr_eval::Values::Listed(values) = value.values() else { panic!("listed") };
        let datum = values.first().expect("text");
        let datum_address = core::ptr::from_ref(datum).addr();
        let PgValue::Text(text) = datum else { panic!("text") };
        let text_address = text.as_ptr().addr();
        let target = Type::Builtin(BuiltinType::Text);
        let expected = value.clone().with_type(target.clone());
        let converted = sqlparser_expr_eval::coerce(
            &mut Catalog(Mode::Length, false),
            value,
            &Coercion {
                target: target.clone(),
                steps: vec![CoercionStep::LiteralInput { type_name: target }],
            },
        )
        .expect("infallible");
        assert_eq!(converted, expected);
        let sqlparser_expr_eval::Values::Listed(values) = converted.values() else {
            panic!("listed")
        };
        let datum = values.first().expect("text");
        assert_eq!(core::ptr::from_ref(datum).addr(), datum_address);
        let PgValue::Text(text) = datum else { panic!("text") };
        assert_eq!(text.as_ptr().addr(), text_address);
    }
}

#[test]
fn cast_facts_include_volatile_catalog_implementation() {
    read("'value'::uuid", Mode::Volatile);
}
