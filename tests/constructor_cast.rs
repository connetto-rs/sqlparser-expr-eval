//! A written cast over `ARRAY[...]` pushed into the constructor's elements.
#![cfg(test)]

use core::convert::Infallible;

use sqlparser::{
    ast::{DataType, Expr, Function},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    Callee, CastResolution, Coercion, CoercionStep, CommonType, CommonTypeKind, Context,
    Evaluation, EvaluationSettings, ExpressionFacts, Guarantees, Raises, Resolved, Type,
    Volatility, builtin_type, evaluate_with_facts, sql_values::postgres::BuiltinType, sqlstate::pg,
};

/// The domain `d` over `text[]`.
const DOMAIN: u32 = 1;

const REFUSING_DOMAIN: u32 = 2;

#[derive(Default)]
struct Catalog {
    lookups: Vec<(Type<u32>, Type<u32>)>,
}

impl Context for Catalog {
    type Reference = u32;
    type Type = u32;
    type Operator = Infallible;
    type Function = Infallible;
    type Cast = Infallible;
    type OperatorFamily = Infallible;
    type Error = Infallible;

    fn has_catalog(&self) -> bool {
        true
    }

    fn reference(&mut self, expression: &Expr) -> Result<Option<Resolved<u32, u32>>, Infallible> {
        let Expr::Identifier(identifier) = expression else { return Ok(None) };
        Ok(match identifier.value.as_str() {
            "i" => {
                Some(Resolved {
                    reference: 1,
                    evaluation: Evaluation::unknown(Type::Builtin(BuiltinType::Integer))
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
            "raising_flag" => {
                Some(Resolved {
                    reference: 3,
                    evaluation: Evaluation::raising(
                        Type::Builtin(BuiltinType::Boolean),
                        Some(pg::DIVISION_BY_ZERO),
                    ),
                })
            }
            _ => None,
        })
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Infallible> {
        Ok(Vec::new())
    }

    fn data_type(&self, data_type: &DataType) -> Option<Type<u32>> {
        match data_type {
            DataType::Custom(name, _) if name.to_string() == "d" => Some(Type::Catalog(DOMAIN)),
            DataType::Custom(name, _) if name.to_string() == "refusing" => {
                Some(Type::Catalog(REFUSING_DOMAIN))
            }
            data_type => builtin_type(data_type).map(Type::Builtin),
        }
    }

    fn domain_base(&self, handle: &u32) -> Option<Type<u32>> {
        matches!(*handle, DOMAIN | REFUSING_DOMAIN).then_some(Type::Builtin(BuiltinType::TextArray))
    }

    /// Untyped literals meet as `text`, constructors as `text[]`.
    fn common_type(
        &mut self,
        kind: CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<CommonType<Infallible, u32>>, Infallible> {
        assert_eq!(kind, CommonTypeKind::Array);
        let nested = inputs.iter().all(|input| matches!(input, Expr::Array(_)));
        let target = Type::Builtin(if nested { BuiltinType::TextArray } else { BuiltinType::Text });
        let steps = if nested {
            Vec::new()
        } else {
            vec![CoercionStep::LiteralInput { type_name: target.clone() }]
        };
        Ok(Some(CommonType {
            inputs: vec![Coercion { target: target.clone(), steps }; inputs.len()],
            target,
        }))
    }

    /// `boolean` has no cast to `bigint` nor `text[]` to `refusing`, and every
    /// other unlisted pair is unresolved.
    fn explicit_coercion(
        &mut self,
        source: &Type<u32>,
        target: &Type<u32>,
    ) -> Result<CastResolution<Infallible, u32>, Infallible> {
        self.lookups.push((source.clone(), target.clone()));
        let text = Type::Builtin(BuiltinType::Text);
        let steps = match (source, target) {
            (source, target) if source == target => Vec::new(),
            (Type::Builtin(BuiltinType::Unknown), target) => {
                vec![CoercionStep::LiteralInput { type_name: target.clone() }]
            }
            (Type::Builtin(BuiltinType::Integer), target) if *target == text => {
                vec![CoercionStep::AutomaticInOut { target: text }]
            }
            (Type::Builtin(BuiltinType::TextArray), Type::Catalog(DOMAIN)) => {
                vec![CoercionStep::DomainCheck { domain: DOMAIN }]
            }
            (Type::Builtin(BuiltinType::Boolean), Type::Builtin(BuiltinType::Bigint))
            | (Type::Builtin(BuiltinType::TextArray), Type::Catalog(REFUSING_DOMAIN)) => {
                return Ok(CastResolution::Missing);
            }
            _ => return Ok(CastResolution::Unresolved),
        };
        Ok(CastResolution::Coercion(Coercion { target: target.clone(), steps }))
    }
}

fn parse(text: &str) -> Expr {
    Parser::new(&PostgreSqlDialect {})
        .try_with_sql(text)
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses")
}

fn facts<'expression>(
    expression: &'expression Expr,
    catalog: &mut Catalog,
) -> ExpressionFacts<'expression, u32, Infallible> {
    evaluate_with_facts(
        expression,
        &PostgreSqlDialect {},
        catalog,
        &Guarantees::new(),
        EvaluationSettings::default(),
    )
    .expect("infallible catalog")
}

fn operand(cast: &Expr) -> &Expr {
    let Expr::Cast { expr, .. } = cast else { panic!("expected a cast") };
    expr
}

fn constructor(expression: &Expr) -> &Expr {
    match expression {
        Expr::Nested(inner) => constructor(inner),
        expression => expression,
    }
}

fn input(target: BuiltinType) -> Coercion<Infallible, u32> {
    Coercion {
        target: Type::Builtin(target),
        steps: vec![CoercionStep::LiteralInput { type_name: Type::Builtin(target) }],
    }
}

#[test]
fn each_element_takes_its_own_cast_to_the_element_type() {
    let expression = parse("(ARRAY[i, 'a', NULL])::text[]");
    let mut catalog = Catalog::default();
    let facts = facts(&expression, &mut catalog);
    let text = Type::Builtin(BuiltinType::Text);
    assert_eq!(
        catalog.lookups,
        [
            (Type::Builtin(BuiltinType::Integer), text.clone()),
            (Type::Builtin(BuiltinType::Unknown), text.clone()),
            (Type::Builtin(BuiltinType::Unknown), text.clone()),
        ]
    );
    assert_eq!(
        facts.occurrences().pushed_cast(constructor(operand(&expression))),
        Some(
            &[
                Some(Coercion {
                    target: text.clone(),
                    steps: vec![CoercionStep::AutomaticInOut { target: text }],
                }),
                Some(input(BuiltinType::Text)),
                Some(input(BuiltinType::Text)),
            ][..]
        )
    );
    let cast = facts.get(&expression).expect("cast facts");
    assert!(cast.identity_cast());
    assert_eq!(cast.base().ty(), Some(&Type::Builtin(BuiltinType::TextArray)));
    assert!(!cast.base().may_raise());
    assert_eq!(
        facts.get(operand(&expression)).expect("constructor facts").base(),
        facts.evaluation()
    );
}

#[test]
fn sub_arrays_take_the_cast_element_by_element() {
    let expression = parse("ARRAY[ARRAY['a'], (ARRAY['b'])]::text[]");
    let mut catalog = Catalog::default();
    let facts = facts(&expression, &mut catalog);
    let Expr::Array(outer) = operand(&expression) else { panic!("expected a constructor") };
    let occurrences = facts.occurrences();
    assert_eq!(occurrences.pushed_cast(operand(&expression)), Some(&[None, None][..]));
    for element in &outer.elem {
        assert_eq!(
            occurrences.pushed_cast(constructor(element)),
            Some(&[Some(input(BuiltinType::Text))][..])
        );
    }
    assert!(facts.get(&expression).expect("cast facts").identity_cast());
    assert_eq!(facts.evaluation().ty(), Some(&Type::Builtin(BuiltinType::TextArray)));
}

#[test]
fn a_domain_over_an_array_keeps_its_cast_over_the_pushed_elements() {
    let expression = parse("ARRAY[i]::d");
    let mut catalog = Catalog::default();
    let facts = facts(&expression, &mut catalog);
    let text = Type::Builtin(BuiltinType::Text);
    assert_eq!(
        catalog.lookups,
        [
            (Type::Builtin(BuiltinType::Integer), text.clone()),
            (Type::Builtin(BuiltinType::TextArray), Type::Catalog(DOMAIN)),
        ]
    );
    assert_eq!(
        facts.occurrences().pushed_cast(operand(&expression)),
        Some(
            &[Some(Coercion {
                target: text.clone(),
                steps: vec![CoercionStep::AutomaticInOut { target: text }],
            })][..]
        )
    );
    assert!(!facts.get(&expression).expect("cast facts").identity_cast());
    assert_eq!(facts.evaluation().ty(), Some(&Type::Catalog(DOMAIN)));
}

#[test]
fn an_element_of_the_element_type_needs_no_conversion() {
    let expression = parse("ARRAY[i, '1']::integer[]");
    let mut catalog = Catalog::default();
    let facts = facts(&expression, &mut catalog);
    assert_eq!(
        facts.occurrences().pushed_cast(operand(&expression)),
        Some(&[None, Some(input(BuiltinType::Integer))][..])
    );
    assert!(facts.get(&expression).expect("cast facts").identity_cast());
}

#[test]
fn an_empty_constructor_takes_the_cast_type() {
    let expression = parse("ARRAY[]::text[]");
    let mut catalog = Catalog::default();
    let facts = facts(&expression, &mut catalog);
    assert_eq!(facts.occurrences().pushed_cast(operand(&expression)), Some(&[][..]));
    assert_eq!(facts.evaluation().ty(), Some(&Type::Builtin(BuiltinType::TextArray)));
    assert!(!facts.evaluation().may_raise());
}

#[test]
fn a_raising_element_raises_the_cast_with_its_sqlstate() {
    let expression = parse("ARRAY[raising]::text[]");
    let mut catalog = Catalog::default();
    let facts = facts(&expression, &mut catalog);
    assert!(facts.evaluation().always_raises());
    assert_eq!(facts.evaluation().raises(), Raises::Only(pg::DIVISION_BY_ZERO));
}

#[test]
fn an_element_without_a_cast_leaves_the_cast_unknown() {
    let expression = parse("ARRAY[i, TRUE]::text[]");
    let mut catalog = Catalog::default();
    let facts = facts(&expression, &mut catalog);
    assert_eq!(facts.occurrences().pushed_cast(operand(&expression)), None);
    let cast = facts.get(&expression).expect("cast facts");
    assert!(!cast.identity_cast());
    assert_eq!(cast.volatility(), Volatility::Volatile);
    assert_eq!(cast.base().ty(), Some(&Type::Builtin(BuiltinType::TextArray)));
}

#[test]
fn an_element_without_a_cast_raises_cannot_coerce_before_any_element_runs() {
    for text in [
        "ARRAY[TRUE]::bigint[]",
        "ARRAY[raising, TRUE]::bigint[]",
        "ARRAY[raising_flag]::bigint[]",
        "ARRAY[TRUE, 'a']::bigint[]",
        "ARRAY[ARRAY[TRUE], ARRAY['a']]::bigint[]",
    ] {
        let expression = parse(text);
        let facts = facts(&expression, &mut Catalog::default());
        assert_eq!(facts.occurrences().pushed_cast(constructor(operand(&expression))), None);
        let cast = facts.get(&expression).expect("cast facts");
        assert!(cast.base().always_raises(), "{text}");
        assert_eq!(cast.base().raises(), Raises::Only(pg::CANNOT_COERCE), "{text}");
        assert_eq!(cast.base().ty(), Some(&Type::Builtin(BuiltinType::BigintArray)), "{text}");
        assert_eq!(cast.volatility(), Volatility::Volatile, "{text}");
    }
}

/// PostgreSQL 18.7 reads every element, and then an earlier element's untyped
/// literal, before it looks up a later element's cast.
#[test]
fn an_earlier_element_the_element_type_cannot_read_raises_first() {
    for (text, sqlstate) in [
        ("ARRAY['a', TRUE]::bigint[]", pg::INVALID_TEXT_REPRESENTATION),
        ("ARRAY[ARRAY['a'], ARRAY[TRUE]]::bigint[]", pg::INVALID_TEXT_REPRESENTATION),
        ("ARRAY[i AND TRUE, TRUE]::bigint[]", pg::DATATYPE_MISMATCH),
    ] {
        let expression = parse(text);
        let facts = facts(&expression, &mut Catalog::default());
        let cast = facts.get(&expression).expect("cast facts");
        assert_eq!(cast.base().parse_refusal(), Some(Raises::Only(sqlstate)), "{text}");
        assert_eq!(cast.base().ty(), Some(&Type::Builtin(BuiltinType::BigintArray)), "{text}");
    }
}

#[test]
fn a_domain_without_a_cast_from_its_base_raises_cannot_coerce() {
    let expression = parse("ARRAY['a']::refusing");
    let facts = facts(&expression, &mut Catalog::default());
    let cast = facts.get(&expression).expect("cast facts");
    assert_eq!(cast.base().raises(), Raises::Only(pg::CANNOT_COERCE));
    assert!(cast.base().always_raises());
    assert_eq!(cast.base().ty(), Some(&Type::Catalog(REFUSING_DOMAIN)));
}

#[test]
fn a_raising_element_whose_cast_is_unresolved_raises_without_a_sqlstate() {
    let expression = parse("ARRAY[raising_flag]::text[]");
    let facts = facts(&expression, &mut Catalog::default());
    assert!(facts.evaluation().always_raises());
    assert_eq!(facts.evaluation().raises().sqlstate(), None);
}

#[test]
fn sub_arrays_add_a_dimension_with_or_without_a_cast() {
    let written = parse("ARRAY[ARRAY['a'], ARRAY['b']]");
    let cast = parse("ARRAY[ARRAY['a'], ARRAY['b']]::text[]");
    let written_facts = facts(&written, &mut Catalog::default());
    let cast_facts = facts(&cast, &mut Catalog::default());
    assert_eq!(written_facts.evaluation(), cast_facts.evaluation());
    let Some(sqlparser_expr_eval::sql_values::postgres::PgValue::Array(array)) =
        written_facts.evaluation().constant()
    else {
        panic!("expected a constant array")
    };
    assert_eq!(array.dims().len(), 2);
}
