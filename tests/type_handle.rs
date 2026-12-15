#![cfg(test)]
//! Catalog handles preserve enum order and domain identity.

use core::convert::Infallible;

use sql_values::postgres::{BuiltinType, PgValue};
use sqlparser::{
    ast::{DataType, Expr, Function},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    Callee, Context, Evaluation, Guarantees, PostgreSqlOptions, Raises, Resolved, Type, evaluate,
    sqlstate::pg,
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Handle {
    Priority,
    PositiveInteger,
}

struct Catalog {
    labels: Vec<String>,
}

impl Context for Catalog {
    type Reference = String;
    type Type = Handle;
    type Operator = Infallible;
    type Function = Infallible;
    type Cast = Infallible;
    type OperatorFamily = Infallible;
    type Error = Infallible;

    fn reference(&mut self, _: &Expr) -> Result<Option<Resolved<String, Handle>>, Infallible> {
        Ok(None)
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<Handle>>, Infallible> {
        Ok(Vec::new())
    }

    fn data_type(&self, data_type: &DataType) -> Option<Type<Handle>> {
        match data_type {
            DataType::Custom(name, _) if name.to_string() == "priority" => {
                Some(Type::Catalog(Handle::Priority))
            }
            DataType::Custom(name, _) if name.to_string() == "positive_integer" => {
                Some(Type::Catalog(Handle::PositiveInteger))
            }
            _ => sqlparser_expr_eval::builtin_type(data_type).map(Type::Builtin),
        }
    }

    fn enum_labels(&self, handle: &Handle) -> Option<&[String]> {
        (*handle == Handle::Priority).then_some(self.labels.as_slice())
    }

    fn domain_base(&self, handle: &Handle) -> Option<Type<Handle>> {
        (*handle == Handle::PositiveInteger).then_some(Type::Builtin(BuiltinType::Integer))
    }

    fn cast_checks(&mut self, handle: &Handle) -> Result<bool, Infallible> {
        Ok(*handle == Handle::PositiveInteger)
    }

    fn checked_cast(
        &mut self,
        _: &Handle,
        converted: Evaluation<Handle>,
    ) -> Result<Evaluation<Handle>, Infallible> {
        Ok(match converted.constant() {
            Some(PgValue::Integer(value)) if *value > 0 => converted,
            Some(PgValue::Integer(_)) => {
                Evaluation::raising(
                    Type::Catalog(Handle::PositiveInteger),
                    Some(pg::CHECK_VIOLATION),
                )
            }
            _ => converted.with_raises(Raises::Any),
        })
    }
}

fn read(sql: &str) -> Result<Evaluation<Handle>, sqlparser::parser::ParserError> {
    let expression = Parser::new(&PostgreSqlDialect {}).try_with_sql(sql)?.parse_expr()?;
    let mut catalog =
        Catalog { labels: vec!["urgent".into(), "routine".into(), "deferred".into()] };
    Ok(evaluate(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut catalog,
        &Guarantees::new(),
    )
    .unwrap_or_else(|never| match never {}))
}

#[test]
fn enum_order_comes_from_the_context() -> Result<(), sqlparser::parser::ParserError> {
    let result = read("'urgent'::priority < 'deferred'::priority")?;
    assert_eq!(result.constant(), Some(&PgValue::Boolean(true)));
    Ok(())
}

#[test]
fn domain_conversion_uses_its_builtin_base_and_handle_checks()
-> Result<(), sqlparser::parser::ParserError> {
    let result = read("'42'::positive_integer")?;
    assert_eq!(result.constant(), Some(&PgValue::Integer(42)));
    assert_eq!(result.ty(), Some(&Type::Catalog(Handle::PositiveInteger)));
    assert!(read("'-1'::positive_integer")?.always_raises());
    Ok(())
}
