//! PostgreSQL literal type inference.

use sqlparser::{
    ast::{Expr, Value},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{literal_type, sql_values::postgres::BuiltinType};

#[test]
fn postgres_literal_types() {
    for (text, expected) in [
        ("X'1F'", BuiltinType::Bit(None)),
        ("B'101'", BuiltinType::Bit(None)),
        ("U&'x'", BuiltinType::Unknown),
        ("N'x'", BuiltinType::Bpchar(None)),
        ("E'x'", BuiltinType::Unknown),
        ("'x'", BuiltinType::Unknown),
        ("NULL", BuiltinType::Unknown),
        ("$$x$$", BuiltinType::Unknown),
        ("true", BuiltinType::Boolean),
        ("0x8000000000000000", BuiltinType::Numeric(None)),
        ("0x_1F", BuiltinType::Integer),
        ("0b101", BuiltinType::Integer),
        ("0o17", BuiltinType::Integer),
        ("1_000", BuiltinType::Integer),
        ("00012", BuiltinType::Integer),
        ("5.", BuiltinType::Numeric(None)),
        (".5", BuiltinType::Numeric(None)),
        ("1e5", BuiltinType::Numeric(None)),
        ("2147483648", BuiltinType::Bigint),
        ("9223372036854775808", BuiltinType::Numeric(None)),
    ] {
        let expression =
            Parser::new(&PostgreSqlDialect {}).try_with_sql(text).unwrap().parse_expr().unwrap();
        let Expr::Value(value) = expression else { panic!("expected a literal {text}") };
        assert_eq!(literal_type(&value.value), Some(expected), "{text}");
        if text == "X'1F'" {
            assert!(matches!(value.value, Value::HexStringLiteral(_)));
        }
        if text == "B'101'" {
            assert!(matches!(value.value, Value::SingleQuotedByteStringLiteral(_)));
        }
    }
}

#[test]
fn a_number_token_carrying_its_minus_is_typed_with_its_sign() {
    for (digits, expected) in [
        ("-7", BuiltinType::Integer),
        ("-2147483648", BuiltinType::Integer),
        ("-9223372036854775808", BuiltinType::Bigint),
        ("-9223372036854775809", BuiltinType::Numeric(None)),
    ] {
        assert_eq!(literal_type(&Value::Number(digits.into(), false)), Some(expected), "{digits}");
    }
}

#[test]
fn unsupported_values_have_no_postgres_type() {
    for value in [
        Value::Placeholder("$1".into()),
        Value::Number("0x".into(), false),
        Value::DoubleQuotedString("x".into()),
    ] {
        assert_eq!(literal_type(&value), None);
    }
}
