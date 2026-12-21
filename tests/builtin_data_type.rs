#![cfg(test)]
//! Canonical `DataType` nodes of built-in identities.

use sql_values::postgres::{
    BitLength, BuiltinType, CharLength, IntervalFields, IntervalTypmod, NumericTypmod,
    TimePrecision,
};
use sqlparser::{
    ast::{
        ArrayElemTypeDef, CharacterLength, DataType, ExactNumberInfo, Ident, ObjectName,
        TimezoneInfo,
    },
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{builtin_data_type, builtin_type};

fn parse(sql: &str) -> DataType {
    Parser::new(&PostgreSqlDialect {})
        .try_with_sql(sql)
        .expect("valid tokens")
        .parse_data_type()
        .expect("a PostgreSQL type")
}

fn interval(fields: Option<IntervalFields>, precision: Option<u8>) -> IntervalTypmod {
    IntervalTypmod::new(fields, precision).expect("an interval modifier")
}

/// Every built-in identity, and modified identities of each modifier family.
fn samples() -> Vec<BuiltinType> {
    let numeric = NumericTypmod::new(10, 2).expect("numeric(10,2)");
    let negative_scale = NumericTypmod::new(8, -2).expect("numeric(8,-2)");
    let one = CharLength::new(1).expect("length 1");
    let seven = CharLength::new(7).expect("length 7");
    let bit = BitLength::new(7).expect("bit length 7");
    let bit_one = BitLength::new(1).expect("bit length 1");
    let zero = TimePrecision::new(0);
    let three = TimePrecision::new(3);
    let mut samples = BuiltinType::ALL.to_vec();
    samples.extend([
        BuiltinType::Numeric(Some(numeric)),
        BuiltinType::Numeric(Some(negative_scale)),
        BuiltinType::NumericArray(Some(numeric)),
        BuiltinType::Varchar(Some(seven)),
        BuiltinType::VarcharArray(Some(seven)),
        BuiltinType::Bpchar(Some(one)),
        BuiltinType::Bpchar(Some(seven)),
        BuiltinType::BpcharArray(Some(seven)),
        BuiltinType::Bit(Some(bit_one)),
        BuiltinType::Bit(Some(bit)),
        BuiltinType::BitArray(Some(bit)),
        BuiltinType::Varbit(Some(bit)),
        BuiltinType::VarbitArray(Some(bit)),
        BuiltinType::Time(Some(zero)),
        BuiltinType::Time(Some(three)),
        BuiltinType::TimeArray(Some(three)),
        BuiltinType::TimeTz(Some(three)),
        BuiltinType::TimeTzArray(Some(three)),
        BuiltinType::Timestamp(Some(three)),
        BuiltinType::TimestampArray(Some(three)),
        BuiltinType::TimestampTz(Some(three)),
        BuiltinType::TimestampTzArray(Some(three)),
        BuiltinType::Interval(interval(None, Some(3))),
        BuiltinType::IntervalArray(interval(None, Some(3))),
    ]);
    for fields in [
        IntervalFields::Year,
        IntervalFields::Month,
        IntervalFields::Day,
        IntervalFields::Hour,
        IntervalFields::Minute,
        IntervalFields::Second,
        IntervalFields::YearToMonth,
        IntervalFields::DayToHour,
        IntervalFields::DayToMinute,
        IntervalFields::DayToSecond,
        IntervalFields::HourToMinute,
        IntervalFields::HourToSecond,
        IntervalFields::MinuteToSecond,
    ] {
        for precision in [None, Some(0), Some(3)] {
            samples.push(BuiltinType::Interval(interval(Some(fields), precision)));
            samples.push(BuiltinType::IntervalArray(interval(Some(fields), precision)));
        }
    }
    samples
}

/// Whether PostgreSQL's grammar refuses the printed spelling, which only a
/// typmod list such as `pg_catalog.interval(2048, 3)` reaches.
fn grammar_refuses(builtin: BuiltinType) -> bool {
    let typmod = builtin.typmod();
    let second = 1 << 12;
    matches!(builtin, BuiltinType::Interval(_) | BuiltinType::IntervalArray(_))
        && typmod != -1
        && typmod & 0xffff != 0xffff
        && (typmod >> 16) & second == 0
}

#[test]
fn every_identity_builds_the_node_its_spelling_parses_to() {
    for builtin in samples() {
        let spelling = builtin.to_string();
        let node = builtin_data_type(builtin);
        assert!(node.to_string().eq_ignore_ascii_case(&spelling), "{node} prints {spelling}");
        assert_eq!(node, parse(&spelling), "{spelling}");
        let expected = (!grammar_refuses(builtin)).then_some(builtin);
        assert_eq!(builtin_type(&node), expected, "{spelling}");
    }
}

#[test]
fn spellings_of_one_identity_share_one_node() {
    let length = |length| Some(CharacterLength::IntegerLength { length, unit: None });
    for (spellings, expected) in [
        (&["INT", "int4", "integer", "pg_catalog.int4"][..], DataType::Integer(None)),
        (&["VARCHAR(3)", "character varying(3)"], DataType::CharacterVarying(length(3))),
        (
            &["NUMERIC(10,2)", "decimal(10,2)"],
            DataType::Numeric(ExactNumberInfo::PrecisionAndScale(10, 2)),
        ),
        (&["NUMERIC(10)"], DataType::Numeric(ExactNumberInfo::PrecisionAndScale(10, 0))),
        (&["FLOAT8", "double precision", "float"], DataType::DoublePrecision),
        (&["BOOL", "boolean"], DataType::Boolean),
        (
            &["TIMESTAMPTZ(3)", "timestamp(3) with time zone"],
            DataType::Timestamp(Some(3), TimezoneInfo::WithTimeZone),
        ),
        (
            &["INT[][]", "integer[]", "INT[3]", "_int4"],
            DataType::Array(ArrayElemTypeDef::SquareBracket(
                Box::new(DataType::Integer(None)),
                None,
            )),
        ),
        (&["character", "char"], DataType::Character(length(1))),
        (&["bpchar"], DataType::Custom(ObjectName::from(vec![Ident::new("bpchar")]), vec![])),
        (
            &["\"char\""],
            DataType::Custom(ObjectName::from(vec![Ident::with_quote('"', "char")]), vec![]),
        ),
        (&["bit"], DataType::Bit(Some(1))),
        (
            &["\"bit\""],
            DataType::Custom(ObjectName::from(vec![Ident::with_quote('"', "bit")]), vec![]),
        ),
    ] {
        for spelling in spellings {
            let builtin = builtin_type(&parse(spelling)).expect("a built-in type");
            assert_eq!(builtin_data_type(builtin), expected, "{spelling}");
        }
    }
}
