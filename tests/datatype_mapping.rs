#![cfg(test)]
//! PostgreSQL type identity parity.

use std::{
    io::{self, BufRead, BufReader},
    process::{Command, Stdio},
};

use sqlparser::{
    ast::{DataType, Ident, ObjectName, ObjectNamePart, TypeModifier},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::builtin_type;

struct Builtins;

impl sqlparser_expr_eval::Context for Builtins {
    type Reference = ();
    type Type = core::convert::Infallible;
    type Operator = core::convert::Infallible;
    type Function = core::convert::Infallible;
    type Cast = core::convert::Infallible;
    type OperatorFamily = core::convert::Infallible;
    type Error = core::convert::Infallible;

    fn reference(
        &mut self,
        _expression: &sqlparser::ast::Expr,
    ) -> Result<Option<sqlparser_expr_eval::Resolved<()>>, Self::Error> {
        Ok(None)
    }

    fn callees(
        &mut self,
        _call: &sqlparser::ast::Function,
    ) -> Result<Vec<sqlparser_expr_eval::Callee>, Self::Error> {
        Ok(Vec::new())
    }
}

struct Postgres(String);

impl Postgres {
    fn query(&self, query: &str) -> io::Result<std::process::Output> {
        Command::new("timeout")
            .args([
                "20",
                "docker",
                "exec",
                &self.0,
                "psql",
                "-U",
                "postgres",
                "-At",
                "-v",
                "ON_ERROR_STOP=1",
                "-c",
                query,
            ])
            .output()
    }
}

impl Drop for Postgres {
    fn drop(&mut self) {
        let _ = Command::new("docker").args(["rm", "-f", "-v", &self.0]).output();
    }
}

#[test]
#[ignore = "requires Docker with postgres:18"]
fn postgres_18_type_mapping() {
    let started = Command::new("timeout").args(["60", "docker", "run", "--rm", "-d", "--user", "postgres", "--entrypoint", "sh", "postgres:18", "-c", "initdb -D /var/lib/postgresql/e2data -A trust >/dev/null && exec postgres -D /var/lib/postgresql/e2data -c log_destination=stderr"]).output().expect("start PostgreSQL");
    assert!(started.status.success(), "{}", String::from_utf8_lossy(&started.stderr));
    let postgres = Postgres(
        String::from_utf8(started.stdout).expect("container identifier").trim().to_owned(),
    );
    let mut logs = Command::new("timeout")
        .args(["30", "docker", "logs", "--follow", &postgres.0])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("follow readiness");
    let reader = BufReader::new(logs.stderr.take().expect("log stream"));
    let ready = reader.lines().any(|line| {
        line.is_ok_and(|line| line.contains("database system is ready to accept connections"))
    });
    let _ = logs.kill();
    let _ = logs.wait();
    assert!(ready, "PostgreSQL readiness deadline");
    let mut failures = Vec::new();
    let signed_numeric = DataType::Custom(
        ObjectName(vec![
            ObjectNamePart::Identifier(Ident::new("pg_catalog")),
            ObjectNamePart::Identifier(Ident::new("_numeric")),
        ]),
        vec![TypeModifier::Number("8".into(), false), TypeModifier::Number("-2".into(), false)],
    );
    let parsed_cases = SPELLINGS.iter().map(|&spelling| {
        (
            spelling,
            Parser::new(&PostgreSqlDialect {})
                .try_with_sql(spelling)
                .and_then(|mut parser| parser.parse_data_type()),
        )
    });
    for (spelling, parsed) in
        parsed_cases.chain([("pg_catalog._numeric(8,-2)", Ok(signed_numeric))])
    {
        let result = postgres.query(&format!("DROP TABLE IF EXISTS mapping; CREATE TABLE mapping (value {spelling}); SELECT atttypid::text || '|' || atttypmod::text || '|' || format_type(atttypid, atttypmod) FROM pg_attribute WHERE attrelid = 'mapping'::regclass AND attname = 'value';")).expect("query type identity");
        let mapped = parsed.as_ref().ok().and_then(builtin_type);
        if result.status.success() {
            let expected =
                mapped.map(|mapped| format!("{}|{}|{}", mapped.oid(), mapped.typmod(), mapped));
            let output = String::from_utf8_lossy(&result.stdout);
            if expected.as_deref() != output.lines().last() {
                failures.push(format!(
                    "{spelling}, parsed {parsed:?}, mapped {expected:?}, PostgreSQL {output}"
                ));
            }
        } else if mapped.is_some() {
            failures.push(format!(
                "PostgreSQL rejects {spelling}, mapped {mapped:?}, {}",
                String::from_utf8_lossy(&result.stderr)
            ));
        }
    }
    catalog_type_parity(&postgres);
    variant_parity(&postgres);
    let removed = Command::new("docker")
        .args(["rm", "-f", "-v", &postgres.0])
        .output()
        .expect("remove PostgreSQL");
    assert!(removed.status.success(), "{}", String::from_utf8_lossy(&removed.stderr));
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn fixed_catalog_names_resolve_without_modifiers() {
    use sqlparser_expr_eval::sql_values::postgres::BuiltinType;
    for builtin in BuiltinType::ALL {
        for spelling in [
            format!("\"{}\"", builtin.catalog_name()),
            format!("pg_catalog.\"{}\"", builtin.catalog_name()),
        ] {
            let parsed = Parser::new(&PostgreSqlDialect {})
                .try_with_sql(&spelling)
                .expect("tokenize type")
                .parse_data_type()
                .expect("parse type");
            assert_eq!(builtin_type(&parsed), Some(*builtin), "{spelling}");
        }
    }
}

fn catalog_type_parity(postgres: &Postgres) {
    use sqlparser_expr_eval::sql_values::postgres::BuiltinType;
    let queries = BuiltinType::ALL.iter().map(|builtin| {
        let spelling = builtin.to_string();
        format!("SELECT '{spelling}'::regtype::oid::text || '|' || format_type('{spelling}'::regtype, -1)")
    }).collect::<Vec<_>>().join(" UNION ALL ");
    let result = postgres.query(&queries).expect("resolve catalog types");
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let output = String::from_utf8(result.stdout).expect("catalog type names");
    assert_eq!(output.lines().count(), BuiltinType::ALL.len());
    for (builtin, row) in BuiltinType::ALL.iter().zip(output.lines()) {
        let spelling = builtin.to_string();
        let parsed = Parser::new(&PostgreSqlDialect {})
            .try_with_sql(&spelling)
            .expect("tokenize type")
            .parse_data_type()
            .expect("parse type");
        assert_eq!(builtin_type(&parsed), Some(*builtin), "{spelling}, {parsed:?}");
        assert_eq!(row, format!("{}|{spelling}", builtin.oid()));
    }
    let result = postgres.query("CREATE FUNCTION mapping_trigger() RETURNS trigger LANGUAGE plpgsql AS 'BEGIN RETURN NEW; END';").expect("declare trigger return");
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
}

#[test]
fn trigger_type_has_fixed_identity() {
    assert_eq!(
        builtin_type(&DataType::Trigger),
        Some(sqlparser_expr_eval::sql_values::postgres::BuiltinType::Trigger)
    );
}

#[test]
fn modifiers_and_scalar_categories_share_builtin_resolution() {
    use sqlparser_expr_eval::{Context, Type, sql_values::postgres::BuiltinType};
    let context = Builtins;
    for (spelling, oid, typmod, output) in [
        ("char", 1042, 5, "character(1)"),
        ("pg_catalog.varchar(8)", 1043, 12, "character varying(8)"),
        ("decimal(8,-2)", 1700, 526_338, "numeric(8,-2)"),
        ("float(24)", 700, -1, "real"),
        ("float(25)", 701, -1, "double precision"),
        ("timestamp(3) with time zone[]", 1185, 3, "timestamp(3) with time zone[]"),
        ("int[3][4]", 1007, -1, "integer[]"),
    ] {
        let parsed = Parser::new(&PostgreSqlDialect {})
            .try_with_sql(spelling)
            .expect("tokenize type")
            .parse_data_type()
            .expect("parse type");
        let builtin = builtin_type(&parsed).expect("built-in");
        assert_eq!(
            (builtin.oid(), builtin.typmod(), builtin.to_string()),
            (oid, typmod, output.into())
        );
        assert_eq!(context.data_type(&parsed), Some(Type::Builtin(builtin)));
        assert_eq!(
            context.data_type(&parsed).unwrap().scalar(&context),
            Type::Builtin(builtin).scalar(&context)
        );
    }
    for spelling in [
        "varchar(0)",
        "numeric(1001)",
        "float(54)",
        "bit(0)",
        "int(3)",
        "_int4[]",
        "public.int4",
        "missing_type",
    ] {
        let parsed = Parser::new(&PostgreSqlDialect {})
            .try_with_sql(spelling)
            .expect("tokenize type")
            .parse_data_type()
            .expect("parse type");
        assert_eq!(builtin_type(&parsed), None, "{spelling}");
    }
    assert_eq!(
        builtin_type(&DataType::Interval {
            fields: Some(sqlparser::ast::IntervalFields::Day),
            precision: Some(3),
        }),
        None
    );
    assert_eq!(
        Type::Builtin(BuiltinType::IntegerArray).element(&context),
        Some(Type::Builtin(BuiltinType::Integer))
    );
}

const SPELLINGS: &[&str] = &[
    "boolean",
    "bool",
    "int",
    "integer",
    "int2",
    "int4",
    "int8",
    "smallint",
    "bigint",
    "real",
    "float4",
    "float8",
    "float",
    "float(1)",
    "float(24)",
    "float(25)",
    "float(53)",
    "double precision",
    "numeric",
    "decimal(12,3)",
    "numeric(2,-3)",
    "numeric(2,4)",
    "numeric(1000,1000)",
    "char",
    "character(4)",
    "varchar",
    "varchar(8)",
    "character varying(3)",
    "bpchar",
    "\"char\"",
    "name",
    "text",
    "bit",
    "bit(4)",
    "bit varying",
    "bit varying(8)",
    "varbit(3)",
    "date",
    "time",
    "time(3) with time zone",
    "timestamp(3) with time zone",
    "timestamp(9)",
    "timetz(4)",
    "timestamptz",
    "interval",
    "interval(4)",
    "interval year",
    "interval year to month",
    "interval day to second(3)",
    "interval hour to minute",
    "uuid",
    "json",
    "jsonb",
    "bytea",
    "inet",
    "cidr",
    "macaddr",
    "point",
    "regclass",
    "tsvector",
    "tsquery",
    "int4range",
    "pg_catalog.int4",
    "pg_catalog.varchar(4)",
    "pg_catalog.numeric(8,2)",
    "pg_catalog.\"char\"",
    "\"pg_catalog\".int4",
    "int[]",
    "int ARRAY",
    "int[3][4]",
    "varchar(4)[]",
    "numeric(8,2)[]",
    "timestamp(3) with time zone[]",
    "interval day[]",
    "\"char\"[]",
    "_int4",
    "pg_catalog._varchar(4)",
    "national character",
    "national char varying(4)",
    "nchar(3)",
    "nchar varying(2)",
    "interval month",
    "interval day",
    "interval hour",
    "interval minute",
    "interval second(2)",
    "interval day to hour",
    "interval day to minute",
    "interval hour to second(4)",
    "interval minute to second(5)",
    "pg_catalog.interval(32767)",
    "pg_catalog.interval(32767,3)",
    "pg_catalog.interval(4)",
    "pg_catalog.interval(60,3)",
    "pg_catalog.interval(8,3)",
    "pg_catalog.interval(1)",
    "pg_catalog._interval(32767,3)",
    "pg_catalog._numeric(8,2)",
    "pg_catalog._bit(3)",
    "pg_catalog._varbit(3)",
    "pg_catalog._bpchar(3)",
    "pg_catalog._time(3)",
    "pg_catalog._timetz(3)",
    "pg_catalog._timestamp(3)",
    "pg_catalog._timestamptz(3)",
    "_int4[]",
    "int[][][][][][][]",
    "int[0]",
    "int[2147483648]",
    "\"bit\"",
    "pg_catalog.char(2)",
    "\"varchar\"(3)",
    "varchar(MAX)",
    "time(2147483647)",
    "time(2147483648)",
    "numeric(1,-1000)",
    "numeric(1,-1001)",
    "bit(83886081)",
    "pg_catalog.int4(2)",
    "pg_catalog.varchar(-1)",
    "pg_catalog.numeric(1,2,3)",
    "varchar(0)",
    "varchar(10485761)",
    "numeric(0)",
    "numeric(1001)",
    "numeric(2,1001)",
    "float(0)",
    "float(54)",
    "bit(0)",
    "int(3)",
    "text(2)",
    "pg_catalog.integer",
    "\"INT4\"",
    "missing_type",
    "public.int4",
];

#[expect(
    clippy::too_many_lines,
    reason = "One case for every data type variant except table returns."
)]
fn data_type_variants() -> Vec<DataType> {
    use sqlparser::ast::{
        ArrayElemTypeDef, ExactNumberInfo, GeometricTypeKind, MapBracketKind, StructBracketKind,
        TimezoneInfo,
    };
    vec![
        DataType::Character(None),
        DataType::Char(None),
        DataType::CharacterVarying(None),
        DataType::CharVarying(None),
        DataType::Varchar(None),
        DataType::Nvarchar(None),
        DataType::NationalCharacter(None),
        DataType::NationalCharacterVarying(None),
        DataType::NationalChar(None),
        DataType::NationalCharVarying(None),
        DataType::Nchar(None),
        DataType::NcharVarying(None),
        DataType::Uuid,
        DataType::CharacterLargeObject(None),
        DataType::CharLargeObject(None),
        DataType::Clob(None),
        DataType::Binary(None),
        DataType::Varbinary(None),
        DataType::Blob(None),
        DataType::TinyBlob,
        DataType::MediumBlob,
        DataType::LongBlob,
        DataType::Bytes(None),
        DataType::Numeric(ExactNumberInfo::None),
        DataType::Decimal(ExactNumberInfo::None),
        DataType::DecimalUnsigned(ExactNumberInfo::None),
        DataType::BigNumeric(ExactNumberInfo::None),
        DataType::BigDecimal(ExactNumberInfo::None),
        DataType::Dec(ExactNumberInfo::None),
        DataType::DecUnsigned(ExactNumberInfo::None),
        DataType::Float(ExactNumberInfo::None),
        DataType::FloatUnsigned(ExactNumberInfo::None),
        DataType::TinyInt(None),
        DataType::TinyIntUnsigned(None),
        DataType::UTinyInt,
        DataType::Int2(None),
        DataType::Int2Unsigned(None),
        DataType::SmallInt(None),
        DataType::SmallIntUnsigned(None),
        DataType::USmallInt,
        DataType::MediumInt(None),
        DataType::MediumIntUnsigned(None),
        DataType::Int(None),
        DataType::Int4(None),
        DataType::Int8(None),
        DataType::Int16,
        DataType::Int32,
        DataType::Int64,
        DataType::Int128,
        DataType::Int256,
        DataType::Integer(None),
        DataType::IntUnsigned(None),
        DataType::Int4Unsigned(None),
        DataType::IntegerUnsigned(None),
        DataType::HugeInt,
        DataType::UHugeInt,
        DataType::UInt8,
        DataType::UInt16,
        DataType::UInt32,
        DataType::UInt64,
        DataType::UInt128,
        DataType::UInt256,
        DataType::BigInt(None),
        DataType::BigIntUnsigned(None),
        DataType::UBigInt,
        DataType::Int8Unsigned(None),
        DataType::Signed,
        DataType::SignedInteger,
        DataType::Unsigned,
        DataType::UnsignedInteger,
        DataType::Float4,
        DataType::Float32,
        DataType::Float64,
        DataType::Real,
        DataType::RealUnsigned,
        DataType::Float8,
        DataType::Double(ExactNumberInfo::None),
        DataType::DoubleUnsigned(ExactNumberInfo::None),
        DataType::DoublePrecision,
        DataType::DoublePrecisionUnsigned,
        DataType::Zerofill(Box::new(DataType::Text)),
        DataType::Bool,
        DataType::Boolean,
        DataType::Date,
        DataType::Date32,
        DataType::Time(None, TimezoneInfo::None),
        DataType::Datetime(None),
        DataType::Datetime64(0, None),
        DataType::Timestamp(None, TimezoneInfo::None),
        DataType::TimestampNtz(None),
        DataType::Interval { fields: None, precision: None },
        DataType::JSON,
        DataType::JSONB,
        DataType::Regclass,
        DataType::Text,
        DataType::TinyText,
        DataType::MediumText,
        DataType::LongText,
        DataType::String(None),
        DataType::Collate(
            Box::new(DataType::Text),
            ObjectName(vec![ObjectNamePart::Identifier(Ident::new("C"))]),
        ),
        DataType::FixedString(1),
        DataType::Bytea,
        DataType::Bit(None),
        DataType::BitVarying(None),
        DataType::VarBit(None),
        DataType::Custom(ObjectName(vec![ObjectNamePart::Identifier(Ident::new("void"))]), vec![]),
        DataType::Array(ArrayElemTypeDef::SquareBracket(Box::new(DataType::Text), None)),
        DataType::Map(
            Box::new(DataType::Text),
            Box::new(DataType::Text),
            MapBracketKind::Parentheses,
        ),
        DataType::Tuple(vec![]),
        DataType::Nested(vec![]),
        DataType::Object(vec![]),
        DataType::Enum(vec![], None),
        DataType::Set(vec![]),
        DataType::Struct(vec![], StructBracketKind::Parentheses),
        DataType::Union(vec![]),
        DataType::Nullable(Box::new(DataType::Text)),
        DataType::LowCardinality(Box::new(DataType::Text)),
        DataType::Unspecified,
        DataType::Trigger,
        DataType::AnyType,
        DataType::GeometricType(GeometricTypeKind::Point),
        DataType::TsVector,
        DataType::TsQuery,
    ]
}

fn variant_parity(postgres: &Postgres) {
    for data_type in data_type_variants() {
        let spelling = data_type.to_string();
        let result = postgres
            .query(&format!("SELECT '{}'::regtype::oid", spelling.replace('\'', "''")))
            .expect("resolve type variant");
        let mapped = builtin_type(&data_type).map(|builtin| builtin.oid().to_string());
        if result.status.success() {
            assert_eq!(
                mapped.as_deref(),
                String::from_utf8_lossy(&result.stdout).lines().last(),
                "{data_type:?}"
            );
        } else {
            assert_eq!(mapped, None, "{data_type:?}, {}", String::from_utf8_lossy(&result.stderr));
        }
    }
}
