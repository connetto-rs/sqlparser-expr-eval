//! PostgreSQL built-in type resolution.

use alloc::{boxed::Box, vec::Vec};

use sql_values::postgres::{
    BitLength, BuiltinType, CharLength, IntervalFields, IntervalTypmod, NumericTypmod,
    TimePrecision,
};
use sqlparser::ast::{
    ArrayElemTypeDef, CharacterLength, DataType, ExactNumberInfo, GeometricTypeKind, Ident,
    ObjectName, TimezoneInfo, TypeModifier,
};

/// Resolves PostgreSQL syntax to a fixed built-in identity, rejecting unknown
/// names and invalid modifiers.
///
/// ```
/// use sqlparser::{dialect::PostgreSqlDialect, parser::Parser};
/// use sqlparser_expr_eval::builtin_type;
///
/// let data_type = Parser::new(&PostgreSqlDialect {})
///     .try_with_sql("timestamp(3) with time zone[]")
///     .expect("valid tokens")
///     .parse_data_type()
///     .expect("a PostgreSQL type");
/// let builtin = builtin_type(&data_type).expect("a built-in type");
/// assert_eq!(builtin.oid(), 1185);
/// assert_eq!(builtin.typmod(), 3);
/// assert_eq!(builtin.to_string(), "timestamp(3) with time zone[]");
/// ```
#[must_use]
pub fn builtin_type(data_type: &DataType) -> Option<BuiltinType> {
    Some(match data_type {
        DataType::Boolean | DataType::Bool => BuiltinType::Boolean,
        DataType::Int2(None) | DataType::SmallInt(None) => BuiltinType::Smallint,
        DataType::Int(None) | DataType::Int4(None) | DataType::Integer(None) => {
            BuiltinType::Integer
        }
        DataType::Int8(None) | DataType::BigInt(None) => BuiltinType::Bigint,
        DataType::Real | DataType::Float4 => BuiltinType::Real,
        DataType::Float8 | DataType::DoublePrecision => BuiltinType::DoublePrecision,
        DataType::Float(precision) => {
            match precision {
                ExactNumberInfo::None | ExactNumberInfo::Precision(25..=53) => {
                    BuiltinType::DoublePrecision
                }
                ExactNumberInfo::Precision(1..=24) => BuiltinType::Real,
                _ => return None,
            }
        }
        DataType::Numeric(modifier) | DataType::Decimal(modifier) | DataType::Dec(modifier) => {
            BuiltinType::Numeric(match modifier {
                ExactNumberInfo::None => None,
                ExactNumberInfo::Precision(precision) => Some(numeric(*precision, 0)?),
                ExactNumberInfo::PrecisionAndScale(precision, scale) => {
                    Some(numeric(*precision, *scale)?)
                }
            })
        }
        DataType::Character(length)
        | DataType::Char(length)
        | DataType::NationalCharacter(length)
        | DataType::NationalChar(length)
        | DataType::Nchar(length) => {
            BuiltinType::Bpchar(character_length(length.as_ref(), Some(1))?)
        }
        DataType::CharacterVarying(length)
        | DataType::CharVarying(length)
        | DataType::Varchar(length)
        | DataType::NationalCharacterVarying(length)
        | DataType::NationalCharVarying(length)
        | DataType::NcharVarying(length) => {
            BuiltinType::Varchar(character_length(length.as_ref(), None)?)
        }
        DataType::Bit(length) => {
            BuiltinType::Bit(Some(BitLength::new(u32::try_from(length.unwrap_or(1)).ok()?)?))
        }
        DataType::BitVarying(length) | DataType::VarBit(length) => {
            BuiltinType::Varbit(match length {
                Some(length) => Some(BitLength::new(u32::try_from(*length).ok()?)?),
                None => None,
            })
        }
        DataType::Time(precision, timezone) => {
            let precision = time_precision(*precision)?;
            match timezone {
                TimezoneInfo::None | TimezoneInfo::WithoutTimeZone => BuiltinType::Time(precision),
                TimezoneInfo::WithTimeZone | TimezoneInfo::Tz => BuiltinType::TimeTz(precision),
            }
        }
        DataType::Timestamp(precision, timezone) => {
            let precision = time_precision(*precision)?;
            match timezone {
                TimezoneInfo::None | TimezoneInfo::WithoutTimeZone => {
                    BuiltinType::Timestamp(precision)
                }
                TimezoneInfo::WithTimeZone | TimezoneInfo::Tz => {
                    BuiltinType::TimestampTz(precision)
                }
            }
        }
        DataType::Interval { fields, precision } => {
            interval_type(fields.map(interval_fields), *precision)?
        }
        DataType::Date => BuiltinType::Date,
        DataType::Text => BuiltinType::Text,
        DataType::Bytea => BuiltinType::Bytea,
        DataType::Uuid => BuiltinType::Uuid,
        DataType::JSON => BuiltinType::Json,
        DataType::JSONB => BuiltinType::Jsonb,
        DataType::Regclass => BuiltinType::Regclass,
        DataType::TsVector => BuiltinType::Tsvector,
        DataType::TsQuery => BuiltinType::Tsquery,
        DataType::Trigger => BuiltinType::Trigger,
        DataType::GeometricType(kind) => {
            match kind {
                GeometricTypeKind::Point => BuiltinType::Point,
                GeometricTypeKind::Line => BuiltinType::Line,
                GeometricTypeKind::LineSegment => BuiltinType::Lseg,
                GeometricTypeKind::GeometricBox => BuiltinType::Box,
                GeometricTypeKind::GeometricPath => BuiltinType::Path,
                GeometricTypeKind::Polygon => BuiltinType::Polygon,
                GeometricTypeKind::Circle => BuiltinType::Circle,
            }
        }
        DataType::Custom(name, modifiers) => catalog_type(name, modifiers)?,
        DataType::Array(_) => array_data_type(data_type)?,
        _ => return None,
    })
}

/// The node of the spelling `format_type` prints for `builtin`, so every
/// spelling [`builtin_type`] resolves to one identity shares one node.
///
/// Arrays get one `[]` whatever their declared dimensions, and the inverse
/// holds except for an `interval` whose precision applies to fields without
/// `second`, a spelling PostgreSQL's grammar refuses.
///
/// ```
/// use sqlparser::{dialect::PostgreSqlDialect, parser::Parser};
/// use sqlparser_expr_eval::{builtin_data_type, builtin_type};
///
/// let parse = |sql: &str| {
///     Parser::new(&PostgreSqlDialect {})
///         .try_with_sql(sql)
///         .expect("valid tokens")
///         .parse_data_type()
///         .expect("a PostgreSQL type")
/// };
/// let written = builtin_type(&parse("INT[][]")).expect("a built-in type");
/// let stored = builtin_type(&parse("integer[]")).expect("a built-in type");
/// assert_eq!(builtin_data_type(written), builtin_data_type(stored));
/// assert_eq!(builtin_data_type(written).to_string(), "INTEGER[]");
///
/// let numeric = builtin_type(&parse("decimal(10,2)")).expect("a built-in type");
/// assert_eq!(builtin_data_type(numeric).to_string(), "NUMERIC(10,2)");
/// ```
#[must_use]
pub fn builtin_data_type(builtin: BuiltinType) -> DataType {
    let element = element_data_type(builtin);
    if builtin.catalog_name().starts_with('_') {
        DataType::Array(ArrayElemTypeDef::SquareBracket(Box::new(element), None))
    } else {
        element
    }
}

/// The node of `builtin`'s element type, or of `builtin` itself when it is no
/// array.
fn element_data_type(builtin: BuiltinType) -> DataType {
    use BuiltinType as B;
    let time_precision =
        |precision: Option<TimePrecision>| precision.map(|precision| u64::from(precision.get()));
    let character_length = |length: CharLength| {
        debug_assert!(length.get() <= 10_485_760, "character lengths are bounded by MaxAttrSize");
        CharacterLength::IntegerLength { length: length.get() as u64, unit: None }
    };
    match builtin {
        B::Boolean | B::BooleanArray => DataType::Boolean,
        B::Bytea | B::ByteaArray => DataType::Bytea,
        B::Smallint | B::SmallintArray => DataType::SmallInt(None),
        B::Integer | B::IntegerArray => DataType::Integer(None),
        B::Bigint | B::BigintArray => DataType::BigInt(None),
        B::Real | B::RealArray => DataType::Real,
        B::DoublePrecision | B::DoublePrecisionArray => DataType::DoublePrecision,
        B::Text | B::TextArray => DataType::Text,
        B::Json | B::JsonArray => DataType::JSON,
        B::Jsonb | B::JsonbArray => DataType::JSONB,
        B::Date | B::DateArray => DataType::Date,
        B::Uuid | B::UuidArray => DataType::Uuid,
        B::Regclass | B::RegclassArray => DataType::Regclass,
        B::Tsvector | B::TsvectorArray => DataType::TsVector,
        B::Tsquery | B::TsqueryArray => DataType::TsQuery,
        B::Trigger => DataType::Trigger,
        B::Numeric(modifier) | B::NumericArray(modifier) => {
            DataType::Numeric(modifier.map_or(ExactNumberInfo::None, |modifier| {
                ExactNumberInfo::PrecisionAndScale(
                    u64::from(modifier.precision()),
                    i64::from(modifier.scale()),
                )
            }))
        }
        B::Varchar(length) | B::VarcharArray(length) => {
            DataType::CharacterVarying(length.map(character_length))
        }
        B::Bpchar(Some(length)) | B::BpcharArray(Some(length)) => {
            DataType::Character(Some(character_length(length)))
        }
        B::Bit(Some(_)) | B::BitArray(Some(_)) => {
            DataType::Bit(u64::try_from(builtin.typmod()).ok())
        }
        B::Varbit(_) | B::VarbitArray(_) => {
            DataType::BitVarying(u64::try_from(builtin.typmod()).ok())
        }
        B::Time(precision) | B::TimeArray(precision) => {
            DataType::Time(time_precision(precision), TimezoneInfo::WithoutTimeZone)
        }
        B::TimeTz(precision) | B::TimeTzArray(precision) => {
            DataType::Time(time_precision(precision), TimezoneInfo::WithTimeZone)
        }
        B::Timestamp(precision) | B::TimestampArray(precision) => {
            DataType::Timestamp(time_precision(precision), TimezoneInfo::WithoutTimeZone)
        }
        B::TimestampTz(precision) | B::TimestampTzArray(precision) => {
            DataType::Timestamp(time_precision(precision), TimezoneInfo::WithTimeZone)
        }
        B::Interval(_) | B::IntervalArray(_) => {
            let typmod = builtin.typmod();
            let range = i64::from(typmod >> 16);
            DataType::Interval {
                fields: INTERVAL_RANGES
                    .iter()
                    .find_map(|&(mask, fields)| (mask == range).then_some(fields))
                    .flatten()
                    .map(parser_interval_fields),
                precision: u16::try_from(typmod & 0xffff)
                    .ok()
                    .filter(|&precision| precision != u16::MAX)
                    .map(u64::from),
            }
        }
        B::Bit(None) | B::BitArray(None) => catalog_data_type(Ident::with_quote('"', "bit")),
        _ => {
            let name = builtin.catalog_name();
            let name = name.strip_prefix('_').unwrap_or(name);
            catalog_data_type(if builtin.diagnostic_name().starts_with('"') {
                Ident::with_quote('"', name)
            } else {
                Ident::new(name)
            })
        }
    }
}

fn catalog_data_type(name: Ident) -> DataType {
    DataType::Custom(ObjectName::from(vec![name]), Vec::new())
}

fn array_data_type(mut data_type: &DataType) -> Option<BuiltinType> {
    while let DataType::Array(definition) = data_type {
        let (ArrayElemTypeDef::SquareBracket(element, length)
        | ArrayElemTypeDef::Qualified(element, length)) = definition
        else {
            return None;
        };
        if length.is_some_and(|length| i32::try_from(length).is_err()) {
            return None;
        }
        data_type = element;
    }
    array_type(builtin_type(data_type)?)
}

fn catalog_type(name: &ObjectName, modifiers: &[TypeModifier]) -> Option<BuiltinType> {
    let identifier = match name.0.as_slice() {
        [name] => name.as_ident()?,
        [schema, name] if identifier_matches(schema.as_ident()?, "pg_catalog") => {
            name.as_ident()?
        }
        _ => return None,
    };
    let builtin = BuiltinType::ALL
        .iter()
        .copied()
        .find(|builtin| identifier_matches(identifier, builtin.catalog_name()))?;
    let mut numbers = [0_i64; 2];
    if modifiers.len() > numbers.len() {
        return None;
    }
    for (number, modifier) in numbers.iter_mut().zip(modifiers) {
        *number = match modifier {
            TypeModifier::Number(number, false) => number.parse().ok()?,
            _ => return None,
        };
    }
    with_modifiers(builtin, &numbers[..modifiers.len()])
}

fn identifier_matches(identifier: &Ident, name: &str) -> bool {
    match identifier.quote_style {
        None => identifier.value.eq_ignore_ascii_case(name),
        Some('"') => identifier.value == name,
        _ => false,
    }
}

fn numeric(precision: u64, scale: i64) -> Option<NumericTypmod> {
    NumericTypmod::new(u16::try_from(precision).ok()?, i16::try_from(scale).ok()?)
}

#[expect(clippy::option_option, reason = "Distinguishes invalid modifiers from omitted modifiers.")]
fn character_length(
    length: Option<&CharacterLength>,
    default: Option<usize>,
) -> Option<Option<CharLength>> {
    let length = match length {
        Some(CharacterLength::IntegerLength { length, unit: None }) => {
            Some(usize::try_from(*length).ok()?)
        }
        None => default,
        _ => return None,
    };
    Some(match length {
        Some(length) => Some(CharLength::new(length)?),
        None => None,
    })
}

/// The precision written as `precision`, `None` beyond the `int4` range
/// PostgreSQL reads, and `u8::MAX` for anything above it, which every precision
/// constructor reduces to 6.
fn written_precision(precision: u64) -> Option<u8> {
    i32::try_from(precision).ok()?;
    Some(u8::try_from(precision).unwrap_or(u8::MAX))
}

#[expect(clippy::option_option, reason = "Distinguishes invalid modifiers from omitted modifiers.")]
fn time_precision(precision: Option<u64>) -> Option<Option<TimePrecision>> {
    Some(match precision {
        Some(precision) => Some(TimePrecision::new(written_precision(precision)?)),
        None => None,
    })
}

fn parser_interval_fields(fields: IntervalFields) -> sqlparser::ast::IntervalFields {
    use sqlparser::ast::IntervalFields as Fields;
    match fields {
        IntervalFields::Year => Fields::Year,
        IntervalFields::Month => Fields::Month,
        IntervalFields::Day => Fields::Day,
        IntervalFields::Hour => Fields::Hour,
        IntervalFields::Minute => Fields::Minute,
        IntervalFields::Second => Fields::Second,
        IntervalFields::YearToMonth => Fields::YearToMonth,
        IntervalFields::DayToHour => Fields::DayToHour,
        IntervalFields::DayToMinute => Fields::DayToMinute,
        IntervalFields::DayToSecond => Fields::DayToSecond,
        IntervalFields::HourToMinute => Fields::HourToMinute,
        IntervalFields::HourToSecond => Fields::HourToSecond,
        IntervalFields::MinuteToSecond => Fields::MinuteToSecond,
    }
}

fn interval_fields(fields: sqlparser::ast::IntervalFields) -> IntervalFields {
    use sqlparser::ast::IntervalFields as Fields;
    match fields {
        Fields::Year => IntervalFields::Year,
        Fields::Month => IntervalFields::Month,
        Fields::Day => IntervalFields::Day,
        Fields::Hour => IntervalFields::Hour,
        Fields::Minute => IntervalFields::Minute,
        Fields::Second => IntervalFields::Second,
        Fields::YearToMonth => IntervalFields::YearToMonth,
        Fields::DayToHour => IntervalFields::DayToHour,
        Fields::DayToMinute => IntervalFields::DayToMinute,
        Fields::DayToSecond => IntervalFields::DayToSecond,
        Fields::HourToMinute => IntervalFields::HourToMinute,
        Fields::HourToSecond => IntervalFields::HourToSecond,
        Fields::MinuteToSecond => IntervalFields::MinuteToSecond,
    }
}

fn with_modifiers(builtin: BuiltinType, modifiers: &[i64]) -> Option<BuiltinType> {
    if modifiers.is_empty() {
        return Some(builtin);
    }
    let modified = match (builtin, modifiers) {
        (BuiltinType::Numeric(_) | BuiltinType::NumericArray(_), [precision] | [precision, _]) => {
            BuiltinType::Numeric(Some(numeric(
                u64::try_from(*precision).ok()?,
                modifiers.get(1).copied().unwrap_or(0),
            )?))
        }
        (BuiltinType::Interval(_) | BuiltinType::IntervalArray(_), [range] | [range, _]) => {
            BuiltinType::Interval(interval_modifier(*range, modifiers.get(1).copied())?)
        }
        (BuiltinType::Varchar(_) | BuiltinType::VarcharArray(_), [length]) => {
            BuiltinType::Varchar(Some(CharLength::new(usize::try_from(*length).ok()?)?))
        }
        (BuiltinType::Bpchar(_) | BuiltinType::BpcharArray(_), [length]) => {
            BuiltinType::Bpchar(Some(CharLength::new(usize::try_from(*length).ok()?)?))
        }
        (BuiltinType::Bit(_) | BuiltinType::BitArray(_), [length]) => {
            BuiltinType::Bit(Some(BitLength::new(u32::try_from(*length).ok()?)?))
        }
        (BuiltinType::Varbit(_) | BuiltinType::VarbitArray(_), [length]) => {
            BuiltinType::Varbit(Some(BitLength::new(u32::try_from(*length).ok()?)?))
        }
        (BuiltinType::Time(_) | BuiltinType::TimeArray(_), [precision]) => {
            BuiltinType::Time(time_precision(Some(u64::try_from(*precision).ok()?))?)
        }
        (BuiltinType::TimeTz(_) | BuiltinType::TimeTzArray(_), [precision]) => {
            BuiltinType::TimeTz(time_precision(Some(u64::try_from(*precision).ok()?))?)
        }
        (BuiltinType::Timestamp(_) | BuiltinType::TimestampArray(_), [precision]) => {
            BuiltinType::Timestamp(time_precision(Some(u64::try_from(*precision).ok()?))?)
        }
        (BuiltinType::TimestampTz(_) | BuiltinType::TimestampTzArray(_), [precision]) => {
            BuiltinType::TimestampTz(time_precision(Some(u64::try_from(*precision).ok()?))?)
        }
        _ => return None,
    };
    if builtin.catalog_name().starts_with('_') { array_type(modified) } else { Some(modified) }
}

pub(crate) fn array_type(element: BuiltinType) -> Option<BuiltinType> {
    Some(match element {
        BuiltinType::Bpchar(modifier) => BuiltinType::BpcharArray(modifier),
        BuiltinType::Varchar(modifier) => BuiltinType::VarcharArray(modifier),
        BuiltinType::Numeric(modifier) => BuiltinType::NumericArray(modifier),
        BuiltinType::Bit(modifier) => BuiltinType::BitArray(modifier),
        BuiltinType::Varbit(modifier) => BuiltinType::VarbitArray(modifier),
        BuiltinType::Time(modifier) => BuiltinType::TimeArray(modifier),
        BuiltinType::TimeTz(modifier) => BuiltinType::TimeTzArray(modifier),
        BuiltinType::Timestamp(modifier) => BuiltinType::TimestampArray(modifier),
        BuiltinType::TimestampTz(modifier) => BuiltinType::TimestampTzArray(modifier),
        BuiltinType::Interval(modifier) => BuiltinType::IntervalArray(modifier),
        builtin => {
            *BuiltinType::ALL.iter().find(|array| {
                array.catalog_name().strip_prefix('_') == Some(builtin.catalog_name())
            })?
        }
    })
}

/// The `interval` type an `INTERVAL '…' <fields>` literal's qualifier gives
/// it, `None` for a qualifier PostgreSQL's grammar refuses.
///
/// ```
/// use sqlparser::{ast::Expr, dialect::PostgreSqlDialect, parser::Parser};
/// use sqlparser_expr_eval::interval_literal_type;
///
/// let literal = |sql: &str| {
///     let expression = Parser::new(&PostgreSqlDialect {})
///         .try_with_sql(sql)
///         .expect("valid tokens")
///         .parse_expr()
///         .expect("an expression");
///     let Expr::Interval(interval) = expression else { panic!("an interval literal") };
///     interval
/// };
/// let builtin = interval_literal_type(&literal("INTERVAL '1.5' DAY TO SECOND(2)"))
///     .expect("a valid qualifier");
/// assert_eq!(builtin.to_string(), "interval day to second(2)");
/// assert_eq!(interval_literal_type(&literal("INTERVAL '1' DAY(3)")), None);
/// ```
#[must_use]
pub fn interval_literal_type(interval: &sqlparser::ast::Interval) -> Option<BuiltinType> {
    use sqlparser::ast::DateTimeField;
    let fields = match (&interval.leading_field, &interval.last_field) {
        (None, None) => None,
        (Some(DateTimeField::Year), None) => Some(IntervalFields::Year),
        (Some(DateTimeField::Month), None) => Some(IntervalFields::Month),
        (Some(DateTimeField::Day), None) => Some(IntervalFields::Day),
        (Some(DateTimeField::Hour), None) => Some(IntervalFields::Hour),
        (Some(DateTimeField::Minute), None) => Some(IntervalFields::Minute),
        (Some(DateTimeField::Second), None) => Some(IntervalFields::Second),
        (Some(DateTimeField::Year), Some(DateTimeField::Month)) => {
            Some(IntervalFields::YearToMonth)
        }
        (Some(DateTimeField::Day), Some(DateTimeField::Hour)) => Some(IntervalFields::DayToHour),
        (Some(DateTimeField::Day), Some(DateTimeField::Minute)) => {
            Some(IntervalFields::DayToMinute)
        }
        (Some(DateTimeField::Day), Some(DateTimeField::Second)) => {
            Some(IntervalFields::DayToSecond)
        }
        (Some(DateTimeField::Hour), Some(DateTimeField::Minute)) => {
            Some(IntervalFields::HourToMinute)
        }
        (Some(DateTimeField::Hour), Some(DateTimeField::Second)) => {
            Some(IntervalFields::HourToSecond)
        }
        (Some(DateTimeField::Minute), Some(DateTimeField::Second)) => {
            Some(IntervalFields::MinuteToSecond)
        }
        _ => return None,
    };
    let precision = if interval.leading_field == Some(DateTimeField::Second) {
        if interval.fractional_seconds_precision.is_some() {
            return None;
        }
        interval.leading_precision
    } else {
        if interval.leading_precision.is_some() {
            return None;
        }
        interval.fractional_seconds_precision
    };
    interval_type(fields, precision)
}

fn interval_type(fields: Option<IntervalFields>, precision: Option<u64>) -> Option<BuiltinType> {
    if precision.is_some()
        && fields.is_some_and(|fields| {
            !matches!(
                fields,
                IntervalFields::Second
                    | IntervalFields::DayToSecond
                    | IntervalFields::HourToSecond
                    | IntervalFields::MinuteToSecond
            )
        })
    {
        return None;
    }
    let precision = match precision {
        Some(precision) => Some(written_precision(precision)?),
        None => None,
    };
    Some(BuiltinType::Interval(IntervalTypmod::new(fields, precision)?))
}

const INTERVAL_RANGES: [(i64, Option<IntervalFields>); 14] = [
    (32767, None),
    (4, Some(IntervalFields::Year)),
    (2, Some(IntervalFields::Month)),
    (8, Some(IntervalFields::Day)),
    (1024, Some(IntervalFields::Hour)),
    (2048, Some(IntervalFields::Minute)),
    (4096, Some(IntervalFields::Second)),
    (6, Some(IntervalFields::YearToMonth)),
    (1032, Some(IntervalFields::DayToHour)),
    (3080, Some(IntervalFields::DayToMinute)),
    (7176, Some(IntervalFields::DayToSecond)),
    (3072, Some(IntervalFields::HourToMinute)),
    (7168, Some(IntervalFields::HourToSecond)),
    (6144, Some(IntervalFields::MinuteToSecond)),
];

fn interval_modifier(range: i64, precision: Option<i64>) -> Option<IntervalTypmod> {
    let (_, fields) = *INTERVAL_RANGES.iter().find(|(mask, _)| *mask == range)?;
    let precision = match precision {
        Some(precision) => Some(written_precision(u64::try_from(precision).ok()?)?),
        None => None,
    };
    IntervalTypmod::new(fields, precision)
}

#[cfg(test)]
mod tests {
    use sqlparser::ast::{DateTimeField, Interval};

    /// Builds an interval literal with field qualifiers.
    fn literal(leading_field: DateTimeField, last_field: Option<DateTimeField>) -> Interval {
        Interval {
            value: Box::new(crate::test_context::parse("'1'")),
            leading_field: Some(leading_field),
            leading_precision: None,
            last_field,
            fractional_seconds_precision: None,
        }
    }

    #[test]
    fn interval_literal_qualifiers_preserve_their_field_masks() {
        for (leading, last, mask) in [
            (DateTimeField::Month, None, 2),
            (DateTimeField::Day, None, 8),
            (DateTimeField::Minute, None, 2048),
            (DateTimeField::Year, Some(DateTimeField::Month), 6),
            (DateTimeField::Day, Some(DateTimeField::Hour), 1032),
            (DateTimeField::Day, Some(DateTimeField::Second), 7176),
            (DateTimeField::Hour, Some(DateTimeField::Minute), 3072),
            (DateTimeField::Hour, Some(DateTimeField::Second), 7168),
        ] {
            let interval = literal(leading, last);
            let resolved = super::interval_literal_type(&interval).expect("valid qualifier");
            assert_eq!(resolved.typmod(), (mask << 16) | 65535);
        }
    }

    #[test]
    fn invalid_interval_literal_qualifiers_are_rejected() {
        let mut interval = literal(DateTimeField::Week(None), None);
        assert_eq!(super::interval_literal_type(&interval), None);
        interval.leading_field = Some(DateTimeField::Second);
        interval.fractional_seconds_precision = Some(3);
        assert_eq!(super::interval_literal_type(&interval), None);
        interval.fractional_seconds_precision = None;
        interval.leading_field = Some(DateTimeField::Day);
        interval.leading_precision = Some(3);
        assert_eq!(super::interval_literal_type(&interval), None);
    }
}
