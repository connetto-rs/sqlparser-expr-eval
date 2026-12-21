use sql_values::postgres::{BuiltinType, number_literal_type};
use sqlparser::ast::Value;

/// The PostgreSQL type of a literal without constructing its value.
///
/// ```
/// use sqlparser::ast::Value;
/// use sqlparser_expr_eval::{literal_type, sql_values::postgres::BuiltinType};
///
/// assert_eq!(literal_type(&Value::Number("2147483648".into(), false)), Some(BuiltinType::Bigint));
/// assert_eq!(literal_type(&Value::Null), Some(BuiltinType::Unknown));
/// assert_eq!(literal_type(&Value::HexStringLiteral("1F".into())), Some(BuiltinType::Bit(None)));
/// ```
#[must_use]
pub fn literal_type(value: &Value) -> Option<BuiltinType> {
    Some(match value {
        Value::Number(text, _) => {
            let (digits, negative) = unsigned_number(text, false);
            return number_literal_type(digits, negative);
        }
        Value::Boolean(_) => BuiltinType::Boolean,
        Value::SingleQuotedString(_)
        | Value::EscapedStringLiteral(_)
        | Value::UnicodeStringLiteral(_)
        | Value::DollarQuotedString(_)
        | Value::Null => BuiltinType::Unknown,
        Value::NationalStringLiteral(_) => BuiltinType::Bpchar(None),
        Value::HexStringLiteral(_) | Value::SingleQuotedByteStringLiteral(_) => {
            BuiltinType::Bit(None)
        }
        _ => return None,
    })
}

/// The digits of the numeric literal `text` and whether the number is negative,
/// a minus leading `text` negating `negated` once more.
pub(crate) fn unsigned_number(text: &str, negated: bool) -> (&str, bool) {
    text.strip_prefix('-').map_or((text, negated), |digits| (digits, !negated))
}
