//! The calls PostgreSQL's grammar reads the special-syntax expressions as.

use alloc::{
    string::{String, ToString},
    vec::Vec,
};

use sqlparser::ast::{
    CastKind, CeilFloorKind, DataType, DateTimeField, Expr, ExtractSyntax, Function, FunctionArg,
    FunctionArgExpr, FunctionArgumentList, FunctionArguments, Ident, ObjectName, ObjectNamePart,
    TrimWhereField, Value,
};

/// The call of `name` over `arguments`, each part of `name` one segment of
/// the name, with unnamed arguments and no window.
fn call(name: &[&str], arguments: Vec<Expr>) -> Function {
    let name =
        ObjectName(name.iter().map(|part| ObjectNamePart::Identifier(Ident::new(*part))).collect());
    let args = arguments
        .into_iter()
        .map(|argument| FunctionArg::Unnamed(FunctionArgExpr::Expr(argument)))
        .collect();
    Function {
        name,
        uses_odbc_syntax: false,
        parameters: FunctionArguments::None,
        args: FunctionArguments::List(FunctionArgumentList {
            duplicate_treatment: None,
            args,
            clauses: Vec::new(),
        }),
        filter: None,
        keep: None,
        null_treatment: None,
        over: None,
        within_group: Vec::new(),
    }
}

/// The text `EXTRACT` passes as the field of `pg_catalog.extract`, lowercase
/// for an unquoted field and as written for a quoted one, `None` for a field
/// with a payload or no date-time field.
fn extract_field(field: &DateTimeField) -> Option<String> {
    match field {
        DateTimeField::Custom(ident) => {
            Some(if ident.quote_style.is_none() {
                ident.value.to_lowercase()
            } else {
                ident.value.clone()
            })
        }
        DateTimeField::Week(Some(_)) | DateTimeField::NoDateTime => None,
        _ => Some(field.to_string().to_lowercase()),
    }
}

/// The call `name` over `expression` and its scale, `None` for a `TO`
/// datetime field.
fn ceil_floor(name: &str, expression: &Expr, field: &CeilFloorKind) -> Option<Function> {
    let arguments = match field {
        CeilFloorKind::DateTimeField(DateTimeField::NoDateTime) => vec![expression.clone()],
        CeilFloorKind::Scale(scale) => vec![expression.clone(), Expr::Value(scale.clone())],
        CeilFloorKind::DateTimeField(_) => return None,
    };
    Some(call(&[name], arguments))
}

/// The call PostgreSQL's grammar reads `expression` as, `None` when the
/// expression is no special syntax.
pub(super) fn syntax_call(expression: &Expr) -> Option<Function> {
    match expression {
        Expr::Extract { field, syntax: ExtractSyntax::From, expr } => {
            Some(call(
                &["pg_catalog", "extract"],
                vec![
                    Expr::Value(Value::SingleQuotedString(extract_field(field)?).with_empty_span()),
                    (**expr).clone(),
                ],
            ))
        }
        Expr::Substring { expr, substring_from, substring_for, special, shorthand } => {
            let name: &[&str] = if *shorthand {
                &["substr"]
            } else if *special {
                &["substring"]
            } else {
                &["pg_catalog", "substring"]
            };
            match (substring_from, substring_for) {
                (Some(from), Some(count)) => {
                    Some(call(name, vec![(**expr).clone(), (**from).clone(), (**count).clone()]))
                }
                (Some(from), None) => Some(call(name, vec![(**expr).clone(), (**from).clone()])),
                (None, Some(count)) => {
                    Some(call(
                        name,
                        vec![
                            (**expr).clone(),
                            Expr::Value(Value::Number("1".into(), false).with_empty_span()),
                            Expr::Cast {
                                kind: CastKind::Cast,
                                expr: count.clone(),
                                data_type: DataType::Int4(None),
                                format: None,
                            },
                        ],
                    ))
                }
                (None, None) => None,
            }
        }
        Expr::Position { expr, r#in } => {
            Some(call(&["pg_catalog", "position"], vec![(**r#in).clone(), (**expr).clone()]))
        }
        Expr::Trim { trim_where, trim_what, expr, trim_characters } => {
            if trim_what.is_some() && trim_characters.is_some() {
                return None;
            }
            let name = match trim_where {
                Some(TrimWhereField::Leading) => "ltrim",
                Some(TrimWhereField::Trailing) => "rtrim",
                _ => "btrim",
            };
            let mut arguments = vec![(**expr).clone()];
            if let Some(trim_what) = trim_what {
                arguments.push((**trim_what).clone());
            }
            if let Some(trim_characters) = trim_characters {
                arguments.extend(trim_characters.iter().cloned());
            }
            Some(call(&["pg_catalog", name], arguments))
        }
        Expr::Ceil { expr, field } => ceil_floor("ceil", expr, field),
        Expr::Floor { expr, field } => ceil_floor("floor", expr, field),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::syntax_call;
    use crate::test_context::parse;

    /// Every special syntax reads as the call PostgreSQL's grammar builds
    /// for it.
    #[test]
    fn special_syntax_reads_as_the_call_postgresql_builds() {
        for (sql, expected) in [
            ("EXTRACT(YEAR FROM d)", Some("pg_catalog.extract('year', d)")),
            ("EXTRACT(Q FROM d)", Some("pg_catalog.extract('q', d)")),
            ("EXTRACT('YEAR' FROM d)", Some("pg_catalog.extract('YEAR', d)")),
            ("SUBSTRING(s FROM 2)", Some("pg_catalog.substring(s, 2)")),
            ("SUBSTRING(s FROM 2 FOR 3)", Some("pg_catalog.substring(s, 2, 3)")),
            ("SUBSTRING(s FOR 3)", Some("pg_catalog.substring(s, 1, CAST(3 AS INT4))")),
            ("SUBSTRING(s, 2, 3)", Some("substring(s, 2, 3)")),
            ("POSITION(s IN t)", Some("pg_catalog.position(t, s)")),
            ("TRIM(s)", Some("pg_catalog.btrim(s)")),
            ("TRIM(BOTH FROM s)", Some("pg_catalog.btrim(s)")),
            ("TRIM(BOTH 'x' FROM s)", Some("pg_catalog.btrim(s, 'x')")),
            ("TRIM('x' FROM s)", Some("pg_catalog.btrim(s, 'x')")),
            ("TRIM(LEADING 'x' FROM s)", Some("pg_catalog.ltrim(s, 'x')")),
            ("TRIM(TRAILING 'x' FROM s)", Some("pg_catalog.rtrim(s, 'x')")),
            ("TRIM(s, 'x')", Some("pg_catalog.btrim(s, 'x')")),
            ("SUBSTR(s, 2, 3)", Some("substr(s, 2, 3)")),
            ("SUBSTR(s FROM 2)", Some("substr(s, 2)")),
            ("CEIL(x)", Some("ceil(x)")),
            ("FLOOR(x)", Some("floor(x)")),
            ("CEIL(x, 2)", Some("ceil(x, 2)")),
            ("FLOOR(x, 2)", Some("floor(x, 2)")),
            ("CEIL(x TO DAY)", None),
            ("x + 1", None),
        ] {
            assert_eq!(
                syntax_call(&parse(sql)).map(|function| function.to_string()).as_deref(),
                expected,
                "{sql}",
            );
        }
    }
}
