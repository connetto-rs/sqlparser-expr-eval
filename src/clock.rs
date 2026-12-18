//! Clock syntax and date text readings.

use core::ops::ControlFlow;

use sqlparser::ast::{
    BinaryOperator, DataType, Expr, Function, FunctionArg, FunctionArgExpr, FunctionArguments,
    Value, Visitor,
};
use sqlparser_walk::walk;

use crate::{ContextFreeDialect, syntax::argument_expression};

/// The precision at which an expression reads the current time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClockReading {
    /// A time that moves within a day.
    Moving,
    /// A date or the midnight starting a day or coarser period.
    Day,
    /// No recognized clock, including SQLite formats omitting seconds.
    Unread,
}

/// The date text a call produces.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DateTimeText {
    /// A date without a time.
    Date,
    /// A date and time.
    DateTime,
    /// A date and the midnight starting a day or coarser period.
    StartOfPeriod,
}

/// Whether a truncation unit is a day or coarser.
#[must_use]
pub fn is_coarse_unit(unit: &Expr) -> bool {
    text_literal(unit).is_some_and(|unit| {
        ["day", "week", "month", "quarter", "year", "decade", "century", "millennium"]
            .iter()
            .any(|coarse| unit.eq_ignore_ascii_case(coarse))
    })
}

/// Whether an expression contains neither a column nor a function call.
fn is_constant(expression: &Expr) -> bool {
    struct Found;
    impl Visitor for Found {
        type Break = ();
        fn pre_visit_expr(&mut self, expression: &Expr) -> ControlFlow<()> {
            if matches!(
                expression,
                Expr::Identifier(_) | Expr::CompoundIdentifier(_) | Expr::Function(_)
            ) {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        }
    }
    walk(expression, &mut Found).is_continue()
}

/// Reads clock-preserving expression wrappers.
pub(crate) fn reading<D: ContextFreeDialect + ?Sized>(
    dialect: &D,
    expression: &Expr,
) -> ClockReading {
    match expression {
        Expr::Nested(inner) => dialect.clock_reading(inner),
        Expr::Cast { expr, data_type, .. } => {
            match (dialect.clock_reading(expr), data_type) {
                (ClockReading::Moving, DataType::Date) => ClockReading::Day,
                (reading, _) => reading,
            }
        }
        Expr::AtTimeZone { timestamp, .. } => dialect.clock_reading(timestamp),
        Expr::BinaryOp { left, op: BinaryOperator::Plus | BinaryOperator::Minus, right }
            if is_constant(right) =>
        {
            dialect.clock_reading(left)
        }
        Expr::BinaryOp { left, op: BinaryOperator::Plus, right } if is_constant(left) => {
            dialect.clock_reading(right)
        }
        Expr::Function(call) => dialect.clock_call(call),
        _ => ClockReading::Unread,
    }
}

/// Finds a direct clock beneath a bound's casts and constant tolerance.
pub(crate) fn bound<'expression, D: ContextFreeDialect + ?Sized>(
    dialect: &D,
    expression: &'expression Expr,
) -> Option<&'expression Expr> {
    match expression {
        Expr::Nested(inner) | Expr::Cast { expr: inner, .. } => dialect.bound_clock(inner),
        Expr::BinaryOp { left, op: BinaryOperator::Plus | BinaryOperator::Minus, right }
            if is_constant(right) =>
        {
            dialect.bound_clock(left)
        }
        _ => dialect.is_clock(expression).then_some(expression),
    }
}

/// Borrows the unqualified name of a call.
pub(crate) fn name(call: &Function) -> Option<&str> {
    call.name.0.last()?.as_ident().map(|ident| ident.value.as_str())
}

/// Borrows positional expression arguments without argument clauses.
pub(crate) fn arguments(call: &Function) -> Option<&[FunctionArg]> {
    let FunctionArguments::List(list) = &call.args else { return None };
    (list.duplicate_treatment.is_none()
        && list.clauses.is_empty()
        && list
            .args
            .iter()
            .all(|argument| matches!(argument, FunctionArg::Unnamed(FunctionArgExpr::Expr(_)))))
    .then_some(list.args.as_slice())
}

/// Reads literal text through parentheses and casts.
pub(crate) fn text_literal(mut expression: &Expr) -> Option<&str> {
    let value = loop {
        match expression {
            Expr::Nested(inner) | Expr::Cast { expr: inner, .. } => expression = inner,
            Expr::Value(value) => break &value.value,
            Expr::TypedString(typed) => break &typed.value.value,
            _ => return None,
        }
    };
    match value {
        Value::SingleQuotedString(text)
        | Value::EscapedStringLiteral(text)
        | Value::UnicodeStringLiteral(text) => Some(text),
        Value::NationalStringLiteral(text) => Some(text.trim_end_matches(' ')),
        Value::DollarQuotedString(quoted) => Some(&quoted.value),
        _ => None,
    }
}

/// Reads a SQLite clock call's precision.
pub(crate) fn sqlite_reading(call: &Function) -> ClockReading {
    let Some(name) = name(call) else { return ClockReading::Unread };
    if name.eq_ignore_ascii_case("current_date") {
        return ClockReading::Day;
    }
    if ["current_timestamp", "current_time"].iter().any(|known| name.eq_ignore_ascii_case(known)) {
        return ClockReading::Moving;
    }
    if !["strftime", "date", "datetime", "time", "julianday", "unixepoch"]
        .iter()
        .any(|known| name.eq_ignore_ascii_case(known))
    {
        return ClockReading::Unread;
    }
    let values = sqlite_values(call);
    if !values.first().is_none_or(|value| {
        argument_expression(value)
            .and_then(text_literal)
            .is_some_and(|text| text.eq_ignore_ascii_case("now"))
    }) {
        return ClockReading::Unread;
    }
    if starts_a_period(values) || sqlite_text(call) == Some(DateTimeText::Date) {
        return ClockReading::Day;
    }
    if name.eq_ignore_ascii_case("strftime")
        && !sqlite_format(call).is_some_and(|format| writes_field(format, "fJsST"))
    {
        return ClockReading::Unread;
    }
    ClockReading::Moving
}

/// Reads the date text a SQLite call produces.
pub(crate) fn sqlite_text(call: &Function) -> Option<DateTimeText> {
    let name = name(call)?;
    if ["current_date", "date"].iter().any(|known| name.eq_ignore_ascii_case(known)) {
        return Some(DateTimeText::Date);
    }
    if name.eq_ignore_ascii_case("current_timestamp") {
        return Some(DateTimeText::DateTime);
    }
    let time = if name.eq_ignore_ascii_case("datetime") {
        true
    } else if name.eq_ignore_ascii_case("strftime") {
        writes_field(sqlite_format(call)?, "fHIJklMpPRsST")
    } else {
        return None;
    };
    Some(match (time, starts_a_period(sqlite_values(call))) {
        (false, _) => DateTimeText::Date,
        (true, true) => DateTimeText::StartOfPeriod,
        (true, false) => DateTimeText::DateTime,
    })
}

/// Borrows SQLite's time value and modifiers after any format argument.
pub(crate) fn sqlite_values(call: &Function) -> &[FunctionArg] {
    let skipped = usize::from(name(call).is_some_and(|name| name.eq_ignore_ascii_case("strftime")));
    arguments(call).and_then(|arguments| arguments.get(skipped..)).unwrap_or_default()
}

/// Reads a literal SQLite format.
fn sqlite_format(call: &Function) -> Option<&str> {
    arguments(call)?.first().and_then(argument_expression).and_then(text_literal)
}

/// Whether the final period reset keeps its midnight through subsequent
/// modifiers.
fn starts_a_period(values: &[FunctionArg]) -> bool {
    let modifiers = values.get(1..).unwrap_or_default();
    modifiers
        .iter()
        .rposition(|modifier| {
            argument_expression(modifier).and_then(text_literal).is_some_and(is_start_of)
        })
        .is_some_and(|start| keeps_midnight(&modifiers[start + 1..]))
}

/// Whether modifiers preserve midnight.
pub(crate) fn keeps_midnight(modifiers: &[FunctionArg]) -> bool {
    modifiers.iter().all(|modifier| {
        argument_expression(modifier)
            .and_then(text_literal)
            .is_some_and(|modifier| is_start_of(modifier) || shifts_whole_days(modifier))
    })
}

/// Whether a modifier resets the value to a period boundary.
fn is_start_of(modifier: &str) -> bool {
    ["start of day", "start of month", "start of year"]
        .iter()
        .any(|known| modifier.eq_ignore_ascii_case(known))
}

/// Whether a modifier shifts only whole calendar days.
fn shifts_whole_days(modifier: &str) -> bool {
    if modifier.get(..8).is_some_and(|prefix| prefix.eq_ignore_ascii_case("weekday ")) {
        return modifier[8..].trim().parse::<u8>().is_ok_and(|day| day < 7);
    }
    let Some((amount, unit)) = modifier.split_once(char::is_whitespace) else { return false };
    let amount = amount.strip_prefix(['+', '-']).unwrap_or(amount);
    !amount.is_empty()
        && amount.bytes().all(|byte| byte.is_ascii_digit())
        && ["day", "days", "month", "months", "year", "years"]
            .iter()
            .any(|known| unit.trim().eq_ignore_ascii_case(known))
}

/// Whether a format contains an unescaped field from the given set.
fn writes_field(format: &str, fields: &str) -> bool {
    let mut parts = format.split('%').skip(1);
    let mut written = false;
    while let Some(part) = parts.next() {
        match part.chars().next() {
            Some(letter) => written |= fields.contains(letter),
            None => {
                parts.next();
            }
        }
    }
    written
}
