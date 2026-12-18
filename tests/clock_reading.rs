//! Clock readings and SQLite date text.

use sqlparser::{
    ast::Expr,
    dialect::{Dialect, GenericDialect, PostgreSqlDialect, SQLiteDialect},
    parser::Parser,
};
use sqlparser_expr_eval::{ClockReading, ContextFreeDialect, DateTimeText};

/// Parses one expression.
fn expression(dialect: &dyn Dialect, text: &str) -> Expr {
    Parser::new(dialect).try_with_sql(text).expect("tokens").parse_expr().expect("expression")
}

#[test]
fn postgres_clock_readings() {
    use ClockReading::{Day, Moving, Unread};
    for (text, expected) in [
        ("now()", Moving),
        ("transaction_timestamp()", Moving),
        ("statement_timestamp()", Moving),
        ("clock_timestamp()", Moving),
        ("timeofday()", Moving),
        ("CURRENT_TIMESTAMP", Moving),
        ("CURRENT_TIMESTAMP(3)", Moving),
        ("CURRENT_TIME", Moving),
        ("LOCALTIME", Moving),
        ("LOCALTIMESTAMP", Moving),
        ("CURRENT_DATE", Day),
        ("((now()))", Moving),
        ("now()::date", Day),
        ("now()::timestamp(0)", Moving),
        ("now() AT TIME ZONE 'UTC'", Moving),
        ("now() - INTERVAL '1 day'", Moving),
        ("INTERVAL '1 hour' + now()", Moving),
        ("date_trunc('minute', now())", Moving),
        ("date_trunc('day', now())", Day),
        ("date_trunc('YEAR', now())", Day),
        ("pg_catalog.now()", Moving),
        ("\"pg_catalog\".\"now\"()", Moving),
        ("public.now()", Unread),
        ("\"NOW\"()", Unread),
        ("\"PG_CATALOG\".now()", Unread),
        ("\"current_timestamp\"()", Unread),
        ("public.date_trunc('day', now())", Unread),
        ("date_trunc('day', column_value)", Unread),
        ("now() + column_value", Unread),
        ("now() + length('x')", Unread),
        ("column_value + now()", Unread),
        ("1", Unread),
    ] {
        assert_eq!(
            PostgreSqlDialect {}.clock_reading(&expression(&PostgreSqlDialect {}, text)),
            expected,
            "{text}"
        );
    }
}

#[test]
fn national_literal_clock_unit() {
    let dialect = PostgreSqlDialect {};
    assert_eq!(
        dialect.clock_reading(&expression(&dialect, "date_trunc(N'day ', now())")),
        ClockReading::Day
    );
}

#[test]
fn sqlite_clock_readings() {
    use ClockReading::{Day, Moving, Unread};
    for (text, expected) in [
        ("CURRENT_TIMESTAMP", Moving),
        ("CURRENT_TIME", Moving),
        ("CURRENT_DATE", Day),
        ("datetime('now')", Moving),
        ("datetime()", Moving),
        ("datetime('now', '-1 day')", Moving),
        ("julianday('now')", Moving),
        ("unixepoch()", Moving),
        ("time('now')", Moving),
        ("strftime('%H:%M:%S', 'now')", Moving),
        ("strftime('%f', 'now')", Moving),
        ("strftime('%J', 'now')", Moving),
        ("strftime('%H:%M', 'now')", Unread),
        ("strftime('%Y-%m-%d', 'now')", Day),
        ("date('now')", Day),
        ("datetime('now', 'start of day')", Day),
        ("datetime('now', 'start of month', '+1 day')", Day),
        ("datetime('now', 'start of year', 'weekday 1')", Day),
        ("datetime('now', 'start of day', '+9 hours')", Moving),
        ("datetime('now', 'start of day', 'utc')", Moving),
        ("datetime('2026-01-01')", Unread),
        ("datetime(column_value)", Unread),
        ("lower('now')", Unread),
    ] {
        assert_eq!(
            SQLiteDialect {}.clock_reading(&expression(&SQLiteDialect {}, text)),
            expected,
            "{text}"
        );
    }
}

#[test]
fn sqlite_datetime_text() {
    use DateTimeText::{Date, DateTime, StartOfPeriod};
    for (text, expected) in [
        ("CURRENT_DATE", Some(Date)),
        ("CURRENT_TIMESTAMP", Some(DateTime)),
        ("date('now')", Some(Date)),
        ("datetime('now')", Some(DateTime)),
        ("datetime('now', 'start of day')", Some(StartOfPeriod)),
        ("datetime('now', 'start of month', '+1 month')", Some(StartOfPeriod)),
        ("datetime('now', 'start of day', '-2 years')", Some(StartOfPeriod)),
        ("datetime('now', 'start of day', '+1.5 days')", Some(DateTime)),
        ("datetime('now', 'start of day', 'utc')", Some(DateTime)),
        ("strftime('%Y-%m-%d %%H', 'now')", Some(Date)),
        ("strftime('%Y-%m-%d %H', 'now')", Some(DateTime)),
        ("strftime(format_value, 'now')", None),
        ("time('now')", None),
    ] {
        let Expr::Function(call) = expression(&SQLiteDialect {}, text) else { panic!("call") };
        assert_eq!(SQLiteDialect {}.datetime_text(&call), expected, "{text}");
    }
}

#[test]
fn clock_bounds_and_conservative_dialects() {
    for text in ["now()", "(now())::timestamp", "now() - INTERVAL '1 hour'"] {
        assert!(
            PostgreSqlDialect {}.bound_clock(&expression(&PostgreSqlDialect {}, text)).is_some()
        );
    }
    for text in ["1", "now() + column_value", "now() + length('x')"] {
        assert!(
            PostgreSqlDialect {}.bound_clock(&expression(&PostgreSqlDialect {}, text)).is_none()
        );
    }
    let value = expression(&GenericDialect, "now()");
    assert_eq!(GenericDialect.clock_reading(&value), ClockReading::Unread);
    assert!(!GenericDialect.is_clock(&value));
}

#[test]
fn sqlite_invalid_modifiers_do_not_prove_midnight() {
    for modifier in ["start of nonsense", " start of day ", "weekday 8", "weekday 255"] {
        let value = expression(&SQLiteDialect {}, &format!("datetime('2026-01-02', '{modifier}')"));
        let Expr::Function(call) = value else { panic!("call") };
        assert!(
            !SQLiteDialect {}.keeps_midnight(&SQLiteDialect {}.datetime_arguments(&call)[1..]),
            "{modifier}"
        );
    }
}

#[test]
fn clock_units_read_literal_spellings() {
    for text in [
        "date_trunc(('day')::text, now())",
        "date_trunc(TEXT 'day', now())",
        "date_trunc($unit$day$unit$, now())",
        "date_trunc(E'day', now())",
        "date_trunc(N'day', now())",
    ] {
        assert_eq!(
            PostgreSqlDialect {}.clock_reading(&expression(&PostgreSqlDialect {}, text)),
            ClockReading::Day,
            "{text}"
        );
    }
    assert!(!sqlparser_expr_eval::clock::is_coarse_unit(&expression(&PostgreSqlDialect {}, "1")));
    assert_eq!(
        PostgreSqlDialect {}
            .clock_reading(&expression(&PostgreSqlDialect {}, "database.pg_catalog.now()")),
        ClockReading::Moving
    );
    assert_eq!(
        PostgreSqlDialect {}.clock_reading(&expression(&PostgreSqlDialect {}, "date_trunc('day')")),
        ClockReading::Unread
    );
}

#[test]
fn clock_syntax_respects_the_engine() {
    let value = expression(&SQLiteDialect {}, "datetime('now', 'start of day')");
    let Expr::Function(call) = value else { panic!("call") };
    assert_eq!(GenericDialect.datetime_text(&call), None);
    assert_eq!(GenericDialect.datetime_arguments(&call), []);
    assert!(!GenericDialect.keeps_midnight(SQLiteDialect {}.datetime_arguments(&call)));
    for text in ["CURRENT_DATE", "CURRENT_TIMESTAMP", "CURRENT_TIME"] {
        assert!(SQLiteDialect {}.is_clock(&expression(&SQLiteDialect {}, text)), "{text}");
    }
    for text in ["1", "now()", "clock_timestamp()", "public.current_date()"] {
        assert!(!SQLiteDialect {}.is_clock(&expression(&SQLiteDialect {}, text)), "{text}");
    }
}
