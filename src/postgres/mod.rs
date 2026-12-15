//! PostgreSQL's answers to the [`EvalDialect`] questions.

mod arithmetic;
mod calls;
mod cast;
mod comparison;
mod pattern;
mod prepared;
mod regex;
mod syntax;

use alloc::{collections::BTreeSet, format};

pub(crate) use arithmetic::{arithmetic, literal_numeric_scale};
pub(crate) use calls::{extremum, numeric_call_scale};
pub(crate) use cast::{cast_raises, numeric_typmod_raises};
pub use pattern::{regex_longest_match, regex_matches_empty};
pub use prepared::{
    ComparisonError, ComparisonOperator, PreparedComparison, PreparedMembership, Quantifier, Truth,
};
use sql_values::postgres::{BuiltinType, PgValue};
use sqlparser::{
    ast::{BinaryOperator, CastKind, DataType, Expr, Function, UnaryOperator, Value},
    dialect::PostgreSqlDialect,
};

use crate::{
    Comparison, Context, Interval, Order, Type,
    context::{Builtin, Callee},
    dialect::{EvalDialect, LengthUnit, single_plain_argument},
    domain::{Evaluation, Values},
    scalar::{self, ScalarType, TextRules},
};

/// The settings of the PostgreSQL dialect that change its answers.
#[non_exhaustive]
#[derive(Debug, Default, Clone, PartialEq, Eq, Hash)]
pub struct PostgreSqlOptions {
    /// Whether the nonstandard form `expr = NULL` reads as `expr IS NULL`,
    /// the way the
    /// [`transform_null_equals` setting](https://www.postgresql.org/docs/current/runtime-config-compatible.html#GUC-TRANSFORM-NULL-EQUALS)
    /// rewrites it.
    pub transform_null_equals: bool,
}

impl EvalDialect for PostgreSqlDialect {
    type Options = PostgreSqlOptions;

    fn clock_call(&self, call: &Function) -> crate::ClockReading {
        calls::truncated_clock(call)
    }

    fn is_clock(&self, expression: &Expr) -> bool {
        matches!(expression, Expr::Function(call) if calls::clock_reading(call) != crate::ClockReading::Unread)
    }

    fn comparison<C: Context>(
        &self,
        left: Evaluation<C::Type>,
        op: &BinaryOperator,
        right: Evaluation<C::Type>,
        options: &PostgreSqlOptions,
        context: &C,
    ) -> Comparison {
        let _ = options;
        comparison::comparison(left, op, right, context)
    }

    fn comparison_order<C: Context>(
        &self,
        left: &Evaluation<C::Type>,
        right: &Evaluation<C::Type>,
        options: &PostgreSqlOptions,
        context: &C,
    ) -> Option<Order> {
        let _ = options;
        let (left, right) = (left.scalar(context), right.scalar(context));
        match (left, right) {
            _ if left.is_number() && right.is_number() => Some(Order::Number),
            (ScalarType::Boolean, ScalarType::Boolean) => Some(Order::Boolean),
            (
                ScalarType::Date | ScalarType::Timestamp,
                ScalarType::Date | ScalarType::Timestamp,
            ) => Some(Order::Time),
            (ScalarType::Text(left), ScalarType::Text(right)) => {
                TextRules::resolved(left, right)
                    .filter(|rules| rules.identity_equality)
                    .map(|rules| Order::Text(rules.collation))
            }
            _ => None,
        }
    }

    fn concat<C: Context>(
        &self,
        left: &Evaluation<C::Type>,
        right: &Evaluation<C::Type>,
        options: &PostgreSqlOptions,
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = (options, context);
        // Fold when both sides list values whose output is known.
        let (Values::Listed(left_values), Values::Listed(right_values)) =
            (left.values(), right.values())
        else {
            return None;
        };
        if left_values.is_empty() || right_values.is_empty() {
            return None;
        }
        let mut out = BTreeSet::new();
        let mut known = true;
        'outer: for a in left_values {
            for b in right_values {
                if let (Some(x), Some(y)) = (concat_text(a), concat_text(b)) {
                    out.insert(PgValue::Text(format!("{x}{y}")));
                } else {
                    known = false;
                    break 'outer;
                }
            }
        }
        known.then(|| {
            let null = left.may_be_null() || right.may_be_null();
            Evaluation::new(
                Type::Builtin(BuiltinType::Text),
                null,
                left.raises() | right.raises(),
                Values::Listed(out),
            )
        })
    }

    fn regex_match<C: Context>(
        &self,
        left: &Evaluation<C::Type>,
        negated: bool,
        right: &Evaluation<C::Type>,
        options: &PostgreSqlOptions,
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = options;
        regex::regex_match(left, negated, right, context)
    }

    fn arithmetic<C: Context>(
        &self,
        left: &Evaluation<C::Type>,
        op: &BinaryOperator,
        right: &Evaluation<C::Type>,
        options: &PostgreSqlOptions,
        context: &C,
    ) -> Evaluation<C::Type> {
        let _ = options;
        arithmetic::arithmetic(left, op, right, context)
    }

    fn prefix_operator<C: Context>(
        &self,
        op: UnaryOperator,
        inner: &Evaluation<C::Type>,
        options: &PostgreSqlOptions,
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = options;
        arithmetic::prefix(op, inner, context)
    }

    fn unary_plus_preserves<C: Context>(
        &self,
        inner: &Evaluation<C::Type>,
        options: &PostgreSqlOptions,
        context: &C,
    ) -> bool {
        let _ = options;
        inner.scalar(context).is_number()
    }

    fn cast<C: Context>(
        &self,
        source: Evaluation<C::Type>,
        kind: &CastKind,
        data_type: &DataType,
        to: Option<Type<C::Type>>,
        options: &PostgreSqlOptions,
        context: &C,
    ) -> Evaluation<C::Type> {
        let _ = options;
        cast::cast(&source, kind, data_type, to, context)
    }

    fn named_call<C: Context>(
        &self,
        name: &str,
        arguments: &[Evaluation<C::Type>],
        options: &PostgreSqlOptions,
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = options;
        calls::value_function(name, arguments, context).or_else(|| {
            let raises = arguments.iter().map(Evaluation::raises).collect();
            calls::name_recognised(name, arguments, raises, context)
        })
    }

    fn syntax_call(&self, expression: &Expr, options: &PostgreSqlOptions) -> Option<Function> {
        let _ = options;
        syntax::syntax_call(expression)
    }

    fn named_call_is_immutable(&self, name: &str, options: &PostgreSqlOptions) -> bool {
        let _ = options;
        calls::folds_by_name(name)
    }

    fn null_equals_operand<'a>(
        &self,
        left: &'a Expr,
        right: &'a Expr,
        options: &PostgreSqlOptions,
    ) -> Option<&'a Expr> {
        if !options.transform_null_equals {
            return None;
        }
        let null_literal = |expr: &Expr| {
            matches!(
                crate::syntax::unnest(expr),
                Expr::Value(value) if matches!(value.value, Value::Null)
            )
        };
        if null_literal(right) {
            Some(left)
        } else if null_literal(left) {
            Some(right)
        } else {
            None
        }
    }

    fn counted_length_argument<H>(
        &self,
        call: &Function,
        callees: &[Callee<H>],
        options: &PostgreSqlOptions,
    ) -> Option<(usize, LengthUnit)> {
        let _ = options;
        let [first, ..] = callees else {
            return None;
        };
        let unit = match first.builtin? {
            Builtin::Length => LengthUnit::Characters,
            Builtin::OctetLength => LengthUnit::Bytes,
            _ => return None,
        };
        let agreed = callees.iter().all(|callee| callee.builtin == first.builtin);
        (agreed && single_plain_argument(call)).then_some((0, unit))
    }

    /// `\` escapes by default, an empty `ESCAPE` turns escaping off, and
    /// `[` is itself.
    fn like_lengths(
        &self,
        pattern: &str,
        escape: Option<&str>,
        options: &PostgreSqlOptions,
    ) -> Option<Interval<u64>> {
        let _ = options;
        let escape = match escape {
            None => Some('\\'),
            Some("") => None,
            Some(escape) => Some(crate::pattern_lengths::one_character(escape)?),
        };
        crate::pattern_lengths::like_lengths(pattern, escape, &[])
    }

    /// `eval_const_expressions` simplifies every argument of an `AND` or an
    /// `OR` in order and returns at the first constant that decides it.
    fn folds_deciding_constants(&self, options: &PostgreSqlOptions) -> bool {
        let _ = options;
        true
    }

    /// `eval_const_expressions` raises on a constant argument that raises and
    /// folds a strict operator over a `NULL` constant argument to `NULL`.
    fn strict_operators_raise_with_operands(&self, options: &PostgreSqlOptions) -> bool {
        let _ = options;
        true
    }

    /// `ROW` is a keyword that no function may be named after.
    fn row_keyword_constructs_rows(&self, options: &PostgreSqlOptions) -> bool {
        let _ = options;
        true
    }

    fn arithmetic_settles<C: Context>(
        &self,
        left: &Evaluation<C::Type>,
        op: &BinaryOperator,
        right: &Evaluation<C::Type>,
        options: &PostgreSqlOptions,
        context: &C,
    ) -> bool {
        let _ = options;
        // `double precision` has no `%`, which then raises whatever the values.
        let operator = matches!(
            op,
            BinaryOperator::Plus
                | BinaryOperator::Minus
                | BinaryOperator::Multiply
                | BinaryOperator::Divide
        ) || (*op == BinaryOperator::Modulo
            && exact_number(left, context)
            && exact_number(right, context));
        operator && folded_number(left, context) && folded_number(right, context)
    }

    fn comparison_settles<C: Context>(
        &self,
        left: &Evaluation<C::Type>,
        op: &BinaryOperator,
        right: &Evaluation<C::Type>,
        options: &PostgreSqlOptions,
        context: &C,
    ) -> bool {
        let _ = options;
        let equality = matches!(op, BinaryOperator::Eq | BinaryOperator::NotEq);
        let ordering = matches!(
            op,
            BinaryOperator::Lt | BinaryOperator::LtEq | BinaryOperator::Gt | BinaryOperator::GtEq
        );
        // Text folds under a collation deciding `=` by identity, and orders
        // only by byte.
        let text = |rules: Option<TextRules>| {
            rules.is_some_and(|rules| {
                rules.identity_equality && (equality || (ordering && rules.byte_order))
            })
        };
        (equality || ordering)
            && match (left.scalar(context), right.scalar(context)) {
                _ if folded_number(left, context) && folded_number(right, context) => true,
                (ScalarType::Boolean, ScalarType::Boolean) => equality,
                (ScalarType::Text(left_rules), ScalarType::Text(right_rules)) => {
                    text(TextRules::resolved(left_rules, right_rules))
                }
                (ScalarType::Text(rules), ScalarType::UnknownLiteral)
                | (ScalarType::UnknownLiteral, ScalarType::Text(rules)) => text(Some(rules)),
                _ => false,
            }
    }

    fn concat_settles<C: Context>(
        &self,
        left: &Evaluation<C::Type>,
        right: &Evaluation<C::Type>,
        options: &PostgreSqlOptions,
        context: &C,
    ) -> bool {
        let _ = options;
        let text = |side: &Evaluation<C::Type>| {
            matches!(side.scalar(context), ScalarType::Text(_) | ScalarType::UnknownLiteral)
        };
        // A `double precision` prints through `extra_float_digits`.
        let printed = |side: &Evaluation<C::Type>| {
            text(side)
                || matches!(
                    side.scalar(context),
                    ScalarType::Integer(_) | ScalarType::Numeric | ScalarType::Boolean
                )
        };
        (text(left) || text(right)) && printed(left) && printed(right)
    }

    fn cast_settles<C: Context>(
        &self,
        source: &Evaluation<C::Type>,
        kind: &CastKind,
        data_type: &DataType,
        to: Option<&Type<C::Type>>,
        options: &PostgreSqlOptions,
        context: &C,
    ) -> bool {
        let _ = options;
        if !matches!(kind, CastKind::Cast | CastKind::DoubleColon)
            || matches!(data_type, DataType::Array(_))
        {
            return false;
        }
        let Some(Type::Builtin(target)) = to else {
            return false;
        };
        let source_scalar = source.scalar(context);
        let text = matches!(source_scalar, ScalarType::Text(_) | ScalarType::UnknownLiteral);
        match target {
            // The fold leaves a `NaN` under a precision unread.
            BuiltinType::Numeric(Some(_)) => matches!(source_scalar, ScalarType::Integer(_)),
            BuiltinType::Smallint
            | BuiltinType::Integer
            | BuiltinType::Bigint
            | BuiltinType::Numeric(None)
            | BuiltinType::DoublePrecision => text || folded_number(source, context),
            // A `double precision` prints through `extra_float_digits`.
            BuiltinType::Text | BuiltinType::Varchar(_) => {
                text || matches!(
                    source_scalar,
                    ScalarType::Integer(_) | ScalarType::Numeric | ScalarType::Boolean
                )
            }
            BuiltinType::Boolean => text || source_scalar == ScalarType::Boolean,
            _ => false,
        }
    }

    fn named_call_settles<C: Context>(
        &self,
        name: &str,
        arguments: &[Evaluation<C::Type>],
        options: &PostgreSqlOptions,
        context: &C,
    ) -> bool {
        // The arguments keep their values only when none is read as another
        // type, as an integer is read as `double precision` beside one, and
        // one types the untyped literals.
        let alike = |class: &dyn Fn(&Evaluation<C::Type>) -> bool| {
            let untyped = |argument: &Evaluation<C::Type>| {
                argument.scalar(context) == ScalarType::UnknownLiteral
            };
            !arguments.iter().all(untyped)
                && arguments.iter().all(|argument| untyped(argument) || class(argument))
        };
        let numbers = alike(&|argument| exact_number(argument, context))
            || alike(&|argument| scalar::is_double_precision(argument.ty(), context));
        let scalars = numbers
            || alike(&|argument| argument.scalar(context) == ScalarType::Boolean)
            || alike(&|argument| argument.scalar(context).is_text());
        match name {
            // Over arguments all `NULL` no argument is the first non-`NULL`.
            "coalesce" => arguments.iter().any(|argument| !argument.may_be_null()) && scalars,
            "nullif" => {
                scalars
                    && matches!(arguments, [left, right]
                        if self.comparison_settles(left, &BinaryOperator::Eq, right, options, context))
            }
            "greatest" | "least" => {
                numbers
                    || (!arguments.is_empty()
                        && arguments.iter().all(|argument| {
                            matches!(argument.scalar(context), ScalarType::Text(rules) if rules.byte_order)
                        }))
            }
            _ => false,
        }
    }
}

/// The text `||` reads a value as, which for a `boolean` is its text cast.
fn concat_text(value: &PgValue) -> Option<alloc::string::String> {
    match value {
        PgValue::Boolean(flag) => Some(if *flag { "true" } else { "false" }.into()),
        _ => value.output().map(|output| format!("{output}")),
    }
}

/// Whether `evaluation` holds an integer or a `numeric`.
fn exact_number<C: Context>(evaluation: &Evaluation<C::Type>, context: &C) -> bool {
    matches!(evaluation.scalar(context), ScalarType::Integer(_) | ScalarType::Numeric)
}

/// Whether `evaluation` holds a number whose every value the folds read,
/// which leaves out `real`.
fn folded_number<C: Context>(evaluation: &Evaluation<C::Type>, context: &C) -> bool {
    exact_number(evaluation, context) || scalar::is_double_precision(evaluation.ty(), context)
}

#[cfg(test)]
mod tests {
    use sql_values::postgres::BuiltinType;
    use sqlparser::dialect::PostgreSqlDialect;

    use super::PostgreSqlOptions;
    use crate::{
        Raises, Type,
        domain::{Evaluation, Outcomes, Unlisted, Values},
        evaluate, implied,
        test_context::{ColumnContext, parse},
    };

    /// A nullable, non-raising text column.
    fn nullable_text() -> Evaluation {
        Evaluation::new(
            Type::Builtin(BuiltinType::Text),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
    }

    fn context() -> ColumnContext {
        ColumnContext::new().with_column("x", nullable_text())
    }

    fn read(sql: &str, transform: bool) -> Evaluation {
        let options = PostgreSqlOptions { transform_null_equals: transform };
        evaluate(
            &parse(sql),
            &PostgreSqlDialect {},
            &options,
            &mut context(),
            &crate::guarantees::Guarantees::new(),
        )
        .expect("the context resolves")
    }

    #[test]
    fn equals_null_is_a_comparison_when_off() {
        let evaluation = read("x = NULL", false);
        assert!(evaluation.is_always_null());
    }

    #[test]
    fn equals_null_reads_as_is_null_when_on() {
        let evaluation = read("x = NULL", true);
        assert!(evaluation.may_be_true());
        assert!(evaluation.may_be_false());
        assert!(!evaluation.is_always_null());
    }

    #[test]
    fn reversed_equals_null_reads_as_is_null_when_on() {
        let evaluation = read("NULL = x", true);
        assert!(evaluation.may_be_true());
        assert!(evaluation.may_be_false());
        assert!(!evaluation.is_always_null());
    }

    #[test]
    fn parenthesized_null_still_counts_when_on() {
        let evaluation = read("(NULL) = x", true);
        assert!(evaluation.may_be_true());
        assert!(!evaluation.is_always_null());
    }

    #[test]
    fn a_cast_of_null_is_not_the_literal() {
        let evaluation = read("NULL::text = x", true);
        assert!(evaluation.is_always_null());
    }

    #[test]
    fn other_operators_are_unaffected() {
        assert!(read("x <> NULL", true).is_always_null());
        assert!(read("x < NULL", true).is_always_null());
    }

    #[test]
    fn in_a_null_member_is_unaffected() {
        let evaluation = read("x IN (NULL)", true);
        assert!(!evaluation.may_be_true());
    }

    #[test]
    fn implied_reads_the_null_rows_when_on() {
        let options = PostgreSqlOptions { transform_null_equals: true };
        let guarantees = implied(
            &parse("x = NULL"),
            Outcomes::TRUE,
            &PostgreSqlDialect {},
            &options,
            &mut context(),
            &crate::guarantees::Guarantees::new(),
        )
        .expect("the context resolves");
        let x = guarantees.reference(&"x".to_string()).expect("the condition names x");
        assert!(x.may_be_null());
    }

    #[test]
    fn concat_folds_the_listed_outputs() {
        // `'a' || 'b'` is the single value `'ab'`
        let evaluation = read("'a' || 'b'", false);
        assert_eq!(evaluation.ty(), Some(&Type::Builtin(BuiltinType::Text)));
        assert!(!evaluation.may_be_null());
        assert!(!evaluation.may_raise());
        assert_eq!(
            evaluation.values(),
            &Values::Listed(alloc::collections::BTreeSet::from([
                sql_values::postgres::PgValue::Text(alloc::string::String::from("ab"))
            ]))
        );
    }

    #[test]
    fn concat_reads_a_boolean_as_its_text_cast() {
        // `'1' || false` is `1false`
        let evaluation = read("'1' || false", false);
        assert_eq!(
            evaluation.constant(),
            Some(&sql_values::postgres::PgValue::Text("1false".into()))
        );
    }

    #[test]
    fn concat_does_not_fold_when_a_side_is_unlisted() {
        // `x` may hold text the read cannot enumerate
        let evaluation = read("'a' || x", false);
        assert!(matches!(evaluation.values(), Values::Unlisted(_)));
        assert!(evaluation.may_be_null());
        assert!(!evaluation.may_raise());
    }

    #[test]
    fn concat_over_a_raising_side_always_raises() {
        let evaluation = read("'a' || (1 / 0)", false);
        assert!(evaluation.always_raises());
    }

    #[test]
    fn concat_does_not_fold_a_date_output() {
        // A date has no output the fold can join
        let evaluation = read("'a' || DATE '2024-01-01'", false);
        assert!(matches!(evaluation.values(), Values::Unlisted(_)));
        assert!(!evaluation.may_raise());
    }

    #[test]
    fn a_regex_match_against_a_compiling_constant_pattern_never_raises() {
        let evaluation =
            read("x ~ '^[a-z_][a-z0-9_]*:(read|write)(,[a-z_]+:(read|write))*$'", false);
        assert!(evaluation.may_be_true());
        assert!(evaluation.may_be_false());
        assert!(evaluation.may_be_null());
        assert!(!evaluation.may_raise());
    }

    #[test]
    fn a_regex_match_of_constants_folds() {
        use sql_values::postgres::PgValue;
        for (sql, matches) in [
            ("'x' ~ '^[a-z]$'", true),
            ("'xy' ~ '^[a-z]$'", false),
            ("'xy' !~ '^[a-z]$'", true),
            ("'teams:read' !~ '^[a-z]+:(read|write)$'", false),
        ] {
            let evaluation = read(sql, false);
            assert_eq!(evaluation.constant(), Some(&PgValue::Boolean(matches)), "{sql}");
            assert!(!evaluation.may_raise(), "{sql}");
        }
    }

    #[test]
    fn a_regex_match_over_a_null_operand_is_null() {
        let evaluation = read("CAST(NULL AS TEXT) ~ '['", false);
        assert!(evaluation.is_always_null());
        assert!(!evaluation.may_raise());
    }

    #[test]
    fn a_regex_match_may_raise_where_the_pattern_is_unknown_or_refused() {
        for sql in [
            "x ~ '[z-a]'",
            "x ~ 'a**'",
            "x ~ x",
            "x ~ ('a' COLLATE \"named\")",
            "x ~ '(?=a)'",
            "x ~ '(a)\\1'",
        ] {
            assert!(read(sql, false).may_raise(), "{sql}");
        }
    }

    #[test]
    fn unary_plus_keeps_the_number() {
        // `+1` is `1`, as the sign over a number changes nothing
        let evaluation = read("+1", false);
        assert_eq!(
            evaluation.values(),
            &Values::Listed(alloc::collections::BTreeSet::from([
                sql_values::postgres::PgValue::Integer(1)
            ]))
        );
        assert!(!evaluation.may_raise());
    }
    #[test]
    fn comparison_order_uses_expression_collation_without_changing_identity() {
        use crate::{EvalDialect, Order, TextRules};
        let left =
            Evaluation::unknown(Type::Builtin(BuiltinType::Text)).with_collation(TextRules::C);
        let right = Evaluation::unknown(Type::Builtin(BuiltinType::Varchar(None)))
            .with_collation(TextRules::C);
        let order = PostgreSqlDialect {}.comparison_order(
            &left,
            &right,
            &PostgreSqlOptions::default(),
            &ColumnContext::new(),
        );
        assert_eq!(order, Some(Order::Text(crate::Collation::C)));
        assert_eq!(left.ty(), Some(&Type::Builtin(BuiltinType::Text)));
        assert_eq!(right.ty(), Some(&Type::Builtin(BuiltinType::Varchar(None))));
    }

    #[test]
    fn conservative_cast_distinguishes_types_with_one_category() {
        use sqlparser::{
            ast::{CastKind, DataType},
            dialect::GenericDialect,
        };

        use crate::EvalDialect;
        let source = Evaluation::null(Type::Builtin(BuiltinType::Text));
        let target = Type::Builtin(BuiltinType::Varchar(None));
        let result = GenericDialect.cast(
            source,
            &CastKind::Cast,
            &DataType::Varchar(None),
            Some(target.clone()),
            &(),
            &ColumnContext::new(),
        );
        assert!(result.may_raise());
        assert_eq!(result.ty(), Some(&target));
    }
}
