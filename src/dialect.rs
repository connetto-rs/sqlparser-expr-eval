//! The dialect an expression is evaluated under.

use core::{fmt::Debug, ops::Bound};

use sql_values::postgres::BuiltinType;
use sqlparser::ast::{
    BinaryOperator, CastKind, CharacterLength, DataType, ExactNumberInfo, Expr, Function,
    FunctionArg, FunctionArgExpr, FunctionArguments, UnaryOperator,
};

use crate::{
    Callee, Comparison, Context, Evaluation, Interval, Order, Outcomes, Raises, ScalarType, Type,
    Unlisted, Values,
    forward::fold::{arithmetic_type, interval_contains_zero, standard_comparison},
    pattern_lengths,
    support::number_bounds,
};

/// The answers of a SQL dialect that read no [`Context`], on clocks, dates,
/// special syntax, `LIKE` patterns and the planner's folding.
///
/// Every default body keeps only what every dialect shares, so a dialect
/// that implements no method is the conservative reading.
pub trait ContextFreeDialect {
    /// Reads the current-time precision through casts and constant offsets.
    fn clock_reading(&self, expression: &Expr) -> crate::ClockReading {
        crate::clock::reading(self, expression)
    }

    /// Reads the current-time precision of a call.
    fn clock_call(&self, call: &Function) -> crate::ClockReading {
        let _ = call;
        crate::ClockReading::Unread
    }

    /// Whether an expression directly calls the engine's clock.
    fn is_clock(&self, expression: &Expr) -> bool {
        let _ = expression;
        false
    }

    /// Finds a clock beneath a bound's casts and constant tolerance.
    fn bound_clock<'expression>(&self, expression: &'expression Expr) -> Option<&'expression Expr> {
        crate::clock::bound(self, expression)
    }

    /// Reads the date text a call produces.
    fn datetime_text(&self, call: &Function) -> Option<crate::DateTimeText> {
        let _ = call;
        None
    }

    /// Borrows a date call's time value and modifiers after its optional
    /// format.
    fn datetime_arguments<'call>(&self, call: &'call Function) -> &'call [FunctionArg] {
        let _ = call;
        &[]
    }

    /// Whether date modifiers preserve midnight.
    fn keeps_midnight(&self, modifiers: &[FunctionArg]) -> bool {
        let _ = modifiers;
        false
    }

    /// The function call the dialect's grammar reads a special-syntax
    /// expression as, such as `EXTRACT(YEAR FROM d)`, `None` when the
    /// expression is no such syntax or the dialect reads it otherwise.
    fn syntax_call(&self, expression: &Expr) -> Option<Function> {
        let _ = expression;
        None
    }

    /// Whether a call of `name` that
    /// [`named_call`](EvalDialect::named_call)
    /// recognises is an immutable function of its arguments, such as
    /// `COALESCE`, so that it takes one value wherever they do.
    fn named_call_is_immutable(&self, name: &str) -> bool {
        let _ = name;
        false
    }

    /// The lengths of the strings `subject LIKE pattern` holds `subject` to
    /// when true, `escape` being the text its `ESCAPE` clause spells. `None`
    /// where the dialect's reading of the pattern is not known. A dialect
    /// without its own reading reads a pattern only where every engine reads
    /// it alike, without a `[`, which SQL Server reads as a set, and without
    /// a `\` outside an `ESCAPE` clause, which PostgreSQL and MySQL read as
    /// the escape.
    fn like_lengths(&self, pattern: &str, escape: Option<&str>) -> Option<Interval<u64>> {
        match escape {
            None => pattern_lengths::like_lengths(pattern, None, &['\\', '[']),
            Some(escape) => {
                let escape = pattern_lengths::one_character(escape)?;
                pattern_lengths::like_lengths(pattern, Some(escape), &['['])
            }
        }
    }

    /// Whether the engine reduces an `AND` chain holding a `false` term, or
    /// an `OR` chain holding a `true` one, to that constant before it runs
    /// the chain, when the term reads no column, holds no subquery and calls
    /// immutable functions alone. The constants of the terms before it fold
    /// first and those after it never.
    fn folds_deciding_constants(&self) -> bool {
        false
    }

    /// Whether a comparison, an arithmetic operator, `||` or a call of a
    /// normal function always raises when one operand does, save when the
    /// planner folds it to `NULL` over a `NULL` constant operand before a
    /// non-constant raising operand runs or inlines the function's body.
    fn strict_operators_raise_with_operands(&self) -> bool {
        false
    }

    /// Whether the dialect refuses an expression in which two different
    /// explicit collations meet, as PostgreSQL does with `42P21` while it
    /// parses the expression.
    fn refuses_collation_mismatch(&self) -> bool {
        false
    }

    /// Whether the dialect picks each operator and cast from its operands'
    /// types and reads each untyped literal as the type it meets while it
    /// parses the expression, as PostgreSQL does, so that an operator or a
    /// cast it cannot pick or a literal it cannot read refuses the expression
    /// whatever decides it.
    fn resolves_operators_while_parsing(&self) -> bool {
        false
    }

    /// Whether an unquoted, unqualified call `ROW(...)` is a row constructor
    /// of its arguments, as `(a, b)` is.
    fn row_keyword_constructs_rows(&self) -> bool {
        false
    }
}

/// The behaviour an expression takes under one SQL dialect, over the
/// handles of the context `C`.
///
/// Every method answers one question the forward and backward passes ask of
/// the dialect, and the default bodies keep only what every dialect shares,
/// so a dialect that implements no method is the conservative reading. The
/// evaluator takes the dialect as `&dyn EvalDialect<C>`, so it is compiled
/// once per context whatever the number of dialects.
pub trait EvalDialect<C: Context>: ContextFreeDialect {
    /// The comparison of two already-evaluated operands, as the kinds of
    /// answer a left value may give against the right values and whether it
    /// may raise. The outcomes follow from the kinds and the operands' `NULL`.
    fn comparison(
        &self,
        left: Evaluation<C::Type>,
        op: &BinaryOperator,
        right: Evaluation<C::Type>,
        context: &C,
    ) -> Comparison {
        let raises = left.errors() | right.errors();
        standard_comparison(&left, op, &right, raises, context)
    }

    /// The total order every comparison between a `left` and a `right`
    /// value follows, `None` when the types share none. Relations between
    /// operands are kept and composed only within one order.
    fn comparison_order(
        &self,
        left: &Evaluation<C::Type>,
        right: &Evaluation<C::Type>,
        context: &C,
    ) -> Option<Order> {
        let _ = (left, right, context);
        None
    }

    /// The result of `left || right` when the dialect folds it, `None` when
    /// the values stay unknown.
    fn concat(
        &self,
        left: &Evaluation<C::Type>,
        right: &Evaluation<C::Type>,
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = (left, right, context);
        None
    }

    /// The result of the regular expression match `left ~ right`, or of
    /// `left !~ right` when `negated`, `None` when it stays unknown.
    fn regex_match(
        &self,
        left: &Evaluation<C::Type>,
        negated: bool,
        right: &Evaluation<C::Type>,
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = (left, negated, right, context);
        None
    }

    /// The result of `left op right` on the arithmetic operands, folded or
    /// bounded by the dialect's rules.
    fn arithmetic(
        &self,
        left: &Evaluation<C::Type>,
        op: &BinaryOperator,
        right: &Evaluation<C::Type>,
        context: &C,
    ) -> Evaluation<C::Type> {
        let ty = arithmetic_type(left.ty(), right.ty(), context);
        let divisor_may_be_zero = matches!(op, BinaryOperator::Divide | BinaryOperator::Modulo)
            && interval_contains_zero(&number_bounds(right.values()));
        let null = left.may_be_null() || right.may_be_null();
        Evaluation::new(
            ty,
            null || divisor_may_be_zero,
            Raises::Any,
            Values::Unlisted(Unlisted::any()),
        )
    }

    /// The result of `left op right` for `&`, `|`, `#`, `<<` or `>>`, `None`
    /// where the dialect does not model it for the operands.
    fn bitwise(
        &self,
        left: &Evaluation<C::Type>,
        op: &BinaryOperator,
        right: &Evaluation<C::Type>,
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = (left, op, right, context);
        None
    }

    /// The result of the prefix operator `op` other than `NOT`, `-` and `+`
    /// over `inner`, `None` where the dialect does not model it.
    fn prefix_operator(
        &self,
        op: UnaryOperator,
        inner: &Evaluation<C::Type>,
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = (op, inner, context);
        None
    }

    /// Whether `+inner` keeps `inner`'s values, as a sign over a number does.
    fn unary_plus_preserves(&self, inner: &Evaluation<C::Type>, context: &C) -> bool {
        let _ = (inner, context);
        false
    }

    /// The result of a cast of `source` to `to`.
    fn cast(
        &self,
        source: Evaluation<C::Type>,
        kind: &CastKind,
        data_type: &DataType,
        to: Option<Type<C::Type>>,
        context: &C,
    ) -> Evaluation<C::Type> {
        // A non-strict cast may fail and answer `NULL`, or raise for a cast
        // the engine does not permit.
        if !matches!(kind, CastKind::Cast | CastKind::DoubleColon) {
            return Evaluation::unknown(to);
        }
        if source.is_always_null() {
            // A typed `NULL` may name a cast that does not exist.
            let typed = !source.is_untyped();
            let refused = typed && to.as_ref() != source.ty();
            return Evaluation::null(to).with_errors(source.errors() | Raises::Any.when(refused));
        }
        // A `numeric(p, s)` typmod, a narrower `float` or a `varchar(0)` may
        // refuse the value.
        let bounded = to.as_ref().is_some_and(|ty| ty.scalar(context) == ScalarType::Float)
            || matches!(
                data_type,
                DataType::Numeric(info) | DataType::Decimal(info) | DataType::Dec(info)
                    if *info != ExactNumberInfo::None
            )
            || matches!(
                data_type,
                DataType::Varchar(Some(CharacterLength::IntegerLength { length: 0, .. }))
                    | DataType::CharacterVarying(Some(CharacterLength::IntegerLength {
                        length: 0,
                        ..
                    }))
                    | DataType::CharVarying(Some(CharacterLength::IntegerLength { length: 0, .. }))
            );
        let raises = source.errors() | Raises::Any.when(to.as_ref() != source.ty() || bounded);
        source.with_type(to).with_values(Values::Unlisted(Unlisted::any())).with_errors(raises)
    }

    /// The result of a call the dialect recognises by name before the context
    /// is asked. `arguments` is empty only for a keyword the parser reads as
    /// a call without an argument list, such as `current_user`.
    fn named_call(
        &self,
        name: &str,
        arguments: &[Evaluation<C::Type>],
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = (name, arguments, context);
        None
    }

    /// The position of the argument a `length`-like call that may reach
    /// `callees` counts, and what it counts of it. A dialect without its own
    /// reading counts `length`, `char_length`, `character_length` and
    /// `octet_length` as bytes when no declared function answers the call,
    /// since an engine counting characters counts no more than the bytes.
    fn counted_length_argument(
        &self,
        call: &Function,
        callees: &[Callee<C::Type>],
    ) -> Option<(usize, LengthUnit)> {
        let name = undeclared_single_argument_name(call, callees)?;
        ["length", "char_length", "character_length", "octet_length"]
            .iter()
            .any(|counting| name.eq_ignore_ascii_case(counting))
            .then_some((0, LengthUnit::Bytes))
    }

    /// The result of `subject GLOB pattern` over already-evaluated operands,
    /// `None` where the dialect reads no such operator.
    fn glob_match(
        &self,
        subject: &Evaluation<C::Type>,
        pattern: &Evaluation<C::Type>,
    ) -> Option<Evaluation<C::Type>> {
        let _ = (subject, pattern);
        None
    }

    /// The result of a call of `name` that no declared function answers,
    /// for a function the engine provides, `None` when the dialect knows of
    /// none.
    fn undeclared_call(
        &self,
        name: &str,
        arguments: &[Evaluation<C::Type>],
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = (name, arguments, context);
        None
    }

    /// Whether [`arithmetic`](Self::arithmetic) answers one value, `NULL` or
    /// a raise whenever each operand is one value or `NULL` it admits.
    fn arithmetic_settles(
        &self,
        left: &Evaluation<C::Type>,
        op: &BinaryOperator,
        right: &Evaluation<C::Type>,
        context: &C,
    ) -> bool {
        let _ = (left, op, right, context);
        false
    }

    /// Whether [`comparison`](Self::comparison) answers one outcome or a
    /// raise whenever each operand is one value or `NULL` it admits.
    fn comparison_settles(
        &self,
        left: &Evaluation<C::Type>,
        op: &BinaryOperator,
        right: &Evaluation<C::Type>,
        context: &C,
    ) -> bool {
        let _ = (left, op, right, context);
        false
    }

    /// Whether `left || right` answers one value, `NULL` or a raise whenever
    /// each operand is one value or `NULL` it admits.
    fn concat_settles(
        &self,
        left: &Evaluation<C::Type>,
        right: &Evaluation<C::Type>,
        context: &C,
    ) -> bool {
        let _ = (left, right, context);
        false
    }

    /// Whether [`cast`](Self::cast) answers one value, `NULL` or a raise
    /// whenever `source` is one value or `NULL` it admits.
    fn cast_settles(
        &self,
        source: &Evaluation<C::Type>,
        kind: &CastKind,
        data_type: &DataType,
        to: Option<&Type<C::Type>>,
        context: &C,
    ) -> bool {
        let _ = (source, kind, data_type, to, context);
        false
    }

    /// Whether [`named_call`](Self::named_call) answers one value, `NULL` or
    /// a raise whenever each argument is one value or `NULL` it admits.
    fn named_call_settles(
        &self,
        name: &str,
        arguments: &[Evaluation<C::Type>],
        context: &C,
    ) -> bool {
        let _ = (name, arguments, context);
        false
    }
}

/// What a `length`-like call counts of its argument.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LengthUnit {
    /// The characters of text.
    Characters,
    /// The bytes of text, one to four for each character.
    Bytes,
}

/// Whether `call` takes one plain argument outside a window.
pub(crate) fn single_plain_argument(call: &Function) -> bool {
    let FunctionArguments::List(list) = &call.args else {
        return false;
    };
    call.over.is_none()
        && matches!(list.args.as_slice(), [FunctionArg::Unnamed(FunctionArgExpr::Expr(_))])
}

/// The unqualified name of `call` when it takes one plain argument outside a
/// window and no declared function answers it.
fn undeclared_single_argument_name<'call, H>(
    call: &'call Function,
    callees: &[Callee<H>],
) -> Option<&'call str> {
    if !callees.is_empty() || !single_plain_argument(call) {
        return None;
    }
    let [name] = call.name.0.as_slice() else {
        return None;
    };
    name.as_ident().map(|ident| ident.value.as_str())
}

/// SQLite's `length` counts the characters of text and `octet_length` its
/// bytes, a blob's bytes and a number's characters left unread. Its `LIKE`
/// has no default escape and reads `[` as itself.
impl ContextFreeDialect for sqlparser::dialect::SQLiteDialect {
    fn clock_call(&self, call: &Function) -> crate::ClockReading {
        crate::clock::sqlite_reading(call)
    }

    fn is_clock(&self, expression: &Expr) -> bool {
        let Expr::Function(call) = expression else { return false };
        call.name.0.len() == 1
            && crate::clock::name(call).is_some_and(|name| {
                ["current_date", "current_timestamp", "current_time"]
                    .iter()
                    .any(|known| name.eq_ignore_ascii_case(known))
            })
    }

    fn datetime_text(&self, call: &Function) -> Option<crate::DateTimeText> {
        crate::clock::sqlite_text(call)
    }

    fn datetime_arguments<'call>(&self, call: &'call Function) -> &'call [FunctionArg] {
        crate::clock::sqlite_values(call)
    }

    fn keeps_midnight(&self, modifiers: &[FunctionArg]) -> bool {
        crate::clock::keeps_midnight(modifiers)
    }

    fn like_lengths(&self, pattern: &str, escape: Option<&str>) -> Option<Interval<u64>> {
        let escape = match escape {
            None => None,
            Some(escape) => Some(pattern_lengths::one_character(escape)?),
        };
        pattern_lengths::like_lengths(pattern, escape, &[])
    }
}

impl<C: Context> EvalDialect<C> for sqlparser::dialect::SQLiteDialect {
    fn counted_length_argument(
        &self,
        call: &Function,
        callees: &[Callee<C::Type>],
    ) -> Option<(usize, LengthUnit)> {
        let name = undeclared_single_argument_name(call, callees)?;
        if name.eq_ignore_ascii_case("length") {
            Some((0, LengthUnit::Characters))
        } else if name.eq_ignore_ascii_case("octet_length") {
            Some((0, LengthUnit::Bytes))
        } else {
            None
        }
    }

    /// `GLOB` matches the text of its operands without raising, `NULL` when
    /// one is, the match itself left unknown.
    fn glob_match(
        &self,
        subject: &Evaluation<C::Type>,
        pattern: &Evaluation<C::Type>,
    ) -> Option<Evaluation<C::Type>> {
        if subject.is_impossible() || pattern.is_impossible() {
            return Some(Evaluation::impossible(Type::Builtin(BuiltinType::Boolean)));
        }
        let null = subject.may_be_null() || pattern.may_be_null();
        let outcomes = Outcomes { truth: true, falsity: true, null };
        Some(Evaluation::deciding(outcomes, subject.errors() | pattern.errors()))
    }

    /// The one-argument `date`, `time` and `datetime` answer text of fixed
    /// width, or `NULL` for an argument they cannot read. A year before 1
    /// takes a leading `-`.
    fn undeclared_call(
        &self,
        name: &str,
        arguments: &[Evaluation<C::Type>],
        _context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let [argument] = arguments else {
            return None;
        };
        let (shortest, longest) = if name.eq_ignore_ascii_case("date") {
            (10, 11)
        } else if name.eq_ignore_ascii_case("time") {
            (8, 8)
        } else if name.eq_ignore_ascii_case("datetime") {
            (19, 20)
        } else {
            return None;
        };
        let text = Type::Builtin(BuiltinType::Text);
        if argument.is_impossible() {
            return Some(Evaluation::impossible(text));
        }
        let length = Interval { low: Bound::Included(shortest), high: Bound::Included(longest) };
        let values = Values::Unlisted(Unlisted { length, ..Unlisted::any() });
        Some(Evaluation::reading(text, true, argument.errors(), values))
    }
}

/// Implements [`ContextFreeDialect`] and [`EvalDialect`] with the default
/// bodies on a dialect whose answers are the conservative ones.
macro_rules! default_dialect {
    ($($dialect:ty),* $(,)?) => {
        $(
            impl crate::dialect::ContextFreeDialect for $dialect {}

            impl<C: crate::Context> crate::dialect::EvalDialect<C> for $dialect {}
        )*
    };
}

default_dialect! {
    sqlparser::dialect::AnsiDialect,
    sqlparser::dialect::BigQueryDialect,
    sqlparser::dialect::ClickHouseDialect,
    sqlparser::dialect::DatabricksDialect,
    sqlparser::dialect::DuckDbDialect,
    sqlparser::dialect::GenericDialect,
    sqlparser::dialect::HiveDialect,
    sqlparser::dialect::MsSqlDialect,
    sqlparser::dialect::MySqlDialect,
    sqlparser::dialect::OracleDialect,
    sqlparser::dialect::RedshiftSqlDialect,
    sqlparser::dialect::SnowflakeDialect,
    sqlparser::dialect::SparkSqlDialect,
    sqlparser::dialect::TeradataDialect,
}
