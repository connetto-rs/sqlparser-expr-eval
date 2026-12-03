//! The dialect an expression is evaluated under, with the settings that
//! change its answers.

use core::fmt::Debug;

use sqlparser::ast::{
    BinaryOperator, CastKind, CharacterLength, DataType, ExactNumberInfo, Expr, Function,
};

use crate::{
    Callee, Comparison, Context, Evaluation, Order, ScalarType, Type, Unlisted, Values,
    forward::fold::{arithmetic_type, interval_contains_zero, standard_comparison},
    support::number_bounds,
};

/// The behaviour an expression takes under one SQL dialect.
///
/// Every method answers one question the forward and backward passes ask of
/// the dialect, and the default bodies keep only what every dialect shares,
/// so a dialect that implements no method is the conservative reading. The
/// dialect's [`Options`](EvalDialect::Options) carries the settings that
/// change its answers.
pub trait EvalDialect {
    /// The settings of this dialect that change what an expression evaluates
    /// to.
    type Options: Default + Clone + Debug + PartialEq;

    /// The comparison of two already-evaluated operands, as the kinds of
    /// answer a left value may give against the right values and whether it
    /// may raise. The outcomes follow from the kinds and the operands' `NULL`.
    fn comparison<C: Context>(
        &self,
        left: Evaluation<C::Type>,
        op: &BinaryOperator,
        right: Evaluation<C::Type>,
        options: &Self::Options,
        context: &C,
    ) -> Comparison {
        let _ = options;
        let error = left.may_raise() || right.may_raise();
        standard_comparison(&left, op, &right, error, context)
    }

    /// The total order every comparison between a `left` and a `right`
    /// value follows, `None` when the types share none. Relations between
    /// operands are kept and composed only within one order.
    fn comparison_order<C: Context>(
        &self,
        left: &Evaluation<C::Type>,
        right: &Evaluation<C::Type>,
        options: &Self::Options,
        context: &C,
    ) -> Option<Order> {
        let _ = (left, right, options, context);
        None
    }

    /// The result of `left || right` when the dialect folds it, `None` when
    /// the values stay unknown.
    fn concat<C: Context>(
        &self,
        left: &Evaluation<C::Type>,
        right: &Evaluation<C::Type>,
        options: &Self::Options,
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = (left, right, options, context);
        None
    }

    /// The result of the regular expression match `left ~ right`, or of
    /// `left !~ right` when `negated`, `None` when it stays unknown.
    fn regex_match<C: Context>(
        &self,
        left: &Evaluation<C::Type>,
        negated: bool,
        right: &Evaluation<C::Type>,
        options: &Self::Options,
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = (left, negated, right, options, context);
        None
    }

    /// The result of `left op right` on the arithmetic operands, folded or
    /// bounded by the dialect's rules.
    fn arithmetic<C: Context>(
        &self,
        left: &Evaluation<C::Type>,
        op: &BinaryOperator,
        right: &Evaluation<C::Type>,
        options: &Self::Options,
        context: &C,
    ) -> Evaluation<C::Type> {
        let _ = options;
        let ty = arithmetic_type(left.ty(), right.ty(), context);
        let divisor_may_be_zero = matches!(op, BinaryOperator::Divide | BinaryOperator::Modulo)
            && interval_contains_zero(&number_bounds(right.values()));
        let null = left.may_be_null() || right.may_be_null();
        Evaluation::new(ty, null || divisor_may_be_zero, true, Values::Unlisted(Unlisted::any()))
    }

    /// Whether `+inner` keeps `inner`'s values, as a sign over a number does.
    fn unary_plus_preserves<C: Context>(
        &self,
        inner: &Evaluation<C::Type>,
        options: &Self::Options,
        context: &C,
    ) -> bool {
        let _ = (inner, options, context);
        false
    }

    /// The result of a cast of `source` to `to`.
    fn cast<C: Context>(
        &self,
        source: Evaluation<C::Type>,
        kind: &CastKind,
        data_type: &DataType,
        to: Option<Type<C::Type>>,
        options: &Self::Options,
        context: &C,
    ) -> Evaluation<C::Type> {
        let _ = options;
        // A non-strict cast may fail and answer `NULL`, or raise for a cast
        // the engine does not permit.
        if !matches!(kind, CastKind::Cast | CastKind::DoubleColon) {
            return Evaluation::unknown(to);
        }
        if source.is_always_null() {
            // A typed `NULL` may name a cast that does not exist.
            let typed = !source.is_untyped();
            let refused = typed && to.as_ref() != source.ty();
            return Evaluation::null(to).with_error(source.may_raise() || refused);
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
        let error = source.may_raise() || to.as_ref() != source.ty() || bounded;
        source.with_type(to).with_values(Values::Unlisted(Unlisted::any())).with_error(error)
    }

    /// The result of a call the dialect recognises by name before the context
    /// is asked. `arguments` is empty only for a keyword the parser reads as
    /// a call without an argument list, such as `current_user`.
    fn named_call<C: Context>(
        &self,
        name: &str,
        arguments: &[Evaluation<C::Type>],
        options: &Self::Options,
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let _ = (name, arguments, options, context);
        None
    }

    /// Whether a call of `name` that [`named_call`](Self::named_call)
    /// recognises is an immutable function of its arguments, such as
    /// `COALESCE`, so that it takes one value wherever they do.
    fn named_call_is_immutable(&self, name: &str, options: &Self::Options) -> bool {
        let _ = (name, options);
        false
    }

    /// The operand of `left = right` when the dialect reads the form as
    /// `operand IS NULL`, `None` when no side is a literal `NULL`.
    fn null_equals_operand<'a>(
        &self,
        left: &'a Expr,
        right: &'a Expr,
        options: &Self::Options,
    ) -> Option<&'a Expr> {
        let _ = (left, right, options);
        None
    }

    /// The position of the argument a `length`-like call that may reach
    /// `callees` counts the characters of.
    fn counted_length_argument<H>(
        &self,
        call: &Function,
        callees: &[Callee<H>],
        options: &Self::Options,
    ) -> Option<usize> {
        let _ = (call, callees, options);
        None
    }

    /// Whether the engine reduces an `AND` chain holding a `false` term, or
    /// an `OR` chain holding a `true` one, to that constant before it runs
    /// the chain, when the term reads no column, holds no subquery and calls
    /// immutable functions alone. The constants of the terms before it fold
    /// first and those after it never.
    fn folds_deciding_constants(&self, options: &Self::Options) -> bool {
        let _ = options;
        false
    }

    /// Whether a comparison, an arithmetic operator or `||` always raises when
    /// one operand does, save when the planner folds it to `NULL` over a
    /// `NULL` constant operand before a non-constant raising operand runs.
    fn strict_operators_raise_with_operands(&self, options: &Self::Options) -> bool {
        let _ = options;
        false
    }

    /// Whether an unquoted, unqualified call `ROW(...)` is a row constructor
    /// of its arguments, as `(a, b)` is.
    fn row_keyword_constructs_rows(&self, options: &Self::Options) -> bool {
        let _ = options;
        false
    }
}

/// Implements [`EvalDialect`] with the default bodies and no settings on a
/// dialect whose answers are the conservative ones.
macro_rules! default_dialect {
    ($($dialect:ty),* $(,)?) => {
        $(
            impl crate::dialect::EvalDialect for $dialect {
                type Options = ();
            }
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
    sqlparser::dialect::SQLiteDialect,
    sqlparser::dialect::TeradataDialect,
}
