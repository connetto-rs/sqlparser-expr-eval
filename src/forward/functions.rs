//! Calls, `CASE`, `IN`, `LIKE`, subqueries and `IS` tests, forward.

use alloc::{collections::BTreeSet, string::String, vec::Vec};
use core::{
    cmp::Ordering,
    fmt::{Debug, Write},
    ops::{Bound, ControlFlow},
};

use sql_values::postgres::{
    BuiltinType, DateTruncField, ExtractField, Float8Error, IntegerType, PgArray, PgFloat8,
    PgNumeric, PgTimeZone, PgValue,
};
use sqlparser::ast::{Array, BinaryOperator, CaseWhen, Expr, Function, FunctionArguments, Query};
use sqlstate::pg;

use super::{
    super::{
        context::{Builtin, Callee, CalleeKind, Context, NullInput, Rows},
        domain::{Evaluation, Interval, Outcomes, Unlisted, Values},
        scalar::{self, CollationMismatch, Derived, ScalarType, TextRules, Type},
        support, syntax,
    },
    State,
    fold::{self, Compared, RowKinds, comparison_evals},
    forward,
};
use crate::{
    QueryEvaluation, Raises,
    raises::{Errors, Parsing},
};

/// The forward evaluation of a function call.
#[inline(never)]
pub(super) fn call<C: Context>(
    state: &mut State<'_, C>,
    function: &Function,
) -> Result<Evaluation<C::Type>, C::Error> {
    let arguments = match &function.args {
        FunctionArguments::List(list) => list.args.as_slice(),
        _ => &[],
    };
    let mut argument_evaluations: Vec<Evaluation<C::Type>> = Vec::new();
    let mut expressions: Vec<&Expr> = Vec::with_capacity(arguments.len());
    for argument in arguments {
        let Some(argument) = syntax::argument_expression(argument) else {
            argument_evaluations.push(Evaluation::impossible(None));
            continue;
        };
        let evaluation = forward(state, argument)?;
        argument_evaluations.push(evaluation);
        expressions.push(argument);
    }
    // A keyword the parser reads as a call without an argument list, such as
    // `current_user`, is the dialect's to recognise as well, as is `now()`.
    if function.over.is_none()
        && let Some(name) = support::simple_name(&function.name)
        && let Some(evaluation) =
            state.dialect.named_call(&name, &argument_evaluations, state.context)
    {
        return Ok(evaluation);
    }
    let callees = state.context.callees(function)?;
    if callees.is_empty()
        && function.over.is_none()
        && expressions.len() == argument_evaluations.len()
        && let Some(name) = support::simple_name(&function.name)
        && let Some(evaluation) =
            state.dialect.undeclared_call(&name, &argument_evaluations, state.context)
    {
        return Ok(evaluation);
    }
    // A row constructor keeps the collation of each field apart.
    let collation = if support::row_call(state.dialect, function).is_some() {
        state.row_collation(&argument_evaluations).admitted()
    } else {
        state.derived_collation(&argument_evaluations)
    };
    if function.over.is_none()
        && expressions.len() == argument_evaluations.len()
        && state.dialect.strict_operators_raise_with_operands()
        && !argument_evaluations.iter().any(Evaluation::is_impossible)
    {
        for (raising, argument) in argument_evaluations.iter().enumerate() {
            if argument.always_raises()
                && raises_with_argument(
                    state.context,
                    &callees,
                    &expressions,
                    &argument_evaluations,
                    raising,
                )?
            {
                let returns = callees.first().and_then(|callee| callee.returns.clone());
                let raises: Errors = argument_evaluations.iter().map(Evaluation::errors).collect();
                return Ok(Evaluation::failing(returns, raises)
                    .with_derived_collation(collation, state.context));
            }
        }
    }
    resolved_callees(
        state.context,
        &callees,
        &argument_evaluations,
        function.over.is_some(),
        collation,
    )
}

/// Whether a call of `callees` always raises once the argument at `raising`
/// does. The planner skips that argument only where it inlines the body or
/// folds a strict call to `NULL` over another argument first.
pub(super) fn raises_with_argument<C: Context>(
    context: &mut C,
    callees: &[Callee<C::Type>],
    arguments: &[&Expr],
    evaluations: &[Evaluation<C::Type>],
    raising: usize,
) -> Result<bool, C::Error> {
    if callees.is_empty()
        || callees.iter().any(|callee| {
            callee.kind != CalleeKind::Normal || callee.inlinable || callee.returns_set
        })
    {
        return Ok(false);
    }
    if callees.iter().all(|callee| callee.null_input != NullInput::Strict) {
        return Ok(true);
    }
    for (position, (other, evaluation)) in arguments.iter().zip(evaluations).enumerate() {
        if position != raising
            && evaluation.may_be_null()
            && !fold::raise_settles(context, arguments[raising], other)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The evaluation of a call of `callees` over `argument_evaluations`, under
/// the `collation` they derive.
pub(super) fn resolved_callees<C: Context>(
    context: &mut C,
    callees: &[Callee<C::Type>],
    argument_evaluations: &[Evaluation<C::Type>],
    window: bool,
    collation: Derived,
) -> Result<Evaluation<C::Type>, C::Error> {
    let mut evaluation = callee_values(context, callees, argument_evaluations, window)?;
    if let Some(builtin) = callees.first().and_then(|callee| callee.builtin)
        && callees.iter().all(|callee| callee.builtin == Some(builtin))
    {
        evaluation =
            crate::postgres::numeric_call_scale(builtin, argument_evaluations, evaluation, context);
    }
    Ok(evaluation.with_derived_collation(collation, context))
}

fn callee_values<C: Context>(
    context: &mut C,
    callees: &[Callee<C::Type>],
    argument_evaluations: &[Evaluation<C::Type>],
    window: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    let arguments_raise: Errors = argument_evaluations.iter().map(Evaluation::errors).collect();
    // A call no known function answers may name none at all.
    if callees.is_empty() {
        return Ok(Evaluation::unknown(None).with_errors(Raises::Any));
    }
    let returns = callees.first().and_then(|callee| callee.returns.clone());
    if window
        || callees
            .iter()
            .any(|callee| matches!(callee.kind, CalleeKind::Aggregate | CalleeKind::Window))
    {
        let count = callees
            .iter()
            .all(|callee| callee.builtin.is_some_and(|builtin| builtin == Builtin::Count));
        let raises = arguments_raise
            | callees
                .iter()
                .map(|callee| callee_raises(callee, Errors::default()))
                .collect::<Errors>();
        return Ok(Evaluation::reading(returns, !count, raises, Values::Unlisted(Unlisted::any())));
    }
    let mut null = false;
    // The result is forced `NULL` only when every callee the call may reach
    // answers `NULL` for the `NULL` input.
    let mut forced_null = true;
    for callee in callees {
        let nulling = |test| nulling_argument(&callee.null_input, argument_evaluations, test);
        forced_null &= nulling(Evaluation::is_always_null);
        null |= nulling(Evaluation::may_be_null)
            || callee.nulls_on_non_null_arguments(argument_evaluations.len());
        if callee.builtin == Some(Builtin::ConcatWs) {
            null |= argument_evaluations.first().is_some_and(Evaluation::may_be_null);
        }
    }
    if forced_null {
        // A strict callee does not run on a `NULL` argument.
        let raises = callees
            .iter()
            .filter(|callee| callee.null_input != NullInput::Strict)
            .map(|callee| callee_raises(callee, Errors::default()))
            .collect::<Errors>();
        return Ok(Evaluation::null(returns).with_errors(arguments_raise | raises));
    }
    let mut evaluation = Evaluation::reading(
        returns,
        null,
        arguments_raise.clone(),
        Values::Unlisted(Unlisted::any()),
    );
    let mut folded_raises = Errors::default();
    // The values fold only when every callee is the same builtin.
    let first_builtin = callees.first().and_then(|callee| callee.builtin);
    if !window
        && first_builtin
            .is_some_and(|first| callees.iter().all(|callee| callee.builtin == Some(first)))
        && let Some(builtin) = first_builtin
        && let Some(folded) =
            fold_builtin(builtin, argument_evaluations, evaluation.ty().cloned(), context)
    {
        folded_raises = folded.errors();
        evaluation = folded.with_errors(arguments_raise.clone() | folded_raises.clone());
    }
    if let [callee] = callees {
        return refine_callee(
            context,
            callee,
            argument_evaluations,
            evaluation,
            arguments_raise,
            folded_raises,
        );
    }
    let mut refinements: Option<Evaluation<C::Type>> = None;
    for callee in callees {
        let refined = refine_callee(
            context,
            callee,
            argument_evaluations,
            evaluation.clone(),
            arguments_raise.clone(),
            folded_raises.clone(),
        )?;
        refinements = Some(match refinements {
            Some(joined) => joined.join(&refined),
            None => refined,
        });
    }
    Ok(refinements.unwrap_or(evaluation))
}

fn refine_callee<C: Context>(
    context: &mut C,
    callee: &Callee<C::Type>,
    arguments: &[Evaluation<C::Type>],
    mut evaluation: Evaluation<C::Type>,
    arguments_raise: Errors,
    folded_raises: Errors,
) -> Result<Evaluation<C::Type>, C::Error> {
    let mut raises = callee_raises(callee, folded_raises);
    if let Some(body) = context.evaluate_body(callee, arguments)? {
        let null = body.may_be_null()
            || nulling_argument(&callee.null_input, arguments, Evaluation::may_be_null);
        raises = raises.meet(body.errors());
        evaluation = evaluation.meet(&body).with_null(null);
    }
    Ok(evaluation.with_errors(arguments_raise | raises))
}

/// The errors running `callee` may raise, a folding builtin's only those its
/// fold raises.
fn callee_raises<Handle: Clone + Ord + Debug>(callee: &Callee<Handle>, folded: Errors) -> Errors {
    if !callee.error {
        Errors::default()
    } else if callee.builtin.is_none_or(|builtin| !builtin.folds()) {
        Raises::Any.into()
    } else {
        folded
    }
}

/// Whether an argument the callee answers `NULL` for passes `test`.
fn nulling_argument<Handle: Clone + Ord + Debug>(
    null_input: &NullInput,
    arguments: &[Evaluation<Handle>],
    test: fn(&Evaluation<Handle>) -> bool,
) -> bool {
    arguments
        .iter()
        .enumerate()
        .any(|(position, argument)| null_input.nulls_at(position) && test(argument))
}

/// The folds of the builtins the core recognises, `None` where the values
/// stay unknown.
pub(crate) fn fold_builtin<C: Context>(
    builtin: Builtin,
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    match builtin {
        Builtin::Count => {
            Some(Evaluation::new(
                returns,
                false,
                Raises::Never,
                Values::Unlisted(Unlisted {
                    excluded: BTreeSet::new(),
                    numbers: Interval {
                        low: Bound::Included(PgNumeric::from(0)),
                        high: Bound::Unbounded,
                    },
                    length: Interval::unbounded(),
                }),
            ))
        }
        Builtin::Length => fold_length(arguments, returns, false, context),
        Builtin::OctetLength => fold_length(arguments, returns, true, context),
        Builtin::Lower | Builtin::Upper => {
            fold_case(builtin, arguments, context).map(|folded| folded.with_type(returns))
        }
        Builtin::Btrim => fold_btrim(arguments).map(|folded| folded.with_type(returns)),
        Builtin::Abs if scalar::is_double_precision(returns.as_ref(), context) => {
            fold_float8(arguments, returns, |value| Ok(value.abs()), Raises::Never, context)
        }
        Builtin::Abs => fold_abs(arguments, returns, context),
        Builtin::Concat => fold_concat(arguments).map(|folded| folded.with_type(returns)),
        Builtin::ConcatWs => fold_concat_ws(arguments, returns),
        Builtin::NumNonnulls | Builtin::NumNulls => {
            Some(fold_null_count(builtin == Builtin::NumNulls, arguments, returns))
        }
        Builtin::StringToArray => fold_string_to_array(arguments, returns),
        Builtin::Mod => fold_mod(arguments, returns, context),
        Builtin::Sign if scalar::is_double_precision(returns.as_ref(), context) => {
            fold_float8(arguments, returns, |value| Ok(value.sign()), Raises::Never, context)
        }
        Builtin::Sign => fold_sign(arguments, returns, context),
        Builtin::Extract => fold_extract(arguments, returns, context),
        Builtin::Cardinality
        | Builtin::ArrayLength
        | Builtin::ArrayLower
        | Builtin::ArrayUpper
        | Builtin::ArrayNdims => fold_array_size(builtin, arguments, returns, context),
        Builtin::DateTrunc => fold_date_trunc(arguments, returns, context),
        Builtin::Left | Builtin::Right => fold_left_right(builtin, arguments, returns, context),
        Builtin::Substring => fold_substring(arguments, returns),
        Builtin::Strpos | Builtin::StartsWith | Builtin::Replace => {
            fold_text_search(builtin, arguments, returns)
        }
        Builtin::Round | Builtin::Trunc
            if arguments.len() == 1 && scalar::is_double_precision(returns.as_ref(), context) =>
        {
            let operation =
                if builtin == Builtin::Round { PgFloat8::round } else { PgFloat8::trunc };
            fold_float8(arguments, returns, |value| Ok(operation(value)), Raises::Never, context)
        }
        Builtin::Round => fold_round(arguments, returns, false, context),
        Builtin::Trunc => fold_round(arguments, returns, true, context),
        Builtin::Ceil | Builtin::Floor
            if scalar::is_double_precision(returns.as_ref(), context) =>
        {
            let operation = if builtin == Builtin::Ceil { PgFloat8::ceil } else { PgFloat8::floor };
            fold_float8(arguments, returns, |value| Ok(operation(value)), Raises::Never, context)
        }
        Builtin::Ceil | Builtin::Floor => fold_whole(builtin, arguments, returns, context),
        Builtin::Sqrt if scalar::is_double_precision(returns.as_ref(), context) => {
            let negative = Raises::Only(pg::INVALID_ARGUMENT_FOR_POWER_FUNCTION);
            fold_float8(arguments, returns, PgFloat8::checked_sqrt, negative, context)
        }
        Builtin::Sqrt => fold_numeric_sqrt(arguments, returns, context),
        // A constructor answers a finite value or raises, and `to_timestamp`
        // of an epoch keeps its infinity.
        Builtin::MakeDate | Builtin::MakeTimestamp => {
            let values =
                Values::Unlisted(Unlisted::finite(returns.as_ref().and_then(Type::builtin)));
            Some(unsettled_call(returns, arguments, values))
        }
        Builtin::ToTimestamp => {
            let operands: Vec<&Evaluation<C::Type>> = arguments.iter().take(1).collect();
            let values = Values::Unlisted(Unlisted::over(returns.as_ref(), &operands));
            Some(unsettled_call(returns, arguments, values))
        }
        Builtin::Min | Builtin::Max | Builtin::Avg | Builtin::Sum | Builtin::Power => None,
    }
}

/// Whether [`fold_builtin`] answers one value, `NULL` or a raise whenever each
/// argument is one value it admits, a `NULL` one included where `reads_null`.
pub(crate) fn builtin_settles<C: Context>(
    builtin: Builtin,
    arguments: &[Evaluation<C::Type>],
    returns: Option<&Type<C::Type>>,
    reads_null: bool,
    context: &C,
) -> bool {
    let exact = |argument: &Evaluation<C::Type>| {
        matches!(argument.scalar(context), ScalarType::Integer(_) | ScalarType::Numeric)
    };
    let number = |argument: &Evaluation<C::Type>| {
        exact(argument) || scalar::is_double_precision(argument.ty(), context)
    };
    let text = |argument: &Evaluation<C::Type>| {
        matches!(argument.scalar(context), ScalarType::Text(_) | ScalarType::UnknownLiteral)
    };
    // A `double precision` prints through `extra_float_digits`.
    let printed = |argument: &Evaluation<C::Type>| {
        text(argument)
            || matches!(
                argument.scalar(context),
                ScalarType::Integer(_) | ScalarType::Numeric | ScalarType::Boolean
            )
    };
    // The count and position parameters take an `integer`.
    let count = |argument: &Evaluation<C::Type>| {
        matches!(
            argument.scalar(context),
            ScalarType::Integer(IntegerType::Smallint | IntegerType::Integer)
        )
    };
    let float = scalar::is_double_precision(returns, context);
    let numeric = returns.map(|ty| ty.scalar(context)) == Some(ScalarType::Numeric);
    let identity = TextRules::derived(arguments.iter().map(Evaluation::collation))
        .rules
        .is_none_or(|rules| rules.identity_equality);
    // Only these folds read a `NULL` argument a strict callee never runs on.
    let null_read = matches!(
        builtin,
        Builtin::Concat
            | Builtin::ConcatWs
            | Builtin::StringToArray
            | Builtin::NumNonnulls
            | Builtin::NumNulls
    );
    if reads_null && !null_read {
        return false;
    }
    match (builtin, arguments) {
        (Builtin::Abs, [argument]) => {
            if float {
                number(argument)
            } else {
                let integer = matches!(argument.scalar(context), ScalarType::Integer(_));
                exact(argument)
                    && (numeric
                        || (integer
                            && returns.map(|ty| ty.scalar(context))
                                == Some(argument.scalar(context))))
            }
        }
        (
            Builtin::Ceil | Builtin::Floor | Builtin::Sign | Builtin::Round | Builtin::Trunc,
            [argument],
        ) => {
            if float {
                number(argument)
            } else {
                numeric && exact(argument)
            }
        }
        (Builtin::Sqrt, [argument]) => float && number(argument),
        (Builtin::Round | Builtin::Trunc, [value, scale]) => {
            numeric && exact(value) && count(scale)
        }
        (Builtin::Mod, [left, right]) => exact(left) && exact(right),
        (Builtin::Length | Builtin::OctetLength, [argument]) => text_argument(argument, context),
        (Builtin::Lower | Builtin::Upper, [argument]) => {
            matches!(argument.scalar(context), ScalarType::Text(rules) if rules.byte_order)
        }
        (Builtin::Btrim, [_] | [_, _])
        | (Builtin::StringToArray, [_, _] | [_, _, _])
        | (Builtin::Strpos | Builtin::StartsWith, [_, _])
        | (Builtin::Replace, [_, _, _]) => {
            (builtin == Builtin::Btrim || identity) && arguments.iter().all(text)
        }
        (Builtin::Concat, _) | (Builtin::ConcatWs, [_, ..]) => arguments.iter().all(printed),
        (Builtin::NumNonnulls | Builtin::NumNulls, _) => true,
        (Builtin::Left | Builtin::Right | Builtin::Substring, [string, start]) => {
            text(string) && count(start)
        }
        (Builtin::Substring, [string, start, length]) => {
            text(string) && count(start) && count(length)
        }
        _ => false,
    }
}

/// The fold of a `double precision` function of one argument, read as
/// `double precision` first. A non-constant argument may raise where it is
/// `numeric`, past the `double precision` range, or untyped, whose read may be
/// refused, and with what the function `refuses` of a value of its own, as
/// `sqrt` refuses a negative one.
fn fold_float8<C: Context>(
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    operation: impl Fn(PgFloat8) -> Result<PgFloat8, Float8Error>,
    refuses: Raises,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let [argument] = arguments else {
        return None;
    };
    let unknown = |returns, raises| {
        Evaluation::new(returns, argument.may_be_null(), raises, Values::Unlisted(Unlisted::any()))
    };
    let Some(datum) = argument.constant() else {
        let read_raises = match argument.scalar(context) {
            ScalarType::Numeric => Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE),
            ScalarType::UnknownLiteral | ScalarType::Unknown => Raises::Any,
            _ => Raises::Never,
        };
        let raises = refuses | read_raises;
        return raises.may_raise().then(|| unknown(returns, raises));
    };
    match scalar::float8(datum, argument.ty(), context) {
        Ok(value) => {
            Some(match operation(value) {
                Ok(result) => Evaluation::known(PgValue::Float8(result), returns),
                Err(error) => raised(returns, error.sqlstate(), error),
            })
        }
        Err(Some(errors)) => Some(Evaluation::failing(returns, errors)),
        Err(None) => Some(unknown(returns, Raises::Any)),
    }
}

/// The `numeric` `sqrt`, whose values stay unknown. It refuses a negative
/// argument, `-Infinity` included, and the read of another type's argument
/// may be refused.
fn fold_numeric_sqrt<C: Context>(
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let argument = arguments.first()?;
    let negative = pg::INVALID_ARGUMENT_FOR_POWER_FUNCTION;
    if let Some(number) = argument.constant().and_then(PgValue::as_numeric) {
        return Some(if number.is_negative() {
            raised(returns, negative, "cannot take square root of a negative number")
        } else {
            Evaluation::new(returns, false, Raises::Never, Values::Unlisted(Unlisted::any()))
        });
    }
    let read = match argument.scalar(context) {
        ScalarType::Numeric | ScalarType::Integer(_) => Raises::Never,
        _ => Raises::Any,
    };
    let may_be_negative = match support::number_bounds(argument.values()).low {
        Bound::Included(low) | Bound::Excluded(low) => low.is_negative(),
        Bound::Unbounded => true,
    };
    let raises = read | Raises::Only(negative).when(may_be_negative);
    Some(Evaluation::new(
        returns,
        argument.may_be_null(),
        raises,
        Values::Unlisted(Unlisted::any()),
    ))
}

/// Whether a `length` argument holds text or a not-yet-typed literal.
fn text_argument<C: Context>(evaluation: &Evaluation<C::Type>, context: &C) -> bool {
    let scalar = evaluation.scalar(context);
    scalar.is_text()
        || scalar == ScalarType::UnknownLiteral
        || matches!(
            evaluation.ty().and_then(|ty| ty.base(context).builtin()),
            Some(BuiltinType::Bpchar(_))
        )
}

/// The `length` and `octet_length` folds, counting bytes instead of
/// characters when `bytes`.
fn fold_length<C: Context>(
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    bytes: bool,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let argument = arguments.first()?;
    if !text_argument(argument, context) {
        return None;
    }
    let count = single_value(argument).and_then(|value| {
        if let PgValue::Bpchar(character) = &value {
            let count =
                if bytes { character.as_str().len() } else { character.as_text().chars().count() };
            return u64::try_from(count).ok();
        }
        if bytes {
            value.as_text().and_then(|text| u64::try_from(text.len()).ok())
        } else {
            crate::scalar::text_length(&value)
        }
    });
    match count {
        Some(count) => Some(Evaluation::known(PgValue::Integer(integer_of(count)), returns)),
        None => length_interval(argument, returns, bytes),
    }
}

/// The `lower` and `upper` fold on a byte-order text argument.
fn fold_case<C: Context>(
    builtin: Builtin,
    arguments: &[Evaluation<C::Type>],
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let ScalarType::Text(rules) = argument_type(arguments, context)? else {
        return None;
    };
    if !rules.byte_order {
        return None;
    }
    let text = single_text(&arguments[0])?;
    let mapped: String = text
        .chars()
        .map(|ch| {
            match builtin {
                Builtin::Lower => ch.to_ascii_lowercase(),
                _ => ch.to_ascii_uppercase(),
            }
        })
        .collect();
    Some(
        Evaluation::known(PgValue::Text(mapped), arguments[0].ty().cloned())
            .with_collation(arguments[0].collation()),
    )
}

/// The `btrim` fold of a constant text argument.
fn fold_btrim<Handle: Clone + Ord + Debug>(
    arguments: &[Evaluation<Handle>],
) -> Option<Evaluation<Handle>> {
    let text = single_text(&arguments[0])?;
    let characters = match arguments.get(1) {
        Some(set) => single_text(set)?,
        None => String::from(" "),
    };
    let set: Vec<char> = characters.chars().collect();
    let trimmed = {
        let mut chars: Vec<char> = text.chars().collect();
        while let Some(last) = chars.last()
            && set.contains(last)
        {
            chars.pop();
        }
        let front = chars.iter().position(|ch| !set.contains(ch)).unwrap_or(0);
        chars[front..].iter().copied().collect()
    };
    Some(Evaluation::known(PgValue::Text(trimmed), Type::Builtin(BuiltinType::Text)))
}

/// The `abs` fold of a single listed value.
fn fold_abs<C: Context>(
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let argument = arguments.first()?;
    // An untyped literal is read through a number type's input, which may
    // refuse it.
    if argument.scalar(context) == ScalarType::UnknownLiteral {
        return Some(Evaluation::new(
            returns,
            argument.may_be_null(),
            Raises::Any,
            Values::Unlisted(Unlisted::any()),
        ));
    }
    let Some(datum) = single_value(argument) else {
        // The absolute of the type's minimum is past its range.
        let ScalarType::Integer(integer) = argument.scalar(context) else { return None };
        let minimum = PgNumeric::from(*integer.range().start());
        let raises = argument.number_range().contains(&minimum);
        return raises.then(|| {
            Evaluation::new(
                returns,
                argument.may_be_null(),
                Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE),
                Values::Unlisted(Unlisted::any()),
            )
        });
    };
    match datum {
        PgValue::Integer(value) => {
            // The absolute of the type's or `i64` minimum is past its range.
            if value == i64::MIN
                || matches!(
                    argument.scalar(context),
                    ScalarType::Integer(integer) if value == *integer.range().start()
                )
            {
                let message = crate::refusal::out_of_range(argument.scalar(context));
                return Some(Evaluation::failing(
                    returns,
                    Errors::new(pg::NUMERIC_VALUE_OUT_OF_RANGE, message),
                ));
            }
            Some(Evaluation::known(PgValue::Integer(value.abs()), returns))
        }
        PgValue::Numeric(numeric) => {
            Some(Evaluation::known(PgValue::Numeric(numeric.abs()), returns))
        }
        _ => None,
    }
}

/// The `round` and `trunc` folds of a numeric argument, toward zero when
/// `truncating`.
fn fold_round<C: Context>(
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    truncating: bool,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    // Only a `numeric` result folds here.
    if returns.as_ref().map(|ty| ty.scalar(context)) != Some(ScalarType::Numeric) {
        return None;
    }
    let (value, scale) = match arguments {
        [value] => (value, None),
        [value, scale] => (value, Some(scale)),
        _ => return None,
    };
    let null = value.may_be_null() || scale.is_some_and(Evaluation::may_be_null);
    // An untyped literal is read through a type's input, which may refuse it.
    if value.scalar(context) == ScalarType::UnknownLiteral
        || scale.is_some_and(|scale| scale.scalar(context) == ScalarType::UnknownLiteral)
    {
        return Some(Evaluation::new(
            returns,
            null,
            Raises::Any,
            Values::Unlisted(Unlisted::any()),
        ));
    }
    let (numeric, carries) = match single_value(value) {
        Some(PgValue::Numeric(numeric)) => (numeric, true),
        Some(PgValue::Integer(integer)) => (PgNumeric::from(integer), false),
        Some(_) => return None,
        None => {
            // A non-constant numeric may round past storage, an integer never
            // does.
            return match (truncating, value.scalar(context)) {
                (false, ScalarType::Numeric) => {
                    Some(Evaluation::new(
                        returns,
                        null,
                        Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE),
                        Values::Unlisted(Unlisted::any()),
                    ))
                }
                _ => None,
            };
        }
    };
    let scale = match scale {
        None => 0,
        Some(scale) => {
            match single_value(scale) {
                Some(PgValue::Integer(scale)) => {
                    match i32::try_from(scale) {
                        Ok(scale) => scale,
                        // A scale outside `i32` cannot reach `round(numeric,
                        // integer)`.
                        Err(_) => return None,
                    }
                }
                Some(_) => return None,
                None => {
                    // Only a constant numeric may round past storage at an
                    // unknown scale.
                    return match (truncating, carries) {
                        (false, true) => {
                            Some(Evaluation::new(
                                returns,
                                null,
                                Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE),
                                Values::Unlisted(Unlisted::any()),
                            ))
                        }
                        _ => None,
                    };
                }
            }
        }
    };
    if truncating {
        return Some(Evaluation::known(PgValue::Numeric(numeric.trunc(scale)), returns));
    }
    match numeric.round(scale) {
        Ok(rounded) => Some(Evaluation::known(PgValue::Numeric(rounded), returns)),
        // Rounding up carried past what PostgreSQL stores.
        Err(error) => Some(raised(returns, error.sqlstate(), error)),
    }
}

/// The `ceil` and `floor` folds of a single numeric argument.
fn fold_whole<C: Context>(
    builtin: Builtin,
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let [argument] = arguments else {
        return None;
    };
    if returns.as_ref().map(|ty| ty.scalar(context)) != Some(ScalarType::Numeric) {
        return None;
    }
    // An untyped literal is read through the numeric input, which may
    // refuse it.
    if argument.scalar(context) == ScalarType::UnknownLiteral {
        return Some(Evaluation::new(
            returns,
            argument.may_be_null(),
            Raises::Any,
            Values::Unlisted(Unlisted::any()),
        ));
    }
    let Some(datum) = single_value(argument) else {
        // An integer is already whole, so it never carries past the range.
        if matches!(argument.scalar(context), ScalarType::Integer(_)) {
            return None;
        }
        return Some(Evaluation::new(
            returns,
            argument.may_be_null(),
            Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE),
            Values::Unlisted(Unlisted::any()),
        ));
    };
    let numeric = match datum {
        PgValue::Numeric(numeric) => numeric,
        PgValue::Integer(integer) => PgNumeric::from(integer),
        _ => return None,
    };
    let whole = match builtin {
        Builtin::Ceil => numeric.ceil(),
        _ => numeric.floor(),
    };
    match whole {
        Ok(whole) => Some(Evaluation::known(PgValue::Numeric(whole), returns)),
        Err(error) => Some(raised(returns, error.sqlstate(), error)),
    }
}

/// The `concat` fold of constant arguments.
fn fold_concat<Handle: Clone + Ord + Debug>(
    arguments: &[Evaluation<Handle>],
) -> Option<Evaluation<Handle>> {
    let mut out = String::new();
    for argument in arguments {
        if argument.is_always_null() {
            continue;
        }
        let value = single_value(argument)?;
        write!(out, "{}", value.output()?).ok()?;
    }
    Some(Evaluation::known(PgValue::Text(out), Type::Builtin(BuiltinType::Text)))
}

/// The `concat_ws` fold of constant arguments.
fn fold_concat_ws<Handle: Clone + Ord + Debug>(
    arguments: &[Evaluation<Handle>],
    returns: Option<Type<Handle>>,
) -> Option<Evaluation<Handle>> {
    let separator = arguments.first()?;
    if separator.is_always_null() {
        return Some(Evaluation::null(returns));
    }
    let separator_value = single_value(separator)?;
    let separator = separator_value.output()?;
    let mut out = String::new();
    let mut first = true;
    for argument in arguments.iter().skip(1) {
        if argument.is_always_null() {
            continue;
        }
        let value = single_value(argument)?;
        let part = value.output()?;
        if first {
            write!(out, "{part}").ok()?;
        } else {
            write!(out, "{separator}{part}").ok()?;
        }
        first = false;
    }
    Some(Evaluation::known(PgValue::Text(out), returns))
}

/// The `string_to_array` fold of constant arguments. PostgreSQL finds the
/// delimiter and matches the `NULL` string under the input collation, so
/// the fold splits only under a collation that decides `=` by identity.
fn fold_string_to_array<Handle: Clone + Ord + Debug>(
    arguments: &[Evaluation<Handle>],
    returns: Option<Type<Handle>>,
) -> Option<Evaluation<Handle>> {
    let (string, delimiter, null_string) = match arguments {
        [string, delimiter] => (string, delimiter, None),
        [string, delimiter, null_string] => (string, delimiter, Some(null_string)),
        _ => return None,
    };
    if string.is_always_null() {
        return Some(Evaluation::null(returns));
    }
    let rules = TextRules::derived(arguments.iter().map(Evaluation::collation))
        .rules
        .unwrap_or(TextRules::DEFAULT);
    if !rules.identity_equality {
        return None;
    }
    let text = single_text(string)?;
    let optional_text = |argument: &Evaluation<Handle>| {
        if argument.is_always_null() { Some(None) } else { single_text(argument).map(Some) }
    };
    let delimiter = optional_text(delimiter)?;
    let null_string = match null_string {
        Some(null_string) => optional_text(null_string)?,
        None => None,
    };
    let element =
        |part: &str| (null_string.as_deref() != Some(part)).then(|| PgValue::Text(part.into()));
    let elements = if text.is_empty() {
        Vec::new()
    } else {
        match delimiter.as_deref() {
            None => {
                text.char_indices()
                    .map(|(start, character)| element(&text[start..start + character.len_utf8()]))
                    .collect()
            }
            Some("") => vec![element(&text)],
            Some(delimiter) => text.split(delimiter).map(element).collect(),
        }
    };
    Some(Evaluation::known(PgValue::Array(PgArray::new(elements)), returns).with_collation(rules))
}

/// The `mod` fold of two arguments, the reading of `%` under the
/// declared result type.
fn fold_mod<C: Context>(
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let [left, right] = arguments else {
        return None;
    };
    Some(
        crate::postgres::arithmetic(left, &BinaryOperator::Modulo, right, context)
            .with_type(returns),
    )
}

/// The `sign` fold of one argument where the context declares `numeric`.
/// `sign` never raises.
fn fold_sign<C: Context>(
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    if returns.as_ref().map(|ty| ty.scalar(context)) != Some(ScalarType::Numeric) {
        return None;
    }
    let [argument] = arguments else {
        return None;
    };
    // An untyped literal is read through a number type's input, which may
    // refuse it.
    if argument.scalar(context) == ScalarType::UnknownLiteral {
        return Some(Evaluation::new(
            returns,
            argument.may_be_null(),
            Raises::Any,
            Values::Unlisted(Unlisted::any()),
        ));
    }
    let datum = single_value(argument)?;
    let number = match datum {
        PgValue::Numeric(numeric) => numeric,
        PgValue::Integer(value) => PgNumeric::from(value),
        _ => return None,
    };
    let sign = if number.is_nan() {
        PgNumeric::NAN
    } else if number.is_zero() {
        PgNumeric::from(0)
    } else if number.is_negative() {
        PgNumeric::from(-1)
    } else {
        PgNumeric::from(1)
    };
    Some(Evaluation::known(PgValue::Numeric(sign), returns))
}

/// Which array-size answer the fold computes.
enum ArraySize {
    Cardinality,
    Ndims,
    Length,
    Lower,
    Upper,
}

/// The array-size folds over a constant array, `cardinality`,
/// `array_length`, `array_lower`, `array_upper` and `array_ndims`. None of
/// them raises, so an array the fold cannot read answers `None`, and a
/// dimension the array lacks answers `NULL`.
fn fold_array_size<C: Context>(
    builtin: Builtin,
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let size = match builtin {
        Builtin::Cardinality => ArraySize::Cardinality,
        Builtin::ArrayNdims => ArraySize::Ndims,
        Builtin::ArrayLength => ArraySize::Length,
        Builtin::ArrayLower => ArraySize::Lower,
        Builtin::ArrayUpper => ArraySize::Upper,
        _ => return None,
    };
    let (array_argument, dimension_argument) = match size {
        ArraySize::Cardinality | ArraySize::Ndims => (arguments.first()?, None),
        ArraySize::Length | ArraySize::Lower | ArraySize::Upper => {
            let [array_argument, dimension_argument] = arguments else {
                return None;
            };
            (array_argument, Some(dimension_argument))
        }
    };
    // An untyped literal is read through its type's input function, which
    // may refuse it.
    if array_argument.scalar(context) == ScalarType::UnknownLiteral {
        return Some(Evaluation::new(
            returns,
            array_argument.may_be_null() || dimension_argument.is_some_and(Evaluation::may_be_null),
            Raises::Any,
            Values::Unlisted(Unlisted::any()),
        ));
    }
    if let Some(dimension_argument) = dimension_argument
        && dimension_argument.scalar(context) == ScalarType::UnknownLiteral
    {
        return Some(Evaluation::new(
            returns,
            array_argument.may_be_null() || dimension_argument.may_be_null(),
            Raises::Any,
            Values::Unlisted(Unlisted::any()),
        ));
    }
    let PgValue::Array(array) = single_value(array_argument)? else {
        return None;
    };
    let extent = match dimension_argument {
        None => None,
        Some(dimension_argument) => {
            match single_value(dimension_argument) {
                Some(PgValue::Integer(dimension)) if dimension >= 1 => {
                    let Some(extent) = usize::try_from(dimension - 1)
                        .ok()
                        .and_then(|index| array.dims().get(index))
                    else {
                        return Some(Evaluation::null(returns));
                    };
                    Some(extent)
                }
                Some(PgValue::Integer(_)) => return Some(Evaluation::null(returns)),
                None | Some(_) => return None,
            }
        }
    };
    match size {
        ArraySize::Cardinality => {
            let count = i64::try_from(array.elements().len()).ok()?;
            Some(Evaluation::known(PgValue::Integer(count), returns))
        }
        ArraySize::Ndims => {
            match array.dims().len() {
                0 => Some(Evaluation::null(returns)),
                dimensions => {
                    let dimensions = i64::try_from(dimensions).ok()?;
                    Some(Evaluation::known(PgValue::Integer(dimensions), returns))
                }
            }
        }
        ArraySize::Length => {
            let length = i64::from(extent?.length());
            Some(Evaluation::known(PgValue::Integer(length), returns))
        }
        ArraySize::Lower => {
            let lower = i64::from(extent?.lower());
            Some(Evaluation::known(PgValue::Integer(lower), returns))
        }
        ArraySize::Upper => {
            let upper = i64::from(extent?.lower()) + i64::from(extent?.length()) - 1;
            Some(Evaluation::known(PgValue::Integer(upper), returns))
        }
    }
}

/// The `extract` fold of a constant field and source, the field read as the
/// unit PostgreSQL names and the source's type deciding which units it
/// supports. Only a `numeric` result folds to a value, and a recognized unit
/// never raises for a `timestamptz`, whose field reads through the session
/// `TimeZone`, which the evaluator does not read.
fn fold_extract<C: Context>(
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let [field, source] = arguments else {
        return None;
    };
    let nullable = field.may_be_null() || source.may_be_null();
    // Only a `numeric` result holds the field's value, which `PgValue` has
    // no floating-point variant for.
    if returns.as_ref().map(|ty| ty.scalar(context)) != Some(ScalarType::Numeric) {
        return Some(unknown_may_raise(returns, nullable));
    }
    // Any unit text may name a unit PostgreSQL does not recognize, and an
    // untyped literal is read through the `text` input, which may refuse it.
    let Some(text) = single_text(field) else {
        return Some(unknown_may_raise(returns, nullable));
    };
    let Some(unit) = ExtractField::parse(&text) else {
        return Some(Evaluation::raising(returns, Some(pg::INVALID_PARAMETER_VALUE)));
    };
    // The source's type decides which units it supports, and only a constant
    // source names one.
    let Some(source) = single_value(source) else {
        return Some(unknown_may_raise(returns, nullable));
    };
    let extracted = match source {
        PgValue::Date(date) => date.extract(unit),
        PgValue::Time(time) => time.extract(unit),
        PgValue::TimeTz(time) => time.extract(unit),
        PgValue::Timestamp(timestamp) => timestamp.extract(unit),
        PgValue::Interval(interval) => interval.extract(unit),
        // The field of a `timestamptz` reads through the session `TimeZone`,
        // which a recognized unit never raises for.
        PgValue::TimestampTz(_) => return None,
        _ => return Some(unknown_may_raise(returns, nullable)),
    };
    Some(match extracted {
        Ok(Some(number)) => Evaluation::known(PgValue::Numeric(number), returns),
        Ok(None) => Evaluation::null(returns),
        Err(error) => {
            let message = crate::refusal::extract(&error, &text);
            Evaluation::failing(returns, Errors::new(error.sqlstate(), message))
        }
    })
}

/// The evaluation of a call that raises `message` with `sqlstate`.
fn raised<Handle: Clone + Ord + Debug>(
    returns: Option<Type<Handle>>,
    sqlstate: sqlstate::SqlState,
    message: impl core::fmt::Display,
) -> Evaluation<Handle> {
    Evaluation::failing(returns, Errors::worded(sqlstate, message))
}

/// The evaluation of a call whose value stays unknown and which may raise.
fn unknown_may_raise<Handle: Clone + Ord + Debug>(
    returns: Option<Type<Handle>>,
    nullable: bool,
) -> Evaluation<Handle> {
    Evaluation::new(returns, nullable, Raises::Any, Values::Unlisted(Unlisted::any()))
}

/// The `date_trunc` fold of constant arguments, staying unknown where the
/// result reads the session `TimeZone` or an IANA zone.
fn fold_date_trunc<C: Context>(
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let (unit, source, zone) = match arguments {
        [unit, source] => (unit, source, None),
        [unit, source, zone] => (unit, source, Some(zone)),
        _ => return None,
    };
    // A finite source truncates to a finite value or raises.
    let open = Values::Unlisted(Unlisted::over(returns.as_ref(), &[source]));
    let Some(unit) = single_text(unit) else {
        return Some(unsettled_call(returns, arguments, open));
    };
    let Ok(field) = DateTruncField::parse(&unit) else {
        return Some(unsettled_call(returns, arguments, Values::none()));
    };
    // An untyped literal is read through an input function that may refuse it.
    if source.scalar(context) == ScalarType::UnknownLiteral {
        return Some(unsettled_call(returns, arguments, Values::Unlisted(Unlisted::any())));
    }
    let Some(datum) = single_value(source) else {
        return Some(unsettled_call(returns, arguments, open));
    };
    match (&datum, zone) {
        (PgValue::Timestamp(timestamp), None) => {
            match timestamp.date_trunc(field) {
                Ok(truncated) => Some(Evaluation::known(PgValue::Timestamp(truncated), returns)),
                Err(_) => Some(unsettled_call(returns, arguments, Values::none())),
            }
        }
        (PgValue::Interval(interval), None) => {
            match interval.date_trunc(field) {
                Ok(truncated) => Some(Evaluation::known(PgValue::Interval(truncated), returns)),
                Err(_) => Some(unsettled_call(returns, arguments, Values::none())),
            }
        }
        (PgValue::TimestampTz(instant), Some(zone)) => {
            let Some(zone) = single_text(zone) else {
                return Some(unsettled_call(returns, arguments, open));
            };
            // An IANA zone reads only under the `tzdb` feature of `sql-values`.
            let Ok(zone) = PgTimeZone::parse(&zone) else {
                return Some(unsettled_call(returns, arguments, open));
            };
            match instant.date_trunc(field, &zone) {
                Ok(truncated) => Some(Evaluation::known(PgValue::TimestampTz(truncated), returns)),
                Err(_) => Some(unsettled_call(returns, arguments, Values::none())),
            }
        }
        // A `timestamptz` or `date` source reads the session `TimeZone`.
        _ => Some(unsettled_call(returns, arguments, open)),
    }
}

/// The reading of a call that may raise over `values`.
fn unsettled_call<Handle: Clone + Ord + Debug>(
    returns: Option<Type<Handle>>,
    arguments: &[Evaluation<Handle>],
    values: Values,
) -> Evaluation<Handle> {
    // A strict call answers `NULL` for a `NULL` argument.
    Evaluation::new(returns, arguments.iter().any(Evaluation::may_be_null), Raises::Any, values)
}

/// The `left` and `right` folds of a constant text and count. A negative
/// count keeps all but the last characters of the text, and a count past
/// the length of the text keeps the whole text.
fn fold_left_right<C: Context>(
    builtin: Builtin,
    arguments: &[Evaluation<C::Type>],
    returns: Option<Type<C::Type>>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let [text, count] = arguments else {
        return None;
    };
    // An untyped quoted literal is read through the integer input, which
    // may refuse it.
    if count.scalar(context) == ScalarType::UnknownLiteral {
        return Some(Evaluation::new(
            returns,
            count.may_be_null(),
            Raises::Any,
            Values::Unlisted(Unlisted::any()),
        ));
    }
    let text = single_text(text)?;
    let count = match single_value(count)? {
        PgValue::Integer(count) => i32::try_from(count).ok()?,
        _ => return None,
    };
    let characters: Vec<char> = text.chars().collect();
    let length = characters.len();
    let count = i64::from(count);
    let kept = if count < 0 {
        // All but the last characters of the text, never past its start.
        length.saturating_sub(usize::try_from(-count).ok()?)
    } else {
        usize::try_from(count).ok()?.min(length)
    };
    let sliced: String = if builtin == Builtin::Left {
        characters[..kept].iter().copied().collect()
    } else {
        characters[length - kept..].iter().copied().collect()
    };
    Some(Evaluation::known(PgValue::Text(sliced), returns).with_collation(arguments[0].collation()))
}

/// The `substr` and `substring` folds over constant arguments. Characters
/// are numbered from 1. A start below 1 reads from the first character,
/// the slice runs up to but excluding `start + count`, and a negative
/// count raises.
fn fold_substring<Handle: Clone + Ord + Debug>(
    arguments: &[Evaluation<Handle>],
    returns: Option<Type<Handle>>,
) -> Option<Evaluation<Handle>> {
    let (text, start, count) = match arguments {
        [text, start] => (text, start, None),
        [text, start, count] => (text, start, Some(count)),
        _ => return None,
    };
    // The start and count parameters take integers. A constant that is not
    // an integer is the regular-expression overload's pattern, which may
    // not make a valid regular expression.
    for parameter in core::iter::once(start).chain(count) {
        if single_value(parameter).is_some_and(|value| !matches!(value, PgValue::Integer(_))) {
            return Some(Evaluation::new(
                returns,
                arguments.iter().any(Evaluation::may_be_null),
                Raises::Any,
                Values::Unlisted(Unlisted::any()),
            ));
        }
    }
    let count = match count {
        Some(count) => {
            match single_value(count) {
                // A constant negative count raises.
                Some(PgValue::Integer(count)) if count < 0 => {
                    return Some(raised(
                        returns,
                        pg::SUBSTRING_ERROR,
                        "negative substring length not allowed",
                    ));
                }
                Some(PgValue::Integer(count)) => Some(i64::from(i32::try_from(count).ok()?)),
                // A count that is not a constant may be negative, which raises.
                _ => {
                    return Some(Evaluation::new(
                        returns,
                        arguments.iter().any(Evaluation::may_be_null),
                        Raises::Only(pg::SUBSTRING_ERROR),
                        Values::Unlisted(Unlisted::any()),
                    ));
                }
            }
        }
        None => None,
    };
    // The text and the start fold only as constants. A start past the
    // `integer` range cannot reach the parameter, and nothing else about
    // the call raises.
    let (Some(text), Some(PgValue::Integer(start))) = (single_text(text), single_value(start))
    else {
        return None;
    };
    let start = i64::from(i32::try_from(start).ok()?);
    let characters: Vec<char> = text.chars().collect();
    let length = i64::try_from(characters.len()).unwrap_or(i64::MAX);
    // The characters numbered from `max(start, 1)` up to but excluding
    // `start + count`, or to the end without a count.
    let first = start.max(1) - 1;
    let end = count.map_or(length, |count| (start + count - 1).min(length));
    let sliced: String = if end > first {
        let first = usize::try_from(first).ok()?;
        let end = usize::try_from(end).ok()?;
        characters[first..end].iter().copied().collect()
    } else {
        String::new()
    };
    Some(Evaluation::known(PgValue::Text(sliced), returns).with_collation(arguments[0].collation()))
}

/// The `strpos`, `position`, `starts_with` and `replace` folds of constant
/// text arguments. PostgreSQL matches under the input collation, so the fold
/// answers only under a collation that decides `=` by identity, and under
/// any other answers an unknown value that may raise, where PostgreSQL may
/// refuse the call.
fn fold_text_search<Handle: Clone + Ord + Debug>(
    builtin: Builtin,
    arguments: &[Evaluation<Handle>],
    returns: Option<Type<Handle>>,
) -> Option<Evaluation<Handle>> {
    let rules = TextRules::derived(arguments.iter().map(Evaluation::collation))
        .rules
        .unwrap_or(TextRules::DEFAULT);
    if !rules.identity_equality {
        return Some(Evaluation::new(
            returns,
            arguments.iter().any(Evaluation::may_be_null),
            Raises::Any,
            Values::Unlisted(Unlisted::any()),
        ));
    }
    match (builtin, arguments) {
        (Builtin::Strpos, [text, needle]) => {
            let (text, needle) = (single_text(text)?, single_text(needle)?);
            let position =
                text.find(&needle).map_or(0, |offset| text[..offset].chars().count() + 1);
            // The declared result is an `integer`, and a position past its
            // range cannot occur in PostgreSQL.
            let position = i32::try_from(position).ok()?;
            Some(Evaluation::known(PgValue::Integer(i64::from(position)), returns))
        }
        (Builtin::StartsWith, [text, prefix]) => {
            let (text, prefix) = (single_text(text)?, single_text(prefix)?);
            Some(Evaluation::known(PgValue::Boolean(text.starts_with(&prefix)), returns))
        }
        (Builtin::Replace, [text, search, replacement]) => {
            let (text, search, replacement) =
                (single_text(text)?, single_text(search)?, single_text(replacement)?);
            let replaced =
                if search.is_empty() { text } else { text.replace(&search, &replacement) };
            Some(
                Evaluation::known(PgValue::Text(replaced), returns)
                    .with_collation(arguments[0].collation()),
            )
        }
        _ => None,
    }
}

/// The one value an evaluation always takes.
fn single_value<Handle: Clone + Ord + Debug>(evaluation: &Evaluation<Handle>) -> Option<PgValue> {
    evaluation.constant().cloned()
}

/// The type that holds the values of both `ty` and `branch`, and whether an
/// engine may refuse to join them.
pub(super) fn joined_type<C: Context>(
    ty: Option<&Type<C::Type>>,
    branch: Option<&Type<C::Type>>,
    context: &C,
) -> (Option<Type<C::Type>>, bool) {
    let scalar = ty.map_or(ScalarType::Unknown, |ty| ty.scalar(context));
    let branch_scalar = branch.map_or(ScalarType::Unknown, |ty| ty.scalar(context));
    let number = |scalar: ScalarType| scalar.is_number() || scalar == ScalarType::Float;
    if ty == branch || (branch_scalar.is_untyped() && scalar != ScalarType::Unknown) {
        (ty.cloned(), false)
    } else if scalar.is_untyped() {
        (branch.cloned(), false)
    } else if matches!(
        (ty, branch),
        (
            Some(Type::Builtin(BuiltinType::NumericArray(_))),
            Some(Type::Builtin(BuiltinType::NumericArray(_)))
        )
    ) {
        (Some(Type::Builtin(BuiltinType::NumericArray(None))), false)
    } else if number(scalar) && number(branch_scalar) {
        // An integer or a `numeric` converts to `real` implicitly, so a join
        // keeps the float type that arithmetic would widen.
        let joined = match (scalar, branch_scalar) {
            (ScalarType::Float, number) if number.is_number() => ty.cloned(),
            (number, ScalarType::Float) if number.is_number() => branch.cloned(),
            _ => super::fold::arithmetic_type(ty, branch, context),
        };
        (joined, false)
    } else if let Some(joined) = ty
        .and_then(Type::builtin)
        .zip(branch.and_then(Type::builtin))
        .and_then(|(left, right)| super::fold::datetime_common(left, right))
    {
        (Some(Type::Builtin(joined)), false)
    } else if let (Some(left), Some(right)) = (ty, branch)
        && [left, right].iter().all(|side| crate::postgres::string_type(side, context).is_some())
        && let Some(joined) = crate::postgres::common_type(left, right, context)
    {
        joined
    } else {
        (None, true)
    }
}

/// The evaluation read as the type a join resolved it to.
pub(super) fn coerce_to<C: Context>(
    state: &mut State<'_, C>,
    evaluation: Evaluation<C::Type>,
    ty: Option<&Type<C::Type>>,
) -> Evaluation<C::Type> {
    let context = &*state.context;
    let target = ty.map_or(ScalarType::Unknown, |ty| ty.scalar(context));
    let source = evaluation.scalar(context);
    let collation = evaluation.collation();
    if evaluation.ty() == ty || target.is_untyped() {
        return evaluation;
    }
    if let Some(widened) = ty.and_then(|ty| super::fold::datetime_widened(&evaluation, ty)) {
        return widened;
    }
    if let Some(converted) =
        ty.and_then(|ty| crate::postgres::string_converted(&evaluation, ty, context))
    {
        return converted;
    }
    match (source, target) {
        (ScalarType::UnknownLiteral, _) => {
            state.reinterpret_unknown(evaluation, ty).with_collation(collation)
        }
        (_, ScalarType::Float | ScalarType::Other) => {
            // A listed value reads as the float type through the cast.
            if target == ScalarType::Float
                && let Values::Listed(listed) = evaluation.values()
                && let fold = scalar::cast_datums(listed, |datum| {
                    scalar::cast(datum, evaluation.ty(), ty, context)
                })
                && !fold.undecided
            {
                return Evaluation::reading(
                    ty.cloned(),
                    evaluation.may_be_null() || fold.null,
                    evaluation.errors() | fold.errors,
                    Values::Listed(fold.values),
                );
            }
            Evaluation::reading(
                ty.cloned(),
                evaluation.may_be_null(),
                evaluation.errors()
                    | Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE)
                        .when(source == ScalarType::Numeric),
                Values::Unlisted(Unlisted::any()),
            )
            .with_collation(evaluation.collation())
        }
        _ => evaluation.with_type(ty.cloned()),
    }
}

/// The one listed text value an evaluation holds.
fn single_text<Handle: Clone + Ord + Debug>(evaluation: &Evaluation<Handle>) -> Option<String> {
    match single_value(evaluation) {
        Some(PgValue::Text(text)) => Some(text),
        _ => None,
    }
}

/// The scalar type of the sole argument.
fn argument_type<C: Context>(arguments: &[Evaluation<C::Type>], context: &C) -> Option<ScalarType> {
    let [argument] = arguments else {
        return None;
    };
    Some(argument.scalar(context))
}

/// The `num_nulls` fold when `nulls` and the `num_nonnulls` one otherwise,
/// listing every count the arguments' nullness admits. Neither is ever
/// `NULL` nor raises of its own.
fn fold_null_count<Handle: Clone + Ord + Debug>(
    nulls: bool,
    arguments: &[Evaluation<Handle>],
    returns: Option<Type<Handle>>,
) -> Evaluation<Handle> {
    let (counted, open) = arguments.iter().fold((0_i64, 0_i64), |(counted, open), argument| {
        match support::null_counted(nulls, argument) {
            Some(true) => (counted + 1, open),
            Some(false) => (counted, open),
            None => (counted, open + 1),
        }
    });
    let counts = (counted..=counted + open).map(PgValue::Integer).collect();
    Evaluation::new(returns, false, Raises::Never, Values::Listed(counts))
}

/// The integer value of a character count, `i64::MAX` past the range.
fn integer_of(count: u64) -> i64 {
    i64::try_from(count).unwrap_or(i64::MAX)
}

/// The integer interval a text evaluation's length lies in, counted in
/// characters, or in bytes when `bytes`.
fn length_interval<Handle: Clone + Ord + Debug>(
    argument: &Evaluation<Handle>,
    returns: Option<Type<Handle>>,
    bytes: bool,
) -> Option<Evaluation<Handle>> {
    let range = argument.length_range();
    let low = match range.low {
        Bound::Unbounded => Bound::Unbounded,
        Bound::Included(value) => Bound::Included(support::count_numeric(value)?),
        // The character count is integral, so `length > value` is
        // `length >= value + 1`.
        Bound::Excluded(value) => Bound::Included(support::count_numeric(value.checked_add(1)?)?),
    };
    let most = match range.high {
        Bound::Unbounded => None,
        Bound::Included(value) => Some(value),
        // The character count is integral, so `length < value` is
        // `length <= value - 1`.
        Bound::Excluded(value) => Some(value.checked_sub(1)?),
    };
    // A character takes one to four bytes in every encoding the engines store
    // text in.
    let most = if bytes { most.and_then(|count| count.checked_mul(4)) } else { most };
    let high = match most {
        Some(count) => Bound::Included(support::count_numeric(count)?),
        None => Bound::Unbounded,
    };
    Some(Evaluation::new(
        returns,
        argument.may_be_null(),
        Raises::Never,
        Values::Unlisted(Unlisted {
            excluded: BTreeSet::new(),
            numbers: Interval { low, high },
            length: Interval::unbounded(),
        }),
    ))
}

/// The forward evaluation of a `CASE`.
#[inline(never)]
pub(super) fn case<C: Context>(
    state: &mut State<'_, C>,
    operand: Option<&Expr>,
    conditions: &[CaseWhen],
    else_result: Option<&Expr>,
) -> Result<Evaluation<C::Type>, C::Error> {
    // PostgreSQL reads an untyped operand as `text` before any comparison,
    // and compares a placeholder carrying its collation implicitly.
    let operand_evaluation = match operand {
        Some(operand) => {
            let evaluation = forward(state, operand)?;
            let evaluation = if evaluation.is_untyped() {
                coerce_to(state, evaluation, Some(&Type::Builtin(BuiltinType::Text)))
            } else {
                evaluation
            };
            let collation = evaluation.collation().implicit();
            Some(evaluation.with_collation(collation))
        }
        None => None,
    };
    let mut null = false;
    let mut raises = Errors::default();
    let mut results = Vec::new();
    let mut end_reachable = true;
    for when in conditions {
        // Every condition is type-checked, even past a decisive branch.
        let condition = if let Some(operand) = &operand_evaluation {
            let value = forward(state, &when.condition)?;
            let condition = comparison_evals(state, operand.clone(), &BinaryOperator::Eq, value);
            // The comparison carries every operand and type raise.
            raises |= condition.errors.clone();
            condition.outcomes()
        } else {
            let evaluation = state.condition("CASE/WHEN", &when.condition)?;
            raises |= evaluation.errors();
            evaluation.outcomes()
        };
        // Every branch is typed, even one no row reaches.
        let result = forward(state, &when.result)?;
        let reachable = end_reachable && condition.truth;
        results.push((result, reachable));
        // A condition never false nor `NULL`, true or raising on every row,
        // leaves no row for what follows it.
        if !condition.falsity && !condition.null {
            end_reachable = false;
        }
    }
    if let Some(else_result) = else_result {
        let result = forward(state, else_result)?;
        // PostgreSQL joins and converts the `ELSE` result before the others.
        results.insert(0, (result, end_reachable));
    } else if end_reachable {
        null = true;
    }
    if let Some(refused) = state.no_common_type("CASE", results.iter().map(|(result, _)| result)) {
        return Ok(refused);
    }
    let mut ty = None;
    for (result, _) in &results {
        let (joined, refused) = joined_type(ty.as_ref(), result.ty(), state.context);
        ty = joined;
        raises |= Raises::Only(pg::DATATYPE_MISMATCH).when(refused);
    }
    // Untyped literals and `NULL`s alone resolve to `text`, as PostgreSQL
    // resolves them.
    if ty.as_ref().is_some_and(|ty| ty.scalar(state.context) == ScalarType::UnknownLiteral)
        || (ty.is_none()
            && results
                .iter()
                .all(|(result, _): &(Evaluation<C::Type>, bool)| result.is_untyped_null()))
    {
        ty = Some(Type::Builtin(BuiltinType::Text));
    }
    if else_result.is_none() || results.iter().any(|(result, _)| result.ty() != ty.as_ref()) {
        ty = ty.map(|ty| crate::postgres::unmodified(&ty, state.context));
    }
    let collation = state.derived_collation(results.iter().map(|(result, _)| result));
    let mut values = Values::none();
    let mut numeric_scale: Option<Interval<u32>> = None;
    for (result, reachable) in results {
        let result = coerce_to(state, result, ty.as_ref());
        // A branch no row reaches may still refuse its types when planned.
        raises |= result.errors();
        if reachable {
            if result.has_finite_numbers() {
                numeric_scale = Some(match numeric_scale {
                    Some(scale) => scale.hull(result.numeric_scale_range()),
                    None => result.numeric_scale_range().clone(),
                });
            }
            values = values.join(result.values());
            null |= result.may_be_null();
        }
    }
    Ok(Evaluation::reading(ty, null, raises, values)
        .with_numeric_scale(numeric_scale.unwrap_or_else(Interval::unbounded))
        .with_derived_collation(collation, state.context))
}

/// The forward evaluation of `x IN (list)`.
pub(super) fn in_list<C: Context>(
    state: &mut State<'_, C>,
    expr: &Expr,
    list: &[Expr],
    negated: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    let value = forward(state, expr)?;
    if value.is_impossible() {
        return Ok(Evaluation::impossible(Type::Builtin(BuiltinType::Boolean)));
    }
    let mut raises = value.errors();
    let mut ty = value.ty().cloned();
    let mut members = Vec::with_capacity(list.len());
    let mut kinds = Vec::with_capacity(list.len());
    for member in list {
        kinds.push(Member::of(member));
        let member = forward(state, member)?;
        let (joined, refused) = joined_type(ty.as_ref(), member.ty(), state.context);
        ty = joined;
        raises |= Raises::Any.when(refused);
        members.push(member);
    }
    let constant = |nested: bool| -> Vec<bool> {
        kinds
            .iter()
            .map(|kind| *kind == Member::Constant || (nested && *kind == Member::Nested))
            .collect()
    };
    let read = |state: &mut State<'_, C>, constant: &[bool]| {
        list_reading(state, &value, &members, constant, ty.as_ref(), negated)
    };
    // A nested query may or may not read a column of the outer row,
    // so one such member is read both ways and several leave the
    // list open.
    let (o, read_raises) = match kinds.iter().filter(|kind| **kind == Member::Nested).count() {
        0 => read(state, &constant(false)),
        1 => {
            // The two readings compare the members in two orders, after
            // PostgreSQL parsed them all.
            let parsed = core::mem::take(&mut state.parsing);
            let ordered = core::mem::replace(&mut state.ordered, false);
            let (outer, outer_raises) = read(state, &constant(false));
            let (own, own_raises) = read(state, &constant(true));
            state.ordered = ordered;
            let compared = core::mem::replace(&mut state.parsing, parsed);
            state.parse(compared);
            (outer.union(own), outer_raises | own_raises)
        }
        _ => {
            state.parse(Parsing::unmodelled());
            (Outcomes::ANY, Raises::Any.into())
        }
    };
    let o = if negated { support::not_outcomes(o) } else { o };
    Ok(Evaluation::deciding(o, raises | read_raises))
}

/// The forward evaluation of `x IN (subquery)`.
pub(super) fn in_subquery<C: Context>(
    state: &mut State<'_, C>,
    expr: &Expr,
    subquery: &Query,
    negated: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    if support::row_fields(state.dialect, expr).is_some() {
        // `NOT IN` is `<> ALL`.
        let op = if negated { BinaryOperator::NotEq } else { BinaryOperator::Eq };
        return row_subquery(state, expr, &op, subquery, !negated, None);
    }
    // PostgreSQL parses the subquery before the operand.
    let query = state.query(subquery)?;
    let value = forward(state, expr)?;
    let SubqueryOperand { compared, rows, .. } =
        match subquery_comparison(state, value, &BinaryOperator::Eq, query, expr) {
            SubqueryComparison::Operand(operand) => operand,
            SubqueryComparison::Condition(condition) => return Ok(condition),
        };
    let o = if rows.one || rows.many {
        // On the rows the subquery returns the comparison holds, and a
        // possibly-empty subquery is `FALSE` on its empty rows.
        let mut o = compared.outcomes();
        o.falsity = o.falsity || rows.none;
        o
    } else {
        // A certainly-empty subquery: `x IN (…)` is `FALSE`.
        Outcomes { truth: false, falsity: true, null: false }
    };
    let o = if negated { support::not_outcomes(o) } else { o };
    Ok(Evaluation::deciding(o, compared.errors))
}

/// The forward evaluation of `x IN` a relation the reading does not follow.
pub(super) fn in_relation<C: Context>(
    state: &mut State<'_, C>,
    expr: &Expr,
) -> Result<Evaluation<C::Type>, C::Error> {
    let value = forward(state, expr)?;
    if value.is_impossible() {
        return Ok(Evaluation::impossible(Type::Builtin(BuiltinType::Boolean)));
    }
    Ok(Evaluation::deciding(Outcomes::ANY, value.errors()))
}

/// How PostgreSQL's `IN` reads a member of its list.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Member {
    /// The member reads a column of the row.
    Column,
    /// The member reads no column.
    Constant,
    /// The member reads no column outside a nested query, which may read
    /// one of the outer row.
    Nested,
}

impl Member {
    fn of(expression: &Expr) -> Self {
        let mut walk =
            MemberWalk { depth: 0, nested: false, names: syntax::ArgumentNames::default() };
        if sqlparser_walk::walk(expression, &mut walk).is_break() {
            Self::Column
        } else if walk.nested {
            Self::Nested
        } else {
            Self::Constant
        }
    }
}

/// Looks for a column reference outside every nested query.
struct MemberWalk {
    depth: usize,
    nested: bool,
    /// The argument names outside every nested query.
    names: syntax::ArgumentNames,
}

impl sqlparser::ast::Visitor for MemberWalk {
    type Break = ();

    fn pre_visit_query(&mut self, _: &Query) -> core::ops::ControlFlow<()> {
        self.depth += 1;
        self.nested = true;
        core::ops::ControlFlow::Continue(())
    }

    fn post_visit_query(&mut self, _: &Query) -> core::ops::ControlFlow<()> {
        self.depth -= 1;
        core::ops::ControlFlow::Continue(())
    }

    fn pre_visit_expr(&mut self, expression: &Expr) -> core::ops::ControlFlow<()> {
        if self.depth > 0 || self.names.meets(expression) {
            return core::ops::ControlFlow::Continue(());
        }
        if let Expr::Function(call) = expression {
            self.names.enter_call(call);
        }
        if crate::predicate::is_column_reference(expression) {
            core::ops::ControlFlow::Break(())
        } else {
            core::ops::ControlFlow::Continue(())
        }
    }
}

/// The outcomes of `value IN (members)` and whether it may raise, read as
/// PostgreSQL's `transformAExprIn` does. Two or more `constant` members are
/// cast to the type common to them and the value, and the other members
/// compare one by one, an untyped literal read as the other side's type in
/// PostgreSQL and as `joined`, the type of the whole list, in another engine.
/// `NOT IN` is `negated` and applies `<>`.
fn list_reading<C: Context>(
    state: &mut State<'_, C>,
    value: &Evaluation<C::Type>,
    members: &[Evaluation<C::Type>],
    constant: &[bool],
    joined: Option<&Type<C::Type>>,
    negated: bool,
) -> (Outcomes, Errors) {
    let resolves = state.dialect.resolves_operators_while_parsing();
    let untyped =
        |state: &mut State<'_, C>, evaluation: &Evaluation<C::Type>, ty: Option<&Type<C::Type>>| {
            if !resolves && evaluation.scalar(state.context) == ScalarType::UnknownLiteral {
                coerce_to(state, evaluation.clone(), ty)
            } else {
                evaluation.clone()
            }
        };
    let mut constants =
        members.iter().zip(constant).filter_map(|(member, constant)| constant.then_some(member));
    let common = if constant.iter().filter(|constant| **constant).count() > 1 {
        constants.try_fold(value.ty().cloned(), |ty, member| {
            match joined_type(ty.as_ref(), member.ty(), state.context) {
                (_, true) => None,
                (joined, false) => Some(joined),
            }
        })
    } else {
        None
    };
    // The cast members make one array, whose elements and the value meet
    // under one collation.
    let mismatch = if common.is_some() {
        let cast_members = members
            .iter()
            .zip(constant)
            .filter_map(|(member, constant)| constant.then_some(member));
        state.derived_collation(core::iter::once(value).chain(cast_members)).mismatch
    } else {
        CollationMismatch::Never
    };
    let pairwise = untyped(state, value, joined);
    let cast = common.as_ref().map(|common| untyped(state, value, common.as_ref()));
    let mut outcomes = Outcomes::FALSE;
    let mut raises = pairwise.errors();
    // PostgreSQL casts and compares the array before the other members.
    let mut pairs = Vec::with_capacity(members.len());
    let in_array = |constant: bool| constant && common.is_some();
    if let (Some(common), Some(cast)) = (&common, &cast) {
        for (member, _) in members.iter().zip(constant).filter(|(_, constant)| **constant) {
            pairs.push((cast, coerce_to(state, member.clone(), common.as_ref())));
        }
    }
    for (member, _) in members.iter().zip(constant).filter(|(_, constant)| !in_array(**constant)) {
        pairs.push((&pairwise, untyped(state, member, joined)));
    }
    for (value, member) in pairs {
        raises |= value.errors() | member.errors();
        let compared = membership_comparison(state, value, member, negated);
        raises |= compared.errors.clone();
        outcomes = support::or_outcomes(outcomes, compared.outcomes());
    }
    if mismatch == CollationMismatch::Certain {
        outcomes = Outcomes::NONE;
    }
    (outcomes, raises | mismatch.raises())
}

/// `value = member`, whose refusal names the `<>` of a `negated` membership.
fn membership_comparison<C: Context>(
    state: &mut State<'_, C>,
    value: &Evaluation<C::Type>,
    member: Evaluation<C::Type>,
    negated: bool,
) -> Compared {
    if !negated {
        return comparison_evals(state, value.clone(), &BinaryOperator::Eq, member);
    }
    let recorded = core::mem::take(&mut state.parsing);
    let mut compared = comparison_evals(state, value.clone(), &BinaryOperator::Eq, member.clone());
    if state.parsing.refused {
        state.parsing = Parsing::default();
        compared = comparison_evals(state, value.clone(), &BinaryOperator::NotEq, member);
    }
    let read = core::mem::replace(&mut state.parsing, recorded);
    state.parse(read);
    compared
}

/// The forward evaluation of `LIKE`, `ILIKE` and `SIMILAR TO`; `NOT` keeps
/// the condition unknown.
pub(super) fn like<C: Context>(
    state: &mut State<'_, C>,
    expr: &Expr,
    pattern: &Expr,
    escape: Option<&Expr>,
    similar: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    let value = forward(state, expr)?;
    let pattern = forward(state, pattern)?;
    let escape = match escape {
        Some(escape) => Some(forward(state, escape)?),
        None => None,
    };
    let text = |ty: &ScalarType| {
        matches!(ty, ScalarType::Text(_) | ScalarType::Unknown | ScalarType::UnknownLiteral)
    };
    let mut raises = value.errors() | pattern.errors();
    let mut error = !text(&value.scalar(state.context)) || !text(&pattern.scalar(state.context));
    if error {
        state.parse(Parsing::unmodelled());
    }
    if value.is_impossible()
        || pattern.is_impossible()
        || escape.as_ref().is_some_and(Evaluation::is_impossible)
    {
        return Ok(Evaluation::impossible(Type::Builtin(BuiltinType::Boolean)));
    }
    let mut null = value.may_be_null() || pattern.may_be_null();
    // The escape characters the pattern may be read with, `None` among them
    // for an empty escape, which turns escaping off.
    let mut escapes = Vec::new();
    match &escape {
        None => escapes.push(Some('\\')),
        Some(escape) => {
            raises |= escape.errors();
            error |= !text(&escape.scalar(state.context));
            null |= escape.may_be_null();
            match escape.values() {
                Values::Listed(listed) => {
                    for datum in listed {
                        let PgValue::Text(text) = datum else { continue };
                        let mut chars = text.chars();
                        match (chars.next(), chars.next()) {
                            (first, None) => escapes.push(first),
                            // PostgreSQL takes an empty escape or one
                            // character.
                            _ => error = true,
                        }
                    }
                }
                Values::Unlisted(_) => error = true,
            }
        }
    }
    match pattern.values() {
        Values::Listed(listed) => {
            for datum in listed {
                let PgValue::Text(text) = datum else { continue };
                error |= escapes.iter().any(|escape| pattern_may_raise(text, *escape, similar));
            }
        }
        // A pattern the evaluator does not know may end with its escape.
        Values::Unlisted(_) => error = true,
    }
    let mismatch =
        state.derived_collation([&value, &pattern].into_iter().chain(escape.as_ref())).mismatch;
    // The evaluator does not match `LIKE` patterns, so the value stays
    // unknown.
    let o = Outcomes { truth: true, falsity: true, null };
    Ok(Evaluation::deciding(o, raises | Raises::Any.when(error)).with_collation_mismatch(mismatch))
}

/// Whether matching `pattern` may raise: a pattern ending with an unpaired
/// `escape`, which PostgreSQL refuses once the match reaches it, or a
/// `SIMILAR TO` pattern with a regular expression operator, which may not
/// make a valid regular expression.
fn pattern_may_raise(pattern: &str, escape: Option<char>, similar: bool) -> bool {
    if similar && pattern.contains(['(', ')', '[', ']', '{', '}', '*', '+', '?', '|']) {
        return true;
    }
    let mut chars = pattern.chars();
    while let Some(next) = chars.next() {
        if Some(next) == escape && chars.next().is_none() {
            return true;
        }
    }
    false
}

/// The forward evaluation of `x op ANY/ALL (list | subquery)`.
pub(super) fn any_all<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    op: &BinaryOperator,
    right: &Expr,
    is_any: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    if crate::backward::CmpOp::of(op).is_none() {
        // A boolean operator the reading does not model, such as a `~~`
        // pattern match, may answer anything or raise.
        if let Expr::Subquery(subquery) = syntax::unnest(right) {
            return unread_subquery(state, left, subquery);
        }
        if forward(state, left)?.is_impossible() {
            return Ok(Evaluation::impossible(Type::Builtin(BuiltinType::Boolean)));
        }
        forward(state, right)?;
        state.parse(Parsing::unmodelled());
        return Ok(unknown_outcome(Raises::Any.into()));
    }
    match syntax::unnest(right) {
        Expr::Subquery(subquery) if support::row_fields(state.dialect, left).is_some() => {
            row_subquery(state, left, op, subquery, is_any, None)
        }
        Expr::Subquery(subquery) => subquery_any_all(state, left, op, subquery, is_any),
        right => value_any_all(state, left, op, right, is_any),
    }
}

/// `x op ANY/ALL (subquery)` for a left side that is not a row.
fn subquery_any_all<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    op: &BinaryOperator,
    subquery: &Query,
    is_any: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    // PostgreSQL parses the subquery before the left operand.
    let query = state.query(subquery)?;
    let value = forward(state, left)?;
    let (value_null, value_has_values) = (value.may_be_null(), !value.values().is_empty());
    let SubqueryOperand { compared, column, rows } =
        match subquery_comparison(state, value, op, query, left) {
            SubqueryComparison::Operand(operand) => operand,
            SubqueryComparison::Condition(condition) => return Ok(condition),
        };
    let members = Members::subquery(&column, rows);
    let outcomes =
        quantified_outcomes(compared.rows, &members, value_null, value_has_values, is_any);
    Ok(Evaluation::deciding(outcomes, compared.errors))
}

/// `x op ANY/ALL (list)` for a `right` side under no parentheses.
fn value_any_all<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    op: &BinaryOperator,
    right: &Expr,
    is_any: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    let value = forward(state, left)?;
    if value.is_impossible() {
        return Ok(Evaluation::impossible(Type::Builtin(BuiltinType::Boolean)));
    }
    let (value_null, value_has_values) = (value.may_be_null(), !value.values().is_empty());
    // An engine may refuse a row constructor where it takes an array.
    let (elements, row) = match right {
        Expr::Array(Array { elem, .. }) => (elem.clone(), false),
        Expr::Tuple(elements) => (elements.clone(), true),
        _ => {
            let operand = forward(state, right)?;
            return Ok(array_operand(state, &value, op, operand, is_any));
        }
    };
    let mut values = BTreeSet::new();
    let mut null = false;
    let mut raises = value.errors() | Raises::Any.when(row);
    let (evaluations, ty, unjoined) = joined_elements(state, &elements)?;
    raises |= Raises::Any.when(unjoined);
    if !row && let Some(refused) = state.no_common_type("ARRAY", &evaluations) {
        return Ok(refused.with_type(Type::Builtin(BuiltinType::Boolean)));
    }
    if row || unjoined {
        state.parse(Parsing::unmodelled());
    }
    let derived = state.derived_collation(&evaluations);
    if derived.mismatch == CollationMismatch::Certain {
        return Ok(unknown_outcome(raises).with_collation_mismatch(derived.mismatch));
    }
    raises |= derived.mismatch.raises();
    let collation = derived.rules.unwrap_or(TextRules::DEFAULT);
    let alone = !row && state.dialect.resolves_operators_while_parsing();
    let ty = array_type(ty, &value, &evaluations, alone, state.context);
    // Sub-arrays make a multidimensional array, whose every element
    // is a member.
    if !row && evaluations.iter().any(|evaluation| evaluation.scalar(state.context).is_array()) {
        let operand = super::arrays::multidimensional(&evaluations, state.context);
        return Ok(array_operand(state, &value, op, operand, is_any));
    }
    // The comparison reads an untyped value itself in PostgreSQL.
    let value = if alone {
        value
    } else {
        raises |= Raises::Any.when(untyped_array(&value, &evaluations, state.context));
        if value.scalar(state.context) == ScalarType::UnknownLiteral {
            coerce_to(state, value, ty.as_ref())
        } else {
            value
        }
    };
    raises |= value.errors();
    let evaluations: Vec<Evaluation<C::Type>> = evaluations
        .into_iter()
        .map(|evaluation| coerce_to(state, evaluation, ty.as_ref()))
        .collect();
    raises |= evaluations.iter().map(Evaluation::errors).collect::<Errors>();
    for evaluation in evaluations {
        match evaluation.constant() {
            Some(datum) => {
                values.insert(datum.clone());
            }
            None if evaluation.is_always_null() => null = true,
            None => {
                let members =
                    Evaluation::new(ty, true, Raises::Never, Values::Unlisted(Unlisted::any()))
                        .with_collation(collation);
                let refused = comparison_evals(state, value, op, members).errors;
                return Ok(unknown_outcome(raises | refused));
            }
        }
    }
    let set = Evaluation::new(ty, null, Raises::Never, Values::Listed(values.clone()))
        .with_collation(collation);
    let cmp = comparison_evals(state, value, op, set);
    let raises = cmp.errors.clone() | raises;
    let empty = if values.is_empty() && !null { Presence::Always } else { Presence::Never };
    // An element that is always `NULL` is in every member set.
    let null = if null { Presence::Always } else { Presence::Never };
    let members = Members { nonempty: !values.is_empty(), null, empty, null_only: false };
    Ok(Evaluation::deciding(
        quantified_outcomes(cmp.rows, &members, value_null, value_has_values, is_any),
        raises,
    ))
}

/// The element type of an array of `elements` that join into `joined`. Untyped
/// literals make a `text` array where the elements `alone` type it, as in
/// PostgreSQL, and else read as the type of the `value` compared.
fn array_type<C: Context>(
    joined: Option<Type<C::Type>>,
    value: &Evaluation<C::Type>,
    elements: &[Evaluation<C::Type>],
    alone: bool,
    context: &C,
) -> Option<Type<C::Type>> {
    if joined.as_ref().is_some_and(|ty| !ty.scalar(context).is_untyped()) {
        joined
    } else if alone && elements.iter().all(Evaluation::is_untyped) {
        Some(Type::Builtin(BuiltinType::Text))
    } else {
        value.ty().cloned()
    }
}

/// The `elements` of an array, the type they join into, and whether they may
/// join into none.
#[expect(clippy::type_complexity, reason = "the one caller destructures the parts at once")]
fn joined_elements<C: Context>(
    state: &mut State<'_, C>,
    elements: &[Expr],
) -> Result<(Vec<Evaluation<C::Type>>, Option<Type<C::Type>>, bool), C::Error> {
    let mut ty = None;
    let mut unjoined = false;
    let mut evaluations = Vec::with_capacity(elements.len());
    for element in elements {
        let evaluation = forward(state, element)?;
        let (joined, refused) = joined_type(ty.as_ref(), evaluation.ty(), state.context);
        ty = joined;
        unjoined |= refused;
        evaluations.push(evaluation);
    }
    Ok((evaluations, ty, unjoined))
}

/// Whether an engine may type `elements`, untyped literals all, as `text[]`
/// against a typed `value` of another type.
fn untyped_array<C: Context>(
    value: &Evaluation<C::Type>,
    elements: &[Evaluation<C::Type>],
    context: &C,
) -> bool {
    let untyped = |evaluation: &Evaluation<C::Type>| {
        matches!(evaluation.scalar(context), ScalarType::UnknownLiteral | ScalarType::Unknown)
    };
    !value.scalar(context).is_text()
        && !untyped(value)
        && !elements.is_empty()
        && elements.iter().all(untyped)
}

/// The unknown `ANY`/`ALL` answer, a `Boolean` holding no outcome and
/// raising `raises`.
fn unknown_outcome<Handle: Clone + Ord + Debug>(raises: Errors) -> Evaluation<Handle> {
    Evaluation::reading(
        Type::Builtin(BuiltinType::Boolean),
        true,
        raises,
        Values::Unlisted(Unlisted::any()),
    )
}

/// `value op ANY/ALL (operand)` for an operand written neither as a list nor
/// as a subquery: an array, each listed array read for its own members, or
/// an untyped literal read as an array of the value's type. PostgreSQL
/// refuses an operand of another type.
fn array_operand<C: Context>(
    state: &mut State<'_, C>,
    value: &Evaluation<C::Type>,
    op: &BinaryOperator,
    operand: Evaluation<C::Type>,
    is_any: bool,
) -> Evaluation<C::Type> {
    let operand = if operand.scalar(state.context) == ScalarType::UnknownLiteral {
        let element = if value.scalar(state.context) == ScalarType::UnknownLiteral {
            Some(Type::Builtin(BuiltinType::Text))
        } else {
            value.ty().cloned()
        };
        let array = element.and_then(|element| element.array(state.context));
        state.reinterpret_unknown(operand, array.as_ref())
    } else {
        operand
    };
    let mut raises = value.errors() | operand.errors();
    let Some(element) = operand.ty().and_then(|ty| ty.element(state.context)) else {
        if let Some(refused) = state.non_array_operand(&operand) {
            return refused;
        }
        // An unmodelled type may be an array, and no other type is.
        let array =
            matches!(operand.scalar(state.context), ScalarType::Other | ScalarType::Unknown);
        return unknown_outcome(raises | Raises::Any.when(!array));
    };
    if operand.is_impossible() {
        return Evaluation::impossible(Type::Builtin(BuiltinType::Boolean));
    }
    let Values::Listed(arrays) = operand.values() else {
        // The element type still decides whether the comparison exists.
        let members = Evaluation::new(
            element.clone(),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
        .with_collation(operand.collation());
        let refused = comparison_evals(state, value.clone(), op, members).errors;
        return unknown_outcome(raises | refused);
    };
    // `ANY` and `ALL` over a `NULL` array are `NULL`.
    let mut outcomes = Outcomes { truth: false, falsity: false, null: operand.may_be_null() };
    for datum in arrays {
        let PgValue::Array(array) = datum else { continue };
        let (array_outcomes, refused) =
            array_outcomes(state, value, op, array, &element, operand.collation(), is_any);
        outcomes = outcomes.union(array_outcomes);
        raises |= refused;
    }
    Evaluation::deciding(outcomes, raises)
}

/// The outcomes of `value op ANY/ALL (array)` against one array value of
/// `element` type, and whether the comparison may raise.
fn array_outcomes<C: Context>(
    state: &mut State<'_, C>,
    value: &Evaluation<C::Type>,
    op: &BinaryOperator,
    array: &PgArray,
    element: &Type<C::Type>,
    collation: TextRules,
    is_any: bool,
) -> (Outcomes, Errors) {
    let (values, null) = support::array_members(array);
    let nonempty = !values.is_empty();
    let set = Evaluation::new(element.clone(), null, Raises::Never, Values::Listed(values))
        .with_collation(collation);
    let mut cmp = comparison_evals(state, value.clone(), op, set);
    if !nonempty {
        // With no member to compare, an unlisted one still types the
        // operator.
        let member = Evaluation::new(
            element.clone(),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
        .with_collation(collation);
        cmp.errors |= comparison_evals(state, value.clone(), op, member).errors;
    }
    let members = Members {
        nonempty,
        null: if null { Presence::Always } else { Presence::Never },
        empty: if !nonempty && !null { Presence::Always } else { Presence::Never },
        null_only: false,
    };
    let outcomes = quantified_outcomes(
        cmp.rows,
        &members,
        value.may_be_null(),
        !value.values().is_empty(),
        is_any,
    );
    (outcomes, cmp.errors)
}

/// The outcomes of a left value `op ANY` the members, or `op ALL` them when
/// `is_any` is unset, from the kinds of answer the value may give against
/// the non-`NULL` members.
fn quantified_outcomes(
    rows: RowKinds,
    members: &Members,
    value_null: bool,
    value_has_values: bool,
    is_any: bool,
) -> Outcomes {
    // With no member at all, `ANY` is `FALSE` and `ALL` is `TRUE`.
    if matches!(members.empty, Presence::Always) {
        let outcomes = if is_any {
            Outcomes { truth: false, falsity: true, null: false }
        } else {
            Outcomes { truth: true, falsity: false, null: false }
        };
        return outcomes;
    }
    // A `NULL` member nulls its row's comparisons, so one in every member
    // set kills both a certain `true` and a certain `false`. An empty result
    // reads `FALSE` to `ANY` and `TRUE` to `ALL`, whatever the left side is.
    let sometimes_empty = matches!(members.empty, Presence::Sometimes);
    let pair = value_has_values && members.nonempty;
    let null_free = !matches!(members.null, Presence::Always);
    let (truth, falsity) = if is_any {
        // `ANY` over an empty set is `FALSE`, so a possibly-empty operand
        // is false on its empty rows.
        (pair && rows.may_be_true(), sometimes_empty || pair && null_free && rows.all_false)
    } else {
        (sometimes_empty || pair && null_free && rows.all_true, pair && rows.may_be_false())
    };
    // `ANY` is `NULL` when some value compares false against every value
    // and a member is `NULL`; `ALL` is `NULL` when some value compares
    // true against every value and a member is `NULL`, both against the
    // non-`NULL` members.
    let nulls = if is_any {
        rows.all_false || !members.nonempty || members.null_only
    } else {
        rows.all_true || !members.nonempty || members.null_only
    };
    let null_member = !matches!(members.null, Presence::Never);
    let null = (value_null && (members.nonempty || null_member))
        || (null_member && value_has_values && nulls);
    Outcomes { truth, falsity, null }
}

/// The members an `ANY`/`ALL` operand may hold.
struct Members {
    /// A non-`NULL` member is possible.
    nonempty: bool,
    /// Whether a `NULL` member is among the members.
    null: Presence,
    /// Whether the members are absent.
    empty: Presence,
    /// A member set may hold `NULL` members alone.
    null_only: bool,
}

impl Members {
    /// The member presence permitted by a subquery's rows and column.
    fn subquery<Handle: Clone + Ord + Debug>(column: &Evaluation<Handle>, rows: Rows) -> Self {
        let rows_present = rows.one || rows.many;
        let empty = if rows.none {
            if rows_present { Presence::Sometimes } else { Presence::Always }
        } else {
            Presence::Never
        };
        // A row set may leave out the `NULL` rows a column may hold, or
        // hold nothing else.
        let null = if column.is_always_null() {
            Presence::Always
        } else if column.may_be_null() {
            Presence::Sometimes
        } else {
            Presence::Never
        };
        Self {
            nonempty: !column.values().is_empty(),
            null,
            empty,
            null_only: rows_present && column.may_be_null(),
        }
    }
}

/// How often a fact about an `ANY`/`ALL` operand's members holds across the
/// rows the condition is read on.
enum Presence {
    /// It holds on no row.
    Never,
    /// It may hold on a row and may not.
    Sometimes,
    /// It holds on every row.
    Always,
}

/// A subquery operand of `IN` or `ANY`/`ALL` compared with the left value.
struct SubqueryOperand<Handle> {
    /// The comparison, read over any subset of the column's values, as the
    /// subquery's rows may hold any of them.
    compared: Compared,
    /// The values the subquery's only column may hold.
    column: Evaluation<Handle>,
    /// The row counts the subquery may return.
    rows: Rows,
}

/// A subquery comparison's operand or determined condition.
enum SubqueryComparison<Handle> {
    Operand(SubqueryOperand<Handle>),
    Condition(Evaluation<Handle>),
}

/// `value`, the reading of `operand`, compared by `op` with the only column of
/// the subquery read as `query`.
fn subquery_comparison<C: Context>(
    state: &mut State<'_, C>,
    value: Evaluation<C::Type>,
    op: &BinaryOperator,
    mut query: QueryEvaluation<C::Type>,
    operand: &Expr,
) -> SubqueryComparison<C::Type> {
    if let Some(refused) = refused_width(state, &mut query, operand, 1) {
        return SubqueryComparison::Condition(refused);
    }
    if value.is_impossible() {
        return SubqueryComparison::Condition(Evaluation::impossible(Type::Builtin(
            BuiltinType::Boolean,
        )));
    }
    let column = query.columns.take().and_then(|mut columns| columns.pop());
    let Some(column) = column else {
        let raises = value.errors() | Raises::Any.when(query.error);
        let unknown = Values::Unlisted(Unlisted::any());
        return SubqueryComparison::Condition(Evaluation::reading(
            Type::Builtin(BuiltinType::Boolean),
            true,
            raises,
            unknown,
        ));
    };
    let collation = column.collation().implicit();
    let column = column.with_collation(collation);
    let mut compared = comparison_evals(state, value, op, column.clone());
    compared.rows = compared.rows.over_subsets();
    compared.errors |= Raises::Any.when(query.error);
    SubqueryComparison::Operand(SubqueryOperand { compared, column, rows: query.rows })
}

/// The refusal of a subquery of the wrong width, which PostgreSQL words as
/// `message` while it parses and another engine raises.
fn wrong_width<C: Context>(
    state: &mut State<'_, C>,
    ty: Option<Type<C::Type>>,
    message: &str,
) -> Evaluation<C::Type> {
    if !state.dialect.resolves_operators_while_parsing() {
        return Evaluation::raising(ty, Some(pg::SYNTAX_ERROR));
    }
    let refused = Evaluation::refused(ty, pg::SYNTAX_ERROR, Some(message.into()));
    state.parse(refused.parsing().clone());
    refused
}

/// The refusal of `query` where it has another number of columns than
/// `operand`, a row of `fields` fields or a value counting as one. The
/// columns are left unknown beside a row whose fields are.
fn refused_width<C: Context>(
    state: &mut State<'_, C>,
    query: &mut QueryEvaluation<C::Type>,
    operand: &Expr,
    fields: usize,
) -> Option<Evaluation<C::Type>> {
    let columns = query.columns.as_ref()?.len();
    if support::is_uncounted_row(state.dialect, operand) {
        query.columns = None;
        return None;
    }
    let message = match columns.cmp(&fields) {
        Ordering::Equal => return None,
        Ordering::Greater => "subquery has too many columns",
        Ordering::Less => "subquery has too few columns",
    };
    Some(wrong_width(state, Some(Type::Builtin(BuiltinType::Boolean)), message))
}

/// The readings of `subquery` and of the fields of `operand`, a value
/// counting as one field, in the order PostgreSQL parses them. Breaks with
/// the comparison's reading where the two differ in width or a field has no
/// value.
#[expect(clippy::type_complexity, reason = "the readings carry the context's type identity")]
pub(super) fn subquery_operands<C: Context>(
    state: &mut State<'_, C>,
    operand: &Expr,
    subquery: &Query,
) -> Result<
    ControlFlow<Evaluation<C::Type>, (QueryEvaluation<C::Type>, Vec<Evaluation<C::Type>>)>,
    C::Error,
> {
    let mut query = state.query(subquery)?;
    let values = match support::row_fields(state.dialect, operand) {
        Some(fields) => {
            fields.into_iter().map(|field| forward(state, field)).collect::<Result<Vec<_>, _>>()?
        }
        None => Vec::from([forward(state, operand)?]),
    };
    if let Some(refused) = refused_width(state, &mut query, operand, values.len()) {
        return Ok(ControlFlow::Break(refused));
    }
    if values.iter().any(Evaluation::is_impossible) {
        return Ok(ControlFlow::Break(Evaluation::impossible(Type::Builtin(BuiltinType::Boolean))));
    }
    Ok(ControlFlow::Continue((query, values)))
}

/// A comparison of `operand` with `subquery` that is read no further than
/// its operands.
pub(super) fn unread_subquery<C: Context>(
    state: &mut State<'_, C>,
    operand: &Expr,
    subquery: &Query,
) -> Result<Evaluation<C::Type>, C::Error> {
    let operands = subquery_operands(state, operand, subquery)?;
    // The subquery may run any function.
    state.volatility = crate::Volatility::Volatile;
    if let ControlFlow::Break(evaluation) = operands {
        return Ok(evaluation);
    }
    state.parse(Parsing::unmodelled());
    Ok(unknown_outcome(Raises::Any.into()))
}

/// `(field, ...) op ANY (subquery)`, or `op ALL` when `is_any` is unset,
/// each field compared with the query's column in its position. A `left` that
/// is no row is the only field.
#[expect(clippy::type_complexity, reason = "field plans carry the context's catalog handles")]
pub(super) fn row_subquery<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    op: &BinaryOperator,
    subquery: &Query,
    is_any: bool,
    comparisons: Option<&[Option<crate::OperatorCoercions<C::Operator, C::Cast, C::Type>>]>,
) -> Result<Evaluation<C::Type>, C::Error> {
    let (qe, values) = match subquery_operands(state, left, subquery)? {
        ControlFlow::Continue(operands) => operands,
        ControlFlow::Break(evaluation) => return Ok(evaluation),
    };
    if comparisons.is_some_and(|comparisons| comparisons.len() != values.len()) {
        return Ok(Evaluation::unknown(Type::Builtin(BuiltinType::Boolean)));
    }
    let Some(columns) = qe.columns else {
        let raises: Errors = values.iter().map(Evaluation::errors).collect();
        let raises = raises | Raises::Any.when(qe.error);
        let unknown = Values::Unlisted(Unlisted::any());
        return Ok(Evaluation::reading(Type::Builtin(BuiltinType::Boolean), true, raises, unknown));
    };
    let mut row = match op {
        BinaryOperator::Eq => Outcomes::TRUE,
        BinaryOperator::NotEq => Outcomes::FALSE,
        // Ordering rows by their first unequal field pair is left unread.
        _ => Outcomes::ANY,
    };
    let compares_rows = matches!(
        op,
        BinaryOperator::Eq
            | BinaryOperator::NotEq
            | BinaryOperator::Lt
            | BinaryOperator::LtEq
            | BinaryOperator::Gt
            | BinaryOperator::GtEq
    );
    let mut raises = Errors::from(Raises::Any.when(qe.error || !compares_rows));
    for (position, (value, column)) in values.into_iter().zip(columns).enumerate() {
        let collation = column.collation().implicit();
        let column = column.with_collation(collation);
        let compared = if let Some(comparisons) = comparisons {
            match &comparisons[position] {
                Some(comparison) => {
                    super::resolved::operator(state, comparison, value, column, None)?
                }
                None => Evaluation::unknown(Type::Builtin(BuiltinType::Boolean)),
            }
        } else {
            let compared = comparison_evals(state, value, op, column);
            Evaluation::deciding(compared.outcomes(), compared.errors)
        };
        raises |= compared.errors();
        row = match op {
            BinaryOperator::Eq => support::and_outcomes_set(row, compared.outcomes()),
            BinaryOperator::NotEq => support::or_outcomes_set(row, compared.outcomes()),
            _ => row,
        };
    }
    // A quantifier takes one of its rows' outcomes, or its own over no row.
    let mut o = if qe.rows.one || qe.rows.many { row } else { Outcomes::NONE };
    if qe.rows.none {
        o = o.union(if is_any { Outcomes::FALSE } else { Outcomes::TRUE });
    }
    Ok(Evaluation::deciding(o, raises))
}

/// The forward evaluation of `EXISTS subquery`.
pub(super) fn exists<C: Context>(
    state: &mut State<'_, C>,
    subquery: &Query,
    negated: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    let qe = state.query(subquery)?;
    let o = Outcomes { truth: qe.rows.one || qe.rows.many, falsity: qe.rows.none, null: false };
    let o = if negated { support::not_outcomes(o) } else { o };
    Ok(Evaluation::condition(o, Raises::Any.when(qe.error)))
}

/// The refusal of `query`, read as a value or as the elements of an array,
/// where PostgreSQL parses another number of columns than one.
fn refused_columns<C: Context>(
    state: &mut State<'_, C>,
    query: &QueryEvaluation<C::Type>,
) -> Option<Evaluation<C::Type>> {
    let several = query.columns.as_ref().is_some_and(|columns| columns.len() != 1);
    // Another engine may read several columns as a row.
    (several && state.dialect.resolves_operators_while_parsing())
        .then(|| wrong_width(state, None, "subquery must return only one column"))
}

/// The refusal of `call` where it is an `ARRAY(subquery)` of another number
/// of columns than one.
pub(super) fn refused_array_subquery<C: Context>(
    state: &mut State<'_, C>,
    call: &Function,
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    let FunctionArguments::Subquery(subquery) = &call.args else {
        return Ok(None);
    };
    if support::simple_name(&call.name).as_deref() != Some("array") {
        return Ok(None);
    }
    let query = state.query(subquery)?;
    Ok(refused_columns(state, &query))
}

/// The forward evaluation of a scalar subquery.
pub(super) fn scalar_subquery<C: Context>(
    state: &mut State<'_, C>,
    query: &Query,
) -> Result<Evaluation<C::Type>, C::Error> {
    let qe = state.query(query)?;
    if let Some(refused) = refused_columns(state, &qe) {
        return Ok(refused);
    }
    let Some(column) = qe.columns.as_ref().and_then(|columns| columns.first()) else {
        return Ok(
            Evaluation::unknown(None).with_errors(Raises::Any.when(qe.error || qe.rows.many))
        );
    };
    // PostgreSQL raises when a scalar subquery yields more than one row.
    let raises =
        Raises::Any.when(qe.error) | Raises::Only(pg::CARDINALITY_VIOLATION).when(qe.rows.many);
    let evaluation = if qe.rows.many {
        Evaluation::new(
            column.ty().cloned(),
            column.may_be_null() || qe.rows.none,
            raises,
            Values::Unlisted(Unlisted::any()),
        )
    } else {
        Evaluation::new(
            column.ty().cloned(),
            column.may_be_null() || qe.rows.none,
            raises,
            column.values().clone(),
        )
    };
    Ok(evaluation.with_collation(column.collation().implicit()))
}

/// The forward evaluation of `timestamp AT TIME ZONE zone`, which reads a
/// `timestamptz` as the zone's wall clock, a `date` or `timestamp` as the
/// zone's instant and a time of day as a `timetz`. The values stay open, and
/// a zone PostgreSQL does not know raises.
pub(super) fn at_time_zone<C: Context>(
    state: &mut State<'_, C>,
    timestamp: &Expr,
    zone: &Expr,
) -> Result<Evaluation<C::Type>, C::Error> {
    let subject = forward(state, timestamp)?;
    let zone = forward(state, zone)?;
    let ty = subject.ty().and_then(|ty| ty.base(state.context).builtin()).and_then(|builtin| {
        match builtin {
            BuiltinType::TimestampTz(_) => Some(BuiltinType::Timestamp(None)),
            BuiltinType::Date | BuiltinType::Timestamp(_) => Some(BuiltinType::TimestampTz(None)),
            BuiltinType::Time(_) | BuiltinType::TimeTz(_) => Some(BuiltinType::TimeTz(None)),
            _ => None,
        }
    });
    let null = subject.may_be_null() || zone.may_be_null();
    let ty = ty.map(Type::Builtin);
    let values = Values::Unlisted(Unlisted::over(ty.as_ref(), &[&subject]));
    Ok(Evaluation::new(ty, null, Raises::Any, values))
}

/// The forward evaluation of `x IS NULL`.
pub(super) fn is_null<C: Context>(
    state: &mut State<'_, C>,
    expr: &Expr,
    negated: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    let inner = forward(state, expr)?;
    Ok(null_test(&inner, negated))
}

/// The forward evaluation of `x IS UNKNOWN`, which reads as `x IS NULL`.
pub(super) fn is_unknown<C: Context>(
    state: &mut State<'_, C>,
    expr: &Expr,
    negated: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    let construct = if negated { "IS NOT UNKNOWN" } else { "IS UNKNOWN" };
    let inner = state.condition(construct, expr)?;
    Ok(null_test(&inner, negated))
}

/// The outcomes of `inner IS [NOT] NULL`.
fn null_test<Handle: Clone + Ord + Debug>(
    inner: &Evaluation<Handle>,
    negated: bool,
) -> Evaluation<Handle> {
    let o =
        Outcomes { truth: inner.may_be_null(), falsity: !inner.values().is_empty(), null: false };
    let o = if negated { support::not_outcomes(o) } else { o };
    Evaluation::deciding(o, inner.errors())
}

/// The forward evaluation of `x IS [NOT] TRUE/FALSE`.
pub(super) fn is_true_false<C: Context>(
    state: &mut State<'_, C>,
    expr: &Expr,
    is_true: bool,
    negated: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    let construct = match (is_true, negated) {
        (true, false) => "IS TRUE",
        (true, true) => "IS NOT TRUE",
        (false, false) => "IS FALSE",
        (false, true) => "IS NOT FALSE",
    };
    let inner = state.condition(construct, expr)?;
    // A `NULL` operand reads false from `IS TRUE` and `IS FALSE`, so the
    // `NULL` possibility sits on the outcome the test rejects.
    let (truth, falsity) = if is_true {
        (inner.may_be_true(), inner.may_be_false() || inner.may_be_null())
    } else {
        (inner.may_be_false(), inner.may_be_true() || inner.may_be_null())
    };
    let o = if negated {
        Outcomes { truth: falsity, falsity: truth, null: false }
    } else {
        Outcomes { truth, falsity, null: false }
    };
    Ok(Evaluation::deciding(o, inner.errors()))
}

/// The forward evaluation of `x IS [NOT] DISTINCT FROM y`, never `NULL`.
pub(super) fn is_distinct<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    right: &Expr,
    negated: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    match support::row_operands(state.dialect, left, right) {
        Some((left_fields, right_fields)) => {
            super::rows::distinct(state, &left_fields, &right_fields, negated)
        }
        None => value_distinct(state, left, right, negated),
    }
}

/// Whether `expression` is a `NULL` under any parentheses.
fn null_literal(expression: &Expr) -> bool {
    matches!(
        syntax::unnest(expression),
        Expr::Value(value) if matches!(value.value, sqlparser::ast::Value::Null)
    )
}

/// `x IS [NOT] DISTINCT FROM y` over the values of `x` and `y`, a row
/// constructor read whole.
pub(super) fn value_distinct<C: Context>(
    state: &mut State<'_, C>,
    left: &Expr,
    right: &Expr,
    negated: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    // PostgreSQL reads a `NULL` written on either side as a null test, which
    // resolves no operator.
    if state.dialect.resolves_operators_while_parsing() {
        let tested = if null_literal(right) {
            Some(left)
        } else if null_literal(left) {
            Some(right)
        } else {
            None
        };
        if let Some(tested) = tested {
            return is_null(state, tested, !negated);
        }
    }
    let left = forward(state, left)?;
    let right = forward(state, right)?;
    if left.is_impossible() || right.is_impossible() {
        return Ok(Evaluation::impossible(Type::Builtin(BuiltinType::Boolean)));
    }
    let (left_null, left_values) = (left.may_be_null(), !left.values().is_empty());
    let (right_null, right_values) = (right.may_be_null(), !right.values().is_empty());
    let cmp = comparison_evals(state, left, &BinaryOperator::Eq, right);
    // `IS NOT DISTINCT FROM` holds on equal rows and on the rows where
    // both sides are `NULL`; the rows with exactly one `NULL` side read
    // `IS DISTINCT FROM`.
    let one_null = (left_null && right_values) || (right_null && left_values);
    let both_null = left_null && right_null;
    let (equal, unequal) = (cmp.rows.may_be_true(), cmp.rows.may_be_false());
    let (truth, falsity) = if negated {
        (equal || both_null, unequal || one_null)
    } else {
        (unequal || one_null, equal || both_null)
    };
    Ok(Evaluation::deciding(Outcomes { truth, falsity, null: false }, cmp.errors))
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeSet;
    use core::ops::Bound;

    use sql_values::postgres::{BuiltinType, PgArray, PgFloat4, PgNumeric, PgValue};
    use sqlparser::ast::{Expr, Function, FunctionArguments, ObjectName, ObjectNamePart};
    use sqlstate::pg;

    use crate::{
        Raises,
        context::{Builtin, Callee, CalleeKind, NullInput, NullResult, Rows, Volatility},
        domain::{Evaluation, Interval, Unlisted, Values},
        scalar::{ScalarType, TextRules, Type},
        test_context::{ColumnContext, builtin_callee, parse, read, strict_callee},
    };

    fn int(value: i64) -> Evaluation {
        Evaluation::known(PgValue::Integer(value), Some(Type::Builtin(BuiltinType::Integer)))
    }

    fn num(value: &str) -> Evaluation {
        Evaluation::known(
            PgValue::Numeric(PgNumeric::parse(value).expect("a numeric literal")),
            Some(Type::Builtin(BuiltinType::Numeric(None))),
        )
    }

    fn text(value: &str) -> Evaluation {
        Evaluation::known(PgValue::Text(value.to_string()), Some(Type::Builtin(BuiltinType::Text)))
    }

    fn byte_text(value: &str) -> Evaluation {
        Evaluation::known(PgValue::Text(value.to_string()), Type::Builtin(BuiltinType::Text))
            .with_collation(TextRules::C)
    }

    fn text_len(low: Bound<u64>, high: Bound<u64>) -> Evaluation {
        Evaluation::new(
            Some(Type::Builtin(BuiltinType::Text)),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted {
                excluded: BTreeSet::new(),
                numbers: Interval::unbounded(),
                length: Interval { low, high },
            }),
        )
    }

    fn mixed_untyped() -> Evaluation {
        Evaluation::new(
            Some(Type::Builtin(BuiltinType::Unknown)),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(1), PgValue::Text("ab".to_string())])),
        )
    }

    fn int_col() -> Evaluation {
        Evaluation::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
    }

    fn callee(
        builtin: Option<Builtin>,
        null_input: NullInput,
        null_result: NullResult,
        kind: CalleeKind,
        returns: Option<Type>,
    ) -> Callee {
        Callee {
            builtin,
            null_input,
            null_result,
            volatility: Volatility::Immutable,
            kind,
            returns,
            returns_set: false,
            error: true,
            inlinable: false,
            token: 0,
            body_folds: false,
        }
    }

    fn int4() -> Type {
        Type::Builtin(BuiltinType::Integer)
    }

    fn int8() -> Type {
        Type::Builtin(BuiltinType::Bigint)
    }

    fn default_text() -> Type {
        Type::Builtin(BuiltinType::Text)
    }

    fn array(values: Vec<Option<PgValue>>) -> Evaluation {
        Evaluation::known(
            PgValue::Array(PgArray::new(values)),
            Some(Type::Builtin(BuiltinType::IntegerArray)),
        )
    }

    /// `count` counts from zero and is never `NULL`.
    #[test]
    fn count_counts_from_zero_and_is_never_null() {
        let folded = super::fold_builtin(Builtin::Count, &[], Some(int8()), &ColumnContext::new())
            .expect("the builtin folds");
        assert!(!folded.may_be_null());
        assert!(!folded.may_raise());
        assert!(folded.may_be(&PgValue::Integer(0)));
    }

    /// `length` counts characters and `octet_length` counts bytes.
    #[test]
    fn length_counts_characters_and_octet_length_bytes() {
        let characters =
            super::fold_length(&[byte_text("héllo")], Some(int4()), false, &ColumnContext::new())
                .expect("the builtin folds");
        assert_eq!(characters.constant(), Some(&PgValue::Integer(5)));
        let bytes =
            super::fold_length(&[byte_text("héllo")], Some(int4()), true, &ColumnContext::new())
                .expect("the builtin folds");
        assert_eq!(bytes.constant(), Some(&PgValue::Integer(6)));
    }

    /// `length` of a non-text argument stays unknown.
    #[test]
    fn length_of_a_non_text_argument_is_unknown() {
        assert!(
            super::fold_length(&[int(5)], Some(int4()), false, &ColumnContext::new()).is_none()
        );
    }

    /// `lower` and `upper` fold a byte-order constant.
    #[test]
    fn lower_and_upper_fold_a_byte_order_constant() {
        let lower = super::fold_case(Builtin::Lower, &[byte_text("aBc")], &ColumnContext::new())
            .expect("the builtin folds");
        assert_eq!(lower.constant(), Some(&PgValue::Text("abc".to_string())));
        let upper = super::fold_case(Builtin::Upper, &[byte_text("aBc")], &ColumnContext::new())
            .expect("the builtin folds");
        assert_eq!(upper.constant(), Some(&PgValue::Text("ABC".to_string())));
    }

    /// `lower` of a non-text, default-collation, or non-constant argument is
    /// `None`.
    #[test]
    fn lower_of_a_non_foldable_argument_is_none() {
        assert!(super::fold_case(Builtin::Lower, &[int(5)], &ColumnContext::new()).is_none());
        assert!(super::fold_case(Builtin::Lower, &[text("aBc")], &ColumnContext::new()).is_none());
        assert!(
            super::fold_case(
                Builtin::Lower,
                &[text_len(Bound::Unbounded, Bound::Unbounded)],
                &ColumnContext::new()
            )
            .is_none()
        );
    }

    /// `btrim` trims the default or a named set from both ends.
    #[test]
    fn btrim_trims_the_default_or_named_set() {
        let default = super::fold_btrim(&[text("  hi  ")]).expect("the builtin folds");
        assert_eq!(default.constant(), Some(&PgValue::Text("hi".to_string())));
        let named = super::fold_btrim(&[text("xxhixx"), text("x")]).expect("the builtin folds");
        assert_eq!(named.constant(), Some(&PgValue::Text("hi".to_string())));
    }

    /// `btrim` of a non-constant argument is `None`.
    #[test]
    fn btrim_of_a_non_constant_argument_is_none() {
        assert!(super::fold_btrim(&[text_len(Bound::Unbounded, Bound::Unbounded)]).is_none());
        assert!(
            super::fold_btrim(&[text("hi"), text_len(Bound::Unbounded, Bound::Unbounded)])
                .is_none()
        );
    }

    /// `abs` of a listed value, taking the absolute value.
    #[test]
    fn abs_of_a_listed_value_is_its_absolute_value() {
        let negative = super::fold_abs(&[int(-5)], Some(int8()), &ColumnContext::new())
            .expect("the builtin folds");
        assert_eq!(negative.constant(), Some(&PgValue::Integer(5)));
        let positive = super::fold_abs(&[int(5)], Some(int8()), &ColumnContext::new())
            .expect("the builtin folds");
        assert_eq!(positive.constant(), Some(&PgValue::Integer(5)));
        let numeric = super::fold_abs(
            &[num("-1.5")],
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            &ColumnContext::new(),
        )
        .expect("the builtin folds");
        assert_eq!(
            numeric.constant(),
            Some(&PgValue::Numeric(PgNumeric::parse("1.5").expect("a number")))
        );
    }

    /// `abs` of a type's minimum integer raises.
    #[test]
    fn abs_of_the_minimum_raises() {
        let minimum =
            Evaluation::known(PgValue::Integer(i64::MIN), Some(Type::Builtin(BuiltinType::Bigint)));
        let folded = super::fold_abs(&[minimum], Some(int8()), &ColumnContext::new())
            .expect("the builtin folds");
        assert!(folded.always_raises());
        // The `int4` minimum raises as well
        let minimum = Evaluation::known(
            PgValue::Integer(i64::from(i32::MIN)),
            Some(Type::Builtin(BuiltinType::Integer)),
        );
        let folded = super::fold_abs(&[minimum], Some(int4()), &ColumnContext::new())
            .expect("the builtin folds");
        assert!(folded.always_raises());
        // So does the `smallint` minimum
        let minimum = Evaluation::known(
            PgValue::Integer(i64::from(i16::MIN)),
            Some(Type::Builtin(BuiltinType::Smallint)),
        );
        let folded = super::fold_abs(&[minimum], Some(int4()), &ColumnContext::new())
            .expect("the builtin folds");
        assert!(folded.always_raises());
    }

    /// `abs` of a non-numeric constant is `None`.
    #[test]
    fn abs_of_a_non_numeric_value_is_none() {
        assert!(
            super::fold_abs(
                &[text("x")],
                Some(Type::Builtin(BuiltinType::Numeric(None))),
                &ColumnContext::new()
            )
            .is_none()
        );
    }

    /// The `sign` fold reads `is_negative` only past `NaN` and zero,
    /// which report no sign.
    #[test]
    fn sign_reads_negative_past_nan_and_zero() {
        assert!(!PgNumeric::NAN.is_negative());
        assert!(!PgNumeric::from(0).is_negative());
    }

    /// `sign` of a listed numeric answers `-1`, `0` or `1`, `NaN` for
    /// `NaN`.
    #[test]
    fn sign_of_listed_numerics() {
        for (value, expected) in
            [("-3.5", "-1"), ("0.0", "0"), ("2.50", "1"), ("-Infinity", "-1"), ("NaN", "NaN")]
        {
            let folded = super::fold_sign(
                core::slice::from_ref(&num(value)),
                Some(Type::Builtin(BuiltinType::Numeric(None))),
                &ColumnContext::new(),
            )
            .expect("the builtin folds");
            assert_eq!(
                folded.constant().map(ToString::to_string).as_deref(),
                Some(expected),
                "{value}"
            );
        }
    }

    /// `sign` reads an integer constant through `numeric`.
    #[test]
    fn sign_of_an_integer_constant() {
        let folded = super::fold_sign(
            &[Evaluation::known(PgValue::Integer(5), Some(int4()))],
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            &ColumnContext::new(),
        )
        .expect("the builtin folds");
        assert_eq!(folded.constant().map(ToString::to_string).as_deref(), Some("1"));
    }

    /// `sign` folds only where the context declares `numeric`.
    #[test]
    fn sign_of_another_return_is_none() {
        assert!(super::fold_sign(&[num("-1.5")], Some(int8()), &ColumnContext::new()).is_none());
        assert!(super::fold_sign(&[num("-1.5")], None, &ColumnContext::new()).is_none());
    }

    /// `sign` of any other arity or of a non-numeric constant is `None`.
    #[test]
    fn sign_of_another_arity_or_value_is_none() {
        let numeric = || Some(Type::Builtin(BuiltinType::Numeric(None)));
        assert!(super::fold_sign(&[], numeric(), &ColumnContext::new()).is_none());
        assert!(super::fold_sign(&[text("x")], numeric(), &ColumnContext::new()).is_none());
    }

    /// `mod` reads two arguments as `%`.
    #[test]
    fn mod_of_two_constants() {
        let folded = super::fold_mod(&[int(7), int(3)], Some(int4()), &ColumnContext::new())
            .expect("the builtin folds");
        assert_eq!(folded.constant(), Some(&PgValue::Integer(1)));
        let zero = super::fold_mod(&[int(7), int(0)], Some(int4()), &ColumnContext::new())
            .expect("the builtin folds");
        assert!(zero.always_raises());
    }

    /// `mod` of any other arity is `None`.
    #[test]
    fn mod_of_another_arity_is_none() {
        assert!(super::fold_mod(&[int(7)], Some(int4()), &ColumnContext::new()).is_none());
        assert!(
            super::fold_mod(&[int(7), int(3), int(3)], Some(int4()), &ColumnContext::new())
                .is_none()
        );
    }

    /// `ceil` of another arity or of a non-numeric constant is `None`.
    #[test]
    fn ceil_of_another_arity_or_value_is_none() {
        let numeric = || Some(Type::Builtin(BuiltinType::Numeric(None)));
        assert!(super::fold_whole(Builtin::Ceil, &[], numeric(), &ColumnContext::new()).is_none());
        assert!(
            super::fold_whole(Builtin::Ceil, &[text("x")], numeric(), &ColumnContext::new())
                .is_none()
        );
    }

    /// `ceil` of a context declaring another result is `None`.
    #[test]
    fn ceil_of_another_return_is_none() {
        assert!(
            super::fold_whole(Builtin::Ceil, &[num("2.1")], Some(int4()), &ColumnContext::new())
                .is_none()
        );
    }

    /// `ceil` of an integer column is `None`, as an integer never carries
    /// past the range.
    #[test]
    fn ceil_of_an_integer_column_is_none() {
        assert!(
            super::fold_whole(
                Builtin::Ceil,
                &[int_col()],
                Some(Type::Builtin(BuiltinType::Numeric(None))),
                &ColumnContext::new()
            )
            .is_none()
        );
    }

    /// `ceil` of an untyped literal stays unknown and may raise.
    #[test]
    fn ceil_of_an_untyped_literal_may_raise() {
        let folded = super::fold_whole(
            Builtin::Ceil,
            &[mixed_untyped()],
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            &ColumnContext::new(),
        )
        .expect("the builtin folds");
        assert!(folded.may_raise());
        assert!(folded.constant().is_none());
    }

    /// `ceil` of a constant integer folds, as a context may declare a
    /// numeric result for an integer it coerced.
    #[test]
    fn ceil_of_a_constant_integer_folds() {
        let folded = super::fold_whole(
            Builtin::Ceil,
            &[int(5)],
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            &ColumnContext::new(),
        )
        .expect("the builtin folds");
        assert_eq!(
            folded.constant(),
            Some(&PgValue::Numeric(PgNumeric::parse("5").expect("a number")))
        );
    }

    /// `ceil` of a value whose step carries past what PostgreSQL stores
    /// raises.
    #[test]
    fn ceil_of_a_carrying_value_raises() {
        // PostgreSQL 18.7 errors on the same step.
        let carrying = PgNumeric::parse(&("9".repeat(131_072) + ".5")).expect("a numeric");
        let folded = super::fold_whole(
            Builtin::Ceil,
            &[Evaluation::known(
                PgValue::Numeric(carrying),
                Some(Type::Builtin(BuiltinType::Numeric(None))),
            )],
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            &ColumnContext::new(),
        )
        .expect("the builtin folds");
        assert_eq!(folded.raises(), Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE));
    }

    /// `concat` joins the constant arguments.
    #[test]
    fn concat_joins_the_constant_arguments() {
        let joined = super::fold_concat(&[text("a"), text("b")]).expect("the builtin folds");
        assert_eq!(joined.constant(), Some(&PgValue::Text("ab".to_string())));
    }

    /// `concat_ws` joins the constant parts with the separator.
    #[test]
    fn concat_ws_joins_the_constant_parts() {
        let joined =
            super::fold_concat_ws(&[text(","), text("a"), text("b")], Some(default_text()))
                .expect("the builtin folds");
        assert_eq!(joined.constant(), Some(&PgValue::Text("a,b".to_string())));
        // An empty first part still takes the separator after it.
        let joined = super::fold_concat_ws(&[text(","), text(""), text("a")], Some(default_text()))
            .expect("the builtin folds");
        assert_eq!(joined.constant(), Some(&PgValue::Text(",a".to_string())));
    }

    /// `concat_ws` with a `NULL` separator is `NULL`, skipping `NULL` parts.
    #[test]
    fn concat_ws_with_a_null_separator_or_part() {
        let result = super::fold_concat_ws(
            &[Evaluation::null(Some(default_text())), text("a")],
            Some(default_text()),
        )
        .expect("the builtin folds");
        assert!(result.is_always_null());
        let result = super::fold_concat_ws(
            &[text(","), text("a"), Evaluation::null(Some(default_text()))],
            Some(default_text()),
        )
        .expect("the builtin folds");
        assert_eq!(result.constant(), Some(&PgValue::Text("a".to_string())));
    }

    /// `concat_ws` with a non-constant separator is `None`.
    #[test]
    fn concat_ws_with_a_non_constant_separator_is_none() {
        assert!(
            super::fold_concat_ws(
                &[text_len(Bound::Unbounded, Bound::Unbounded), text("a")],
                Some(default_text()),
            )
            .is_none()
        );
    }

    /// `argument_type` needs exactly one argument.
    #[test]
    fn argument_type_needs_exactly_one_argument() {
        assert!(super::argument_type(&[], &ColumnContext::new()).is_none());
        assert!(super::argument_type(&[int(1), int(2)], &ColumnContext::new()).is_none());
        assert_eq!(
            super::argument_type(&[text("x")], &ColumnContext::new()),
            Some(ScalarType::Text(TextRules::DEFAULT))
        );
    }

    /// `length` of a column bounds the count by the column's length interval.
    #[test]
    fn length_of_a_column_bounds_the_count() {
        let bounded = super::length_interval(
            &text_len(Bound::Included(2), Bound::Included(5)),
            Some(int4()),
            false,
        )
        .expect("the interval folds");
        assert!(bounded.may_be_null());
        assert!(bounded.may_be(&PgValue::Integer(3)));
        assert!(!bounded.may_be(&PgValue::Integer(6)));
    }

    /// `octet_length` of a column holds one to four bytes a character.
    #[test]
    fn octet_length_of_a_column_bounds_the_bytes_at_four_a_character() {
        for (high, most) in [(Bound::Included(5), 20), (Bound::Excluded(5), 16)] {
            let bytes =
                super::length_interval(&text_len(Bound::Included(2), high), Some(int4()), true)
                    .expect("the interval folds");
            assert!(!bytes.may_be(&PgValue::Integer(1)));
            assert!(bytes.may_be(&PgValue::Integer(2)));
            assert!(bytes.may_be(&PgValue::Integer(most)));
            assert!(!bytes.may_be(&PgValue::Integer(most + 1)));
        }
    }

    /// `length` handles unbounded, excluded and open-top length bounds.
    #[test]
    fn length_handles_the_various_length_bounds() {
        assert!(super::length_interval(&mixed_untyped(), Some(int4()), false).is_some());
        // A set holding no text bounds no length.
        let numbers =
            Evaluation::known(PgValue::Integer(1), Some(Type::Builtin(BuiltinType::Unknown)));
        assert!(super::length_interval(&numbers, Some(int4()), false).is_some());
        assert!(
            super::length_interval(
                &text_len(Bound::Excluded(5), Bound::Unbounded),
                Some(int4()),
                false
            )
            .is_some()
        );
        assert!(
            super::length_interval(
                &text_len(Bound::Included(0), Bound::Unbounded),
                Some(int4()),
                true
            )
            .is_some()
        );
        assert!(
            super::length_interval(
                &text_len(Bound::Included(0), Bound::Excluded(10)),
                Some(int4()),
                false
            )
            .is_some()
        );
    }

    /// `call_arguments` gives `None` for wildcard arguments.
    #[test]
    fn call_arguments_gives_none_for_wildcards() {
        let Expr::Function(function) = &parse("count(*)") else { panic!("expected a function") };
        let arguments = super::support::call_arguments(function);
        assert!(arguments.len() == 1 && arguments[0].is_none());
    }

    /// `call_arguments` is empty when the call has no argument list.
    #[test]
    fn call_arguments_is_empty_without_an_argument_list() {
        let function = Function {
            name: ObjectName(vec![ObjectNamePart::Identifier(sqlparser::ast::Ident::new("f"))]),
            uses_odbc_syntax: false,
            parameters: FunctionArguments::None,
            args: FunctionArguments::None,
            within_group: Vec::new(),
            filter: None,
            keep: None,
            null_treatment: None,
            over: None,
        };
        assert_eq!(crate::support::call_arguments(&function), Vec::new());
    }

    /// `count(*)` is an aggregate whose wildcard argument is never `NULL`.
    #[test]
    fn count_star_is_an_aggregate_and_never_null() {
        let context = ColumnContext::new().with_callee(
            "count",
            callee(
                Some(Builtin::Count),
                NullInput::Strict,
                NullResult::OnlyOnNullInput,
                CalleeKind::Aggregate,
                Some(int8()),
            ),
        );
        let evaluation = read(context, "count(*)");
        assert!(!evaluation.may_be_null());
        assert_eq!(evaluation.ty().cloned(), Some(int8()));
    }

    /// `count` of a column counts from zero.
    #[test]
    fn count_of_a_column_counts_from_zero() {
        let context = ColumnContext::new()
            .with_column("id", int_col())
            .with_callee("count", builtin_callee(Builtin::Count, Some(int8())));
        let evaluation = read(context, "count(id)");
        assert!(!evaluation.may_be_null());
        assert!(evaluation.may_be(&PgValue::Integer(0)));
    }

    /// A `NULL` at a called-on-null position forces the call to `NULL`.
    #[test]
    fn called_on_null_forces_null_for_a_null_position() {
        let callee = callee(
            None,
            NullInput::CalledOnNull(vec![0]),
            NullResult::AnyInput,
            CalleeKind::Normal,
            Some(int4()),
        );
        let context = ColumnContext::new().with_callee("foo", Callee { error: false, ..callee });
        let evaluation = read(context, "foo(NULL)");
        assert!(evaluation.is_always_null());
    }

    /// A function returning `NULL` only on `NULL` input with no argument
    /// that may be `NULL` is never `NULL`.
    #[test]
    fn a_null_only_on_null_input_call_over_non_null_arguments_is_never_null() {
        let only_on_null_input = |null_input| {
            callee(None, null_input, NullResult::OnlyOnNullInput, CalleeKind::Normal, Some(int4()))
        };
        let context = || {
            ColumnContext::new()
                .with_column("id", int_col())
                .with_callee("now", only_on_null_input(NullInput::Strict))
                .with_callee("f", only_on_null_input(NullInput::CalledOnNull(vec![1])))
        };
        assert!(!read(context(), "now() IS NULL").may_be_true());
        assert!(!read(context(), "f(id, 1)").may_be_null());
        assert!(read(context(), "f(1, id)").may_be_null());
    }

    /// A nulling position past the written arguments names a defaulted
    /// argument, which may be `NULL`.
    #[test]
    fn a_nulling_position_past_the_arguments_may_be_null() {
        let context = ColumnContext::new().with_callee(
            "f",
            callee(
                None,
                NullInput::CalledOnNull(vec![1]),
                NullResult::OnlyOnNullInput,
                CalleeKind::Normal,
                Some(int4()),
            ),
        );
        assert!(read(context, "f(1)").may_be_null());
    }

    /// A function that may return `NULL` on any input stays nullable over
    /// non-`NULL` arguments.
    #[test]
    fn an_any_input_call_over_non_null_arguments_may_be_null() {
        let context = ColumnContext::new().with_callee(
            "drawn",
            callee(None, NullInput::Strict, NullResult::AnyInput, CalleeKind::Normal, Some(int4())),
        );
        assert!(read(context, "drawn() IS NULL").may_be_true());
    }

    /// A strict call over a `NULL` argument is nullable but not forced `NULL`.
    #[test]
    fn a_strict_call_over_a_nullable_argument_is_nullable() {
        let context = ColumnContext::new().with_column("id", int_col()).with_callee(
            "abs",
            builtin_callee(Builtin::Abs, Some(Type::Builtin(BuiltinType::Numeric(None)))),
        );
        let evaluation = read(context, "abs(id)");
        assert!(evaluation.may_be_null());
        assert!(!evaluation.is_always_null());
    }

    /// A callee body refines the call's reading.
    #[test]
    fn a_callee_body_refines_the_call() {
        let context = ColumnContext::new()
            .with_column("id", int_col())
            .with_callee(
                "foo",
                callee(
                    None,
                    NullInput::Strict,
                    NullResult::AnyInput,
                    CalleeKind::Normal,
                    Some(int4()),
                ),
            )
            .with_body(0, int(7));
        let evaluation = read(context, "foo(id)");
        assert!(evaluation.may_be(&PgValue::Integer(7)));
    }

    /// A call may raise where a callee it reaches may, as the context
    /// declares it and as a builtin fold or a read body tightens it.
    #[test]
    fn a_call_raises_where_a_reachable_callee_may() {
        let declared = |error| {
            Callee {
                error,
                ..callee(
                    None,
                    NullInput::Strict,
                    NullResult::AnyInput,
                    CalleeKind::Normal,
                    Some(int4()),
                )
            }
        };
        let read_f = |callees: Vec<Callee>, sql| {
            let context = callees
                .into_iter()
                .fold(ColumnContext::new(), |context, callee| context.with_callee("f", callee));
            read(context, sql)
        };
        assert!(read_f(vec![declared(true)], "f(1)").may_raise());
        assert!(read_f(vec![declared(true)], "f()").may_raise());
        assert!(!read_f(vec![declared(false)], "f(1)").may_raise());
        assert!(read_f(vec![declared(false), declared(true)], "f(1)").may_raise());
        // A strict callee does not run on a `NULL` argument, and one called
        // on `NULL` input does.
        assert!(!read_f(vec![declared(true)], "f(NULL)").may_raise());
        let called_on_null =
            Callee { null_input: NullInput::CalledOnNull(vec![0]), ..declared(true) };
        assert!(read_f(vec![called_on_null], "f(NULL)").may_raise());
        let aggregate = |error| Callee { kind: CalleeKind::Aggregate, ..declared(error) };
        assert!(read_f(vec![aggregate(true)], "f(1)").may_raise());
        assert!(!read_f(vec![aggregate(false)], "f(1)").may_raise());
        // A body that never raises answers for the callee.
        let context = ColumnContext::new().with_callee("f", declared(true)).with_body(0, int(7));
        assert!(!read(context, "f(1)").may_raise());
        // A builtin raises only where its fold does.
        let context = ColumnContext::new()
            .with_column("note", text_len(Bound::Unbounded, Bound::Unbounded))
            .with_callee("lower", builtin_callee(Builtin::Lower, Some(default_text())));
        assert!(!read(context, "lower(note)").may_raise());
    }

    /// The `length` and `octet_length` folds reach their builtin arms.
    #[test]
    fn length_and_octet_length_calls_fold() {
        let context = ColumnContext::new()
            .with_callee("length", builtin_callee(Builtin::Length, Some(int4())));
        assert_eq!(read(context, "length('ab')").constant(), Some(&PgValue::Integer(2)));
        let context = ColumnContext::new()
            .with_callee("octet_length", builtin_callee(Builtin::OctetLength, Some(int4())));
        assert_eq!(read(context, "octet_length('héllo')").constant(), Some(&PgValue::Integer(6)));
    }

    /// The `lower`, `upper`, `btrim`, `abs`, `concat` and `concat_ws` arms.
    #[test]
    fn the_builtin_calls_reach_their_fold_arms() {
        let context = ColumnContext::new()
            .with_callee("lower", builtin_callee(Builtin::Lower, Some(default_text())));
        assert_eq!(read(context, "lower('abc')").ty().cloned(), Some(default_text()));
        let context = ColumnContext::new()
            .with_callee("upper", builtin_callee(Builtin::Upper, Some(default_text())));
        assert_eq!(read(context, "upper('abc')").ty().cloned(), Some(default_text()));
        let context = ColumnContext::new()
            .with_callee("btrim", builtin_callee(Builtin::Btrim, Some(default_text())));
        assert_eq!(
            read(context, "btrim('  hi  ')").constant(),
            Some(&PgValue::Text("hi".to_string()))
        );
        let context = ColumnContext::new().with_callee(
            "abs",
            builtin_callee(Builtin::Abs, Some(Type::Builtin(BuiltinType::Numeric(None)))),
        );
        assert_eq!(read(context, "abs(-5)").constant(), Some(&PgValue::Integer(5)));
        let context = ColumnContext::new().with_callee(
            "abs",
            builtin_callee(Builtin::Abs, Some(Type::Builtin(BuiltinType::Numeric(None)))),
        );
        assert!(read(context, "abs((-32768)::smallint)").always_raises());
        let context = ColumnContext::new()
            .with_callee("concat", builtin_callee(Builtin::Concat, Some(default_text())));
        assert_eq!(
            read(context, "concat('a', 'b')").constant(),
            Some(&PgValue::Text("ab".to_string()))
        );
        let context = ColumnContext::new()
            .with_callee("concat_ws", builtin_callee(Builtin::ConcatWs, Some(default_text())));
        assert_eq!(
            read(context, "concat_ws(',', 'a', 'b')").constant(),
            Some(&PgValue::Text("a,b".to_string()))
        );
    }

    /// The array-size fold refuses the arguments it cannot read and keeps
    /// the raise of an untyped literal at either position.
    #[test]
    fn the_array_size_fold_refuses_what_it_cannot_read() {
        let context = ColumnContext::new();
        // A wrong arity names no function.
        assert!(
            super::fold_array_size(Builtin::Cardinality, &[], Some(int4()), &context).is_none()
        );
        assert!(
            super::fold_array_size(
                Builtin::ArrayLength,
                &[array(vec![Some(PgValue::Integer(3))])],
                Some(int4()),
                &context
            )
            .is_none()
        );
        // A builtin outside the five names no fold.
        assert!(
            super::fold_array_size(Builtin::Length, &[text("ab")], Some(int4()), &context)
                .is_none()
        );
        // An argument the fold cannot read as an array stays unknown.
        assert!(
            super::fold_array_size(Builtin::Cardinality, &[int_col()], Some(int4()), &context)
                .is_none()
        );
        // A constant that is not an array stays unknown.
        assert!(
            super::fold_array_size(Builtin::Cardinality, &[int(5)], Some(int4()), &context)
                .is_none()
        );
        // An untyped literal array reads through the array type's input,
        // which may refuse it.
        let folded = super::fold_array_size(
            Builtin::Cardinality,
            &[mixed_untyped()],
            Some(int4()),
            &context,
        )
        .expect("the literal keeps the raise");
        assert!(folded.may_raise());
        assert!(folded.constant().is_none());
        // A literal array over a nullable dimension column keeps the
        // column's nullability, because the functions are strict.
        let folded = super::fold_array_size(
            Builtin::ArrayLength,
            &[mixed_untyped(), int_col()],
            Some(int4()),
            &context,
        )
        .expect("the literal keeps the raise");
        assert!(folded.may_be_null());
        assert!(folded.may_raise());
        // An untyped literal dimension keeps the raise of the integer input.
        let folded = super::fold_array_size(
            Builtin::ArrayLength,
            &[array(vec![Some(PgValue::Integer(3))]), mixed_untyped()],
            Some(int4()),
            &context,
        )
        .expect("the dimension keeps the raise");
        assert!(folded.may_raise());
        assert!(folded.constant().is_none());
        // A dimension the fold cannot read stays unknown.
        assert!(
            super::fold_array_size(
                Builtin::ArrayLength,
                &[array(vec![Some(PgValue::Integer(3))]), int_col()],
                Some(int4()),
                &context
            )
            .is_none()
        );
        assert!(
            super::fold_array_size(
                Builtin::ArrayLength,
                &[array(vec![Some(PgValue::Integer(3))]), text("1")],
                Some(int4()),
                &context
            )
            .is_none()
        );
    }

    /// Rounding a constant whose carry passes what PostgreSQL stores raises.
    #[test]
    fn rounding_a_constant_past_storage_raises() {
        let folded = super::fold_builtin(
            Builtin::Round,
            &[num(&("9".repeat(131_072) + ".5"))],
            Some(Type::Builtin(BuiltinType::Numeric(None))),
            &ColumnContext::new(),
        )
        .expect("the fold answers");
        assert_eq!(folded.raises(), Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE));
    }

    /// A decisive branch stops the `CASE` search, and so does a condition
    /// that raises on every row.
    #[test]
    fn a_decisive_case_branch_stops_the_search() {
        let decisive = read(ColumnContext::new(), "CASE WHEN true THEN 2 ELSE 3 END");
        assert_eq!(decisive.constant(), Some(&PgValue::Integer(2)));
        let skipped = read(ColumnContext::new(), "CASE WHEN true THEN 2 WHEN false THEN 3 END");
        assert_eq!(skipped.constant(), Some(&PgValue::Integer(2)));
        assert!(read(ColumnContext::new(), "CASE WHEN 1 / 0 = 1 THEN 2 END").always_raises());
    }

    /// The `CASE` else reads when the end is reachable, `NULL` without it.
    #[test]
    fn a_case_reads_the_else_when_the_end_is_reachable() {
        let context = ColumnContext::new().with_column("id", int_col());
        let with_else = read(context, "CASE WHEN id = 1 THEN 2 ELSE 3 END");
        assert!(with_else.may_be(&PgValue::Integer(2)));
        assert!(with_else.may_be(&PgValue::Integer(3)));
        let context = ColumnContext::new().with_column("id", int_col());
        let no_else = read(context, "CASE WHEN id = 1 THEN 2 END");
        assert!(no_else.may_be_null());
    }

    /// Non-decisive branches keep every branch result open.
    #[test]
    fn non_decisive_case_branches_keep_their_results() {
        let context = ColumnContext::new().with_column("id", int_col());
        let evaluation = read(context, "CASE WHEN id = 1 THEN 2 WHEN id = 2 THEN 3 END");
        assert!(evaluation.may_be(&PgValue::Integer(2)));
        assert!(evaluation.may_be(&PgValue::Integer(3)));
        assert!(evaluation.may_be_null());
    }

    /// A simple `CASE` matches the operand.
    #[test]
    fn a_simple_case_matches_the_operand() {
        let context = ColumnContext::new().with_column("id", int_col());
        let evaluation = read(context, "CASE id WHEN 1 THEN 2 END");
        assert!(evaluation.may_be(&PgValue::Integer(2)));
    }

    /// A `CASE` of untyped `NULL`s alone resolves to `text`, which `IS
    /// UNKNOWN` refuses.
    #[test]
    fn a_case_of_untyped_nulls_resolves_to_text() {
        let evaluation = read(ColumnContext::new(), "CASE WHEN true THEN NULL END");
        assert_eq!(evaluation.ty().cloned(), Some(default_text()));
        let tested =
            read(ColumnContext::new(), "(CASE WHEN true THEN NULL ELSE NULL END) IS UNKNOWN");
        assert!(tested.may_raise());
    }

    /// `ANY` keeps the raise of an operand it cannot list, and an operand of
    /// a scalar type is not the array it needs.
    #[test]
    fn any_keeps_the_raise_of_an_unlisted_operand() {
        let context =
            ColumnContext::new().with_column("t", text_len(Bound::Unbounded, Bound::Unbounded));
        assert!(read(context, "5 = ANY (CAST(t AS INT[]))").may_raise());
        let context = ColumnContext::new().with_column("i", int_col());
        assert!(read(context, "5 > ANY (i)").may_raise());
    }

    /// A simple `CASE` reads an untyped operand as `text`, which a number does
    /// not compare with.
    #[test]
    fn a_simple_case_reads_an_untyped_operand_as_text() {
        assert!(read(ColumnContext::new(), "CASE '1' WHEN 0 THEN 1 END").may_raise());
        assert!(read(ColumnContext::new(), "CASE NULL WHEN -1 THEN 1 END").may_raise());
        let matched = read(ColumnContext::new(), "CASE '1' WHEN '1' THEN 1 END");
        assert_eq!(matched.constant(), Some(&PgValue::Integer(1)));
        assert!(!matched.may_raise());
    }

    /// Parentheses around the array of an `ANY` leave its members read.
    #[test]
    fn any_reads_a_parenthesised_array() {
        assert!(read(ColumnContext::new(), "5 <> ALL ((ARRAY[NULL]))").may_raise());
        let evaluation = read(ColumnContext::new(), "5 = ANY ((ARRAY[1, 2]))");
        assert!(!evaluation.may_be_true() && evaluation.may_be_false());
    }

    /// `IN` over a list reads the members, including a `NULL`.
    #[test]
    fn in_list_reads_the_members() {
        assert!(
            read(ColumnContext::new().with_column("id", int_col()), "id IN (1, 2)").may_be_true()
        );
        assert!(
            read(ColumnContext::new().with_column("id", int_col()), "id IN (1, NULL)")
                .may_be_true()
        );
        assert!(
            read(ColumnContext::new().with_column("id", int_col()), "id NOT IN (1, 2)")
                .may_be_true()
        );
    }

    /// `IN` over a subquery reads the query's columns.
    #[test]
    fn in_subquery_reads_the_query() {
        let context =
            ColumnContext::new().with_column("id", int_col()).with_query(Rows::ONE, int_col());
        assert!(read(context, "id IN (SELECT id FROM t)").may_be_true());
        let context = ColumnContext::new().with_column("id", int_col());
        assert!(read(context, "id IN (SELECT id FROM t)").may_be_null());
    }

    fn int_not_null() -> Evaluation {
        Evaluation::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            false,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
    }

    /// The context of non-`NULL` `o` and `k` beside a query projecting
    /// `columns` over `rows`.
    fn row_context(rows: Rows, columns: Vec<Evaluation>) -> ColumnContext {
        ColumnContext::new()
            .with_column("o", int_not_null())
            .with_column("k", int_not_null())
            .with_query_columns(rows, columns)
    }

    /// A row compared with a subquery of non-`NULL` columns that never
    /// raises never raises, and is never `NULL` under equality.
    #[test]
    fn a_row_against_a_subquery_compares_field_by_field() {
        let rows = Rows { none: true, one: true, many: true };
        for condition in [
            "(o, k) IN (SELECT * FROM t)",
            "(o, k) NOT IN (SELECT * FROM t)",
            "(o, k) = ANY (SELECT * FROM t)",
            "(o, k) <> ALL (SELECT * FROM t)",
        ] {
            let evaluation =
                read(row_context(rows, vec![int_not_null(), int_not_null()]), condition);
            assert!(evaluation.may_be_true() && evaluation.may_be_false(), "{condition}");
            assert!(!evaluation.may_be_null() && !evaluation.may_raise(), "{condition}");
        }
        let ordered = read(
            row_context(rows, vec![int_not_null(), int_not_null()]),
            "(o, k) < ANY (SELECT * FROM t)",
        );
        assert!(!ordered.may_raise());
    }

    /// A row is equal to a query row when every field pair is, unequal when
    /// one pair is, and `NULL` otherwise.
    #[test]
    fn a_row_against_a_subquery_takes_three_valued_equality() {
        let context = || row_context(Rows::ONE, vec![int(1), int(2)]);
        let constant = |sql: &str| read(context(), sql).constant_value().cloned();
        assert_eq!(constant("(1, 2) IN (SELECT * FROM t)"), Some(PgValue::Boolean(true)));
        assert_eq!(constant("(1, 3) IN (SELECT * FROM t)"), Some(PgValue::Boolean(false)));
        assert_eq!(constant("(3, NULL) IN (SELECT * FROM t)"), Some(PgValue::Boolean(false)));
        assert_eq!(constant("(1, 3) <> ALL (SELECT * FROM t)"), Some(PgValue::Boolean(true)));
        assert!(read(context(), "(1, NULL) IN (SELECT * FROM t)").is_always_null());
        assert!(read(context(), "(1, NULL) NOT IN (SELECT * FROM t)").is_always_null());
    }

    /// An empty query reads `FALSE` to `IN` and `TRUE` to `ALL`.
    #[test]
    fn a_row_against_an_empty_subquery_reads_the_quantifier() {
        let context = || row_context(Rows::NONE, vec![int_not_null(), int_not_null()]);
        let constant = |sql: &str| read(context(), sql).constant_value().cloned();
        assert_eq!(constant("(o, k) IN (SELECT * FROM t)"), Some(PgValue::Boolean(false)));
        assert_eq!(constant("(o, NULL) = ALL (SELECT * FROM t)"), Some(PgValue::Boolean(true)));
    }

    /// A row and a query of different widths, or a field pair that does not
    /// compare, raise.
    #[test]
    fn a_row_against_a_subquery_raises_on_mismatched_columns() {
        let raises = |columns: Vec<Evaluation>, sql: &str| {
            read(row_context(Rows::ONE, columns), sql).always_raises()
        };
        assert!(raises(vec![int_not_null()], "(o, k) IN (SELECT * FROM t)"));
        assert!(raises(vec![int_not_null(); 3], "(o, k) = ANY (SELECT * FROM t)"));
        assert!(raises(vec![int_not_null(); 2], "o IN (SELECT * FROM t)"));
        let boolean =
            Evaluation::known(PgValue::Boolean(true), Some(Type::Builtin(BuiltinType::Boolean)));
        let context = row_context(Rows::ONE, vec![int_not_null(), boolean]);
        assert!(read(context, "(o, k) IN (SELECT * FROM t)").may_raise());
    }

    /// PostgreSQL's `ROW(...)` is a row constructor, one field included,
    /// while a quoted `"row"` names a function.
    #[test]
    fn a_row_keyword_call_against_a_subquery_reads_as_a_row() {
        let rows = Rows { none: true, one: true, many: true };
        let two = || row_context(rows, vec![int_not_null(), int_not_null()]);
        for condition in ["ROW(o, k) IN (SELECT * FROM t)", "ROW(o, k) <> ALL (SELECT * FROM t)"] {
            let evaluation = read(two(), condition);
            assert!(evaluation.may_be_true() && evaluation.may_be_false(), "{condition}");
            assert!(!evaluation.may_be_null() && !evaluation.may_raise(), "{condition}");
        }
        let one = read(row_context(rows, vec![int_not_null()]), "ROW(o) IN (SELECT * FROM t)");
        assert!(!one.may_be_null() && !one.may_raise());
        let constants = row_context(Rows::ONE, vec![int(1), int(2)]);
        assert!(read(constants, "ROW(1, NULL) IN (SELECT * FROM t)").is_always_null());
        assert!(read(two(), "\"row\"(o, k) IN (SELECT * FROM t)").may_raise());
    }

    /// A dialect that does not read `ROW(...)` as a row keeps the call
    /// unknown.
    #[test]
    fn a_row_keyword_call_stays_unknown_outside_postgres() {
        let mut context = row_context(Rows::ONE, vec![int_not_null(), int_not_null()]);
        let evaluation = crate::evaluate(
            &parse("ROW(o, k) IN (SELECT * FROM t)"),
            &sqlparser::dialect::GenericDialect {},
            &mut context,
            &crate::Guarantees::new(),
        )
        .expect("the context resolves");
        assert!(evaluation.may_raise() && evaluation.may_be_null());
    }

    /// `= ANY` over a row constructor reads the members and the raise.
    #[test]
    fn any_over_a_tuple_reads_the_members_and_the_raise() {
        let evaluation = read(ColumnContext::new(), "1 = ANY ((1, 2))");
        assert_eq!(evaluation.constant_value(), Some(&PgValue::Boolean(true)));
        assert!(evaluation.may_raise());
    }

    /// `IN UNNEST` stays unknown.
    #[test]
    fn in_unnest_is_unknown() {
        let context = ColumnContext::new().with_column("id", int_col());
        let evaluation = read(context, "id IN UNNEST(ARRAY[1, 2])");
        assert!(evaluation.may_be_true());
        assert!(evaluation.may_be_false());
    }

    /// `IN` of an impossible value is impossible.
    #[test]
    fn in_of_an_impossible_value_is_impossible() {
        let context = ColumnContext::new()
            .with_column("x", Evaluation::impossible(Some(Type::Builtin(BuiltinType::Boolean))));
        let evaluation = read(context, "x IN (1, 2)");
        assert!(evaluation.is_impossible());
    }

    /// `LIKE` stays unknown with `NULL` propagation.
    #[test]
    fn like_stays_unknown_with_null_propagation() {
        let context =
            ColumnContext::new().with_column("name", text_len(Bound::Unbounded, Bound::Unbounded));
        let nullable = read(context, "name LIKE 'a%'");
        assert!(nullable.may_be_null());
        assert!(nullable.may_be_true());
        let constant = read(ColumnContext::new(), "'abc' LIKE 'a%'");
        assert!(!constant.may_be_null());
    }

    /// A pattern ending with its escape character, an escape of more than one
    /// character and a malformed `SIMILAR TO` pattern may raise, and a `NULL`
    /// escape reads `NULL`.
    #[test]
    fn a_like_pattern_and_escape_may_raise() {
        let context = || {
            ColumnContext::new().with_column("name", text_len(Bound::Unbounded, Bound::Unbounded))
        };
        assert!(read(context(), "name LIKE 'a\\'").may_raise());
        assert!(read(context(), "name ILIKE 'a#' ESCAPE '#'").may_raise());
        assert!(read(context(), "name LIKE 'a' ESCAPE 'ab'").may_raise());
        assert!(read(context(), "name SIMILAR TO '('").may_raise());
        assert!(!read(context(), "name LIKE 'a\\%'").may_raise());
        assert!(!read(context(), "name LIKE 'a#' ESCAPE ''").may_raise());
        assert!(read(ColumnContext::new(), "'x' LIKE 'a' ESCAPE NULL").may_be_null());
        // A pattern or an escape the evaluator does not know may raise.
        let columns = || context().with_column("p", text_len(Bound::Unbounded, Bound::Unbounded));
        assert!(read(columns(), "name LIKE p").may_raise());
        assert!(read(columns(), "name LIKE 'a' ESCAPE p").may_raise());
    }

    /// `LIKE` of an impossible value is impossible.
    #[test]
    fn like_of_an_impossible_value_is_impossible() {
        let context = ColumnContext::new()
            .with_column("x", Evaluation::impossible(Some(Type::Builtin(BuiltinType::Boolean))));
        let evaluation = read(context, "x LIKE 'a%'");
        assert!(evaluation.is_impossible());
    }

    /// `ANY` and `ALL` over a list.
    #[test]
    fn any_and_all_over_a_list() {
        assert!(
            read(ColumnContext::new().with_column("id", int_col()), "id = ANY(ARRAY[1, 2])")
                .may_be_true()
        );
        assert!(
            read(ColumnContext::new().with_column("id", int_col()), "id = ALL(ARRAY[1, 2])")
                .may_be_false()
        );
    }

    /// `= ANY` over a fractional member keeps the member, so an integer may
    /// differ from it.
    #[test]
    fn any_over_a_fractional_member_may_be_false_for_an_integer() {
        let context = ColumnContext::new().with_column("id", int_col());
        let evaluation = read(context, "id = ANY(ARRAY[1.5])");
        assert!(evaluation.may_be_false());
    }

    /// `ANY` with a `NULL` member is `NULL` on its true rows.
    #[test]
    fn any_with_a_null_member_is_null_on_true() {
        let context = ColumnContext::new().with_column("id", int_col());
        let evaluation = read(context, "id = ANY(ARRAY[1, NULL])");
        assert!(evaluation.may_be_null());
    }

    /// An empty `ANY` reads false and an empty `ALL` reads true.
    #[test]
    fn empty_any_reads_false_and_empty_all_reads_true() {
        let context =
            ColumnContext::new().with_column("id", int_col()).with_query(Rows::NONE, int_col());
        let any = read(context, "id = ANY(SELECT id FROM t)");
        assert!(!any.may_be_true());
        assert!(any.may_be_false());
        assert!(!any.may_be_null());
        let context =
            ColumnContext::new().with_column("id", int_col()).with_query(Rows::NONE, int_col());
        let all = read(context, "id = ALL(SELECT id FROM t)");
        assert!(!all.may_be_false());
        assert!(all.may_be_true());
        assert!(!all.may_be_null());
    }

    /// `ANY` over a non-constant member stays unknown.
    #[test]
    fn any_over_a_non_constant_member_is_unknown() {
        let context =
            ColumnContext::new().with_column("id", int_col()).with_column("other", int_col());
        let evaluation = read(context, "id = ANY(ARRAY[other])");
        assert!(evaluation.may_be_true());
        assert!(evaluation.may_be_false());
    }

    /// `ANY` over a subquery reads the query's columns and emptiness.
    #[test]
    fn any_over_a_subquery_reads_the_query() {
        let context = ColumnContext::new()
            .with_column("id", int_col())
            .with_query(Rows { none: true, one: true, many: false }, int_col());
        assert!(read(context, "id = ANY(SELECT id FROM t)").may_be_true());
        let context =
            ColumnContext::new().with_column("id", int_col()).with_query(Rows::ONE, int_col());
        assert!(read(context, "id = ANY(SELECT id FROM t)").may_be_true());
        let context = ColumnContext::new().with_column("id", int_col());
        assert!(read(context, "id = ANY(SELECT id FROM t)").may_be_null());
    }

    /// A subquery's rows may hold any of the values its column may hold, so
    /// an `ANY` row may fail every member and an `ALL` row may satisfy every
    /// member.
    #[test]
    fn a_subquery_row_may_hold_any_of_its_values() {
        let id = Evaluation::known(PgValue::Integer(1), Some(int4()));
        let column = Evaluation::new(
            Some(int4()),
            false,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(1), PgValue::Integer(2)])),
        );
        let rows = Rows { none: false, one: true, many: true };
        let context =
            || ColumnContext::new().with_column("id", id.clone()).with_query(rows, column.clone());
        assert!(read(context(), "id = ANY(SELECT id FROM t)").may_be_false());
        assert!(read(context(), "id = ALL(SELECT id FROM t)").may_be_true());
    }

    /// The context of a constant `id` beside a subquery column that may be
    /// `NULL` and holds one or many of its listed rows.
    fn nullable_subquery(id: &PgValue) -> ColumnContext {
        let column = Evaluation::new(
            Some(int4()),
            true,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(1), PgValue::Integer(2)])),
        );
        let rows = Rows { none: false, one: true, many: true };
        ColumnContext::new()
            .with_column("id", Evaluation::known(id.clone(), Some(int4())))
            .with_query(rows, column)
    }

    /// A subquery column that may be `NULL` need not hold a `NULL` row, so an
    /// `ANY` may still fail every row and an `ALL` may still satisfy every row.
    #[test]
    fn a_nullable_subquery_column_need_not_hold_a_null_row() {
        let id = PgValue::Integer(3);
        let context = || nullable_subquery(&id);
        assert!(read(context(), "id = ANY(SELECT id FROM t)").may_be_false());
        assert!(read(context(), "id <> ALL(SELECT id FROM t)").may_be_true());
        // A column holding only `NULL` reads `NULL` on every row set.
        let rows = Rows { none: false, one: true, many: true };
        let context = ColumnContext::new()
            .with_column("id", Evaluation::known(id.clone(), Some(int4())))
            .with_query(rows, Evaluation::null(Some(int4())));
        assert!(read(context, "id = ANY(SELECT id FROM t)").is_always_null());
        // An array's `NULL` element is in every member set.
        let context =
            || ColumnContext::new().with_column("id", Evaluation::known(id.clone(), Some(int4())));
        assert!(!read(context(), "id = ANY(ARRAY[1, NULL])").may_be_false());
        assert!(!read(context(), "id <> ALL(ARRAY[1, NULL])").may_be_true());
    }

    /// A subquery column that may be `NULL` may hold only `NULL` rows, which
    /// read `NULL` whatever the members a value matches.
    #[test]
    fn a_nullable_subquery_column_may_hold_only_null_rows() {
        let id = PgValue::Integer(1);
        let context = || nullable_subquery(&id);
        assert!(read(context(), "id = ANY(SELECT id FROM t)").may_be_null());
        assert!(read(context(), "id <> ALL(SELECT id FROM t)").may_be_null());
        assert!(read(context(), "id < ANY(SELECT id FROM t)").may_be_null());
    }

    /// `ANY` of an impossible value is impossible, whatever the operator.
    #[test]
    fn any_of_an_impossible_value_is_impossible() {
        for sql in ["x = ANY(ARRAY[1])", "x ~~ ANY(ARRAY['a'])"] {
            let context = ColumnContext::new().with_column(
                "x",
                Evaluation::impossible(Some(Type::Builtin(BuiltinType::Boolean))),
            );
            assert!(read(context, sql).is_impossible(), "{sql}");
        }
    }

    /// `EXISTS` reads the subquery's row count.
    #[test]
    fn exists_reads_the_row_count() {
        assert!(
            read(ColumnContext::new().with_query(Rows::ONE, int_col()), "EXISTS (SELECT 1)")
                .may_be_true()
        );
        assert!(
            !read(ColumnContext::new().with_query(Rows::ONE, int_col()), "EXISTS (SELECT 1)")
                .may_be_false()
        );
        let context = ColumnContext::new().with_query(Rows::NONE, int_col());
        assert!(read(context, "EXISTS (SELECT 1)").may_be_false());
        let context = ColumnContext::new().with_query(Rows::NONE, int_col());
        assert!(read(context, "NOT EXISTS (SELECT 1)").may_be_true());
        let context = ColumnContext::new().with_query(Rows::ANY, int_col());
        let unknown = read(context, "EXISTS (SELECT 1)");
        assert!(unknown.may_be_true());
        assert!(unknown.may_be_false());
    }

    /// A scalar subquery reads the query's column and row count.
    #[test]
    fn a_scalar_subquery_reads_the_query() {
        let context = ColumnContext::new();
        assert_eq!(read(context, "(SELECT 1)").ty().cloned(), None);
        let context = ColumnContext::new()
            .with_query(Rows { none: false, one: false, many: true }, int_col());
        assert!(read(context, "(SELECT 1)").may_raise());
        let context = ColumnContext::new().with_query(Rows::ONE, int_col());
        assert!(matches!(read(context, "(SELECT 1)").values(), Values::Unlisted(_)));
    }

    /// `IS UNKNOWN` reads as `IS NULL` over a `boolean`, and PostgreSQL
    /// refuses it over another type.
    #[test]
    fn is_unknown_reads_as_is_null() {
        let flag = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Boolean)),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let evaluation = read(ColumnContext::new().with_column("flag", flag), "flag IS UNKNOWN");
        assert!(evaluation.may_be_true());
        assert!(evaluation.may_be_false());
        let refused = read(ColumnContext::new().with_column("id", int_col()), "id IS UNKNOWN");
        assert_eq!(refused.parse_refusal(), Some(Raises::Only(sqlstate::pg::DATATYPE_MISMATCH)));
    }

    /// `IS DISTINCT FROM` is never `NULL`.
    #[test]
    fn is_distinct_from_is_never_null() {
        assert!(
            !read(ColumnContext::new().with_column("id", int_col()), "id IS DISTINCT FROM 1")
                .may_be_null()
        );
        assert!(
            !read(ColumnContext::new().with_column("id", int_col()), "id IS NOT DISTINCT FROM 1")
                .may_be_null()
        );
    }

    /// `IS DISTINCT FROM` of an impossible side is impossible.
    #[test]
    fn is_distinct_from_an_impossible_side_is_impossible() {
        let context = ColumnContext::new()
            .with_column("x", Evaluation::impossible(Some(Type::Builtin(BuiltinType::Boolean))));
        let evaluation = read(context, "x IS DISTINCT FROM 1");
        assert!(evaluation.is_impossible());
    }

    /// The operand comparison of a `CASE` carries its type refusal.
    #[test]
    fn a_case_operand_comparison_refusal_raises() {
        let context = ColumnContext::new().with_column(
            "d",
            Evaluation::new(
                Some(Type::Builtin(BuiltinType::Date)),
                true,
                Raises::Never,
                Values::Unlisted(crate::domain::Unlisted::any()),
            ),
        );
        assert!(read(context, "CASE d WHEN 1 THEN 2 END").may_raise());
        // A branch no row reaches still refuses its types.
        assert!(read(ColumnContext::new(), "CASE WHEN false THEN true + 1 ELSE 1 END").may_raise());
    }

    /// `abs` over an integer range holding the type's minimum may raise.
    #[test]
    fn abs_over_a_range_holding_the_minimum_may_raise() {
        let int4 = Some(Type::Builtin(BuiltinType::Integer));
        let small = Evaluation::new(
            int4.clone(),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted {
                numbers: Interval {
                    low: Bound::Included(PgNumeric::from(0)),
                    high: Bound::Included(PgNumeric::from(100)),
                },
                ..Unlisted::any()
            }),
        );
        let context = || {
            ColumnContext::new()
                .with_column("x", int_col())
                .with_column("y", small.clone())
                .with_callee("abs", builtin_callee(Builtin::Abs, int4.clone()))
        };
        assert!(read(context(), "abs(x)").may_raise());
        assert!(!read(context(), "abs(y)").may_raise());
        // An untyped literal is read through a number type's input.
        assert!(read(context(), "abs('abc')").may_raise());
    }

    /// Branch, member and list values are read as the type they join to.
    #[test]
    fn joined_values_take_the_joined_type() {
        let read = |sql: &str| read(ColumnContext::new().with_column("x", int_col()), sql);
        let literal = read("CASE WHEN false THEN -1 ELSE '1' END");
        assert!(literal.may_be(&PgValue::Integer(1)));
        assert!(read("CASE WHEN false THEN '' ELSE 0.0 END").may_raise());
        let float = read("CASE WHEN true THEN 2147483647 ELSE 1.5::real END");
        assert_eq!(float.ty().cloned(), Some(Type::Builtin(BuiltinType::Real)));
        // PostgreSQL 18.7 reads the integer as the `real` 2147483648.
        assert_eq!(float.constant_value(), Some(&PgValue::Float4(PgFloat4::from(2_147_483_648.0))));
        assert!(read("x = ANY (ARRAY['1'])").may_raise());
        assert!(read("'a' = ANY (ARRAY[x])").may_raise());
        assert!(read("'1' IN ('', 1)").may_raise());
        assert!(!read("'1' IN ('2', 1)").may_raise());
        // Branches of untyped literals alone join to `text`.
        let text = read("CASE WHEN x = 1 THEN 'a' ELSE 'b' END");
        assert_eq!(text.ty().cloned(), Some(Type::Builtin(BuiltinType::Text)));
        assert!(text.may_be(&PgValue::Text("a".to_string())));
    }

    /// A call no known function answers may raise.
    #[test]
    fn a_call_without_a_known_callee_may_raise() {
        assert!(read(ColumnContext::new(), "f(1)").may_raise());
    }

    /// The arguments' raise and the strictness null wrap the body's reading.
    #[test]
    fn a_body_refinement_keeps_the_wrapper_outcomes() {
        let context = ColumnContext::new()
            .with_callee(
                "f",
                callee(
                    None,
                    NullInput::Strict,
                    NullResult::AnyInput,
                    CalleeKind::Normal,
                    Some(int4()),
                ),
            )
            .with_body(0, Evaluation::known(PgValue::Integer(1), Some(int4())));
        assert!(read(context, "f(1 / 0)").may_raise());
        let context = ColumnContext::new()
            .with_callee(
                "g",
                callee(
                    None,
                    NullInput::Strict,
                    NullResult::AnyInput,
                    CalleeKind::Normal,
                    Some(int4()),
                ),
            )
            .with_body(0, Evaluation::raising(Some(int4()), Some(pg::DIVISION_BY_ZERO)));
        assert_eq!(read(context, "g(5)").raises(), Raises::Only(pg::DIVISION_BY_ZERO));
        let context = ColumnContext::new()
            .with_column("id", int_col())
            .with_callee(
                "foo",
                callee(
                    None,
                    NullInput::Strict,
                    NullResult::AnyInput,
                    CalleeKind::Normal,
                    Some(int4()),
                ),
            )
            .with_body(0, Evaluation::known(PgValue::Integer(7), Some(int4())));
        let evaluation = read(context, "foo(id)");
        assert!(evaluation.may_be(&PgValue::Integer(7)));
        assert!(evaluation.may_be_null());
    }

    /// A folded builtin keeps the error its arguments may raise.
    #[test]
    fn a_folded_builtin_keeps_its_arguments_error() {
        let context = ColumnContext::new().with_callee(
            "length",
            callee(
                Some(Builtin::Length),
                NullInput::Strict,
                NullResult::OnlyOnNullInput,
                CalleeKind::Normal,
                Some(int4()),
            ),
        );
        assert!(read(context, "length('a' || 1 / 0)").may_raise());
    }

    /// `IS [NOT] UNKNOWN` reads its operand as a condition.
    #[test]
    fn is_unknown_reads_its_operand_as_a_condition() {
        let context = || ColumnContext::new().with_column("x", int_col());
        assert!(read(context(), "x IS UNKNOWN").may_raise());
        assert!(read(context(), "x IS NOT UNKNOWN").may_raise());
        assert!(read(ColumnContext::new(), "'a' IS UNKNOWN").may_raise());
        assert!(!read(ColumnContext::new(), "'t' IS NOT UNKNOWN").may_raise());
    }

    /// Every `ANY` member is read at the joined type, also past a member that
    /// is not a constant.
    #[test]
    fn every_any_member_is_read_at_the_joined_type() {
        let context = ColumnContext::new().with_column("x", int_col());
        assert!(read(context, "1 = ANY (ARRAY[x, 'a'])").may_raise());
    }

    /// `IS TRUE` and a `CASE` condition read an untyped literal as `boolean`.
    #[test]
    fn an_untyped_condition_reads_as_boolean() {
        assert!(read(ColumnContext::new(), "'t' IS TRUE").may_be_true());
        let case = read(ColumnContext::new(), "CASE WHEN '1' THEN 1 END");
        assert!(case.may_be(&PgValue::Integer(1)));
    }

    /// A type an engine refuses where it reads a condition, a pattern or an
    /// array reads the raise.
    #[test]
    fn a_refused_operand_type_reads_the_raise() {
        for sql in [
            "CASE WHEN true THEN 1 WHEN 1 THEN 2 END",
            "1 IS TRUE",
            "1 LIKE 'a'",
            "'a' LIKE 1",
            "1 = ANY ((1, 2))",
            "CASE WHEN true THEN 1 ELSE true END",
        ] {
            assert!(read(ColumnContext::new(), sql).may_raise(), "{sql}");
        }
    }

    /// A fold reads only an argument that is never `NULL`.
    #[test]
    fn a_nullable_argument_is_not_folded() {
        let five = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Integer)),
            true,
            Raises::Never,
            Values::Listed(BTreeSet::from([PgValue::Integer(5)])),
        );
        assert!(
            super::fold_abs(core::slice::from_ref(&five), Some(int4()), &ColumnContext::new())
                .is_none()
        );
        assert!(super::fold_concat(&[text("a"), five]).is_none());
    }

    /// `CASE` and `ANY` keep every member on the type that holds them all.
    #[test]
    fn branches_and_members_join_their_types() {
        let flag = Evaluation::new(
            Some(Type::Builtin(BuiltinType::Boolean)),
            true,
            Raises::Never,
            Values::Unlisted(crate::domain::Unlisted::any()),
        );
        let case =
            read(ColumnContext::new().with_column("b", flag), "CASE WHEN b THEN 1 ELSE 2.5 END");
        assert!(case.may_be(&PgValue::Numeric(PgNumeric::parse("2.5").expect("a number"))));
        assert!(read(ColumnContext::new(), "1 = ANY (ARRAY[1.5])").may_be_false());
        assert!(read(ColumnContext::new(), "1 = ALL (ARRAY[1.5, 1])").may_be_false());
    }

    #[test]
    fn any_array_members_preserve_conflicting_collations() {
        let left_rules =
            TextRules { collation: crate::scalar::Collation::Named(0), ..TextRules::DEFAULT };
        let right_rules =
            TextRules { collation: crate::scalar::Collation::Named(1), ..TextRules::C };
        for member in [text("a"), text_len(Bound::Unbounded, Bound::Unbounded)] {
            let context = ColumnContext::new()
                .with_column("left_text", text("a").with_collation(left_rules))
                .with_column("right_text", member.with_collation(right_rules));
            assert!(read(context, "left_text = ANY (ARRAY[right_text])").may_raise());
        }
    }

    /// A call or an operator of a text result takes the collation
    /// PostgreSQL derives from its text arguments, two different implicit
    /// ones leaving none.
    #[test]
    fn results_take_the_collation_their_text_arguments_derive() {
        let posix = TextRules { collation: crate::scalar::Collation::Named(0), ..TextRules::C };
        let icu = TextRules { collation: crate::scalar::Collation::Named(1), ..TextRules::DEFAULT };
        let column = |rules| text_len(Bound::Unbounded, Bound::Unbounded).with_collation(rules);
        let text_type = || Some(Type::Builtin(BuiltinType::Text));
        let context = || {
            ColumnContext::new()
                .with_column("a", column(TextRules::C))
                .with_column("b", column(posix))
                .with_column("d", column(TextRules::DEFAULT))
                .with_column("u", column(icu))
                .with_column("i", int_col())
                .with_callee("lower", builtin_callee(Builtin::Lower, text_type()))
                .with_callee("f", strict_callee(text_type()))
                .with_callee(
                    "max",
                    callee(
                        None,
                        NullInput::Strict,
                        NullResult::AnyInput,
                        CalleeKind::Aggregate,
                        text_type(),
                    ),
                )
        };
        for (sql, rules) in [
            ("lower(a)", TextRules::C),
            ("lower(d)", TextRules::DEFAULT),
            ("f(i)", TextRules::DEFAULT),
            ("f(i, a)", TextRules::C),
            ("f(d, a)", TextRules::C),
            ("f(a, u)", TextRules::UNKNOWN),
            ("f(a, b)", TextRules::UNKNOWN),
            ("max(a)", TextRules::C),
            ("a || d", TextRules::C),
            ("a || i", TextRules::C),
            ("a || u", TextRules::UNKNOWN),
            ("lower(a || u)", TextRules::UNKNOWN),
            ("coalesce(a, d)", TextRules::C),
            ("coalesce(a, u)", TextRules::UNKNOWN),
            ("CASE WHEN i = 1 THEN a ELSE d END", TextRules::C),
        ] {
            assert_eq!(read(context(), sql).collation(), rules, "{sql}");
        }
    }
}
