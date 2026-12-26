//! Evaluation under occurrence-specific catalog resolutions.

use alloc::vec::Vec;

use sql_values::postgres::BuiltinType;
use sqlparser::ast::{
    BinaryOperator, Expr, FunctionArg, FunctionArgExpr, FunctionArguments, InTarget, LikeKind,
};

use super::{State, fold, forward, functions};
use crate::{
    CallArgument, Coercion, Context, Evaluation, MembershipElement, OperatorCoercions, Outcomes,
    Raises, Type, Unlisted, Values, raises::Errors,
};

/// The result of a call or an operator the catalog does not resolve, of
/// unknown type under the collation its text operands derive.
pub(super) fn unresolved_operands<'expression, C: Context>(
    state: &mut State<'_, C>,
    operands: impl IntoIterator<Item = &'expression Expr>,
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    unresolved_with_skippable(state, operands, [])
}

/// [`unresolved_operands`] of an operation that may answer without running
/// `skippable`, which PostgreSQL still parses after `operands`, so that only
/// what it refuses there reaches the result.
fn unresolved_with_skippable<'expression, C: Context>(
    state: &mut State<'_, C>,
    operands: impl IntoIterator<Item = &'expression Expr>,
    skippable: impl IntoIterator<Item = &'expression Expr>,
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    let mut values = Vec::new();
    for expression in operands {
        values.push(forward(state, expression)?);
    }
    for expression in skippable {
        forward(state, expression)?;
    }
    Ok(Some(unresolved_values(state, &values)))
}

/// [`unresolved_operands`] of operands already read.
fn unresolved_values<C: Context>(
    state: &mut State<'_, C>,
    values: &[Evaluation<C::Type>],
) -> Evaluation<C::Type> {
    if values.iter().any(Evaluation::always_raises) {
        return Evaluation::raising(None, None);
    }
    let collation = state.derived_collation(values);
    Evaluation::unknown(None).with_derived_collation(collation, state.context)
}

/// The common type of a construct's inputs.
enum Common<Handle> {
    /// The common type and the inputs converted to it.
    Resolved(Type<Handle>, Vec<Evaluation<Handle>>),
    /// The construct PostgreSQL refuses while it parses it.
    Refused(alloc::boxed::Box<Evaluation<Handle>>),
    /// The context does not resolve the common type, with the inputs where
    /// they were read to tell.
    Unresolved(Option<Vec<Evaluation<Handle>>>),
}

fn common<C: Context>(
    state: &mut State<'_, C>,
    kind: crate::CommonTypeKind,
    construct: &str,
    inputs: &[&Expr],
) -> Result<Common<C::Type>, C::Error> {
    let Some(resolution) = state.context.common_type(kind, inputs)? else {
        return mismatched_categories(state, construct, inputs);
    };
    if resolution.inputs.len() != inputs.len() {
        return Ok(Common::Unresolved(None));
    }
    // PostgreSQL reads every input before it converts one.
    let mut values = Vec::with_capacity(inputs.len());
    for expression in inputs {
        values.push(forward(state, expression)?);
    }
    let values = converted(state, values, &resolution.inputs)?;
    Ok(Common::Resolved(resolution.target, values))
}

/// `values`, each converted as its own of `conversions` plans.
fn converted<C: Context>(
    state: &mut State<'_, C>,
    values: Vec<Evaluation<C::Type>>,
    conversions: &[Coercion<C::Cast, C::Type>],
) -> Result<Vec<Evaluation<C::Type>>, C::Error> {
    let mut converted = Vec::with_capacity(values.len());
    for (value, conversion) in values.into_iter().zip(conversions) {
        converted.push(state.coerce(value, conversion, false)?);
    }
    Ok(converted)
}

/// A `construct` whose common type the context does not resolve, refused as
/// [`State::no_common_type`] refuses it.
fn mismatched_categories<C: Context>(
    state: &mut State<'_, C>,
    construct: &str,
    inputs: &[&Expr],
) -> Result<Common<C::Type>, C::Error> {
    if !state.dialect.resolves_operators_while_parsing() {
        return Ok(Common::Unresolved(None));
    }
    let mut values = Vec::with_capacity(inputs.len());
    for input in inputs {
        values.push(forward(state, input)?);
    }
    Ok(match state.no_common_type(construct, &values) {
        Some(refused) => Common::Refused(alloc::boxed::Box::new(refused)),
        None => Common::Unresolved(Some(values)),
    })
}

fn common_call<C: Context>(
    state: &mut State<'_, C>,
    function: &sqlparser::ast::Function,
    kind: crate::CommonTypeKind,
    construct: &str,
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    let Some(arguments) = crate::syntax::plain_arguments(function) else {
        return Ok(Some(Evaluation::unknown(None)));
    };
    let inputs: Vec<&Expr> =
        arguments.iter().filter_map(crate::syntax::argument_expression).collect();
    let (target, values) = match common(state, kind, construct, &inputs)? {
        Common::Resolved(target, values) => (target, values),
        Common::Refused(refused) => return Ok(Some(*refused)),
        Common::Unresolved(values) => {
            let count = if kind == crate::CommonTypeKind::Coalesce { 1 } else { inputs.len() };
            return match values {
                Some(values) => {
                    Ok(Some(unresolved_values(state, &values[..count.min(values.len())])))
                }
                None => unresolved_operands(state, inputs.iter().copied().take(count)),
            };
        }
    };
    let collation = state.derived_collation(&values);
    if matches!(kind, crate::CommonTypeKind::Greatest | crate::CommonTypeKind::Least) {
        let raises = values.iter().map(Evaluation::errors).collect::<Errors>()
            | Raises::Any.when(values.windows(2).any(|pair| {
                pair[0].scalar(state.context).is_text()
                    && pair[0].collation() != pair[1].collation()
            }));
        return Ok(Some(
            crate::postgres::extremum(
                kind == crate::CommonTypeKind::Least,
                &values,
                Some(target),
                raises,
                state.context,
            )
            .with_derived_collation(collation, state.context),
        ));
    }
    let mut result = Evaluation::impossible(target.clone());
    let mut reachable = true;
    let mut raises = Errors::default();
    for value in values {
        raises |= value.errors();
        if reachable {
            reachable = value.may_be_null();
            result = result.join(&value.with_null(false));
        }
    }
    Ok(Some(
        result
            .with_type(target)
            .with_null(reachable)
            .with_errors(raises)
            .with_derived_collation(collation, state.context),
    ))
}

fn nullif<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    function: &sqlparser::ast::Function,
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    let mut inputs = crate::syntax::plain_arguments(function)
        .into_iter()
        .flatten()
        .map(crate::syntax::argument_expression);
    let (Some(Some(left)), Some(Some(right)), None) = (inputs.next(), inputs.next(), inputs.next())
    else {
        return Ok(Some(Evaluation::unknown(None)));
    };
    let Some(resolution) = state.context.operator_coercions(expression)? else {
        return unresolved_with_skippable(state, [left], [right]);
    };
    let left_value = forward(state, left)?;
    let right_value = forward(state, right)?;
    let left_value = operand(state, left_value, resolution.left.as_ref())?;
    let right_value = operand(state, right_value, resolution.right.as_ref())?;
    let collation = state.derived_collation([&left_value, &right_value]);
    let comparison =
        operator_values(state, &resolution, left_value.clone(), right_value, Some((left, right)))?;
    let outcomes = comparison.outcomes();
    let mut value = if outcomes.falsity || outcomes.null {
        left_value
    } else {
        Evaluation::impossible(left_value.ty().cloned())
    };
    if outcomes.truth {
        value = value.with_null(true);
    }
    Ok(Some(
        value.with_errors(comparison.errors()).with_derived_collation(collation, state.context),
    ))
}

#[expect(
    clippy::too_many_lines,
    reason = "one dispatch covers every catalog-resolved expression form"
)]
pub(super) fn evaluate<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    if !state.context.has_catalog() {
        return Ok(None);
    }
    match expression {
        Expr::Array(array) => {
            let inputs: Vec<&Expr> = array.elem.iter().collect();
            let (element, values) =
                match common(state, crate::CommonTypeKind::Array, "ARRAY", &inputs)? {
                    Common::Resolved(element, values) => (element, values),
                    Common::Refused(refused) => return Ok(Some(*refused)),
                    Common::Unresolved(Some(values)) => {
                        return Ok(Some(unresolved_values(state, &values)));
                    }
                    Common::Unresolved(None) => return unresolved_operands(state, inputs),
                };
            Ok(Some(array_of(state, &values, Some(&element))))
        }
        Expr::UnaryOp { op, expr } if *op != sqlparser::ast::UnaryOperator::Not => {
            let Some(resolution) = state.context.operator_coercions(expression)? else {
                return unresolved_operands(state, [expr.as_ref()]);
            };
            let input = forward(state, expr)?;
            let input = operand(state, input, resolution.right.as_ref())?;
            let Some(description) = state.context.operator(&resolution.operator)? else {
                return Ok(Some(Evaluation::unknown(None)));
            };
            let result = match description.unary {
                Some(sqlparser::ast::UnaryOperator::Plus) => input,
                Some(sqlparser::ast::UnaryOperator::Minus) => {
                    let zero = Evaluation::known(
                        sql_values::postgres::PgValue::Integer(0),
                        input.ty().cloned(),
                    );
                    state.dialect.arithmetic(&zero, &BinaryOperator::Minus, &input, state.context)
                }
                _ => {
                    match description.function {
                        Some(function) => {
                            let collation = state.derived_collation([&input]);
                            function_value(state.context, &function, &[input], collation)?
                        }
                        None => Evaluation::unknown(description.returns.clone()),
                    }
                }
            };
            Ok(Some(result.with_type(description.returns)))
        }
        Expr::BinaryOp { left, op, right }
            if !matches!(op, BinaryOperator::And | BinaryOperator::Or) =>
        {
            if let Some((left_fields, right_fields)) =
                crate::support::row_equality_operands(state.dialect, left, op, right)
            {
                return super::rows::resolved(state, expression, &left_fields, op, &right_fields);
            }
            let Some(resolution) = state.context.operator_coercions(expression)? else {
                return unresolved_operands(state, [left.as_ref(), right.as_ref()]);
            };
            let left_value = forward(state, left)?;
            let right_value = forward(state, right)?;
            Ok(Some(operator(state, &resolution, left_value, right_value, Some((left, right)))?))
        }
        Expr::Function(function) if matches!(function.args, FunctionArguments::None) => Ok(None),
        Expr::Function(function) => {
            match crate::support::simple_name(&function.name).as_deref() {
                Some("coalesce") => {
                    return common_call(
                        state,
                        function,
                        crate::CommonTypeKind::Coalesce,
                        "COALESCE",
                    );
                }
                Some("greatest") => {
                    return common_call(
                        state,
                        function,
                        crate::CommonTypeKind::Greatest,
                        "GREATEST",
                    );
                }
                Some("least") => {
                    return common_call(state, function, crate::CommonTypeKind::Least, "LEAST");
                }
                Some("nullif") => return nullif(state, expression, function),
                _ => {}
            }
            let FunctionArguments::List(arguments) = &function.args else {
                return Ok(Some(Evaluation::unknown(None)));
            };
            if !arguments.clauses.is_empty()
                || function.filter.is_some()
                || function.keep.is_some()
                || !function.within_group.is_empty()
                || !matches!(function.parameters, FunctionArguments::None)
            {
                return Ok(Some(Evaluation::unknown(None)));
            }
            let arguments = &arguments.args;
            let Some(resolution) = state.context.call_resolution(expression)? else {
                return unresolved_operands(
                    state,
                    arguments.iter().filter_map(crate::syntax::argument_expression),
                );
            };
            let resolution = match resolution {
                crate::CallResolution::Function(resolution) => resolution,
                crate::CallResolution::Coercion(conversion) => {
                    let [argument] = arguments.as_slice() else {
                        return Ok(Some(Evaluation::unknown(None)));
                    };
                    let Some(expression) = crate::syntax::argument_expression(argument) else {
                        return Ok(Some(Evaluation::unknown(None)));
                    };
                    let value = forward(state, expression)?;
                    return state.coerce(value, &conversion, true).map(Some);
                }
            };
            let Some(callee) = state.context.function(&resolution.function)? else {
                return unresolved_operands(
                    state,
                    arguments.iter().filter_map(crate::syntax::argument_expression),
                );
            };
            if arguments.len() != resolution.arguments.len() {
                return Ok(Some(Evaluation::unknown(None)));
            }
            let mut values = Vec::with_capacity(arguments.len());
            for (argument, conversion) in arguments.iter().zip(&resolution.arguments) {
                let value = if let Some(expression) = crate::syntax::argument_expression(argument) {
                    forward(state, expression)?
                } else if callee.kind == crate::CalleeKind::Aggregate
                    && matches!(
                        argument,
                        FunctionArg::Unnamed(
                            FunctionArgExpr::Wildcard | FunctionArgExpr::QualifiedWildcard(_)
                        )
                    )
                    && conversion.is_none()
                {
                    Evaluation::impossible(None)
                } else {
                    return Ok(Some(Evaluation::unknown(None)));
                };
                values.push(operand(state, value, conversion.as_ref())?);
            }
            let Some(values) = bind_arguments(values, resolution.parameters, arguments) else {
                return Ok(Some(Evaluation::unknown(None)));
            };
            let collation = state.derived_collation(&values);
            Ok(Some(functions::resolved_callees(
                state.context,
                core::slice::from_ref(&callee),
                &values,
                function.over.is_some(),
                collation,
            )?))
        }
        Expr::Ceil { .. } | Expr::Floor { .. } | Expr::Substring { .. } => {
            let Some(operands) = crate::syntax::keyword_call_operands(expression) else {
                return Ok(None);
            };
            let Some(crate::CallResolution::Function(resolution)) =
                state.context.call_resolution(expression)?
            else {
                return Ok(None);
            };
            if resolution.parameters.is_some() || resolution.arguments.len() != operands.len() {
                return Ok(None);
            }
            let Some(callee) = state.context.function(&resolution.function)? else {
                return unresolved_operands(state, operands);
            };
            let mut values = Vec::with_capacity(operands.len());
            for (expression, conversion) in operands.into_iter().zip(&resolution.arguments) {
                let value = forward(state, expression)?;
                values.push(operand(state, value, conversion.as_ref())?);
            }
            let collation = state.derived_collation(&values);
            Ok(Some(functions::resolved_callees(
                state.context,
                core::slice::from_ref(&callee),
                &values,
                false,
                collation,
            )?))
        }
        Expr::Between { expr, low, high, negated } => {
            let Some(resolution) = state.context.range_coercions(expression)? else {
                // An upper bound PostgreSQL refuses leaves its comparison
                // unweighed, so a refusal of the range is the lower
                // comparison's, which PostgreSQL meets before that bound.
                let refused = state.dialect.resolves_operators_while_parsing()
                    && state.context.parse_refusal(expression)?.is_some();
                let upper = (!refused).then_some(high.as_ref());
                return unresolved_with_skippable(state, [expr.as_ref(), low.as_ref()], upper);
            };
            let value = forward(state, expr)?;
            let low_value = forward(state, low)?;
            let low =
                operator(state, &resolution.low, value.clone(), low_value, Some((expr, low)))?;
            let high_value = forward(state, high)?;
            let high = operator(state, &resolution.high, value, high_value, Some((expr, high)))?;
            let outcomes = if *negated {
                crate::support::or_outcomes(low.outcomes(), high.outcomes())
            } else {
                crate::support::and_outcomes(low.outcomes(), high.outcomes())
            };
            Ok(Some(Evaluation::deciding(outcomes, low.errors() | high.errors())))
        }
        Expr::In { expr, target: InTarget::List(list), negated, .. } => {
            membership(state, expression, expr, list, *negated)
        }
        Expr::In { expr, target: InTarget::Subquery(query), negated, .. } => {
            let Some(crate::QuantifiedCoercions::Row(comparisons)) =
                state.context.quantified_coercions(expression)?
            else {
                return Ok(None);
            };
            let result = functions::row_subquery(
                state,
                expr,
                &BinaryOperator::Eq,
                query,
                true,
                Some(&comparisons),
            )?;
            Ok(Some(if *negated {
                Evaluation::deciding(
                    crate::support::not_outcomes(result.outcomes()),
                    result.errors(),
                )
            } else {
                result
            }))
        }
        Expr::AnyOp { left, right, compare_op, .. }
        | Expr::AllOp { left, right, compare_op, .. } => {
            quantified(
                state,
                expression,
                (left, right),
                compare_op,
                matches!(expression, Expr::AnyOp { .. }),
            )
        }
        Expr::Case { operand, conditions, else_result, .. } => {
            conditional(state, expression, operand.as_deref(), conditions, else_result.as_deref())
        }
        Expr::Like { kind: LikeKind::Like, expr, pattern, escape_char, .. }
        | Expr::ILike { expr, pattern, escape_char, .. }
        | Expr::SimilarTo { expr, pattern, escape_char, .. } => {
            pattern_match(state, expression, expr, pattern, escape_char.as_deref())
        }
        _ => Ok(None),
    }
}

pub(super) fn operand<C: Context>(
    state: &mut State<'_, C>,
    value: Evaluation<C::Type>,
    conversion: Option<&Coercion<C::Cast, C::Type>>,
) -> Result<Evaluation<C::Type>, C::Error> {
    match conversion {
        Some(conversion) => state.coerce(value, conversion, false),
        None => Ok(value),
    }
}

pub(super) fn operator<C: Context>(
    state: &mut State<'_, C>,
    resolution: &OperatorCoercions<C::Operator, C::Cast, C::Type>,
    left: Evaluation<C::Type>,
    right: Evaluation<C::Type>,
    expressions: Option<(&Expr, &Expr)>,
) -> Result<Evaluation<C::Type>, C::Error> {
    let left = operand(state, left, resolution.left.as_ref())?;
    let right = operand(state, right, resolution.right.as_ref())?;
    operator_values(state, resolution, left, right, expressions)
}

fn operator_values<C: Context>(
    state: &mut State<'_, C>,
    resolution: &OperatorCoercions<C::Operator, C::Cast, C::Type>,
    left: Evaluation<C::Type>,
    right: Evaluation<C::Type>,
    expressions: Option<(&Expr, &Expr)>,
) -> Result<Evaluation<C::Type>, C::Error> {
    let Some(description) = state.context.operator(&resolution.operator)? else {
        return Ok(Evaluation::unknown(None));
    };
    let collation = state.derived_collation([&left, &right]);
    if let Some(builtin) = description.builtin {
        let evaluation = match builtin {
            BinaryOperator::Eq
            | BinaryOperator::NotEq
            | BinaryOperator::Lt
            | BinaryOperator::LtEq
            | BinaryOperator::Gt
            | BinaryOperator::GtEq => {
                if let Some((left_expression, right_expression)) = expressions {
                    let left_preserves = match &resolution.left {
                        Some(conversion) => {
                            crate::resolution::preserving(state.context, conversion)?
                        }
                        None => true,
                    };
                    let right_preserves = match &resolution.right {
                        Some(conversion) => {
                            crate::resolution::preserving(state.context, conversion)?
                        }
                        None => true,
                    };
                    return fold::comparison_values(
                        state,
                        (left_expression, left),
                        &builtin,
                        (right_expression, right),
                        left_preserves && right_preserves,
                    )
                    .map(|value| value.with_type(description.returns));
                }
                let comparison = fold::comparison_evals(state, left, &builtin, right);
                Evaluation::deciding(comparison.outcomes(), comparison.errors)
            }
            BinaryOperator::Plus
            | BinaryOperator::Minus
            | BinaryOperator::Multiply
            | BinaryOperator::Divide
            | BinaryOperator::Modulo => {
                state.dialect.arithmetic(&left, &builtin, &right, state.context)
            }
            BinaryOperator::StringConcat => {
                // A `NULL` operand nulls `||` where its function is strict
                // there, as `textcat` is and `array_append` is not.
                let nulled = match &description.function {
                    Some(function) => {
                        state.context.function(function)?.is_some_and(|callee| {
                            left.is_always_null() && callee.null_input.nulls_at(0)
                                || right.is_always_null() && callee.null_input.nulls_at(1)
                        })
                    }
                    None => false,
                };
                if nulled {
                    Evaluation::null(None).with_errors(left.errors() | right.errors())
                } else {
                    state
                        .dialect
                        .concat(&left, &right, state.context)
                        .unwrap_or_else(|| Evaluation::unknown(description.returns.clone()))
                }
            }
            BinaryOperator::PGRegexMatch | BinaryOperator::PGRegexNotMatch => {
                let negated = builtin == BinaryOperator::PGRegexNotMatch;
                state
                    .dialect
                    .regex_match(&left, negated, &right, state.context)
                    .unwrap_or_else(|| Evaluation::unknown(description.returns.clone()))
            }
            _ => Evaluation::unknown(description.returns.clone()),
        };
        return Ok(evaluation
            .with_type(description.returns)
            .with_derived_collation(collation, state.context));
    }
    match description.function {
        Some(function) => function_value(state.context, &function, &[left, right], collation),
        None => Ok(Evaluation::unknown(description.returns)),
    }
}

fn bind_arguments<Handle>(
    values: Vec<Evaluation<Handle>>,
    parameters: Option<Vec<CallArgument<Handle>>>,
    arguments: &[FunctionArg],
) -> Option<Vec<Evaluation<Handle>>> {
    let Some(parameters) = parameters else {
        return arguments
            .iter()
            .all(|argument| matches!(argument, FunctionArg::Unnamed(_)))
            .then_some(values);
    };
    let mut written: Vec<_> = values.into_iter().map(Some).collect();
    let bound = parameters
        .into_iter()
        .map(|parameter| {
            match parameter {
                CallArgument::Written(index) => written.get_mut(index)?.take(),
                CallArgument::Default(value) => Some(value),
            }
        })
        .collect::<Option<Vec<_>>>()?;
    written.iter().all(Option::is_none).then_some(bound)
}

fn function_value<C: Context>(
    context: &mut C,
    function: &C::Function,
    arguments: &[Evaluation<C::Type>],
    collation: crate::scalar::Derived,
) -> Result<Evaluation<C::Type>, C::Error> {
    let Some(callee) = context.function(function)? else {
        return Ok(Evaluation::unknown(None));
    };
    functions::resolved_callees(
        context,
        core::slice::from_ref(&callee),
        arguments,
        false,
        collation,
    )
}

/// The comparison of the tested value of the `CASE` `occurrence` with the
/// condition of its arm at `position`. At an arm the context leaves
/// unresolved, the refusal it reports for the `CASE` is recorded, or else that
/// PostgreSQL may refuse the comparison.
fn case_arm<C: Context>(
    state: &mut State<'_, C>,
    occurrence: &Expr,
    position: usize,
    (tested, value): (&Expr, &Evaluation<C::Type>),
    (condition, candidate): (&Expr, Evaluation<C::Type>),
) -> Result<Evaluation<C::Type>, C::Error> {
    let resolution = state.context.case_comparison(occurrence, position)?;
    if resolution.is_none() && state.dialect.resolves_operators_while_parsing() {
        if let Some(sqlstate) = state.context.parse_refusal(occurrence)? {
            let message = state.context.parse_refusal_message(occurrence)?.or_else(|| {
                crate::refusal::case_comparison(sqlstate, value, &candidate, state.context)
            });
            let mut refused = Evaluation::<C::Type>::refused(None, sqlstate, message);
            state.parse(refused.take_parsing());
        } else {
            state.parse(crate::raises::Parsing::unmodelled());
        }
    }
    // PostgreSQL compares a placeholder carrying the tested value's
    // collation implicitly.
    let collation = value.collation().implicit();
    let value = value.clone().with_collation(collation);
    super::comparison_reading(state, (tested, value), (condition, candidate), resolution.as_ref())
}

fn conditional<C: Context>(
    state: &mut State<'_, C>,
    occurrence: &Expr,
    tested: Option<&Expr>,
    branches: &[sqlparser::ast::CaseWhen],
    default: Option<&Expr>,
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    let tested = match tested {
        Some(expression) => Some((expression, forward(state, expression)?)),
        None => None,
    };
    let mut conditions = Vec::with_capacity(branches.len());
    // PostgreSQL joins and converts the `ELSE` result before the others.
    let offset = usize::from(default.is_some());
    let mut inputs = Vec::with_capacity(branches.len() + offset);
    inputs.extend(default);
    let mut results = Vec::with_capacity(branches.len() + offset);
    for (position, branch) in branches.iter().enumerate() {
        let condition = forward(state, &branch.condition)?;
        conditions.push(match &tested {
            Some((expression, value)) => {
                let condition = (&branch.condition, condition);
                case_arm(state, occurrence, position, (expression, value), condition)?
            }
            None => state.as_condition("CASE/WHEN", condition),
        });
        inputs.push(&branch.result);
        results.push(forward(state, &branch.result)?);
    }
    if let Some(default) = default {
        results.insert(0, forward(state, default)?);
    }
    let resolution = state.context.common_type(crate::CommonTypeKind::Case, &inputs)?;
    if resolution.is_none()
        && let Some(refused) = state.no_common_type("CASE", &results)
    {
        return Ok(Some(refused));
    }
    let Some(resolution) = resolution.filter(|plan| plan.inputs.len() == results.len()) else {
        // Only the tested value, or else the first condition, always runs.
        let first = tested.map(|(_, value)| value).or_else(|| conditions.into_iter().next());
        return Ok(Some(unresolved_values(state, first.as_slice())));
    };
    let results = converted(state, results, &resolution.inputs)?;
    let target = resolution.target;
    let collation = state.derived_collation(&results);
    let mut result = Evaluation::impossible(target.clone());
    let mut reachable = true;
    let mut raises = Errors::default();
    for (condition, value) in conditions.iter().zip(results.iter().skip(offset)) {
        raises |= condition.errors() | value.errors();
        if reachable && condition.may_be_true() {
            result = result.join(value);
        }
        reachable &= condition.may_be_false() || condition.may_be_null();
    }
    if let Some(default) = results.first().filter(|_| default.is_some()) {
        raises |= default.errors();
        if reachable {
            result = result.join(default);
        }
    } else if reachable {
        result = result.with_null(true);
    }
    Ok(Some(
        result
            .with_type(target)
            .with_errors(raises)
            .with_derived_collation(collation, state.context),
    ))
}

fn quantified<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    (left, right): (&Expr, &Expr),
    compare_op: &BinaryOperator,
    any: bool,
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    let Some(resolution) = state.context.quantified_coercions(expression)? else {
        if let Expr::Subquery(query) = crate::syntax::unnest(right) {
            return functions::unread_subquery(state, left, query).map(Some);
        }
        let values = [forward(state, left)?, forward(state, right)?];
        if let Some(refused) = state.non_array_operand(&values[1]) {
            return Ok(Some(refused));
        }
        return Ok(Some(unresolved_values(state, &values)));
    };
    let (comparison, elements, array) = match resolution {
        crate::QuantifiedCoercions::Scalar { comparison, elements, array } => {
            // A subquery is compared row by row with its column, never read
            // as an array.
            if let Expr::Subquery(query) = crate::syntax::unnest(right) {
                let comparisons = [Some(comparison)];
                return functions::row_subquery(
                    state,
                    left,
                    compare_op,
                    query,
                    any,
                    Some(&comparisons),
                )
                .map(Some);
            }
            (comparison, elements, array)
        }
        crate::QuantifiedCoercions::Row(comparisons) => {
            let Expr::Subquery(query) = crate::syntax::unnest(right) else {
                return unresolved_operands(state, [left, right]);
            };
            return functions::row_subquery(
                state,
                left,
                compare_op,
                query,
                any,
                Some(&comparisons),
            )
            .map(Some);
        }
    };
    let left = forward(state, left)?;
    let right = match &elements {
        crate::QuantifiedElements::Whole => forward(state, right)?,
        crate::QuantifiedElements::Constructor(conversions)
        | crate::QuantifiedElements::PushedCast(conversions) => {
            let mut constructor = crate::syntax::unnest(right);
            if matches!(elements, crate::QuantifiedElements::PushedCast(_)) {
                let Expr::Cast { expr, .. } = constructor else {
                    return Ok(Some(Evaluation::unknown(None)));
                };
                constructor = crate::syntax::unnest(expr);
            }
            let Expr::Array(array) = constructor else {
                return Ok(Some(Evaluation::unknown(None)));
            };
            if array.elem.len() != conversions.len() {
                return Ok(Some(Evaluation::unknown(None)));
            }
            // PostgreSQL reads every element before it converts one.
            let mut values = Vec::with_capacity(array.elem.len());
            for expression in &array.elem {
                values.push(forward(state, expression)?);
            }
            let mut converted = Vec::with_capacity(values.len());
            for (value, conversion) in values.into_iter().zip(conversions) {
                converted.push(operand(state, value, conversion.as_ref())?);
            }
            array_of(state, &converted, converted.iter().find_map(Evaluation::ty))
        }
    };
    let right = operand(state, right, array.as_ref())?;
    Ok(Some(compare_array(state, &comparison, &left, &right, any)?))
}

fn pattern_match<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    subject: &Expr,
    pattern: &Expr,
    escape: Option<&Expr>,
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    let Some(resolution) = state.context.pattern_coercions(expression)? else {
        let mut values = Vec::from([forward(state, subject)?, forward(state, pattern)?]);
        if matches!(expression, Expr::Like { any: true, .. } | Expr::ILike { any: true, .. })
            && let Some(refused) = state.non_array_operand(&values[1])
        {
            return Ok(Some(refused));
        }
        if let Some(escape) = escape {
            values.push(forward(state, escape)?);
        }
        return Ok(Some(unresolved_values(state, &values)));
    };
    let subject = forward(state, subject)?;
    let subject = operand(state, subject, resolution.subject.as_ref())?;
    let pattern = forward(state, pattern)?;
    let pattern = operand(state, pattern, resolution.pattern.as_ref())?;
    let pattern = if let Some(function) = &resolution.escape_function {
        if let Some(escape) = escape {
            let value = forward(state, escape)?;
            let escape = operand(state, value, resolution.escape.as_ref())?;
            let collation = state.derived_collation([&pattern, &escape]);
            function_value(state.context, function, &[pattern, escape], collation)?
        } else {
            let collation = state.derived_collation([&pattern]);
            function_value(state.context, function, &[pattern], collation)?
        }
    } else if escape.is_some() || matches!(expression, Expr::SimilarTo { .. }) {
        return Ok(Some(Evaluation::unknown(Type::Builtin(BuiltinType::Boolean))));
    } else {
        pattern
    };
    let values = [subject, pattern];
    let Some(description) = state.context.operator(&resolution.operator)? else {
        return Ok(Some(Evaluation::unknown(None)));
    };
    let collation = state.derived_collation(&values);
    if let Some(function) = description.function {
        return Ok(Some(function_value(state.context, &function, &values, collation)?));
    }
    let raises: Errors = values.iter().map(Evaluation::errors).collect();
    if values.iter().any(Evaluation::is_always_null) {
        return Ok(Some(
            Evaluation::null(description.returns)
                .with_errors(raises)
                .with_derived_collation(collation, state.context),
        ));
    }
    let null = values.iter().any(Evaluation::may_be_null);
    Ok(Some(
        Evaluation::new(description.returns, null, Raises::Any, Values::Unlisted(Unlisted::any()))
            .with_derived_collation(collation, state.context),
    ))
}

fn compare_array<C: Context>(
    state: &mut State<'_, C>,
    comparison: &OperatorCoercions<C::Operator, C::Cast, C::Type>,
    left: &Evaluation<C::Type>,
    right: &Evaluation<C::Type>,
    any: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    let element_type = right.ty().and_then(|identity| identity.element(state.context));
    let mut outcomes = if right.may_be_null() { Outcomes::NULL } else { Outcomes::NONE };
    let mut raises = left.errors() | right.errors();
    let Values::Listed(arrays) = right.values() else {
        let element = Evaluation::unknown(element_type)
            .with_errors(Raises::Never)
            .with_collation(right.collation());
        let compared = operator(state, comparison, left.clone(), element, None)?;
        // Over several elements the quantifier takes an outcome one of them
        // takes, and over none it takes `false` for `ANY` and `true` for `ALL`.
        let empty = if any { Outcomes::FALSE } else { Outcomes::TRUE };
        let outcomes = outcomes.union(empty).union(compared.outcomes());
        return Ok(Evaluation::deciding(outcomes, raises | compared.errors()));
    };
    let left = operand(state, left.clone(), comparison.left.as_ref())?;
    for value in arrays {
        let sql_values::postgres::PgValue::Array(array) = value else {
            return Ok(Evaluation::unknown(Type::Builtin(BuiltinType::Boolean)));
        };
        let mut reading = if any { Outcomes::FALSE } else { Outcomes::TRUE };
        for element in array.elements() {
            let value = match element {
                Some(value) => Evaluation::known(value.clone(), element_type.clone()),
                None => Evaluation::null(element_type.clone()),
            }
            .with_collation(right.collation());
            let value = operand(state, value, comparison.right.as_ref())?;
            let compared = operator_values(state, comparison, left.clone(), value, None)?;
            raises |= compared.errors();
            reading = if any {
                crate::support::or_outcomes(reading, compared.outcomes())
            } else {
                crate::support::and_outcomes(reading, compared.outcomes())
            };
        }
        outcomes = outcomes.union(reading);
    }
    Ok(Evaluation::deciding(outcomes, raises))
}

fn membership<C: Context>(
    state: &mut State<'_, C>,
    expression: &Expr,
    tested: &Expr,
    list: &[Expr],
    negated: bool,
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    let Some(resolution) = state.context.membership_coercions(expression)? else {
        let operands = core::iter::once(tested).chain(list.first());
        return unresolved_with_skippable(state, operands, list.iter().skip(1));
    };
    if resolution.elements.len() != list.len() {
        return Ok(Some(Evaluation::unknown(Type::Builtin(BuiltinType::Boolean))));
    }
    let value = forward(state, tested)?;
    let mut outcomes = if negated { Outcomes::TRUE } else { Outcomes::FALSE };
    let mut raises = value.errors();
    let mut array_values = Vec::new();
    for (expression, member) in list.iter().zip(&resolution.elements) {
        let member_value = forward(state, expression)?;
        match member {
            MembershipElement::Comparison(comparison) => {
                let compared = operator(
                    state,
                    comparison,
                    value.clone(),
                    member_value,
                    Some((tested, expression)),
                )?;
                raises |= compared.errors();
                outcomes = if negated {
                    crate::support::and_outcomes(outcomes, compared.outcomes())
                } else {
                    crate::support::or_outcomes(outcomes, compared.outcomes())
                };
            }
            MembershipElement::Array(conversion) => {
                array_values.push(operand(state, member_value, conversion.as_ref())?);
            }
        }
    }
    if let Some(array) = &resolution.array {
        let array_type = array_values
            .first()
            .and_then(|value| value.ty())
            .and_then(|element| element.array(state.context));
        let constructed = construct_array(&array_values, array_type);
        let converted = operand(state, constructed, array.array.as_ref())?;
        let compared = compare_array(state, &array.comparison, &value, &converted, !negated)?;
        raises |= compared.errors();
        outcomes = if negated {
            crate::support::and_outcomes(outcomes, compared.outcomes())
        } else {
            crate::support::or_outcomes(outcomes, compared.outcomes())
        };
    } else if !array_values.is_empty() {
        return Ok(Some(Evaluation::unknown(Type::Builtin(BuiltinType::Boolean))));
    }
    Ok(Some(Evaluation::deciding(outcomes, raises)))
}

/// `ARRAY[...]` of `values`, already converted to `element`, under the
/// collation they derive.
fn array_of<C: Context>(
    state: &mut State<'_, C>,
    values: &[Evaluation<C::Type>],
    element: Option<&Type<C::Type>>,
) -> Evaluation<C::Type> {
    let collation = state.derived_collation(values);
    // Sub-arrays of the common array type add a dimension.
    let array = if element.is_some_and(|element| element.element(state.context).is_some()) {
        super::arrays::multidimensional(values, state.context)
    } else {
        construct_array(values, element.and_then(|element| element.array(state.context)))
    };
    array.with_derived_collation(collation, state.context)
}

fn construct_array<Handle: Clone + Ord + core::fmt::Debug>(
    values: &[Evaluation<Handle>],
    target: Option<Type<Handle>>,
) -> Evaluation<Handle> {
    let raises: Errors = values.iter().map(Evaluation::errors).collect();
    let mut elements = Vec::with_capacity(values.len());
    for value in values {
        if value.always_raises() {
            return Evaluation::failing(target, raises);
        }
        if value.is_always_null() {
            elements.push(None);
        } else if let Some(value) = value.constant() {
            elements.push(Some(value.clone()));
        } else {
            return Evaluation::unknown(target).with_null(false).with_errors(raises);
        }
    }
    Evaluation::known(
        sql_values::postgres::PgValue::Array(sql_values::postgres::PgArray::new(elements)),
        target,
    )
    .with_errors(raises)
}
