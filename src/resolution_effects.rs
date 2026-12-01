//! Volatility of operations and their inserted conversions.

use sqlparser::ast::{BinaryOperator, Expr};

use crate::{CastDescription, Coercion, CoercionStep, Context, OperatorCoercions, Volatility};

#[expect(clippy::too_many_lines, reason = "one dispatch covers each resolved expression form")]
pub(crate) fn volatility<C: Context>(
    context: &mut C,
    expression: &Expr,
) -> Result<Volatility, C::Error> {
    if !context.has_catalog() {
        return Ok(Volatility::Immutable);
    }
    let result = match expression {
        Expr::BinaryOp { op: BinaryOperator::And | BinaryOperator::Or, .. }
        | Expr::UnaryOp { op: sqlparser::ast::UnaryOperator::Not, .. } => Volatility::Immutable,
        Expr::UnaryOp {
            op: sqlparser::ast::UnaryOperator::Minus | sqlparser::ast::UnaryOperator::Plus,
            expr,
        } if crate::support::signed_number(expr, true).is_some() => Volatility::Immutable,
        Expr::BinaryOp { .. }
        | Expr::UnaryOp { .. }
        | Expr::IsDistinctFrom(_, _)
        | Expr::IsNotDistinctFrom(_, _) => {
            context
                .operator_coercions(expression)?
                .map_or(Ok(Volatility::Volatile), |resolution| operator(context, &resolution))?
        }
        Expr::Function(call) if matches!(call.args, sqlparser::ast::FunctionArguments::None) => {
            Volatility::Stable
        }
        Expr::Function(call) => {
            match crate::support::simple_name(&call.name).as_deref() {
                Some(name @ ("coalesce" | "greatest" | "least")) => {
                    let Some(arguments) = crate::support::plain_arguments(call) else {
                        return Ok(Volatility::Volatile);
                    };
                    let inputs: alloc::vec::Vec<&Expr> =
                        arguments.iter().filter_map(crate::support::argument_expression).collect();
                    let kind = match name {
                        "greatest" => crate::CommonTypeKind::Greatest,
                        "least" => crate::CommonTypeKind::Least,
                        _ => crate::CommonTypeKind::Coalesce,
                    };
                    common(context, kind, &inputs)?
                }
                Some("nullif") => {
                    context
                        .operator_coercions(expression)?
                        .map_or(Ok(Volatility::Volatile), |resolution| {
                            operator(context, &resolution)
                        })?
                }
                _ => {
                    match context.call_resolution(expression)? {
                        Some(crate::CallResolution::Function(resolution)) => {
                            let mut result = function(context, &resolution.function)?;
                            for conversion in resolution.arguments.iter().flatten() {
                                result = result.max(coercion_volatility(context, conversion)?);
                            }
                            result
                        }
                        Some(crate::CallResolution::Coercion(conversion)) => {
                            coercion_volatility(context, &conversion)?
                        }
                        None => Volatility::Volatile,
                    }
                }
            }
        }
        Expr::Between { .. } => {
            context.range_coercions(expression)?.map_or(Ok(Volatility::Volatile), |resolution| {
                Ok(operator(context, &resolution.low)?.max(operator(context, &resolution.high)?))
            })?
        }
        Expr::In { target: sqlparser::ast::InTarget::List(_), .. } => {
            context.membership_coercions(expression)?.map_or(
                Ok(Volatility::Volatile),
                |resolution| {
                    let mut result = match &resolution.array {
                        Some(array) => {
                            operator(context, &array.comparison)?
                                .max(optional(context, array.array.as_ref())?)
                        }
                        None => Volatility::Immutable,
                    };
                    for element in &resolution.elements {
                        result = result.max(match element {
                            crate::MembershipElement::Array(conversion) => {
                                optional(context, conversion.as_ref())?
                            }
                            crate::MembershipElement::Comparison(comparison) => {
                                operator(context, comparison)?
                            }
                        });
                    }
                    Ok(result)
                },
            )?
        }
        Expr::AnyOp { .. }
        | Expr::AllOp { .. }
        | Expr::In { target: sqlparser::ast::InTarget::Subquery(_), .. } => {
            context.quantified_coercions(expression)?.map_or(
                Ok(Volatility::Volatile),
                |resolution| {
                    let (comparison, elements, array) = match resolution {
                        crate::QuantifiedCoercions::Scalar { comparison, elements, array } => {
                            (comparison, elements, array)
                        }
                        crate::QuantifiedCoercions::Row(comparisons) => {
                            let mut result = Volatility::Immutable;
                            for comparison in comparisons {
                                result = result.max(match comparison {
                                    Some(comparison) => operator(context, &comparison)?,
                                    None => Volatility::Volatile,
                                });
                            }
                            return Ok(result);
                        }
                    };
                    let mut result =
                        operator(context, &comparison)?.max(optional(context, array.as_ref())?);
                    match &elements {
                        crate::QuantifiedElements::Whole => {}
                        crate::QuantifiedElements::Constructor(elements)
                        | crate::QuantifiedElements::PushedCast(elements) => {
                            for element in elements {
                                result = result.max(optional(context, element.as_ref())?);
                            }
                        }
                    }
                    Ok(result)
                },
            )?
        }
        Expr::Like { .. } | Expr::ILike { .. } | Expr::SimilarTo { .. } => {
            context.pattern_coercions(expression)?.map_or(
                Ok(Volatility::Volatile),
                |resolution| {
                    Ok(operator_handle(context, &resolution.operator)?
                        .max(optional(context, resolution.subject.as_ref())?)
                        .max(optional(context, resolution.pattern.as_ref())?)
                        .max(optional(context, resolution.escape.as_ref())?)
                        .max(match &resolution.escape_function {
                            Some(handle) => function(context, handle)?,
                            None => Volatility::Immutable,
                        }))
                },
            )?
        }
        Expr::Array(array) => {
            let inputs: alloc::vec::Vec<&Expr> = array.elem.iter().collect();
            common(context, crate::CommonTypeKind::Array, &inputs)?
        }
        Expr::Case { operand, conditions, else_result, .. } => {
            let inputs: alloc::vec::Vec<&Expr> = else_result
                .as_deref()
                .into_iter()
                .chain(conditions.iter().map(|branch| &branch.result))
                .collect();
            let mut result = common(context, crate::CommonTypeKind::Case, &inputs)?;
            if operand.is_some() {
                for (position, _) in conditions.iter().enumerate() {
                    result = result.max(
                        context
                            .case_comparison(expression, position)?
                            .map_or(Ok(Volatility::Volatile), |resolution| {
                                operator(context, &resolution)
                            })?,
                    );
                }
            }
            result
        }
        Expr::Cast { .. } => Volatility::Volatile,
        _ => Volatility::Immutable,
    };
    Ok(result)
}

fn function<C: Context>(context: &mut C, handle: &C::Function) -> Result<Volatility, C::Error> {
    Ok(context.function(handle)?.map_or(Volatility::Volatile, |callee| {
        if callee.kind == crate::CalleeKind::Normal && !callee.returns_set {
            callee.volatility
        } else {
            Volatility::Volatile
        }
    }))
}

fn operator_handle<C: Context>(
    context: &mut C,
    handle: &C::Operator,
) -> Result<Volatility, C::Error> {
    let Some(description) = context.operator(handle)? else {
        return Ok(Volatility::Volatile);
    };
    if let Some(handle) = &description.function {
        function(context, handle)
    } else if description.builtin.is_some() || description.unary.is_some() {
        Ok(Volatility::Immutable)
    } else {
        Ok(Volatility::Volatile)
    }
}

fn operator<C: Context>(
    context: &mut C,
    resolution: &OperatorCoercions<C::Operator, C::Cast, C::Type>,
) -> Result<Volatility, C::Error> {
    Ok(operator_handle(context, &resolution.operator)?
        .max(optional(context, resolution.left.as_ref())?)
        .max(optional(context, resolution.right.as_ref())?))
}

fn optional<C: Context>(
    context: &mut C,
    conversion: Option<&Coercion<C::Cast, C::Type>>,
) -> Result<Volatility, C::Error> {
    conversion
        .map_or(Ok(Volatility::Immutable), |conversion| coercion_volatility(context, conversion))
}

/// Maximum volatility of the conversion's built-in and catalog steps.
///
/// Unknown effects and conversions past the depth limit are `Volatile`.
///
/// # Errors
/// Returns the catalog's metadata lookup error.
pub fn coercion_volatility<C: Context>(
    context: &mut C,
    conversion: &Coercion<C::Cast, C::Type>,
) -> Result<Volatility, C::Error> {
    coercion_at_depth(context, conversion, 0)
}

#[cfg_attr(feature = "recursive-protection", recursive::recursive)]
fn coercion_at_depth<C: Context>(
    context: &mut C,
    conversion: &Coercion<C::Cast, C::Type>,
    depth: u32,
) -> Result<Volatility, C::Error> {
    if depth >= crate::forward::DEPTH_LIMIT {
        return Ok(Volatility::Volatile);
    }
    conversion.steps.iter().try_fold(Volatility::Immutable, |current, step| {
        Ok(current.max(match step {
            CoercionStep::Function(handle)
            | CoercionStep::InOut(handle)
            | CoercionStep::LengthCoercion { cast: handle, .. } => {
                let modifier = match step {
                    CoercionStep::LengthCoercion { typmod, .. } => Some(*typmod),
                    _ => None,
                };
                match context.cast(handle, modifier)? {
                    Some(CastDescription::Builtin { .. }) => Volatility::Immutable,
                    Some(CastDescription::Function { function: handle, .. }) => {
                        function(context, &handle)?
                    }
                    None => Volatility::Volatile,
                }
            }
            CoercionStep::Array { element } => coercion_at_depth(context, element, depth + 1)?,
            CoercionStep::DomainCheck { .. } => Volatility::Volatile,
            _ => Volatility::Immutable,
        }))
    })
}

fn common<C: Context>(
    context: &mut C,
    kind: crate::CommonTypeKind,
    inputs: &[&Expr],
) -> Result<Volatility, C::Error> {
    context.common_type(kind, inputs)?.map_or(Ok(Volatility::Volatile), |resolution| {
        resolution.inputs.iter().try_fold(Volatility::Immutable, |current, conversion| {
            Ok(current.max(coercion_volatility(context, conversion)?))
        })
    })
}
