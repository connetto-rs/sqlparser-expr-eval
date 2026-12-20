//! Volatility of operations and their inserted conversions.

use sqlparser::ast::{BinaryOperator, Expr, LikeKind};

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
        } if crate::syntax::signed_number(expr, true).is_some() => Volatility::Immutable,
        _ if crate::support::spelled_row_comparison(expression) => {
            match context.row_coercions(expression)? {
                Some(comparisons) => fields(context, &comparisons)?,
                None => single_operator(context, expression)?,
            }
        }
        Expr::BinaryOp { .. }
        | Expr::UnaryOp { .. }
        | Expr::IsDistinctFrom(_, _)
        | Expr::IsNotDistinctFrom(_, _) => single_operator(context, expression)?,
        Expr::Function(call) if matches!(call.args, sqlparser::ast::FunctionArguments::None) => {
            Volatility::Stable
        }
        Expr::Function(call) => {
            match crate::support::simple_name(&call.name).as_deref() {
                Some(name @ ("coalesce" | "greatest" | "least")) => {
                    let Some(arguments) = crate::syntax::plain_arguments(call) else {
                        return Ok(Volatility::Volatile);
                    };
                    let inputs: alloc::vec::Vec<&Expr> =
                        arguments.iter().filter_map(crate::syntax::argument_expression).collect();
                    let kind = match name {
                        "greatest" => crate::CommonTypeKind::Greatest,
                        "least" => crate::CommonTypeKind::Least,
                        _ => crate::CommonTypeKind::Coalesce,
                    };
                    common(context, kind, &inputs)?
                }
                Some("nullif") => single_operator(context, expression)?,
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
                            return fields(context, &comparisons);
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
        Expr::Like { kind: LikeKind::Like, .. } | Expr::ILike { .. } | Expr::SimilarTo { .. } => {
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

/// The volatility of the one operator the context resolves for `expression`,
/// `Volatile` when it resolves none.
fn single_operator<C: Context>(context: &mut C, expression: &Expr) -> Result<Volatility, C::Error> {
    context
        .operator_coercions(expression)?
        .map_or(Ok(Volatility::Volatile), |resolution| operator(context, &resolution))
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

/// The volatility of one comparison per field, an unproved field volatile.
#[expect(clippy::type_complexity, reason = "field plans carry the context's catalog handles")]
fn fields<C: Context>(
    context: &mut C,
    comparisons: &[Option<OperatorCoercions<C::Operator, C::Cast, C::Type>>],
) -> Result<Volatility, C::Error> {
    let mut result = Volatility::Immutable;
    for comparison in comparisons {
        result = result.max(match comparison {
            Some(comparison) => operator(context, comparison)?,
            None => Volatility::Volatile,
        });
    }
    Ok(result)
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

#[cfg(test)]
mod tests {
    use sql_values::postgres::BuiltinType;

    use super::*;
    use crate::{
        ArrayCoercions, CallCoercions, CallResolution, CommonType, MembershipCoercions,
        MembershipElement, PatternCoercions, QuantifiedCoercions, QuantifiedElements, Type,
        resolution::tests::{Catalog, comparison, conversion, parse},
    };

    #[test]
    fn call_effects_include_inserted_conversions() {
        let mut context = Catalog::default();
        for (call, expected) in [
            (None, Volatility::Volatile),
            (Some(CallResolution::Coercion(conversion(3))), Volatility::Stable),
            (
                Some(CallResolution::Function(CallCoercions {
                    function: 1,
                    arguments: vec![Some(conversion(3))],
                    parameters: None,
                })),
                Volatility::Stable,
            ),
            (
                Some(CallResolution::Function(CallCoercions {
                    function: 4,
                    arguments: vec![],
                    parameters: None,
                })),
                Volatility::Volatile,
            ),
        ] {
            context.call = call;
            assert_eq!(volatility(&mut context, &parse("custom(1)")).expect("catalog"), expected);
        }
        assert_eq!(
            coercion_volatility(&mut context, &conversion(0)).expect("catalog"),
            Volatility::Volatile
        );
        context.common = Some(CommonType {
            target: Type::Builtin(BuiltinType::Integer),
            inputs: vec![conversion(3)],
        });
        assert_eq!(
            volatility(&mut context, &parse("coalesce(1, 2)")).expect("catalog"),
            Volatility::Stable
        );
        assert_eq!(
            volatility(&mut context, &parse("coalesce(DISTINCT 1)")).expect("catalog"),
            Volatility::Volatile
        );
    }

    #[test]
    fn membership_effects_include_shared_array_and_elements() {
        let mut context = Catalog::default();
        for (array_conversion, element_conversion) in
            [(Some(conversion(3)), None), (None, Some(conversion(3)))]
        {
            context.membership = Some(MembershipCoercions {
                array: Some(ArrayCoercions { comparison: comparison(), array: array_conversion }),
                elements: vec![MembershipElement::Array(element_conversion)],
            });
            assert_eq!(
                volatility(&mut context, &parse("1 IN (2)")).expect("catalog"),
                Volatility::Stable
            );
        }
    }

    #[test]
    fn quantified_effects_include_every_field_and_element() {
        let mut context = Catalog::default();
        for (resolution, expected) in [
            (
                QuantifiedCoercions::Row(vec![
                    Some(comparison()),
                    Some(OperatorCoercions { operator: 3, ..comparison() }),
                ]),
                Volatility::Stable,
            ),
            (QuantifiedCoercions::Row(vec![Some(comparison()), None]), Volatility::Volatile),
            (
                QuantifiedCoercions::Scalar {
                    comparison: comparison(),
                    elements: QuantifiedElements::Constructor(vec![None, Some(conversion(3))]),
                    array: None,
                },
                Volatility::Stable,
            ),
            (
                QuantifiedCoercions::Scalar {
                    comparison: comparison(),
                    elements: QuantifiedElements::PushedCast(vec![Some(conversion(3))]),
                    array: None,
                },
                Volatility::Stable,
            ),
        ] {
            context.quantified = Some(resolution);
            assert_eq!(
                volatility(&mut context, &parse("1 = ANY(ARRAY[2, 3])")).expect("catalog"),
                expected
            );
        }
    }

    #[test]
    fn row_comparison_effects_include_every_field() {
        let mut context = Catalog::default();
        for (row, expected) in [
            (None, Volatility::Volatile),
            (Some(vec![Some(comparison()), Some(comparison())]), Volatility::Immutable),
            (
                Some(vec![
                    Some(comparison()),
                    Some(OperatorCoercions { operator: 3, ..comparison() }),
                ]),
                Volatility::Stable,
            ),
            (
                Some(vec![
                    Some(comparison()),
                    Some(OperatorCoercions { left: Some(conversion(3)), ..comparison() }),
                ]),
                Volatility::Stable,
            ),
            (Some(vec![Some(comparison()), None]), Volatility::Volatile),
        ] {
            context.operator = row.is_some().then(comparison);
            context.row = row;
            for expression in [
                "(1, 2) = (3, 4)",
                "ROW(1, 2) <> ROW(3, 4)",
                "(1, 2) IS DISTINCT FROM (3, 4)",
                "(1, 2) IS NOT DISTINCT FROM (3, 4)",
            ] {
                assert_eq!(
                    volatility(&mut context, &parse(expression)).expect("catalog"),
                    expected,
                    "{expression}"
                );
            }
        }
    }

    #[test]
    fn pattern_effects_include_escape_function_and_all_conversions() {
        let mut context = Catalog::default();
        for expression in ["'a' LIKE 'b'", "'a' ILIKE 'b'", "'a' SIMILAR TO 'b'"] {
            for position in 0..5 {
                context.pattern = Some(PatternCoercions {
                    operator: 1,
                    subject: (position == 0).then(|| conversion(3)),
                    pattern: (position == 1).then(|| conversion(3)),
                    escape: (position == 2).then(|| conversion(3)),
                    escape_function: (position == 3).then_some(3),
                });
                assert_eq!(
                    volatility(&mut context, &parse(expression)).expect("catalog"),
                    if position == 4 { Volatility::Immutable } else { Volatility::Stable }
                );
            }
        }
    }

    #[test]
    fn case_effects_combine_results_and_operand_comparisons() {
        let mut context = Catalog {
            common: Some(CommonType {
                target: Type::Builtin(BuiltinType::Integer),
                inputs: vec![conversion(3)],
            }),
            ..Catalog::default()
        };
        assert_eq!(
            volatility(&mut context, &parse("CASE WHEN TRUE THEN 1 ELSE 2 END")).expect("catalog"),
            Volatility::Stable
        );
        context.common.as_mut().expect("common type").inputs.clear();
        for (operator, expected) in [
            (None, Volatility::Volatile),
            (Some(OperatorCoercions { operator: 3, ..comparison() }), Volatility::Stable),
        ] {
            context.operator = operator;
            assert_eq!(
                volatility(&mut context, &parse("CASE 1 WHEN 2 THEN 3 ELSE 4 END"))
                    .expect("catalog"),
                expected
            );
        }
    }

    #[test]
    fn missing_operator_semantics_are_volatile() {
        let mut context = Catalog::default();
        for handle in [0, 2] {
            context.operator = Some(OperatorCoercions { operator: handle, ..comparison() });
            assert_eq!(
                volatility(&mut context, &parse("1 = 2")).expect("catalog"),
                Volatility::Volatile
            );
        }
    }

    #[test]
    fn comparison_metadata_errors_propagate_from_compound_operations() {
        let failed = OperatorCoercions { operator: 5, ..comparison() };
        let mut context = Catalog {
            membership: Some(MembershipCoercions {
                array: None,
                elements: vec![MembershipElement::Comparison(failed.clone())],
            }),
            quantified: Some(QuantifiedCoercions::Scalar {
                comparison: failed,
                elements: QuantifiedElements::Whole,
                array: None,
            }),
            pattern: Some(PatternCoercions {
                operator: 5,
                subject: None,
                pattern: None,
                escape: None,
                escape_function: None,
            }),
            ..Catalog::default()
        };
        for expression in ["1 IN (2)", "1 = ANY(ARRAY[2])", "'a' LIKE 'b'"] {
            assert_eq!(
                volatility(&mut context, &parse(expression)),
                Err("operator metadata unavailable")
            );
        }
    }
}
