//! Catalog identities and the conversions attached to expression occurrences.

use alloc::vec::Vec;

use sql_values::postgres::BuiltinType;
use sqlparser::ast::BinaryOperator;

use crate::Type;

/// A conversion to an exact operand type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Coercion<Cast, Handle> {
    /// The converted operand's type.
    pub target: Type<Handle>,
    /// The steps in execution order.
    pub steps: Vec<CoercionStep<Cast, Handle>>,
}

/// One conversion whose cast functions receive `true` for written cast plans
/// and `false` for implicit or assignment plans.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoercionStep<Cast, Handle> {
    /// Input parsing of an unknown literal.
    LiteralInput {
        /// The type whose input function parses the literal.
        type_name: Type<Handle>,
    },
    /// Reading a domain as its base.
    DomainToBase {
        /// The underlying type.
        base: Type<Handle>,
    },
    /// A binary-compatible cast.
    Relabel(Cast),
    /// A cast function.
    Function(Cast),
    /// Conversion through output and input functions.
    InOut(Cast),
    /// Conversion through text without a catalog cast.
    AutomaticInOut {
        /// The type whose input function reads the output text.
        target: Type<Handle>,
    },
    /// Conversion of each array element.
    Array {
        /// The conversion applied to each element.
        element: Coercion<Cast, Handle>,
    },
    /// Conversion from an anonymous record.
    RecordToComposite,
    /// Conversion to an anonymous record.
    CompositeToRecord,
    /// Projection to an inherited row type.
    Inherited,
    /// Application of a type modifier.
    LengthCoercion {
        /// The type's modifier function.
        cast: Cast,
        /// The catalog type modifier.
        typmod: i32,
    },
    /// Checking a domain's constraints, including `NULL`.
    DomainCheck {
        /// The domain whose constraints apply.
        domain: Handle,
    },
}

/// The implementation of a catalog cast.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CastDescription<Function> {
    /// A conversion evaluated by `sql-values`.
    Builtin {
        /// The built-in source type.
        source: BuiltinType,
        /// The built-in target type.
        target: BuiltinType,
    },
    /// A function whose metadata describes its effects.
    Function {
        /// The catalog function.
        function: Function,
        /// The arguments accepted by the cast function.
        arity: CastFunctionArity,
    },
}

/// The arguments of a PostgreSQL cast function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CastFunctionArity {
    /// The source value.
    Value,
    /// The source value and target type modifier.
    ValueAndTypeModifier,
    /// The source value, target type modifier and explicit flag.
    ValueTypeModifierAndExplicitFlag,
}

impl CastFunctionArity {
    pub(crate) const fn argument_count(self) -> usize {
        match self {
            Self::Value => 1,
            Self::ValueAndTypeModifier => 2,
            Self::ValueTypeModifierAndExplicitFlag => 3,
        }
    }
}

/// The semantics and catalog relationships of an operator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperatorDescription<Operator, Function, Family, Handle> {
    /// Built-in semantics, present only for a built-in operator.
    pub builtin: Option<BinaryOperator>,
    /// Unary built-in semantics.
    pub unary: Option<sqlparser::ast::UnaryOperator>,
    /// The implementing function for a catalog operator.
    pub function: Option<Function>,
    /// The exact result type.
    pub returns: Type<Handle>,
    /// The catalog negator.
    pub negator: Option<Operator>,
    /// Btree families containing this operator.
    pub families: Vec<Family>,
}

impl<Operator, Function, Family, Handle> OperatorDescription<Operator, Function, Family, Handle> {
    /// Describes a built-in operator without catalog relationships.
    #[must_use]
    pub const fn builtin(operator: BinaryOperator, returns: Type<Handle>) -> Self {
        Self {
            builtin: Some(operator),
            unary: None,
            function: None,
            returns,
            negator: None,
            families: Vec::new(),
        }
    }
}

/// Resolution of a unary or binary operator occurrence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperatorCoercions<Operator, Cast, Handle> {
    /// The selected operator.
    pub operator: Operator,
    /// The left operand, absent for a unary operator.
    pub left: Option<Coercion<Cast, Handle>>,
    /// The right operand's conversion.
    pub right: Option<Coercion<Cast, Handle>>,
}

/// Resolution of an array comparison within an `IN` list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArrayCoercions<Operator, Cast, Handle> {
    /// The selected scalar comparison and its operand types.
    pub comparison: OperatorCoercions<Operator, Cast, Handle>,
    /// Conversion of the constructed array.
    pub array: Option<Coercion<Cast, Handle>>,
}

/// The comparison containing a membership element.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MembershipElement<Operator, Cast, Handle> {
    /// An element of the shared comparison array.
    Array(Option<Coercion<Cast, Handle>>),
    /// An independent comparison.
    Comparison(OperatorCoercions<Operator, Cast, Handle>),
}

/// Resolution of each element of an `IN` list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MembershipCoercions<Operator, Cast, Handle> {
    /// The shared array comparison.
    pub array: Option<ArrayCoercions<Operator, Cast, Handle>>,
    /// One resolution per written element.
    pub elements: Vec<MembershipElement<Operator, Cast, Handle>>,
}

/// Conversions at the inputs of a pattern match.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatternCoercions<Operator, Function, Cast, Handle> {
    /// The escape-processing function, when PostgreSQL inserts one.
    pub escape_function: Option<Function>,
    /// The selected matching operator.
    pub operator: Operator,
    /// The subject's conversion.
    pub subject: Option<Coercion<Cast, Handle>>,
    /// The pattern's conversion before escape processing.
    pub pattern: Option<Coercion<Cast, Handle>>,
    /// The escape argument's conversion.
    pub escape: Option<Coercion<Cast, Handle>>,
}

/// Independent comparisons against a range's bounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RangeCoercions<Operator, Cast, Handle> {
    /// The lower-bound comparison.
    pub low: OperatorCoercions<Operator, Cast, Handle>,
    /// The upper-bound comparison.
    pub high: OperatorCoercions<Operator, Cast, Handle>,
}

/// Placement of a quantified comparison's element conversions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuantifiedElements<Cast, Handle> {
    /// Conversion of the array as a whole.
    Whole,
    /// Conversions within an array constructor.
    Constructor(Vec<Option<Coercion<Cast, Handle>>>),
    /// Conversions pushed through a cast into its array constructor.
    PushedCast(Vec<Option<Coercion<Cast, Handle>>>),
}

/// Resolution of a quantified comparison or subquery membership.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuantifiedCoercions<Operator, Cast, Handle> {
    /// A scalar operand compared with array elements or a subquery column.
    Scalar {
        /// The selected comparison and its operand conversions.
        comparison: OperatorCoercions<Operator, Cast, Handle>,
        /// The element conversions before array conversion.
        elements: QuantifiedElements<Cast, Handle>,
        /// The conversion of the resulting array.
        array: Option<Coercion<Cast, Handle>>,
    },
    /// One comparison per row field in written order, with `None` for an
    /// unproved field.
    Row(Vec<Option<OperatorCoercions<Operator, Cast, Handle>>>),
}

/// The catalog's interpretation of call syntax.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallResolution<Function, Cast, Handle> {
    /// A selected function and its argument conversions.
    Function(CallCoercions<Function, Cast, Handle>),
    /// A type-name call converting its sole argument explicitly.
    Coercion(Coercion<Cast, Handle>),
}

/// Resolution of a function call in written argument order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallCoercions<Function, Cast, Handle> {
    /// The selected function.
    pub function: Function,
    /// One conversion per written argument.
    pub arguments: Vec<Option<Coercion<Cast, Handle>>>,
    /// Parameter-order bindings, required for named or mixed notation.
    pub parameters: Option<Vec<CallArgument<Handle>>>,
}

/// The argument bound to one function parameter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallArgument<Handle> {
    /// A zero-based index into the written arguments.
    Written(usize),
    /// The evaluated default for an omitted argument.
    Default(crate::Evaluation<Handle>),
}

/// A construct whose inputs share a common type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommonTypeKind {
    /// Membership array inputs.
    Membership,
    /// Conditional result branches, with the default branch first.
    Case,
    /// Arguments of `COALESCE`.
    Coalesce,
    /// Arguments of `GREATEST`.
    Greatest,
    /// Arguments of `LEAST`.
    Least,
    /// Columns of a set operation.
    SetOperation,
    /// Elements of an array constructor.
    Array,
}

/// A selected common type and its input conversions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommonType<Cast, Handle> {
    /// The common type.
    pub target: Type<Handle>,
    /// One conversion per input in supplied order.
    pub inputs: Vec<Coercion<Cast, Handle>>,
}

pub(crate) enum Narrowing {
    Unsupported,
    Structural,
    Operator(BinaryOperator),
}

pub(crate) fn narrowing<C: crate::Context>(
    context: &mut C,
    expression: &sqlparser::ast::Expr,
) -> Result<Narrowing, C::Error> {
    use sqlparser::ast::Expr;
    if !context.has_catalog() {
        return Ok(Narrowing::Structural);
    }
    let operator = match expression {
        Expr::BinaryOp { op, .. } if !matches!(op, BinaryOperator::And | BinaryOperator::Or) => {
            let Some(resolution) = context.operator_coercions(expression)? else {
                return Ok(Narrowing::Unsupported);
            };
            preserving_operator(context, &resolution)?
        }
        Expr::AnyOp { right, .. } | Expr::AllOp { right, .. } => {
            quantified_operator(context, expression, right)?
        }
        _ => {
            return Ok(if structural_narrowing_safe(context, expression)? {
                Narrowing::Structural
            } else {
                Narrowing::Unsupported
            });
        }
    };
    Ok(operator.map_or(Narrowing::Unsupported, Narrowing::Operator))
}

fn quantified_operator<C: crate::Context>(
    context: &mut C,
    expression: &sqlparser::ast::Expr,
    right: &sqlparser::ast::Expr,
) -> Result<Option<BinaryOperator>, C::Error> {
    use sqlparser::ast::Expr;
    let Some(resolution) = context.quantified_coercions(expression)? else {
        return Ok(None);
    };
    let QuantifiedCoercions::Scalar { comparison, elements, array } = resolution else {
        return Ok(None);
    };
    if !optional_preserves(context, array.as_ref())? {
        return Ok(None);
    }
    match &elements {
        QuantifiedElements::Whole => {}
        QuantifiedElements::Constructor(conversions)
        | QuantifiedElements::PushedCast(conversions) => {
            let mut constructor = crate::support::unnest(right);
            if matches!(elements, QuantifiedElements::PushedCast(_)) {
                let Expr::Cast { expr, .. } = constructor else { return Ok(None) };
                constructor = crate::support::unnest(expr);
            }
            let Expr::Array(array) = constructor else { return Ok(None) };
            if array.elem.len() != conversions.len() {
                return Ok(None);
            }
            for conversion in conversions {
                if !optional_preserves(context, conversion.as_ref())? {
                    return Ok(None);
                }
            }
        }
    }
    preserving_operator(context, &comparison)
}

fn structural_narrowing_safe<C: crate::Context>(
    context: &mut C,
    expression: &sqlparser::ast::Expr,
) -> Result<bool, C::Error> {
    use sqlparser::ast::Expr;
    match expression {
        Expr::Between { negated, .. } => {
            let Some(resolution) = context.range_coercions(expression)? else {
                return Ok(false);
            };
            let (low, high) = if *negated {
                (BinaryOperator::Lt, BinaryOperator::Gt)
            } else {
                (BinaryOperator::GtEq, BinaryOperator::LtEq)
            };
            Ok(comparison_preserves(context, &resolution.low, &low)?
                && comparison_preserves(context, &resolution.high, &high)?)
        }
        Expr::In { target: sqlparser::ast::InTarget::List(list), negated, .. } => {
            let Some(resolution) = context.membership_coercions(expression)? else {
                return Ok(false);
            };
            if resolution.elements.len() != list.len() {
                return Ok(false);
            }
            let expected = if *negated { BinaryOperator::NotEq } else { BinaryOperator::Eq };
            if let Some(array) = &resolution.array
                && (!comparison_preserves(context, &array.comparison, &expected)?
                    || !optional_preserves(context, array.array.as_ref())?)
            {
                return Ok(false);
            }
            for element in &resolution.elements {
                let safe = match element {
                    MembershipElement::Array(conversion) => {
                        resolution.array.is_some()
                            && optional_preserves(context, conversion.as_ref())?
                    }
                    MembershipElement::Comparison(comparison) => {
                        comparison_preserves(context, comparison, &expected)?
                    }
                };
                if !safe {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Expr::UnaryOp { op: sqlparser::ast::UnaryOperator::Not, .. } => Ok(true),
        Expr::UnaryOp { .. }
        | Expr::Function(_)
        | Expr::Cast { .. }
        | Expr::In { .. }
        | Expr::Like { .. }
        | Expr::ILike { .. }
        | Expr::SimilarTo { .. }
        | Expr::Case { .. } => Ok(false),
        _ => Ok(true),
    }
}

fn comparison_preserves<C: crate::Context>(
    context: &mut C,
    resolution: &OperatorCoercions<C::Operator, C::Cast, C::Type>,
    expected: &BinaryOperator,
) -> Result<bool, C::Error> {
    Ok(preserving_operator(context, resolution)?.as_ref() == Some(expected))
}

pub(crate) fn preserving_operator<C: crate::Context>(
    context: &mut C,
    resolution: &OperatorCoercions<C::Operator, C::Cast, C::Type>,
) -> Result<Option<BinaryOperator>, C::Error> {
    let Some(operator) = context.operator(&resolution.operator)? else {
        return Ok(None);
    };
    if optional_preserves(context, resolution.left.as_ref())?
        && optional_preserves(context, resolution.right.as_ref())?
    {
        Ok(operator.builtin)
    } else {
        Ok(None)
    }
}

fn optional_preserves<C: crate::Context>(
    context: &mut C,
    conversion: Option<&Coercion<C::Cast, C::Type>>,
) -> Result<bool, C::Error> {
    conversion.map_or(Ok(true), |conversion| preserving(context, conversion))
}

pub(crate) fn preserving<C: crate::Context>(
    context: &mut C,
    conversion: &Coercion<C::Cast, C::Type>,
) -> Result<bool, C::Error> {
    let mut preserves = true;
    for step in &conversion.steps {
        preserves &= match step {
            CoercionStep::DomainToBase { .. }
            | CoercionStep::Relabel(_)
            | CoercionStep::LiteralInput {
                type_name: Type::Builtin(BuiltinType::Text | BuiltinType::Varchar(None)),
            } => true,
            CoercionStep::LiteralInput { type_name }
                if type_name.enum_labels(context).is_some() =>
            {
                true
            }
            CoercionStep::Array { element } => preserving(context, element)?,
            CoercionStep::Function(handle) => {
                match context.cast(handle, None)? {
                    Some(CastDescription::Builtin { source, target }) => {
                        builtin_preserves(source, target)
                    }
                    _ => false,
                }
            }
            _ => false,
        };
    }
    Ok(preserves)
}

pub(crate) fn builtin_preserves(source: BuiltinType, target: BuiltinType) -> bool {
    source == target
        || matches!(
            (source, target),
            (
                BuiltinType::Smallint,
                BuiltinType::Integer | BuiltinType::Bigint | BuiltinType::Numeric(None)
            ) | (BuiltinType::Integer, BuiltinType::Bigint | BuiltinType::Numeric(None))
                | (BuiltinType::Bigint, BuiltinType::Numeric(None))
                | (BuiltinType::Varchar(_) | BuiltinType::Name, BuiltinType::Text)
                | (BuiltinType::Date, BuiltinType::Timestamp(None))
        )
}
