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

/// The context's resolution of an explicit cast between two types.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum CastResolution<Cast, Handle> {
    /// The conversion the cast applies.
    Coercion(Coercion<Cast, Handle>),
    /// Both types resolve and no explicit cast joins them, so PostgreSQL
    /// refuses the cast with `42846` before it runs the operand.
    Missing,
    /// The context does not resolve the cast.
    #[default]
    Unresolved,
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
    /// One entry per written argument. `None` and a coercion with no steps
    /// both pass the argument unconverted, and the coercion's target names
    /// the type it passes. A wildcard is `None`.
    pub arguments: Vec<Option<Coercion<Cast, Handle>>>,
    /// Parameter-order bindings, required for named or mixed notation.
    pub parameters: Option<Vec<CallArgument<Handle>>>,
}

/// The argument bound to one function parameter.
#[derive(Clone, Debug, PartialEq, Eq)]
#[expect(clippy::large_enum_variant, reason = "Inline defaults avoid per-argument allocation")]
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
    dialect: &dyn crate::ContextFreeDialect,
    context: &mut C,
    expression: &sqlparser::ast::Expr,
) -> Result<Narrowing, C::Error> {
    use sqlparser::ast::{Expr, LikeKind};
    if !context.has_catalog() {
        return Ok(Narrowing::Structural);
    }
    let operator = match expression {
        Expr::BinaryOp { left, op, right }
            if !matches!(op, BinaryOperator::And | BinaryOperator::Or) =>
        {
            if let Some((fields, other)) =
                crate::support::row_equality_operands(dialect, left, op, right)
            {
                if fields.len() == other.len() {
                    row_operator(context, expression, op, fields.len())?
                } else {
                    None
                }
            } else {
                let Some(resolution) = context.operator_coercions(expression)? else {
                    return Ok(Narrowing::Unsupported);
                };
                preserving_operator(context, &resolution)?
            }
        }
        Expr::AnyOp { right, .. } | Expr::AllOp { right, .. } => {
            quantified_operator(context, expression, right)?
        }
        Expr::Like { any: false, kind: LikeKind::Like, negated, .. } => {
            let Some(resolution) = context.pattern_coercions(expression)? else {
                return Ok(Narrowing::Unsupported);
            };
            let written =
                if *negated { BinaryOperator::PGNotLikeMatch } else { BinaryOperator::PGLikeMatch };
            if optional_preserves(context, resolution.subject.as_ref())?
                && optional_preserves(context, resolution.pattern.as_ref())?
            {
                context
                    .operator(&resolution.operator)?
                    .and_then(|description| description.builtin)
                    .filter(|builtin| *builtin == written)
            } else {
                None
            }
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

/// `written`, the operator of a row `=` or `<>` over `width` field pairs,
/// where the catalog resolves it to a value-preserving `written` for each
/// pair.
fn row_operator<C: crate::Context>(
    context: &mut C,
    expression: &sqlparser::ast::Expr,
    written: &BinaryOperator,
    width: usize,
) -> Result<Option<BinaryOperator>, C::Error> {
    let Some(comparisons) = context.row_coercions(expression)? else {
        return Ok(None);
    };
    if comparisons.len() != width {
        return Ok(None);
    }
    for comparison in &comparisons {
        let Some(comparison) = comparison else {
            return Ok(None);
        };
        if !comparison_preserves(context, comparison, written)? {
            return Ok(None);
        }
    }
    Ok(Some(written.clone()))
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
            let mut constructor = crate::syntax::unnest(right);
            if matches!(elements, QuantifiedElements::PushedCast(_)) {
                let Expr::Cast { expr, .. } = constructor else { return Ok(None) };
                constructor = crate::syntax::unnest(expr);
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
        | Expr::SimilarTo { .. } => Ok(false),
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

#[cfg(test)]
pub(crate) mod tests {
    use sqlparser::{
        ast::{Expr, Function},
        dialect::PostgreSqlDialect,
        parser::Parser,
    };

    use super::*;
    use crate::{Callee, Context, Resolved, Volatility};

    #[derive(Default)]
    pub(crate) struct Catalog {
        pub(crate) operator: Option<OperatorCoercions<u32, u32, u32>>,
        pub(crate) quantified: Option<QuantifiedCoercions<u32, u32, u32>>,
        pub(crate) row: Option<Vec<Option<OperatorCoercions<u32, u32, u32>>>>,
        pub(crate) membership: Option<MembershipCoercions<u32, u32, u32>>,
        pub(crate) range: Option<RangeCoercions<u32, u32, u32>>,
        pub(crate) pattern: Option<PatternCoercions<u32, u32, u32, u32>>,
        pub(crate) call: Option<CallResolution<u32, u32, u32>>,
        pub(crate) common: Option<CommonType<u32, u32>>,
        pub(crate) legacy: bool,
        pub(crate) callees: Vec<Callee<u32>>,
        pub(crate) explicit: CastResolution<u32, u32>,
        pub(crate) coercion: CastResolution<u32, u32>,
    }

    impl Context for Catalog {
        type Reference = u32;
        type Type = u32;
        type Operator = u32;
        type Function = u32;
        type Cast = u32;
        type OperatorFamily = u32;
        type Error = &'static str;

        fn reference(&mut self, _: &Expr) -> Result<Option<Resolved<u32, u32>>, Self::Error> {
            Ok(None)
        }

        fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Self::Error> {
            Ok(self.callees.clone())
        }

        fn has_catalog(&self) -> bool {
            !self.legacy
        }

        fn operator_coercions(
            &mut self,
            _: &Expr,
        ) -> Result<Option<OperatorCoercions<u32, u32, u32>>, Self::Error> {
            Ok(self.operator.clone())
        }

        fn quantified_coercions(
            &mut self,
            _: &Expr,
        ) -> Result<Option<QuantifiedCoercions<u32, u32, u32>>, Self::Error> {
            Ok(self.quantified.clone())
        }

        fn membership_coercions(
            &mut self,
            _: &Expr,
        ) -> Result<Option<MembershipCoercions<u32, u32, u32>>, Self::Error> {
            Ok(self.membership.clone())
        }

        fn row_coercions(
            &mut self,
            _: &Expr,
        ) -> Result<Option<Vec<Option<OperatorCoercions<u32, u32, u32>>>>, Self::Error> {
            Ok(self.row.clone())
        }

        fn range_coercions(
            &mut self,
            _: &Expr,
        ) -> Result<Option<RangeCoercions<u32, u32, u32>>, Self::Error> {
            Ok(self.range.clone())
        }

        fn pattern_coercions(
            &mut self,
            _: &Expr,
        ) -> Result<Option<PatternCoercions<u32, u32, u32, u32>>, Self::Error> {
            Ok(self.pattern.clone())
        }

        fn case_comparison(
            &mut self,
            _: &Expr,
            _: usize,
        ) -> Result<Option<OperatorCoercions<u32, u32, u32>>, Self::Error> {
            Ok(self.operator.clone())
        }

        fn call_resolution(
            &mut self,
            _: &Expr,
        ) -> Result<Option<CallResolution<u32, u32, u32>>, Self::Error> {
            Ok(self.call.clone())
        }

        fn common_type(
            &mut self,
            _: CommonTypeKind,
            _: &[&Expr],
        ) -> Result<Option<CommonType<u32, u32>>, Self::Error> {
            Ok(self.common.clone())
        }

        fn operator(
            &mut self,
            handle: &u32,
        ) -> Result<Option<OperatorDescription<u32, u32, u32, u32>>, Self::Error> {
            if *handle == 5 {
                return Err("operator metadata unavailable");
            }
            if *handle == 6 {
                return Ok(Some(OperatorDescription::builtin(
                    BinaryOperator::PGLikeMatch,
                    Type::Builtin(BuiltinType::Boolean),
                )));
            }
            if *handle == 0 {
                return Ok(None);
            }
            let mut description = OperatorDescription::builtin(
                BinaryOperator::Eq,
                Type::Builtin(BuiltinType::Boolean),
            );
            if *handle >= 2 {
                description.builtin = None;
            }
            if *handle >= 3 {
                description.function = Some(*handle);
            }
            Ok(Some(description))
        }

        fn function(&mut self, handle: &u32) -> Result<Option<Callee<u32>>, Self::Error> {
            Ok(Some(callee(
                if *handle == 3 { Volatility::Stable } else { Volatility::Immutable },
                *handle == 4,
            )))
        }

        fn cast(
            &mut self,
            handle: &u32,
            _: Option<i32>,
        ) -> Result<Option<CastDescription<u32>>, Self::Error> {
            Ok((*handle != 0).then_some(CastDescription::Function {
                function: *handle,
                arity: CastFunctionArity::Value,
            }))
        }

        fn explicit_cast(
            &mut self,
            _: &Expr,
            _: &Type<u32>,
        ) -> Result<CastResolution<u32, u32>, Self::Error> {
            Ok(self.explicit.clone())
        }

        fn explicit_coercion(
            &mut self,
            _: &Type<u32>,
            _: &Type<u32>,
        ) -> Result<CastResolution<u32, u32>, Self::Error> {
            Ok(self.coercion.clone())
        }
    }

    /// Parses one PostgreSQL expression.
    pub(crate) fn parse(text: &str) -> Expr {
        Parser::new(&PostgreSqlDialect {})
            .try_with_sql(text)
            .expect("valid SQL")
            .parse_expr()
            .expect("expression")
    }

    /// Describes a function's effects.
    pub(crate) fn callee(volatility: Volatility, returns_set: bool) -> Callee<u32> {
        Callee::new(
            None,
            crate::NullInput::Strict,
            crate::NullResult::OnlyOnNullInput,
            volatility,
            crate::CalleeKind::Normal,
            Type::Builtin(BuiltinType::Boolean),
            returns_set,
            false,
            false,
            0,
        )
    }

    /// Selects an equality comparison.
    pub(crate) fn comparison() -> OperatorCoercions<u32, u32, u32> {
        OperatorCoercions { operator: 1, left: None, right: None }
    }

    /// Converts through a catalog function.
    pub(crate) fn conversion(handle: u32) -> Coercion<u32, u32> {
        Coercion {
            target: Type::Builtin(BuiltinType::Integer),
            steps: vec![CoercionStep::Function(handle)],
        }
    }

    /// Checks whether a predicate can narrow its inputs.
    fn safe(context: &mut Catalog, text: &str) -> bool {
        !matches!(
            narrowing(&PostgreSqlDialect {}, context, &parse(text)).expect("catalog"),
            Narrowing::Unsupported
        )
    }

    #[test]
    fn row_narrowing_requires_a_preserving_written_operator_per_field() {
        let mut context = Catalog { operator: Some(comparison()), ..Catalog::default() };
        for expression in ["(1, 2) = (3, 4)", "ROW(1, 2) = ROW(3, 4)"] {
            for (row, expected) in [
                (None, false),
                (Some(vec![Some(comparison()), Some(comparison())]), true),
                (Some(vec![Some(comparison())]), false),
                (Some(vec![Some(comparison()), None]), false),
                (
                    Some(vec![
                        Some(comparison()),
                        Some(OperatorCoercions { operator: 2, ..comparison() }),
                    ]),
                    false,
                ),
                (
                    Some(vec![
                        Some(comparison()),
                        Some(OperatorCoercions { left: Some(conversion(3)), ..comparison() }),
                    ]),
                    false,
                ),
            ] {
                context.row = row;
                assert_eq!(safe(&mut context, expression), expected, "{expression}");
            }
        }
        context.row = Some(vec![Some(comparison()), Some(comparison())]);
        assert!(!safe(&mut context, "(1, 2) <> (3, 4)"));
        assert!(!safe(&mut context, "(1, 2) = (3, 4, 5)"));
    }

    /// A pattern match narrows its inputs only under the written built-in
    /// operator with value-preserving operand conversions.
    #[test]
    fn pattern_narrowing_requires_the_written_operator() {
        let like = PatternCoercions {
            escape_function: None,
            operator: 6,
            subject: None,
            pattern: None,
            escape: None,
        };
        let mut context = Catalog::default();
        assert!(!safe(&mut context, "'a' LIKE 'b'"));
        context.pattern = Some(like.clone());
        assert!(safe(&mut context, "'a' LIKE 'b'"));
        assert!(!safe(&mut context, "'a' NOT LIKE 'b'"));
        for unsafe_like in [
            PatternCoercions { operator: 1, ..like.clone() },
            PatternCoercions { subject: Some(conversion(3)), ..like.clone() },
            PatternCoercions { pattern: Some(conversion(3)), ..like },
        ] {
            context.pattern = Some(unsafe_like);
            assert!(!safe(&mut context, "'a' LIKE 'b'"));
        }
    }

    #[test]
    fn unresolved_predicates_cannot_narrow() {
        let mut context = Catalog::default();
        for expression in ["1 = 2", "1 = ANY(ARRAY[2])", "1 BETWEEN 2 AND 3", "1 IN (2, 3)"] {
            assert!(!safe(&mut context, expression), "{expression}");
        }
        assert!(safe(&mut context, "NOT TRUE"));
        for handle in [0, 2] {
            context.operator = Some(OperatorCoercions { operator: handle, ..comparison() });
            assert!(!safe(&mut context, "1 = 2"));
        }
        context.operator = Some(OperatorCoercions { left: Some(conversion(3)), ..comparison() });
        assert!(!safe(&mut context, "1 = 2"));
    }

    #[test]
    fn quantified_narrowing_requires_preserving_element_placement() {
        let mut context = Catalog {
            quantified: Some(QuantifiedCoercions::Row(vec![Some(comparison())])),
            ..Catalog::default()
        };
        assert!(!safe(&mut context, "1 = ANY(ARRAY[2])"));
        for (expression, elements, array, expected) in [
            ("1 = ANY(ARRAY[2])", QuantifiedElements::Whole, Some(conversion(3)), false),
            ("1 = ANY(ARRAY[2])", QuantifiedElements::Constructor(vec![None]), None, true),
            ("1 = ANY(ARRAY[2])", QuantifiedElements::Constructor(vec![]), None, false),
            (
                "1 = ANY(ARRAY[2])",
                QuantifiedElements::Constructor(vec![Some(conversion(3))]),
                None,
                false,
            ),
            ("1 = ANY(items)", QuantifiedElements::Constructor(vec![None]), None, false),
            ("1 = ANY(ARRAY[2])", QuantifiedElements::PushedCast(vec![None]), None, false),
            (
                "1 = ANY(CAST(ARRAY[2] AS INTEGER[]))",
                QuantifiedElements::PushedCast(vec![None]),
                None,
                true,
            ),
            (
                "1 = ANY(CAST(items AS INTEGER[]))",
                QuantifiedElements::PushedCast(vec![None]),
                None,
                false,
            ),
        ] {
            context.quantified =
                Some(QuantifiedCoercions::Scalar { comparison: comparison(), elements, array });
            assert_eq!(safe(&mut context, expression), expected, "{expression}");
        }
    }

    #[test]
    fn membership_narrowing_requires_matching_preserving_comparisons() {
        let mut context = Catalog::default();
        for (array, elements, expected) in [
            (None, vec![], false),
            (None, vec![MembershipElement::Array(None)], false),
            (
                Some(ArrayCoercions { comparison: comparison(), array: None }),
                vec![MembershipElement::Array(None)],
                true,
            ),
            (
                Some(ArrayCoercions { comparison: comparison(), array: Some(conversion(3)) }),
                vec![MembershipElement::Array(None)],
                false,
            ),
            (
                Some(ArrayCoercions {
                    comparison: OperatorCoercions { operator: 2, ..comparison() },
                    array: None,
                }),
                vec![MembershipElement::Array(None)],
                false,
            ),
            (
                Some(ArrayCoercions { comparison: comparison(), array: None }),
                vec![MembershipElement::Array(Some(conversion(3)))],
                false,
            ),
        ] {
            context.membership = Some(MembershipCoercions { array, elements });
            assert_eq!(safe(&mut context, "1 IN (2)"), expected);
        }
    }

    #[test]
    fn array_conversion_preserves_only_preserving_elements() {
        let mut context = Catalog::default();
        for (element, expected) in [
            (
                Coercion {
                    target: Type::Builtin(BuiltinType::Text),
                    steps: vec![CoercionStep::LiteralInput {
                        type_name: Type::Builtin(BuiltinType::Text),
                    }],
                },
                true,
            ),
            (conversion(3), false),
        ] {
            let conversion = Coercion {
                target: Type::Builtin(BuiltinType::Text),
                steps: vec![CoercionStep::Array { element }],
            };
            assert_eq!(preserving(&mut context, &conversion).expect("catalog"), expected);
        }
    }
}
