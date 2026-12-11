//! The units of measure of the numbers an expression reads and computes.

use alloc::{collections::BTreeSet, vec::Vec};
use core::fmt::Debug;

use sql_values::postgres::BuiltinType;
use sqlparser::ast::{
    BinaryOperator, CaseWhen, CeilFloorKind, DataType, DateTimeField, Expr, Function,
    FunctionArguments, InTarget, UnaryOperator, Value, ValueWithSpan,
};

use crate::{
    Builtin, CallResolution, Callee, Context, EvalDialect, Guarantees, MembershipElement,
    OperatorCoercions, ScalarType, Type,
    forward::{DEPTH_LIMIT, address},
    support, syntax,
};

/// The units of measure an inference computes with.
///
/// The inference calls [`product`](Self::product),
/// [`quotient`](Self::quotient), [`power`](Self::power) and
/// [`square_root`](Self::square_root) on units on a ratio scale alone.
pub trait UnitAlgebra: Sized + Clone + PartialEq + Debug {
    /// Why a product, a quotient or a power has no unit, naming the bound
    /// its exponents or its factor leave.
    type Error: Clone + PartialEq + Debug;

    /// The unit `1` of a dimensionless number.
    fn one() -> Self;

    /// The unit `text` spells, `None` when it spells none.
    fn parse(text: &str) -> Option<Self>;

    /// Whether zero means none of the quantity, so that values add.
    fn is_ratio_scale(&self) -> bool;

    /// The unit of the difference of two values of this unit, the unit
    /// itself on a ratio scale, the step of the scale on an affine one, such
    /// as `K` for `Cel` and `mK` for `mCel`, and `None` on any other scale.
    fn step(&self) -> Option<Self>;

    /// Whether a value of this unit converts to `other`.
    fn is_commensurable(&self, other: &Self) -> bool;

    /// The unit of a product of values of the two units.
    ///
    /// # Errors
    ///
    /// Returns the bound the product leaves.
    fn product(&self, other: &Self) -> Result<Self, Self::Error>;

    /// The unit of a quotient of a value of this unit by one of `other`.
    ///
    /// # Errors
    ///
    /// Returns the bound the quotient leaves.
    fn quotient(&self, other: &Self) -> Result<Self, Self::Error>;

    /// The unit raised to `exponent`.
    ///
    /// # Errors
    ///
    /// Returns the bound the power leaves.
    fn power(&self, exponent: i32) -> Result<Self, Self::Error>;

    /// The unit whose square is this unit, `None` when it has none.
    fn square_root(&self) -> Option<Self>;
}

/// A unit with the kind of quantity it names, when the caller names one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Measure<Unit, Kind> {
    /// The unit.
    pub unit: Unit,
    /// The named kind, which tells apart quantities of one unit.
    pub kind: Option<Kind>,
}

impl<Unit: PartialEq, Kind: PartialEq> Measure<Unit, Kind> {
    /// A unit naming no kind.
    #[must_use]
    pub const fn new(unit: Unit) -> Self {
        Self { unit, kind: None }
    }

    /// Whether two numbers of the measures may be compared or added, which
    /// needs equal units and differing kinds on neither side that names one.
    fn agrees(&self, other: &Self) -> bool {
        self.unit == other.unit
            && match (&self.kind, &other.kind) {
                (Some(kind), Some(other)) => kind == other,
                _ => true,
            }
    }
}

/// What the inference knows of the unit of a numeric node.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnitFact<Unit, Kind> {
    /// A known unit.
    Known(Measure<Unit, Kind>),
    /// A literal, alone or computed from literals alone, which takes the unit
    /// of the operand it is compared with or added to.
    Free,
    /// A number whose unit the inference cannot read, which refuses nothing.
    Unknown,
}

/// A node whose units refuse the expression.
#[derive(Debug, Clone, PartialEq)]
pub enum UnitRefusal<'expression, Unit: UnitAlgebra, Kind> {
    /// Two operands compared, added or joined into one value have different
    /// units or name different kinds.
    Mismatch {
        /// The node joining the operands.
        node: &'expression Expr,
        /// The measure of the operands before the one that differs.
        left: Measure<Unit, Kind>,
        /// The measure of the operand that differs.
        right: Measure<Unit, Kind>,
    },
    /// An operator that needs a ratio scale reads a unit on none, such as
    /// `+` on `Cel`.
    Scale {
        /// The operator or call.
        node: &'expression Expr,
        /// The measure of the operand.
        operand: Measure<Unit, Kind>,
    },
    /// A product, a quotient or a power leaves the bounds of a unit.
    Bound {
        /// The operator or call.
        node: &'expression Expr,
        /// The bound it leaves.
        error: Unit::Error,
    },
    /// A conversion between two units that measure different quantities,
    /// which raises on every row.
    Incommensurable {
        /// The conversion call.
        node: &'expression Expr,
        /// The unit converted from.
        from: Unit,
        /// The unit converted to.
        to: Unit,
    },
}

/// The units read over an expression.
#[derive(Debug)]
pub struct UnitInference<'expression, Unit: UnitAlgebra, Kind, Reference> {
    root: &'expression Expr,
    facts: Facts<Unit, Kind>,
    refusals: Vec<UnitRefusal<'expression, Unit, Kind>>,
    pairs: Vec<(Reference, Reference)>,
}

impl<'expression, Unit: UnitAlgebra, Kind, Reference>
    UnitInference<'expression, Unit, Kind, Reference>
{
    /// The expression read.
    #[must_use]
    pub const fn expression(&self) -> &'expression Expr {
        self.root
    }

    /// The fact of an occurrence of the expression, `None` for a node that
    /// is no number, such as a comparison, and for a foreign node.
    #[must_use]
    pub fn fact(&self, occurrence: &Expr) -> Option<&UnitFact<Unit, Kind>> {
        let address = address(occurrence);
        self.facts
            .binary_search_by_key(&address, |(address, _)| *address)
            .ok()
            .map(|index| &self.facts[index].1)
    }

    /// The nodes whose units refuse the expression, each mismatch reported at
    /// the node that joins the operands alone.
    #[must_use]
    pub fn refusals(&self) -> &[UnitRefusal<'expression, Unit, Kind>] {
        &self.refusals
    }

    /// Each pair of distinct references with units that an operator compares
    /// or adds, the lesser first, in order and once.
    #[must_use]
    pub fn pairs(&self) -> &[(Reference, Reference)] {
        &self.pairs
    }
}

/// A [`Context`] that gives the units of its references.
pub trait Units: Context {
    /// The units.
    type Unit: UnitAlgebra;
    /// The named kinds of quantity.
    type Kind: Clone + PartialEq + Debug;

    /// The measure of a number `reference` holds, `None` when it holds no
    /// number or no unit.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails.
    #[expect(clippy::type_complexity, reason = "a measure pairs the unit and kind identities")]
    fn unit(
        &mut self,
        reference: &Self::Reference,
    ) -> Result<Option<Measure<Self::Unit, Self::Kind>>, Self::Error>;

    /// Whether `call`, which may reach `callees`, converts its first argument
    /// from the unit its second argument spells to the unit its third spells.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails.
    fn converts_units(
        &mut self,
        call: &Function,
        callees: &[Callee<Self::Type>],
    ) -> Result<bool, Self::Error> {
        let _ = (call, callees);
        Ok(false)
    }
}

/// Reads the unit of every numeric node of `expression` through `context`,
/// with the nodes whose units refuse it and the pairs of references its
/// operators compare or add. Operators, calls and casts resolve as the
/// evaluation resolves them under the dialect, so an operator or a function
/// the context declares otherwise than as a built-in refuses nothing.
///
/// # Errors
///
/// Returns the context's error when a reference, a unit, an operator, a call
/// or the type of an operand fails to resolve.
#[expect(clippy::type_complexity, reason = "the inference keeps the context's identities")]
pub fn infer_units<'expression, D: EvalDialect, C: Units>(
    expression: &'expression Expr,
    dialect: &D,
    options: &D::Options,
    context: &mut C,
) -> Result<UnitInference<'expression, C::Unit, C::Kind, C::Reference>, C::Error> {
    let mut walk = Walk {
        dialect,
        options,
        context,
        facts: Vec::new(),
        refusals: Vec::new(),
        references: Vec::new(),
        pairs: BTreeSet::new(),
        depth: 0,
    };
    node(&mut walk, expression)?;
    let Walk { mut facts, refusals, pairs, .. } = walk;
    facts.sort_unstable_by_key(|(address, _)| *address);
    Ok(UnitInference { root: expression, facts, refusals, pairs: pairs.into_iter().collect() })
}

/// The facts of the occurrences, by address.
type Facts<Unit, Kind> = Vec<(usize, UnitFact<Unit, Kind>)>;

/// What a number is.
type Read<C> = UnitFact<<C as Units>::Unit, <C as Units>::Kind>;

/// What a node is, `None` when it is no number.
type Fact<C> = Option<Read<C>>;

/// The measure of a unit-bearing operand.
type Measured<C> = Measure<<C as Units>::Unit, <C as Units>::Kind>;

/// How a call resolves.
enum Resolution<Handle> {
    /// The functions it may reach.
    Callees(Vec<Callee<Handle>>),
    /// A type-name call converting its argument to the type.
    Conversion(Type<Handle>),
}

struct Walk<'expression, 'walk, D: EvalDialect, C: Units> {
    dialect: &'walk D,
    options: &'walk D::Options,
    context: &'walk mut C,
    facts: Facts<C::Unit, C::Kind>,
    refusals: Vec<UnitRefusal<'expression, C::Unit, C::Kind>>,
    /// The references with a unit, by the address of their occurrence.
    references: Vec<(usize, C::Reference)>,
    pairs: BTreeSet<(C::Reference, C::Reference)>,
    depth: u32,
}

/// Reads one node and records its fact.
#[cfg_attr(feature = "recursive-protection", recursive::recursive)]
fn node<'expression, D: EvalDialect, C: Units>(
    walk: &mut Walk<'expression, '_, D, C>,
    expression: &'expression Expr,
) -> Result<Fact<C>, C::Error> {
    if walk.depth >= DEPTH_LIMIT {
        return Ok(Some(UnitFact::Unknown));
    }
    walk.depth += 1;
    let fact = walk.read(expression)?;
    walk.depth -= 1;
    if let Some(fact) = &fact {
        walk.facts.push((address(expression), fact.clone()));
    }
    Ok(fact)
}

/// Whether `operator` compares its operands.
const fn is_comparison(operator: &BinaryOperator) -> bool {
    matches!(
        operator,
        BinaryOperator::Eq
            | BinaryOperator::NotEq
            | BinaryOperator::Lt
            | BinaryOperator::LtEq
            | BinaryOperator::Gt
            | BinaryOperator::GtEq
    )
}

/// Whether `ty` holds numbers.
fn is_numeric<C: Context>(ty: &Type<C::Type>, context: &C) -> bool {
    matches!(ty.scalar(context), ScalarType::Integer(_) | ScalarType::Numeric | ScalarType::Float)
}

/// The unit of a known operand, the unit `1` for a literal, `None` for an
/// operand whose unit is unknown.
fn measure_or_one<C: Units>(fact: Fact<C>) -> Option<Measured<C>> {
    match fact? {
        UnitFact::Known(measure) => Some(measure),
        UnitFact::Free => Some(Measure::new(C::Unit::one())),
        UnitFact::Unknown => None,
    }
}

/// The constant integer `expression` spells, possibly signed.
fn constant_integer(expression: &Expr) -> Option<i32> {
    let (text, negated) = syntax::signed_number(expression, false)?;
    let magnitude: i32 = text.parse().ok()?;
    if negated { magnitude.checked_neg() } else { Some(magnitude) }
}

/// The text of a quoted literal.
fn quoted_text(expression: &Expr) -> Option<&str> {
    match syntax::unnest(expression) {
        Expr::Value(ValueWithSpan { value: Value::SingleQuotedString(text), .. }) => Some(text),
        _ => None,
    }
}

impl<'expression, D: EvalDialect, C: Units> Walk<'expression, '_, D, C> {
    fn read(&mut self, expression: &'expression Expr) -> Result<Fact<C>, C::Error> {
        Ok(match expression {
            Expr::Nested(inner) | Expr::Collate { expr: inner, .. } => node(self, inner)?,
            Expr::Value(ValueWithSpan { value: Value::Number(..) | Value::Null, .. }) => {
                Some(UnitFact::Free)
            }
            Expr::Identifier(_)
            | Expr::CompoundIdentifier(_)
            | Expr::Value(ValueWithSpan { value: Value::Placeholder(_), .. }) => {
                self.reference(expression)?
            }
            Expr::Value(_) | Expr::Interval(_) => None,
            Expr::TypedString(typed) => {
                self.numeric(&typed.data_type).filter(|numeric| *numeric).map(|_| UnitFact::Free)
            }
            Expr::UnaryOp { op, expr } => self.unary(expression, *op, expr)?,
            Expr::BinaryOp { left, op, right } => self.binary(expression, left, op, right)?,
            Expr::IsDistinctFrom(left, right) | Expr::IsNotDistinctFrom(left, right) => {
                if let Some((left_fields, right_fields)) =
                    support::row_operands(self.dialect, self.options, left, right)
                {
                    let equals = BinaryOperator::Eq;
                    self.row(expression, [left, right], &left_fields, &right_fields, &equals)?;
                    return Ok(None);
                }
                let facts = [node(self, left)?, node(self, right)?];
                if self.compares(expression, &BinaryOperator::Eq)? {
                    self.agree(expression, facts);
                    self.pair(left, right);
                }
                None
            }
            Expr::Between { expr, low, high, .. } => self.between(expression, expr, low, high)?,
            Expr::In { expr, target: InTarget::List(list), .. } => {
                self.membership(expression, expr, list)?
            }
            Expr::Case { operand, conditions, else_result, .. } => {
                self.case(expression, operand.as_deref(), conditions, else_result.as_deref())?
            }
            Expr::Cast { expr, data_type, .. } => {
                let fact = node(self, expr)?;
                match self.numeric(data_type) {
                    Some(true) => fact.or(Some(UnitFact::Unknown)),
                    Some(false) => None,
                    None => Some(UnitFact::Unknown),
                }
            }
            Expr::Function(call) => self.call(expression, call)?,
            Expr::Extract { field, expr, .. } => {
                node(self, expr)?;
                let epoch = matches!(field, DateTimeField::Epoch)
                    || matches!(field, DateTimeField::Custom(name) if name.value.eq_ignore_ascii_case("epoch"));
                self.epoch(epoch, expr)?
            }
            Expr::Ceil { expr, field } | Expr::Floor { expr, field } => {
                let fact = node(self, expr)?;
                match field {
                    CeilFloorKind::DateTimeField(DateTimeField::NoDateTime)
                    | CeilFloorKind::Scale(_) => fact,
                    CeilFloorKind::DateTimeField(_) => Some(UnitFact::Unknown),
                }
            }
            Expr::IsNull { expr, .. }
            | Expr::IsNotNull { expr, .. }
            | Expr::IsTrue(expr)
            | Expr::IsNotTrue(expr)
            | Expr::IsFalse(expr)
            | Expr::IsNotFalse(expr)
            | Expr::IsUnknown(expr)
            | Expr::IsNotUnknown(expr)
            | Expr::In { expr, .. } => {
                node(self, expr)?;
                None
            }
            Expr::Like { expr, pattern, .. }
            | Expr::ILike { expr, pattern, .. }
            | Expr::SimilarTo { expr, pattern, .. }
            | Expr::AnyOp { left: expr, right: pattern, .. }
            | Expr::AllOp { left: expr, right: pattern, .. } => {
                node(self, expr)?;
                node(self, pattern)?;
                None
            }
            Expr::Tuple(elements) | Expr::Array(sqlparser::ast::Array { elem: elements, .. }) => {
                for element in elements {
                    node(self, element)?;
                }
                Some(UnitFact::Unknown)
            }
            _ => Some(UnitFact::Unknown),
        })
    }

    /// Whether `data_type` holds numbers, `None` when it resolves to no type.
    fn numeric(&self, data_type: &DataType) -> Option<bool> {
        let ty = self.context.data_type(data_type)?;
        Some(is_numeric(&ty, self.context))
    }

    fn reference(&mut self, expression: &'expression Expr) -> Result<Fact<C>, C::Error> {
        let Some(resolved) = self.context.reference(expression)? else {
            return Ok(Some(UnitFact::Unknown));
        };
        if let Some(measure) = self.context.unit(&resolved.reference)? {
            self.references.push((address(expression), resolved.reference));
            return Ok(Some(UnitFact::Known(measure)));
        }
        Ok(match resolved.evaluation.scalar(self.context) {
            ScalarType::Boolean
            | ScalarType::Text(_)
            | ScalarType::Date
            | ScalarType::Timestamp
            | ScalarType::Enum
            | ScalarType::Array => None,
            _ => Some(UnitFact::Unknown),
        })
    }

    /// The built-in operator `expression` applies, as the catalog resolves
    /// it, `None` for a catalog operator or an unresolved one.
    fn binary_operator(
        &mut self,
        expression: &Expr,
        written: &BinaryOperator,
    ) -> Result<Option<BinaryOperator>, C::Error> {
        if !self.context.has_catalog() {
            return Ok(Some(written.clone()));
        }
        match self.context.operator_coercions(expression)? {
            Some(resolution) => self.builtin_operator(&resolution),
            None => Ok(None),
        }
    }

    fn builtin_operator(
        &mut self,
        resolution: &OperatorCoercions<C::Operator, C::Cast, C::Type>,
    ) -> Result<Option<BinaryOperator>, C::Error> {
        Ok(self.context.operator(&resolution.operator)?.and_then(|description| description.builtin))
    }

    /// Whether `expression` compares its operands with a built-in comparison.
    fn compares(&mut self, expression: &Expr, written: &BinaryOperator) -> Result<bool, C::Error> {
        Ok(self.binary_operator(expression, written)?.as_ref().is_some_and(is_comparison))
    }

    fn compares_with(
        &mut self,
        resolution: &OperatorCoercions<C::Operator, C::Cast, C::Type>,
    ) -> Result<bool, C::Error> {
        Ok(self.builtin_operator(resolution)?.as_ref().is_some_and(is_comparison))
    }

    fn unary(
        &mut self,
        expression: &'expression Expr,
        written: UnaryOperator,
        inner: &'expression Expr,
    ) -> Result<Fact<C>, C::Error> {
        let fact = node(self, inner)?;
        if written == UnaryOperator::Not {
            return Ok(None);
        }
        let operator = if self.context.has_catalog() {
            match self.context.operator_coercions(expression)? {
                Some(resolution) => {
                    self.context
                        .operator(&resolution.operator)?
                        .and_then(|description| description.unary)
                }
                None => None,
            }
        } else {
            Some(written)
        };
        Ok(match operator {
            Some(UnaryOperator::Plus) => fact,
            Some(UnaryOperator::Minus) if syntax::signed_number(inner, false).is_some() => {
                Some(UnitFact::Free)
            }
            Some(UnaryOperator::Minus | UnaryOperator::PGAbs) => {
                Some(self.on_ratio_scale(expression, fact))
            }
            Some(UnaryOperator::PGSquareRoot) => Some(self.square_root(expression, fact)),
            _ => Some(UnitFact::Unknown),
        })
    }

    fn binary(
        &mut self,
        expression: &'expression Expr,
        left: &'expression Expr,
        written: &BinaryOperator,
        right: &'expression Expr,
    ) -> Result<Fact<C>, C::Error> {
        if let Some((left_fields, right_fields)) =
            support::row_equality_operands(self.dialect, self.options, left, written, right)
        {
            self.row(expression, [left, right], &left_fields, &right_fields, written)?;
            return Ok(None);
        }
        let left_fact = node(self, left)?;
        let right_fact = node(self, right)?;
        if matches!(written, BinaryOperator::And | BinaryOperator::Or) {
            return Ok(None);
        }
        let Some(operator) = self.binary_operator(expression, written)? else {
            return Ok(Some(UnitFact::Unknown));
        };
        Ok(match operator {
            BinaryOperator::Plus | BinaryOperator::Minus => {
                self.pair(left, right);
                let plus = operator == BinaryOperator::Plus;
                Some(self.additive(expression, plus, [left_fact, right_fact]))
            }
            BinaryOperator::Multiply | BinaryOperator::Divide => {
                let multiply = operator == BinaryOperator::Multiply;
                Some(self.multiplicative(expression, multiply, left_fact, right_fact))
            }
            BinaryOperator::PGExp => Some(self.power(expression, left_fact, right)),
            operator if is_comparison(&operator) => {
                self.agree(expression, [left_fact, right_fact]);
                self.pair(left, right);
                None
            }
            _ => Some(UnitFact::Unknown),
        })
    }

    /// A comparison of the rows `operands`, whose field pairs agree where
    /// the operator each pair compares by is a built-in comparison.
    fn row(
        &mut self,
        expression: &'expression Expr,
        operands: [&'expression Expr; 2],
        left: &[&'expression Expr],
        right: &[&'expression Expr],
        written: &BinaryOperator,
    ) -> Result<(), C::Error> {
        for operand in operands {
            node(self, operand)?;
        }
        if left.len() != right.len() {
            return Ok(());
        }
        let comparisons = if self.context.has_catalog() {
            match self.context.row_coercions(expression)? {
                Some(comparisons) if comparisons.len() == left.len() => Some(comparisons),
                _ => return Ok(()),
            }
        } else {
            None
        };
        for (position, (left, right)) in left.iter().zip(right).enumerate() {
            let compares = match comparisons.as_ref().map(|comparisons| &comparisons[position]) {
                None => is_comparison(written),
                Some(Some(comparison)) => self.compares_with(comparison)?,
                Some(None) => false,
            };
            if compares {
                let facts = [self.recorded(left), self.recorded(right)];
                self.agree(expression, facts);
                self.pair(left, right);
            }
        }
        Ok(())
    }

    /// The fact the walk recorded for `expression`.
    fn recorded(&self, expression: &Expr) -> Fact<C> {
        let address = address(expression);
        self.facts
            .iter()
            .rev()
            .find(|(occurrence, _)| *occurrence == address)
            .map(|(_, fact)| fact.clone())
    }

    /// The sum or the difference of two operands of one unit.
    fn additive(
        &mut self,
        expression: &'expression Expr,
        plus: bool,
        facts: [Fact<C>; 2],
    ) -> Read<C> {
        let measure = match self.agree(expression, facts) {
            UnitFact::Known(measure) => measure,
            other => return other,
        };
        if measure.unit.is_ratio_scale() {
            return UnitFact::Known(measure);
        }
        if !plus && let Some(step) = measure.unit.step() {
            return UnitFact::Known(Measure::new(step));
        }
        self.refuse_scale(expression, measure)
    }

    /// The product or the quotient of two operands on a ratio scale.
    fn multiplicative(
        &mut self,
        expression: &'expression Expr,
        multiply: bool,
        left: Fact<C>,
        right: Fact<C>,
    ) -> Read<C> {
        if matches!((&left, &right), (Some(UnitFact::Free), Some(UnitFact::Free))) {
            return UnitFact::Free;
        }
        let (Some(left), Some(right)) = (measure_or_one::<C>(left), measure_or_one::<C>(right))
        else {
            return UnitFact::Unknown;
        };
        if !left.unit.is_ratio_scale() {
            return self.refuse_scale(expression, left);
        }
        if !right.unit.is_ratio_scale() {
            return self.refuse_scale(expression, right);
        }
        let unit =
            if multiply { left.unit.product(&right.unit) } else { left.unit.quotient(&right.unit) };
        self.bounded(expression, unit)
    }

    /// `base` raised to the constant integer `exponent` spells.
    fn power(&mut self, expression: &'expression Expr, base: Fact<C>, exponent: &Expr) -> Read<C> {
        let measure = match base {
            Some(UnitFact::Known(measure)) => measure,
            Some(UnitFact::Free) => return UnitFact::Free,
            _ => return UnitFact::Unknown,
        };
        if !measure.unit.is_ratio_scale() {
            return self.refuse_scale(expression, measure);
        }
        let Some(exponent) = constant_integer(exponent) else {
            return UnitFact::Unknown;
        };
        let unit = measure.unit.power(exponent);
        self.bounded(expression, unit)
    }

    fn square_root(&mut self, expression: &'expression Expr, fact: Fact<C>) -> Read<C> {
        let measure = match fact {
            Some(UnitFact::Known(measure)) => measure,
            Some(UnitFact::Free) => return UnitFact::Free,
            _ => return UnitFact::Unknown,
        };
        if !measure.unit.is_ratio_scale() {
            return self.refuse_scale(expression, measure);
        }
        measure
            .unit
            .square_root()
            .map_or(UnitFact::Unknown, |unit| UnitFact::Known(Measure::new(unit)))
    }

    /// The operand of an operator that keeps its unit on a ratio scale alone.
    fn on_ratio_scale(&mut self, expression: &'expression Expr, fact: Fact<C>) -> Read<C> {
        match fact {
            Some(UnitFact::Known(measure)) if !measure.unit.is_ratio_scale() => {
                self.refuse_scale(expression, measure)
            }
            Some(fact @ (UnitFact::Known(_) | UnitFact::Free)) => fact,
            _ => UnitFact::Unknown,
        }
    }

    fn refuse_scale(&mut self, node: &'expression Expr, operand: Measured<C>) -> Read<C> {
        self.refusals.push(UnitRefusal::Scale { node, operand });
        UnitFact::Unknown
    }

    fn bounded(
        &mut self,
        node: &'expression Expr,
        unit: Result<C::Unit, <C::Unit as UnitAlgebra>::Error>,
    ) -> Read<C> {
        match unit {
            Ok(unit) => UnitFact::Known(Measure::new(unit)),
            Err(error) => {
                self.refusals.push(UnitRefusal::Bound { node, error });
                UnitFact::Unknown
            }
        }
    }

    /// The one measure `facts` share, refusing the first that differs. A
    /// literal takes the measure, and an unknown operand leaves the result
    /// unknown without hiding a difference between the others.
    fn agree(
        &mut self,
        node: &'expression Expr,
        facts: impl IntoIterator<Item = Fact<C>>,
    ) -> Read<C> {
        let mut agreed: Option<Measured<C>> = None;
        let mut unknown = false;
        for fact in facts {
            match fact {
                Some(UnitFact::Free) => {}
                Some(UnitFact::Known(measure)) => {
                    agreed = Some(match agreed.take() {
                        None => measure,
                        Some(mut known) if known.agrees(&measure) => {
                            known.kind = known.kind.or(measure.kind);
                            known
                        }
                        Some(left) => {
                            self.refusals.push(UnitRefusal::Mismatch {
                                node,
                                left,
                                right: measure,
                            });
                            return UnitFact::Unknown;
                        }
                    });
                }
                Some(UnitFact::Unknown) | None => unknown = true,
            }
        }
        match agreed {
            _ if unknown => UnitFact::Unknown,
            Some(measure) => UnitFact::Known(measure),
            None => UnitFact::Free,
        }
    }

    /// Records the pair of references with units that `left` and `right`
    /// are, when both are.
    fn pair(&mut self, left: &Expr, right: &Expr) {
        let reference = |expression: &Expr| {
            let address = address(syntax::unnest(expression));
            self.references
                .iter()
                .find(|(occurrence, _)| *occurrence == address)
                .map(|(_, reference)| reference)
        };
        let (Some(left), Some(right)) = (reference(left), reference(right)) else {
            return;
        };
        let pair = match left.cmp(right) {
            core::cmp::Ordering::Less => (left.clone(), right.clone()),
            core::cmp::Ordering::Greater => (right.clone(), left.clone()),
            core::cmp::Ordering::Equal => return,
        };
        self.pairs.insert(pair);
    }

    fn between(
        &mut self,
        expression: &'expression Expr,
        subject: &'expression Expr,
        low: &'expression Expr,
        high: &'expression Expr,
    ) -> Result<Fact<C>, C::Error> {
        let facts = [node(self, subject)?, node(self, low)?, node(self, high)?];
        let compares = if self.context.has_catalog() {
            match self.context.range_coercions(expression)? {
                Some(resolution) => {
                    self.compares_with(&resolution.low)? && self.compares_with(&resolution.high)?
                }
                None => false,
            }
        } else {
            true
        };
        if compares {
            self.agree(expression, facts);
            self.pair(subject, low);
            self.pair(subject, high);
        }
        Ok(None)
    }

    fn membership(
        &mut self,
        expression: &'expression Expr,
        subject: &'expression Expr,
        list: &'expression [Expr],
    ) -> Result<Fact<C>, C::Error> {
        let mut facts = Vec::with_capacity(list.len() + 1);
        facts.push(node(self, subject)?);
        for element in list {
            facts.push(node(self, element)?);
        }
        let compares = if self.context.has_catalog() {
            match self.context.membership_coercions(expression)? {
                Some(resolution) => {
                    let mut compares = true;
                    for element in &resolution.elements {
                        compares &= match (element, &resolution.array) {
                            (MembershipElement::Comparison(comparison), _) => {
                                self.compares_with(comparison)?
                            }
                            (MembershipElement::Array(_), Some(array)) => {
                                self.compares_with(&array.comparison)?
                            }
                            (MembershipElement::Array(_), None) => false,
                        };
                    }
                    compares
                }
                None => false,
            }
        } else {
            true
        };
        if compares {
            self.agree(expression, facts);
            for element in list {
                self.pair(subject, element);
            }
        }
        Ok(None)
    }

    fn case(
        &mut self,
        expression: &'expression Expr,
        operand: Option<&'expression Expr>,
        conditions: &'expression [CaseWhen],
        else_result: Option<&'expression Expr>,
    ) -> Result<Fact<C>, C::Error> {
        let operand_fact = match operand {
            Some(operand) => Some(node(self, operand)?),
            None => None,
        };
        let mut tested = Vec::with_capacity(conditions.len());
        let mut results = Vec::with_capacity(conditions.len() + 1);
        for when in conditions {
            tested.push(node(self, &when.condition)?);
            results.push(node(self, &when.result)?);
        }
        if let Some(else_result) = else_result {
            results.push(node(self, else_result)?);
        }
        if let (Some(operand), Some(operand_fact)) = (operand, operand_fact) {
            let mut compares = true;
            if self.context.has_catalog() {
                for position in 0..conditions.len() {
                    compares &= match self.context.case_comparison(expression, position)? {
                        Some(resolution) => self.compares_with(&resolution)?,
                        None => false,
                    };
                }
            }
            if compares {
                self.agree(expression, core::iter::once(operand_fact).chain(tested));
                for when in conditions {
                    self.pair(operand, &when.condition);
                }
            }
        }
        Ok(Some(self.agree(expression, results)))
    }

    /// `GREATEST`, `LEAST` and the `min` and `max` of several arguments,
    /// which compare every argument with every other.
    fn extremum(
        &mut self,
        expression: &'expression Expr,
        arguments: &[&'expression Expr],
        facts: impl IntoIterator<Item = Fact<C>>,
    ) -> Read<C> {
        for (position, left) in arguments.iter().enumerate() {
            for right in &arguments[position + 1..] {
                self.pair(left, right);
            }
        }
        self.agree(expression, facts)
    }

    fn call(
        &mut self,
        expression: &'expression Expr,
        call: &'expression Function,
    ) -> Result<Fact<C>, C::Error> {
        let arguments = match &call.args {
            FunctionArguments::List(list) => list.args.as_slice(),
            _ => &[],
        };
        let written: Vec<&'expression Expr> =
            arguments.iter().filter_map(syntax::argument_expression).collect();
        let complete = written.len() == arguments.len();
        let mut facts = Vec::with_capacity(written.len());
        for argument in &written {
            facts.push(node(self, argument)?);
        }
        match support::simple_name(&call.name).as_deref() {
            Some("coalesce") if complete => return Ok(Some(self.agree(expression, facts))),
            Some("greatest" | "least") if complete => {
                return Ok(Some(self.extremum(expression, &written, facts)));
            }
            Some("nullif") => {
                if let [left, right] = written.as_slice()
                    && complete
                    && self.compares(expression, &BinaryOperator::Eq)?
                {
                    self.pair(left, right);
                    return Ok(Some(self.agree(expression, facts)));
                }
                return Ok(Some(UnitFact::Unknown));
            }
            _ => {}
        }
        let callees = match self.resolve(expression, call)? {
            Resolution::Callees(callees) => callees,
            Resolution::Conversion(ty) => {
                let numeric = is_numeric(&ty, self.context);
                let mut facts = facts.into_iter();
                return Ok(match (facts.next(), facts.next()) {
                    (Some(fact), None) if complete && numeric => fact.or(Some(UnitFact::Unknown)),
                    (Some(_), None) if complete => None,
                    _ => Some(UnitFact::Unknown),
                });
            }
        };
        if complete && self.context.converts_units(call, &callees)? {
            return Ok(Some(self.convert(expression, &written, facts)));
        }
        let Some(builtin) = callees
            .first()
            .and_then(|callee| callee.builtin)
            .filter(|builtin| callees.iter().all(|callee| callee.builtin == Some(*builtin)))
        else {
            return Ok(Some(UnitFact::Unknown));
        };
        if builtin == Builtin::Count {
            return Ok(Some(UnitFact::Known(Measure::new(C::Unit::one()))));
        }
        if !complete {
            return Ok(Some(UnitFact::Unknown));
        }
        let mut facts = facts.into_iter();
        let first = facts.next().flatten();
        Ok(match (builtin, written.as_slice()) {
            (
                Builtin::Round | Builtin::Trunc | Builtin::Ceil | Builtin::Floor | Builtin::Avg,
                [_, ..],
            )
            | (Builtin::Min | Builtin::Max, [_]) => first,
            (Builtin::Min | Builtin::Max, [_, _, ..]) => {
                Some(self.extremum(expression, &written, core::iter::once(first).chain(facts)))
            }
            (Builtin::Abs | Builtin::Sum, [_]) => Some(self.on_ratio_scale(expression, first)),
            (Builtin::Sqrt, [_]) => Some(self.square_root(expression, first)),
            (Builtin::Power, [_, exponent]) => Some(self.power(expression, first, exponent)),
            (Builtin::Length, [_]) => Some(UnitFact::Known(Measure::new(C::Unit::one()))),
            (Builtin::Extract, [field, argument]) => {
                let epoch =
                    quoted_text(field).is_some_and(|field| field.eq_ignore_ascii_case("epoch"));
                self.epoch(epoch, argument)?
            }
            _ => Some(UnitFact::Unknown),
        })
    }

    /// The functions or the conversion a call reaches, as the catalog
    /// resolves it when the context has one.
    fn resolve(
        &mut self,
        expression: &Expr,
        call: &Function,
    ) -> Result<Resolution<C::Type>, C::Error> {
        if !self.context.has_catalog() {
            return Ok(Resolution::Callees(self.context.callees(call)?));
        }
        Ok(match self.context.call_resolution(expression)? {
            Some(CallResolution::Function(resolution)) => {
                Resolution::Callees(
                    self.context.function(&resolution.function)?.into_iter().collect(),
                )
            }
            Some(CallResolution::Coercion(coercion)) => Resolution::Conversion(coercion.target),
            None => Resolution::Callees(Vec::new()),
        })
    }

    /// A conversion of its first argument between the units its constant
    /// second and third arguments spell, in the unit of the third.
    fn convert(
        &mut self,
        expression: &'expression Expr,
        written: &[&Expr],
        facts: Vec<Fact<C>>,
    ) -> Read<C> {
        let ([_, from, to], Some(value)) = (written, facts.into_iter().next()) else {
            return UnitFact::Unknown;
        };
        let (Some(from), Some(to)) =
            (quoted_text(from).and_then(C::Unit::parse), quoted_text(to).and_then(C::Unit::parse))
        else {
            return UnitFact::Unknown;
        };
        let commensurable = from.is_commensurable(&to);
        match value {
            Some(UnitFact::Known(left)) if left.unit != from => {
                if !commensurable {
                    let from = from.clone();
                    self.refusals.push(UnitRefusal::Incommensurable { node: expression, from, to });
                }
                let right = Measure::new(from);
                self.refusals.push(UnitRefusal::Mismatch { node: expression, left, right });
                UnitFact::Unknown
            }
            value => {
                if !commensurable {
                    let to = to.clone();
                    self.refusals.push(UnitRefusal::Incommensurable { node: expression, from, to });
                }
                let kind = match value {
                    Some(UnitFact::Known(measure)) => measure.kind,
                    _ => None,
                };
                UnitFact::Known(Measure { unit: to, kind })
            }
        }
    }

    /// The unit of the epoch of `argument`, seconds for an interval.
    fn epoch(&mut self, epoch: bool, argument: &Expr) -> Result<Fact<C>, C::Error> {
        if !epoch {
            return Ok(Some(UnitFact::Unknown));
        }
        let evaluation = crate::evaluate(
            argument,
            self.dialect,
            self.options,
            self.context,
            &Guarantees::new(),
        )?;
        let interval = evaluation.ty().is_some_and(|ty| {
            matches!(ty.base(self.context).builtin(), Some(BuiltinType::Interval(_)))
        });
        Ok(Some(match C::Unit::parse("s") {
            Some(seconds) if interval => UnitFact::Known(Measure::new(seconds)),
            _ => UnitFact::Unknown,
        }))
    }
}
