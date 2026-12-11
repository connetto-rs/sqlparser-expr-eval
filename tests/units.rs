#![cfg(test)]
//! Unit inference over expressions, read through a context giving the unit of
//! each reference and a small unit algebra.

use sqlparser::{
    ast::{BinaryOperator, Expr, Function, InTarget, UnaryOperator, Value, ValueWithSpan},
    dialect::{Dialect, PostgreSqlDialect, SQLiteDialect},
    parser::{Parser, ParserError},
};
use sqlparser_expr_eval::{
    ArrayCoercions, Builtin, CallCoercions, CallResolution, Callee, Coercion, Context, EvalDialect,
    Measure, MembershipCoercions, MembershipElement, OperatorCoercions, OperatorDescription,
    PostgreSqlOptions, RangeCoercions, Resolved, Type, UnitAlgebra, UnitFact, UnitRefusal, Units,
    infer_units,
    sql_values::postgres::{BuiltinType, IntervalTypmod},
};

mod common;
use common::{Ctx, builtin_callee, column};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Scale {
    Ratio,
    Affine,
    Logarithm,
}

/// A rational factor of the metre, the second, the gram and the kelvin.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Unit {
    numerator: i128,
    denominator: i128,
    exponents: [i8; 4],
    scale: Scale,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Bound {
    Exponent,
    Factor,
}

const METRE: [i8; 4] = [1, 0, 0, 0];
const SECOND: [i8; 4] = [0, 1, 0, 0];
const GRAM: [i8; 4] = [0, 0, 1, 0];
const KELVIN: [i8; 4] = [0, 0, 0, 1];

const ATOMS: &[(&str, i128, i128, [i8; 4], Scale)] = &[
    ("m", 1, 1, METRE, Scale::Ratio),
    ("km", 1000, 1, METRE, Scale::Ratio),
    ("s", 1, 1, SECOND, Scale::Ratio),
    ("min", 60, 1, SECOND, Scale::Ratio),
    ("h", 3600, 1, SECOND, Scale::Ratio),
    ("g", 1, 1, GRAM, Scale::Ratio),
    ("mg", 1, 1000, GRAM, Scale::Ratio),
    ("kg", 1000, 1, GRAM, Scale::Ratio),
    ("K", 1, 1, KELVIN, Scale::Ratio),
    ("mK", 1, 1000, KELVIN, Scale::Ratio),
    ("Cel", 1, 1, KELVIN, Scale::Affine),
    ("mCel", 1, 1000, KELVIN, Scale::Affine),
    ("[degF]", 5, 9, KELVIN, Scale::Affine),
    ("[pH]", 1, 1, [0; 4], Scale::Logarithm),
];

/// The largest numerator or denominator of a factor, exclusive.
const FACTOR_LIMIT: i128 = 1 << 100;

fn greatest_common_divisor(mut left: i128, mut right: i128) -> i128 {
    while right != 0 {
        (left, right) = (right, left % right);
    }
    left.abs()
}

impl Unit {
    fn new(
        numerator: i128,
        denominator: i128,
        exponents: [i8; 4],
        scale: Scale,
    ) -> Result<Self, Bound> {
        let divisor = greatest_common_divisor(numerator, denominator);
        let (numerator, denominator) = (numerator / divisor, denominator / divisor);
        if numerator >= FACTOR_LIMIT || denominator >= FACTOR_LIMIT {
            return Err(Bound::Factor);
        }
        if exponents.contains(&i8::MIN) {
            return Err(Bound::Exponent);
        }
        Ok(Self { numerator, denominator, exponents, scale })
    }

    fn term(text: &str) -> Option<Self> {
        if let Ok(number) = text.parse::<i128>() {
            return Self::new(number, 1, [0; 4], Scale::Ratio).ok();
        }
        let split = text.find(|character: char| character == '-' || character.is_ascii_digit());
        let (symbol, exponent) = text.split_at(split.unwrap_or(text.len()));
        let exponent = if exponent.is_empty() { 1 } else { exponent.parse().ok()? };
        let &(_, numerator, denominator, exponents, _) =
            ATOMS.iter().find(|atom| atom.0 == symbol && atom.4 == Scale::Ratio)?;
        Self::new(numerator, denominator, exponents, Scale::Ratio).ok()?.power(exponent).ok()
    }
}

impl UnitAlgebra for Unit {
    type Error = Bound;

    fn one() -> Self {
        Self { numerator: 1, denominator: 1, exponents: [0; 4], scale: Scale::Ratio }
    }

    fn parse(text: &str) -> Option<Self> {
        if let Some(&(_, numerator, denominator, exponents, scale)) =
            ATOMS.iter().find(|atom| atom.0 == text)
        {
            return Self::new(numerator, denominator, exponents, scale).ok();
        }
        let mut segments = text.split('/');
        let product = |segment: &str| {
            segment
                .split('.')
                .try_fold(Self::one(), |unit, term| unit.product(&Self::term(term)?).ok())
        };
        let mut unit = product(segments.next()?)?;
        for segment in segments {
            unit = unit.quotient(&product(segment)?).ok()?;
        }
        Some(unit)
    }

    fn is_ratio_scale(&self) -> bool {
        self.scale == Scale::Ratio
    }

    fn step(&self) -> Option<Self> {
        match self.scale {
            Scale::Ratio | Scale::Affine => Some(Self { scale: Scale::Ratio, ..self.clone() }),
            Scale::Logarithm => None,
        }
    }

    fn is_commensurable(&self, other: &Self) -> bool {
        self.exponents == other.exponents
    }

    fn product(&self, other: &Self) -> Result<Self, Bound> {
        let mut exponents = self.exponents;
        for (exponent, other) in exponents.iter_mut().zip(other.exponents) {
            *exponent = exponent.checked_add(other).ok_or(Bound::Exponent)?;
        }
        let numerator = self.numerator.checked_mul(other.numerator).ok_or(Bound::Factor)?;
        let denominator = self.denominator.checked_mul(other.denominator).ok_or(Bound::Factor)?;
        Self::new(numerator, denominator, exponents, Scale::Ratio)
    }

    fn quotient(&self, other: &Self) -> Result<Self, Bound> {
        self.product(&other.power(-1)?)
    }

    fn power(&self, exponent: i32) -> Result<Self, Bound> {
        let small = i8::try_from(exponent).map_err(|_| Bound::Exponent)?;
        let mut exponents = self.exponents;
        for power in &mut exponents {
            *power = power.checked_mul(small).ok_or(Bound::Exponent)?;
        }
        let magnitude = exponent.unsigned_abs();
        let (numerator, denominator) = if exponent < 0 {
            (self.denominator, self.numerator)
        } else {
            (self.numerator, self.denominator)
        };
        let numerator = numerator.checked_pow(magnitude).ok_or(Bound::Factor)?;
        let denominator = denominator.checked_pow(magnitude).ok_or(Bound::Factor)?;
        Self::new(numerator, denominator, exponents, Scale::Ratio)
    }

    fn square_root(&self) -> Option<Self> {
        let root = |value: i128| {
            let root = value.isqrt();
            (root * root == value).then_some(root)
        };
        let mut exponents = self.exponents;
        for exponent in &mut exponents {
            if *exponent % 2 != 0 {
                return None;
            }
            *exponent /= 2;
        }
        Self::new(root(self.numerator)?, root(self.denominator)?, exponents, Scale::Ratio).ok()
    }
}

/// The measure `spec` writes as a unit, followed by `@` and a kind when it
/// names one.
fn measure(spec: &str) -> Measure<Unit, String> {
    let (unit, kind) = match spec.split_once('@') {
        Some((unit, kind)) => (unit, Some(kind.to_string())),
        None => (spec, None),
    };
    let unit = Unit::parse(unit).unwrap_or_else(|| panic!("{unit} is a unit"));
    Measure { unit, kind }
}

const NUMERIC: BuiltinType = BuiltinType::Numeric(None);

/// The columns, each with its type and the measure it holds.
const COLUMNS: &[(&str, BuiltinType, Option<&str>)] = &[
    ("wet_mass", NUMERIC, Some("g")),
    ("dry_mass", NUMERIC, Some("g")),
    ("tissue_mass", NUMERIC, Some("mg")),
    ("buffer_mass", NUMERIC, Some("g")),
    ("mass", NUMERIC, Some("g")),
    ("tare", NUMERIC, Some("g")),
    ("duration", NUMERIC, Some("h")),
    ("freezer_temperature", NUMERIC, Some("Cel")),
    ("reading", NUMERIC, Some("Cel")),
    ("body_temperature", NUMERIC, Some("Cel@body")),
    ("ambient", NUMERIC, Some("Cel@ambient")),
    ("milli", NUMERIC, Some("mCel")),
    ("fahrenheit", NUMERIC, Some("[degF]")),
    ("ph", NUMERIC, Some("[pH]")),
    ("distance", NUMERIC, Some("km")),
    ("limit", NUMERIC, Some("1000.m")),
    ("length_m", NUMERIC, Some("m")),
    ("area", NUMERIC, Some("m2")),
    ("dose", NUMERIC, Some("mg/kg")),
    ("body_mass", NUMERIC, Some("kg")),
    ("rotation", NUMERIC, Some("1/min@rpm")),
    ("frequency", NUMERIC, Some("1/min@frequency")),
    ("count_col", BuiltinType::Integer, None),
    ("label", BuiltinType::Text, None),
    ("elapsed", BuiltinType::Interval(IntervalTypmod::UNMODIFIED), None),
];

/// A scope of [`COLUMNS`] with the functions a rule may call.
struct Lab {
    columns: Ctx,
    functions: Vec<(&'static str, Callee<String>)>,
    units: Vec<(String, Measure<Unit, String>)>,
    /// Whether operators, ranges, lists, `CASE` arms and calls resolve
    /// through the catalog this context models.
    catalog: bool,
}

impl Lab {
    fn new(catalog: bool) -> Self {
        let numeric = || Type::Builtin(NUMERIC);
        let mut functions: Vec<(&'static str, Callee<String>)> = [
            ("round", Builtin::Round),
            ("trunc", Builtin::Trunc),
            ("abs", Builtin::Abs),
            ("sum", Builtin::Sum),
            ("avg", Builtin::Avg),
            ("min", Builtin::Min),
            ("max", Builtin::Max),
            ("power", Builtin::Power),
            ("sqrt", Builtin::Sqrt),
            ("count", Builtin::Count),
            ("length", Builtin::Length),
            ("date_part", Builtin::Extract),
        ]
        .into_iter()
        .map(|(name, builtin)| (name, builtin_callee(builtin, numeric())))
        .collect();
        let mut opaque = builtin_callee(Builtin::Abs, numeric());
        opaque.builtin = None;
        functions.push(("ucum_convert", opaque.clone()));
        functions.push(("mystery", opaque));
        let mut columns = Ctx::with_columns(
            COLUMNS
                .iter()
                .map(|(name, ty, _)| ((*name).to_string(), column(Type::Builtin(*ty), true)))
                .collect(),
        );
        for (name, callee) in &functions {
            columns = columns.with_callee(name, callee.clone());
        }
        let units = COLUMNS
            .iter()
            .filter_map(|(name, _, spec)| Some(((*name).to_string(), measure((*spec)?))))
            .collect();
        Self { columns, functions, units, catalog }
    }
}

/// The catalog resolution of the operator `name`.
fn comparison(name: &str) -> OperatorCoercions<String, core::convert::Infallible, String> {
    OperatorCoercions { operator: name.to_string(), left: None, right: None }
}

fn is_literal(expression: &Expr) -> bool {
    matches!(expression, Expr::Value(ValueWithSpan { value: Value::Number(..), .. }))
}

impl Context for Lab {
    type Reference = String;
    type Type = String;
    type Operator = String;
    type Function = String;
    type Cast = core::convert::Infallible;
    type OperatorFamily = core::convert::Infallible;
    type Error = ParserError;

    fn has_catalog(&self) -> bool {
        self.catalog
    }

    fn operator(
        &mut self,
        handle: &String,
    ) -> Result<
        Option<OperatorDescription<String, String, core::convert::Infallible, String>>,
        ParserError,
    > {
        let (builtin, unary) = match handle.as_str() {
            "<" => (Some(BinaryOperator::Lt), None),
            "=" => (Some(BinaryOperator::Eq), None),
            "-" => (Some(BinaryOperator::Minus), None),
            "negate" => (None, Some(UnaryOperator::Minus)),
            _ => (None, None),
        };
        Ok(Some(OperatorDescription {
            builtin,
            unary,
            function: None,
            returns: Type::Builtin(NUMERIC),
            negator: None,
            families: Vec::new(),
        }))
    }

    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<OperatorCoercions<String, core::convert::Infallible, String>>, ParserError>
    {
        Ok(match expression {
            Expr::BinaryOp { op: BinaryOperator::Modulo, .. }
            | Expr::UnaryOp { op: UnaryOperator::Plus, .. } => None,
            Expr::BinaryOp { op, .. } => Some(comparison(&op.to_string())),
            Expr::UnaryOp { .. } => Some(comparison("negate")),
            _ => None,
        })
    }

    fn range_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<RangeCoercions<String, core::convert::Infallible, String>>, ParserError>
    {
        Ok(match expression {
            Expr::Between { negated: false, .. } => {
                Some(RangeCoercions { low: comparison("<"), high: comparison("<") })
            }
            _ => None,
        })
    }

    /// A list of two literals or more shares one array comparison.
    fn membership_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<MembershipCoercions<String, core::convert::Infallible, String>>, ParserError>
    {
        let Expr::In { target: InTarget::List(list), negated: false, .. } = expression else {
            return Ok(None);
        };
        let shared = list.iter().filter(|element| is_literal(element)).count() > 1;
        Ok(Some(MembershipCoercions {
            array: shared.then(|| ArrayCoercions { comparison: comparison("<"), array: None }),
            elements: list
                .iter()
                .map(|element| {
                    if is_literal(element) {
                        MembershipElement::Array(None)
                    } else {
                        MembershipElement::Comparison(comparison("="))
                    }
                })
                .collect(),
        }))
    }

    /// Each field compares by the written operator, `=` under
    /// `IS [NOT] DISTINCT FROM`, and a parenthesised field resolves none.
    fn row_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<
        Option<Vec<Option<OperatorCoercions<String, core::convert::Infallible, String>>>>,
        ParserError,
    > {
        let (operator, left) = match expression {
            Expr::BinaryOp { left, op, .. } => (op.to_string(), left),
            Expr::IsDistinctFrom(left, _) | Expr::IsNotDistinctFrom(left, _) => {
                ("=".to_string(), left)
            }
            _ => return Ok(None),
        };
        let Expr::Tuple(fields) = left.as_ref() else {
            return Ok(None);
        };
        Ok(Some(
            fields
                .iter()
                .map(|field| (!matches!(field, Expr::Nested(_))).then(|| comparison(&operator)))
                .collect(),
        ))
    }

    /// A literal arm resolves no comparison.
    fn case_comparison(
        &mut self,
        expression: &Expr,
        position: usize,
    ) -> Result<Option<OperatorCoercions<String, core::convert::Infallible, String>>, ParserError>
    {
        let Expr::Case { conditions, .. } = expression else {
            return Ok(None);
        };
        Ok((!is_literal(&conditions[position].condition)).then(|| comparison("=")))
    }

    /// `float8` and `text` name conversions, and the other names the
    /// functions of the lab.
    fn call_resolution(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<CallResolution<String, core::convert::Infallible, String>>, ParserError>
    {
        let Expr::Function(call) = expression else {
            return Ok(None);
        };
        let name = call.name.to_string();
        let conversion = |builtin| {
            Some(CallResolution::Coercion(Coercion {
                target: Type::Builtin(builtin),
                steps: Vec::new(),
            }))
        };
        Ok(match name.as_str() {
            "float8" => conversion(BuiltinType::DoublePrecision),
            "text" => conversion(BuiltinType::Text),
            _ => {
                self.functions.iter().any(|(function, _)| *function == name).then(|| {
                    CallResolution::Function(CallCoercions {
                        function: name,
                        arguments: Vec::new(),
                        parameters: None,
                    })
                })
            }
        })
    }

    fn function(&mut self, handle: &String) -> Result<Option<Callee<String>>, ParserError> {
        Ok(self
            .functions
            .iter()
            .find(|(function, _)| function == handle)
            .map(|(_, callee)| callee.clone()))
    }

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, String>>, ParserError> {
        self.columns.reference(expression)
    }

    fn callees(&mut self, call: &Function) -> Result<Vec<Callee<String>>, ParserError> {
        self.columns.callees(call)
    }
}

impl Units for Lab {
    type Unit = Unit;
    type Kind = String;

    fn unit(&mut self, reference: &String) -> Result<Option<Measure<Unit, String>>, ParserError> {
        Ok(self
            .units
            .iter()
            .find(|(name, _)| name == reference)
            .map(|(_, measure)| measure.clone()))
    }

    fn converts_units(
        &mut self,
        call: &Function,
        _callees: &[Callee<String>],
    ) -> Result<bool, ParserError> {
        Ok(call.name.to_string() == "ucum_convert")
    }
}

/// What a row expects the root to be.
#[derive(Clone, Copy)]
enum Root {
    /// No number, such as a comparison.
    Nothing,
    Free,
    Unknown,
    /// A measure as [`measure`] reads it.
    Measure(&'static str),
}

/// A refusal a row expects, its node written as SQL.
#[derive(Clone, Copy)]
enum Refused {
    Mismatch(&'static str, &'static str, &'static str),
    Scale(&'static str, &'static str),
    Bound(&'static str, Bound),
    Incommensurable(&'static str, &'static str, &'static str),
}

struct Row {
    sql: &'static str,
    root: Root,
    refusals: &'static [Refused],
    pairs: &'static [(&'static str, &'static str)],
    postgres_only: bool,
}

const fn row(sql: &'static str, root: Root) -> Row {
    Row { sql, root, refusals: &[], pairs: &[], postgres_only: false }
}

impl Row {
    const fn refuses(mut self, refusals: &'static [Refused]) -> Self {
        self.refusals = refusals;
        self
    }

    const fn pairs(mut self, pairs: &'static [(&'static str, &'static str)]) -> Self {
        self.pairs = pairs;
        self
    }

    const fn postgres_only(mut self) -> Self {
        self.postgres_only = true;
        self
    }
}

use Refused::{Incommensurable, Mismatch};
use Root::{Free, Measure as Is, Nothing, Unknown};

const ROWS: &[Row] = &[
    row("(wet_mass - dry_mass) / wet_mass", Is("1")).pairs(&[("dry_mass", "wet_mass")]),
    row("(wet_mass - dry_mass) / wet_mass > 0.15", Nothing).pairs(&[("dry_mass", "wet_mass")]),
    row("tissue_mass < buffer_mass", Nothing)
        .refuses(&[Mismatch("tissue_mass < buffer_mass", "mg", "g")])
        .pairs(&[("buffer_mass", "tissue_mass")]),
    row("duration > 6", Nothing),
    row("duration > 60 * 60", Nothing),
    row("60 * 60", Free),
    row("1 / 3", Free),
    row("freezer_temperature < -70", Nothing),
    row("-70", Free),
    row("-(1 + 2)", Free),
    row("-reading", Unknown).refuses(&[Refused::Scale("-reading", "Cel")]),
    row("-mass", Is("g")),
    row("+mass", Is("g")),
    row("mass > 2 * tare", Nothing),
    row("2 * tare", Is("g")),
    row("mass / tare > 0.5", Nothing),
    row("mass * tissue_mass", Is("g.mg")),
    row("distance < limit", Nothing).pairs(&[("distance", "limit")]),
    row("distance + limit", Is("km")).pairs(&[("distance", "limit")]),
    row("mass + tissue_mass", Unknown)
        .refuses(&[Mismatch("mass + tissue_mass", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("(mass + tissue_mass) * 2 > area", Nothing)
        .refuses(&[Mismatch("mass + tissue_mass", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("mass + tare > tissue_mass", Nothing)
        .refuses(&[Mismatch("mass + tare > tissue_mass", "g", "mg")])
        .pairs(&[("mass", "tare")]),
    row("mass > 5 AND NOT (tissue_mass = buffer_mass)", Nothing)
        .refuses(&[Mismatch("tissue_mass = buffer_mass", "mg", "g")])
        .pairs(&[("buffer_mass", "tissue_mass")]),
    row("reading - freezer_temperature", Is("K")).pairs(&[("freezer_temperature", "reading")]),
    row("milli - milli", Is("mK")),
    row("fahrenheit - fahrenheit", Is("5.K/9")),
    row("reading - 5", Is("K")),
    row("reading + reading", Unknown).refuses(&[Refused::Scale("reading + reading", "Cel")]),
    row("reading + 5", Unknown).refuses(&[Refused::Scale("reading + 5", "Cel")]),
    row("ph - ph", Unknown).refuses(&[Refused::Scale("ph - ph", "[pH]")]),
    row("reading * 2", Unknown).refuses(&[Refused::Scale("reading * 2", "Cel")]),
    row("mass / ph", Unknown).refuses(&[Refused::Scale("mass / ph", "[pH]")]),
    row("reading = freezer_temperature", Nothing).pairs(&[("freezer_temperature", "reading")]),
    row("ph < 7", Nothing),
    row("body_temperature < ambient", Nothing)
        .refuses(&[Mismatch("body_temperature < ambient", "Cel@body", "Cel@ambient")])
        .pairs(&[("ambient", "body_temperature")]),
    row("body_temperature < reading", Nothing).pairs(&[("body_temperature", "reading")]),
    row("reading - body_temperature", Is("K")).pairs(&[("body_temperature", "reading")]),
    row("rotation > frequency", Nothing)
        .refuses(&[Mismatch("rotation > frequency", "1/min@rpm", "1/min@frequency")])
        .pairs(&[("frequency", "rotation")]),
    row("rotation * 2", Is("1/min")),
    row("rotation + 5", Is("1/min@rpm")),
    row("CASE WHEN duration > 1 THEN mass ELSE 0 END", Is("g")),
    row("CASE WHEN duration > 1 THEN mass ELSE tissue_mass END", Unknown).refuses(&[Mismatch(
        "CASE WHEN duration > 1 THEN mass ELSE tissue_mass END",
        "g",
        "mg",
    )]),
    row("CASE mass WHEN tare THEN 1 WHEN tissue_mass THEN 2 END", Free)
        .refuses(&[Mismatch("CASE mass WHEN tare THEN 1 WHEN tissue_mass THEN 2 END", "g", "mg")])
        .pairs(&[("mass", "tare"), ("mass", "tissue_mass")]),
    row("COALESCE(mass, 0)", Is("g")),
    row("COALESCE(mass, tissue_mass)", Unknown).refuses(&[Mismatch(
        "COALESCE(mass, tissue_mass)",
        "g",
        "mg",
    )]),
    row("NULLIF(mass, tare)", Is("g")).pairs(&[("mass", "tare")]),
    row("GREATEST(mass, tare, wet_mass)", Is("g")).pairs(&[
        ("mass", "tare"),
        ("mass", "wet_mass"),
        ("tare", "wet_mass"),
    ]),
    row("LEAST(mass, tissue_mass)", Unknown)
        .refuses(&[Mismatch("LEAST(mass, tissue_mass)", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("mass BETWEEN tare AND tissue_mass", Nothing)
        .refuses(&[Mismatch("mass BETWEEN tare AND tissue_mass", "g", "mg")])
        .pairs(&[("mass", "tare"), ("mass", "tissue_mass")]),
    row("mass IN (tare, 5)", Nothing).pairs(&[("mass", "tare")]),
    row("mass NOT IN (tissue_mass)", Nothing)
        .refuses(&[Mismatch("mass NOT IN (tissue_mass)", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("mass IS DISTINCT FROM tissue_mass", Nothing)
        .refuses(&[Mismatch("mass IS DISTINCT FROM tissue_mass", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("(mass, duration) = (tissue_mass, 6)", Nothing)
        .refuses(&[Mismatch("(mass, duration) = (tissue_mass, 6)", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("(mass, tare) IS NOT DISTINCT FROM (tissue_mass, mass)", Nothing)
        .refuses(&[Mismatch("(mass, tare) IS NOT DISTINCT FROM (tissue_mass, mass)", "g", "mg")])
        .pairs(&[("mass", "tare"), ("mass", "tissue_mass")]),
    row("ROW(mass) <> ROW(tissue_mass)", Nothing)
        .refuses(&[Mismatch("ROW(mass) <> ROW(tissue_mass)", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")])
        .postgres_only(),
    row("round(reading)", Is("Cel")),
    row("round(mass, 2)", Is("g")),
    row("trunc(mass)", Is("g")),
    row("floor(reading)", Is("Cel")),
    row("ceil(mass)", Is("g")),
    row("min(reading)", Is("Cel")),
    row("max(mass)", Is("g")),
    row("avg(reading)", Is("Cel")),
    row("avg(rotation)", Is("1/min@rpm")),
    row("abs(mass)", Is("g")),
    row("sum(mass)", Is("g")),
    row("abs(reading)", Unknown).refuses(&[Refused::Scale("abs(reading)", "Cel")]),
    row("sum(reading)", Unknown).refuses(&[Refused::Scale("sum(reading)", "Cel")]),
    row("max(mass, tissue_mass)", Unknown)
        .refuses(&[Mismatch("max(mass, tissue_mass)", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("power(length_m, 2)", Is("m2")),
    row("power(length_m, -1)", Is("m-1")),
    row("power(length_m, count_col)", Unknown),
    row("power(length_m, 2.5)", Unknown),
    row("power(reading, 2)", Unknown).refuses(&[Refused::Scale("power(reading, 2)", "Cel")]),
    row("power(length_m, 200)", Unknown)
        .refuses(&[Refused::Bound("power(length_m, 200)", Bound::Exponent)]),
    row("power(distance, 20)", Unknown)
        .refuses(&[Refused::Bound("power(distance, 20)", Bound::Factor)]),
    row("sqrt(area)", Is("m")),
    row("sqrt(length_m)", Unknown),
    row("sqrt(ph)", Unknown).refuses(&[Refused::Scale("sqrt(ph)", "[pH]")]),
    row("length_m * length_m", Is("m2")),
    row("area = power(length_m, 2)", Nothing),
    row("area > length_m * length_m * length_m", Nothing).refuses(&[Mismatch(
        "area > length_m * length_m * length_m",
        "m2",
        "m3",
    )]),
    row("length_m ^ 2", Is("m2")).postgres_only(),
    row("|/ area", Is("m")).postgres_only(),
    row("count(*)", Is("1")),
    row("length(label)", Is("1")),
    row("count(*) > mass", Nothing).refuses(&[Mismatch("count(*) > mass", "1", "g")]),
    row("extract(epoch from elapsed)", Is("s")),
    row("extract(epoch from elapsed) > 1800", Nothing),
    row("extract(epoch from elapsed) > duration", Nothing).refuses(&[Mismatch(
        "extract(epoch from elapsed) > duration",
        "s",
        "h",
    )]),
    row("extract(hour from elapsed)", Unknown),
    row("extract(epoch from label)", Unknown),
    row("mystery(mass)", Unknown),
    row("mystery(mass) > tissue_mass", Nothing),
    row("mystery(mass + tissue_mass)", Unknown)
        .refuses(&[Mismatch("mass + tissue_mass", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("ucum_convert(tissue_mass, 'mg', 'g') > buffer_mass", Nothing),
    row("ucum_convert(tissue_mass, 'g', 'kg')", Unknown).refuses(&[Mismatch(
        "ucum_convert(tissue_mass, 'g', 'kg')",
        "mg",
        "g",
    )]),
    row("ucum_convert(body_temperature, 'Cel', '[degF]')", Is("[degF]@body")),
    row("ucum_convert(mass, 'g', 'm')", Is("m")).refuses(&[Incommensurable(
        "ucum_convert(mass, 'g', 'm')",
        "g",
        "m",
    )]),
    row("ucum_convert(mass, 'g', 'no unit')", Unknown),
    row("CAST(mass AS INTEGER) > tissue_mass", Nothing).refuses(&[Mismatch(
        "CAST(mass AS INTEGER) > tissue_mass",
        "g",
        "mg",
    )]),
    row("CAST(mass AS TEXT)", Nothing),
    row("CAST(label AS INTEGER)", Unknown),
    row("mass::numeric", Is("g")).postgres_only(),
    row("dose * body_mass > tissue_mass", Nothing),
    row("dose * body_mass > buffer_mass", Nothing).refuses(&[Mismatch(
        "dose * body_mass > buffer_mass",
        "mg",
        "g",
    )]),
    row("mass > label", Nothing),
    row("mass", Is("g")),
    row("count_col", Unknown),
    row("label", Nothing),
    row("'text'", Nothing),
    row("NULL", Free),
    row("NUMERIC '5' + mass", Is("g")).postgres_only(),
    row("CAST(mass AS DATE)", Nothing),
    row("CAST(mass AS mytype)", Unknown),
    row("ucum_convert(mass, 'g', label)", Unknown),
    row("ucum_convert(mass, 'g')", Unknown),
    row("ucum_convert(5, 'g', 'kg')", Is("kg")),
    row("ucum_convert(mass, 'm', 's')", Unknown).refuses(&[
        Incommensurable("ucum_convert(mass, 'm', 's')", "m", "s"),
        Mismatch("ucum_convert(mass, 'm', 's')", "g", "m"),
    ]),
    row("ceil(elapsed TO day)", Unknown),
    row("mass IS NULL", Nothing),
    row("label LIKE 'a%'", Nothing),
    row("ARRAY[mass, tare]", Unknown).postgres_only(),
    row("(SELECT 1)", Unknown),
    row("nowhere", Unknown),
    row("~count_col", Unknown).postgres_only(),
    row("mass % tare", Unknown),
    row("power(2, 3)", Free),
    row("power(count_col, 2)", Unknown),
    row("sqrt(4)", Free),
    row("sqrt(count_col)", Unknown),
    row("sqrt(mass, 2)", Unknown),
    row("abs(count_col)", Unknown),
    row("current_timestamp", Unknown),
    row("nullif(mass)", Unknown),
    row("sum(*)", Unknown),
    row("date_part('epoch', elapsed)", Is("s")),
    row("date_part('hour', elapsed)", Unknown),
];

/// Rows read through the catalog [`Lab`] models, where `+`, `>`, `%` and
/// unary `+` resolve to no built-in.
const CATALOG_ROWS: &[Row] = &[
    row("mass + tissue_mass", Unknown),
    row("mass - tissue_mass", Unknown)
        .refuses(&[Mismatch("mass - tissue_mass", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("mass < tissue_mass", Nothing)
        .refuses(&[Mismatch("mass < tissue_mass", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("mass > tissue_mass", Unknown),
    row("mass % tare", Unknown),
    row("-reading", Unknown).refuses(&[Refused::Scale("-reading", "Cel")]),
    row("+mass", Unknown),
    row("mass IS DISTINCT FROM tissue_mass", Nothing),
    row("(mass, duration) = (tissue_mass, 6)", Nothing)
        .refuses(&[Mismatch("(mass, duration) = (tissue_mass, 6)", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("(mass, duration) IS DISTINCT FROM (tissue_mass, 6)", Nothing)
        .refuses(&[Mismatch("(mass, duration) IS DISTINCT FROM (tissue_mass, 6)", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("(mass, duration) <> (tissue_mass, 6)", Nothing),
    row("((mass), duration) = (tissue_mass, 6)", Nothing),
    row("ROW(mass, duration) = ROW(tissue_mass, 6)", Nothing),
    row("(mass, duration) = (tissue_mass, 6, 7)", Nothing),
    row("mass BETWEEN tare AND tissue_mass", Nothing)
        .refuses(&[Mismatch("mass BETWEEN tare AND tissue_mass", "g", "mg")])
        .pairs(&[("mass", "tare"), ("mass", "tissue_mass")]),
    row("mass NOT BETWEEN tare AND tissue_mass", Nothing),
    row("mass IN (tissue_mass, 5, 6)", Nothing)
        .refuses(&[Mismatch("mass IN (tissue_mass, 5, 6)", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("mass IN (tissue_mass, 5)", Nothing),
    row("mass NOT IN (tissue_mass)", Nothing),
    row("CASE mass WHEN tissue_mass THEN 1 END", Free)
        .refuses(&[Mismatch("CASE mass WHEN tissue_mass THEN 1 END", "g", "mg")])
        .pairs(&[("mass", "tissue_mass")]),
    row("CASE mass WHEN 5 THEN 1 END", Free),
    row("float8(mass)", Is("g")),
    row("text(mass)", Nothing),
    row("float8(mass, tare)", Unknown),
    row("round(mass)", Is("g")),
    row("unresolved(mass)", Unknown),
    row("nullif(mass, tissue_mass)", Unknown),
];

fn parse<D: Dialect>(dialect: &D, sql: &str) -> Expr {
    Parser::new(dialect)
        .try_with_sql(sql)
        .and_then(|mut parser| parser.parse_expr())
        .unwrap_or_else(|error| panic!("{sql} parses: {error}"))
}

fn root_text(root: Root) -> String {
    let fact: Option<UnitFact<Unit, String>> = match root {
        Root::Nothing => None,
        Root::Free => Some(UnitFact::Free),
        Root::Unknown => Some(UnitFact::Unknown),
        Root::Measure(spec) => Some(UnitFact::Known(measure(spec))),
    };
    format!("{fact:?}")
}

fn expected_refusal<D: Dialect>(dialect: &D, refused: Refused) -> String {
    let node = |sql| parse(dialect, sql).to_string();
    match refused {
        Refused::Mismatch(at, left, right) => {
            format!("mismatch at {} of {:?} and {:?}", node(at), measure(left), measure(right))
        }
        Refused::Scale(at, operand) => format!("scale at {} of {:?}", node(at), measure(operand)),
        Refused::Bound(at, bound) => format!("bound at {} of {bound:?}", node(at)),
        Refused::Incommensurable(at, from, to) => {
            format!(
                "incommensurable at {} from {:?} to {:?}",
                node(at),
                measure(from).unit,
                measure(to).unit
            )
        }
    }
}

fn refusal_text(refusal: &UnitRefusal<'_, Unit, String>) -> String {
    match refusal {
        UnitRefusal::Mismatch { node, left, right } => {
            format!("mismatch at {node} of {left:?} and {right:?}")
        }
        UnitRefusal::Scale { node, operand } => format!("scale at {node} of {operand:?}"),
        UnitRefusal::Bound { node, error } => format!("bound at {node} of {error:?}"),
        UnitRefusal::Incommensurable { node, from, to } => {
            format!("incommensurable at {node} from {from:?} to {to:?}")
        }
    }
}

fn check_rows<D: Dialect + EvalDialect>(
    dialect: &D,
    options: &D::Options,
    postgres: bool,
    rows: &[Row],
    catalog: bool,
) {
    for row in rows.iter().filter(|row| postgres || !row.postgres_only) {
        let expression = parse(dialect, row.sql);
        let mut context = Lab::new(catalog);
        let inference =
            infer_units(&expression, dialect, options, &mut context).expect("the context resolves");
        let sql = row.sql;
        assert_eq!(
            format!("{:?}", inference.fact(&expression)),
            root_text(row.root),
            "the unit of {sql}"
        );
        let refusals: Vec<String> = inference.refusals().iter().map(refusal_text).collect();
        let expected: Vec<String> =
            row.refusals.iter().map(|refused| expected_refusal(dialect, *refused)).collect();
        assert_eq!(refusals, expected, "the refusals of {sql}");
        let pairs: Vec<(&str, &str)> =
            inference.pairs().iter().map(|(left, right)| (left.as_str(), right.as_str())).collect();
        assert_eq!(pairs, row.pairs, "the pairs of {sql}");
    }
}

#[test]
fn rows_read_under_postgres() {
    check_rows(&PostgreSqlDialect {}, &PostgreSqlOptions::default(), true, ROWS, false);
}

#[test]
fn rows_read_under_sqlite() {
    check_rows(&SQLiteDialect {}, &(), false, ROWS, false);
}

#[test]
fn catalog_rows_read_under_postgres() {
    check_rows(&PostgreSqlDialect {}, &PostgreSqlOptions::default(), true, CATALOG_ROWS, true);
}

#[test]
fn every_numeric_node_has_a_fact() {
    let dialect = PostgreSqlDialect {};
    let expression = common::parse("(wet_mass - dry_mass) / wet_mass > 0.15");
    let mut context = Lab::new(false);
    let inference = infer_units(&expression, &dialect, &PostgreSqlOptions::default(), &mut context)
        .expect("the context resolves");
    let Expr::BinaryOp { left: ratio, right: threshold, .. } = &expression else {
        panic!("a comparison");
    };
    let Expr::BinaryOp { left: difference, .. } = ratio.as_ref() else {
        panic!("a quotient");
    };
    let Expr::Nested(inner) = difference.as_ref() else {
        panic!("a parenthesised difference");
    };
    let known = |spec| Some(UnitFact::Known(measure(spec)));
    assert_eq!(inference.fact(ratio).cloned(), known("1"));
    assert_eq!(inference.fact(threshold).cloned(), Some(UnitFact::Free));
    assert_eq!(inference.fact(difference).cloned(), known("g"));
    assert_eq!(inference.fact(inner).cloned(), known("g"));
    assert_eq!(inference.fact(&expression), None);
    assert!(core::ptr::eq(inference.expression(), &raw const expression));
}

/// A [`Lab`] that names no function a unit conversion.
struct Unconverting(Lab);

impl Context for Unconverting {
    type Reference = String;
    type Type = String;
    type Operator = String;
    type Function = String;
    type Cast = core::convert::Infallible;
    type OperatorFamily = core::convert::Infallible;
    type Error = ParserError;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, String>>, ParserError> {
        self.0.reference(expression)
    }

    fn callees(&mut self, call: &Function) -> Result<Vec<Callee<String>>, ParserError> {
        self.0.callees(call)
    }
}

impl Units for Unconverting {
    type Unit = Unit;
    type Kind = String;

    fn unit(&mut self, reference: &String) -> Result<Option<Measure<Unit, String>>, ParserError> {
        self.0.unit(reference)
    }
}

#[test]
fn a_call_converts_no_unit_unless_the_context_says_so() {
    let dialect = PostgreSqlDialect {};
    let expression = parse(&dialect, "ucum_convert(tissue_mass, 'g', 'kg')");
    let mut context = Unconverting(Lab::new(false));
    let inference = infer_units(&expression, &dialect, &PostgreSqlOptions::default(), &mut context)
        .expect("the context resolves");
    assert_eq!(inference.fact(&expression), Some(&UnitFact::Unknown));
    assert_eq!(inference.refusals().len(), 0, "no refusal");
}
