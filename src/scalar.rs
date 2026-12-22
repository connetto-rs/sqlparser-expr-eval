//! The scalar types the evaluator reads an expression as, and the casts and
//! literal typing it folds [`PgValue`]s with.

use alloc::{
    borrow::Cow,
    collections::BTreeSet,
    string::{String, ToString},
};
use core::{cmp::Ordering, convert::Infallible, fmt::Debug};

use sql_values::postgres::{
    BuiltinType, CastError, CastValue, IntegerType, PgArray, PgFloat8, PgNumeric, PgValue,
    PgValueRef, cast_value, number_constant, number_literal_type,
};
use sqlparser::ast::{ArrayElemTypeDef, DataType};
#[cfg(test)]
use sqlparser::ast::{GeometricTypeKind, TimezoneInfo};
use sqlstate::pg;

use crate::{Context, Raises, raises::Errors, refusal};

/// What a text collation lets the evaluator decide about text values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TextRules {
    /// Whether `=` on text is decided by identity, as PostgreSQL's
    /// deterministic collations (and the database default) allow.
    pub identity_equality: bool,
    /// Whether ordering is by byte, as the `"C"` and `"POSIX"` collations
    /// allow.
    pub byte_order: bool,
    /// Which collation the rules belong to.
    pub collation: Collation,
    /// Whether a `COLLATE` clause names the collation, which a comparison
    /// then takes over the implicit collation of its other operand.
    pub explicit: bool,
}

impl TextRules {
    /// The database's default collation, which PostgreSQL never lets be
    /// nondeterministic and which the evaluator reads as not ordering by
    /// byte.
    pub const DEFAULT: TextRules = TextRules {
        identity_equality: true,
        byte_order: false,
        collation: Collation::Default,
        explicit: false,
    };
    /// A collation the evaluator cannot reason about.
    pub const UNKNOWN: TextRules = TextRules {
        identity_equality: false,
        byte_order: false,
        collation: Collation::Unknown,
        explicit: false,
    };
    /// PostgreSQL's `"C"` collation, the one the `name` type carries.
    pub const C: TextRules = TextRules {
        identity_equality: true,
        byte_order: true,
        collation: Collation::C,
        explicit: false,
    };

    /// No collation, which text carries where the arms of a `UNION ALL` or
    /// the rows of a `VALUES` list carry different implicit ones. PostgreSQL
    /// compares and folds such text under no rules until another operand
    /// supplies a collation.
    pub const ABSENT: TextRules = TextRules {
        identity_equality: false,
        byte_order: false,
        collation: Collation::Absent,
        explicit: false,
    };

    /// The rules a comparison between `left` and `right` resolves to, the
    /// way PostgreSQL derives it. An explicit collation wins over an implicit
    /// one, one collation resolves to itself, an implicit collation other
    /// than the default wins over the default and any collation wins over an
    /// [`absent`](Collation::Absent) one. Two
    /// [`conflicting`](Self::conflicting) collations and an unknown
    /// collation resolve to nothing known, so both give `None`.
    #[must_use]
    pub fn resolved(left: Self, right: Self) -> Option<Self> {
        let resolved = match (left.explicit, right.explicit) {
            (true, false) => left,
            (false, true) => right,
            _ => {
                match (left.collation, right.collation) {
                    (one, other) if one == other => left,
                    (Collation::Absent, _) => right,
                    (_, Collation::Absent) => left,
                    (Collation::Default, _) if !left.explicit => right,
                    (_, Collation::Default) if !left.explicit => left,
                    _ => return None,
                }
            }
        };
        (resolved.collation != Collation::Unknown).then_some(resolved)
    }

    /// Whether no collation settles a comparison between `left` and `right`.
    /// Two different implicit collations other than the default leave it
    /// without one, so PostgreSQL raises on every pair of values it
    /// compares, and it refuses two different explicit collations outright.
    /// An unknown collation may be the other one, so it conflicts with none.
    #[must_use]
    pub fn conflicting(left: Self, right: Self) -> bool {
        let known = |rules: Self| rules.collation != Collation::Unknown;
        match (left.explicit, right.explicit) {
            (false, false) => {
                match (left.collation, right.collation) {
                    (Collation::Named(one), Collation::Named(other)) => one != other,
                    (Collation::Named(_), Collation::C) | (Collation::C, Collation::Named(_)) => {
                        true
                    }
                    _ => false,
                }
            }
            (true, true) => left.collation != right.collation && known(left) && known(right),
            _ => false,
        }
    }

    /// The same rules carried implicitly, as by a column or a subquery's
    /// output.
    #[must_use]
    pub(crate) const fn implicit(self) -> Self {
        Self { explicit: false, ..self }
    }

    /// How PostgreSQL's assignment of collations meets `left` and `right`
    /// within one expression. Two explicit collations clash where they
    /// differ, and may where the context cannot identify one of them.
    #[must_use]
    pub(crate) fn mismatch(left: Self, right: Self) -> CollationMismatch {
        if !(left.explicit && right.explicit) {
            CollationMismatch::Never
        } else if Self::conflicting(left, right) {
            CollationMismatch::Certain
        } else if left.collation == Collation::Unknown || right.collation == Collation::Unknown {
            CollationMismatch::Possible
        } else {
            CollationMismatch::Never
        }
    }

    /// The collation PostgreSQL derives for an expression over operands under
    /// `rules`, each pair [`resolved`](Self::resolved) in turn. A pair that
    /// resolves to nothing known gives [`UNKNOWN`](Self::UNKNOWN), explicit
    /// where either side is.
    pub(crate) fn derived(rules: impl IntoIterator<Item = Self>) -> Derived {
        let mut mismatch = CollationMismatch::Never;
        let rules = rules.into_iter().reduce(|left, right| {
            mismatch = mismatch.max(Self::mismatch(left, right));
            Self::resolved(left, right)
                .unwrap_or(Self { explicit: left.explicit || right.explicit, ..Self::UNKNOWN })
        });
        Derived { rules, mismatch }
    }
}

/// The collation an expression derives from its operands.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Derived {
    /// The derived rules, `None` without operands.
    pub(crate) rules: Option<TextRules>,
    /// How two explicit collations among the operands clash.
    pub(crate) mismatch: CollationMismatch,
}

impl Derived {
    /// The same rules under a dialect that lets explicit collations meet.
    #[must_use]
    pub(crate) const fn admitted(self) -> Self {
        Self { rules: self.rules, mismatch: CollationMismatch::Never }
    }
}

/// Whether two explicit collations meeting in an expression differ, which
/// PostgreSQL refuses with `42P21` while it parses the expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum CollationMismatch {
    /// No two explicit collations differ.
    Never,
    /// Two may, one of them unidentified.
    Possible,
    /// Two differ.
    Certain,
}

impl CollationMismatch {
    /// The errors the mismatch may raise.
    #[must_use]
    pub(crate) const fn raises(self) -> Raises {
        match self {
            Self::Never => Raises::Never,
            Self::Possible | Self::Certain => Raises::Only(pg::COLLATION_MISMATCH),
        }
    }

    /// What PostgreSQL raises for the mismatch while it parses the
    /// expression.
    #[must_use]
    pub(crate) fn parsing(self) -> crate::raises::Parsing {
        match self {
            Self::Never | Self::Possible => crate::raises::Parsing::may(self.raises()),
            // The names of the two collations are unknown.
            Self::Certain => crate::raises::Parsing::refusing(self.raises()),
        }
    }
}

/// Which collation a text value carries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Collation {
    /// The database's default collation.
    Default,
    /// Another collation, by an identity the context assigns. Two equal
    /// identities name the same collation and two different ones different
    /// collations.
    Named(u32),
    /// PostgreSQL's built-in `"C"` collation, the collation of the `name`
    /// type. A context reads a column declared `COLLATE "C"` as carrying it.
    C,
    /// A collation the context cannot identify, which shares no order with
    /// any other.
    Unknown,
    /// No collation, which [`TextRules::ABSENT`] describes.
    Absent,
}

/// An exact built-in identity or a catalog-owned type handle.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Type<Handle = Infallible> {
    /// A fixed PostgreSQL built-in type.
    Builtin(BuiltinType),
    /// A type identified by the context.
    Catalog(Handle),
}

impl<Handle> From<BuiltinType> for Type<Handle> {
    fn from(builtin: BuiltinType) -> Self {
        Self::Builtin(builtin)
    }
}

impl<Handle: Clone + Ord + Debug> Type<Handle> {
    /// The built-in identity, when this is not a catalog handle.
    #[must_use]
    pub const fn builtin(&self) -> Option<BuiltinType> {
        match self {
            Self::Builtin(builtin) => Some(*builtin),
            Self::Catalog(_) => None,
        }
    }

    /// The underlying non-domain identity, borrowing ordinary types.
    #[must_use]
    pub fn base<C: Context<Type = Handle>>(&self, context: &C) -> Cow<'_, Self> {
        let Self::Catalog(handle) = self else { return Cow::Borrowed(self) };
        let Some(mut base) = context.domain_base(handle) else { return Cow::Borrowed(self) };
        while let Self::Catalog(handle) = &base
            && let Some(inner) = context.domain_base(handle)
        {
            base = inner;
        }
        Cow::Owned(base)
    }

    /// The composite's fields in declaration order, including through domains.
    #[must_use]
    pub fn composite_fields<'catalog, C: Context<Type = Handle>>(
        &self,
        context: &'catalog C,
    ) -> Option<&'catalog [(String, Self)]> {
        let Self::Catalog(handle) = self else { return None };
        match context.domain_base(handle) {
            Some(base) => base.composite_fields(context),
            None => context.composite_fields(handle),
        }
    }

    /// The value category supplied by the built-in or catalog definition.
    #[must_use]
    pub fn scalar<C: Context<Type = Handle>>(&self, context: &C) -> ScalarType {
        match self {
            Self::Builtin(builtin) => ScalarType::from(*builtin),
            Self::Catalog(handle) => {
                if let Some(base) = context.domain_base(handle) {
                    base.scalar(context)
                } else if context.enum_labels(handle).is_some() {
                    ScalarType::Enum
                } else if context.array_element(handle).is_some() {
                    ScalarType::Array
                } else {
                    ScalarType::Other
                }
            }
        }
    }

    /// The enum labels in declaration order, including through a domain.
    #[must_use]
    pub fn enum_labels<'catalog, C: Context<Type = Handle>>(
        &self,
        context: &'catalog C,
    ) -> Option<&'catalog [String]> {
        let Self::Catalog(handle) = self else { return None };
        match context.domain_base(handle) {
            Some(base) => base.enum_labels(context),
            None => context.enum_labels(handle),
        }
    }

    /// The exact element identity of an array.
    #[must_use]
    pub fn element<C: Context<Type = Handle>>(&self, context: &C) -> Option<Self> {
        match self {
            Self::Builtin(builtin) => builtin_element(*builtin).map(Self::Builtin),
            Self::Catalog(handle) => {
                match context.domain_base(handle) {
                    Some(base) => base.element(context),
                    None => context.array_element(handle),
                }
            }
        }
    }

    /// The array identity for this element, preserving an existing array.
    #[must_use]
    pub fn array<C: Context<Type = Handle>>(&self, context: &C) -> Option<Self> {
        if self.element(context).is_some() {
            return Some(self.clone());
        }
        match self {
            Self::Builtin(BuiltinType::Unknown) => {
                crate::data_type::array_type(BuiltinType::Text).map(Self::Builtin)
            }
            Self::Builtin(builtin) => crate::data_type::array_type(*builtin).map(Self::Builtin),
            Self::Catalog(_) => context.array_type(self),
        }
    }
}

/// The value category of an exact type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ScalarType {
    /// No type is known.
    Unknown,
    /// An untyped quoted literal.
    UnknownLiteral,
    /// `boolean`.
    Boolean,
    /// An integer of the specified width.
    Integer(IntegerType),
    /// `numeric`.
    Numeric,
    /// A floating-point type.
    Float,
    /// Text under the expression's collation.
    Text(TextRules),
    /// `date`.
    Date,
    /// `timestamp` without time zone.
    Timestamp,
    /// A catalog enum.
    Enum,
    /// A known type whose values are not modelled.
    Other,
    /// An array.
    Array,
}

/// How PostgreSQL's comparison operators order the non-`NULL` values of a
/// type whose order the evaluator models.
#[derive(Debug, Clone, Copy)]
pub(crate) enum ValueOrder<'a> {
    /// The order of the [`PgValue`]s themselves.
    Values,
    /// The labels of an enum and the arrays of them, labels ordered by
    /// declaration.
    Labels(&'a [String]),
}

impl<'a> ValueOrder<'a> {
    /// The order of the values of `ty`, `None` for `real`, for text under a
    /// collation that does not order by byte, for a type the evaluator does
    /// not model, and for an array of any of these.
    pub(crate) fn of<C: Context>(
        evaluation: &crate::Evaluation<C::Type>,
        context: &'a C,
    ) -> Option<Self> {
        Self::for_type(evaluation.ty()?, evaluation.collation(), context)
    }

    fn for_type<C: Context>(
        ty: &Type<C::Type>,
        collation: TextRules,
        context: &'a C,
    ) -> Option<Self> {
        match ty.scalar(context) {
            ScalarType::Boolean
            | ScalarType::Integer(_)
            | ScalarType::Numeric
            | ScalarType::Date
            | ScalarType::Timestamp => Some(Self::Values),
            ScalarType::Float => is_double_precision(Some(ty), context).then_some(Self::Values),
            ScalarType::Text(_) => collation.byte_order.then_some(Self::Values),
            ScalarType::Enum => ty.enum_labels(context).map(Self::Labels),
            ScalarType::Array => Self::for_type(&ty.element(context)?, collation, context),
            ScalarType::Unknown | ScalarType::UnknownLiteral | ScalarType::Other => None,
        }
    }

    /// The order of `left` to `right`.
    pub(crate) fn compare(self, left: &PgValueRef<'_>, right: &PgValueRef<'_>) -> Ordering {
        match (self, left, right) {
            (
                Self::Labels(enumeration),
                PgValueRef::Text(left_label),
                PgValueRef::Text(right_label),
            ) => {
                enumeration
                    .iter()
                    .position(|label| label == left_label)
                    .cmp(&enumeration.iter().position(|label| label == right_label))
            }
            // `array_cmp` orders the elements first, a `NULL` after every
            // label, and two arrays of the same labels in the value order.
            (Self::Labels(_), PgValueRef::Array(left_array), PgValueRef::Array(right_array)) => {
                left_array.elements().iter().map(|element| self.element_key(element.as_ref())).cmp(
                    right_array.elements().iter().map(|element| self.element_key(element.as_ref())),
                )
            }
            _ => Ordering::Equal,
        }
        .then_with(|| left.cmp(right))
    }

    /// The key of an array element in this order, its absence, then its
    /// value.
    fn element_key<'b>(self, element: Option<&'b PgValue>) -> (bool, Option<Ordered<'b>>)
    where
        'a: 'b,
    {
        (element.is_none(), element.map(|value| Ordered::new(self, value)))
    }
}

/// A value in the order of its type.
#[derive(Debug, Clone)]
pub(crate) struct Ordered<'a> {
    order: ValueOrder<'a>,
    value: PgValueRef<'a>,
}

impl<'a> Ordered<'a> {
    /// `value` in `order`.
    pub(crate) fn new(order: ValueOrder<'a>, value: &'a PgValue) -> Self {
        Self { order, value: value.into() }
    }
}

impl PartialEq for Ordered<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Ordered<'_> {}

impl PartialOrd for Ordered<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Ordered<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.order.compare(&self.value, &other.value)
    }
}

impl From<BuiltinType> for ScalarType {
    fn from(builtin: BuiltinType) -> Self {
        match builtin {
            BuiltinType::Unknown => Self::UnknownLiteral,
            BuiltinType::Smallint => Self::Integer(IntegerType::Smallint),
            BuiltinType::Integer => Self::Integer(IntegerType::Integer),
            BuiltinType::Bigint => Self::Integer(IntegerType::Bigint),
            BuiltinType::Numeric(_) => Self::Numeric,
            BuiltinType::Real | BuiltinType::DoublePrecision => Self::Float,
            BuiltinType::Text | BuiltinType::Varchar(_) => Self::Text(TextRules::DEFAULT),
            BuiltinType::Name => Self::Text(TextRules::C),
            BuiltinType::Boolean => Self::Boolean,
            BuiltinType::Date => Self::Date,
            BuiltinType::Timestamp(_) => Self::Timestamp,
            builtin if builtin.catalog_name().starts_with('_') => Self::Array,
            _ => Self::Other,
        }
    }
}

impl ScalarType {
    /// Whether the category is an array.
    #[must_use]
    pub fn is_array(&self) -> bool {
        matches!(self, Self::Array)
    }

    /// Whether values in the category are unmodelled.
    #[must_use]
    pub fn is_unmodelled(&self) -> bool {
        matches!(self, Self::Unknown | Self::Other)
    }

    /// PostgreSQL's `typcategory` of the types in the category, `None` where
    /// the category holds types of several or of an unknown one.
    pub(crate) const fn type_category(&self) -> Option<u8> {
        Some(match self {
            Self::Boolean => b'B',
            Self::Integer(_) | Self::Numeric | Self::Float => b'N',
            Self::Text(_) => b'S',
            Self::Date | Self::Timestamp => b'D',
            Self::Enum => b'E',
            Self::Array => b'A',
            Self::Unknown | Self::UnknownLiteral | Self::Other => return None,
        })
    }

    /// Whether the category is an integer or `numeric`.
    #[must_use]
    pub fn is_number(&self) -> bool {
        matches!(self, Self::Integer(_) | Self::Numeric)
    }

    /// Whether the category is text.
    #[must_use]
    pub fn is_text(&self) -> bool {
        matches!(self, Self::Text(_))
    }

    /// Whether the expression has no resolved type.
    #[must_use]
    pub fn is_untyped(&self) -> bool {
        matches!(self, Self::Unknown | Self::UnknownLiteral)
    }

    /// The inclusive bounds of an integer category.
    #[must_use]
    pub fn integer_bounds(&self) -> Option<(i64, i64)> {
        match self {
            Self::Integer(integer) => Some(integer.range().into_inner()),
            _ => None,
        }
    }
}

/// The built-in element of an array, with its modifier.
fn builtin_element(array: BuiltinType) -> Option<BuiltinType> {
    Some(match array {
        BuiltinType::BpcharArray(modifier) => BuiltinType::Bpchar(modifier),
        BuiltinType::VarcharArray(modifier) => BuiltinType::Varchar(modifier),
        BuiltinType::NumericArray(modifier) => BuiltinType::Numeric(modifier),
        BuiltinType::TimestampArray(modifier) => BuiltinType::Timestamp(modifier),
        BuiltinType::TimestampTzArray(modifier) => BuiltinType::TimestampTz(modifier),
        BuiltinType::TimeArray(modifier) => BuiltinType::Time(modifier),
        BuiltinType::TimeTzArray(modifier) => BuiltinType::TimeTz(modifier),
        BuiltinType::IntervalArray(modifier) => BuiltinType::Interval(modifier),
        BuiltinType::BitArray(modifier) => BuiltinType::Bit(modifier),
        BuiltinType::VarbitArray(modifier) => BuiltinType::Varbit(modifier),
        array => {
            let name = array.catalog_name().strip_prefix('_')?;
            *BuiltinType::ALL.iter().find(|builtin| builtin.catalog_name() == name)?
        }
    })
}

/// The element type an array type spells, `None` for an array that names
/// none.
pub(crate) fn array_element(definition: &ArrayElemTypeDef) -> Option<&DataType> {
    match definition {
        ArrayElemTypeDef::AngleBracket(element)
        | ArrayElemTypeDef::SquareBracket(element, _)
        | ArrayElemTypeDef::Parenthesis(element)
        | ArrayElemTypeDef::ParenthesisNotNull(element)
        | ArrayElemTypeDef::Qualified(element, _) => Some(element),
        ArrayElemTypeDef::None => None,
    }
}

/// The character length of a text value.
pub(crate) fn text_length(value: &PgValue) -> Option<u64> {
    // the character count always fits a `u64`
    value.as_text().map(|text| text.chars().count() as u64)
}

/// Types the literal `text` as PostgreSQL's `make_const` does, applying a
/// leading minus when `negated`: a digits-only literal is `int4` when it
/// fits, `int8` when it fits, and `numeric` otherwise, while a literal with a
/// point or an exponent is `numeric`.
pub(crate) fn number_literal(text: &str, negated: bool) -> Option<(PgValue, BuiltinType)> {
    let (digits, negative) = crate::literal_type::unsigned_number(text, negated);
    let ty = number_literal_type(digits, negative)?;
    let constant = if negative {
        number_constant(&alloc::format!("-{digits}"))
    } else {
        number_constant(digits)
    };
    let constant = constant.ok()?;
    let Cast::Folded(datum) = folded(constant) else { return None };
    Some((datum, ty))
}

/// A cast the evaluator can fold, raise, or leave undecided.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Cast {
    /// The cast folds to this value.
    Folded(PgValue),
    /// The cast yields `NULL`, as a `jsonb` `null` cast to a scalar type does.
    Null,
    /// The cast raises this error.
    Raises(Errors),
    /// The cast's result is not decided by the value.
    Unknown,
    /// The input function reads the value, whose result the session's
    /// settings decide.
    Accepted,
}

impl Cast {
    /// The cast of `datum` that raises `error`, undecided where this crate
    /// does not model it.
    fn refused(error: &CastError, datum: &PgValue) -> Self {
        error.sqlstate().map_or(Self::Unknown, |sqlstate| {
            Self::Raises(Errors::new(sqlstate, refusal::cast(error, datum)))
        })
    }

    /// PostgreSQL has no cast between the two types.
    fn missing() -> Self {
        Self::Raises(Raises::Only(pg::CANNOT_COERCE).into())
    }
}

/// The listed `datums` cast one at a time, the values the casts fold and the
/// `NULL`s, raises and undecidability their results carry.
pub(crate) struct CastFold {
    /// The folded values.
    pub values: BTreeSet<PgValue>,
    /// A cast yields `NULL`.
    pub null: bool,
    /// The errors the casts raise.
    pub errors: Errors,
    /// A cast's result is undecided.
    pub undecided: bool,
    /// A cast may raise an error the fold does not name.
    pub undecided_raise: bool,
}

/// `datums` cast one at a time by `cast`.
pub(crate) fn cast_datums(datums: &BTreeSet<PgValue>, cast: impl Fn(&PgValue) -> Cast) -> CastFold {
    let mut fold = CastFold {
        values: BTreeSet::new(),
        null: false,
        errors: Errors::default(),
        undecided: false,
        undecided_raise: false,
    };
    for datum in datums {
        match cast(datum) {
            Cast::Folded(value) => {
                fold.values.insert(value);
            }
            Cast::Null => fold.null = true,
            Cast::Raises(errors) => fold.errors |= errors,
            Cast::Unknown => {
                fold.undecided = true;
                fold.undecided_raise = true;
            }
            Cast::Accepted => fold.undecided = true,
        }
    }
    fold
}

/// Casts `datum` of type `from` to type `to`, following PostgreSQL's casts.
/// A date or a timestamp prints through `DateStyle`, so its cast to text is
/// left undecided, as is a cast to a type the evaluator does not model.
pub(crate) fn cast<C: Context>(
    datum: &PgValue,
    from: Option<&Type<C::Type>>,
    to: Option<&Type<C::Type>>,
    context: &C,
) -> Cast {
    if from.is_some() && from == to {
        return Cast::Folded(datum.clone());
    }
    if let Some(Type::Catalog(handle)) = from
        && let Some(base) = context.domain_base(handle)
    {
        return cast(datum, Some(&base), to, context);
    }
    if let Some(Type::Catalog(handle)) = to
        && let Some(base) = context.domain_base(handle)
    {
        return cast(datum, from, Some(&base), context);
    }
    let from_scalar = from.map_or(ScalarType::Unknown, |ty| ty.scalar(context));
    let to_scalar = to.map_or(ScalarType::Unknown, |ty| ty.scalar(context));
    if let Some(cast) = enum_cast(datum, from_scalar, to_scalar, to, context) {
        return cast;
    }
    if let Some(element) = to.and_then(|ty| ty.element(context)) {
        return match cast_target(Some(&element), context) {
            Some(target) => array_cast(datum, target),
            None => Cast::Unknown,
        };
    }
    if matches!(datum, PgValue::Array(_)) {
        // An array casts to text through its output function, which prints a
        // date or a timestamp through `DateStyle`, and to no other type.
        return match (to_scalar, datum.output()) {
            (ScalarType::Text(_), Some(output)) => Cast::Folded(PgValue::Text(output.to_string())),
            (ScalarType::Text(_) | ScalarType::Unknown | ScalarType::Other, _) => Cast::Unknown,
            _ => Cast::missing(),
        };
    }
    let target = match to_scalar {
        // Session-dependent output stays undecided.
        ScalarType::Text(_) if datum.output().is_none() => {
            return Cast::Unknown;
        }
        _ => {
            match cast_target(to, context) {
                Some(target) => target,
                None => return Cast::Unknown,
            }
        }
    };
    // The input function of an untyped literal reads the target's modifier,
    // so the fields of an interval type pick the unit of a bare number.
    if from_scalar == ScalarType::UnknownLiteral
        && let PgValue::Text(text) = datum
    {
        return match sql_values::postgres::cast_literal(
            sql_values::postgres::Literal::Quoted(text),
            target,
        ) {
            Ok(value) => folded(value),
            Err(_)
                if matches!(target, BuiltinType::TimestampTz(_)) && reads_in_every_zone(text) =>
            {
                Cast::Accepted
            }
            Err(error) => Cast::refused(&error, datum),
        };
    }
    let Some(source) = cast_source(datum, &from_scalar) else { return Cast::Unknown };
    match cast_value(source, target) {
        Ok(Some(value)) => folded(value),
        Ok(None) => Cast::Null,
        Err(error) => Cast::refused(&error, datum),
    }
}

/// Whether `timestamptz` input reads `text`, written without an offset, under
/// every `TimeZone`, the furthest offsets on either side bounding the range.
fn reads_in_every_zone(text: &str) -> bool {
    use sql_values::postgres::{DateTimeError, InputContext, PgTimeZone, PgTimestampTz};
    matches!(PgTimestampTz::parse(text, InputContext::new()), Err(DateTimeError::NeedsTimeZone))
        && ["<+167:59>-167:59", "<-167:59>+167:59"].into_iter().all(|setting| {
            PgTimeZone::parse(setting).is_ok_and(|zone| {
                PgTimestampTz::parse(text, InputContext::new().with_time_zone(&zone)).is_ok()
            })
        })
}

/// The cast of `datum` from or to an enum type, `None` when neither side is
/// one. A label reads from text, an untyped literal or an untyped text
/// constant and prints to text, while PostgreSQL has no cast between an enum
/// and any other type, another enum included.
fn enum_cast<C: Context>(
    datum: &PgValue,
    from: ScalarType,
    to: ScalarType,
    target: Option<&Type<C::Type>>,
    context: &C,
) -> Option<Cast> {
    Some(match (from, to) {
        (
            ScalarType::Unknown | ScalarType::UnknownLiteral | ScalarType::Text(_),
            ScalarType::Enum,
        ) => {
            match datum {
                PgValue::Text(label) => {
                    let labels = target.and_then(|ty| ty.enum_labels(context))?;
                    if labels.contains(label) {
                        Cast::Folded(datum.clone())
                    } else {
                        Cast::Raises(Errors::new(
                            pg::INVALID_TEXT_REPRESENTATION,
                            refusal::enum_label(label, target, context),
                        ))
                    }
                }
                _ => Cast::Unknown,
            }
        }
        (ScalarType::Enum, ScalarType::Text(_)) => Cast::Folded(datum.clone()),
        (ScalarType::Other, ScalarType::Enum)
        | (
            ScalarType::Enum,
            ScalarType::Unknown | ScalarType::UnknownLiteral | ScalarType::Other,
        ) => Cast::Unknown,
        (_, ScalarType::Enum) | (ScalarType::Enum, _) => Cast::missing(),
        _ => return None,
    })
}

/// The exact built-in cast target, unwrapping domain bases.
pub(crate) fn cast_target<C: Context>(
    ty: Option<&Type<C::Type>>,
    context: &C,
) -> Option<BuiltinType> {
    match ty? {
        Type::Builtin(builtin) => Some(*builtin),
        Type::Catalog(handle) => cast_target(context.domain_base(handle).as_ref(), context),
    }
}

/// Whether `ty` is `double precision` or a domain over it.
pub(crate) fn is_double_precision<C: Context>(ty: Option<&Type<C::Type>>, context: &C) -> bool {
    cast_target(ty, context) == Some(BuiltinType::DoublePrecision)
}

/// `datum` of type `from` read as `double precision` through PostgreSQL's
/// implicit cast, `Err` with what the cast raises, or `Err(None)`
/// when it is undecided or `from` has no implicit cast to `double precision`.
pub(crate) fn float8<C: Context>(
    datum: &PgValue,
    from: Option<&Type<C::Type>>,
    context: &C,
) -> Result<PgFloat8, Option<Errors>> {
    let implicit = matches!(
        from.map(|ty| ty.scalar(context)),
        Some(
            ScalarType::Integer(_)
                | ScalarType::Numeric
                | ScalarType::Float
                | ScalarType::UnknownLiteral
        )
    );
    match cast(datum, from, Some(&Type::Builtin(BuiltinType::DoublePrecision)), context) {
        Cast::Folded(PgValue::Float8(value)) if implicit => Ok(value),
        Cast::Raises(errors) if implicit => Err(Some(errors)),
        _ => Err(None),
    }
}

/// The cast of `datum` to an array of `element`, text read by `array_in` and
/// an array cast element by element, and refused for any other value.
pub(crate) fn array_cast(datum: &PgValue, element: BuiltinType) -> Cast {
    let cast = match datum {
        PgValue::Text(text) => PgArray::parse(text, element),
        PgValue::Array(array) => array.cast(element),
        _ => return Cast::missing(),
    };
    match cast {
        Ok(array) => Cast::Folded(PgValue::Array(array)),
        Err(error) => {
            error.sqlstate().map_or(Cast::Unknown, |sqlstate| {
                Cast::Raises(Errors::new(sqlstate, refusal::array_cast(&error, datum, element)))
            })
        }
    }
}

/// The `sql-values` value of `datum` read as its type `from`, an integer at
/// the width its type names, `bigint` when the type names none, and `None`
/// for an integer past that width, which no value of the type holds.
fn cast_source(datum: &PgValue, from: &ScalarType) -> Option<CastValue> {
    let width = match (datum, from) {
        (PgValue::Integer(value), ScalarType::Numeric) => {
            return Some(CastValue::Numeric(PgNumeric::from(*value)));
        }
        (_, ScalarType::Integer(width)) => *width,
        _ => IntegerType::Bigint,
    };
    datum.clone().into_cast_value(width).ok()
}

/// Preserves a cast result's PostgreSQL value.
fn folded(value: CastValue) -> Cast {
    Cast::Folded(value.into())
}

/// The value as an `i64` when it is a whole number within `bigint`.
pub(crate) fn exact_i64(value: &PgNumeric) -> Option<i64> {
    if value.is_integral() { value.to_i64_rounded() } else { None }
}

#[cfg(test)]
mod tests {
    use alloc::string::String;

    use sql_values::postgres::{PgBpchar, PgDate, PgJsonb, PgTimestamp, PgTimestampTz};

    use super::*;

    struct Catalog {
        labels: alloc::vec::Vec<String>,
    }

    impl Catalog {
        fn new() -> Self {
            Self { labels: vec!["note".into(), "task".into()] }
        }
    }

    impl Context for Catalog {
        type Reference = String;
        type Type = String;
        type Operator = Infallible;
        type Function = Infallible;
        type Cast = Infallible;
        type OperatorFamily = Infallible;
        type Error = Infallible;

        fn reference(
            &mut self,
            _: &sqlparser::ast::Expr,
        ) -> Result<Option<crate::Resolved<String, String>>, Infallible> {
            Ok(None)
        }

        fn callees(
            &mut self,
            _: &sqlparser::ast::Function,
        ) -> Result<alloc::vec::Vec<crate::Callee<String>>, Infallible> {
            Ok(vec![])
        }

        fn data_type(&self, data_type: &DataType) -> Option<Type<String>> {
            if let Some(builtin) = crate::builtin_type(data_type) {
                return Some(Type::Builtin(builtin));
            }
            match data_type {
                DataType::Custom(sqlparser::ast::ObjectName(parts), _) if parts.len() == 1 => {
                    let identifier = parts[0].as_ident()?;
                    if identifier.value.contains('.') {
                        return None;
                    }
                    Some(Type::Catalog(if identifier.quote_style.is_some() {
                        identifier.value.clone()
                    } else {
                        identifier.value.to_ascii_lowercase()
                    }))
                }
                _ => None,
            }
        }

        fn enum_labels(&self, handle: &String) -> Option<&[String]> {
            (handle == "kinds").then_some(self.labels.as_slice())
        }

        fn array_element(&self, handle: &String) -> Option<Type<String>> {
            handle.strip_suffix("[]").map(|name| Type::Catalog(name.into()))
        }

        fn array_type(&self, element: &Type<String>) -> Option<Type<String>> {
            match element {
                Type::Catalog(name) => Some(Type::Catalog(format!("{name}[]"))),
                Type::Builtin(_) => None,
            }
        }
    }

    fn cast(datum: &PgValue, from: &Type<String>, to: &Type<String>) -> Cast {
        super::cast(datum, Some(from), Some(to), &Catalog::new())
    }

    fn category(data_type: &DataType) -> ScalarType {
        crate::builtin_type(data_type).map_or(ScalarType::Other, ScalarType::from)
    }

    fn text(value: &str) -> PgValue {
        PgValue::Text(String::from(value))
    }

    fn numeric(value: &str) -> PgNumeric {
        PgNumeric::parse(value).unwrap()
    }

    fn date(year: i32, month: u8, day: u8) -> PgDate {
        PgDate::from_ymd(year, month, day).unwrap()
    }

    fn midnight(year: i32, month: u8, day: u8) -> PgTimestamp {
        date(year, month, day).to_timestamp().unwrap()
    }

    /// Whether a cast raises an error reported with `sqlstate`.
    fn raises(cast: &Cast, sqlstate: sqlstate::SqlState) -> bool {
        matches!(cast, Cast::Raises(errors) if errors.raises() == Raises::Only(sqlstate))
    }

    #[test]
    fn number_literals_are_typed_as_make_const_types_them() {
        let int4 = BuiltinType::Integer;
        let int8 = BuiltinType::Bigint;
        assert_eq!(
            number_literal("2147483647", false),
            Some((PgValue::Integer(2_147_483_647), int4))
        );
        assert_eq!(
            number_literal("2147483648", false),
            Some((PgValue::Integer(2_147_483_648), int8))
        );
        // The negation folds into the constant before it is typed.
        assert_eq!(
            number_literal("2147483648", true),
            Some((PgValue::Integer(-2_147_483_648), int4))
        );
        assert_eq!(number_literal("0xff", false), Some((PgValue::Integer(255), int4)));
        let (datum, ty) = number_literal("9223372036854775808", false).unwrap();
        assert!(matches!(datum, PgValue::Numeric(_)));
        assert_eq!(ty, BuiltinType::Numeric(None));
        assert_eq!(
            number_literal("1e3", false),
            Some((PgValue::Numeric(numeric("1000")), BuiltinType::Numeric(None)))
        );
        assert_eq!(number_literal("1.5.3", false), None);
        assert_eq!(number_literal("0x", false), None);
    }

    #[test]
    fn casts_read_the_source_at_its_declared_type() {
        let int2 = Type::Builtin(BuiltinType::Smallint);
        let int4 = Type::Builtin(BuiltinType::Integer);
        let int8 = Type::Builtin(BuiltinType::Bigint);
        let text_type = Type::Builtin(BuiltinType::Text);
        // An identity cast keeps the value, and a narrowing cast checks it.
        assert_eq!(cast(&PgValue::Integer(5), &int4, &int4), Cast::Folded(PgValue::Integer(5)));
        assert_eq!(cast(&PgValue::Integer(5), &int4, &int2), Cast::Folded(PgValue::Integer(5)));
        // `int4` alone casts to boolean.
        assert_eq!(
            cast(&PgValue::Integer(1), &int4, &Type::Builtin(BuiltinType::Boolean)),
            Cast::Folded(PgValue::Boolean(true))
        );
        assert!(raises(
            &cast(&PgValue::Integer(1), &int2, &Type::Builtin(BuiltinType::Boolean)),
            pg::CANNOT_COERCE
        ));
        assert!(raises(
            &cast(&PgValue::Integer(1), &int8, &Type::Builtin(BuiltinType::Boolean)),
            pg::CANNOT_COERCE
        ));
        assert_eq!(
            cast(&PgValue::Boolean(true), &Type::Builtin(BuiltinType::Boolean), &int4),
            Cast::Folded(PgValue::Integer(1))
        );
        assert!(raises(
            &cast(&PgValue::Boolean(true), &Type::Builtin(BuiltinType::Boolean), &int2),
            pg::CANNOT_COERCE
        ));
        assert!(raises(
            &cast(&PgValue::Integer(32768), &int4, &int2),
            pg::NUMERIC_VALUE_OUT_OF_RANGE
        ));
        // An integer under a `numeric` type is a `numeric`, which no boolean
        // cast takes.
        assert!(raises(
            &cast(
                &PgValue::Integer(1),
                &Type::Builtin(BuiltinType::Numeric(None)),
                &Type::Builtin(BuiltinType::Boolean)
            ),
            pg::CANNOT_COERCE
        ));
        assert_eq!(
            cast(
                &PgValue::Numeric(numeric("2.5")),
                &Type::Builtin(BuiltinType::Numeric(None)),
                &int4
            ),
            Cast::Folded(PgValue::Integer(3))
        );
        assert_eq!(
            cast(&PgValue::Integer(42), &int4, &Type::Builtin(BuiltinType::Numeric(None))),
            Cast::Folded(PgValue::Numeric(numeric("42")))
        );
        assert!(raises(
            &cast(
                &PgValue::Numeric(PgNumeric::NAN),
                &Type::Builtin(BuiltinType::Numeric(None)),
                &int4
            ),
            pg::FEATURE_NOT_SUPPORTED
        ));
        assert_eq!(cast(&text(" 42 "), &text_type, &int4), Cast::Folded(PgValue::Integer(42)));
        assert!(raises(&cast(&text("4.2"), &text_type, &int4), pg::INVALID_TEXT_REPRESENTATION));
        assert_eq!(
            cast(&text("of"), &text_type, &Type::Builtin(BuiltinType::Boolean)),
            Cast::Folded(PgValue::Boolean(false))
        );
        assert_eq!(
            cast(&text("-inf"), &text_type, &Type::Builtin(BuiltinType::Numeric(None))),
            Cast::Folded(PgValue::Numeric(PgNumeric::NEG_INFINITY))
        );
    }

    #[test]
    fn temporal_casts_fold_unless_a_setting_decides_them() {
        let text_type = Type::Builtin(BuiltinType::Text);
        assert_eq!(
            cast(&text("Jan 29 2024"), &text_type, &Type::Builtin(BuiltinType::Date)),
            Cast::Folded(PgValue::Date(date(2024, 1, 29)))
        );
        assert!(raises(
            &cast(&text("2023-02-29"), &text_type, &Type::Builtin(BuiltinType::Date)),
            pg::DATETIME_FIELD_OVERFLOW
        ));
        // The `DateStyle` field order decides `01/02/2024`, and the current
        // time decides `today`.
        assert_eq!(
            cast(&text("01/02/2024"), &text_type, &Type::Builtin(BuiltinType::Date)),
            Cast::Unknown
        );
        assert_eq!(
            cast(&text("today"), &text_type, &Type::Builtin(BuiltinType::Date)),
            Cast::Unknown
        );
        assert_eq!(
            cast(
                &PgValue::Date(date(2026, 1, 1)),
                &Type::Builtin(BuiltinType::Date),
                &Type::Builtin(BuiltinType::Timestamp(None))
            ),
            Cast::Folded(PgValue::Timestamp(midnight(2026, 1, 1)))
        );
        assert!(raises(
            &cast(
                &PgValue::Date(date(294_277, 1, 1)),
                &Type::Builtin(BuiltinType::Date),
                &Type::Builtin(BuiltinType::Timestamp(None))
            ),
            pg::DATETIME_FIELD_OVERFLOW
        ));
        assert_eq!(
            cast(
                &PgValue::Timestamp(midnight(2026, 1, 1)),
                &Type::Builtin(BuiltinType::Timestamp(None)),
                &Type::Builtin(BuiltinType::Date)
            ),
            Cast::Folded(PgValue::Date(date(2026, 1, 1)))
        );
        assert_eq!(
            cast(&PgValue::Date(date(2026, 1, 1)), &Type::Builtin(BuiltinType::Date), &text_type),
            Cast::Unknown
        );
        assert!(raises(
            &cast(
                &PgValue::Date(date(2026, 1, 1)),
                &Type::Builtin(BuiltinType::Date),
                &Type::Builtin(BuiltinType::Integer)
            ),
            pg::CANNOT_COERCE
        ));
    }

    #[test]
    fn casts_to_text_print_through_the_output_function() {
        let text_type = Type::Builtin(BuiltinType::Text);
        let int8 = Type::Builtin(BuiltinType::Bigint);
        assert_eq!(
            cast(&PgValue::Boolean(true), &Type::Builtin(BuiltinType::Boolean), &text_type),
            Cast::Folded(text("true"))
        );
        assert_eq!(cast(&PgValue::Integer(42), &int8, &text_type), Cast::Folded(text("42")));
        assert_eq!(
            cast(
                &PgValue::Numeric(numeric("1.50")),
                &Type::Builtin(BuiltinType::Numeric(None)),
                &text_type
            ),
            Cast::Folded(text("1.50"))
        );
        assert_eq!(cast(&text("42"), &text_type, &int8), Cast::Folded(PgValue::Integer(42)));
    }

    /// A `jsonb` `null` casts to a scalar type as `NULL`, any other `jsonb`
    /// scalar as its value, and a `jsonb` of the wrong kind raises.
    #[test]
    fn jsonb_casts_fold_null_to_null() {
        let jsonb = |text: &str| PgValue::Jsonb(PgJsonb::parse(text).unwrap());
        let int4 = Type::Builtin(BuiltinType::Integer);
        let from = Type::Builtin(BuiltinType::Jsonb);
        assert_eq!(cast(&jsonb("null"), &from, &int4), Cast::Null);
        assert_eq!(cast(&jsonb("null"), &from, &Type::Builtin(BuiltinType::Boolean)), Cast::Null);
        assert_eq!(cast(&jsonb("42"), &from, &int4), Cast::Folded(PgValue::Integer(42)));
        assert!(raises(&cast(&jsonb("true"), &from, &int4), pg::INVALID_PARAMETER_VALUE));
        let text_type = Type::Builtin(BuiltinType::Text);
        assert_eq!(cast(&jsonb("null"), &from, &text_type), Cast::Folded(text("null")));
    }

    #[test]
    fn numerics_convert_to_i64_as_bigint_does() {
        assert_eq!(numeric("2.5").to_i64_rounded(), Some(3));
        assert_eq!(numeric("-2.5").to_i64_rounded(), Some(-3));
        assert_eq!(PgNumeric::NAN.to_i64_rounded(), None);
        assert_eq!(numeric("9223372036854775808").to_i64_rounded(), None);
        assert_eq!(exact_i64(&numeric("4.00")), Some(4));
        assert_eq!(exact_i64(&numeric("2.5")), None);
    }

    #[test]
    fn scalar_type_of_maps_every_datatype() {
        use sqlparser::ast::ExactNumberInfo;

        assert_eq!(category(&DataType::SmallInt(None)), ScalarType::Integer(IntegerType::Smallint));
        assert_eq!(category(&DataType::Int2(None)), ScalarType::Integer(IntegerType::Smallint));
        assert_eq!(category(&DataType::Int(None)), ScalarType::Integer(IntegerType::Integer));
        assert_eq!(category(&DataType::Integer(None)), ScalarType::Integer(IntegerType::Integer));
        assert_eq!(category(&DataType::Int8(None)), ScalarType::Integer(IntegerType::Bigint));
        assert_eq!(category(&DataType::BigInt(None)), ScalarType::Integer(IntegerType::Bigint));
        assert_eq!(category(&DataType::Numeric(ExactNumberInfo::None)), ScalarType::Numeric);
        assert_eq!(
            category(&DataType::Decimal(ExactNumberInfo::Precision(10))),
            ScalarType::Numeric
        );
        assert_eq!(
            category(&DataType::Dec(ExactNumberInfo::PrecisionAndScale(10, 2))),
            ScalarType::Numeric
        );
        assert_eq!(category(&DataType::Float(ExactNumberInfo::None)), ScalarType::Float);
        assert_eq!(category(&DataType::Float4), ScalarType::Float);
        assert_eq!(category(&DataType::Float8), ScalarType::Float);
        assert_eq!(category(&DataType::Real), ScalarType::Float);
        assert_eq!(category(&DataType::Double(ExactNumberInfo::None)), ScalarType::Other);
        assert_eq!(category(&DataType::DoublePrecision), ScalarType::Float);
        assert_eq!(category(&DataType::CharVarying(None)), ScalarType::Text(TextRules::DEFAULT));
        assert_eq!(category(&DataType::Boolean), ScalarType::Boolean);
        assert_eq!(category(&DataType::Bool), ScalarType::Boolean);
        assert_eq!(category(&DataType::Date), ScalarType::Date);
        assert_eq!(category(&DataType::Timestamp(None, TimezoneInfo::None)), ScalarType::Timestamp);
        assert_eq!(
            category(&DataType::Timestamp(None, TimezoneInfo::WithoutTimeZone)),
            ScalarType::Timestamp
        );
        // A type the evaluator does not model stays `Other`, under its name
        assert_eq!(category(&DataType::Time(None, TimezoneInfo::None)), ScalarType::Other);
        // PostgreSQL has no `string` type
        assert_eq!(category(&DataType::String(Some(3))), ScalarType::Other);
    }

    /// The type a PostgreSQL spelling names.
    fn spelled(spelling: &str) -> Option<Type<String>> {
        let dialect = sqlparser::dialect::PostgreSqlDialect {};
        let data_type = sqlparser::parser::Parser::new(&dialect)
            .try_with_sql(spelling)
            .and_then(|mut parser| parser.parse_data_type())
            .unwrap();
        Catalog::new().data_type(&data_type)
    }

    #[test]
    fn every_spelling_of_an_unmodelled_type_names_one_identity() {
        let named = |name: &str| {
            BuiltinType::ALL
                .iter()
                .find(|builtin| builtin.catalog_name() == name)
                .copied()
                .map(Type::Builtin)
        };
        for (spellings, name) in [
            (&["uuid", "UUID", "pg_catalog.uuid", "\"uuid\""][..], "uuid"),
            (&["inet", "INET", "PG_CATALOG.Inet", "pg_catalog.\"inet\""], "inet"),
            (&["jsonb", "JSONB"], "jsonb"),
            (&["json"], "json"),
            (&["bytea"], "bytea"),
            (
                &["timestamptz", "timestamp with time zone", "TIMESTAMP(3) WITH TIME ZONE"],
                "timestamptz",
            ),
            (&["time", "time without time zone", "time(0)"], "time"),
            (&["timetz", "time with time zone"], "timetz"),
            (&["interval", "interval(0)", "interval year to month"], "interval"),
            (&["char", "character(3)", "bpchar"], "bpchar"),
            (&["bit", "bit(3)"], "bit"),
            (&["bit varying(3)", "varbit"], "varbit"),
            (&["point"], "point"),
            // The quoted `"char"` is PostgreSQL's one-byte type, not `bpchar`.
            (&["\"char\""], "char"),
        ] {
            for spelling in spellings {
                assert_eq!(
                    spelled(spelling)
                        .and_then(|identity| identity.builtin())
                        .map(|builtin| Type::Builtin(builtin.pg_type())),
                    named(name),
                    "{spelling}"
                );
            }
        }
        // A quoted name keeps its case, naming no catalog type.
        assert_eq!(spelled("\"UUID\""), Some(Type::Catalog("UUID".into())));
        // Only the context resolves a type in another schema.
        assert_eq!(spelled("app.uuid"), None);
        assert_eq!(spelled("\"app.uuid\""), None);
        assert_eq!(spelled("\"pg_catalog\".inet"), named("inet"));
        assert_eq!(spelled("\"PG_CATALOG\".inet"), None);
        for (data_type, name) in [
            (DataType::Regclass, "regclass"),
            (DataType::TsVector, "tsvector"),
            (DataType::TsQuery, "tsquery"),
            (DataType::GeometricType(GeometricTypeKind::Point), "point"),
            (DataType::GeometricType(GeometricTypeKind::Line), "line"),
            (DataType::GeometricType(GeometricTypeKind::LineSegment), "lseg"),
            (DataType::GeometricType(GeometricTypeKind::GeometricBox), "box"),
            (DataType::GeometricType(GeometricTypeKind::GeometricPath), "path"),
            (DataType::GeometricType(GeometricTypeKind::Polygon), "polygon"),
            (DataType::GeometricType(GeometricTypeKind::Circle), "circle"),
        ] {
            assert_eq!(
                crate::builtin_type(&data_type).map(Type::Builtin),
                named(name),
                "{data_type}"
            );
        }
    }

    #[test]
    fn scalar_type_predicates_name_the_number_and_text_types() {
        assert!(ScalarType::Integer(IntegerType::Integer).is_number());
        assert!(ScalarType::Numeric.is_number());
        assert!(!ScalarType::Boolean.is_number());
        assert!(ScalarType::Text(TextRules::DEFAULT).is_text());
        assert!(!ScalarType::Boolean.is_text());
        assert_eq!(
            ScalarType::Integer(IntegerType::Smallint).integer_bounds(),
            Some((i64::from(i16::MIN), i64::from(i16::MAX)))
        );
        assert_eq!(ScalarType::Boolean.integer_bounds(), None);
    }

    #[test]
    fn every_cast_value_maps_to_a_value() {
        assert_eq!(
            folded(CastValue::Bpchar(PgBpchar::new(String::from("ab  ")))),
            Cast::Folded(PgValue::Bpchar(PgBpchar::new(String::from("ab  "))))
        );
        let instant = PgTimestampTz::from_pg_micros(0).unwrap();
        assert_eq!(
            folded(CastValue::TimestampTz(instant)),
            Cast::Folded(PgValue::TimestampTz(instant))
        );
    }

    #[test]
    fn untyped_literals_read_bare_numbers_in_the_interval_fields() {
        use sql_values::postgres::{IntervalFields, IntervalTypmod, Literal, cast_literal};

        for (fields, input, stored) in
            [(IntervalFields::Year, "2", "2 years"), (IntervalFields::Minute, "90", "01:30:00")]
        {
            let target = BuiltinType::Interval(IntervalTypmod::new(Some(fields), None).unwrap());
            let expected = folded(cast_literal(Literal::Quoted(stored), target).unwrap());
            let read =
                cast(&text(input), &Type::Builtin(BuiltinType::Unknown), &Type::Builtin(target));
            assert_eq!(read, expected, "{input}");
        }
    }

    #[test]
    fn builtin_constants_cast_to_text_only_with_stable_output() {
        use sql_values::postgres::{IntervalTypmod, Literal, cast_literal};

        for (target, input, output) in [
            (BuiltinType::Bpchar(None), "ab  ", Some("ab")),
            (BuiltinType::TimestampTz(None), "2000-01-01 00:00+00", None),
            (BuiltinType::Time(None), "12:34:56", Some("12:34:56")),
            (BuiltinType::TimeTz(None), "12:34:56+02", Some("12:34:56+02")),
            (BuiltinType::Interval(IntervalTypmod::UNMODIFIED), "1 month", None),
        ] {
            let value = cast_literal(Literal::Quoted(input), target).unwrap();
            let Cast::Folded(value) = folded(value) else { panic!("constant must fold") };
            let source = Type::Builtin(target);
            let result = cast(&value, &source, &Type::Builtin(BuiltinType::Text));
            assert_eq!(result, output.map_or(Cast::Unknown, |output| Cast::Folded(text(output))));
        }
    }

    #[test]
    fn text_length_counts_characters() {
        assert_eq!(text_length(&text("héllo")), Some(5));
        assert_eq!(text_length(&PgValue::Integer(1)), None);
    }

    #[test]
    fn a_comparison_resolves_its_collation_as_postgresql_derives_it() {
        let named = |id| TextRules { collation: Collation::Named(id), ..TextRules::DEFAULT };
        let default = TextRules::DEFAULT;
        assert_eq!(TextRules::resolved(default, default), Some(default));
        assert_eq!(TextRules::resolved(named(1), named(1)), Some(named(1)));
        assert_eq!(TextRules::resolved(default, named(1)), Some(named(1)));
        assert_eq!(TextRules::resolved(named(1), default), Some(named(1)));
        assert_eq!(TextRules::resolved(named(1), named(2)), None);
        assert_eq!(TextRules::resolved(TextRules::UNKNOWN, default), None);
        assert_eq!(TextRules::resolved(default, TextRules::UNKNOWN), None);
        assert_eq!(TextRules::resolved(default, TextRules::C), Some(TextRules::C));
        assert_eq!(TextRules::resolved(TextRules::C, TextRules::C), Some(TextRules::C));
        assert_eq!(TextRules::resolved(named(1), TextRules::C), None);
    }

    /// PostgreSQL 18.7 leaves the column of a `UNION ALL` whose arms carry
    /// different implicit collations without one, and decides `x ILIKE u`
    /// over it by `u`'s.
    #[test]
    fn an_absent_collation_gives_way_to_any_other() {
        let named = TextRules { collation: Collation::Named(1), ..TextRules::DEFAULT };
        let explicit = TextRules { explicit: true, ..TextRules::C };
        let absent = TextRules::ABSENT;
        for rules in [TextRules::DEFAULT, TextRules::C, named, explicit] {
            assert_eq!(TextRules::resolved(absent, rules), Some(rules), "{rules:?}");
            assert_eq!(TextRules::resolved(rules, absent), Some(rules), "{rules:?}");
            assert!(!TextRules::conflicting(absent, rules), "{rules:?}");
        }
        assert_eq!(TextRules::resolved(absent, TextRules::UNKNOWN), None);
        assert_eq!(TextRules::resolved(absent, absent), Some(absent));
        assert_eq!(TextRules::derived([absent, named, absent]).rules, Some(named));
        assert!(!absent.identity_equality && !absent.byte_order);
    }

    #[test]
    fn an_explicit_collation_wins_over_an_implicit_one() {
        let named = |id| TextRules { collation: Collation::Named(id), ..TextRules::DEFAULT };
        let explicit = |rules: TextRules| TextRules { explicit: true, ..rules };
        let (default, unknown) = (TextRules::DEFAULT, TextRules::UNKNOWN);
        for (left, right, resolved) in [
            (explicit(named(1)), named(2), Some(explicit(named(1)))),
            (named(2), explicit(named(1)), Some(explicit(named(1)))),
            (explicit(default), named(2), Some(explicit(default))),
            (explicit(named(1)), unknown, Some(explicit(named(1)))),
            (explicit(unknown), named(1), None),
            (explicit(named(1)), explicit(named(1)), Some(explicit(named(1)))),
            (explicit(named(1)), explicit(default), None),
        ] {
            assert_eq!(TextRules::resolved(left, right), resolved, "{left:?} {right:?}");
        }
        for (left, right, conflicting) in [
            (named(1), named(2), true),
            (explicit(named(1)), named(2), false),
            (explicit(named(1)), explicit(named(2)), true),
            (explicit(default), explicit(named(2)), true),
            (explicit(named(1)), explicit(unknown), false),
            (explicit(named(1)), explicit(named(1)), false),
        ] {
            assert_eq!(TextRules::conflicting(left, right), conflicting, "{left:?} {right:?}");
        }
    }

    /// An array's element is every scalar type but an array, an untyped
    /// literal's element is `text`, and an array of an array is the array.
    #[test]
    fn an_array_element_is_a_scalar_type() {
        let context = Catalog::new();
        for ty in [
            Type::Builtin(BuiltinType::Boolean),
            Type::Builtin(BuiltinType::Smallint),
            Type::Builtin(BuiltinType::Numeric(None)),
            Type::Builtin(BuiltinType::DoublePrecision),
            Type::Builtin(BuiltinType::Text),
            Type::Builtin(BuiltinType::Date),
            Type::Builtin(BuiltinType::Timestamp(None)),
            Type::Builtin(BuiltinType::Uuid),
            Type::Catalog("money_amount".into()),
            Type::Catalog("kinds".into()),
        ] {
            let array = ty.array(&context).unwrap();
            assert_eq!(array.array(&context), Some(array.clone()));
            assert_eq!(ty.element(&context), None);
            assert_eq!(array.element(&context), Some(ty));
        }
        let literal = Type::Builtin(BuiltinType::Unknown);
        assert_eq!(
            literal.array(&context).unwrap().element(&context),
            Some(Type::Builtin(BuiltinType::Text))
        );
        let int_array =
            DataType::Array(ArrayElemTypeDef::SquareBracket(Box::new(DataType::Int(None)), None));
        assert_eq!(
            context.data_type(&int_array).unwrap().element(&context),
            Some(Type::Builtin(BuiltinType::Integer))
        );
        assert_eq!(context.data_type(&DataType::Array(ArrayElemTypeDef::None)), None);
    }
    /// Only text and arrays cast to an array.
    #[test]
    fn only_text_and_arrays_cast_to_an_array() {
        assert!(raises(&array_cast(&PgValue::Integer(1), BuiltinType::Integer), pg::CANNOT_COERCE));
        assert!(matches!(array_cast(&text("{1}"), BuiltinType::Integer), Cast::Folded(_)));
    }

    /// A context's untyped non-text value casts to an enum undecided.
    #[test]
    fn an_untyped_non_text_value_casts_to_an_enum_undecided() {
        let kinds = Type::Catalog("kinds".into());
        assert_eq!(
            super::cast(&PgValue::Integer(1), None, Some(&kinds), &Catalog::new()),
            Cast::Unknown
        );
    }

    #[test]
    fn catalog_fallbacks_leave_unresolved_expressions_unknown() {
        use sqlparser::{dialect::PostgreSqlDialect, parser::Parser};
        let dialect = PostgreSqlDialect {};
        let mut catalog = Catalog::new();
        for text in ["missing", "missing()"] {
            let expression =
                Parser::new(&dialect).try_with_sql(text).unwrap().parse_expr().unwrap();
            let result =
                crate::evaluate(&expression, &dialect, &mut catalog, &crate::Guarantees::new())
                    .unwrap();
            assert!(result.constant().is_none());
            assert!(result.may_be_null());
        }
        assert_eq!(
            catalog.data_type(&DataType::Custom(
                sqlparser::ast::ObjectName::from(vec![sqlparser::ast::Ident::new("KINDS")]),
                vec![]
            )),
            Some(Type::Catalog("kinds".into()))
        );
        assert_eq!(catalog.array_type(&Type::Builtin(BuiltinType::Integer)), None);
    }
}
