//! Arrays, forward: the `ARRAY[...]` constructor and `||` over an array.

use alloc::{collections::BTreeSet, format, string::String, vec, vec::Vec};

use sql_values::postgres::{ArrayDim, BuiltinType, PgArray, PgValue};
use sqlparser::ast::{Array, CastKind, DataType, Expr};
use sqlstate::pg;

use super::{
    super::{
        context::Context,
        domain::{Evaluation, Unlisted, Values},
        scalar::{Derived, ScalarType, TextRules, Type},
        syntax,
    },
    State, forward,
    functions::{coerce_to, joined_type},
};
use crate::{
    CastResolution, Raises,
    postgres::{string_converted, string_type, unmodified},
    raises::Errors,
};

/// How many arrays an operation over listed operands lists before its
/// result reads as unlisted.
const ARRAY_LISTING: usize = 64;

/// The most dimensions PostgreSQL gives an array, its `MAXDIM`.
const MAX_DIMENSIONS: usize = 6;

/// The forward evaluation of `ARRAY[...]`, never `NULL` itself, of the
/// elements read as their common type, or of the sub-arrays of a
/// multidimensional array.
pub(super) fn constructor<C: Context>(
    state: &mut State<'_, C>,
    array: &Array,
) -> Result<Evaluation<C::Type>, C::Error> {
    let mut elements = Vec::with_capacity(array.elem.len());
    for element in &array.elem {
        elements.push(forward(state, element)?);
    }
    if elements.is_empty() {
        // PostgreSQL types an empty constructor only under a cast.
        let errors =
            Errors::worded(pg::INDETERMINATE_DATATYPE, "cannot determine type of empty array");
        return Ok(Evaluation::failing(None, errors));
    }
    if let Some(refused) = state.no_common_type("ARRAY", &elements) {
        return Ok(refused);
    }
    if elements.iter().any(|element| element.scalar(state.context).is_array()) {
        let collation = state.derived_collation(&elements);
        return Ok(multidimensional(&elements, state.context)
            .with_derived_collation(collation, state.context));
    }
    let mut ty = None;
    let mut refused = false;
    for element in &elements {
        let (joined, refusing) = joined_type(ty.as_ref(), element.ty(), state.context);
        ty = joined;
        refused |= refusing;
    }
    // Untyped literals and `NULL`s alone make a `text` array.
    if elements.iter().all(Evaluation::is_untyped) {
        ty = Some(Type::Builtin(BuiltinType::Text));
    }
    if elements.iter().any(|element| element.ty() != ty.as_ref()) {
        ty = ty.map(|ty| crate::postgres::unmodified(&ty, state.context));
    }
    let array_type = ty.as_ref().and_then(|ty| ty.array(state.context));
    let elements: Vec<Evaluation<C::Type>> =
        elements.into_iter().map(|element| coerce_to(state, element, ty.as_ref())).collect();
    let raises = Raises::Only(pg::DATATYPE_MISMATCH).when(refused);
    let collation = state.derived_collation(&elements);
    Ok(finish(&elements, array_type, raises.into(), collation, state.context))
}

/// `ARRAY[...]::type[]`, which PostgreSQL reads with each element cast to
/// the element type and each sub-array to the array type, a bracket
/// sub-array cast the same way, so that even an empty constructor has a
/// type.
pub(super) fn cast_constructor<C: Context>(
    state: &mut State<'_, C>,
    kind: &CastKind,
    array: &Array,
    array_data_type: &DataType,
    element: &DataType,
) -> Result<Evaluation<C::Type>, C::Error> {
    // PostgreSQL reads every element before it casts one.
    let mut sources = Vec::with_capacity(array.elem.len());
    for item in &array.elem {
        sources.push(match syntax::unnest(item) {
            Expr::Array(inner) => {
                (true, cast_constructor(state, kind, inner, array_data_type, element)?)
            }
            item => (false, forward(state, item)?),
        });
    }
    let mut elements = Vec::with_capacity(sources.len());
    for (nested, source) in sources {
        elements.push(if nested {
            source
        } else {
            let target =
                if source.scalar(state.context).is_array() { array_data_type } else { element };
            super::literals::cast_evaluation(state, kind, source, target)?
        });
    }
    let array_type = state.context.data_type(array_data_type).or_else(|| {
        state.context.data_type(element).and_then(|element| element.array(state.context))
    });
    let collation = state.derived_collation(&elements);
    Ok(finish(&elements, array_type, Errors::default(), collation, state.context))
}

/// A written cast over `ARRAY[...]` read with a catalog, `None` when the cast
/// is no such cast or its target is no array and no domain over one.
///
/// PostgreSQL pushes the cast into the constructor. Each element takes an
/// explicit cast to the element type of the target's base array type, each
/// sub-array to that base type, and the result takes the cast from the base
/// type to a domain target.
pub(super) fn pushed_cast<C: Context>(
    state: &mut State<'_, C>,
    occurrence: &Expr,
    operand: &Expr,
    data_type: &DataType,
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    let constructor = syntax::unnest(operand);
    let (
        Expr::Array(array),
        Expr::Cast { kind: CastKind::Cast | CastKind::DoubleColon, format: None, .. },
    ) = (constructor, occurrence)
    else {
        return Ok(None);
    };
    let Some(target) = state.context.data_type(data_type) else { return Ok(None) };
    let mut base = target.clone();
    while let Type::Catalog(handle) = &base
        && let Some(underlying) = state.context.domain_base(handle)
    {
        base = underlying;
    }
    let Some(element) = base.element(state.context) else { return Ok(None) };
    let evaluation = match pushed(state, operand, array, &base, &element)? {
        Pushed::Cast(evaluation) => evaluation,
        Pushed::Missing(message) => return Ok(Some(missing(state, Some(target), message))),
        Pushed::Unresolved => return Ok(Some(unresolved(state, target))),
        Pushed::Refused(evaluation) => return Ok(Some(evaluation.with_type(target))),
    };
    if base == target {
        if let Some(facts) = state.facts.as_mut() {
            facts.identity_casts.push(super::facts::address(occurrence));
        }
        return Ok(Some(evaluation));
    }
    let plan = match state.context.explicit_coercion(&base, &target)? {
        CastResolution::Coercion(plan) => plan,
        CastResolution::Missing => {
            let message = crate::refusal::missing_cast(Some(&base), Some(&target), state.context);
            return Ok(Some(missing(state, Some(target), message)));
        }
        CastResolution::Unresolved => return Ok(Some(unresolved(state, target))),
    };
    if state.facts.is_some() {
        state.volatility = state.volatility.max(crate::coercion_volatility(state.context, &plan)?);
    }
    state.coerce(evaluation, &plan, true).map(Some)
}

/// A cast to `target` the catalog has no entry for, which a dialect that
/// picks casts while it parses refuses with `message` before anything runs.
pub(super) fn missing<C: Context>(
    state: &mut State<'_, C>,
    target: Option<Type<C::Type>>,
    message: Option<String>,
) -> Evaluation<C::Type> {
    state.volatility = crate::Volatility::Volatile;
    if state.dialect.resolves_operators_while_parsing() {
        let refused = Evaluation::refused(target, pg::CANNOT_COERCE, message);
        state.parse(refused.parsing().clone());
        return refused;
    }
    Evaluation::raising(target, Some(pg::CANNOT_COERCE))
}

/// A pushed cast whose casts the context leaves unresolved.
fn unresolved<C: Context>(state: &mut State<'_, C>, target: Type<C::Type>) -> Evaluation<C::Type> {
    state.volatility = crate::Volatility::Volatile;
    Evaluation::unknown(Some(target))
}

/// A constructor read with the cast pushed into it.
enum Pushed<Handle> {
    /// The constructor with each element cast.
    Cast(Evaluation<Handle>),
    /// An element has no cast to its target, which PostgreSQL refuses with
    /// the message.
    Missing(Option<String>),
    /// An element's type or cast is unresolved.
    Unresolved,
    /// An element PostgreSQL refuses while it parses it, before it looks up
    /// any later element's cast.
    Refused(Evaluation<Handle>),
}

/// The constructor `array`, written as `written` under any parentheses, with
/// each element cast to `element`, or each to `base` when one is a sub-array,
/// as PostgreSQL's `transformArrayExpr` casts them.
fn pushed<C: Context>(
    state: &mut State<'_, C>,
    written: &Expr,
    array: &Array,
    base: &Type<C::Type>,
    element: &Type<C::Type>,
) -> Result<Pushed<C::Type>, C::Error> {
    let inherited = core::mem::replace(&mut state.volatility, crate::Volatility::Immutable);
    let pushed = pushed_elements(state, written, array, base, element)?;
    if let (Pushed::Cast(evaluation), Some(facts)) = (&pushed, state.facts.as_mut()) {
        facts.record_nested(written, evaluation, state.volatility);
    }
    state.volatility = inherited.max(state.volatility);
    Ok(pushed)
}

/// [`pushed`] before its facts, `Missing` when any element's cast is missing,
/// since PostgreSQL resolves every element's cast before it runs one, unless
/// it refuses an earlier element while it reads it or its untyped literal.
fn pushed_elements<C: Context>(
    state: &mut State<'_, C>,
    written: &Expr,
    array: &Array,
    base: &Type<C::Type>,
    element: &Type<C::Type>,
) -> Result<Pushed<C::Type>, C::Error> {
    let mut readings = Vec::with_capacity(array.elem.len());
    let mut multidimensional = false;
    let mut resolved = true;
    // A refusal recorded before the constructor leaves no order to read.
    let refused_before = state.parsing.refused;
    for item in &array.elem {
        if let Expr::Array(inner) = syntax::unnest(item) {
            multidimensional = true;
            match pushed(state, item, inner, base, element)? {
                Pushed::Cast(reading) => readings.push((true, reading)),
                Pushed::Unresolved => resolved = false,
                refusal @ (Pushed::Missing(_) | Pushed::Refused(_)) => return Ok(refusal),
            }
        } else {
            let reading = forward(state, item)?;
            if state.parsing.refused && !refused_before {
                return Ok(Pushed::Refused(reading));
            }
            multidimensional |= reading.scalar(state.context).is_array();
            readings.push((false, reading));
        }
    }
    let target = if multidimensional { base } else { element };
    let unknown = Type::Builtin(BuiltinType::Unknown);
    let mut plans = Vec::with_capacity(readings.len());
    let mut elements = Vec::with_capacity(readings.len());
    for (nested, reading) in readings {
        if nested {
            plans.push(None);
            elements.push(reading);
            continue;
        }
        let source = match reading.ty() {
            Some(source) => Some(source),
            None if reading.is_always_null() => Some(&unknown),
            None => None,
        };
        let resolution = match source {
            Some(source) => state.context.explicit_coercion(source, target)?,
            None => CastResolution::Unresolved,
        };
        let plan = match resolution {
            CastResolution::Missing => {
                return Ok(Pushed::Missing(crate::refusal::missing_cast(
                    source,
                    Some(target),
                    state.context,
                )));
            }
            // Only a later missing cast can still decide the reading.
            _ if !resolved => continue,
            resolution if reading.always_raises() => {
                // A raising element keeps its error only where its cast
                // exists.
                let errors = if matches!(resolution, CastResolution::Coercion(_)) {
                    reading.errors()
                } else {
                    Raises::Any.into()
                };
                plans.push(None);
                elements.push(Evaluation::failing(Some(target.clone()), errors));
                continue;
            }
            CastResolution::Coercion(plan) => plan,
            CastResolution::Unresolved => {
                resolved = false;
                continue;
            }
        };
        if state.facts.is_some() {
            state.volatility =
                state.volatility.max(crate::coercion_volatility(state.context, &plan)?);
        }
        let coerced = state.coerce(reading, &plan, true)?;
        if state.parsing.refused && !refused_before {
            return Ok(Pushed::Refused(coerced));
        }
        elements.push(coerced);
        plans.push((!plan.steps.is_empty()).then_some(plan));
    }
    if !resolved {
        return Ok(Pushed::Unresolved);
    }
    if let Some(facts) = state.facts.as_mut() {
        facts.pushed_casts.push((super::facts::address(syntax::unnest(written)), plans));
    }
    let collation = state.derived_collation(&elements);
    Ok(Pushed::Cast(finish(
        &elements,
        Some(base.clone()),
        Errors::default(),
        collation,
        state.context,
    )))
}

/// The finished evaluation of the listed `elements` of `array_type` under
/// the `collation` they derive, multidimensional when an element is an
/// array, impossible when one is, and carrying the elements' raise.
fn finish<C: Context>(
    elements: &[Evaluation<C::Type>],
    array_type: Option<Type<C::Type>>,
    raises: Errors,
    collation: Derived,
    context: &C,
) -> Evaluation<C::Type> {
    if elements.iter().any(|element| element.scalar(context).is_array()) {
        return multidimensional(elements, context)
            .with_type(array_type)
            .with_derived_collation(collation, context);
    }
    if elements.iter().any(Evaluation::is_impossible) {
        return Evaluation::impossible(array_type);
    }
    Evaluation::reading(
        array_type,
        false,
        elements.iter().map(Evaluation::errors).fold(raises, |joined, errors| joined | errors),
        element_choices(elements),
    )
    .with_derived_collation(collation, context)
}

/// The arrays the elements make, one per choice of a value or a `NULL` for
/// each element, unlisted for an element of unlisted values or past
/// [`ARRAY_LISTING`] arrays.
fn element_choices<H: Clone + Ord + core::fmt::Debug>(elements: &[Evaluation<H>]) -> Values {
    let mut arrays: Vec<Vec<Option<PgValue>>> = vec![Vec::new()];
    for element in elements {
        let Values::Listed(listed) = element.values() else {
            return Values::Unlisted(Unlisted::any());
        };
        let mut choices: Vec<Option<PgValue>> = listed.iter().cloned().map(Some).collect();
        if element.may_be_null() {
            choices.push(None);
        }
        if arrays.len().saturating_mul(choices.len()) > ARRAY_LISTING {
            return Values::Unlisted(Unlisted::any());
        }
        arrays = arrays
            .iter()
            .flat_map(|prefix| {
                choices.iter().map(move |choice| {
                    let mut next = prefix.clone();
                    next.push(choice.clone());
                    next
                })
            })
            .collect();
    }
    Values::Listed(arrays.into_iter().map(|array| PgValue::Array(PgArray::new(array))).collect())
}

/// `ARRAY[...]` of sub-arrays, folded when every sub-array is one constant
/// and raising when their dimensions differ.
pub(super) fn multidimensional<C: Context>(
    elements: &[Evaluation<C::Type>],
    context: &C,
) -> Evaluation<C::Type> {
    let mut ty = None;
    let mut refused = false;
    for element in elements {
        let (joined, refusing) = joined_type(ty.as_ref(), element.ty(), context);
        ty = joined;
        // PostgreSQL matches no sub-array with a scalar element.
        refused |= refusing || !(element.scalar(context).is_array() || element.ty().is_none());
    }
    if refused || !ty.as_ref().is_some_and(|ty| ty.scalar(context).is_array()) {
        return Evaluation::raising(ty, None);
    }
    let read: Vec<Evaluation<C::Type>>;
    let elements = match &ty {
        Some(target) if elements.iter().any(|element| element.ty() != Some(target)) => {
            read = elements
                .iter()
                .map(|element| {
                    string_converted(element, target, context).unwrap_or_else(|| element.clone())
                })
                .collect();
            read.as_slice()
        }
        _ => elements,
    };
    let raises: Errors = elements.iter().map(Evaluation::errors).collect();
    let constants: Option<Vec<&PgArray>> = elements
        .iter()
        .map(|element| {
            match element.constant() {
                Some(PgValue::Array(array)) if !element.may_be_null() => Some(array),
                _ => None,
            }
        })
        .collect();
    let Some(constants) = constants else {
        // A `NULL` or a differing sub-array makes PostgreSQL raise.
        return Evaluation::new(ty, false, Raises::Any, Values::Unlisted(Unlisted::any()));
    };
    // PostgreSQL takes the dimensions of the first non-empty sub-array and
    // refuses them past `MAXDIM` before it compares the others.
    if let Some(dimensions) = constants
        .iter()
        .map(|array| array.dims().len())
        .find(|dimensions| *dimensions > 0)
        .filter(|dimensions| *dimensions >= MAX_DIMENSIONS)
    {
        let message = format!(
            "number of array dimensions ({}) exceeds the maximum allowed ({MAX_DIMENSIONS})",
            dimensions + 1
        );
        return Evaluation::failing(ty, Errors::worded(pg::PROGRAM_LIMIT_EXCEEDED, message));
    }
    let inner = constants[0].dims();
    if constants.iter().any(|array| array.dims() != inner) {
        let errors = Errors::worded(
            pg::ARRAY_SUBSCRIPT_ERROR,
            "multidimensional arrays must have array expressions with matching dimensions",
        );
        return Evaluation::failing(ty, errors);
    }
    let outer = u32::try_from(constants.len()).ok().and_then(|length| ArrayDim::new(1, length));
    let mut dims = Vec::with_capacity(inner.len() + 1);
    dims.extend(outer);
    dims.extend_from_slice(inner);
    let flat = constants.iter().flat_map(|array| array.elements().iter().cloned()).collect();
    match PgArray::with_dims(dims, flat) {
        Some(array) if !inner.is_empty() => {
            Evaluation::reading(
                ty,
                false,
                raises,
                Values::Listed(BTreeSet::from([PgValue::Array(array)])),
            )
        }
        _ => Evaluation::new(ty, false, Raises::Any, Values::Unlisted(Unlisted::any())),
    }
}

/// How `||` combines an array side with the other side.
#[derive(Clone, Copy)]
enum Concat {
    /// `array_cat`, two arrays.
    Cat,
    /// `array_append`, an element after the array.
    Append,
    /// `array_prepend`, an element before the array.
    Prepend,
}

/// `left || right` with an array side, as `array_cat`, `array_append` or
/// `array_prepend` reads it, `None` when neither side is an array.
pub(super) fn concat<C: Context>(
    left: &Evaluation<C::Type>,
    right: &Evaluation<C::Type>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let (array, other, left_array) = match (left.scalar(context), right.scalar(context)) {
        (ScalarType::Array, _) => (left, right, true),
        (_, ScalarType::Array) => (right, left, false),
        _ => return None,
    };
    let element = array.ty().and_then(|ty| ty.element(context));
    let untyped_null = other.is_untyped_null();
    // An untyped literal or `NULL` beside an array reads as an array of its
    // element type.
    let (form, other) = match other.scalar(context) {
        ScalarType::Array => (Concat::Cat, other.clone()),
        ScalarType::UnknownLiteral => {
            (Concat::Cat, super::fold::reinterpret_unknown(other.clone(), array.ty(), context))
        }
        _ if untyped_null => (Concat::Cat, Evaluation::null(array.ty().cloned())),
        _ if left_array => (Concat::Append, other.clone()),
        _ => (Concat::Prepend, other.clone()),
    };
    let other_element = match form {
        Concat::Cat => other.ty().and_then(|ty| ty.element(context)),
        Concat::Append | Concat::Prepend => other.ty().cloned(),
    };
    let (first, second) = if left_array {
        (element.as_ref(), other_element.as_ref())
    } else {
        (other_element.as_ref(), element.as_ref())
    };
    let (joined, refused) = joined_type(first, second, context);
    let ty = if joined.as_ref() == element.as_ref() {
        array.ty().cloned()
    } else {
        joined.as_ref().and_then(|ty| ty.array(context))
    }
    .map(|ty| unmodified(&ty, context));
    let open_types =
        element.as_ref().map_or(ScalarType::Unknown, |ty| ty.scalar(context)).is_unmodelled()
            || other_element
                .as_ref()
                .map_or(ScalarType::Unknown, |ty| ty.scalar(context))
                .is_unmodelled();
    // Two string types always join.
    let strings = [&element, &other_element]
        .into_iter()
        .all(|ty| ty.as_ref().is_some_and(|ty| string_type(ty, context).is_some()));
    let open_types = open_types && !strings;
    if refused && !open_types {
        // PostgreSQL has no `||` between the two types.
        return Some(Evaluation::raising(ty, Some(pg::UNDEFINED_FUNCTION)));
    }
    let raises = array.errors() | other.errors() | Raises::Any.when(open_types);
    // Both sides are read under the common element type.
    let element = ty.as_ref().and_then(|ty| ty.element(context));
    let read = |side: &Evaluation<C::Type>| {
        let target = if side.scalar(context).is_array() { &ty } else { &element };
        string_converted(side, target.as_ref()?, context)
    };
    let read_array = read(array);
    let array = read_array.as_ref().unwrap_or(array);
    let other = read(&other).unwrap_or(other);
    let (left, right) = if left_array { (array, &other) } else { (&other, array) };
    // `array_cat` is `NULL` only for two `NULL`s, and the other two never.
    let null = matches!(form, Concat::Cat) && left.may_be_null() && right.may_be_null();
    if open_types {
        return Some(Evaluation::reading(ty, null, raises, Values::Unlisted(Unlisted::any())));
    }
    let collation =
        TextRules::resolved(left.collation(), right.collation()).unwrap_or(TextRules::UNKNOWN);
    Some(
        match listed_pairs(left, right) {
            Some(pairs) => {
                let mut values = BTreeSet::new();
                let mut folds_raise = false;
                let mut open = false;
                for (left, right) in pairs {
                    match combine(form, left, right) {
                        Fold::Value(Some(array)) => {
                            values.insert(PgValue::Array(array));
                        }
                        Fold::Value(None) => {}
                        Fold::Raises => folds_raise = true,
                        // A multidimensional array may refuse the other side.
                        Fold::Open => {
                            open = true;
                            folds_raise = true;
                        }
                    }
                }
                let values =
                    if open { Values::Unlisted(Unlisted::any()) } else { Values::Listed(values) };
                Evaluation::reading(ty, null, raises | Raises::Any.when(folds_raise), values)
            }
            // A multidimensional array may refuse an element.
            None => Evaluation::new(ty, null, Raises::Any, Values::Unlisted(Unlisted::any())),
        }
        .with_collation(collation),
    )
}

/// Every pair of a listed value or `NULL` of `left` with one of `right`,
/// `None` for an unlisted side or past [`ARRAY_LISTING`] pairs.
fn listed_pairs<'a, H: Clone + Ord + core::fmt::Debug>(
    left: &'a Evaluation<H>,
    right: &'a Evaluation<H>,
) -> Option<Vec<(Option<&'a PgValue>, Option<&'a PgValue>)>> {
    let choices = |side: &'a Evaluation<H>| -> Option<Vec<Option<&'a PgValue>>> {
        let Values::Listed(listed) = side.values() else { return None };
        let mut choices: Vec<Option<&PgValue>> = listed.iter().map(Some).collect();
        if side.may_be_null() {
            choices.push(None);
        }
        Some(choices)
    };
    let (lefts, rights) = (choices(left)?, choices(right)?);
    if lefts.len().saturating_mul(rights.len()) > ARRAY_LISTING {
        return None;
    }
    Some(lefts.iter().flat_map(|l| rights.iter().map(move |r| (*l, *r))).collect())
}

/// The result of one `||` over constants.
enum Fold {
    /// The array, or `NULL`.
    Value(Option<PgArray>),
    /// PostgreSQL raises.
    Raises,
    /// The evaluator does not fold it.
    Open,
}

/// A constant or `NULL` operand of `||`.
enum Side<'a> {
    /// An array, or `NULL`.
    Array(Option<&'a PgArray>),
    /// A value that is not an array.
    Scalar,
}

impl<'a> Side<'a> {
    /// The side a constant or `NULL` operand makes.
    fn of(value: Option<&'a PgValue>) -> Self {
        match value {
            Some(PgValue::Array(array)) => Side::Array(Some(array)),
            None => Side::Array(None),
            Some(_) => Side::Scalar,
        }
    }
}

/// One `||` of `form` over a left and a right constant or `NULL`.
fn combine(form: Concat, left: Option<&PgValue>, right: Option<&PgValue>) -> Fold {
    match (form, Side::of(left), Side::of(right)) {
        (Concat::Cat, Side::Array(left), Side::Array(right)) => cat(left, right),
        (Concat::Append, Side::Array(array), _) => with_element(array, right.cloned(), false),
        (Concat::Prepend, _, Side::Array(array)) => with_element(array, left.cloned(), true),
        _ => Fold::Open,
    }
}

/// `array_cat` of two one-dimensional arrays or `NULL`s, keeping the left
/// array's lower bound, and open for a multidimensional array.
fn cat(left: Option<&PgArray>, right: Option<&PgArray>) -> Fold {
    let (left, right) = match (left, right) {
        (None, None) => return Fold::Value(None),
        (Some(array), None) | (None, Some(array)) => return Fold::Value(Some(array.clone())),
        (Some(left), Some(right)) => (left, right),
    };
    if left.dims().is_empty() {
        return Fold::Value(Some(right.clone()));
    }
    if right.dims().is_empty() {
        return Fold::Value(Some(left.clone()));
    }
    let ([left_dim], [_]) = (left.dims(), right.dims()) else { return Fold::Open };
    let elements = left.elements().iter().chain(right.elements()).cloned().collect::<Vec<_>>();
    resized(left_dim.lower(), elements)
}

/// `array_append`, or `array_prepend` when `before`, of `element` to a
/// one-dimensional array or `NULL`, keeping the array's lower bound.
fn with_element(array: Option<&PgArray>, element: Option<PgValue>, before: bool) -> Fold {
    let Some(array) = array.filter(|array| !array.dims().is_empty()) else {
        return Fold::Value(Some(PgArray::new(vec![element])));
    };
    let [dim] = array.dims() else {
        // PostgreSQL appends only to an empty or one-dimensional array.
        return Fold::Raises;
    };
    // `array_prepend` computes the bound before the first, which overflows
    // below `i32::MIN`.
    if before && dim.lower() == i32::MIN {
        return Fold::Raises;
    }
    let mut elements = Vec::with_capacity(array.elements().len() + 1);
    if before {
        elements.push(element.clone());
    }
    elements.extend(array.elements().iter().cloned());
    if !before {
        elements.push(element);
    }
    resized(dim.lower(), elements)
}

/// A one-dimensional array of `elements` from `lower`, raising past the
/// bounds PostgreSQL holds.
fn resized(lower: i32, elements: Vec<Option<PgValue>>) -> Fold {
    let dim = u32::try_from(elements.len()).ok().and_then(|length| ArrayDim::new(lower, length));
    match dim.and_then(|dim| PgArray::with_dims(vec![dim], elements)) {
        Some(array) => Fold::Value(Some(array)),
        None => Fold::Raises,
    }
}

#[cfg(test)]
mod tests {
    use alloc::string::ToString;

    use sql_values::postgres::{BuiltinType, PgValue};

    use crate::{
        Raises,
        domain::{Evaluation, Unlisted, Values},
        scalar::Type,
        test_context::{ColumnContext, read},
    };

    fn printed(sql: &str) -> Option<alloc::string::String> {
        read(ColumnContext::new(), sql).constant().map(ToString::to_string)
    }

    fn truth(sql: &str) -> Option<PgValue> {
        read(ColumnContext::new(), sql).constant().cloned()
    }

    /// An array is a value of its own, `NULL` only as a whole.
    #[test]
    fn an_array_is_a_value_of_its_own() {
        assert_eq!(printed("ARRAY['a']").as_deref(), Some("{a}"));
        assert_eq!(printed("ARRAY[1, NULL]").as_deref(), Some("{1,NULL}"));
        assert_eq!(printed("ARRAY[[1, 2], [3, 4]]").as_deref(), Some("{{1,2},{3,4}}"));
        assert_eq!(truth("ARRAY[NULL::int] IS NULL"), Some(PgValue::Boolean(false)));
        assert_eq!(truth("(NULL::int[]) IS NULL"), Some(PgValue::Boolean(true)));
        assert!(read(ColumnContext::new(), "ARRAY[]").always_raises());
        assert_eq!(printed("ARRAY[]::int[]").as_deref(), Some("{}"));
        assert!(read(ColumnContext::new(), "ARRAY[ARRAY[1, 2], ARRAY[3]]").always_raises());
    }

    /// A cast reads text through `array_in` and casts an array element by
    /// element.
    #[test]
    fn an_array_cast_reads_text_and_casts_elements() {
        assert_eq!(printed("'{1,2}'::int[]").as_deref(), Some("{1,2}"));
        assert!(read(ColumnContext::new(), "'{a}'::int[]").always_raises());
        assert_eq!(printed("ARRAY['abc', 'de']::varchar(2)[]").as_deref(), Some("{ab,de}"));
        assert_eq!(printed("ARRAY[1, 2]::text").as_deref(), Some("{1,2}"));
        assert!(read(ColumnContext::new(), "1::int[]").always_raises());
    }

    /// `||` concatenates, appends and prepends as PostgreSQL does.
    #[test]
    fn concatenation_follows_the_array_functions() {
        assert_eq!(printed("'' || 7 || ARRAY['1']").as_deref(), Some("{7,1}"));
        assert_eq!(printed("ARRAY[1] || 2").as_deref(), Some("{1,2}"));
        assert_eq!(printed("ARRAY[1] || '{2,3}'").as_deref(), Some("{1,2,3}"));
        assert_eq!(printed("ARRAY[1] || NULL").as_deref(), Some("{1}"));
        assert_eq!(printed("NULL::int[] || 2").as_deref(), Some("{2}"));
        assert_eq!(printed("'[0:1]={1,2}'::int[] || ARRAY[3]").as_deref(), Some("[0:2]={1,2,3}"));
        assert!(read(ColumnContext::new(), "ARRAY[1] || 'x'").always_raises());
        assert!(read(ColumnContext::new(), "ARRAY[1] || ARRAY['a']").always_raises());
        assert!(read(ColumnContext::new(), "ARRAY[[1, 2]] || 3").always_raises());
    }

    /// A cast of `ARRAY[...]` reads each element as the cast's element type.
    #[test]
    fn a_cast_constructor_types_its_elements() {
        assert_eq!(printed("ARRAY[1, 'x']::varchar(1)[]").as_deref(), Some("{1,x}"));
        assert_eq!(printed("ARRAY[[1, 2], [3, 4]]::text[]").as_deref(), Some("{{1,2},{3,4}}"));
    }

    /// Arrays join under the common type of their elements, a text array may
    /// be a `varchar` array PostgreSQL never compares with a `text` array,
    /// and a multidimensional or unmodelled side may refuse `||`.
    #[test]
    fn array_types_join_and_stay_open_where_unmodelled() {
        assert_eq!(printed("coalesce(NULL::int2[], ARRAY[5])").as_deref(), Some("{5}"));
        assert_eq!(printed("greatest(ARRAY[1]::int2[], ARRAY[2])").as_deref(), Some("{2}"));
        assert!(read(ColumnContext::new(), "ARRAY['a']::varchar(1)[] = ARRAY['a']").may_raise());
        assert!(
            read(ColumnContext::new(), "nullif(ARRAY['a'], ARRAY['a']::varchar(1)[])").may_raise()
        );
        assert!(read(ColumnContext::new(), "'{{1,2},{3,4}}'::int[] || '{9}'").may_raise());
        assert!(!read(ColumnContext::new(), "'a'::char(2) || ARRAY['b']").always_raises());
    }

    /// Arrays compare with arrays of their element type, by value.
    #[test]
    fn arrays_compare_by_value() {
        assert_eq!(truth("ARRAY[1, 2] < ARRAY[1, 3]"), Some(PgValue::Boolean(true)));
        assert_eq!(truth("ARRAY[1, 2] = ARRAY[2, 1]"), Some(PgValue::Boolean(false)));
        assert_eq!(truth("'[0:0]={1}'::int[] = '{1}'::int[]"), Some(PgValue::Boolean(false)));
        assert!(read(ColumnContext::new(), "ARRAY[1] = ARRAY['1']").always_raises());
        assert!(read(ColumnContext::new(), "ARRAY[1] = ARRAY[1]::bigint[]").always_raises());
    }

    /// PostgreSQL refuses an array where it takes a scalar.
    #[test]
    fn an_array_in_a_scalar_position_raises() {
        for sql in [
            "CASE WHEN ARRAY[1] THEN 1 END",
            "NOT ARRAY[1]",
            "1 BETWEEN ARRAY[1] AND 2",
            "ARRAY[1] = 1",
            "ARRAY[1] + 1",
            "ARRAY[1] IN (1, 2)",
        ] {
            assert!(read(ColumnContext::new(), sql).always_raises(), "{sql}");
        }
    }

    /// `ANY` reads each array a row may hold, and an untyped literal as an
    /// array of the value's type.
    #[test]
    fn any_reads_whole_arrays() {
        assert_eq!(truth("5 = ANY ('{1,5}'::int[])"), Some(PgValue::Boolean(true)));
        assert_eq!(truth("5 = ANY ('{1,2}')"), Some(PgValue::Boolean(false)));
        assert!(read(ColumnContext::new(), "5 = ANY ('x')").always_raises());
        assert!(read(ColumnContext::new(), "5 = ANY (NULL::int[])").is_always_null());
        let column = Evaluation::new(
            Type::Builtin(BuiltinType::Integer),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let context = ColumnContext::new().with_column("i", column);
        assert!(read(context, "i = ANY ('{1,2}'::text[])").may_raise());
    }

    /// `ANY` over a multidimensional constructor reads every element.
    #[test]
    fn any_reads_every_element_of_a_multidimensional_constructor() {
        assert_eq!(truth("5 = ANY (ARRAY[[1, 2], [3, 5]])"), Some(PgValue::Boolean(true)));
        assert_eq!(truth("4 = ANY (ARRAY[[1, 2], [3, 5]])"), Some(PgValue::Boolean(false)));
    }

    fn int_array() -> Option<Type> {
        Type::Builtin(BuiltinType::Integer).array(&ColumnContext::new())
    }

    /// An impossible element makes an impossible array, and an `ANY` over an
    /// impossible array is impossible.
    #[test]
    fn an_impossible_element_or_array_is_impossible() {
        let x = || {
            ColumnContext::new()
                .with_column("x", Evaluation::impossible(Type::Builtin(BuiltinType::Integer)))
                .with_column("a", Evaluation::impossible(int_array()))
        };
        assert!(read(x(), "ARRAY[x]").is_impossible());
        assert!(read(x(), "ARRAY[x]::int8[]").is_impossible());
        assert!(read(x(), "1 = ANY (a)").is_impossible());
    }

    /// Elements of many listed values, or operands of many arrays, leave the
    /// arrays unlisted past the listing bound.
    #[test]
    fn many_listed_choices_read_as_unlisted() {
        let values: alloc::collections::BTreeSet<PgValue> = (0..9).map(PgValue::Integer).collect();
        let int4 = Type::Builtin(BuiltinType::Integer);
        let context = || {
            ColumnContext::new().with_column(
                "x",
                Evaluation::new(int4.clone(), false, Raises::Never, Values::Listed(values.clone())),
            )
        };
        assert!(matches!(read(context(), "ARRAY[x, x]").values(), Values::Unlisted(_)));
        let concat = read(context(), "ARRAY[x] || ARRAY[x]");
        assert!(matches!(concat.values(), Values::Unlisted(_)) && concat.may_raise());
        let unlisted = ColumnContext::new().with_column(
            "a",
            Evaluation::new(int_array(), true, Raises::Never, Values::Unlisted(Unlisted::any())),
        );
        assert!(matches!(read(unlisted, "a || ARRAY[1]").values(), Values::Unlisted(_)));
    }

    /// Sub-arrays fold when constant and alike, raise beside a scalar, and
    /// stay open when unlisted or empty.
    #[test]
    fn sub_arrays_fold_raise_or_stay_open() {
        assert!(read(ColumnContext::new(), "ARRAY[ARRAY[1], 2]").always_raises());
        let context = ColumnContext::new().with_column(
            "i",
            Evaluation::new(
                Type::Builtin(BuiltinType::Integer),
                true,
                Raises::Never,
                Values::Unlisted(Unlisted::any()),
            ),
        );
        let open = read(context, "ARRAY[ARRAY[i], ARRAY[1]]");
        assert!(open.may_raise() && matches!(open.values(), Values::Unlisted(_)));
        let empty = read(ColumnContext::new(), "ARRAY[ARRAY[]::int[], ARRAY[]::int[]]");
        assert!(matches!(empty.values(), Values::Unlisted(_)));
        assert_eq!(truth("5 = ANY (ARRAY[[1, NULL], [2, 5]])"), Some(PgValue::Boolean(true)));
    }

    /// `NULL` and empty arrays concatenate as `array_cat` does, and a bound
    /// past `i32` raises.
    #[test]
    fn null_empty_and_bound_concatenations() {
        assert!(read(ColumnContext::new(), "NULL::int[] || NULL::int[]").is_always_null());
        assert_eq!(printed("'{}'::int[] || ARRAY[1]").as_deref(), Some("{1}"));
        assert_eq!(printed("ARRAY[1] || '{}'::int[]").as_deref(), Some("{1}"));
        assert!(
            read(ColumnContext::new(), "'[2147483645:2147483646]={1,2}'::int[] || 3")
                .always_raises()
        );
        assert!(
            read(ColumnContext::new(), "0 || '[-2147483648:-2147483647]={1,2}'::int[]")
                .always_raises()
        );
        let (left, right) = (PgValue::Integer(1), None);
        assert!(matches!(
            super::combine(super::Concat::Cat, Some(&left), right),
            super::Fold::Open
        ));
    }

    /// Untyped literals on both sides of `ANY` read as `text`, and a text
    /// array orders only under a byte collation.
    #[test]
    fn untyped_any_and_text_array_order() {
        assert_eq!(truth("'a' = ANY ('{a}')"), Some(PgValue::Boolean(true)));
        let ordered = read(ColumnContext::new(), "ARRAY['a'] < ARRAY['b']");
        assert!(ordered.may_be_true() && ordered.may_be_false());
        let generic =
            crate::test_context::read_default(ColumnContext::new(), "ARRAY[1] = ARRAY[2]");
        assert!(!generic.may_raise());
    }

    /// An array casts to text through its output, which a date element
    /// leaves to `DateStyle`, and to no scalar type.
    #[test]
    fn an_array_casts_to_text_alone() {
        assert_eq!(printed("ARRAY[1, 2]::text").as_deref(), Some("{1,2}"));
        let dated = read(ColumnContext::new(), "ARRAY[DATE '2020-01-01']::text");
        assert!(dated.constant().is_none() && !dated.always_raises());
        assert!(read(ColumnContext::new(), "ARRAY[1]::int").always_raises());
    }

    /// Element modifiers apply to every element, and a refused modifier
    /// raises.
    #[test]
    fn element_modifiers_apply_to_every_element() {
        assert_eq!(printed("'{1.25}'::numeric(3,1)[]").as_deref(), Some("{1.3}"));
        assert!(read(ColumnContext::new(), "'{1}'::numeric(0)[]").always_raises());
        assert_eq!(
            printed("'{\"2020-01-01 10:00:00.6\"}'::timestamp(0)[]").as_deref(),
            Some("{\"2020-01-01 10:00:01\"}")
        );
        // Each answer is PostgreSQL 18.7's.
        assert_eq!(printed("'{1.5}'::float8[]").as_deref(), Some("{1.5}"));
        let resolved = read(ColumnContext::new(), "ARRAY[1.5]::float8[] = '{1}'");
        assert!(!resolved.may_be_true() && resolved.may_be_false());
    }
}
