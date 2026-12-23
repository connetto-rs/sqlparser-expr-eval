//! Execution of catalog conversion plans.

use alloc::{collections::BTreeSet, vec::Vec};

use sql_values::postgres::{PgArray, PgValue};
use sqlstate::pg;

use crate::{
    CastDescription, Coercion, CoercionStep, Context, Evaluation, NullInput, Raises, Type,
    Unlisted, Values,
    forward::fold::read_unknown,
    raises::Parsing,
    scalar::{self, Cast, ScalarType},
};

/// Applies the conversions selected by the catalog. The result carries what
/// PostgreSQL raises while it parses `value`, then what it raises reading an
/// untyped literal as the type a [`CoercionStep::LiteralInput`] names.
///
/// # Errors
/// Returns a catalog description or domain check error.
pub fn coerce<C: Context>(
    context: &mut C,
    mut value: Evaluation<C::Type>,
    coercion: &Coercion<C::Cast, C::Type>,
) -> Result<Evaluation<C::Type>, C::Error> {
    let parsing = value.take_parsing();
    let (converted, literal) = read(context, value, coercion, false)?;
    Ok(converted.with_parsing(parsing.then(literal)))
}

pub(crate) fn apply<C: Context>(
    context: &mut C,
    value: Evaluation<C::Type>,
    coercion: &Coercion<C::Cast, C::Type>,
    explicit: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    Ok(read(context, value, coercion, explicit)?.0)
}

/// [`apply`] with what reading an untyped literal through its type's input
/// function raises, which PostgreSQL raises while it parses the expression,
/// before the modifier and the domain checks run.
pub(crate) fn read<C: Context>(
    context: &mut C,
    mut value: Evaluation<C::Type>,
    coercion: &Coercion<C::Cast, C::Type>,
    explicit: bool,
) -> Result<(Evaluation<C::Type>, Parsing), C::Error> {
    let mut parsing = Parsing::default();
    for step in &coercion.steps {
        value = match step {
            CoercionStep::LiteralInput { type_name } => {
                let input = if value.scalar(context) == ScalarType::UnknownLiteral {
                    let (input, read) = read_unknown(value, Some(type_name), context);
                    parsing = parsing.then(read);
                    input
                } else {
                    value
                };
                let parsed = convert(context, input, type_name, explicit);
                input_checks(context, parsed, type_name)?
            }
            CoercionStep::AutomaticInOut { target } => {
                let text = convert(
                    context,
                    value,
                    &Type::Builtin(sql_values::postgres::BuiltinType::Text),
                    explicit,
                );
                convert(context, text, target, explicit)
            }
            CoercionStep::DomainToBase { base } => value.with_type(base.clone()),
            CoercionStep::Relabel(handle) => {
                match context.cast(handle, None)? {
                    Some(CastDescription::Builtin { target, .. }) => {
                        value.with_type(Type::Builtin(target))
                    }
                    Some(CastDescription::Function { function, .. }) => {
                        let target = context.function(&function)?.and_then(|callee| callee.returns);
                        value.with_type(target)
                    }
                    None => Evaluation::unknown(coercion.target.clone()),
                }
            }
            CoercionStep::Function(handle)
            | CoercionStep::InOut(handle)
            | CoercionStep::LengthCoercion { cast: handle, .. } => {
                match context.cast(
                    handle,
                    match step {
                        CoercionStep::LengthCoercion { typmod, .. } => Some(*typmod),
                        _ => None,
                    },
                )? {
                    Some(CastDescription::Builtin { source, target }) => {
                        let input = value.with_type(Type::Builtin(source));
                        let input = if matches!(step, CoercionStep::InOut(_)) {
                            convert(
                                context,
                                input,
                                &Type::Builtin(sql_values::postgres::BuiltinType::Text),
                                explicit,
                            )
                        } else {
                            input
                        };
                        convert(context, input, &Type::Builtin(target), explicit)
                    }
                    Some(CastDescription::Function { function, arity }) => {
                        let modifier = match step {
                            CoercionStep::LengthCoercion { typmod, .. } => *typmod,
                            _ => -1,
                        };
                        function_value(context, value, &function, arity, modifier, explicit)?
                    }
                    None => Evaluation::unknown(coercion.target.clone()),
                }
            }
            CoercionStep::DomainCheck { domain } => check_domain(context, domain, value)?,
            CoercionStep::Array { element } => {
                array(context, &value, &coercion.target, |context, input| {
                    apply(context, input, element, explicit)
                })?
            }
            CoercionStep::RecordToComposite
            | CoercionStep::CompositeToRecord
            | CoercionStep::Inherited => {
                value
                    .with_type(coercion.target.clone())
                    .with_values(Values::Unlisted(Unlisted::any()))
            }
        };
    }
    Ok((value.with_type(coercion.target.clone()), parsing))
}

fn check_domain<C: Context>(
    context: &mut C,
    domain: &C::Type,
    value: Evaluation<C::Type>,
) -> Result<Evaluation<C::Type>, C::Error> {
    let raises = value.errors();
    let checked =
        if context.cast_checks(domain)? { context.checked_cast(domain, value)? } else { value };
    let raises = raises | checked.errors();
    Ok(checked.with_type(Type::Catalog(domain.clone())).with_errors(raises))
}

fn has_domain_input<C: Context>(context: &C, target: &Type<C::Type>) -> bool {
    if let Type::Catalog(handle) = target
        && context.domain_base(handle).is_some()
    {
        return true;
    }
    target.element(context).is_some_and(|element| has_domain_input(context, &element))
}

fn input_checks<C: Context>(
    context: &mut C,
    mut value: Evaluation<C::Type>,
    target: &Type<C::Type>,
) -> Result<Evaluation<C::Type>, C::Error> {
    let element = target.element(context);
    let is_array = element.is_some();
    if let Some(element) = element
        && has_domain_input(context, &element)
    {
        value = array(context, &value, target, |context, input| {
            input_checks(context, input, &element)
        })?;
    }
    if let Type::Catalog(handle) = target
        && (!is_array || context.domain_base(handle).is_some())
    {
        value = check_domain(context, handle, value)?;
    }
    Ok(value)
}

fn function_value<C: Context>(
    context: &mut C,
    value: Evaluation<C::Type>,
    function: &C::Function,
    arity: crate::CastFunctionArity,
    modifier: i32,
    explicit: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    let Some(callee) = context.function(function)? else {
        return Ok(Evaluation::unknown(None));
    };
    let raises = value.errors();
    if callee.null_input == NullInput::Strict && value.is_always_null() {
        return Ok(Evaluation::null(callee.returns).with_errors(raises));
    }
    let input_null = callee.null_input.nulls_at(0) && value.may_be_null();
    if callee.volatility == crate::Volatility::Immutable {
        let mut arguments = [value, Evaluation::null(None), Evaluation::null(None)];
        if arity.argument_count() >= 2 {
            arguments[1] = Evaluation::known(
                PgValue::Integer(i64::from(modifier)),
                Type::Builtin(sql_values::postgres::BuiltinType::Integer),
            );
        }
        if arity.argument_count() == 3 {
            arguments[2] = Evaluation::known(
                PgValue::Boolean(explicit),
                Type::Builtin(sql_values::postgres::BuiltinType::Boolean),
            );
        }
        if let Some(result) =
            context.evaluate_body(&callee, &arguments[..arity.argument_count()])?
        {
            let null = result.may_be_null() || input_null;
            let raises = raises | result.errors();
            return Ok(result.with_null(null).with_errors(raises));
        }
    }
    let null = input_null || callee.nulls_on_non_null_arguments(arity.argument_count());
    Ok(Evaluation::reading(
        callee.returns,
        null,
        raises | Raises::Any.when(callee.error),
        Values::Unlisted(Unlisted::any()),
    ))
}

pub(crate) fn convert<C: Context>(
    context: &C,
    value: Evaluation<C::Type>,
    target: &Type<C::Type>,
    explicit: bool,
) -> Evaluation<C::Type> {
    use sql_values::postgres::BuiltinType;
    if value.ty() == Some(target) {
        return value;
    }
    if matches!(target, Type::Builtin(BuiltinType::Text | BuiltinType::Varchar(None)))
        && matches!(
            value.ty(),
            Some(Type::Builtin(BuiltinType::Unknown | BuiltinType::Text | BuiltinType::Varchar(_)))
        )
        && match value.values() {
            Values::Listed(values) => values.iter().all(|datum| matches!(datum, PgValue::Text(_))),
            Values::Unlisted(_) => !matches!(value.ty(), Some(Type::Builtin(BuiltinType::Unknown))),
        }
    {
        return value.with_type(target.clone());
    }
    let too_long = Raises::Only(pg::STRING_DATA_RIGHT_TRUNCATION);
    let modifier_raises = match scalar::cast_target(Some(target), context) {
        Some(
            sql_values::postgres::BuiltinType::Varchar(Some(_))
            | sql_values::postgres::BuiltinType::Bpchar(Some(_)),
        ) => too_long.when(!explicit),
        Some(sql_values::postgres::BuiltinType::Numeric(Some(modifier))) => {
            Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE)
                .when(crate::postgres::numeric_typmod_raises(&value, modifier))
        }
        _ => Raises::Never,
    };
    let unsafe_raises = modifier_raises
        | Raises::Any.when(crate::postgres::cast_raises(&value, Some(target), context));
    let Values::Listed(values) = value.values() else {
        return Evaluation::reading(
            target.clone(),
            value.may_be_null(),
            value.errors() | unsafe_raises,
            Values::Unlisted(Unlisted::any()),
        )
        .with_collation(value.collation());
    };
    let mut converted = BTreeSet::new();
    let mut null = value.may_be_null();
    let mut raises = value.errors();
    let character_limit = match scalar::cast_target(Some(target), context) {
        Some(
            sql_values::postgres::BuiltinType::Varchar(Some(length))
            | sql_values::postgres::BuiltinType::Bpchar(Some(length)),
        ) => Some(length.get()),
        _ => None,
    };
    for datum in values {
        if !explicit && let Some(length) = character_limit {
            let text = match datum {
                PgValue::Text(text) => Some(text.as_str()),
                PgValue::Bpchar(text) => Some(text.as_text()),
                _ => None,
            };
            if text.is_some_and(|text| text.chars().skip(length).any(|character| character != ' '))
            {
                raises |= too_long;
                continue;
            }
        }
        match scalar::cast(datum, value.ty(), Some(target), context) {
            Cast::Folded(datum) => {
                converted.insert(datum);
            }
            Cast::Null => null = true,
            Cast::Raises(errors) => raises |= errors,
            cast @ (Cast::Unknown | Cast::Accepted) => {
                let unsafe_raises =
                    if cast == Cast::Unknown { unsafe_raises } else { Raises::Never };
                return Evaluation::reading(
                    target.clone(),
                    null,
                    raises | unsafe_raises,
                    Values::Unlisted(Unlisted::any()),
                )
                .with_collation(value.collation());
            }
        }
    }
    Evaluation::reading(target.clone(), null, raises, Values::Listed(converted))
        .with_collation(value.collation())
}

fn array<C: Context>(
    context: &mut C,
    value: &Evaluation<C::Type>,
    target: &Type<C::Type>,
    mut convert_element: impl FnMut(
        &mut C,
        Evaluation<C::Type>,
    ) -> Result<Evaluation<C::Type>, C::Error>,
) -> Result<Evaluation<C::Type>, C::Error> {
    let Values::Listed(values) = value.values() else {
        return Ok(Evaluation::unknown(target.clone()));
    };
    let source = value.ty().and_then(|identity| identity.element(context));
    let mut converted = BTreeSet::new();
    let mut raises = value.errors();
    for datum in values {
        let PgValue::Array(array) = datum else {
            return Ok(Evaluation::unknown(target.clone()));
        };
        let mut elements = Vec::with_capacity(array.elements().len());
        let mut possible = true;
        for datum in array.elements() {
            let input = match datum {
                Some(datum) => Evaluation::known(datum.clone(), source.clone()),
                None => Evaluation::null(source.clone()),
            };
            let output = convert_element(context, input)?;
            raises |= output.errors();
            if output.always_raises() {
                possible = false;
                break;
            }
            if output.is_always_null() {
                elements.push(None);
            } else if let Some(datum) = output.constant() {
                elements.push(Some(datum.clone()));
            } else {
                return Ok(Evaluation::unknown(target.clone()).with_errors(raises));
            }
        }
        if possible {
            converted
                .extend(PgArray::with_dims(array.dims().to_vec(), elements).map(PgValue::Array));
        }
    }
    Ok(Evaluation::reading(target.clone(), value.may_be_null(), raises, Values::Listed(converted))
        .with_collation(value.collation()))
}
