//! PostgreSQL's recognitions of calls by name, before the context is asked.

use alloc::{collections::BTreeSet, vec::Vec};
use core::cmp::Ordering;

use sql_values::postgres::{BuiltinType, PgValue, TimePrecision};
use sqlstate::pg;

use super::strings::{common_string, nullif_operands, string_converted, string_type, unmodified};
use crate::{
    Raises,
    context::Context,
    domain::{Evaluation, Unlisted, Values},
    forward::fold::{datetime_common, datetime_widened, datetime_widens, reinterpret_unknown},
    raises::{Errors, Parsing},
    scalar::{Collation, ScalarType, TextRules, Type, ValueOrder},
    support,
};

/// The display scales of finite numeric builtin results.
pub(crate) fn numeric_call_scale<C: Context>(
    builtin: crate::Builtin,
    arguments: &[Evaluation<C::Type>],
    evaluation: Evaluation<C::Type>,
    context: &C,
) -> Evaluation<C::Type> {
    use crate::{Builtin, Interval};
    if evaluation.scalar(context) != ScalarType::Numeric {
        return evaluation;
    }
    let scale = match (builtin, arguments) {
        (Builtin::Abs | Builtin::Sum | Builtin::Min | Builtin::Max, [argument]) => {
            argument.numeric_scale_range().clone()
        }
        (Builtin::Round | Builtin::Trunc | Builtin::Ceil | Builtin::Floor | Builtin::Sign, [_]) => {
            Interval::point(0)
        }
        (Builtin::Round | Builtin::Trunc, [_, places]) => {
            match places.constant_value() {
                Some(PgValue::Integer(places)) => {
                    Interval::point(u32::try_from((*places).clamp(0, 16_383)).unwrap_or(0))
                }
                _ => Interval::unbounded(),
            }
        }
        (Builtin::Mod, [left, right]) => {
            super::arithmetic::numeric_scale(
                &sqlparser::ast::BinaryOperator::Modulo,
                left.numeric_scale_range(),
                right.numeric_scale_range(),
            )
        }
        _ => Interval::unbounded(),
    };
    evaluation.with_numeric_scale(scale)
}

/// Whether `name` is one of `COALESCE`, `NULLIF`, `GREATEST` and `LEAST`,
/// which PostgreSQL evaluates as immutable expressions over their arguments.
pub(super) fn folds_by_name(name: &str) -> bool {
    matches!(name, "coalesce" | "nullif" | "greatest" | "least")
}

/// `COALESCE`, `NULLIF`, `GREATEST` and `LEAST`, recognised by name under
/// PostgreSQL before the context is asked.
pub(super) fn name_recognised<C: Context>(
    name: &str,
    argument_evaluations: &[Evaluation<C::Type>],
    raises: Errors,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    if !folds_by_name(name) {
        return None;
    }
    let first = argument_evaluations.first()?;
    // `NULLIF` compares its arguments through `=` while PostgreSQL parses
    // the call, where the others join theirs into a common type.
    let mut parsing = Parsing::default();
    if let ("nullif", [left, right]) = (name, argument_evaluations) {
        let equals = &sqlparser::ast::BinaryOperator::Eq;
        let compared = super::comparison::comparison(left.clone(), equals, right.clone(), context);
        if compared.parsing.refused {
            return Some(
                Evaluation::impossible(first.ty().cloned()).with_parsing(compared.parsing),
            );
        }
        parsing.unmodelled = compared.parsing.unmodelled;
    }
    let operands = match (name, argument_evaluations) {
        ("nullif", [left, right]) => nullif_operands(left, right, context),
        _ => None,
    };
    let Some((resolved, unsure)) = resolved_type(argument_evaluations, context) else {
        let sqlstate = unjoined(argument_evaluations, context);
        let construct = name.to_ascii_uppercase();
        let message =
            crate::refusal::common_type(&construct, argument_evaluations, sqlstate, context);
        return Some(Evaluation::refused(first.ty().cloned(), sqlstate, message));
    };
    let ty = match &operands {
        Some((left, _)) => Some(left.clone()),
        None if name == "nullif" => nullif_type(first, resolved, context),
        None => resolved,
    };
    // Every argument is read as the resolved type, and an untyped literal
    // its input function cannot read refuses the whole call while
    // PostgreSQL parses it.
    let coerced: Vec<Evaluation<C::Type>>;
    let arguments =
        if argument_evaluations.iter().any(|argument| converts(argument, ty.as_ref(), context)) {
            let compared = operands.as_ref().map(|(_, right)| right);
            coerced = argument_evaluations
                .iter()
                .enumerate()
                .map(|(position, argument)| {
                    let target = compared.filter(|_| position == 1).or(ty.as_ref());
                    coerce(argument, target, context)
                })
                .collect();
            let unreadable = argument_evaluations
                .iter()
                .zip(&coerced)
                .find(|(argument, coerced)| {
                    argument.scalar(context) == ScalarType::UnknownLiteral
                        && coerced.always_raises()
                })
                .map(|(_, coerced)| Parsing::refusing(coerced.errors()));
            if let Some(unreadable) = unreadable {
                return Some(Evaluation::impossible(ty).with_parsing(unreadable));
            }
            coerced.as_slice()
        } else {
            argument_evaluations
        };
    // `NULLIF` compares its arguments through `=`, which PostgreSQL has
    // between no `text` and `varchar` arrays, though the two join.
    let text_arrays = name == "nullif"
        && argument_evaluations.iter().all(|argument| {
            argument
                .ty()
                .and_then(|ty| ty.element(context))
                .is_some_and(|element| element.scalar(context).is_text())
        });
    let unordered = name != "coalesce" && unsettled_collation(argument_evaluations, context);
    let raises = arguments.iter().fold(
        raises
            | Raises::Any.when(unsure || text_arrays)
            | Raises::Only(pg::INDETERMINATE_COLLATION).when(unordered),
        |raises, argument| raises | argument.errors(),
    );
    let collation = Evaluation::derived_collation(arguments, context);
    match name {
        "nullif" => nullif(arguments, ty, raises, context),
        "coalesce" => Some(coalesce(arguments, ty, raises)),
        _ => Some(extremum(name == "least", arguments, ty, raises, context)),
    }
    .map(|evaluation| evaluation.with_parsing(parsing).with_derived_collation(collation, context))
}

/// Whether comparing the arguments may find no collation, as their implicit
/// ones conflict or one of them is unknown beside another.
fn unsettled_collation<C: Context>(arguments: &[Evaluation<C::Type>], context: &C) -> bool {
    let unknown = |rules: TextRules| rules.collation == Collation::Unknown;
    Evaluation::derived_collation(arguments, context)
        .rules
        .is_some_and(|rules| unknown(rules) && !rules.explicit)
        && arguments
            .iter()
            .any(|argument| argument.collatable(context) && !unknown(argument.collation()))
}

/// The type of a `NULLIF` over no two strings, whose `=` reads `first` as its
/// own type or as the `resolved` common one.
fn nullif_type<C: Context>(
    first: &Evaluation<C::Type>,
    resolved: Option<Type<C::Type>>,
    context: &C,
) -> Option<Type<C::Type>> {
    let own = first.scalar(context);
    let common = resolved.as_ref().map(|ty| ty.scalar(context));
    let keeps_own = matches!(own, ScalarType::Date | ScalarType::Integer(_))
        && common.is_some_and(|common| !matches!(common, ScalarType::Numeric | ScalarType::Float))
        || matches!(
            (first.ty(), resolved.as_ref()),
            (
                Some(Type::Builtin(BuiltinType::Numeric(_))),
                Some(Type::Builtin(BuiltinType::Numeric(_)))
            ) | (
                Some(Type::Builtin(BuiltinType::NumericArray(_))),
                Some(Type::Builtin(BuiltinType::NumericArray(_)))
            )
        );
    if keeps_own {
        first.ty().cloned()
    } else if own == ScalarType::Numeric && common == Some(ScalarType::Float) {
        Some(Type::Builtin(BuiltinType::DoublePrecision))
    } else {
        resolved
    }
}

/// The SQL value functions, keywords PostgreSQL reads as a value of a fixed
/// type without a catalog lookup and that never raise. A time form may take
/// its precision as the one argument, and the other forms take none.
pub(super) fn value_function<C: Context>(
    name: &str,
    arguments: &[Evaluation<C::Type>],
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let precision = arguments.first().and_then(Evaluation::constant).and_then(|value| {
        match value {
            PgValue::Integer(precision) => {
                (*precision >= 0)
                    .then(|| TimePrecision::new(u8::try_from(*precision).unwrap_or(u8::MAX)))
            }
            _ => None,
        }
    });
    let (ty, null, collation) = match (name, arguments) {
        ("current_user" | "current_role" | "session_user" | "user" | "current_catalog", []) => {
            (BuiltinType::Name, false, TextRules::C)
        }
        ("current_schema", []) => (BuiltinType::Name, true, TextRules::C),
        ("system_user", []) => (BuiltinType::Text, true, TextRules::DEFAULT),
        _ => {
            let clock = clock_function(name, precision)?;
            if arguments.len() > usize::from(clock.precision) {
                return None;
            }
            (clock.data_type, false, TextRules::DEFAULT)
        }
    };
    let _ = context;
    let raises: Errors = arguments.iter().map(Evaluation::errors).collect();
    Some(
        Evaluation::reading(
            Type::Builtin(ty),
            null,
            raises,
            Values::Unlisted(Unlisted::finite(Some(ty))),
        )
        .with_collation(collation),
    )
}

/// A clock's result type and SQL spelling.
struct ClockFunction {
    data_type: BuiltinType,
    keyword: bool,
    precision: bool,
}

/// The clock names shared by value typing and syntax readings.
fn clock_function(name: &str, precision: Option<TimePrecision>) -> Option<ClockFunction> {
    [
        ("current_date", BuiltinType::Date, true, false),
        ("localtimestamp", BuiltinType::Timestamp(precision), true, true),
        ("current_time", BuiltinType::TimeTz(precision), true, true),
        ("current_timestamp", BuiltinType::TimestampTz(precision), true, true),
        ("localtime", BuiltinType::Time(precision), true, true),
        ("now", BuiltinType::TimestampTz(None), false, false),
        ("transaction_timestamp", BuiltinType::TimestampTz(None), false, false),
        ("statement_timestamp", BuiltinType::TimestampTz(None), false, false),
        ("clock_timestamp", BuiltinType::TimestampTz(None), false, false),
        ("timeofday", BuiltinType::Text, false, false),
    ]
    .into_iter()
    .find(|(known, ..)| name.eq_ignore_ascii_case(known))
    .map(|(_, data_type, keyword, precision)| ClockFunction { data_type, keyword, precision })
}

/// Whether an identifier spells a built-in name with PostgreSQL's quoting
/// rules.
pub(crate) fn spells(identifier: &sqlparser::ast::Ident, expected: &str) -> bool {
    if identifier.quote_style.is_some() {
        identifier.value == expected
    } else {
        identifier.value.eq_ignore_ascii_case(expected)
    }
}

/// Borrows a name in PostgreSQL's catalog.
pub(crate) fn catalog_name(call: &sqlparser::ast::Function) -> Option<&sqlparser::ast::Ident> {
    use sqlparser::ast::ObjectNamePart::Identifier;
    match call.name.0.as_slice() {
        [Identifier(name)] => Some(name),
        [Identifier(schema), Identifier(name)]
        | [Identifier(_), Identifier(schema), Identifier(name)]
            if spells(schema, "pg_catalog") =>
        {
            Some(name)
        }
        _ => None,
    }
}

/// Reads a direct PostgreSQL clock call.
pub(super) fn clock_reading(call: &sqlparser::ast::Function) -> crate::ClockReading {
    let Some(name) = catalog_name(call) else { return crate::ClockReading::Unread };
    if name.quote_style.is_some() && name.value.bytes().any(|letter| letter.is_ascii_uppercase()) {
        return crate::ClockReading::Unread;
    }
    let Some(clock) = clock_function(&name.value, None) else { return crate::ClockReading::Unread };
    if clock.keyword && (call.name.0.len() != 1 || name.quote_style.is_some()) {
        return crate::ClockReading::Unread;
    }
    if clock.data_type == BuiltinType::Date {
        crate::ClockReading::Day
    } else {
        crate::ClockReading::Moving
    }
}

/// Reads a PostgreSQL clock call or its truncation.
pub(super) fn truncated_clock(call: &sqlparser::ast::Function) -> crate::ClockReading {
    use sqlparser::ast::{FunctionArg::Unnamed, FunctionArgExpr::Expr};

    use crate::{
        ClockReading, ContextFreeDialect,
        clock::{arguments, is_coarse_unit},
    };
    let reading = clock_reading(call);
    if reading != ClockReading::Unread {
        return reading;
    }
    if !catalog_name(call).is_some_and(|name| spells(name, "date_trunc")) {
        return ClockReading::Unread;
    }
    let Some([Unnamed(Expr(unit)), Unnamed(Expr(truncated)), ..]) = arguments(call) else {
        return ClockReading::Unread;
    };
    match (sqlparser::dialect::PostgreSqlDialect {}).clock_reading(truncated) {
        ClockReading::Moving if is_coarse_unit(unit) => ClockReading::Day,
        reading => reading,
    }
}

/// Whether reading the argument as `ty` changes it.
fn converts<C: Context>(
    argument: &Evaluation<C::Type>,
    ty: Option<&Type<C::Type>>,
    context: &C,
) -> bool {
    if ty.is_some_and(|ty| datetime_widens(argument.ty(), ty))
        || string_reads(argument, ty, context)
    {
        return true;
    }
    let target = ty.map_or(ScalarType::Unknown, |ty| ty.scalar(context));
    match argument.scalar(context) {
        ScalarType::UnknownLiteral => target != ScalarType::UnknownLiteral,
        ScalarType::Integer(_) | ScalarType::Numeric => target == ScalarType::Float,
        _ => false,
    }
}

/// Whether the string argument is read as another string type `ty`.
fn string_reads<C: Context>(
    argument: &Evaluation<C::Type>,
    ty: Option<&Type<C::Type>>,
    context: &C,
) -> bool {
    argument.ty() != ty
        && [argument.ty(), ty]
            .iter()
            .all(|side| side.is_some_and(|side| string_type(side, context).is_some()))
}

/// The argument read as `ty`.
fn coerce<C: Context>(
    argument: &Evaluation<C::Type>,
    ty: Option<&Type<C::Type>>,
    context: &C,
) -> Evaluation<C::Type> {
    if let Some(converted) = ty.and_then(|ty| {
        datetime_widened(argument, ty).or_else(|| string_converted(argument, ty, context))
    }) {
        return converted;
    }
    let target = ty.map_or(ScalarType::Unknown, |ty| ty.scalar(context));
    match argument.scalar(context) {
        ScalarType::UnknownLiteral => reinterpret_unknown(argument.clone(), ty, context),
        // An integer always fits a `float`, a `numeric` may lie past its range.
        from @ (ScalarType::Integer(_) | ScalarType::Numeric) if target == ScalarType::Float => {
            Evaluation::reading(
                ty.cloned(),
                argument.may_be_null(),
                argument.errors()
                    | Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE)
                        .when(from == ScalarType::Numeric),
                Values::Unlisted(Unlisted::any()),
            )
        }
        _ => argument.clone(),
    }
}

/// What PostgreSQL raises while it parses `inputs` joined into one type, as
/// `COALESCE`, `GREATEST`, `LEAST`, `CASE` and `ARRAY` join them, `None`
/// where they join or a catalog decides it.
pub(crate) fn join_refusal<'e, C: Context>(
    inputs: impl IntoIterator<Item = &'e Evaluation<C::Type>> + Clone,
    context: &C,
) -> Option<sqlstate::SqlState>
where
    C::Type: 'e,
{
    if context.has_catalog() || resolved_type(inputs.clone(), context).is_some() {
        return None;
    }
    Some(unjoined(inputs, context))
}

/// What PostgreSQL raises on `inputs` it joins into no common type, a
/// mismatch for inputs in different type categories and a failed coercion
/// for inputs of one category none of which converts implicitly to another.
fn unjoined<'e, C: Context>(
    inputs: impl IntoIterator<Item = &'e Evaluation<C::Type>>,
    context: &C,
) -> sqlstate::SqlState
where
    C::Type: 'e,
{
    if mismatched_categories(inputs, context) { pg::DATATYPE_MISMATCH } else { pg::CANNOT_COERCE }
}

/// Whether the typed `inputs` fall in different type categories, which
/// PostgreSQL never joins into a common type.
pub(crate) fn mismatched_categories<'e, C: Context>(
    inputs: impl IntoIterator<Item = &'e Evaluation<C::Type>>,
    context: &C,
) -> bool
where
    C::Type: 'e,
{
    let mut categories =
        inputs.into_iter().filter_map(|input| input.scalar(context).type_category());
    categories.next().is_some_and(|first| categories.any(|category| category != first))
}

/// The type PostgreSQL reads the arguments as and whether that reading may
/// raise, `None` for a mix of types it refuses.
fn resolved_type<'e, C: Context>(
    argument_evaluations: impl IntoIterator<Item = &'e Evaluation<C::Type>> + Clone,
    context: &C,
) -> Option<(Option<Type<C::Type>>, bool)>
where
    C::Type: 'e,
{
    if context.has_catalog() {
        return None;
    }
    let mut resolved = None;
    let mut unsure = false;
    let mut seen = false;
    let mut unresolved = false;
    for evaluation in argument_evaluations.clone() {
        if evaluation.is_untyped() {
            continue;
        }
        let Some(ty) = evaluation.ty() else { continue };
        seen = true;
        if unresolved {
            continue;
        }
        resolved = match resolved {
            None => Some(ty.clone()),
            Some(current) => {
                let (joined, may_raise) = common_type(&current, ty, context)?;
                unsure |= may_raise;
                unresolved = joined.is_none();
                joined
            }
        };
    }
    if argument_evaluations.into_iter().any(|evaluation| evaluation.ty() != resolved.as_ref()) {
        resolved = resolved.map(|ty| unmodified(&ty, context));
    }
    Some((if seen { resolved } else { Some(Type::Builtin(BuiltinType::Text)) }, unsure))
}

/// The common exact identity and whether coercion may raise.
pub(crate) fn common_type<C: Context>(
    current: &Type<C::Type>,
    ty: &Type<C::Type>,
    context: &C,
) -> Option<(Option<Type<C::Type>>, bool)> {
    if current == ty {
        return Some((Some(current.clone()), false));
    }
    if let Some(joined) =
        current.builtin().zip(ty.builtin()).and_then(|(left, right)| datetime_common(left, right))
    {
        return Some((Some(Type::Builtin(joined)), false));
    }
    let left = current.scalar(context);
    let right = ty.scalar(context);
    if let (false, false, Some(chosen), Some(next)) =
        (left.is_array(), right.is_array(), string_type(current, context), string_type(ty, context))
    {
        return Some((Some(Type::Builtin(common_string(chosen, next))), false));
    }
    let number = |category: ScalarType| category.is_number() || category == ScalarType::Float;
    let builtin = match (left, right) {
        (ScalarType::Array, ScalarType::Array) => {
            let (joined, may_raise) =
                common_type(&current.element(context)?, &ty.element(context)?, context)?;
            return Some((joined.and_then(|element| element.array(context)), may_raise));
        }
        _ if left.is_unmodelled() || right.is_unmodelled() => return Some((None, true)),
        (ScalarType::Integer(left), ScalarType::Integer(right)) => {
            match left.wider(right) {
                sql_values::postgres::IntegerType::Smallint => BuiltinType::Smallint,
                sql_values::postgres::IntegerType::Integer => BuiltinType::Integer,
                sql_values::postgres::IntegerType::Bigint => BuiltinType::Bigint,
            }
        }
        _ if number(left) && number(right) => {
            if left == ScalarType::Float || right == ScalarType::Float {
                if current.builtin() == Some(BuiltinType::DoublePrecision)
                    || ty.builtin() == Some(BuiltinType::DoublePrecision)
                {
                    BuiltinType::DoublePrecision
                } else {
                    BuiltinType::Real
                }
            } else {
                BuiltinType::Numeric(None)
            }
        }
        _ => return None,
    };
    Some((Some(Type::Builtin(builtin)), false))
}

/// `COALESCE`: the first argument not known `NULL` wins, giving its constant
/// value, or the union of the values of the arguments up to the first that
/// cannot be `NULL`, after which no argument is read. The result reads
/// `NULL` when every argument may be `NULL`.
fn coalesce<Handle: Clone + Ord + core::fmt::Debug>(
    argument_evaluations: &[Evaluation<Handle>],
    ty: Option<Type<Handle>>,
    raises: Errors,
) -> Evaluation<Handle> {
    let Some(first) =
        argument_evaluations.iter().position(|evaluation| !evaluation.is_always_null())
    else {
        return Evaluation::null(ty).with_errors(raises);
    };
    let evaluation = if let Some(datum) = argument_evaluations[first].constant() {
        Evaluation::known(datum.clone(), ty)
            .with_numeric_scale(argument_evaluations[first].numeric_scale_range().clone())
    } else {
        let reached = argument_evaluations[first..]
            .iter()
            .position(|evaluation| !evaluation.may_be_null())
            .map_or(argument_evaluations.len(), |last| first + last + 1);
        let reached = &argument_evaluations[first..reached];
        let null = reached.iter().all(Evaluation::may_be_null);
        Evaluation::new(ty, null, Raises::Never, values_hull(reached.iter()))
            .with_numeric_scale(numeric_scale_hull(reached.iter()))
    };
    evaluation.with_errors(raises)
}

/// `NULLIF`: `NULL` when both constant arguments agree, the left value
/// otherwise; the left values otherwise.
fn nullif<C: Context>(
    argument_evaluations: &[Evaluation<C::Type>],
    ty: Option<Type<C::Type>>,
    raises: Errors,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let [left, right] = argument_evaluations else {
        return None;
    };
    let evaluation = match (left.constant(), right.constant()) {
        (Some(left_value), Some(right_value)) if left_value == right_value => Evaluation::null(ty),
        (Some(left_value), Some(_)) => Evaluation::known(left_value.clone(), ty),
        _ => {
            let null = left.may_be_null() || support::values_share(left, right, context);
            Evaluation::new(ty, null, Raises::Never, left.values().clone())
        }
    };
    Some(evaluation.with_errors(raises).with_numeric_scale(left.numeric_scale_range().clone()))
}

/// `GREATEST` and `LEAST`: the extremum of the constant arguments when all
/// are known, the union of the non-`NULL` arguments' values otherwise.
pub(crate) fn extremum<C: Context>(
    least: bool,
    argument_evaluations: &[Evaluation<C::Type>],
    ty: Option<Type<C::Type>>,
    raises: Errors,
    context: &C,
) -> Evaluation<C::Type> {
    let non_null: Vec<&Evaluation<C::Type>> =
        argument_evaluations.iter().filter(|evaluation| !evaluation.is_always_null()).collect();
    if non_null.is_empty() {
        return Evaluation::null(ty).with_errors(raises);
    }
    let collation = Evaluation::derived_collation(non_null.iter().copied(), context)
        .rules
        .unwrap_or(TextRules::DEFAULT);
    let evaluation = Evaluation::impossible(ty).with_collation(collation);
    // The extremum requires constants with a modelled order.
    let wanted = if least { Ordering::Less } else { Ordering::Greater };
    let best = ValueOrder::of(&evaluation, context).and_then(|order| {
        let constants: Option<Vec<_>> = non_null
            .iter()
            .map(|evaluation| evaluation.constant().map(|datum| (datum, *evaluation)))
            .collect();
        constants?.into_iter().reduce(|best, candidate| {
            if order.compare(&candidate.0.into(), &best.0.into()) == wanted {
                candidate
            } else {
                best
            }
        })
    });
    let evaluation = if let Some((datum, selected)) = best {
        evaluation
            .with_values(Values::Listed(BTreeSet::from([datum.clone()])))
            .with_numeric_scale(selected.numeric_scale_range().clone())
    } else {
        let values = values_hull(non_null.iter().copied());
        let null = argument_evaluations.iter().all(Evaluation::may_be_null);
        evaluation
            .with_null(null)
            .with_values(values)
            .with_numeric_scale(numeric_scale_hull(non_null.iter().copied()))
    };
    evaluation.with_errors(raises)
}

/// The display scales of the evaluations' non-null values.
fn numeric_scale_hull<'a, Handle: Clone + Ord + core::fmt::Debug + 'a>(
    evaluations: impl Iterator<Item = &'a Evaluation<Handle>>,
) -> crate::Interval<u32> {
    evaluations
        .filter(|evaluation| evaluation.has_finite_numbers())
        .map(Evaluation::numeric_scale_range)
        .cloned()
        .reduce(|left, right| left.hull(&right))
        .unwrap_or_else(crate::Interval::unbounded)
}

/// The union of the evaluations' values, `NULL` and errors ignored.
fn values_hull<'a, Handle: Clone + Ord + core::fmt::Debug + 'a>(
    evaluations: impl Iterator<Item = &'a Evaluation<Handle>>,
) -> Values {
    let mut hull: Option<Evaluation<Handle>> = None;
    for evaluation in evaluations {
        let candidate = Evaluation::new(
            evaluation.ty().cloned(),
            false,
            Raises::Never,
            evaluation.values().clone(),
        );
        hull = Some(match hull {
            Some(hull) => hull.join(&candidate),
            None => candidate,
        });
    }
    hull.map_or(Values::none(), |hull| hull.values().clone())
}

#[cfg(test)]
mod tests {
    use sql_values::postgres::{BuiltinType, PgDate, PgNumeric, PgTimestamp, PgValue};
    use sqlstate::pg;

    use crate::{
        Raises,
        domain::{Evaluation, Unlisted, Values},
        raises::Errors,
        scalar::{TextRules, Type},
        test_context::ColumnContext,
    };

    fn int(value: i64) -> Evaluation {
        Evaluation::known(PgValue::Integer(value), Some(Type::Builtin(BuiltinType::Integer)))
    }

    fn num(text: &str) -> Evaluation {
        Evaluation::known(
            PgValue::Numeric(PgNumeric::parse(text).expect("a numeric literal")),
            Some(Type::Builtin(BuiltinType::Numeric(None))),
        )
    }

    fn text(value: &str) -> Evaluation {
        Evaluation::known(PgValue::Text(value.to_string()), Some(Type::Builtin(BuiltinType::Text)))
    }

    fn date_on(year: i32) -> Evaluation {
        let date = PgDate::from_ymd(year, 1, 1).expect("a valid date");
        Evaluation::known(PgValue::Date(date), Some(Type::Builtin(BuiltinType::Date)))
    }

    fn date() -> Evaluation {
        date_on(2024)
    }

    fn timestamp() -> Evaluation {
        let midnight = PgTimestamp::from_pg_micros(0).expect("a valid timestamp");
        Evaluation::known(
            PgValue::Timestamp(midnight),
            Some(Type::Builtin(BuiltinType::Timestamp(None))),
        )
    }

    /// A nullable, non-raising column of `ty`.
    fn column(ty: Option<Type>) -> Evaluation {
        Evaluation::new(ty, true, Raises::Never, Values::Unlisted(Unlisted::any()))
    }

    /// `COALESCE` with no argument resolves nothing.
    #[test]
    fn coalesce_without_arguments_resolves_nothing() {
        assert!(
            super::name_recognised("coalesce", &[], Errors::default(), &ColumnContext::new())
                .is_none()
        );
    }

    /// `COALESCE` keeps the first argument that is not known `NULL`.
    #[test]
    fn coalesce_keeps_the_first_non_null_argument() {
        let evaluation = super::name_recognised(
            "coalesce",
            &[Evaluation::null(Some(Type::Builtin(BuiltinType::Integer))), int(5)],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert_eq!(evaluation.constant(), Some(&PgValue::Integer(5)));
    }

    /// `COALESCE` over arguments that are all `NULL` is `NULL`.
    #[test]
    fn coalesce_of_null_arguments_is_null() {
        let null = Evaluation::null(Some(Type::Builtin(BuiltinType::DoublePrecision)));
        let evaluation = super::name_recognised(
            "coalesce",
            &[null.clone(), null],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert!(evaluation.is_always_null());
    }

    /// A non-constant first `COALESCE` argument takes its values, never `NULL`.
    #[test]
    fn coalesce_over_a_column_is_never_null() {
        let evaluation = super::name_recognised(
            "coalesce",
            &[column(Some(Type::Builtin(BuiltinType::Integer))), int(5)],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert!(!evaluation.may_be_null());
        assert!(evaluation.may_be(&PgValue::Integer(5)));
    }

    /// A `COALESCE` over only `NULL`-able arguments may itself be `NULL`.
    #[test]
    fn coalesce_over_only_nullable_arguments_may_be_null() {
        let ty = Some(Type::Builtin(BuiltinType::Integer));
        let evaluation = super::name_recognised(
            "coalesce",
            &[column(ty.clone()), column(ty)],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert!(evaluation.may_be_null());
    }

    /// A `COALESCE` of a `date` and a `timestamp` resolves to `timestamp`.
    #[test]
    fn coalesce_of_date_and_timestamp_resolves_to_timestamp() {
        let evaluation = super::name_recognised(
            "coalesce",
            &[date(), timestamp()],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert_eq!(evaluation.ty().cloned(), Some(Type::Builtin(BuiltinType::Timestamp(None))));
    }

    /// Untyped literals alone resolve to `text`.
    #[test]
    fn untyped_arguments_resolve_to_text() {
        let literal = |text: &str| {
            Evaluation::known(
                PgValue::Text(text.to_string()),
                Some(Type::Builtin(BuiltinType::Unknown)),
            )
        };
        let call = super::name_recognised(
            "coalesce",
            &[literal("t"), literal("f")],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("resolves");
        assert_eq!(call.ty().cloned(), Some(Type::Builtin(BuiltinType::Text)));
    }

    /// A call outside the four constructs is left to its callees, whatever its
    /// argument types.
    #[test]
    fn another_call_is_not_resolved_by_name() {
        assert!(
            super::name_recognised(
                "concat",
                &[text("a"), int(1)],
                Errors::default(),
                &ColumnContext::new()
            )
            .is_none()
        );
        let literal = Evaluation::known(
            PgValue::Text("x".to_string()),
            Some(Type::Builtin(BuiltinType::Unknown)),
        );
        assert!(
            super::name_recognised(
                "concat",
                &[literal, int(1)],
                Errors::default(),
                &ColumnContext::new()
            )
            .is_none()
        );
    }

    /// A mix of type categories PostgreSQL refuses raises the call.
    #[test]
    fn a_refused_type_mix_raises() {
        let text_null = Evaluation::null(Some(Type::Builtin(BuiltinType::Text)));
        let flag =
            Evaluation::known(PgValue::Boolean(true), Some(Type::Builtin(BuiltinType::Boolean)));
        for (name, sqlstate) in [
            ("coalesce", pg::DATATYPE_MISMATCH),
            ("nullif", pg::UNDEFINED_FUNCTION),
            ("greatest", pg::DATATYPE_MISMATCH),
            ("least", pg::DATATYPE_MISMATCH),
        ] {
            for arguments in [[text_null.clone(), int(5)], [date(), int(5)], [flag.clone(), int(1)]]
            {
                let call = super::name_recognised(
                    name,
                    &arguments,
                    Errors::default(),
                    &ColumnContext::new(),
                )
                .expect("resolves");
                assert!(call.always_raises(), "{name}");
                assert_eq!(call.raises(), Raises::Only(sqlstate), "{name}");
            }
        }
    }

    /// An argument of a type the model does not read may not match the others.
    #[test]
    fn an_unmodelled_argument_may_raise() {
        for name in ["coalesce", "nullif", "greatest", "least"] {
            let arguments = [column(Some(Type::Builtin(BuiltinType::Uuid))), int(5)];
            let call =
                super::name_recognised(name, &arguments, Errors::default(), &ColumnContext::new())
                    .expect("resolves");
            assert!(call.may_raise(), "{name}");
            assert!(!call.always_raises(), "{name}");
        }
    }

    /// A `float` argument resolves the numbers to `float` and keeps its values.
    #[test]
    fn a_float_argument_resolves_the_numbers_to_float() {
        let null_int = Evaluation::null(Some(Type::Builtin(BuiltinType::Integer)));
        let call = super::name_recognised(
            "coalesce",
            &[null_int, column(Some(Type::Builtin(BuiltinType::DoublePrecision)))],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("resolves");
        assert_eq!(call.ty().cloned(), Some(Type::Builtin(BuiltinType::DoublePrecision)));
        assert!(call.may_be(&PgValue::Numeric(PgNumeric::parse("2.5").expect("a number"))));
        let call = super::name_recognised(
            "greatest",
            &[int(5), column(Some(Type::Builtin(BuiltinType::DoublePrecision)))],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("resolves");
        assert_eq!(call.ty().cloned(), Some(Type::Builtin(BuiltinType::DoublePrecision)));
        assert!(!call.may_raise());
        // A `numeric` past the `float` range raises reading as `float`.
        let call = super::name_recognised(
            "least",
            &[num("1.5"), column(Some(Type::Builtin(BuiltinType::DoublePrecision)))],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("resolves");
        assert!(call.may_raise());
    }

    /// Integers of different widths resolve to the wider one.
    #[test]
    fn integers_resolve_to_the_wider_width() {
        let small =
            Evaluation::known(PgValue::Integer(1), Some(Type::Builtin(BuiltinType::Smallint)));
        let big = Evaluation::known(PgValue::Integer(2), Some(Type::Builtin(BuiltinType::Bigint)));
        let call = super::name_recognised(
            "greatest",
            &[small, big],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("resolves");
        assert_eq!(call.ty().cloned(), Some(Type::Builtin(BuiltinType::Bigint)));
        assert_eq!(call.constant(), Some(&PgValue::Integer(2)));
    }

    /// The default collation gives way to another one.
    #[test]
    fn text_under_the_default_collation_takes_the_other_one() {
        let default = column(Some(Type::Builtin(BuiltinType::Text)));
        let bytewise = column(Some(Type::Builtin(BuiltinType::Text))).with_collation(TextRules::C);
        let call = super::name_recognised(
            "greatest",
            &[default, bytewise],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("resolves");
        assert_eq!(call.ty().cloned(), Some(Type::Builtin(BuiltinType::Text)));
        assert_eq!(call.collation(), TextRules::C);
        assert_eq!(call.raises(), Raises::Never);
    }

    /// A `COALESCE` of `numeric` and an integer resolves to `numeric`.
    #[test]
    fn coalesce_of_numeric_and_integer_resolves_to_numeric() {
        let evaluation = super::name_recognised(
            "coalesce",
            &[num("1.5"), int(5)],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert_eq!(evaluation.ty().cloned(), Some(Type::Builtin(BuiltinType::Numeric(None))));
    }

    /// `COALESCE`, `GREATEST` and `LEAST` read a `date` argument as the
    /// `timestamp` they resolve to, which raises for a date past the
    /// timestamp range or a date column that may hold one.
    #[test]
    fn a_date_widened_to_timestamp_may_raise() {
        for name in ["coalesce", "greatest", "least"] {
            let late = super::name_recognised(
                name,
                &[date_on(294_277), timestamp()],
                Errors::default(),
                &ColumnContext::new(),
            )
            .expect("the call resolves");
            assert!(late.may_raise(), "{name}");
            let column = super::name_recognised(
                name,
                &[column(Some(Type::Builtin(BuiltinType::Date))), timestamp()],
                Errors::default(),
                &ColumnContext::new(),
            )
            .expect("the call resolves");
            assert!(column.may_raise(), "{name}");
            let early = super::name_recognised(
                name,
                &[date(), timestamp()],
                Errors::default(),
                &ColumnContext::new(),
            )
            .expect("the call resolves");
            assert!(!early.may_raise(), "{name}");
        }
    }

    /// `NULLIF` compares a `date` with a `timestamp` without converting it,
    /// so it keeps the `date` type.
    #[test]
    fn nullif_of_a_date_and_a_timestamp_keeps_the_date() {
        let evaluation = super::name_recognised(
            "nullif",
            &[date(), timestamp()],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert_eq!(evaluation.ty().cloned(), Some(Type::Builtin(BuiltinType::Date)));
    }

    /// `NULLIF` with two unequal constants is the left value.
    #[test]
    fn nullif_of_unequal_constants_is_the_left() {
        let evaluation = super::name_recognised(
            "nullif",
            &[int(5), int(6)],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert_eq!(evaluation.constant(), Some(&PgValue::Integer(5)));
    }

    /// `NULLIF` of more than two arguments resolves nothing.
    #[test]
    fn nullif_of_three_arguments_resolves_nothing() {
        assert!(
            super::name_recognised(
                "nullif",
                &[int(1), int(2), int(3)],
                Errors::default(),
                &ColumnContext::new()
            )
            .is_none()
        );
    }

    /// A `NULLIF` over a column is `NULL` when the column may be.
    #[test]
    fn nullif_over_a_column_may_be_null() {
        let evaluation = super::name_recognised(
            "nullif",
            &[column(Some(Type::Builtin(BuiltinType::Integer))), int(6)],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert!(evaluation.may_be_null());
        assert_eq!(evaluation.ty().cloned(), Some(Type::Builtin(BuiltinType::Integer)));
    }

    /// `GREATEST` and `LEAST` of constants give the extremum.
    #[test]
    fn greatest_and_least_of_constants() {
        let args = [int(3), int(5), int(1)];
        let greatest =
            super::name_recognised("greatest", &args, Errors::default(), &ColumnContext::new())
                .expect("the call resolves");
        assert_eq!(greatest.constant(), Some(&PgValue::Integer(5)));
        let least =
            super::name_recognised("least", &args, Errors::default(), &ColumnContext::new())
                .expect("the call resolves");
        assert_eq!(least.constant(), Some(&PgValue::Integer(1)));
    }

    /// An unorderable `GREATEST` (default-collation text) leaves the values.
    #[test]
    fn greatest_of_default_text_leaves_the_values() {
        let args = [text("a"), text("b")];
        let evaluation =
            super::name_recognised("greatest", &args, Errors::default(), &ColumnContext::new())
                .expect("the call resolves");
        assert!(!evaluation.may_be_null());
        assert!(evaluation.may_be(&PgValue::Text("a".to_string())));
        assert!(evaluation.may_be(&PgValue::Text("b".to_string())));
    }

    /// A `GREATEST` of only `NULL` arguments is `NULL`.
    #[test]
    fn greatest_of_only_null_arguments_is_null() {
        let args = [
            Evaluation::null(Some(Type::Builtin(BuiltinType::Integer))),
            Evaluation::null(Some(Type::Builtin(BuiltinType::Integer))),
        ];
        let evaluation =
            super::name_recognised("greatest", &args, Errors::default(), &ColumnContext::new())
                .expect("the call resolves");
        assert!(evaluation.is_always_null());
    }

    /// The values hull joins the non-`NULL` members and drops `NULL` and
    /// errors.
    #[test]
    fn the_values_hull_joins_members() {
        let a = int(1);
        let b = int(2);
        let values = super::values_hull([a, b].iter());
        assert!(values.admits(&PgValue::Integer(1)));
        assert!(values.admits(&PgValue::Integer(2)));
    }

    fn literal(value: &str) -> Evaluation {
        Evaluation::known(
            PgValue::Text(value.to_string()),
            Some(Type::Builtin(BuiltinType::Unknown)),
        )
    }

    /// The four calls read an untyped literal with the input function of
    /// the type they resolve to, so a literal it cannot read raises the
    /// call, as `coalesce('a', 5)` and `greatest('a', 5)` do.
    #[test]
    fn an_unreadable_literal_raises_the_call() {
        for name in ["coalesce", "greatest", "least", "nullif"] {
            let call = super::name_recognised(
                name,
                &[literal("a"), int(5)],
                Errors::default(),
                &ColumnContext::new(),
            )
            .expect("the call resolves");
            assert!(call.always_raises(), "{name}");
        }
        let late = super::name_recognised(
            "coalesce",
            &[Evaluation::null(None), literal("a"), int(5)],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert!(late.always_raises());
    }

    /// A readable literal takes the resolved type before the call compares
    /// or returns it, as `nullif('5', 5)` is `NULL`, `nullif('5', 6)` is
    /// `5` and `coalesce('5', 6.5)` is the `numeric` `5`.
    #[test]
    fn a_readable_literal_takes_the_resolved_type() {
        let equal = super::name_recognised(
            "nullif",
            &[literal("5"), int(5)],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert!(equal.is_always_null());
        let swapped = super::name_recognised(
            "nullif",
            &[int(5), literal("5")],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert!(swapped.is_always_null());
        let unequal = super::name_recognised(
            "nullif",
            &[literal("5"), int(6)],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert_eq!(unequal.constant(), Some(&PgValue::Integer(5)));
        let first = super::name_recognised(
            "coalesce",
            &[literal("5"), num("6.5")],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert_eq!(first.ty().cloned(), Some(Type::Builtin(BuiltinType::Numeric(None))));
        assert_eq!(first.constant(), Some(&PgValue::Integer(5)));
        let greatest = super::name_recognised(
            "greatest",
            &[literal("3"), int(5)],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert_eq!(greatest.constant(), Some(&PgValue::Integer(5)));
    }

    /// A `COALESCE` argument that cannot be `NULL` ends the call, so the
    /// arguments after it add no value.
    #[test]
    fn coalesce_stops_at_an_argument_that_cannot_be_null() {
        let int4 = Some(Type::Builtin(BuiltinType::Integer));
        let never_null = Evaluation::new(
            int4.clone(),
            false,
            Raises::Never,
            Values::Listed([PgValue::Integer(1), PgValue::Integer(2)].into()),
        );
        let call = super::name_recognised(
            "coalesce",
            &[never_null, int(5)],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert!(!call.may_be_null());
        assert!(!call.may_be(&PgValue::Integer(5)));
        let nullable = super::name_recognised(
            "coalesce",
            &[column(int4), int(5)],
            Errors::default(),
            &ColumnContext::new(),
        )
        .expect("the call resolves");
        assert!(nullable.may_be(&PgValue::Integer(5)));
    }
}
