//! The PostgreSQL reading of a comparison of two evaluated operands.

use alloc::collections::BTreeSet;

use sql_values::postgres::{BuiltinType, PgValue, PgValueRef};
use sqlparser::ast::BinaryOperator;
use sqlstate::pg;

use super::{ComparisonError, ComparisonOperator, PreparedComparison, Truth};
use crate::{
    Context, Raises, Type,
    domain::{Evaluation, Values},
    forward::fold::{
        Category, Comparison, RowKinds, comparison_category, ordered_values, pair_analysis,
        pair_certainties, read_unknown,
    },
    raises::Parsing,
    refusal,
    scalar::{self, ScalarType, TextRules, ValueOrder},
};

/// How PostgreSQL compares a value of one operand type with a value of the
/// other under a comparison operator, read from the operand types and
/// collations alone.
pub(crate) enum PairRule<'catalog> {
    /// PostgreSQL has no such comparison, so it rejects the operator.
    Refused,
    /// The two text collations conflict, so comparing two values raises.
    ConflictingCollations,
    /// Values the evaluator does not model. `raises` when the types may
    /// have no such operator.
    Open { raises: bool },
    /// Values of two built-in types PostgreSQL compares through a cross-type
    /// operator or an implicit cast, which raise only `raises`.
    CrossType { raises: Raises },
    /// Values of one built-in type compared by value, as `uuid`, the zoned
    /// and zoneless times, `interval`, `bytea` and the equality of `jsonb`
    /// are.
    Ordered,
    /// Two `char(n)` values, or a `char(n)` and a `varchar` read as one,
    /// compared as text without trailing spaces under the collation the two
    /// sides resolve to.
    Bpchar(ComparisonOperator),
    /// A `char(n)` and a `text` or a `name`, compared as text once the cast
    /// of the `char(n)` side to `text` drops its trailing spaces.
    BpcharText(ComparisonOperator),
    /// A `time` and an `interval`, compared as two intervals once the `time`
    /// side is cast to `interval`.
    TimeInterval,
    /// Numbers compared as `double precision`, as the `float8` operators and
    /// the `float48` ones that widen a `real` side exactly compare them. Two
    /// `real` values order alike widened.
    Float8,
    /// A category the evaluator compares values in.
    Category(Category<'catalog>),
}

impl<'catalog> PairRule<'catalog> {
    /// The rule for `left` and `right`, read from their types and
    /// collations.
    pub(crate) fn of<C: Context>(
        left: &Evaluation<C::Type>,
        op: &BinaryOperator,
        right: &Evaluation<C::Type>,
        context: &'catalog C,
    ) -> Self {
        if json(left, context) || json(right, context) {
            return Self::Refused;
        }
        let modelled =
            !left.scalar(context).is_unmodelled() && !right.scalar(context).is_unmodelled();
        let operator = ComparisonOperator::from_binary(op);
        let valid_op = operator.is_some();
        if !modelled {
            if let Some(operator) = operator
                && let Some(rule) = cast_rule(left.ty(), right.ty(), operator)
            {
                if TextRules::conflicting(left.collation(), right.collation()) {
                    return Self::ConflictingCollations;
                }
                return rule;
            }
            if [left, right].iter().any(|side| {
                matches!(
                    side.ty().and_then(|ty| ty.base(context).builtin()),
                    Some(BuiltinType::Bpchar(_))
                )
            }) && [left, right]
                .iter()
                .all(|side| side.ty().and_then(|ty| ty.base(context).builtin()).is_some())
            {
                return Self::Refused;
            }
            if valid_op && let Some(raises) = cross_type_raises(left.ty(), right.ty()) {
                if TextRules::conflicting(left.collation(), right.collation()) {
                    return Self::ConflictingCollations;
                }
                return Self::CrossType { raises };
            }
            if !valid_op || !ordered_builtin(left.ty(), right.ty()) {
                return Self::Open { raises: true };
            }
            return match left.ty().and_then(Type::builtin).map(BuiltinType::catalog_name) {
                Some("uuid" | "timestamptz" | "time" | "timetz" | "interval" | "bytea") => {
                    Self::Ordered
                }
                // `jsonb` orders its strings under the database collation, so
                // only its equality compares by value.
                Some("jsonb") if matches!(op, BinaryOperator::Eq | BinaryOperator::NotEq) => {
                    Self::Ordered
                }
                _ => Self::Open { raises: false },
            };
        }
        let Some(category) = comparison_category(left, right, context) else {
            return Self::Refused;
        };
        if !valid_op {
            return Self::Refused;
        }
        if let Category::Text(rules_left, rules_right) = category
            && TextRules::conflicting(rules_left, rules_right)
        {
            return Self::ConflictingCollations;
        }
        let float = |side: &Evaluation<C::Type>| side.scalar(context) == ScalarType::Float;
        if matches!(category, Category::Number) && (float(left) || float(right)) {
            return Self::Float8;
        }
        Self::Category(category)
    }
}

/// The comparison of two already-evaluated operands under PostgreSQL's
/// literal typing and value comparison.
pub(super) fn comparison<C: Context>(
    left: Evaluation<C::Type>,
    op: &BinaryOperator,
    right: Evaluation<C::Type>,
    context: &C,
) -> Comparison {
    let raises = left.raises() | right.raises();
    // Reading an untyped literal as the other side's type may raise, which
    // PostgreSQL does while it parses.
    let untyped = [left.is_untyped(), right.is_untyped()];
    let (left, right, parsing) = resolve_unknown_sides(left, right, context);
    let compared = read_sides(left, op, right, untyped, raises, context);
    // PostgreSQL finds the operator before it reads the literal.
    if compared.parsing.refused { compared } else { compared.with_parsing(parsing) }
}

/// [`comparison`] of the operands with their untyped literals read, the
/// sides that were `untyped` before it.
fn read_sides<C: Context>(
    left: Evaluation<C::Type>,
    op: &BinaryOperator,
    right: Evaluation<C::Type>,
    [left_untyped, right_untyped]: [bool; 2],
    raises: Raises,
    context: &C,
) -> Comparison {
    let refused = |left: &Evaluation<C::Type>, right: &Evaluation<C::Type>| {
        let name = |side: &Evaluation<C::Type>, untyped| {
            if untyped {
                Some(BuiltinType::Unknown.diagnostic_name().into())
            } else {
                refusal::operand_name(side, context)
            }
        };
        let message = refusal::operator_name(op).and_then(|op| {
            refusal::binary_operator(
                pg::UNDEFINED_FUNCTION,
                name(left, left_untyped),
                &op,
                name(right, right_untyped),
            )
        });
        Comparison::refused(pg::UNDEFINED_FUNCTION, message)
    };
    let raises = raises | left.raises() | right.raises();
    // A `date` compares with a `timestamp` through `date_cmp_timestamp`,
    // which never raises, so the date side only takes the timestamp type.
    let (mut left, mut right) = (left, right);
    if left.scalar(context) == ScalarType::Date && right.scalar(context) == ScalarType::Timestamp {
        left = left.with_type(Type::Builtin(BuiltinType::Timestamp(None)));
    }
    if right.scalar(context) == ScalarType::Date && left.scalar(context) == ScalarType::Timestamp {
        right = right.with_type(Type::Builtin(BuiltinType::Timestamp(None)));
    }
    let modelled = !left.scalar(context).is_unmodelled() && !right.scalar(context).is_unmodelled();
    if left.is_always_null() || right.is_always_null() {
        let missing = (modelled && comparison_category(&left, &right, context).is_none())
            || json(&left, context)
            || json(&right, context);
        if missing {
            return refused(&left, &right);
        }
        let rule = PairRule::of(&left, op, &right, context);
        let unmodelled = !modelled && matches!(rule, PairRule::Open { raises: true });
        return Comparison::new(RowKinds::NONE, raises)
            .with_parsing(Parsing { unmodelled, ..Parsing::default() });
    }
    // PostgreSQL picks the operator from the operand types while it parses.
    match PairRule::of(&left, op, &right, context) {
        PairRule::Refused => refused(&left, &right),
        // Two different implicit collations leave the comparison without a
        // collation, so PostgreSQL raises on every pair of values it
        // compares, and it refuses two different explicit ones outright.
        PairRule::ConflictingCollations => {
            let conflict = if left.collation().explicit && right.collation().explicit {
                ComparisonError::CollationMismatch
            } else {
                ComparisonError::IndeterminateCollation
            };
            Comparison::new(RowKinds::NONE, raises | Raises::Only(conflict.sqlstate()))
        }
        // An unmodelled type may have the operator, with any outcome.
        PairRule::Open { raises: true } => {
            crate::forward::fold::standard_comparison(&left, op, &right, Raises::Any, context)
                .with_parsing(Parsing::unmodelled())
        }
        PairRule::Open { raises: false } | PairRule::TimeInterval => {
            Comparison::new(RowKinds::ANY, raises)
        }
        PairRule::Bpchar(operator) => {
            Comparison::new(prepared_rows(&left, operator, &right, true), raises)
        }
        PairRule::BpcharText(operator) => {
            Comparison::new(prepared_rows(&left, operator, &right, false), raises)
        }
        PairRule::CrossType { raises: converted } => {
            Comparison::new(RowKinds::ANY, raises | converted)
        }
        PairRule::Ordered => {
            let rows = ordered_values(left.values(), right.values(), ValueOrder::Values, op);
            Comparison::new(rows, raises)
        }
        PairRule::Float8 => float8_comparison(&left, op, &right, raises, context),
        PairRule::Category(category) => {
            Comparison::new(pair_analysis(&left, &right, &category, op), raises)
        }
    }
}

/// The comparison of two numbers at least one of which is a float, as
/// PostgreSQL's float operators compare them once each side is read as
/// `double precision`, a `numeric` side raising past its range.
fn float8_comparison<C: Context>(
    left: &Evaluation<C::Type>,
    op: &BinaryOperator,
    right: &Evaluation<C::Type>,
    raises: Raises,
    context: &C,
) -> Comparison {
    let (left_values, left_raises) = float8_values(left, context);
    let (right_values, right_raises) = float8_values(right, context);
    let raises = raises | left_raises | right_raises;
    let rows = match (left_values, right_values) {
        (Some(left_values), Some(right_values)) => {
            ordered_values(
                &Values::Listed(left_values),
                &Values::Listed(right_values),
                ValueOrder::Values,
                op,
            )
        }
        // A listed float has no place in the intervals the number pairs read.
        _ if [left, right].iter().any(|side| lists_float(side.values())) => RowKinds::ANY,
        _ => pair_analysis(left, right, &Category::Number, op),
    };
    Comparison::new(rows, raises)
}

fn prepared_rows<Handle: Clone + Ord + core::fmt::Debug>(
    left: &Evaluation<Handle>,
    operator: ComparisonOperator,
    right: &Evaluation<Handle>,
    blank_padded: bool,
) -> RowKinds {
    let (Values::Listed(left_values), Values::Listed(right_values)) =
        (left.values(), right.values())
    else {
        return RowKinds::ANY;
    };
    let comparison =
        PreparedComparison::for_text(operator, left.collation(), right.collation(), blank_padded);
    pair_certainties(left_values.iter(), &right_values.iter(), |left, right| {
        let truth =
            comparison.apply(Some(&PgValueRef::from(*left)), Some(&PgValueRef::from(*right)));
        (truth == Truth::True, truth == Truth::False)
    })
}

/// The listed values of `side` read as `double precision`, `None` when they
/// are unlisted or a read is undecided, with what a read may raise, as one of
/// a `numeric` past the range does.
fn float8_values<C: Context>(
    side: &Evaluation<C::Type>,
    context: &C,
) -> (Option<BTreeSet<PgValue>>, Raises) {
    let Values::Listed(listed) = side.values() else {
        let numeric = side.scalar(context) == ScalarType::Numeric;
        return (
            None,
            Raises::Only(ComparisonError::NumericValueOutOfRange.sqlstate()).when(numeric),
        );
    };
    let mut values = BTreeSet::new();
    let mut decided = true;
    let mut raises = Raises::Never;
    for datum in listed {
        match scalar::float8(datum, side.ty(), context) {
            Ok(value) => {
                values.insert(PgValue::Float8(value));
            }
            Err(sqlstate) => {
                decided &= sqlstate.is_some();
                raises |= Raises::of(sqlstate);
            }
        }
    }
    (decided.then_some(values), raises)
}

/// Whether the set lists a `real` or `double precision` value.
fn lists_float(values: &Values) -> bool {
    matches!(values, Values::Listed(listed) if listed.iter().any(|value| matches!(value, PgValue::Float4(_) | PgValue::Float8(_))))
}

/// Whether `side` is a `json`, which PostgreSQL compares with no value.
fn json<C: Context>(side: &Evaluation<C::Type>, context: &C) -> bool {
    side.ty().is_some_and(|ty| matches!(ty.base(context).builtin(), Some(BuiltinType::Json)))
}

/// What PostgreSQL raises comparing a value of `left` with one of `right`
/// through a cross-type operator or an implicit cast, `None` for another
/// pair of types. A `date` or a `timestamp` meets a `timestamptz` through an
/// operator that never raises, and only a `bigint` past the `oid` range
/// raises as it converts.
fn cross_type_raises<H: Clone + Ord + core::fmt::Debug>(
    left: Option<&Type<H>>,
    right: Option<&Type<H>>,
) -> Option<Raises> {
    use BuiltinType as B;
    let (Some(left), Some(right)) = (left.and_then(Type::builtin), right.and_then(Type::builtin))
    else {
        return None;
    };
    let one_way = |left: B, right: B| {
        Some(match (left, right) {
            (B::Date | B::Timestamp(_), B::TimestampTz(_))
            | (B::Time(_), B::TimeTz(_))
            | (B::Inet, B::Cidr)
            | (B::Smallint | B::Integer, B::Oid) => Raises::Never,
            (B::Bigint, B::Oid) => Raises::Only(pg::NUMERIC_VALUE_OUT_OF_RANGE),
            _ => return None,
        })
    };
    one_way(left, right).or_else(|| one_way(right, left))
}

/// Comparisons reached through implicit text or interval casts.
fn cast_rule<'catalog, H: Clone + Ord + core::fmt::Debug>(
    left: Option<&Type<H>>,
    right: Option<&Type<H>>,
    operator: ComparisonOperator,
) -> Option<PairRule<'catalog>> {
    use BuiltinType as B;
    match (left.and_then(Type::builtin)?, right.and_then(Type::builtin)?) {
        (B::Bpchar(_), B::Bpchar(_) | B::Varchar(_)) | (B::Varchar(_), B::Bpchar(_)) => {
            Some(PairRule::Bpchar(operator))
        }
        (B::Bpchar(_), other) | (other, B::Bpchar(_))
            if matches!(
                other,
                B::Text
                    | B::Name
                    | B::InternalChar
                    | B::PgNodeTree
                    | B::PgNdistinct
                    | B::PgDependencies
                    | B::PgMcvList
            ) =>
        {
            Some(PairRule::BpcharText(operator))
        }
        (B::Time(_), B::Interval(_)) | (B::Interval(_), B::Time(_)) => Some(PairRule::TimeInterval),
        _ => None,
    }
}

/// Whether both operands use the same ordered built-in type.
fn ordered_builtin<H: Clone + Ord + core::fmt::Debug>(
    left: Option<&Type<H>>,
    right: Option<&Type<H>>,
) -> bool {
    let (Some(left), Some(right)) = (left.and_then(Type::builtin), right.and_then(Type::builtin))
    else {
        return false;
    };
    left.catalog_name() == right.catalog_name()
        && matches!(
            left.catalog_name(),
            "uuid"
                | "timestamptz"
                | "time"
                | "timetz"
                | "interval"
                | "bytea"
                | "inet"
                | "cidr"
                | "macaddr"
                | "macaddr8"
                | "jsonb"
                | "bit"
                | "varbit"
                | "money"
        )
}

/// The operands with their unknown-literal types resolved against the other
/// operand, with what reading a literal raises, and both untyped operands
/// read as text under the default collation.
fn resolve_unknown_sides<C: Context>(
    left: Evaluation<C::Type>,
    right: Evaluation<C::Type>,
    context: &C,
) -> (Evaluation<C::Type>, Evaluation<C::Type>, Parsing) {
    match (left.is_untyped(), right.is_untyped()) {
        (true, false) => {
            let (left, parsing) = read_unknown(left, right.ty(), context);
            (left, right, parsing)
        }
        (false, true) => {
            let (right, parsing) = read_unknown(right, left.ty(), context);
            (left, right, parsing)
        }
        (true, true) => {
            let text = || Type::Builtin(BuiltinType::Text);
            let left = if left.scalar(context) == ScalarType::UnknownLiteral {
                left.with_type(text())
            } else {
                left
            };
            let right = if right.scalar(context) == ScalarType::UnknownLiteral {
                right.with_type(text())
            } else {
                right
            };
            (left, right, Parsing::default())
        }
        _ => (left, right, Parsing::default()),
    }
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeSet;

    use sql_values::postgres::{BuiltinType, IntegerType, PgValue};
    use sqlparser::ast::BinaryOperator;
    use sqlstate::pg;

    use crate::{
        Raises,
        domain::{Evaluation, Unlisted, Values},
        scalar::{TextRules, Type},
        test_context::{ColumnContext, read},
    };

    fn comparison(
        left: Evaluation,
        operator: &BinaryOperator,
        right: Evaluation,
    ) -> crate::Comparison {
        super::comparison(left, operator, right, &ColumnContext::new())
    }

    fn int(ty: IntegerType) -> Evaluation {
        let ty = match ty {
            IntegerType::Smallint => BuiltinType::Smallint,
            IntegerType::Integer => BuiltinType::Integer,
            IntegerType::Bigint => BuiltinType::Bigint,
        };
        Evaluation::new(Type::Builtin(ty), true, Raises::Never, Values::Unlisted(Unlisted::any()))
    }

    fn numeric() -> Evaluation {
        Evaluation::new(
            Type::Builtin(BuiltinType::Numeric(None)),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
    }

    fn text(rules: TextRules) -> Evaluation {
        Evaluation::new(
            Type::Builtin(BuiltinType::Text),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
        .with_collation(rules)
    }

    fn listed(values: impl IntoIterator<Item = PgValue>) -> BTreeSet<PgValue> {
        values.into_iter().collect()
    }

    #[test]
    fn number_pairs_compare_across_widths_and_numeric() {
        let i2 = int(IntegerType::Smallint);
        let i4 = int(IntegerType::Integer);
        let i8 = int(IntegerType::Bigint);
        for pair in
            [(i2.clone(), i8.clone()), (i4.clone(), numeric()), (i2, i4), (numeric(), numeric())]
        {
            let result = read(
                ColumnContext::new()
                    .with_column("a", pair.0.clone())
                    .with_column("b", pair.1.clone()),
                "a = b",
            );
            assert!(result.may_be_true(), "a = b may be true for {pair:?}");
            assert!(result.may_be_false());
            assert!(result.may_be_null());
            assert!(!result.may_raise());
        }
        // Values compare by value across the types, so a shared constant is
        // a certainty once both sides list it.
        let result = read(
            ColumnContext::new()
                .with_column(
                    "a",
                    Evaluation::known(PgValue::Integer(3), Type::Builtin(BuiltinType::Smallint)),
                )
                .with_column(
                    "b",
                    Evaluation::known(
                        PgValue::Numeric(sql_values::postgres::PgNumeric::from(3_i64)),
                        Type::Builtin(BuiltinType::Numeric(None)),
                    ),
                ),
            "a = b",
        );
        assert!(result.may_be_true());
        assert!(!result.may_be_false());
        assert!(!result.may_be_null());
    }

    #[test]
    fn unknown_literals_resolve_against_each_type() {
        // Against a listed value, the resolved literal decides the pair.
        let i4 = Evaluation::known(PgValue::Integer(5), Type::Builtin(BuiltinType::Integer));
        let resolved = comparison(
            Evaluation::known(PgValue::Text("5".to_string()), Type::Builtin(BuiltinType::Unknown)),
            &BinaryOperator::Eq,
            i4,
        );
        assert!(resolved.rows.may_be_true());
        assert!(!resolved.rows.may_be_false());

        let resolved = comparison(
            Evaluation::known(PgValue::Text("5".to_string()), Type::Builtin(BuiltinType::Unknown)),
            &BinaryOperator::Eq,
            numeric(),
        );
        assert!(resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());

        // The resolution raises on a member the type rejects.
        let resolved = comparison(
            Evaluation::known(
                PgValue::Text("5.5".to_string()),
                Type::Builtin(BuiltinType::Unknown),
            ),
            &BinaryOperator::Eq,
            Evaluation::known(PgValue::Integer(5), Type::Builtin(BuiltinType::Integer)),
        );
        assert!(resolved.raises.may_raise());
        assert!(!resolved.rows.may_be_true());
        assert!(!resolved.rows.may_be_false());

        // An unfamiliar spelling is left undecided and raises nothing.
        let resolved = comparison(
            Evaluation::known(
                PgValue::Text("NaN".to_string()),
                Type::Builtin(BuiltinType::Unknown),
            ),
            &BinaryOperator::Eq,
            numeric(),
        );
        assert!(!resolved.raises.may_raise());
        assert!(resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());

        // A boolean literal resolves against a boolean column.
        let resolved = comparison(
            Evaluation::known(PgValue::Text("t".to_string()), Type::Builtin(BuiltinType::Unknown)),
            &BinaryOperator::Eq,
            Evaluation::known(PgValue::Boolean(true), Type::Builtin(BuiltinType::Boolean)),
        );
        assert!(resolved.rows.may_be_true());
        assert!(!resolved.rows.may_be_false());
        let resolved = comparison(
            Evaluation::known(PgValue::Text("x".to_string()), Type::Builtin(BuiltinType::Unknown)),
            &BinaryOperator::Eq,
            Evaluation::known(PgValue::Boolean(true), Type::Builtin(BuiltinType::Boolean)),
        );
        assert!(resolved.raises.may_raise());

        // Date and timestamp literals resolve against their columns.
        let date = sql_values::postgres::parse_date("2026-01-01").expect("a valid date");
        let resolved = comparison(
            Evaluation::known(PgValue::Date(date), Type::Builtin(BuiltinType::Date)),
            &BinaryOperator::Eq,
            Evaluation::known(
                PgValue::Text("2026-01-01".to_string()),
                Type::Builtin(BuiltinType::Unknown),
            ),
        );
        assert!(resolved.rows.may_be_true());
        assert!(!resolved.rows.may_be_false());
        let timestamp = sql_values::postgres::parse_timestamp("2026-01-01 03:00:00")
            .expect("a valid timestamp");
        let resolved = comparison(
            Evaluation::known(
                PgValue::Timestamp(timestamp),
                Type::Builtin(BuiltinType::Timestamp(None)),
            ),
            &BinaryOperator::Eq,
            Evaluation::known(
                PgValue::Text("2026-01-01 03:00:00".to_string()),
                Type::Builtin(BuiltinType::Unknown),
            ),
        );
        assert!(resolved.rows.may_be_true());
        assert!(!resolved.rows.may_be_false());
        // Every spelling `date_in` reads resolves, and one whose reading the
        // `DateStyle` field order decides is undecided, not an error.
        let resolved = comparison(
            Evaluation::known(PgValue::Date(date), Type::Builtin(BuiltinType::Date)),
            &BinaryOperator::Eq,
            Evaluation::known(
                PgValue::Text("Jan 1 2026".to_string()),
                Type::Builtin(BuiltinType::Unknown),
            ),
        );
        assert!(resolved.rows.may_be_true());
        assert!(!resolved.rows.may_be_false());
        let resolved = comparison(
            Evaluation::known(PgValue::Date(date), Type::Builtin(BuiltinType::Date)),
            &BinaryOperator::Eq,
            Evaluation::known(
                PgValue::Text("01/01/2026".to_string()),
                Type::Builtin(BuiltinType::Unknown),
            ),
        );
        assert!(resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());
    }

    #[test]
    fn unknown_literals_stay_open_against_setting_dependent_types() {
        // An operand of a type the model does not read may match the literal.
        let resolved = comparison(
            Evaluation::known(PgValue::Text("a".to_string()), Type::Builtin(BuiltinType::Unknown)),
            &BinaryOperator::Eq,
            Evaluation::new(None, true, Raises::Never, Values::Unlisted(Unlisted::any())),
        );
        assert!(resolved.raises.may_raise());
        assert!(resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());

        // Both untyped operands read as text under the default collation.
        let resolved = comparison(
            Evaluation::known(PgValue::Text("a".to_string()), Type::Builtin(BuiltinType::Unknown)),
            &BinaryOperator::Eq,
            Evaluation::known(PgValue::Text("b".to_string()), Type::Builtin(BuiltinType::Unknown)),
        );
        assert!(!resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());
        let resolved = comparison(
            Evaluation::known(PgValue::Text("a".to_string()), Type::Builtin(BuiltinType::Unknown)),
            &BinaryOperator::Lt,
            Evaluation::known(PgValue::Text("b".to_string()), Type::Builtin(BuiltinType::Unknown)),
        );
        assert!(resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());
    }

    #[test]
    fn dates_compare_against_timestamps_at_midnight() {
        // A listed date reads as its midnight against a timestamp.
        let date = sql_values::postgres::parse_date("2026-01-01").expect("a valid date");
        let timestamp = sql_values::postgres::parse_timestamp("2026-01-01 00:00:00")
            .expect("a valid timestamp");
        let resolved = comparison(
            Evaluation::known(PgValue::Date(date), Type::Builtin(BuiltinType::Date)),
            &BinaryOperator::Eq,
            Evaluation::known(
                PgValue::Timestamp(timestamp),
                Type::Builtin(BuiltinType::Timestamp(None)),
            ),
        );
        assert!(resolved.rows.may_be_true());
        assert!(!resolved.rows.may_be_false());
        let resolved = comparison(
            Evaluation::known(
                PgValue::Timestamp(timestamp),
                Type::Builtin(BuiltinType::Timestamp(None)),
            ),
            &BinaryOperator::Gt,
            Evaluation::known(PgValue::Date(date), Type::Builtin(BuiltinType::Date)),
        );
        assert!(!resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());

        // An unlisted date stays open, and the comparison never raises.
        let date_column = Evaluation::new(
            Type::Builtin(BuiltinType::Date),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let resolved = comparison(
            date_column,
            &BinaryOperator::Eq,
            Evaluation::known(
                PgValue::Timestamp(timestamp),
                Type::Builtin(BuiltinType::Timestamp(None)),
            ),
        );
        assert!(!resolved.raises.may_raise());
        assert!(resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());

        // End to end, through the typed literals the parser reads.
        let result =
            read(ColumnContext::new(), "DATE '2026-01-01' = TIMESTAMP '2026-01-01 00:00:00'");
        assert!(result.may_be_true());
        assert!(!result.may_be_false());
        assert!(!result.may_raise());
    }

    /// `date_cmp_timestamp` places a date past the timestamp range after
    /// every finite timestamp, without raising.
    #[test]
    fn a_date_past_the_timestamp_range_compares_without_raising() {
        let after =
            read(ColumnContext::new(), "DATE '5874897-12-31' > TIMESTAMP '2000-01-01 00:00:00'");
        assert!(after.may_be_true());
        assert!(!after.may_be_false());
        assert!(!after.may_raise());
        let equal =
            read(ColumnContext::new(), "DATE '5874897-12-31' = TIMESTAMP '2000-01-01 00:00:00'");
        assert!(!equal.may_be_true());
        assert!(equal.may_be_false());
        assert!(!equal.may_raise());
    }

    /// PostgreSQL holds dates from 4714-11-24 BC.
    #[test]
    fn the_earliest_date_is_4714_11_24_bc() {
        let result = read(ColumnContext::new(), "DATE '4713-01-01 BC' - 1 = DATE '4714-12-31 BC'");
        assert!(result.may_be_true());
        assert!(!result.may_be_false());
        assert!(!result.may_raise());
    }

    fn text_of(rules: TextRules, value: &str) -> Evaluation {
        Evaluation::known(PgValue::Text(value.to_string()), Type::Builtin(BuiltinType::Text))
            .with_collation(rules)
    }

    /// A quantified comparison the pair analysis cannot decide keeps both
    /// outcomes.
    #[test]
    fn an_undecided_quantified_comparison_stays_open() {
        let column =
            |ty| Evaluation::new(ty, true, Raises::Never, Values::Unlisted(Unlisted::any()));
        let context = || {
            ColumnContext::new()
                .with_column("b", column(Type::Builtin(BuiltinType::Boolean)))
                .with_column("d", column(Type::Builtin(BuiltinType::Date)))
                .with_column("t", column(Type::Builtin(BuiltinType::Text)))
        };
        for sql in [
            "b < ANY (ARRAY[true])",
            "d = ANY (ARRAY[DATE '2020-01-01'])",
            "d < ALL (ARRAY[DATE '2020-01-01'])",
            "t < ANY (ARRAY['a'])",
        ] {
            let result = read(context(), sql);
            assert!(result.may_be_true() && result.may_be_false(), "{sql}");
        }
    }

    /// Two different implicit collations leave none to compare under, and
    /// PostgreSQL refuses two different explicit ones.
    #[test]
    fn conflicting_collations_raise_by_how_they_were_derived() {
        let named = |id, explicit| {
            TextRules {
                collation: crate::scalar::Collation::Named(id),
                explicit,
                ..TextRules::DEFAULT
            }
        };
        for (explicit, sqlstate) in
            [(false, pg::INDETERMINATE_COLLATION), (true, pg::COLLATION_MISMATCH)]
        {
            let resolved = comparison(
                text_of(named(0, explicit), "a"),
                &BinaryOperator::Eq,
                text_of(named(1, explicit), "b"),
            );
            assert_eq!(resolved.raises, Raises::Only(sqlstate), "{explicit}");
        }
    }

    #[test]
    fn text_compares_under_its_collation() {
        // An unlisted column against a literal keeps every open pair open.
        let resolved = comparison(
            text(TextRules::DEFAULT),
            &BinaryOperator::Eq,
            text_of(TextRules::DEFAULT, "a"),
        );
        assert!(resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());
        assert!(resolved.rows.all_true);
        let resolved = comparison(
            text(TextRules::UNKNOWN),
            &BinaryOperator::Eq,
            text_of(TextRules::UNKNOWN, "a"),
        );
        assert!(resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());
        assert!(resolved.rows.all_true);
        let resolved =
            comparison(text(TextRules::C), &BinaryOperator::Lt, text_of(TextRules::C, "a"));
        assert!(resolved.rows.all_true);
        assert!(resolved.rows.all_false);
        let resolved = comparison(
            text(TextRules::DEFAULT),
            &BinaryOperator::Lt,
            text_of(TextRules::DEFAULT, "a"),
        );
        assert!(resolved.rows.all_true);
        assert!(resolved.rows.all_false);

        // Equality decides only under an identity collation.
        let a = text_of(TextRules::DEFAULT, "a");
        let b = text_of(TextRules::DEFAULT, "b");
        let resolved = comparison(a.clone(), &BinaryOperator::Eq, b);
        assert!(!resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());
        // The unknown collation may equate the two spellings, so the
        // inequality stays open on both sides.
        let resolved = comparison(a, &BinaryOperator::NotEq, text_of(TextRules::UNKNOWN, "b"));
        assert!(resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());

        // Ordering decides only under a byte collation.
        let a = text_of(TextRules::C, "a");
        let b = text_of(TextRules::C, "b");
        let resolved = comparison(a.clone(), &BinaryOperator::Lt, b.clone());
        assert!(resolved.rows.may_be_true());
        assert!(!resolved.rows.may_be_false());
        let resolved = comparison(a, &BinaryOperator::Gt, b);
        assert!(!resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());
        let a = text_of(TextRules::DEFAULT, "a");
        let b = text_of(TextRules::DEFAULT, "b");
        let resolved = comparison(a, &BinaryOperator::LtEq, b);
        assert!(resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());

        // A listed column against a literal keeps every open pair open.
        let both = Evaluation::new(
            Type::Builtin(BuiltinType::Text),
            false,
            Raises::Never,
            Values::Listed(listed([
                PgValue::Text("a".to_string()),
                PgValue::Text("b".to_string()),
            ])),
        );
        let resolved =
            comparison(both.clone(), &BinaryOperator::Eq, text_of(TextRules::DEFAULT, "a"));
        assert!(resolved.rows.may_be_true());
        assert!(resolved.rows.may_be_false());

        // Byte order over two listed values decides every pair.
        let resolved = comparison(
            text_of(TextRules::C, "a"),
            &BinaryOperator::LtEq,
            text_of(TextRules::C, "b"),
        );
        assert!(resolved.rows.may_be_true());
        assert!(!resolved.rows.may_be_false());
    }

    #[test]
    fn booleans_compare_by_value() {
        let flag = Evaluation::new(
            Type::Builtin(BuiltinType::Boolean),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let result = read(ColumnContext::new().with_column("flag", flag), "flag = true");
        assert!(result.may_be_true());
        assert!(result.may_be_false());
        assert!(result.may_be_null());

        let result = read(
            ColumnContext::new().with_column(
                "flag",
                Evaluation::known(PgValue::Boolean(true), Type::Builtin(BuiltinType::Boolean)),
            ),
            "flag <> true",
        );
        assert!(!result.may_be_true());
        assert!(result.may_be_false());
        assert!(!result.may_be_null());

        let result = read(
            ColumnContext::new().with_column(
                "flag",
                Evaluation::new(
                    Type::Builtin(BuiltinType::Boolean),
                    true,
                    Raises::Never,
                    Values::Unlisted(Unlisted::any()),
                ),
            ),
            "flag > true",
        );
        assert!(!result.may_raise());
        assert!(!result.may_be_true());
        assert!(result.may_be_false());
        assert!(result.may_be_null());
    }

    #[test]
    fn a_non_comparison_operator_between_comparable_values_is_refused() {
        let result = comparison(int(IntegerType::Integer), &BinaryOperator::Plus, numeric());
        assert_eq!(result.rows, crate::RowKinds::NONE);
        assert!(result.raises.may_raise());
    }

    #[test]
    fn an_always_null_side_raises_only_for_a_refused_pair() {
        let refused = read(ColumnContext::new(), "NULL::int = '5'::text");
        assert!(refused.may_raise());
        let untyped = read(ColumnContext::new(), "NULL = 1");
        assert!(untyped.is_always_null());
        assert!(!untyped.may_raise());
    }

    #[test]
    fn a_comparison_outside_its_category_raises() {
        let i4 = int(IntegerType::Integer);
        let result = read(
            ColumnContext::new().with_column("a", i4).with_column("b", text(TextRules::DEFAULT)),
            "a = b",
        );
        assert!(result.may_raise());
        assert!(!result.may_be_true());
        assert!(!result.may_be_false());
    }

    #[test]
    fn an_impossible_side_decides_before_resolution() {
        let impossible = Evaluation::impossible(Type::Builtin(BuiltinType::Integer));
        let result = read(ColumnContext::new().with_column("a", impossible), "a = 1");
        assert!(!result.may_be_true());
        assert!(!result.may_be_false());
        assert!(!result.may_be_null());
        assert!(!result.may_raise());
    }

    #[test]
    fn a_raising_side_leaves_no_pair() {
        let result = read(ColumnContext::new(), "1 / 0 = 1");
        assert!(result.may_raise());
        assert!(!result.may_be_true());
        assert!(!result.may_be_false());
        assert!(!result.may_be_null());
    }

    #[test]
    fn a_multi_value_unknown_literal_reinterprets_each_member() {
        let values =
            BTreeSet::from([PgValue::Text("1".to_string()), PgValue::Text("2".to_string())]);
        let literal = Evaluation::new(
            Type::Builtin(BuiltinType::Unknown),
            false,
            Raises::Never,
            Values::Listed(values),
        );
        let resolved = crate::forward::fold::reinterpret_unknown(
            literal,
            Some(&Type::Builtin(BuiltinType::Integer)),
            &ColumnContext::new(),
        );
        let Values::Listed(listed) = resolved.values() else { panic!("the literal is listed") };
        assert_eq!(listed, &BTreeSet::from([PgValue::Integer(1), PgValue::Integer(2)]));
        let literal = Evaluation::new(
            Type::Builtin(BuiltinType::Unknown),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        );
        let resolved = crate::forward::fold::reinterpret_unknown(
            literal,
            Some(&Type::Builtin(BuiltinType::Integer)),
            &ColumnContext::new(),
        );
        assert!(matches!(resolved.values(), Values::Unlisted(_)));
        assert!(resolved.may_be_null());
    }

    /// A column of the type `sql` spells, as a table definition spells it.
    fn spelled_column(sql: &str) -> Evaluation {
        let data_type = sqlparser::parser::Parser::new(&sqlparser::dialect::PostgreSqlDialect {})
            .try_with_sql(sql)
            .and_then(|mut parser| parser.parse_data_type())
            .expect("a data type");
        Evaluation::new(
            crate::builtin_type(&data_type).map(Type::Builtin),
            true,
            Raises::Never,
            Values::Unlisted(Unlisted::any()),
        )
    }

    /// The array a context answers `ARRAY(query)` with for a query projecting
    /// `column`, never `NULL` and of unlisted values.
    fn query_array(column: &Evaluation) -> Evaluation {
        let ty = column.ty().and_then(|ty| ty.array(&ColumnContext::new()));
        Evaluation::new(ty, false, Raises::Never, Values::Unlisted(Unlisted::any()))
    }

    /// The columns of `uuid`, `timestamptz`, `inet`, `json`, `point`,
    /// `citext`, `timestamp`, `jsonb` and a `public.inet`, and a query
    /// projecting `uuid`, which `ARRAY(SELECT p FROM t)` collects.
    fn typed_columns() -> ColumnContext {
        ColumnContext::new()
            .with_column("p", spelled_column("UUID"))
            .with_column("e", spelled_column("TIMESTAMP WITH TIME ZONE"))
            .with_column("i", spelled_column("pg_catalog.INET"))
            .with_column("j", spelled_column("JSON"))
            .with_column("g", spelled_column("POINT"))
            .with_column("c", spelled_column("citext"))
            .with_column("d", spelled_column("TIMESTAMP"))
            .with_column("b", spelled_column("JSONB"))
            .with_column("o", spelled_column("public.inet"))
            .with_query(crate::Rows { none: true, one: true, many: true }, spelled_column("UUID"))
            .with_expression("ARRAY(SELECT p FROM t)", query_array(&spelled_column("UUID")))
    }

    #[test]
    fn two_values_of_one_ordered_builtin_type_compare_without_raising() {
        for condition in [
            "p = p",
            "p <> p",
            "p < p",
            "p >= p",
            "p IS NOT DISTINCT FROM p",
            "p IS DISTINCT FROM p",
            "p IN (p, p)",
            "p NOT IN (p, p)",
            "p IN (SELECT p FROM t)",
            "p = ANY (SELECT p FROM t)",
            "p = ANY (ARRAY[p, p])",
            "p = ANY (ARRAY(SELECT p FROM t))",
            "p <> ALL (ARRAY(SELECT p FROM t))",
            "e = e",
            "e > CURRENT_TIMESTAMP",
            "i <= i",
            "b = b",
        ] {
            let result = read(typed_columns(), condition);
            assert!(!result.may_raise(), "{condition} never raises");
            assert!(result.may_be_true() && result.may_be_false(), "{condition} takes both truths");
        }
    }

    #[test]
    fn temporal_constants_use_postgres_value_order() {
        use sql_values::postgres::{BuiltinType, IntervalTypmod, Literal, cast_literal};

        for (target, left, right, operator) in [
            (
                BuiltinType::TimestampTz(None),
                "2000-01-01 00:00+00",
                "1999-12-31 19:00-05",
                BinaryOperator::Eq,
            ),
            (BuiltinType::Time(None), "23:59:59", "24:00:00", BinaryOperator::Lt),
            (BuiltinType::TimeTz(None), "12:00:00+02", "10:00:00+00", BinaryOperator::Lt),
            (
                BuiltinType::Interval(IntervalTypmod::UNMODIFIED),
                "1 month",
                "30 days",
                BinaryOperator::Eq,
            ),
        ] {
            let operand = |input| {
                Evaluation::known(
                    cast_literal(Literal::Quoted(input), target).unwrap().into(),
                    Type::Builtin(target),
                )
            };
            let result = comparison(operand(left), &operator, operand(right));
            assert!(result.rows.may_be_true(), "{target}");
            assert!(!result.rows.may_be_false(), "{target}");
            assert!(!result.raises.may_raise(), "{target}");
        }
    }

    /// Two `uuid` values under each operator, as PostgreSQL 18 answers
    /// them, spelled in upper case and without hyphens, and against an
    /// untyped literal, a `NULL` and a column.
    #[test]
    fn uuid_constants_compare_as_postgres_orders_them() {
        const UUID: &str = "6f1c2b3a-0d4e-4f5a-8b6c-7d8e9f0a1b2c";
        let operators = ["=", "<>", "<", "<=", ">", ">="];
        for (left, right, answers) in [
            (UUID, UUID, [true, false, false, true, false, true]),
            (UUID, "6F1C2B3A-0D4E-4F5A-8B6C-7D8E9F0A1B2C", [true, false, false, true, false, true]),
            (UUID, "6f1c2b3a0d4e4f5a8b6c7d8e9f0a1b2c", [true, false, false, true, false, true]),
            (UUID, "6f1c2b3a-0d4e-4f5a-8b6c-7d8e9f0a1b2d", [false, true, true, true, false, false]),
            (
                "00000000-0000-0000-0000-0000000000ff",
                "01000000-0000-0000-0000-000000000000",
                [false, true, true, true, false, false],
            ),
        ] {
            for (operator, answer) in operators.into_iter().zip(answers) {
                for condition in [
                    format!("'{left}'::uuid {operator} '{right}'::uuid"),
                    format!("'{left}'::uuid {operator} '{right}'"),
                ] {
                    let result = read(ColumnContext::new(), &condition);
                    assert_eq!(result.may_be_true(), answer, "{condition}");
                    assert_eq!(result.may_be_false(), !answer, "{condition}");
                    assert!(!result.may_raise(), "{condition} never raises");
                }
            }
        }
        for operator in operators {
            let condition = format!("'{UUID}'::uuid {operator} NULL::uuid");
            let result = read(ColumnContext::new(), &condition);
            assert!(result.is_always_null(), "{condition}");
            assert!(!result.may_raise(), "{condition} never raises");
            let condition = format!("p {operator} '{UUID}'::uuid");
            let result = read(typed_columns(), &condition);
            assert!(result.may_be_true() && result.may_be_false(), "{condition}");
            assert!(!result.may_raise(), "{condition} never raises");
        }
    }

    #[test]
    fn bpchar_equality_under_the_default_collation_is_deterministic() {
        use sql_values::postgres::PgBpchar;

        let operand = |input: &str| {
            Evaluation::known(
                PgValue::Bpchar(PgBpchar::new(alloc::string::String::from(input))),
                Type::Builtin(BuiltinType::Bpchar(None)),
            )
        };
        let result = comparison(operand("a"), &BinaryOperator::Eq, operand("A"));
        assert!(!result.rows.may_be_true());
        assert!(result.rows.may_be_false());
    }

    /// PostgreSQL has no operator between a `json` and any value, so the
    /// comparison raises whatever the values, `NULL` included.
    #[test]
    fn a_json_comparison_raises() {
        for condition in [
            "j = j",
            "j < j",
            "j = b",
            "b <> j",
            "j IN (j)",
            "CAST(NULL AS json) = CAST(NULL AS json)",
            "CAST(NULL AS json) = j",
        ] {
            let result = read(typed_columns(), condition);
            assert!(result.may_raise(), "{condition} raises");
            assert!(!result.may_be_true() && !result.may_be_false(), "{condition} has no truth");
        }
    }

    #[test]
    fn a_type_without_a_btree_order_or_a_pair_of_types_may_raise() {
        for condition in [
            "j = j",
            "g = g",
            "c = c",
            "o = o",
            "p = b",
            "p = 'x'",
            "b = ANY (ARRAY(SELECT p FROM t))",
        ] {
            assert!(read(typed_columns(), condition).may_raise(), "{condition} may raise");
        }
    }

    /// An enum value against an array a query builds of its own enum and
    /// one of another enum, and arrays of the one enum and of two.
    #[test]
    fn an_array_element_keeps_its_enum_type() {
        let condition = "k = ANY (ARRAY(SELECT k FROM t))";
        let context = |element: &str| {
            EnumContext {
                query_element: element.to_string(),
                labels: ["note".to_string(), "task".to_string()],
            }
        };
        let read = |mut context: EnumContext, condition: &str| {
            crate::evaluate(
                &crate::test_context::parse(condition),
                &sqlparser::dialect::PostgreSqlDialect {},
                &mut context,
                &crate::Guarantees::new(),
            )
            .expect("the context resolves")
        };
        let own = read(context("kinds"), condition);
        assert!(!own.may_raise(), "{condition} over its own enum never raises");
        assert!(own.may_be_true() && own.may_be_false(), "{condition} takes both truths");
        assert!(read(context("states"), condition).may_raise(), "another enum may raise");
        assert!(!read(context("kinds"), "ARRAY[k] = ARRAY[k]").may_raise());
        // PostgreSQL has no operator between arrays of two enums.
        assert!(read(context("kinds"), "ARRAY[k] = ARRAY[s]").may_raise());
    }

    #[test]
    fn unresolved_enum_expressions_and_domain_arrays_remain_unknown() {
        let mut context = EnumContext {
            query_element: "kinds".to_string(),
            labels: ["note".to_string(), "task".to_string()],
        };
        for expression in ["missing", "unknown_function(k)"] {
            let evaluation = crate::evaluate(
                &crate::test_context::parse(expression),
                &sqlparser::dialect::PostgreSqlDialect {},
                &mut context,
                &crate::Guarantees::new(),
            )
            .expect("context resolves");
            assert!(evaluation.may_raise());
            assert!(evaluation.ty().is_none());
        }
        assert_eq!(Type::Catalog("kind_domain".to_string()).array(&context), None);
    }

    #[test]
    fn enum_domains_have_no_comparison_order() {
        use crate::EvalDialect;

        let context = EnumContext {
            query_element: "kinds".to_string(),
            labels: ["note".to_string(), "task".to_string()],
        };
        let domain = Evaluation::unknown(Type::Catalog("kind_domain".to_string()));
        let enumeration = Evaluation::unknown(Type::Catalog("kinds".to_string()));
        let literal = Evaluation::known(
            PgValue::Text("note".to_string()),
            Type::Builtin(BuiltinType::Unknown),
        );
        for other in [&domain, &enumeration, &literal] {
            for (left, right) in [(&domain, other), (other, &domain)] {
                assert_eq!(
                    sqlparser::dialect::PostgreSqlDialect {}
                        .comparison_order(left, right, &context,),
                    None,
                );
            }
        }
    }

    struct EnumContext {
        query_element: alloc::string::String,
        labels: [alloc::string::String; 2],
    }

    impl crate::Context for EnumContext {
        type Reference = alloc::string::String;
        type Type = alloc::string::String;
        type Operator = core::convert::Infallible;
        type Function = core::convert::Infallible;
        type Cast = core::convert::Infallible;
        type OperatorFamily = core::convert::Infallible;
        type Error = core::convert::Infallible;

        fn reference(
            &mut self,
            expression: &sqlparser::ast::Expr,
        ) -> Result<Option<crate::Resolved<Self::Reference, Self::Type>>, Self::Error> {
            let name = expression.to_string();
            let handle = match name.as_str() {
                "k" => "kinds",
                "s" => "states",
                _ => return Ok(None),
            };
            Ok(Some(crate::Resolved {
                reference: name,
                evaluation: Evaluation::new(
                    Type::Catalog(handle.to_string()),
                    true,
                    Raises::Never,
                    Values::Unlisted(Unlisted::any()),
                ),
            }))
        }

        fn callees(
            &mut self,
            _call: &sqlparser::ast::Function,
        ) -> Result<alloc::vec::Vec<crate::Callee<Self::Type>>, Self::Error> {
            Ok(alloc::vec::Vec::new())
        }

        fn expression(
            &mut self,
            expression: &sqlparser::ast::Expr,
        ) -> Result<Option<Evaluation<Self::Type>>, Self::Error> {
            Ok((expression.to_string() == "ARRAY(SELECT k FROM t)").then(|| {
                Evaluation::new(
                    Type::Catalog(alloc::format!("_{}", self.query_element)),
                    false,
                    Raises::Never,
                    Values::Unlisted(Unlisted::any()),
                )
            }))
        }

        fn enum_labels(&self, handle: &Self::Type) -> Option<&[alloc::string::String]> {
            matches!(handle.as_str(), "kinds" | "states").then_some(self.labels.as_slice())
        }

        fn domain_base(&self, handle: &Self::Type) -> Option<Type<Self::Type>> {
            (handle == "kind_domain").then(|| Type::Catalog("kinds".to_string()))
        }

        fn array_element(&self, handle: &Self::Type) -> Option<Type<Self::Type>> {
            handle.strip_prefix('_').map(|element| Type::Catalog(element.to_string()))
        }

        fn array_type(&self, element: &Type<Self::Type>) -> Option<Type<Self::Type>> {
            match element {
                Type::Catalog(handle) if matches!(handle.as_str(), "kinds" | "states") => {
                    Some(Type::Catalog(alloc::format!("_{handle}")))
                }
                _ => None,
            }
        }
    }

    #[test]
    fn distinct_enum_handles_with_identical_labels_refuse_comparison() {
        let context = EnumContext {
            query_element: "kinds".to_string(),
            labels: ["note".to_string(), "task".to_string()],
        };
        let operand = |handle: &str| {
            Evaluation::known(PgValue::Text("note".to_string()), Type::Catalog(handle.to_string()))
        };
        let same =
            super::comparison(operand("kinds"), &BinaryOperator::Eq, operand("kinds"), &context);
        assert!(!same.raises.may_raise());
        assert!(same.rows.may_be_true());
        assert!(!same.rows.may_be_false());
        let distinct =
            super::comparison(operand("kinds"), &BinaryOperator::Eq, operand("states"), &context);
        assert!(distinct.raises.may_raise());
        assert!(!distinct.rows.may_be_true());
        assert!(!distinct.rows.may_be_false());
    }
}
