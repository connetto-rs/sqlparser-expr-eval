//! Comparisons between two row constructors, read field by field as
//! PostgreSQL rewrites them.

use alloc::{string::String, vec::Vec};

use sql_values::postgres::BuiltinType;
use sqlparser::ast::{BinaryOperator, Expr};
use sqlstate::{SqlState, pg};

use super::{State, fold, forward, functions, resolved};
use crate::{
    Context, ContextFreeDialect, Evaluation, Outcomes, Type,
    raises::{Errors, Parsing},
    refusal, support,
};

/// The field readings of a row comparison combined under `AND` or `OR`.
struct Chain {
    and: bool,
    outcomes: Outcomes,
    raises: Errors,
    deciding: bool,
}

impl Chain {
    fn new(and: bool) -> Self {
        let outcomes = if and { Outcomes::TRUE } else { Outcomes::FALSE };
        Self { and, outcomes, raises: Errors::default(), deciding: false }
    }

    fn push<Handle: Clone + Ord + core::fmt::Debug>(&mut self, field: &Evaluation<Handle>) {
        let outcomes = field.outcomes();
        let combine = if self.and { support::and_outcomes_set } else { support::or_outcomes_set };
        self.outcomes = combine(self.outcomes, outcomes);
        self.deciding |= if self.and { outcomes.falsity } else { outcomes.truth };
        self.raises |= field.errors();
    }

    /// The combined reading, where a field that decides the chain may run
    /// first and spare the engine a field that would raise.
    fn finish<Handle: Clone + Ord + core::fmt::Debug>(self) -> Evaluation<Handle> {
        let decided = if self.and { Outcomes::FALSE } else { Outcomes::TRUE };
        let outcomes = if self.deciding { self.outcomes.union(decided) } else { self.outcomes };
        Evaluation::deciding(outcomes, self.raises)
    }
}

/// `(left, ...) op (right, ...)` for `op` `=` or `<>`, each field pair
/// compared by `op`, under `AND` for `=` and `OR` for `<>`.
pub(super) fn comparison<C: Context>(
    state: &mut State<'_, C>,
    left: &[&Expr],
    op: &BinaryOperator,
    right: &[&Expr],
) -> Result<Evaluation<C::Type>, C::Error> {
    if left.len() != right.len() {
        return Ok(Evaluation::raising(
            Type::Builtin(BuiltinType::Boolean),
            Some(pg::SYNTAX_ERROR),
        )
        .with_parsing(Parsing::unmodelled()));
    }
    let mut chain = Chain::new(*op == BinaryOperator::Eq);
    for (left, right) in left.iter().zip(right) {
        chain.push(&fold::comparison(state, left, op, right)?);
    }
    Ok(chain.finish())
}

/// [`comparison`] through the operator and the conversions the catalog
/// resolves for each field pair of `occurrence`.
pub(super) fn resolved<C: Context>(
    state: &mut State<'_, C>,
    occurrence: &Expr,
    left: &[&Expr],
    op: &BinaryOperator,
    right: &[&Expr],
) -> Result<Option<Evaluation<C::Type>>, C::Error> {
    if left.len() != right.len() {
        return Ok(Some(
            Evaluation::raising(Type::Builtin(BuiltinType::Boolean), Some(pg::SYNTAX_ERROR))
                .with_parsing(Parsing::unmodelled()),
        ));
    }
    let Some(comparisons) = state.context.row_coercions(occurrence)? else {
        return resolved::unresolved_operands(state, left.iter().chain(right).copied());
    };
    if comparisons.len() != left.len() {
        return Ok(Some(Evaluation::unknown(Type::Builtin(BuiltinType::Boolean))));
    }
    let mut chain = Chain::new(*op == BinaryOperator::Eq);
    for ((left, right), comparison) in left.iter().zip(right).zip(&comparisons) {
        let left_value = forward(state, left)?;
        let right_value = forward(state, right)?;
        let field = match comparison {
            Some(comparison) => {
                resolved::operator(state, comparison, left_value, right_value, Some((left, right)))?
            }
            None => Evaluation::unknown(Type::Builtin(BuiltinType::Boolean)),
        };
        chain.push(&field);
    }
    Ok(Some(chain.finish()))
}

/// A comparison of two row constructors.
pub(super) struct Compared<'e> {
    left: Vec<&'e Expr>,
    /// The operator comparing each field pair, `None` for one no message
    /// names.
    operator: Option<String>,
    right: Vec<&'e Expr>,
}

/// `expression` where it compares two row constructors field by field.
pub(super) fn compared<'e>(
    dialect: &dyn ContextFreeDialect,
    expression: &'e Expr,
) -> Option<Compared<'e>> {
    let (left, op, right) = match expression {
        Expr::BinaryOp { op: BinaryOperator::And | BinaryOperator::Or, .. } => return None,
        Expr::BinaryOp { left, op, right } => (left, op, right),
        Expr::IsDistinctFrom(left, right) | Expr::IsNotDistinctFrom(left, right) => {
            (left, &BinaryOperator::Eq, right)
        }
        _ => return None,
    };
    let (left, right) = support::row_operands(dialect, left, right)?;
    Some(Compared { left, operator: refusal::operator_name(op), right })
}

/// Reads the fields of `occurrence`, a row comparison the context refuses
/// with `sqlstate`, and words the refusal from the types of the first field
/// pair it resolves no operator for. PostgreSQL parses the left row, then the
/// right one, then compares the field pairs in order, so the literals of the
/// pairs before that one are read too.
pub(super) fn refused<C: Context>(
    state: &mut State<'_, C>,
    occurrence: &Expr,
    comparison: Compared<'_>,
    sqlstate: SqlState,
) -> Result<Option<String>, C::Error> {
    state.ordered = true;
    let mut read = |fields: Vec<&Expr>| {
        fields.into_iter().map(|field| forward(state, field)).collect::<Result<Vec<_>, _>>()
    };
    let left = read(comparison.left)?;
    let right = read(comparison.right)?;
    let fields = state.context.row_coercions(occurrence)?.unwrap_or_default();
    for ((left, right), field) in left.into_iter().zip(right).zip(&fields) {
        let Some(field) = field else {
            return Ok(comparison.operator.and_then(|operator| {
                refusal::binary_operator(
                    sqlstate,
                    refusal::operand_name(&left, state.context),
                    &operator,
                    refusal::operand_name(&right, state.context),
                )
            }));
        };
        resolved::operand(state, left, field.left.as_ref())?;
        resolved::operand(state, right, field.right.as_ref())?;
    }
    Ok(None)
}

/// `(left, ...) IS [NOT] DISTINCT FROM (right, ...)`, each field pair read
/// `IS DISTINCT FROM` under `OR`, which `IS NOT DISTINCT FROM` negates.
pub(super) fn distinct<C: Context>(
    state: &mut State<'_, C>,
    left: &[&Expr],
    right: &[&Expr],
    negated: bool,
) -> Result<Evaluation<C::Type>, C::Error> {
    if left.len() != right.len() {
        return Ok(Evaluation::raising(
            Type::Builtin(BuiltinType::Boolean),
            Some(pg::SYNTAX_ERROR),
        )
        .with_parsing(Parsing::unmodelled()));
    }
    let mut chain = Chain::new(false);
    for (left, right) in left.iter().zip(right) {
        chain.push(&functions::value_distinct(state, left, right, false)?);
    }
    let distinct = chain.finish();
    Ok(if negated {
        Evaluation::deciding(support::not_outcomes(distinct.outcomes()), distinct.errors())
    } else {
        distinct
    })
}

#[cfg(test)]
mod tests {
    use sql_values::postgres::BuiltinType;

    use crate::{
        Raises,
        domain::{Evaluation, Outcomes},
        scalar::Type,
        test_context::{ColumnContext, read},
    };

    /// The non-`NULL` integer columns `a` to `d`, none of which raises.
    fn integers() -> ColumnContext {
        ["a", "b", "c", "d"].into_iter().fold(ColumnContext::new(), |context, name| {
            context.with_column(
                name,
                Evaluation::unknown(Type::Builtin(BuiltinType::Integer))
                    .with_null(false)
                    .with_raises(Raises::Never),
            )
        })
    }

    #[test]
    fn a_row_comparison_reads_as_its_field_comparisons() {
        for (row, fields) in [
            ("(a, b) = (c, d)", "(a = c) AND (b = d)"),
            ("(a, b) <> (c, d)", "(a <> c) OR (b <> d)"),
            ("(a, b) = (a, b)", "(a = a) AND (b = b)"),
            ("(a, b) <> (a, b)", "(a <> a) OR (b <> b)"),
            ("ROW(a) = ROW(c)", "a = c"),
            ("(a, b, c) = (b, c, d)", "(a = b) AND (b = c) AND (c = d)"),
            ("(1, NULL) = (2, a)", "(1 = 2) AND (NULL = a)"),
            ("(1, NULL) = (1, a)", "(1 = 1) AND (NULL = a)"),
            ("(1, NULL) <> (2, a)", "(1 <> 2) OR (NULL <> a)"),
            ("(a, 1 / 0) = (c, 1)", "(a = c) AND (1 / 0 = 1)"),
            (
                "(a, b) IS DISTINCT FROM (c, NULL)",
                "a IS DISTINCT FROM c OR b IS DISTINCT FROM NULL",
            ),
            (
                "(a, NULL) IS NOT DISTINCT FROM (a, NULL)",
                "NOT (a IS DISTINCT FROM a OR NULL IS DISTINCT FROM NULL)",
            ),
        ] {
            let (row_reading, field_reading) = (read(integers(), row), read(integers(), fields));
            assert_eq!(row_reading.outcomes(), field_reading.outcomes(), "{row}");
            assert_eq!(row_reading.may_raise(), field_reading.may_raise(), "{row}");
        }
        let equal = read(integers(), "(a, b) = (a, b)");
        assert_eq!(equal.outcomes(), Outcomes::TRUE);
        assert!(!equal.may_raise());
    }

    #[test]
    fn rows_of_different_widths_always_raise() {
        for row in [
            "(a, b) = (c, d, a)",
            "ROW(a) <> (c, d)",
            "(a, b) IS DISTINCT FROM (c, d, a)",
            "(a, b, c) IS NOT DISTINCT FROM (c, d)",
        ] {
            assert!(read(integers(), row).always_raises(), "{row}");
        }
    }
}
