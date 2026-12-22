//! The comparison of an integer with a `numeric` constant written as a
//! comparison of two integers.

use core::{cmp::Ordering, ops::Bound};

use sql_values::postgres::PgNumeric;

use crate::{
    ComparisonOperator,
    domain::{integer_high, integer_low},
};

/// What a comparison of an integer with a `numeric` constant is for every
/// integer of a range.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntegerComparison {
    /// The outcome every integer of the range takes.
    Constant(bool),
    /// The comparison of the integer with an integer of the range under the
    /// operator, TRUE for the same integers.
    Bounded(ComparisonOperator, i64),
}

/// What `integer <operator> constant` is for every integer from `minimum` to
/// `maximum`, comparing as PostgreSQL compares an integer cast to `numeric`,
/// with `NaN` above every number. `None` for `IS DISTINCT FROM` and
/// `IS NOT DISTINCT FROM`.
///
/// ```
/// use sqlparser_expr_eval::{
///     ComparisonOperator, IntegerComparison, integer_comparison, sql_values::postgres::PgNumeric,
/// };
///
/// let number = |text| PgNumeric::parse(text).unwrap();
/// let (minimum, maximum) = (i64::from(i32::MIN), i64::from(i32::MAX));
/// assert_eq!(
///     integer_comparison(ComparisonOperator::Lt, &number("1.5"), minimum, maximum),
///     Some(IntegerComparison::Bounded(ComparisonOperator::Lt, 2)),
/// );
/// assert_eq!(
///     integer_comparison(ComparisonOperator::Eq, &number("1.5"), minimum, maximum),
///     Some(IntegerComparison::Constant(false)),
/// );
/// assert_eq!(
///     integer_comparison(ComparisonOperator::Lt, &number("1e10"), minimum, maximum),
///     Some(IntegerComparison::Constant(true)),
/// );
/// ```
#[must_use]
pub fn integer_comparison(
    operator: ComparisonOperator,
    constant: &PgNumeric,
    minimum: i64,
    maximum: i64,
) -> Option<IntegerComparison> {
    let to_minimum = constant.cmp_integer(minimum);
    let to_maximum = constant.cmp_integer(maximum);
    let ceiling = || integer_low(&Bound::Included(constant.clone()));
    let floor = || integer_high(&Bound::Included(constant.clone()));
    let bounded =
        |bound: Option<i64>| bound.map(|bound| IntegerComparison::Bounded(operator, bound));
    match operator {
        ComparisonOperator::Lt | ComparisonOperator::GtEq => {
            let above_maximum = to_maximum == Ordering::Greater;
            let at_most_minimum = to_minimum != Ordering::Greater;
            if above_maximum || at_most_minimum {
                Some(IntegerComparison::Constant(
                    above_maximum == (operator == ComparisonOperator::Lt),
                ))
            } else {
                bounded(ceiling())
            }
        }
        ComparisonOperator::LtEq | ComparisonOperator::Gt => {
            let at_least_maximum = to_maximum != Ordering::Less;
            let below_minimum = to_minimum == Ordering::Less;
            if at_least_maximum || below_minimum {
                Some(IntegerComparison::Constant(
                    at_least_maximum == (operator == ComparisonOperator::LtEq),
                ))
            } else {
                bounded(floor())
            }
        }
        ComparisonOperator::Eq | ComparisonOperator::NotEq => {
            let within = to_minimum != Ordering::Less && to_maximum != Ordering::Greater;
            match constant.to_i64_rounded().filter(|_| within && constant.is_integral()) {
                Some(value) => Some(IntegerComparison::Bounded(operator, value)),
                None => Some(IntegerComparison::Constant(operator == ComparisonOperator::NotEq)),
            }
        }
        ComparisonOperator::IsDistinctFrom | ComparisonOperator::IsNotDistinctFrom => None,
    }
}

#[cfg(test)]
mod tests {
    use core::cmp::Ordering;

    use sql_values::postgres::PgNumeric;

    use super::{IntegerComparison, integer_comparison};
    use crate::ComparisonOperator;

    /// Whether `integer <operator> constant` holds as PostgreSQL compares
    /// them, an integer cast to `numeric`.
    fn holds(integer: i64, operator: ComparisonOperator, constant: &PgNumeric) -> bool {
        let order = constant.cmp_integer(integer).reverse();
        match operator {
            ComparisonOperator::Eq | ComparisonOperator::IsNotDistinctFrom => {
                order == Ordering::Equal
            }
            ComparisonOperator::NotEq | ComparisonOperator::IsDistinctFrom => {
                order != Ordering::Equal
            }
            ComparisonOperator::Lt => order == Ordering::Less,
            ComparisonOperator::LtEq => order != Ordering::Greater,
            ComparisonOperator::Gt => order == Ordering::Greater,
            ComparisonOperator::GtEq => order != Ordering::Less,
        }
    }

    #[test]
    fn every_integer_of_the_range_takes_the_outcome_of_the_comparison() {
        let operators = [
            ComparisonOperator::Eq,
            ComparisonOperator::NotEq,
            ComparisonOperator::Lt,
            ComparisonOperator::LtEq,
            ComparisonOperator::Gt,
            ComparisonOperator::GtEq,
        ];
        let (minimum, maximum) = (-3, 4);
        for spelling in [
            "-Infinity",
            "-4.5",
            "-4",
            "-3.5",
            "-3",
            "-2.5",
            "-1",
            "-0.1",
            "0",
            "0.1",
            "1",
            "1.5",
            "3.9",
            "4",
            "4.0001",
            "5",
            "1e30",
            "Infinity",
            "NaN",
        ] {
            let constant = PgNumeric::parse(spelling).expect("A numeric");
            for operator in operators {
                let folded = integer_comparison(operator, &constant, minimum, maximum)
                    .expect("A strict comparison folds");
                for integer in minimum..=maximum {
                    let outcome = match folded {
                        IntegerComparison::Constant(outcome) => outcome,
                        IntegerComparison::Bounded(bounded, bound) => {
                            assert!(
                                (minimum..=maximum).contains(&bound),
                                "{spelling} {operator:?}"
                            );
                            holds(integer, bounded, &PgNumeric::from(bound))
                        }
                    };
                    assert_eq!(
                        outcome,
                        holds(integer, operator, &constant),
                        "{integer} {operator:?} {spelling} folded to {folded:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_bound_keeps_the_operator() {
        let number = |text| PgNumeric::parse(text).expect("A numeric");
        let fold = |operator, text| integer_comparison(operator, &number(text), i64::MIN, i64::MAX);
        assert_eq!(
            fold(ComparisonOperator::LtEq, "-1.5"),
            Some(IntegerComparison::Bounded(ComparisonOperator::LtEq, -2))
        );
        assert_eq!(
            fold(ComparisonOperator::Gt, "1e0"),
            Some(IntegerComparison::Bounded(ComparisonOperator::Gt, 1))
        );
        assert_eq!(
            fold(ComparisonOperator::NotEq, "7.000"),
            Some(IntegerComparison::Bounded(ComparisonOperator::NotEq, 7))
        );
        assert_eq!(
            fold(ComparisonOperator::GtEq, "9223372036854775808"),
            Some(IntegerComparison::Constant(false))
        );
        assert_eq!(fold(ComparisonOperator::IsDistinctFrom, "1"), None);
    }
}
