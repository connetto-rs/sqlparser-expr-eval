//! `~` and `!~` over text, decided for the patterns [`PgRegex`] compiles and
//! left unknown for every other pattern.

use alloc::vec::Vec;

use sql_values::postgres::{BuiltinType, PgRegex, PgValue};

use crate::{
    Context, Type,
    domain::{Evaluation, Outcomes, Values},
    scalar::{ScalarType, TextRules},
};

/// The result of `subject ~ pattern`, or of `subject !~ pattern` when
/// `negated`, `None` where it stays unknown.
///
/// `textregexeq` and `textregexne` are strict, so a `NULL` operand answers
/// `NULL` without compiling the pattern. Otherwise the match raises where
/// the pattern does not compile, where the operands resolve to no collation
/// or to a nondeterministic one, and where an execution limit is reached.
/// A pattern [`PgRegex`] compiles is small enough that the only limits left
/// are on memory, which the evaluator does not count as raising anywhere
/// else either.
pub(super) fn regex_match<C: Context>(
    subject: &Evaluation<C::Type>,
    negated: bool,
    pattern: &Evaluation<C::Type>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let text = |operand: &Evaluation<C::Type>| {
        matches!(operand.scalar(context), ScalarType::Text(_) | ScalarType::UnknownLiteral)
    };
    if !text(subject) || !text(pattern) {
        return None;
    }
    if subject.is_impossible() || pattern.is_impossible() {
        return Some(Evaluation::impossible(Type::Builtin(BuiltinType::Boolean)));
    }
    let raises = subject.raises() | pattern.raises();
    if subject.is_always_null() || pattern.is_always_null() {
        return Some(Evaluation::null(Type::Builtin(BuiltinType::Boolean)).with_raises(raises));
    }
    TextRules::resolved(subject.collation(), pattern.collation())
        .filter(|rules| rules.identity_equality)?;
    let Values::Listed(patterns) = pattern.values() else {
        return None;
    };
    let patterns = patterns
        .iter()
        .map(|pattern| {
            match pattern {
                PgValue::Text(pattern) => PgRegex::new(pattern).ok(),
                _ => None,
            }
        })
        .collect::<Option<Vec<_>>>()?;
    let mut outcomes = Outcomes {
        truth: false,
        falsity: false,
        null: subject.may_be_null() || pattern.may_be_null(),
    };
    match subject.values() {
        Values::Listed(subjects) => {
            for subject in subjects {
                let PgValue::Text(subject) = subject else {
                    return None;
                };
                for regex in &patterns {
                    if regex.is_match(subject) == negated {
                        outcomes.falsity = true;
                    } else {
                        outcomes.truth = true;
                    }
                }
            }
        }
        Values::Unlisted(_) => {
            outcomes.truth = true;
            outcomes.falsity = true;
        }
    }
    Some(Evaluation::condition(outcomes, raises))
}

#[cfg(test)]
mod tests {
    use alloc::{collections::BTreeSet, string::String};

    use sql_values::postgres::{BuiltinType, PgValue};

    use super::regex_match;
    use crate::{
        Raises, Type,
        domain::{Evaluation, Values},
        test_context::ColumnContext,
    };

    /// An evaluation of `ty` that is never `NULL`, never raises and takes
    /// `values` alone.
    fn listed(ty: BuiltinType, values: impl IntoIterator<Item = PgValue>) -> Evaluation {
        Evaluation::new(
            Type::Builtin(ty),
            false,
            Raises::Never,
            Values::Listed(values.into_iter().collect::<BTreeSet<_>>()),
        )
    }

    #[test]
    fn an_impossible_operand_makes_the_match_impossible() {
        let never = Evaluation::impossible(Type::Builtin(BuiltinType::Text));
        let pattern = listed(BuiltinType::Text, [PgValue::Text(String::from("a"))]);
        let evaluation = regex_match(&never, false, &pattern, &ColumnContext::new())
            .expect("both operands are text");
        assert!(evaluation.is_impossible());
    }

    /// An untyped operand may list a value that is not text, which the
    /// match leaves unknown.
    #[test]
    fn a_listed_value_that_is_not_text_stays_unknown() {
        let text = listed(BuiltinType::Text, [PgValue::Text(String::from("a"))]);
        let number = listed(BuiltinType::Unknown, [PgValue::Integer(1)]);
        let context = ColumnContext::new();
        assert!(regex_match(&number, false, &text, &context).is_none());
        assert!(regex_match(&text, false, &number, &context).is_none());
    }
}
