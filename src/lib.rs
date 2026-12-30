#![doc = include_str!("../README.md")]
// Tests link the standard library whatever the features, as their harness does.
#![cfg_attr(not(any(feature = "std", test)), no_std)]
#![cfg_attr(coverage_nightly, feature(coverage_attribute))]

#[macro_use]
extern crate alloc;

mod backward;
mod call_arguments;
pub mod clock;
mod coercion;
mod context;
mod data_type;
mod dialect;
mod domain;
mod forward;
mod guarantees;
mod integer_comparison;
mod literal_casts;
mod literal_type;
#[cfg(feature = "std")]
mod minimal;
mod operand_casts;
mod pattern_lengths;
mod postgres;
pub mod predicate;
mod raises;
mod range_names;
mod refusal;
mod relation;
mod resolution;
mod resolution_effects;
mod scalar;
mod site;
mod stored_arrays;
mod stored_forms;
mod stored_predicates;
mod support;
pub mod syntax;
#[cfg(test)]
mod test_context;
mod units;
mod view_column_aliases;

pub use backward::{implied, implied_comparison, implied_match, may_raise_match};
pub use clock::{ClockReading, DateTimeText};
pub use coercion::coerce;
pub use context::{
    Builtin, Callee, CalleeKind, Context, NullInput, NullResult, Planning, QueryEvaluation,
    Resolved, Rows, Unresolved, Volatility,
};
pub use data_type::{builtin_data_type, builtin_type, interval_literal_type};
pub use dialect::{ContextFreeDialect, EvalDialect, LengthUnit};
pub use domain::{Evaluation, Interval, Outcomes, Unlisted, Values};
pub use forward::{
    Answerability, ChainReadings, EvaluationSettings, ExpressionFacts, NodeFacts, OccurrenceFacts,
    TermFacts, answerability, closed_range, evaluate, evaluate_comparison, evaluate_with_facts,
    fold::{Comparison, RowKinds},
    function_volatility,
};
pub use guarantees::{Guarantees, Subject};
pub use integer_comparison::{IntegerComparison, integer_comparison};
pub use literal_casts::{bare_literals, minimal_parentheses};
pub use literal_type::literal_type;
#[cfg(feature = "std")]
pub use minimal::{Atom, MAX_CONNECTIVES, Minimal, minimal};
pub use postgres::{
    ComparisonError, ComparisonOperator, PreparedComparison, PreparedMembership, Quantifier, Truth,
    regex_longest_match, regex_matches_empty,
};
pub use raises::{Parsing, Raises};
pub use relation::{Order, Relation};
pub use resolution::{
    ArrayCoercions, CallArgument, CallCoercions, CallResolution, CastDescription,
    CastFunctionArity, CastResolution, Coercion, CoercionStep, CommonType, CommonTypeKind,
    MembershipCoercions, MembershipElement, OperatorCoercions, OperatorDescription,
    PatternCoercions, QuantifiedCoercions, QuantifiedElements, RangeCoercions,
};
pub use resolution_effects::coercion_volatility;
pub use scalar::{Collation, ScalarType, TextRules, Type};
pub use site::Site;
pub use sql_values;
pub use sqlstate;
pub use stored_forms::stored_forms;
pub use units::{Measure, UnitAlgebra, UnitFact, UnitInference, UnitRefusal, Units, infer_units};
pub use view_column_aliases::view_column_aliases;
