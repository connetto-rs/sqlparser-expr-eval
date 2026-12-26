//! Readings of the sqlparser AST that carry no evaluation semantics.
//!
//! ```
//! use sqlparser::{ast::Expr, dialect::PostgreSqlDialect, parser::Parser};
//! use sqlparser_expr_eval::syntax::{
//!     and_or_terms, argument_expression, is_reference, plain_arguments, signed_number, unnest,
//! };
//!
//! let parse = |sql: &str| {
//!     Parser::new(&PostgreSqlDialect {}).try_with_sql(sql).unwrap().parse_expr().unwrap()
//! };
//!
//! assert!(is_reference(unnest(&parse("((t.a))"))));
//! assert_eq!(signed_number(&parse("-(-(2))"), false), Some(("2", false)));
//!
//! let Expr::BinaryOp { left, right, .. } = parse("a AND (b AND c) AND d") else { panic!() };
//! let terms: Vec<String> =
//!     and_or_terms(&left, &right, true).iter().map(ToString::to_string).collect();
//! assert_eq!(terms, ["a", "b AND c", "d"]);
//!
//! let Expr::Function(call) = parse("lower(name)") else { panic!() };
//! let arguments = plain_arguments(&call).unwrap();
//! assert_eq!(argument_expression(&arguments[0]).unwrap().to_string(), "name");
//! let Expr::Function(aggregate) = parse("count(DISTINCT name)") else { panic!() };
//! assert!(plain_arguments(&aggregate).is_none());
//! ```

use core::ptr;

use sqlparser::ast::{
    BinaryOperator, CeilFloorKind, DataType, DateTimeField, Expr, Function, FunctionArg,
    FunctionArgExpr, FunctionArgOperator, FunctionArguments, ObjectNamePart, TableFactor,
    UnaryOperator, Value, ValueWithSpan,
};

/// The operands, in written order, of a `CEIL`, `FLOOR` or `SUBSTRING`
/// expression passing every argument as an expression, or `None` for any
/// other expression.
pub(crate) fn keyword_call_operands(expression: &Expr) -> Option<alloc::vec::Vec<&Expr>> {
    match expression {
        Expr::Ceil { expr, field: CeilFloorKind::DateTimeField(DateTimeField::NoDateTime) }
        | Expr::Floor { expr, field: CeilFloorKind::DateTimeField(DateTimeField::NoDateTime) } => {
            Some(alloc::vec![expr.as_ref()])
        }
        Expr::Substring { expr, substring_from, substring_for, .. }
            if substring_from.is_some() || substring_for.is_none() =>
        {
            Some(
                core::iter::once(expr.as_ref())
                    .chain(substring_from.as_deref())
                    .chain(substring_for.as_deref())
                    .collect(),
            )
        }
        _ => None,
    }
}

/// `expression` without the parentheses around it.
#[must_use]
pub fn unnest(mut expression: &Expr) -> &Expr {
    while let Expr::Nested(inner) = expression {
        expression = inner;
    }
    expression
}

/// The digits of the numeric literal under a chain of minuses and
/// parentheses, and whether the chain negates it, starting from `negated`.
#[must_use]
pub fn signed_number(expression: &Expr, mut negated: bool) -> Option<(&str, bool)> {
    let mut node = unnest(expression);
    while let Expr::UnaryOp { op: UnaryOperator::Minus, expr } = node {
        negated = !negated;
        node = unnest(expr);
    }
    match node {
        Expr::Value(ValueWithSpan { value: Value::Number(number, _), .. }) => {
            Some((number, negated))
        }
        _ => None,
    }
}

/// Whether `expression` names something a context resolves: an identifier, a
/// compound identifier or a positional parameter.
#[must_use]
pub fn is_reference(expression: &Expr) -> bool {
    matches!(
        expression,
        Expr::Identifier(_)
            | Expr::CompoundIdentifier(_)
            | Expr::Value(ValueWithSpan { value: Value::Placeholder(_), .. })
    )
}

/// The terms of the flat left-nested `AND` chain, or `OR` chain when `and`
/// is `false`, of `left` and `right`, read left to right without their
/// parentheses, stopping at a different operator.
#[must_use]
pub fn and_or_terms<'a>(left: &'a Expr, right: &'a Expr, and: bool) -> alloc::vec::Vec<&'a Expr> {
    let op = if and { BinaryOperator::And } else { BinaryOperator::Or };
    let mut terms = alloc::vec::Vec::new();
    let (mut chain_left, mut chain_right) = (unnest(left), unnest(right));
    loop {
        terms.push(chain_right);
        let Expr::BinaryOp { left, op: inner, right } = chain_left else {
            break;
        };
        if *inner != op {
            break;
        }
        (chain_left, chain_right) = (unnest(left), unnest(right));
    }
    terms.push(chain_left);
    terms.reverse();
    terms
}

/// The arguments of `call` when it is a plain call, one with no window,
/// filter, ordered set, `KEEP` clause, parameters, `DISTINCT` or argument
/// clause, whose every argument is an expression.
#[must_use]
pub fn plain_arguments(call: &Function) -> Option<&[FunctionArg]> {
    let arguments = match &call.args {
        FunctionArguments::None => &[][..],
        FunctionArguments::List(list)
            if list.clauses.is_empty() && list.duplicate_treatment.is_none() =>
        {
            &list.args[..]
        }
        _ => return None,
    };
    let plain = call.over.is_none()
        && call.filter.is_none()
        && call.keep.is_none()
        && call.within_group.is_empty()
        && matches!(call.parameters, FunctionArguments::None)
        && arguments.iter().all(|argument| argument_expression(argument).is_some());
    plain.then_some(arguments)
}

/// The expression an argument passes, positionally or by name, `None` for a
/// wildcard or another form.
#[must_use]
pub fn argument_expression(argument: &FunctionArg) -> Option<&Expr> {
    match argument {
        FunctionArg::Unnamed(FunctionArgExpr::Expr(expr))
        | FunctionArg::Named { arg: FunctionArgExpr::Expr(expr), .. }
        | FunctionArg::ExprNamed { arg: FunctionArgExpr::Expr(expr), .. } => Some(expr),
        _ => None,
    }
}

/// The name `argument` is passed under, where the parser holds it as an
/// expression a walk meets like a column. The key of a `json_object` pair,
/// written `key : value` or `key VALUE value`, is evaluated and is no name.
fn argument_name(argument: &FunctionArg) -> Option<&Expr> {
    match argument {
        FunctionArg::ExprNamed {
            operator: FunctionArgOperator::Colon | FunctionArgOperator::Value,
            ..
        } => None,
        FunctionArg::ExprNamed { name: name @ Expr::Identifier(_), .. } => Some(name),
        _ => None,
    }
}

/// The argument names a walk has still to meet in the calls it has entered,
/// the next one last. A walk enters each call before its arguments.
#[derive(Default)]
pub(crate) struct ArgumentNames(alloc::vec::Vec<*const Expr>);

impl ArgumentNames {
    /// Enters `call`.
    pub(crate) fn enter_call(&mut self, call: &Function) {
        // The walk meets the parameters before the arguments.
        for arguments in [&call.args, &call.parameters] {
            if let FunctionArguments::List(list) = arguments {
                self.enter(&list.args);
            }
        }
    }

    /// Enters the call `factor` reads, if any.
    pub(crate) fn enter_factor(&mut self, factor: &TableFactor) {
        match factor {
            TableFactor::Table { args: Some(arguments), .. } => self.enter(&arguments.args),
            TableFactor::Function { args, .. } => self.enter(args),
            _ => {}
        }
    }

    fn enter(&mut self, arguments: &[FunctionArg]) {
        self.0.extend(arguments.iter().rev().filter_map(argument_name).map(ptr::from_ref));
    }

    /// Whether `expression`, which the walk meets, is the next name, which it
    /// then leaves behind.
    pub(crate) fn meets(&mut self, expression: &Expr) -> bool {
        self.0.pop_if(|name| ptr::eq(*name, expression)).is_some()
    }
}

/// Whether `expression`'s own form answers a boolean whatever its operands
/// are: a boolean literal, `NOT`, a null, truth, distinctness, JSON or
/// normalization test, a membership, range, pattern or quantified test,
/// `EXISTS`, a cast to `BOOLEAN`, a comparison, `AND`, `OR` or `XOR`,
/// `OVERLAPS`, a PostgreSQL pattern, containment, key, search or position
/// operator, or a call to `bool_or`, `bool_and` or `every`. Operators count
/// as the built-in ones, though PostgreSQL lets a user operator return another
/// type. `&&` is left out, since it answers a `tsquery` over two of them.
#[must_use]
pub fn boolean_by_construction(expression: &Expr) -> bool {
    match expression {
        Expr::Value(ValueWithSpan { value: Value::Boolean(_), .. })
        | Expr::UnaryOp { op: UnaryOperator::Not, .. }
        | Expr::IsNull { .. }
        | Expr::IsNotNull { .. }
        | Expr::IsTrue(_)
        | Expr::IsNotTrue(_)
        | Expr::IsFalse(_)
        | Expr::IsNotFalse(_)
        | Expr::IsUnknown(_)
        | Expr::IsNotUnknown(_)
        | Expr::IsDistinctFrom(_, _)
        | Expr::IsNotDistinctFrom(_, _)
        | Expr::IsJson { .. }
        | Expr::IsNormalized { .. }
        | Expr::In { .. }
        | Expr::Between { .. }
        | Expr::Like { .. }
        | Expr::ILike { .. }
        | Expr::SimilarTo { .. }
        | Expr::RLike { .. }
        | Expr::AnyOp { .. }
        | Expr::AllOp { .. }
        | Expr::Exists { .. }
        | Expr::Cast { data_type: DataType::Boolean | DataType::Bool, .. } => true,
        Expr::BinaryOp { op, .. } => boolean_operator(op),
        Expr::Function(call) => {
            call.name.0.last().and_then(ObjectNamePart::as_ident).is_some_and(|name| {
                name.quote_style.is_none()
                    && ["bool_or", "bool_and", "every"]
                        .iter()
                        .any(|aggregate| name.value.eq_ignore_ascii_case(aggregate))
            })
        }
        _ => false,
    }
}

/// Whether `op` is a boolean connective, `OVERLAPS`, or an operator whose
/// every built-in form in PostgreSQL 18's `pg_operator` answers a boolean.
#[must_use]
pub(crate) const fn boolean_operator(op: &BinaryOperator) -> bool {
    matches!(
        op,
        BinaryOperator::Eq
            | BinaryOperator::NotEq
            | BinaryOperator::Lt
            | BinaryOperator::LtEq
            | BinaryOperator::Gt
            | BinaryOperator::GtEq
            | BinaryOperator::And
            | BinaryOperator::Or
            | BinaryOperator::Xor
            | BinaryOperator::Overlaps
            | BinaryOperator::PGRegexMatch
            | BinaryOperator::PGRegexIMatch
            | BinaryOperator::PGRegexNotMatch
            | BinaryOperator::PGRegexNotIMatch
            | BinaryOperator::PGLikeMatch
            | BinaryOperator::PGILikeMatch
            | BinaryOperator::PGNotLikeMatch
            | BinaryOperator::PGNotILikeMatch
            | BinaryOperator::PGStartsWith
            | BinaryOperator::AtArrow
            | BinaryOperator::ArrowAt
            | BinaryOperator::Question
            | BinaryOperator::QuestionPipe
            | BinaryOperator::QuestionAnd
            | BinaryOperator::AtQuestion
            | BinaryOperator::AtAt
            | BinaryOperator::AndLt
            | BinaryOperator::AndGt
            | BinaryOperator::LtLtPipe
            | BinaryOperator::PipeGtGt
            | BinaryOperator::AndLtPipe
            | BinaryOperator::PipeAndGt
            | BinaryOperator::LtCaret
            | BinaryOperator::GtCaret
            | BinaryOperator::QuestionHash
            | BinaryOperator::QuestionDash
            | BinaryOperator::QuestionDashPipe
            | BinaryOperator::QuestionDoublePipe
            | BinaryOperator::TildeEq
    )
}

pub(crate) const fn shift_operator(op: &BinaryOperator) -> bool {
    matches!(op, BinaryOperator::PGBitwiseShiftLeft | BinaryOperator::PGBitwiseShiftRight)
}
