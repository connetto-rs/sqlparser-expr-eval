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

use sqlparser::ast::{
    BinaryOperator, Expr, Function, FunctionArg, FunctionArgExpr, FunctionArguments, UnaryOperator,
    Value, ValueWithSpan,
};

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
