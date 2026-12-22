//! Ranges, lists and null-safe equalities written as the comparisons
//! PostgreSQL stores them as.

use alloc::{boxed::Box, string::String, vec::Vec};
use core::{convert::Infallible, iter, mem, ops::ControlFlow};

use sqlparser::ast::{
    BinaryOperator, Expr, Ident, InTarget, IsNotNullSyntax, IsNullSyntax, ObjectName,
    ObjectNamePart, Query, Select, TableFactor, TableWithJoins, UnaryOperator, Value, Visitor,
    VisitorMut,
};
use sqlparser_walk::{WalkMut, walk, walk_mut};

use crate::{literal_casts::folded, predicate::is_row_call, syntax::unnest};

/// Writes each `BETWEEN`, each `IN` list holding a column or one element, and
/// each `IS NOT DISTINCT FROM` in `node` as PostgreSQL stores it, between the
/// parentheses it prints.
///
/// PostgreSQL stores the elements of a list that hold no column of the
/// list's own `SELECT` as one array ahead of the others when there are two or
/// more, which stay one `IN` list here. A list stays as written where a name
/// in it may belong to an outer `SELECT` and that decides its stored form, and
/// so does a predicate over rows, which PostgreSQL stores column by column.
pub(crate) fn compare<N: WalkMut + ?Sized>(node: &mut N) {
    let _ = walk_mut(node, &mut Predicates::default());
}

/// A query or `SELECT` around the walked node.
struct Scope {
    /// The expressions around it.
    depth: usize,
    /// Whether an outer `SELECT` or row can own a name in it.
    nested: bool,
    /// The ranges of its `FROM`, read only when `nested`.
    ranges: Vec<String>,
}

/// Rewrites each predicate in the scope of its own `SELECT`.
#[derive(Default)]
struct Predicates {
    /// The expressions around the walked node.
    depth: usize,
    /// Whether the next query is `LATERAL`.
    lateral: bool,
    /// The scopes around the walked node, innermost last.
    scopes: Vec<Scope>,
}

impl VisitorMut for Predicates {
    type Break = Infallible;

    fn pre_visit_table_factor(&mut self, factor: &mut TableFactor) -> ControlFlow<Infallible> {
        self.lateral = matches!(factor, TableFactor::Derived { lateral: true, .. });
        ControlFlow::Continue(())
    }

    fn pre_visit_query(&mut self, _query: &mut Query) -> ControlFlow<Infallible> {
        let (depth, nested) =
            self.scopes.last().map_or((0, false), |outer| (outer.depth, outer.nested));
        let nested = mem::take(&mut self.lateral) || nested || self.depth > depth;
        self.scopes.push(Scope { depth: self.depth, nested, ranges: Vec::new() });
        ControlFlow::Continue(())
    }

    fn post_visit_query(&mut self, _query: &mut Query) -> ControlFlow<Infallible> {
        self.scopes.pop();
        ControlFlow::Continue(())
    }

    fn pre_visit_select(&mut self, select: &mut Select) -> ControlFlow<Infallible> {
        let nested = self.scopes.last().is_some_and(|query| query.nested);
        let mut ranges = Vec::new();
        if nested {
            range_names(&select.from, &mut ranges);
        }
        self.scopes.push(Scope { depth: self.depth, nested, ranges });
        ControlFlow::Continue(())
    }

    fn post_visit_select(&mut self, _select: &mut Select) -> ControlFlow<Infallible> {
        self.scopes.pop();
        ControlFlow::Continue(())
    }

    fn pre_visit_expr(&mut self, _node: &mut Expr) -> ControlFlow<Infallible> {
        self.depth += 1;
        ControlFlow::Continue(())
    }

    fn post_visit_expr(&mut self, node: &mut Expr) -> ControlFlow<Infallible> {
        self.depth -= 1;
        match node {
            Expr::Between { expr, negated, low, high } if !is_row(expr) => {
                let (lower, connective, upper) = if *negated {
                    (BinaryOperator::Lt, BinaryOperator::Or, BinaryOperator::Gt)
                } else {
                    (BinaryOperator::GtEq, BinaryOperator::And, BinaryOperator::LtEq)
                };
                let operand = operand(expr);
                let lower = comparison(operand.clone(), lower, low);
                let upper = comparison(operand, upper, high);
                *node = nested(binary(lower, connective, upper));
            }
            Expr::In { expr, target: InTarget::List(elements), negated, global: false }
                if !is_row(expr) =>
            {
                if let Some(compared) = compared_list(expr, elements, *negated, self.scopes.last())
                {
                    *node = compared;
                }
            }
            Expr::IsNotDistinctFrom(left, right) if !is_row(left) && !is_row(right) => {
                *node = null_test(left, right, false).unwrap_or_else(|| {
                    let distinct =
                        Expr::IsDistinctFrom(Box::new(operand(left)), Box::new(operand(right)));
                    nested(Expr::UnaryOp {
                        op: UnaryOperator::Not,
                        expr: Box::new(nested(distinct)),
                    })
                });
            }
            Expr::IsDistinctFrom(left, right) if !is_row(left) && !is_row(right) => {
                if let Some(test) = null_test(left, right, true) {
                    *node = test;
                }
            }
            _ => {}
        }
        ControlFlow::Continue(())
    }
}

/// The comparisons PostgreSQL stores `left [NOT] IN (elements)` as in
/// `scope`, `None` where the list stays as written.
fn compared_list(
    left: &mut Expr,
    elements: &mut Vec<Expr>,
    negated: bool,
    scope: Option<&Scope>,
) -> Option<Expr> {
    let holds: Vec<Holds> = elements.iter().map(|element| Holds::of(element, scope)).collect();
    let count = |held| holds.iter().filter(|holds| **holds == held).count();
    let (free, unplaced) = (count(Holds::NoColumn), count(Holds::UnplacedName));
    if elements.is_empty() || (free + unplaced > 1 && (unplaced > 0 || free == elements.len())) {
        return None;
    }
    let mut elements = mem::take(elements);
    let listed: Vec<Expr> = if free > 1 {
        let mut holds = holds.iter();
        elements.extract_if(.., |_| holds.next() == Some(&Holds::NoColumn)).collect()
    } else {
        Vec::new()
    };
    let (equality, connective) = if negated {
        (BinaryOperator::NotEq, BinaryOperator::And)
    } else {
        (BinaryOperator::Eq, BinaryOperator::Or)
    };
    let left = operand(left);
    let list = (!listed.is_empty()).then(|| {
        nested(Expr::In {
            expr: Box::new(left.clone()),
            target: InTarget::List(listed),
            negated,
            global: false,
        })
    });
    let count = elements.len();
    let comparisons = iter::repeat_n(left, count)
        .zip(&mut elements)
        .map(|(left, element)| comparison(left, equality.clone(), element));
    list.into_iter()
        .chain(comparisons)
        .reduce(|chain, term| nested(binary(chain, connective.clone(), term)))
}

/// What decides where PostgreSQL stores an element of a list.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Holds {
    /// No name.
    NoColumn,
    /// A column of the list's own `SELECT`.
    OwnColumn,
    /// Names that may all belong to an outer `SELECT`.
    UnplacedName,
}

impl Holds {
    /// What `element` holds in `scope`.
    fn of(element: &Expr, scope: Option<&Scope>) -> Self {
        let mut names = Names {
            ranges: scope.filter(|scope| scope.nested).map(|scope| scope.ranges.as_slice()),
            queries: 0,
            own: false,
            unplaced: false,
        };
        let _ = walk(element, &mut names);
        if names.own {
            Self::OwnColumn
        } else if names.unplaced {
            Self::UnplacedName
        } else {
            Self::NoColumn
        }
    }
}

/// The names met in an element of a list.
struct Names<'s> {
    /// The ranges of the list's own `SELECT`, `None` when it owns every name.
    ranges: Option<&'s [String]>,
    /// The queries around the walked node.
    queries: usize,
    /// Whether the `SELECT` owns a name met.
    own: bool,
    /// Whether a name met may be of another `SELECT`.
    unplaced: bool,
}

impl Visitor for Names<'_> {
    type Break = Infallible;

    fn pre_visit_query(&mut self, _query: &Query) -> ControlFlow<Infallible> {
        self.queries += 1;
        self.unplaced = true;
        ControlFlow::Continue(())
    }

    fn post_visit_query(&mut self, _query: &Query) -> ControlFlow<Infallible> {
        self.queries -= 1;
        ControlFlow::Continue(())
    }

    fn pre_visit_expr(&mut self, node: &Expr) -> ControlFlow<Infallible> {
        let qualifier = match node {
            Expr::CompoundIdentifier(parts) => parts.iter().rev().nth(1),
            Expr::Identifier(_) => None,
            _ => return ControlFlow::Continue(()),
        };
        if self.queries == 0 {
            let own = self.ranges.is_none_or(|ranges| {
                qualifier.is_some_and(|name| ranges.iter().any(|range| *range == folded(name)))
            });
            self.own |= own;
            self.unplaced |= !own;
        }
        ControlFlow::Continue(())
    }
}

/// Adds the name of each range in `from` to `ranges`.
fn range_names(from: &[TableWithJoins], ranges: &mut Vec<String>) {
    for table in from {
        let joined = table.joins.iter().map(|join| &join.relation);
        for factor in iter::once(&table.relation).chain(joined) {
            let name = match factor {
                TableFactor::NestedJoin { table_with_joins, alias: None } => {
                    range_names(core::slice::from_ref(table_with_joins), ranges);
                    None
                }
                TableFactor::Table { alias: Some(alias), .. }
                | TableFactor::Function { alias: Some(alias), .. }
                | TableFactor::Derived { alias: Some(alias), .. }
                | TableFactor::UNNEST { alias: Some(alias), .. }
                | TableFactor::NestedJoin { alias: Some(alias), .. } => Some(&alias.name),
                TableFactor::Table { name, .. } | TableFactor::Function { name, .. } => {
                    last_part(name)
                }
                _ => None,
            };
            ranges.extend(name.map(|name| folded(name).into_owned()));
        }
    }
}

/// The last part of `name`.
fn last_part(name: &ObjectName) -> Option<&Ident> {
    name.0.last().and_then(ObjectNamePart::as_ident)
}

/// The null test PostgreSQL stores `left IS [NOT] DISTINCT FROM right` as
/// when either is a bare `NULL`.
fn null_test(left: &mut Expr, right: &mut Expr, distinct: bool) -> Option<Expr> {
    let is_null =
        |side: &Expr| matches!(unnest(side), Expr::Value(value) if value.value == Value::Null);
    let tested = if is_null(right) {
        left
    } else if is_null(left) {
        right
    } else {
        return None;
    };
    let expr = Box::new(operand(tested));
    Some(nested(if distinct {
        Expr::IsNotNull { expr, syntax: IsNotNullSyntax::IsNotNull }
    } else {
        Expr::IsNull { expr, syntax: IsNullSyntax::IsNull }
    }))
}

/// Whether `expression` is a row constructor.
fn is_row(expression: &Expr) -> bool {
    matches!(unnest(expression), Expr::Tuple(_)) || is_row_call(expression)
}

/// Takes `expression` as an operand, in parentheses unless it binds tighter
/// than any operator.
fn operand(expression: &mut Expr) -> Expr {
    let taken = mem::replace(expression, Expr::Value(Value::Null.into()));
    match taken {
        Expr::Identifier(_)
        | Expr::CompoundIdentifier(_)
        | Expr::Value(_)
        | Expr::Function(_)
        | Expr::Nested(_)
        | Expr::Subquery(_)
        | Expr::Cast { .. } => taken,
        _ => nested(taken),
    }
}

/// `left op right` in parentheses, taking `right`.
fn comparison(left: Expr, op: BinaryOperator, right: &mut Expr) -> Expr {
    nested(binary(left, op, operand(right)))
}

/// `left op right`.
fn binary(left: Expr, op: BinaryOperator, right: Expr) -> Expr {
    Expr::BinaryOp { left: Box::new(left), op, right: Box::new(right) }
}

/// `expression` in parentheses.
fn nested(expression: Expr) -> Expr {
    Expr::Nested(Box::new(expression))
}
