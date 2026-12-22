//! Range names PostgreSQL invents for a table a stored subquery repeats.

use alloc::vec::Vec;
use core::{convert::Infallible, iter, ops::ControlFlow};

use sqlparser::ast::{
    Expr, Ident, ObjectName, ObjectNamePart, Query, Select, SelectItem,
    SelectItemQualifiedWildcardKind, SetExpr, TableFactor, TableWithJoins, VisitorMut,
};
use sqlparser_walk::{WalkMut, walk_mut};

use crate::literal_casts::folded;

/// Drops each range name PostgreSQL invents for a table `query` repeats, as
/// the `docs_1` of `FROM docs docs_1`, writing every reference through it
/// with the table's name.
///
/// A range name is dropped only where it is the table's name followed by `_`
/// and digits, names no column, no other name in its scope is spelled as the
/// table or the range, and every reference through it is a qualifier. A
/// `SELECT` is the scope of the ranges in its `FROM`, or the whole query when
/// the query is that `SELECT`, so that its `ORDER BY` reads them too.
pub(crate) fn drop_invented_ranges(query: &mut Query) {
    if let SetExpr::Select(select) = query.body.as_mut() {
        let invented = invented_ranges(select);
        for (table, range) in invented {
            if renamable(&mut *query, &table, &range) {
                let _ = walk_mut(&mut *query, &mut Renaming { table: &table, range: &range });
            }
        }
    } else {
        drop_in_branches(&mut query.body);
    }
}

/// Drops the invented ranges of each `SELECT` a set operation combines.
fn drop_in_branches(body: &mut SetExpr) {
    match body {
        SetExpr::Select(select) => {
            for (table, range) in invented_ranges(select) {
                if renamable(select.as_mut(), &table, &range) {
                    let _ =
                        walk_mut(select.as_mut(), &mut Renaming { table: &table, range: &range });
                }
            }
        }
        SetExpr::SetOperation { left, right, .. } => {
            drop_in_branches(left);
            drop_in_branches(right);
        }
        _ => {}
    }
}

/// The table name and the invented range name of each range in `select`'s
/// `FROM` that PostgreSQL may have named, parenthesized joins included.
fn invented_ranges(select: &Select) -> Vec<(Ident, Ident)> {
    let mut ranges = Vec::new();
    for from in &select.from {
        push_invented_ranges(from, &mut ranges);
    }
    ranges
}

/// Pushes the invented ranges of `from` and of every join nested in it.
fn push_invented_ranges(from: &TableWithJoins, ranges: &mut Vec<(Ident, Ident)>) {
    for factor in iter::once(&from.relation).chain(from.joins.iter().map(|join| &join.relation)) {
        if let TableFactor::NestedJoin { table_with_joins, .. } = factor {
            push_invented_ranges(table_with_joins, ranges);
        } else {
            ranges.extend(invented_range(factor));
        }
    }
}

/// The table name and the range name of `factor` when PostgreSQL may have
/// invented that name.
fn invented_range(factor: &TableFactor) -> Option<(Ident, Ident)> {
    let TableFactor::Table { name, alias: Some(alias), .. } = factor else { return None };
    let ObjectNamePart::Identifier(table) = name.0.last()? else { return None };
    if !alias.columns.is_empty() {
        return None;
    }
    let (table_name, range_name) = (folded(table), folded(&alias.name));
    let digits = range_name.strip_prefix(table_name.as_ref())?.strip_prefix('_')?;
    (!digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit()))
        .then(|| (table.clone(), alias.name.clone()))
}

/// Whether the scope `node` spells `table` only as the range's table and
/// `range` only as its name and as qualifiers.
fn renamable<N: WalkMut + ?Sized>(node: &mut N, table: &Ident, range: &Ident) -> bool {
    let (table, range) = (folded(table), folded(range));
    let mut count = Spellings { table: &table, range: &range, ..Spellings::default() };
    let _ = walk_mut(node, &mut count);
    count.tables == 1 && count.ranges == 1 && count.range_idents == count.qualifiers + 1
}

/// The spellings of a table and its range name met in a scope.
#[derive(Default)]
struct Spellings<'n> {
    table: &'n str,
    range: &'n str,
    /// Identifiers spelled as the table.
    tables: usize,
    /// Ranges named as the range.
    ranges: usize,
    /// Identifiers spelled as the range.
    range_idents: usize,
    /// References qualified by the range.
    qualifiers: usize,
}

impl VisitorMut for Spellings<'_> {
    type Break = Infallible;

    fn pre_visit_ident(&mut self, ident: &mut Ident) -> ControlFlow<Infallible> {
        let spelled = folded(ident);
        self.tables += usize::from(spelled == self.table);
        self.range_idents += usize::from(spelled == self.range);
        ControlFlow::Continue(())
    }

    fn pre_visit_table_factor(&mut self, factor: &mut TableFactor) -> ControlFlow<Infallible> {
        if let TableFactor::Table { alias: Some(alias), .. } = factor {
            self.ranges += usize::from(folded(&alias.name) == self.range);
        }
        ControlFlow::Continue(())
    }

    fn pre_visit_expr(&mut self, expression: &mut Expr) -> ControlFlow<Infallible> {
        let qualifier = match expression {
            Expr::CompoundIdentifier(parts) if parts.len() > 1 => parts.first(),
            Expr::QualifiedWildcard(name, _) => sole_part(name),
            _ => None,
        };
        self.qualifiers += usize::from(qualifier.is_some_and(|part| folded(part) == self.range));
        ControlFlow::Continue(())
    }

    fn pre_visit_select(&mut self, select: &mut Select) -> ControlFlow<Infallible> {
        for item in &select.projection {
            if let SelectItem::QualifiedWildcard(
                SelectItemQualifiedWildcardKind::ObjectName(name),
                _,
            ) = item
                && sole_part(name).is_some_and(|part| folded(part) == self.range)
            {
                self.qualifiers += 1;
            }
        }
        ControlFlow::Continue(())
    }
}

/// Writes the range's references with the table's name and drops the range.
struct Renaming<'n> {
    table: &'n Ident,
    range: &'n Ident,
}

impl Renaming<'_> {
    /// Respells `qualifier` as the table when it is the range.
    fn rename(&self, qualifier: &mut Ident) {
        if folded(qualifier) == folded(self.range) {
            *qualifier = self.table.clone();
        }
    }
}

impl VisitorMut for Renaming<'_> {
    type Break = Infallible;

    fn pre_visit_table_factor(&mut self, factor: &mut TableFactor) -> ControlFlow<Infallible> {
        if let TableFactor::Table { alias, .. } = factor
            && alias.as_ref().is_some_and(|alias| folded(&alias.name) == folded(self.range))
        {
            *alias = None;
        }
        ControlFlow::Continue(())
    }

    fn pre_visit_expr(&mut self, expression: &mut Expr) -> ControlFlow<Infallible> {
        match expression {
            Expr::CompoundIdentifier(parts) if parts.len() > 1 => self.rename(&mut parts[0]),
            Expr::QualifiedWildcard(name, _) => {
                if let [ObjectNamePart::Identifier(part)] = name.0.as_mut_slice() {
                    self.rename(part);
                }
            }
            _ => {}
        }
        ControlFlow::Continue(())
    }

    fn pre_visit_select(&mut self, select: &mut Select) -> ControlFlow<Infallible> {
        for item in &mut select.projection {
            if let SelectItem::QualifiedWildcard(
                SelectItemQualifiedWildcardKind::ObjectName(name),
                _,
            ) = item
                && let [ObjectNamePart::Identifier(part)] = name.0.as_mut_slice()
            {
                self.rename(part);
            }
        }
        ControlFlow::Continue(())
    }
}

/// The one part of `name`, `None` for a name of several parts.
fn sole_part(name: &ObjectName) -> Option<&Ident> {
    let [ObjectNamePart::Identifier(part)] = name.0.as_slice() else { return None };
    Some(part)
}
