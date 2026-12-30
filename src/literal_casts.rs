//! Expressions PostgreSQL stored, written back the way their SQL was written.

use alloc::{borrow::Cow, boxed::Box, string::ToString, vec::Vec};
use core::{convert::Infallible, mem, ops::ControlFlow, slice};

use sql_values::postgres::BuiltinType;
use sqlparser::{
    ast::{
        AccessExpr, BinaryOperator, CastKind, Cte, DataType, Expr, FunctionArg, FunctionArgExpr,
        FunctionArguments, Ident, ObjectNamePart, Query, Select, SelectItem, SetExpr,
        TrimWhereField, UnaryOperator, Value, VisitorMut, With,
    },
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_walk::{WalkMut, walk_expressions, walk_expressions_mut, walk_mut};

use crate::{
    Context, Evaluation, Guarantees, Type, builtin_type, call_arguments,
    forward::evaluate,
    operand_casts,
    postgres::{catalog_name, spells},
    predicate::{normalize_identifier, string_value},
    range_names::drop_invented_ranges,
    scalar::number_literal,
    stored_arrays,
    stored_forms::respell,
    stored_predicates,
    support::simple_name,
    syntax::{signed_number, unnest},
};

/// `expression` with each cast of a literal written as the bare literal where
/// PostgreSQL gives the bare literal that same cast, so that a stored
/// expression as `pg_get_expr` prints it reads as the written one does.
///
/// A number written as a string literal cast to the number's own type, as
/// `'-0.5'::numeric`, is written as the number. A cast of a string literal
/// or a number is then dropped where
///
/// - it is an operand of `=`, `<>`, `<`, `<=`, `>`, `>=`, `IS [NOT] DISTINCT
///   FROM`, `[NOT] LIKE`, `[NOT] ILIKE` or their `~~` operators, or a `WHEN`
///   value of a simple `CASE`, and the other operand, or the `CASE` operand, is
///   of a built-in type that is the cast's own once its modifier is dropped, or
///   the cast is of a number to `double precision` and that type is `double
///   precision` or `real`,
/// - it is a string literal delimiting a `string_agg` whose value is of the
///   cast's type,
/// - it is the whole expression and the cast's type is `destination` without
///   its modifier, a number qualifying only for a numeric `destination`.
///
/// A cast PostgreSQL adds to relabel a compared `varchar` as `text`, or a
/// `cidr` as `inet`, is dropped likewise, so `(label)::text <> 'x'::text` over
/// a `varchar` is written `label <> 'x'`. It is kept beside a `char(n)`, which
/// PostgreSQL compares a bare `varchar` with as another `char(n)`.
///
/// A stored `x = ANY (ARRAY['a'::text, 'b'::text])` or `x <> ALL (ARRAY[...])`
/// over elements naming no column is written as the list `x IN ('a', 'b')` or
/// `x NOT IN (...)` where PostgreSQL parses that list to the stored array. A
/// cast of anything but a literal or a cast stays on its element. A cast of
/// `x` is dropped, from a written list too, where the bare `x` reads alike,
/// as over a domain. `x` gains the cast [`Context::quantified_coercions`]
/// answers where only the list over it parses to the array, as in
/// `label::text IN ('a', 'b')` for `label = ANY (ARRAY['a', 'b'])` over a
/// `varchar`.
///
/// A string literal argument of a call, positional or named, loses its cast,
/// as in `f(min_role => 'write'::text)`, and a relabel over that cast, as in
/// `f(('write'::text)::character varying)`, where
/// [`Context::call_resolution`] resolves the call without it to the same
/// function, reading the argument as the same value.
///
/// An operand of a binary operator, or of a comparison with `ANY` or `ALL`,
/// loses its cast, as in `name || '!'::text` and `(label)::text ~~ ANY (...)`,
/// where [`Context::operator_coercions`] or [`Context::quantified_coercions`]
/// resolves the expression without it to the same operator, converting the
/// bare operand to the cast's type.
///
/// A string literal element of the `ARRAY[...]` such a comparison reads loses
/// its cast where the cast's type is the one the other elements join into,
/// `text` for literals alone.
///
/// A string literal argument of `COALESCE`, `GREATEST`, `LEAST` or `NULLIF`
/// loses its cast, as in `COALESCE(state, ''::text)`, where the cast's type
/// is the one PostgreSQL joins the other arguments into.
///
/// A string literal cast to a domain loses the cast to the type under the
/// domain, as in `('write'::text)::doc_tag`, where [`Context::domain_base`]
/// answers that type. The cast to the domain stays.
///
/// A cast carrying a modifier, as `'writer'::varchar(3)`, is kept, and so is
/// a number cast to another type than the one it resolves to, as
/// `5::bigint` compared with a `bigint` is.
///
/// Inside a subquery each `SELECT` is read in the scope
/// [`Context::enter_select`] gives it. A `SELECT` the context does not enter
/// is left as it is with every query inside it, and so is what a query holds
/// outside a `SELECT`, as its `ORDER BY`, `LIMIT` or `VALUES`. The common
/// table expressions a `SELECT` sees are declared through
/// [`Context::enter_ctes`].
///
/// A qualified column name read in such a scope is written bare where
/// [`Context::reference`] resolves both spellings to equal references, and
/// the bare name parses back as a column name, so `charms.luck` is written
/// `luck` and `prefs.user` keeps its qualifier. A spelling the context fails
/// to resolve keeps the qualifier.
///
/// A range name PostgreSQL invents for a table a subquery repeats, as the
/// `docs_1` of `FROM docs docs_1`, is dropped where the table's own name
/// reaches the same range from every reference in its scope.
///
/// In every `SELECT`, an output alias equal to the name PostgreSQL gives the
/// column of the expression as written back is dropped, as the `f` of
/// `f(x) AS f` is, while the `int4` of `1 AS int4` stays.
///
/// The result is read through [`stored_forms`](crate::stored_forms), a range
/// or list as the comparisons it is stored as before their casts are read.
///
/// # Errors
///
/// Returns the context's error when an operand fails to resolve.
pub fn bare_literals<C: Context>(
    mut expression: Expr,
    destination: Option<&DataType>,
    context: &mut C,
) -> Result<Expr, C::Error> {
    stored_predicates::compare(&mut expression);
    let mut writer = Writer { context, scopes: Vec::new() };
    let walked = walk_mut(&mut expression, &mut writer);
    writer.leave();
    if let ControlFlow::Break(error) = walked {
        return Err(error);
    }
    if let Some(destination) = destination.and_then(builtin_type)
        && let Some((literal, target)) = literal_cast(&expression)
        && target == destination.pg_type()
        && (literal == Literal::Text || is_numeric(target))
    {
        uncast(&mut expression);
    }
    respell(&mut expression);
    Ok(expression)
}

/// What a droppable cast casts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Literal {
    /// A string literal, of unknown type until its place resolves it.
    Text,
    /// A number, of the type PostgreSQL's lexer gives it.
    Number(BuiltinType),
    /// A cast whose type PostgreSQL relabels as the outer cast's.
    Relabel,
}

/// A query or a `SELECT` around the walked node.
#[derive(Debug)]
enum Scope {
    /// A query, whose clauses outside its `SELECT` are left as written.
    Query {
        /// How many of the scopes right around it are its declarations.
        declarations: usize,
        /// Its `WITH` clause, held once read so that the walk of the query
        /// does not read it again.
        with: Option<With>,
    },
    /// Common table expressions declared to the context.
    Declared,
    /// A `SELECT` the context entered.
    Entered,
    /// A `SELECT` the context cannot read, or one inside it.
    Unread,
}

/// Drops the casts of the expressions the context reads.
struct Writer<'c, C> {
    context: &'c mut C,
    /// The scopes around the walked node, innermost last.
    scopes: Vec<Scope>,
}

impl<C: Context> VisitorMut for Writer<'_, C> {
    type Break = C::Error;

    fn pre_visit_query(&mut self, query: &mut Query) -> ControlFlow<C::Error> {
        drop_invented_ranges(query);
        let (mut declarations, mut held) = (0, None);
        if !self.unread() {
            match &mut query.with {
                Some(with) if with.recursive => {
                    self.declare(&with.cte_tables, true)?;
                    declarations = 1;
                }
                with => {
                    held = with.take();
                    for cte in held.iter_mut().flat_map(|with| &mut with.cte_tables) {
                        walk_mut(cte.query.as_mut(), self)?;
                        self.declare(slice::from_ref(cte), false)?;
                        declarations += 1;
                    }
                }
            }
        }
        self.scopes.push(Scope::Query { declarations, with: held });
        ControlFlow::Continue(())
    }

    fn post_visit_query(&mut self, query: &mut Query) -> ControlFlow<C::Error> {
        if let Some(with) = self.leave_scope() {
            query.with = Some(with);
        }
        ControlFlow::Continue(())
    }

    fn pre_visit_select(&mut self, select: &mut Select) -> ControlFlow<C::Error> {
        let scope = if self.unread() {
            Scope::Unread
        } else {
            match self.context.enter_select(select) {
                Ok(true) => Scope::Entered,
                Ok(false) => Scope::Unread,
                Err(error) => return ControlFlow::Break(error),
            }
        };
        self.scopes.push(scope);
        ControlFlow::Continue(())
    }

    fn post_visit_select(&mut self, select: &mut Select) -> ControlFlow<C::Error> {
        for item in &mut select.projection {
            unalias(item);
        }
        self.leave_scope();
        ControlFlow::Continue(())
    }

    fn post_visit_expr(&mut self, node: &mut Expr) -> ControlFlow<C::Error> {
        if self.scopes.last().is_some_and(|scope| !matches!(scope, Scope::Entered)) {
            return ControlFlow::Continue(());
        }
        self.unqualify(node);
        match self.bare_operands(node) {
            Ok(()) => ControlFlow::Continue(()),
            Err(error) => ControlFlow::Break(error),
        }
    }
}

impl<C: Context> Writer<'_, C> {
    /// Whether the innermost `SELECT` around the walked node is unread.
    fn unread(&self) -> bool {
        let mut selects = self
            .scopes
            .iter()
            .rev()
            .filter(|scope| matches!(scope, Scope::Entered | Scope::Unread));
        matches!(selects.next(), Some(Scope::Unread))
    }

    /// Declares `ctes` to the context.
    fn declare(&mut self, ctes: &[Cte], recursive: bool) -> ControlFlow<C::Error> {
        if let Err(error) = self.context.enter_ctes(ctes, recursive) {
            return ControlFlow::Break(error);
        }
        self.scopes.push(Scope::Declared);
        ControlFlow::Continue(())
    }

    /// Leaves the innermost scope, a query with its declarations, answering
    /// the `WITH` clause it holds.
    fn leave_scope(&mut self) -> Option<With> {
        match self.scopes.pop()? {
            Scope::Query { declarations, with } => {
                for _ in 0..declarations {
                    self.leave_scope();
                }
                with
            }
            Scope::Declared => {
                self.context.leave_ctes();
                None
            }
            Scope::Entered => {
                self.context.leave_select();
                None
            }
            Scope::Unread => None,
        }
    }

    /// Leaves each scope a walk broken by an error left entered.
    fn leave(&mut self) {
        while !self.scopes.is_empty() {
            self.leave_scope();
        }
    }

    /// Writes the qualified column name `node` bare where the bare name
    /// parses back as itself and resolves to the same reference.
    fn unqualify(&mut self, node: &mut Expr) {
        let Expr::CompoundIdentifier(parts) = &*node else { return };
        let [_, .., name] = parts.as_slice() else { return };
        let Ok(Some(qualified)) = self.context.reference(node) else { return };
        let bare = Expr::Identifier(name.clone());
        if let Ok(Some(unqualified)) = self.context.reference(&bare)
            && qualified.reference == unqualified.reference
            && reads_back(&bare)
        {
            *node = bare;
        }
    }

    /// Drops the casts of `node`'s literal operands PostgreSQL resolves the
    /// bare literals through.
    fn bare_operands(&mut self, node: &mut Expr) -> Result<(), C::Error> {
        if let Some(number) = spelled_number(node) {
            *node = number;
            return Ok(());
        }
        match node {
            Expr::BinaryOp { left, op, right } => {
                if compares(op) {
                    self.pair(left, right)?;
                }
                operand_casts::operator(node, self.context)
            }
            Expr::IsDistinctFrom(left, right)
            | Expr::IsNotDistinctFrom(left, right)
            | Expr::Like { any: false, expr: left, pattern: right, .. }
            | Expr::ILike { any: false, expr: left, pattern: right, .. } => self.pair(left, right),
            Expr::Case { operand: Some(operand), conditions, .. } => {
                for arm in conditions {
                    self.bare(&mut arm.condition, operand, true)?;
                }
                Ok(())
            }
            Expr::Function(call)
                if catalog_name(call).is_some_and(|name| spells(name, "string_agg")) =>
            {
                if let FunctionArguments::List(list) = &mut call.args
                    && let [
                        FunctionArg::Unnamed(FunctionArgExpr::Expr(value)),
                        FunctionArg::Unnamed(FunctionArgExpr::Expr(delimiter)),
                    ] = list.args.as_mut_slice()
                {
                    self.bare(delimiter, value, false)?;
                }
                Ok(())
            }
            Expr::AnyOp { .. } | Expr::AllOp { .. } => {
                stored_arrays::listed(node, self.context)?;
                operand_casts::operator(node, self.context)?;
                match node {
                    Expr::AnyOp { right, .. } | Expr::AllOp { right, .. } => {
                        operand_casts::elements(right, self.context)
                    }
                    _ => Ok(()),
                }
            }
            Expr::Like { any: true, pattern, .. } | Expr::ILike { any: true, pattern, .. } => {
                operand_casts::elements(pattern, self.context)
            }
            Expr::In { .. } => stored_arrays::uncast_operand(node, self.context),
            Expr::Function(call) => {
                match simple_name(&call.name).as_deref() {
                    Some("coalesce" | "greatest" | "least" | "nullif") => {
                        operand_casts::joined(&mut call.args, self.context)
                    }
                    _ => call_arguments::bare(node, self.context),
                }
            }
            Expr::Cast {
                kind: CastKind::Cast | CastKind::DoubleColon,
                expr,
                data_type,
                format: None,
            } => {
                if self.converts_through(expr, data_type) {
                    uncast(expr);
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// Whether `operand` is a string literal cast to the type PostgreSQL reads
    /// the bare literal as before it converts it to the domain `domain`.
    fn converts_through(&self, operand: &Expr, domain: &DataType) -> bool {
        let Expr::Cast {
            kind: CastKind::Cast | CastKind::DoubleColon,
            expr: literal,
            data_type,
            format: None,
        } = unnest(operand)
        else {
            return false;
        };
        if !matches!(unnest(literal), Expr::Value(value) if string_value(&value.value).is_some()) {
            return false;
        }
        let Some(domain) = self.context.data_type(domain) else { return false };
        let Cow::Owned(underlying) = domain.base(&*self.context) else { return false };
        let read = match underlying {
            Type::Builtin(builtin) => Type::Builtin(builtin.pg_type()),
            catalog @ Type::Catalog(_) => catalog,
        };
        self.context.data_type(data_type) == Some(read)
    }

    /// Drops the relabel of either operand, then the cast of either literal
    /// one, reading each against the other as its own drop leaves it.
    fn pair(&mut self, left: &mut Expr, right: &mut Expr) -> Result<(), C::Error> {
        if self.relabelled(left, right)? {
            uncast(left);
        }
        self.bare(right, left, true)?;
        self.bare(left, right, true)
    }

    /// Drops the cast of the literal `operand`, or its relabel, where
    /// PostgreSQL resolves the bare operand against `other` through it. Only a
    /// `compared` operand drops a cast of a number or a relabel.
    fn bare(&mut self, operand: &mut Expr, other: &Expr, compared: bool) -> Result<(), C::Error> {
        if compared && self.relabelled(operand, other)? {
            uncast(operand);
        }
        let Some((literal, target)) = literal_cast(operand) else {
            return Ok(());
        };
        if !compared && literal != Literal::Text {
            return Ok(());
        }
        let other = self.read(other)?;
        let Some(other) = other.ty().and_then(|ty| ty.base(self.context).builtin()) else {
            return Ok(());
        };
        let unmodified = other.pg_type();
        let resolved = match literal {
            Literal::Number(own) => {
                (own == target && target == unmodified)
                    || (target == BuiltinType::DoublePrecision
                        && matches!(other, BuiltinType::DoublePrecision | BuiltinType::Real))
            }
            Literal::Text | Literal::Relabel => {
                target == unmodified || (compared && relabels(unmodified, target))
            }
        };
        if resolved {
            uncast(operand);
        }
        Ok(())
    }

    /// Whether `operand` is a relabel PostgreSQL adds to compare what it
    /// casts with `other`. Beside a `char(n)` it adds none, comparing a bare
    /// `varchar` as another `char(n)`.
    fn relabelled(&mut self, operand: &Expr, other: &Expr) -> Result<bool, C::Error> {
        let Expr::Cast {
            kind: CastKind::Cast | CastKind::DoubleColon,
            expr,
            data_type,
            format: None,
        } = unnest(operand)
        else {
            return Ok(false);
        };
        let Some(target @ (BuiltinType::Text | BuiltinType::Inet)) = builtin_type(data_type) else {
            return Ok(false);
        };
        let source = self.read(expr)?;
        let source = source.ty().and_then(|ty| ty.base(self.context).builtin());
        if !source.is_some_and(|source| relabels(source.pg_type(), target)) {
            return Ok(false);
        }
        let other = self.read(other)?;
        if other.is_untyped() {
            return Ok(true);
        }
        let other = other.ty().and_then(|ty| ty.base(self.context).builtin());
        Ok(other.map(BuiltinType::pg_type).is_some_and(|other| {
            other == target
                || relabels(other, target)
                || (target == BuiltinType::Text && other == BuiltinType::Name)
        }))
    }

    /// The facts PostgreSQL knows about `expression`.
    fn read(&mut self, expression: &Expr) -> Result<Evaluation<C::Type>, C::Error> {
        evaluate(expression, &PostgreSqlDialect {}, self.context, &Guarantees::new())
    }
}

/// Drops the alias of `item` when PostgreSQL names its column alike without it.
fn unalias(item: &mut SelectItem) {
    let SelectItem::ExprWithAlias { expr, alias } = item else { return };
    if column_name(expr).is_some_and(|(name, _)| name == folded(alias)) {
        *item = SelectItem::UnnamedExpr(mem::replace(expr, Expr::Value(Value::Null.into())));
    }
}

/// How `FigureColname` settles a column's name, the stronger name winning
/// where a cast or a `CASE` offers two.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Naming {
    /// No name, so the column is `?column?`.
    Nameless,
    /// A name a cast's type or a keyword gives.
    Weak,
    /// A name a column, a field, a call or a subquery's column gives.
    Strong,
}

/// The name PostgreSQL gives the output column of `expression` when no alias
/// names it, `None` where the expression is not one whose name is modelled.
fn column_name(expression: &Expr) -> Option<(Cow<'_, str>, Naming)> {
    let strong = |name: &'static str| Some((Cow::Borrowed(name), Naming::Strong));
    match expression {
        Expr::Identifier(name) => Some((folded(name), Naming::Strong)),
        Expr::CompoundIdentifier(parts) => Some((folded(parts.last()?), Naming::Strong)),
        Expr::CompoundFieldAccess { root, access_chain } => {
            let Some(access) =
                access_chain.iter().rfind(|access| !matches!(access, AccessExpr::Subscript(_)))
            else {
                return column_name(root);
            };
            let AccessExpr::Dot(Expr::Identifier(field)) = access else { return None };
            Some((folded(field), Naming::Strong))
        }
        Expr::Function(call) => {
            let ObjectNamePart::Identifier(name) = call.name.0.last()? else { return None };
            Some((folded(name), Naming::Strong))
        }
        Expr::Nested(inner) | Expr::Collate { expr: inner, .. } => column_name(inner),
        Expr::Cast {
            kind: CastKind::Cast | CastKind::DoubleColon,
            expr,
            data_type,
            format: None,
        } => {
            match column_name(expr)? {
                strong @ (_, Naming::Strong) => Some(strong),
                _ => Some((type_name(data_type)?, Naming::Weak)),
            }
        }
        Expr::TypedString(typed) => Some((type_name(&typed.data_type)?, Naming::Weak)),
        Expr::Case { else_result, .. } => {
            match else_result.as_deref().map(column_name) {
                Some(None) => None,
                Some(Some(strong @ (_, Naming::Strong))) => Some(strong),
                _ => Some((Cow::Borrowed("case"), Naming::Weak)),
            }
        }
        Expr::Subquery(query) => Some((query_column_name(&query.body)?, Naming::Strong)),
        Expr::Array(_) => strong("array"),
        Expr::Tuple(_) => strong("row"),
        Expr::Exists { negated: false, .. } => strong("exists"),
        Expr::Extract { .. } => strong("extract"),
        Expr::Substring { .. } => strong("substring"),
        Expr::Position { .. } => strong("position"),
        Expr::Overlay { .. } => strong("overlay"),
        Expr::Ceil { .. } => strong("ceil"),
        Expr::Floor { .. } => strong("floor"),
        Expr::AtTimeZone { .. } => strong("timezone"),
        Expr::Trim { trim_where, .. } => {
            strong(match trim_where {
                Some(TrimWhereField::Leading) => "ltrim",
                Some(TrimWhereField::Trailing) => "rtrim",
                Some(TrimWhereField::Both) | None => "btrim",
            })
        }
        Expr::BinaryOp { op: BinaryOperator::Overlaps, .. } => strong("overlaps"),
        Expr::Value(_)
        | Expr::BinaryOp { .. }
        | Expr::UnaryOp { .. }
        | Expr::IsNull { .. }
        | Expr::IsNotNull { .. }
        | Expr::IsTrue(_)
        | Expr::IsNotTrue(_)
        | Expr::IsFalse(_)
        | Expr::IsNotFalse(_)
        | Expr::IsUnknown(_)
        | Expr::IsNotUnknown(_)
        | Expr::IsDistinctFrom(..)
        | Expr::IsNotDistinctFrom(..)
        | Expr::In { .. }
        | Expr::Between { .. }
        | Expr::Like { .. }
        | Expr::ILike { .. }
        | Expr::SimilarTo { .. }
        | Expr::AnyOp { .. }
        | Expr::AllOp { .. }
        | Expr::Exists { negated: true, .. } => Some((Cow::Borrowed("?column?"), Naming::Nameless)),
        _ => None,
    }
}

/// The name of the first output column of the query `body`, `column1` for a
/// `VALUES` list.
fn query_column_name(mut body: &SetExpr) -> Option<Cow<'_, str>> {
    while let SetExpr::SetOperation { left, .. } = body {
        body = left;
    }
    if let SetExpr::Values(_) = body {
        return Some(Cow::Borrowed("column1"));
    }
    let SetExpr::Select(select) = body else { return None };
    match select.projection.first()? {
        SelectItem::UnnamedExpr(expression) => column_name(expression).map(|(name, _)| name),
        SelectItem::ExprWithAlias { alias, .. } => Some(folded(alias)),
        _ => None,
    }
}

/// The last name of `data_type` as PostgreSQL's grammar spells it, the
/// catalog name of a built-in type.
fn type_name(data_type: &DataType) -> Option<Cow<'_, str>> {
    match data_type {
        DataType::Custom(name, _) => {
            let ObjectNamePart::Identifier(name) = name.0.last()? else { return None };
            Some(folded(name))
        }
        DataType::Array(_) => None,
        _ => Some(Cow::Borrowed(builtin_type(data_type)?.catalog_name())),
    }
}

/// `name` as PostgreSQL folds it.
pub(crate) fn folded(name: &Ident) -> Cow<'_, str> {
    normalize_identifier(&name.value, name.quote_style.is_some())
}

/// Whether `op` is a comparison or a pattern match.
const fn compares(op: &BinaryOperator) -> bool {
    matches!(
        op,
        BinaryOperator::Eq
            | BinaryOperator::NotEq
            | BinaryOperator::Lt
            | BinaryOperator::LtEq
            | BinaryOperator::Gt
            | BinaryOperator::GtEq
            | BinaryOperator::PGLikeMatch
            | BinaryOperator::PGNotLikeMatch
            | BinaryOperator::PGILikeMatch
            | BinaryOperator::PGNotILikeMatch
    )
}

/// The literal `expression` casts and the unmodified built-in type it casts
/// it to.
pub(crate) fn literal_cast(expression: &Expr) -> Option<(Literal, BuiltinType)> {
    let Expr::Cast { kind: CastKind::Cast | CastKind::DoubleColon, expr, data_type, format: None } =
        unnest(expression)
    else {
        return None;
    };
    let target = builtin_type(data_type).filter(|target| *target == target.pg_type())?;
    let literal = match unnest(expr) {
        Expr::Value(value) if string_value(&value.value).is_some() => Literal::Text,
        operand => {
            let (digits, negated) = signed_number(operand, false)?;
            Literal::Number(number_literal(digits, negated)?.1)
        }
    };
    Some((literal, target))
}

/// The relabel `expression` writes over a cast, with the relabelled type.
pub(crate) fn relabel(expression: &Expr) -> Option<(Literal, BuiltinType)> {
    let Expr::Cast { kind: CastKind::Cast | CastKind::DoubleColon, expr, data_type, format: None } =
        unnest(expression)
    else {
        return None;
    };
    let Expr::Cast {
        kind: CastKind::Cast | CastKind::DoubleColon,
        data_type: source,
        format: None,
        ..
    } = unnest(expr)
    else {
        return None;
    };
    let target = builtin_type(data_type)?;
    relabels(builtin_type(source)?.pg_type(), target).then_some((Literal::Relabel, target))
}

/// Whether PostgreSQL relabels a value of the unmodified type `source` as
/// `target` to compare it.
pub(crate) const fn relabels(source: BuiltinType, target: BuiltinType) -> bool {
    matches!(
        (source, target),
        (BuiltinType::Varchar(None), BuiltinType::Text) | (BuiltinType::Cidr, BuiltinType::Inet)
    )
}

/// Replaces the cast `expression` is with what it casts.
pub(crate) fn uncast(expression: &mut Expr) {
    let mut node = mem::replace(expression, Expr::Value(Value::Null.into()));
    let mut uncast = false;
    loop {
        node = match node {
            Expr::Nested(inner) => *inner,
            Expr::Cast { expr, .. } if !uncast => {
                uncast = true;
                *expr
            }
            literal => {
                *expression = literal;
                return;
            }
        };
    }
}

/// The number `expression` writes as a string literal cast to the number's
/// own type, as `'-0.5'::numeric` and `'3000000000'::bigint` do.
fn spelled_number(expression: &Expr) -> Option<Expr> {
    let Expr::Cast { kind: CastKind::Cast | CastKind::DoubleColon, expr, data_type, format: None } =
        expression
    else {
        return None;
    };
    let Expr::Value(value) = unnest(expr) else { return None };
    let text = string_value(&value.value)?;
    let (digits, negated) = text.strip_prefix('-').map_or((text, false), |digits| (digits, true));
    let (whole, fraction) = digits.split_once('.').unwrap_or((digits, "0"));
    if whole.is_empty()
        || fraction.is_empty()
        || !whole.bytes().chain(fraction.bytes()).all(|byte| byte.is_ascii_digit())
    {
        return None;
    }
    let target = builtin_type(data_type)?;
    if number_literal(digits, negated)?.1 != target {
        return None;
    }
    let number = Expr::Value(Value::Number(digits.to_string(), false).into());
    Some(if negated {
        Expr::UnaryOp { op: UnaryOperator::Minus, expr: Box::new(number) }
    } else {
        number
    })
}

/// `node` without each pair of parentheses around an expression whose removal
/// leaves the expression PostgreSQL's grammar reads from its SQL unchanged,
/// so a whole view body or statement as PostgreSQL prints it loses the pairs
/// it prints around each of its expressions.
///
/// Each pair is tried in turn by printing the outermost expression holding
/// it without it and parsing that SQL back under [`PostgreSqlDialect`], so
/// an expression whose SQL does not parse back to it keeps every pair.
/// `NOT EXISTS (...)` is read as PostgreSQL reads it, `NOT` over all of
/// `EXISTS (...) IS NULL`, so `(NOT EXISTS (...)) IS NULL` keeps its pair.
/// Parentheses around anything else, as a join, stay.
#[must_use]
pub fn minimal_parentheses<N: WalkMut>(mut node: N) -> N {
    let _ = walk_mut(&mut node, &mut Outermost { depth: 0 });
    node
}

/// Rewrites each expression no other expression holds.
struct Outermost {
    /// The expressions around the walked node.
    depth: usize,
}

impl VisitorMut for Outermost {
    type Break = Infallible;

    fn pre_visit_expr(&mut self, _node: &mut Expr) -> ControlFlow<Infallible> {
        self.depth += 1;
        ControlFlow::Continue(())
    }

    fn post_visit_expr(&mut self, node: &mut Expr) -> ControlFlow<Infallible> {
        self.depth -= 1;
        if self.depth == 0 {
            let expression = mem::replace(node, Expr::Value(Value::Null.into()));
            *node = minimal_expression(expression);
        }
        ControlFlow::Continue(())
    }
}

/// `expression` without each pair of parentheses whose removal leaves it as
/// PostgreSQL's grammar reads it.
fn minimal_expression(mut expression: Expr) -> Expr {
    let mut position = 0;
    loop {
        let mut candidate = expression.clone();
        if !unwrapped(&mut candidate, position) {
            return expression;
        }
        if reads_back(&candidate) && negated_exists_reads_back(&candidate) {
            expression = candidate;
        } else {
            position += 1;
        }
    }
}

/// Replaces the parentheses met at `position` in a walk of `expression` by
/// what they hold, `false` when the walk meets fewer.
fn unwrapped(expression: &mut Expr, position: usize) -> bool {
    let mut met = 0;
    walk_expressions_mut(expression, |node| {
        let Expr::Nested(inner) = node else { return ControlFlow::Continue(()) };
        if met < position {
            met += 1;
            return ControlFlow::Continue(());
        }
        let inner = mem::replace(inner.as_mut(), Expr::Value(Value::Null.into()));
        *node = inner;
        ControlFlow::Break(())
    })
    .is_break()
}

/// Whether the SQL of `expression` parses back to `expression`.
fn reads_back(expression: &Expr) -> bool {
    Parser::new(&PostgreSqlDialect {})
        .try_with_sql(&expression.to_string())
        .and_then(|mut parser| parser.parse_expr())
        .is_ok_and(|read| read == *expression)
}

/// Whether `expression` reads back with each negated `EXISTS` written
/// `NOT (EXISTS (...))`.
///
/// `sqlparser` applies an operator after `NOT EXISTS (...)` to the negated
/// `EXISTS`, where PostgreSQL applies `NOT` last, as `sqlparser` does for the
/// parenthesized spelling (row C24 of
/// <https://github.com/apache/datafusion-sqlparser-rs/issues/2840>).
fn negated_exists_reads_back(expression: &Expr) -> bool {
    let met = walk_expressions(expression, |node| {
        if matches!(node, Expr::Exists { negated: true, .. }) {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    });
    if met.is_continue() {
        return true;
    }
    let mut spelled = expression.clone();
    let _: ControlFlow<Infallible> = walk_expressions_mut(&mut spelled, |node| {
        if let Expr::Exists { negated: negated @ true, .. } = node {
            *negated = false;
            let exists = mem::replace(node, Expr::Value(Value::Null.into()));
            *node = Expr::UnaryOp {
                op: UnaryOperator::Not,
                expr: Box::new(Expr::Nested(Box::new(exists))),
            };
        }
        ControlFlow::Continue(())
    });
    reads_back(&spelled)
}

/// Whether `target` is a number type.
const fn is_numeric(target: BuiltinType) -> bool {
    matches!(
        target,
        BuiltinType::Smallint
            | BuiltinType::Integer
            | BuiltinType::Bigint
            | BuiltinType::Numeric(_)
            | BuiltinType::Real
            | BuiltinType::DoublePrecision
    )
}
