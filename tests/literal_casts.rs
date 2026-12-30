//! Literal casts written back as the bare literals PostgreSQL resolves to them.

use core::convert::Infallible;

use sql_values::postgres::{BuiltinType, CharLength};
use sqlparser::{
    ast::{
        Cte, DataType, Expr, Function, ObjectName, ObjectNamePart, Query, Select, SelectItem,
        SetExpr, TableFactor,
    },
    dialect::PostgreSqlDialect,
    parser::{Parser, ParserError},
};
use sqlparser_expr_eval::{
    Callee, CalleeKind, Context, Evaluation, NullInput, NullResult, Resolved, Type, Volatility,
    bare_literals,
};

#[expect(dead_code, reason = "the casts read no built-in callee")]
mod common;

use common::{Ctx, column, parse};

fn charms() -> Ctx {
    let builtin = |ty| column(Type::Builtin(ty), true);
    Ctx::with_columns(vec![
        ("luck".to_string(), builtin(BuiltinType::DoublePrecision)),
        ("r".to_string(), builtin(BuiltinType::Real)),
        ("n".to_string(), builtin(BuiltinType::Numeric(None))),
        ("i".to_string(), builtin(BuiltinType::Integer)),
        ("b".to_string(), builtin(BuiltinType::Bigint)),
        ("t".to_string(), builtin(BuiltinType::Text)),
        ("v".to_string(), builtin(BuiltinType::Varchar(CharLength::new(10)))),
        ("c".to_string(), builtin(BuiltinType::Bpchar(CharLength::new(3)))),
        ("ip".to_string(), builtin(BuiltinType::Inet)),
    ])
    .with_callee(
        "string_agg",
        Callee::new(
            None,
            NullInput::Strict,
            NullResult::AnyInput,
            Volatility::Immutable,
            CalleeKind::Aggregate,
            Type::Builtin(BuiltinType::Text),
            false,
            false,
            false,
            0,
        ),
    )
}

fn data_type(spelled: &str) -> DataType {
    Parser::new(&PostgreSqlDialect {})
        .try_with_sql(spelled)
        .and_then(|mut parser| parser.parse_data_type())
        .expect("the type parses")
}

/// `stored` as `bare_literals` writes it, assigned to `destination` when
/// one is named.
fn bare(stored: &str, destination: Option<&str>) -> String {
    let destination = destination.map(data_type);
    bare_literals(parse(stored), destination.as_ref(), &mut charms())
        .expect("the columns resolve")
        .to_string()
}

fn assert_bare(stored: &str, written: &str) {
    assert_eq!(bare(stored, None), parse(written).to_string(), "{stored}");
}

/// Each stored spelling is the one PostgreSQL 16 prints for the written one.
#[test]
fn casts_the_bare_literal_resolves_to_are_dropped() {
    for (stored, written) in [
        ("luck > (0.5)::double precision", "luck > 0.5"),
        ("luck > ('-0.5'::numeric)::double precision", "luck > -0.5"),
        ("luck > (1)::double precision", "luck > 1"),
        ("r > (0.5)::double precision", "r > 0.5"),
        ("r > (1)::double precision", "r > 1"),
        ("luck > '0.5'::double precision", "luck > '0.5'"),
        ("n > '-0.5'::numeric", "n > -0.5"),
        ("t = 'eng'::text", "t = 'eng'"),
        ("t ~~* 'a%'::text", "t ~~* 'a%'"),
        ("t !~~ '%*'::text", "t !~~ '%*'"),
        ("t ILIKE 'a%'::text", "t ILIKE 'a%'"),
        ("t IS DISTINCT FROM 'q'::text", "t IS DISTINCT FROM 'q'"),
        ("c = 'x'::bpchar", "c = 'x'"),
        ("b = '5'::bigint", "b = '5'"),
        ("'eng'::text = t", "'eng' = t"),
        (
            "CASE t WHEN 'forward'::text THEN 1 ELSE NULL::integer END",
            "CASE t WHEN 'forward' THEN 1 ELSE NULL::integer END",
        ),
        (
            "string_agg(t, ','::text ORDER BY CASE WHEN (t = 'forward'::text) THEN 1 ELSE NULL::integer END) = 'a,b'::text",
            "string_agg(t, ',' ORDER BY CASE WHEN (t = 'forward') THEN 1 ELSE NULL::integer END) = 'a,b'",
        ),
    ] {
        assert_bare(stored, written);
    }
}

#[test]
fn casts_changing_the_value_or_the_operator_are_kept() {
    for kept in [
        "t = 'writer'::character varying(3)",
        "i = 1.5::integer",
        "b = 5::bigint",
        "n > '1.50'::numeric(5,2)",
        "luck > (0.5)::real",
        "n > (0.5)::double precision",
        "unknown_column = 'x'::text",
        "string_agg(t, 5::text) = 'a'",
        "string_agg(t) = 'a'::character varying",
        "EXISTS (SELECT 1 FROM charms WHERE luck > (0.5)::double precision)",
    ] {
        assert_bare(kept, kept);
    }
}

/// PostgreSQL relabels a `varchar` compared with a `text` as `text`, and the
/// written `varchar(3)` truncating the literal stays.
#[test]
fn a_relabel_over_a_kept_cast_is_dropped() {
    assert_bare("t = ('writer'::character varying(3))::text", "t = 'writer'::character varying(3)");
    assert_bare("('writer'::character varying(3))::text = t", "'writer'::character varying(3) = t");
    assert_bare("ip = ('10.0.0.0/8'::cidr)::inet", "ip = '10.0.0.0/8'::cidr");
}

/// `charms` with a `name`, a `cidr` and a domain over `varchar(4)`.
fn relabelled() -> Ctx {
    let mut context = charms();
    for (name, ty) in [
        ("w", Type::Builtin(BuiltinType::Varchar(None))),
        ("nm", Type::Builtin(BuiltinType::Name)),
        ("ci", Type::Builtin(BuiltinType::Cidr)),
        ("dv", Type::Catalog("short_text".to_string())),
    ] {
        context.columns.push((name.to_string(), column(ty, true)));
    }
    context
        .domains
        .push(("short_text".to_string(), Type::Builtin(BuiltinType::Varchar(CharLength::new(4)))));
    context
}

fn assert_relabelled(stored: &str, written: &str) {
    for sql in [stored, written] {
        let read = bare_literals(parse(sql), None, &mut relabelled()).expect("the columns resolve");
        assert_eq!(read.to_string(), parse(written).to_string(), "{sql}");
    }
}

/// PostgreSQL 18.7 prints each first spelling for the second.
#[test]
fn a_relabel_of_a_compared_operand_is_dropped() {
    for (stored, written) in [
        ("(v)::text <> 'x'::text", "v <> 'x'"),
        ("'x'::text = (v)::text", "'x' = v"),
        ("(v)::text = 'x'", "v = 'x'"),
        ("(v)::text = 'x'::character varying", "v = 'x'"),
        ("(dv)::text < 'x'::text", "dv < 'x'"),
        ("(v)::text IS DISTINCT FROM 'x'::text", "v IS DISTINCT FROM 'x'"),
        ("(v)::text ~~ 'x%'::text", "v ~~ 'x%'"),
        ("(v)::text !~~* 'x%'::text", "v !~~* 'x%'"),
        ("(v)::text = (w)::text", "v = w"),
        ("(dv)::text = (v)::text", "dv = v"),
        ("(v)::text = t", "v = t"),
        ("t = (v)::text", "t = v"),
        ("(v)::text = nm", "v = nm"),
        ("nm ~~ (v)::text", "nm ~~ v"),
        ("(v)::text = (c)::text", "v = (c)::text"),
        ("((c)::character varying)::text = 'x'::text", "(c)::character varying = 'x'"),
        ("(v)::text = ('x'::character varying)::text", "v = 'x'"),
        (
            "(v)::text = ('abcdef'::character varying(3))::text",
            "v = 'abcdef'::character varying(3)",
        ),
        ("(ci)::inet = '10.0.0.0/8'::inet", "ci = '10.0.0.0/8'"),
        ("(ci)::inet = ip", "ci = ip"),
        ("(ci)::inet = (ci)::inet", "ci = ci"),
        ("CASE v WHEN 'a'::text THEN 1 END", "CASE v WHEN 'a' THEN 1 END"),
        ("CASE dv WHEN 'a'::text THEN 1 END", "CASE dv WHEN 'a' THEN 1 END"),
    ] {
        assert_relabelled(stored, written);
    }
}

/// PostgreSQL 18.7 stores each otherwise than without the cast.
#[test]
fn a_cast_that_picks_the_comparison_stays() {
    for kept in [
        "v::text = c",
        "c::text = 'x'",
        "nm::text = 'x'",
        "t::character varying = 'x'",
        "v::text = unknown_column",
        "unknown_column::text = 'x'",
    ] {
        assert_relabelled(kept, kept);
    }
}

/// PostgreSQL 18 stores `first & second || suffix = '05'` with the cast.
#[test]
fn a_cast_beside_a_concatenated_bitwise_operator_is_dropped() {
    for operator in ["&", "|", "#", "<<", ">>"] {
        assert_bare(
            &format!("((i {operator} i) || t) = '05'::text"),
            &format!("((i {operator} i) || t) = '05'"),
        );
    }
    assert_bare("((~i) || t) = '05'::text", "((~i) || t) = '05'");
}

/// Bare, a `text` compared with a `char(3)` reads it as `text` through the
/// cast that drops its trailing spaces, and a `text` cast to `varchar(2)`
/// truncates it.
#[test]
fn a_cast_over_a_kept_cast_changing_the_operator_or_the_value_stays() {
    for kept in [
        "c = ('x '::text)::bpchar",
        "v = ('writer'::text)::character varying(2)",
        "i = ('5'::text)::integer",
    ] {
        assert_bare(kept, kept);
    }
}

/// Dropping both casts would compare two untyped literals as `text`.
#[test]
fn of_two_cast_literals_one_keeps_its_cast() {
    assert_bare("'2020-1-1'::date = '2020-01-01'::date", "'2020-1-1'::date = '2020-01-01'");
}

/// A context failing every reference.
struct Unreadable;

impl Context for Unreadable {
    type Reference = String;
    type Type = Infallible;
    type Operator = Infallible;
    type Function = Infallible;
    type Cast = Infallible;
    type OperatorFamily = Infallible;
    type Error = &'static str;

    fn reference(&mut self, _expression: &Expr) -> Result<Option<Resolved<String>>, &'static str> {
        Err("unreadable")
    }

    fn callees(&mut self, _call: &Function) -> Result<Vec<Callee>, &'static str> {
        Ok(Vec::new())
    }
}

#[test]
fn an_operand_the_context_fails_to_read_fails_the_rewrite() {
    assert_eq!(bare_literals(parse("t = 'x'::text"), None, &mut Unreadable), Err("unreadable"));
}

#[test]
fn a_relabelled_operand_the_context_fails_to_read_fails_the_rewrite() {
    for stored in ["(t)::text = 'x'", "'x' = (t)::text", "'x'::character varying(3)::text = t"] {
        assert_eq!(bare_literals(parse(stored), None, &mut Unreadable), Err("unreadable"));
    }
}

#[test]
fn a_number_spelled_as_its_own_type_is_written_as_the_number() {
    assert_bare("'3000000000'::bigint", "3000000000");
    assert_bare("'-7'::integer", "-7");
    assert_bare("'7'::bigint", "'7'::bigint");
    assert_bare("'0x1F'::integer", "'0x1F'::integer");
}

/// The columns of a table with what each holds.
type Columns = Vec<(String, Evaluation<String>)>;

/// A row of `docs` with each `SELECT` from one known table or common table
/// expression entered over it.
struct Scoped {
    row: Ctx,
    tables: Vec<(&'static str, Columns)>,
    /// The columns the entered selects read with the name each `FROM`
    /// exposes, innermost last.
    entered: Vec<(Columns, String)>,
    /// The common table expressions of each declaration, innermost last,
    /// with no columns where the context cannot read them.
    declared: Vec<Vec<(String, Option<Columns>)>>,
}

impl Scoped {
    fn docs() -> Self {
        let builtin = |ty| column(Type::Builtin(ty), true);
        let columns = |columns: [(&str, BuiltinType); 2]| {
            columns.into_iter().map(|(name, ty)| (name.to_string(), builtin(ty))).collect()
        };
        Self {
            row: Ctx::with_columns(columns([
                ("owner", BuiltinType::Text),
                ("luck", BuiltinType::Numeric(None)),
            ])),
            tables: vec![
                (
                    "charms",
                    columns([("luck", BuiltinType::DoublePrecision), ("team", BuiltinType::Text)]),
                ),
                ("members", columns([("team", BuiltinType::Text), ("rank", BuiltinType::Integer)])),
            ],
            entered: Vec::new(),
            declared: Vec::new(),
        }
    }

    /// The columns `FROM name` reads.
    fn relation(&self, name: &ObjectName) -> Option<Columns> {
        let last = name.0.last().and_then(ObjectNamePart::as_ident)?;
        if name.0.len() == 1 {
            let mut declared = self.declared.iter().rev().flatten();
            if let Some((_, columns)) = declared.find(|(cte, _)| *cte == last.value) {
                return columns.clone();
            }
        }
        self.tables
            .iter()
            .find(|(table, _)| *table == last.value)
            .map(|(_, columns)| columns.clone())
    }

    /// The columns `query` returns, each an integer or a column of its
    /// `FROM`.
    fn output(&mut self, query: &Query) -> Result<Option<Columns>, ParserError> {
        let mut body = query.body.as_ref();
        while let SetExpr::SetOperation { left, .. } = body {
            body = left;
        }
        let SetExpr::Select(select) = body else { return Ok(None) };
        let entered = !select.from.is_empty();
        if entered && !self.enter_select(select)? {
            return Ok(None);
        }
        let columns = select
            .projection
            .iter()
            .map(|item| {
                let (value, name) = match item {
                    SelectItem::ExprWithAlias { expr, alias } => (expr, alias),
                    SelectItem::UnnamedExpr(value @ Expr::Identifier(name)) => (value, name),
                    SelectItem::UnnamedExpr(value @ Expr::CompoundIdentifier(parts)) => {
                        (value, &parts[1])
                    }
                    _ => return Ok(None),
                };
                let evaluation = if matches!(value, Expr::Value(_)) {
                    Some(column(Type::Builtin(BuiltinType::Integer), true))
                } else {
                    self.reference(value)?.map(|resolved| resolved.evaluation)
                };
                Ok(evaluation.map(|evaluation| (name.value.clone(), evaluation)))
            })
            .collect();
        if entered {
            self.leave_select();
        }
        columns
    }
}

impl Context for Scoped {
    type Reference = String;
    type Type = String;
    type Operator = Infallible;
    type Function = Infallible;
    type Cast = Infallible;
    type OperatorFamily = Infallible;
    type Error = ParserError;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, String>>, ParserError> {
        let (qualifier, name) = match expression {
            Expr::Identifier(name) => (None, name),
            Expr::CompoundIdentifier(parts) if parts.len() == 2 => (Some(&parts[0]), &parts[1]),
            _ => return self.row.reference(expression),
        };
        if name.value == "broken" {
            return Err(ParserError::ParserError("broken".to_string()));
        }
        let scopes = self
            .entered
            .iter()
            .enumerate()
            .rev()
            .map(|(depth, (columns, exposed))| (depth + 1, exposed.as_str(), columns))
            .chain([(0, "docs", &self.row.columns)]);
        for (depth, exposed, columns) in scopes {
            if qualifier.is_some_and(|qualifier| qualifier.value != exposed) {
                continue;
            }
            let found = columns.iter().find(|(column, _)| *column == name.value);
            if let Some((column, evaluation)) = found {
                let reference = format!("{depth}:{exposed}.{column}");
                return Ok(Some(Resolved { reference, evaluation: evaluation.clone() }));
            }
            if qualifier.is_some() {
                return Ok(None);
            }
        }
        Ok(None)
    }

    fn callees(&mut self, call: &Function) -> Result<Vec<Callee<String>>, ParserError> {
        self.row.callees(call)
    }

    fn enter_select(&mut self, select: &Select) -> Result<bool, ParserError> {
        let [from] = select.from.as_slice() else {
            return Ok(false);
        };
        let TableFactor::Table { name, alias, .. } = &from.relation else {
            return Ok(false);
        };
        let Some(last) = name.0.last().and_then(ObjectNamePart::as_ident) else {
            return Ok(false);
        };
        if last.value == "broken" {
            return Err(ParserError::ParserError("broken".to_string()));
        }
        let Some(columns) = self.relation(name) else {
            return Ok(false);
        };
        if !from.joins.is_empty() {
            return Ok(false);
        }
        let exposed = alias.as_ref().map_or(&last.value, |alias| &alias.name.value).clone();
        self.entered.push((columns, exposed));
        Ok(true)
    }

    fn leave_select(&mut self) {
        self.entered.pop().expect("every left select was entered");
    }

    fn enter_ctes(&mut self, ctes: &[Cte], recursive: bool) -> Result<(), ParserError> {
        let unread = |cte: &Cte| (cte.alias.name.value.clone(), None);
        if recursive {
            self.declared.push(ctes.iter().map(unread).collect());
        }
        let columns = ctes
            .iter()
            .map(|cte| Ok((cte.alias.name.value.clone(), self.output(&cte.query)?)))
            .collect::<Result<_, ParserError>>();
        if recursive {
            self.declared.pop();
        }
        self.declared.push(columns?);
        Ok(())
    }

    fn leave_ctes(&mut self) {
        self.declared.pop().expect("every dropped declaration was made");
    }
}

/// `stored` as `bare_literals` writes it over a `docs` row, with every
/// entered select left.
fn bare_scoped(stored: &str) -> Result<String, ParserError> {
    let mut context = Scoped::docs();
    let written = bare_literals(parse(stored), None, &mut context);
    assert!(context.entered.is_empty(), "{stored} leaves {:?} entered", context.entered);
    assert!(context.declared.is_empty(), "{stored} leaves {:?} declared", context.declared);
    written.map(|written| written.to_string())
}

fn assert_bare_scoped(stored: &str, written: &str) {
    assert_eq!(bare_scoped(stored), Ok(parse(written).to_string()), "{stored}");
}

/// Each operand resolves in the select holding it, a correlated one in the
/// scope around it.
#[test]
fn casts_in_an_entered_select_are_dropped_in_its_scope() {
    for (stored, written) in [
        (
            "EXISTS (SELECT 1 FROM charms WHERE charms.luck > (0.5)::double precision)",
            "EXISTS (SELECT 1 FROM charms WHERE luck > 0.5)",
        ),
        (
            "EXISTS (SELECT 1 FROM members WHERE members.team = 'eng'::text)",
            "EXISTS (SELECT 1 FROM members WHERE team = 'eng')",
        ),
        (
            "EXISTS (SELECT 1 FROM members WHERE team = owner AND owner = 'eng'::text)",
            "EXISTS (SELECT 1 FROM members WHERE team = owner AND owner = 'eng')",
        ),
        (
            "EXISTS (SELECT 1 FROM charms WHERE luck > (0.5)::double precision) AND luck > (0.5)::double precision",
            "EXISTS (SELECT 1 FROM charms WHERE luck > 0.5) AND luck > (0.5)::double precision",
        ),
        (
            "EXISTS (SELECT 1 FROM members WHERE EXISTS (SELECT 1 FROM charms WHERE luck > (1)::double precision AND members.team = 'eng'::text))",
            "EXISTS (SELECT 1 FROM members WHERE EXISTS (SELECT 1 FROM charms WHERE luck > 1 AND members.team = 'eng'))",
        ),
        (
            "owner IN (SELECT team FROM members WHERE rank = (1)::integer UNION SELECT team FROM charms WHERE luck > (0.5)::double precision)",
            "owner IN (SELECT team FROM members WHERE rank = 1 UNION SELECT team FROM charms WHERE luck > 0.5)",
        ),
    ] {
        assert_bare_scoped(stored, written);
    }
}

/// A select the context does not enter keeps the selects inside it unread
/// too, and a query's `ORDER BY` stands outside its select.
#[test]
fn casts_outside_an_entered_select_are_kept() {
    for kept in [
        "EXISTS (SELECT 1 FROM ledger WHERE owner = 'eng'::text)",
        "EXISTS (SELECT 1 FROM ledger WHERE EXISTS (SELECT 1 FROM members WHERE members.team = 'eng'::text))",
        "owner = (SELECT team FROM members ORDER BY team = 'eng'::text LIMIT 1)",
        "EXISTS (SELECT 1 FROM members WHERE rank = 5::bigint)",
    ] {
        assert_bare_scoped(kept, kept);
    }
}

#[test]
fn an_operand_failing_in_an_entered_select_fails_the_rewrite_and_leaves_it() {
    assert_eq!(
        bare_scoped(
            "EXISTS (SELECT 1 FROM members WHERE EXISTS (SELECT 1 FROM charms WHERE broken = 'x'::text))"
        ),
        Err(ParserError::ParserError("broken".to_string()))
    );
}

#[test]
fn a_select_the_context_fails_to_enter_fails_the_rewrite_and_leaves_the_outer_one() {
    assert_eq!(
        bare_scoped("EXISTS (SELECT 1 FROM members WHERE EXISTS (SELECT 1 FROM broken))"),
        Err(ParserError::ParserError("broken".to_string()))
    );
}

/// A context with one scope for every query, entering each select without
/// tracking it.
struct Flat(Ctx);

impl Context for Flat {
    type Reference = String;
    type Type = String;
    type Operator = Infallible;
    type Function = Infallible;
    type Cast = Infallible;
    type OperatorFamily = Infallible;
    type Error = ParserError;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, String>>, ParserError> {
        self.0.reference(expression)
    }

    fn callees(&mut self, call: &Function) -> Result<Vec<Callee<String>>, ParserError> {
        self.0.callees(call)
    }

    fn enter_select(&mut self, _select: &Select) -> Result<bool, ParserError> {
        Ok(true)
    }
}

#[test]
fn a_context_with_one_scope_reads_every_select() {
    for (stored, written) in [
        (
            "EXISTS (SELECT 1 FROM charms WHERE luck > (0.5)::double precision)",
            "EXISTS (SELECT 1 FROM charms WHERE luck > 0.5)",
        ),
        (
            "EXISTS (WITH a AS (SELECT 1 FROM charms WHERE luck > (0.5)::double precision) SELECT 1 FROM a WHERE luck > (1)::double precision)",
            "EXISTS (WITH a AS (SELECT 1 FROM charms WHERE luck > 0.5) SELECT 1 FROM a WHERE luck > 1)",
        ),
    ] {
        let read = bare_literals(parse(stored), None, &mut Flat(charms())).expect("luck resolves");
        assert_eq!(read.to_string(), parse(written).to_string(), "{stored}");
    }
}

/// `stored` as `bare_literals` writes it beside domains over `text`,
/// `varchar(3)`, `char(3)`, an enum and another domain.
fn bare_over_domains(stored: &str) -> String {
    let catalog = |name: &str| Type::Catalog(name.to_string());
    let mut context = charms();
    context.enums.push(("mood".to_string(), vec!["ok".to_string()]));
    context.domains.extend(
        [
            ("doc_tag", Type::Builtin(BuiltinType::Text)),
            ("code", Type::Builtin(BuiltinType::Varchar(CharLength::new(3)))),
            ("padded", Type::Builtin(BuiltinType::Bpchar(CharLength::new(3)))),
            ("nested", catalog("doc_tag")),
            ("feeling", catalog("mood")),
        ]
        .map(|(name, base)| (name.to_string(), base)),
    );
    bare_literals(parse(stored), None, &mut context).expect("the columns resolve").to_string()
}

/// PostgreSQL 18.7 prints each first spelling for the second.
#[test]
fn a_literal_cast_to_a_domain_loses_the_cast_to_its_underlying_type() {
    for (stored, written) in [
        ("('write'::text)::doc_tag", "'write'::doc_tag"),
        ("('write'::character varying)::code", "'write'::code"),
        ("('write'::bpchar)::padded", "'write'::padded"),
        ("('write'::text)::nested", "'write'::nested"),
        ("(('write'::text)::doc_tag)::nested", "('write'::doc_tag)::nested"),
        ("('ok'::mood)::feeling", "'ok'::feeling"),
        ("('write'::text)::doc_tag IS NULL", "'write'::doc_tag IS NULL"),
    ] {
        assert_eq!(bare_over_domains(stored), parse(written).to_string(), "{stored}");
        assert_eq!(bare_over_domains(written), parse(written).to_string(), "{written}");
    }
}

/// PostgreSQL 18.7 stores each as it is, and a literal cast to the outer type
/// alone as another expression.
#[test]
fn a_cast_postgresql_adds_to_no_literal_stays() {
    for kept in [
        "('write'::character varying)::doc_tag",
        "('write'::character varying(3))::code",
        "('write'::text)::code",
        "('ok'::text)::mood",
        "('ok'::text)::feeling",
        "('write'::text)::doc_tag[]",
        "(i::text)::doc_tag",
    ] {
        assert_eq!(bare_over_domains(kept), parse(kept).to_string(), "{kept}");
    }
}

#[test]
fn a_default_loses_the_cast_to_its_destination_type() {
    for (stored, destination, written) in [
        ("''::text", "text", "''"),
        ("'x'::character varying", "varchar(10)", "'x'"),
        ("(0.5)::double precision", "double precision", "0.5"),
        ("'writer'::varchar(3)", "varchar(10)", "'writer'::character varying(3)"),
        ("'x'::text", "varchar(10)", "'x'::text"),
        ("5::text", "text", "5::text"),
    ] {
        assert_eq!(bare(stored, Some(destination)), parse(written).to_string(), "{stored}");
    }
}

/// Each stored spelling is the one PostgreSQL 18 prints for the written one,
/// whose output column PostgreSQL names as the alias does.
#[test]
fn an_alias_naming_the_column_as_postgresql_does_is_dropped() {
    for (stored, written) in [
        ("EXISTS (SELECT f(t) AS f)", "EXISTS (SELECT f(t))"),
        ("EXISTS (SELECT public.f(t) AS f)", "EXISTS (SELECT public.f(t))"),
        ("EXISTS (SELECT \"F\"(t) AS \"F\")", "EXISTS (SELECT \"F\"(t))"),
        ("EXISTS (SELECT F(t) AS f)", "EXISTS (SELECT f(t))"),
        (
            "EXISTS (SELECT avg(i) OVER (ORDER BY i) AS avg)",
            "EXISTS (SELECT avg(i) OVER (ORDER BY i))",
        ),
        ("EXISTS (SELECT t AS t)", "EXISTS (SELECT t)"),
        ("EXISTS (SELECT docs.t AS t)", "EXISTS (SELECT docs.t)"),
        ("EXISTS (SELECT (i)::bigint AS i)", "EXISTS (SELECT (i)::bigint)"),
        ("EXISTS (SELECT 'a'::text AS text)", "EXISTS (SELECT 'a'::text)"),
        (
            "EXISTS (SELECT 'y'::character varying(3) AS \"varchar\")",
            "EXISTS (SELECT 'y'::character varying(3))",
        ),
        (
            "EXISTS (SELECT (1.5)::double precision AS float8)",
            "EXISTS (SELECT (1.5)::double precision)",
        ),
        (
            "EXISTS (SELECT ('x'::character varying(3))::text AS text)",
            "EXISTS (SELECT ('x'::character varying(3))::text)",
        ),
        ("EXISTS (SELECT '2020-01-01'::date AS date)", "EXISTS (SELECT '2020-01-01'::date)"),
        ("EXISTS (SELECT DATE '2020-01-01' AS date)", "EXISTS (SELECT DATE '2020-01-01')"),
        ("EXISTS (SELECT '1 day'::interval AS \"interval\")", "EXISTS (SELECT '1 day'::interval)"),
        ("EXISTS (SELECT 'x'::mood AS mood)", "EXISTS (SELECT 'x'::mood)"),
    ] {
        assert_bare(stored, written);
        assert_bare(written, written);
    }
}

/// Each stored spelling is the one PostgreSQL 18 prints for the written one,
/// whose keyword or subquery names the column as the alias does.
#[test]
fn an_alias_naming_a_construct_s_column_as_postgresql_does_is_dropped() {
    for (stored, written) in [
        (
            "EXISTS (SELECT CASE WHEN (i > 0) THEN 1 ELSE NULL::integer END AS \"case\")",
            "EXISTS (SELECT CASE WHEN (i > 0) THEN 1 ELSE NULL::integer END)",
        ),
        (
            "EXISTS (SELECT CASE WHEN (i > 0) THEN 1 END AS \"case\")",
            "EXISTS (SELECT CASE WHEN (i > 0) THEN 1 END)",
        ),
        (
            "EXISTS (SELECT CASE WHEN (i > 0) THEN 1 ELSE i END AS i)",
            "EXISTS (SELECT CASE WHEN (i > 0) THEN 1 ELSE i END)",
        ),
        ("EXISTS (SELECT COALESCE(i, 0) AS \"coalesce\")", "EXISTS (SELECT coalesce(i, 0))"),
        ("EXISTS (SELECT NULLIF(i, 0) AS \"nullif\")", "EXISTS (SELECT nullif(i, 0))"),
        ("EXISTS (SELECT ARRAY[1] AS \"array\")", "EXISTS (SELECT ARRAY[1])"),
        ("EXISTS (SELECT ARRAY( SELECT 1) AS \"array\")", "EXISTS (SELECT array(SELECT 1))"),
        (
            "EXISTS (SELECT (EXISTS ( SELECT 1)) AS \"exists\")",
            "EXISTS (SELECT (EXISTS (SELECT 1)))",
        ),
        ("EXISTS (SELECT (t, i) AS \"row\")", "EXISTS (SELECT (t, i))"),
        (
            "EXISTS (SELECT ( SELECT max(i) AS max FROM ledger) AS max)",
            "EXISTS (SELECT (SELECT max(i) FROM ledger))",
        ),
        (
            "EXISTS (SELECT ( SELECT 1 AS y UNION SELECT 2) AS y)",
            "EXISTS (SELECT (SELECT 1 AS y UNION SELECT 2))",
        ),
        ("EXISTS (SELECT ( SELECT 1) AS \"?column?\")", "EXISTS (SELECT (SELECT 1))"),
        ("EXISTS (SELECT a[1] AS a)", "EXISTS (SELECT a[1])"),
        ("EXISTS (SELECT (j).f AS f)", "EXISTS (SELECT (j).f)"),
        ("EXISTS (SELECT (t COLLATE \"C\") AS t)", "EXISTS (SELECT (t COLLATE \"C\"))"),
        ("EXISTS (SELECT CURRENT_USER AS \"current_user\")", "EXISTS (SELECT current_user)"),
        ("EXISTS (SELECT USER AS \"user\")", "EXISTS (SELECT user)"),
        (
            "EXISTS (SELECT CURRENT_TIMESTAMP(2) AS \"current_timestamp\")",
            "EXISTS (SELECT current_timestamp(2))",
        ),
        (
            "EXISTS (SELECT EXTRACT(year FROM CURRENT_DATE) AS \"extract\")",
            "EXISTS (SELECT EXTRACT(year FROM current_date))",
        ),
        (
            "EXISTS (SELECT SUBSTRING(t FROM 1 FOR 2) AS \"substring\")",
            "EXISTS (SELECT SUBSTRING(t FROM 1 FOR 2))",
        ),
        ("EXISTS (SELECT TRIM(BOTH FROM t) AS btrim)", "EXISTS (SELECT TRIM(BOTH FROM t))"),
        ("EXISTS (SELECT TRIM(t) AS btrim)", "EXISTS (SELECT TRIM(t))"),
        ("EXISTS (SELECT TRIM(LEADING FROM t) AS ltrim)", "EXISTS (SELECT TRIM(LEADING FROM t))"),
        (
            "EXISTS (SELECT TRIM(TRAILING 'x'::text FROM t) AS rtrim)",
            "EXISTS (SELECT TRIM(TRAILING 'x'::text FROM t))",
        ),
        (
            "EXISTS (SELECT POSITION(('a'::text) IN (t)) AS \"position\")",
            "EXISTS (SELECT POSITION(('a'::text) IN (t)))",
        ),
        (
            "EXISTS (SELECT OVERLAY(t PLACING 'x'::text FROM 1) AS \"overlay\")",
            "EXISTS (SELECT OVERLAY(t PLACING 'x'::text FROM 1))",
        ),
        ("EXISTS (SELECT ceil(1.5) AS ceil)", "EXISTS (SELECT ceil(1.5))"),
        ("EXISTS (SELECT floor(1.5) AS floor)", "EXISTS (SELECT floor(1.5))"),
        (
            "EXISTS (SELECT (now() AT TIME ZONE 'UTC'::text) AS timezone)",
            "EXISTS (SELECT (now() AT TIME ZONE 'UTC'::text))",
        ),
        (
            "EXISTS (SELECT ((now(), now()) OVERLAPS (now(), now())) AS \"overlaps\")",
            "EXISTS (SELECT ((now(), now()) OVERLAPS (now(), now())))",
        ),
        ("EXISTS (SELECT ( VALUES (1)) AS column1)", "EXISTS (SELECT (VALUES (1)))"),
        (
            "EXISTS (SELECT ( VALUES (1) UNION SELECT 2) AS column1)",
            "EXISTS (SELECT (VALUES (1) UNION SELECT 2))",
        ),
        (
            "EXISTS (SELECT ( VALUES (1), (2) LIMIT 1) AS column1)",
            "EXISTS (SELECT (VALUES (1), (2) LIMIT 1))",
        ),
        ("EXISTS (SELECT (1 + 1) AS \"?column?\")", "EXISTS (SELECT (1 + 1))"),
        ("EXISTS (SELECT i IS NULL AS \"?column?\")", "EXISTS (SELECT i IS NULL)"),
    ] {
        assert_bare(stored, written);
        assert_bare(written, written);
    }
}

/// PostgreSQL names each of these columns otherwise than its alias does.
#[test]
fn an_alias_renaming_the_column_is_kept() {
    for kept in [
        "EXISTS (SELECT 1 AS int4)",
        "EXISTS (SELECT true AS bool)",
        "EXISTS (SELECT f(t) AS g)",
        "EXISTS (SELECT t AS \"T\")",
        "EXISTS (SELECT (- i) AS neg)",
        "EXISTS (SELECT 'x'::text AS \"X\")",
        "EXISTS (SELECT (i)::bigint AS int8)",
        "EXISTS (SELECT CASE WHEN (i > 0) THEN 1 ELSE i END AS \"case\")",
        "EXISTS (SELECT CASE WHEN (i > 0) THEN 1 ELSE 'a'::text END AS \"text\")",
        "EXISTS (SELECT CASE WHEN true THEN true ELSE ('a'::text IS NFC NORMALIZED) END AS \"case\")",
        "EXISTS (SELECT NOT EXISTS (SELECT 1) AS \"exists\")",
        "EXISTS (SELECT ( VALUES (1)) AS \"values\")",
        "EXISTS (SELECT ( SELECT 1 AS y UNION SELECT 2) AS \"?column?\")",
        "EXISTS (SELECT ( SELECT * FROM ledger) AS i)",
        "EXISTS (SELECT '{1}'::integer[] AS _int4)",
    ] {
        assert_bare(kept, kept);
    }
}

/// The alias is read against the column as written back, so a number spelled
/// as its own type keeps the name the cast gave it.
#[test]
fn an_alias_is_read_against_the_rewritten_column() {
    let stored = "EXISTS (SELECT '3000000000'::bigint AS int8)";
    let written =
        bare_literals(parse(stored), None, &mut Flat(charms())).expect("nothing resolves");
    assert_eq!(written.to_string(), parse("EXISTS (SELECT 3000000000 AS int8)").to_string());
}

/// Each stored spelling is the one PostgreSQL 18 prints for the written one,
/// with every column qualified inside a subquery.
#[test]
fn a_qualifier_the_bare_name_resolves_through_is_dropped() {
    for (stored, written) in [
        ("docs.owner = 'eng'::text", "owner = 'eng'"),
        (
            "EXISTS (SELECT 1 FROM charms WHERE charms.luck > (0.5)::double precision)",
            "EXISTS (SELECT 1 FROM charms WHERE luck > 0.5)",
        ),
        (
            "EXISTS (SELECT 1 FROM members WHERE members.team = docs.owner)",
            "EXISTS (SELECT 1 FROM members WHERE team = owner)",
        ),
        (
            "EXISTS (SELECT 1 FROM members WHERE EXISTS (SELECT 1 FROM charms WHERE members.rank > 0))",
            "EXISTS (SELECT 1 FROM members WHERE EXISTS (SELECT 1 FROM charms WHERE rank > 0))",
        ),
        ("owner IN (SELECT charms.team FROM charms)", "owner IN (SELECT team FROM charms)"),
        (
            "EXISTS (SELECT 1 FROM charms WHERE docs.luck > charms.luck)",
            "EXISTS (SELECT 1 FROM charms WHERE docs.luck > luck)",
        ),
        (
            "EXISTS (SELECT 1 FROM members WHERE EXISTS (SELECT 1 FROM charms WHERE members.team = charms.team))",
            "EXISTS (SELECT 1 FROM members WHERE EXISTS (SELECT 1 FROM charms WHERE members.team = team))",
        ),
        ("EXISTS (SELECT charms.\"luck\" FROM charms)", "EXISTS (SELECT \"luck\" FROM charms)"),
    ] {
        assert_bare_scoped(stored, written);
        assert_bare_scoped(written, written);
    }
}

/// A select the context does not enter, a name it fails to resolve and a
/// bare name the grammar reads as a call each keep the qualifier.
#[test]
fn a_qualifier_the_bare_name_may_not_resolve_through_is_kept() {
    for kept in [
        "EXISTS (SELECT 1 FROM ledger WHERE ledger.owner = 'eng')",
        "EXISTS (SELECT 1 FROM ledger WHERE EXISTS (SELECT 1 FROM charms WHERE charms.luck > 0.5))",
        "EXISTS (SELECT 1 FROM charms WHERE charms.broken IS NULL)",
        "EXISTS (SELECT 1 FROM charms WHERE charms.rank IS NULL)",
        "EXISTS (SELECT 1 FROM charms WHERE public.charms.luck > 0.5)",
        "EXISTS (SELECT 1 FROM members WHERE (members).team IS NULL)",
    ] {
        assert_bare_scoped(kept, kept);
    }
}

/// Each stored spelling is the one PostgreSQL 18.7 prints for the written one,
/// but for the schema it qualifies a table of the expression's name with.
#[test]
fn a_select_reads_the_common_table_expressions_visible_to_it() {
    for (stored, written) in [
        (
            "luck IN (WITH a AS (SELECT 1 AS x) SELECT a.x FROM a WHERE (a.x > 0))",
            "luck IN (WITH a AS (SELECT 1 AS x) SELECT x FROM a WHERE (x > 0))",
        ),
        (
            "EXISTS (WITH a AS (SELECT members.team AS t FROM members WHERE (members.team = 'k'::text)) SELECT 1 FROM a WHERE (a.t = 'z'::text))",
            "EXISTS (WITH a AS (SELECT team AS t FROM members WHERE (team = 'k')) SELECT 1 FROM a WHERE (t = 'z'))",
        ),
        (
            "luck IN (WITH a AS (SELECT 1 AS n), b AS (SELECT a.n AS m FROM a WHERE (a.n > 0)) SELECT b.m FROM b WHERE (b.m > 0))",
            "luck IN (WITH a AS (SELECT 1 AS n), b AS (SELECT n AS m FROM a WHERE (n > 0)) SELECT m FROM b WHERE (m > 0))",
        ),
        (
            "luck IN (WITH RECURSIVE a AS (SELECT 1 AS n UNION ALL SELECT (a_1.n + 1) FROM a a_1 WHERE (a_1.n < 5)) SELECT a.n FROM a WHERE (a.n > 2))",
            "luck IN (WITH RECURSIVE a AS (SELECT 1 AS n UNION ALL SELECT (n + 1) FROM a WHERE (n < 5)) SELECT n FROM a WHERE (n > 2))",
        ),
        (
            "EXISTS (WITH a AS (SELECT 1 AS n) SELECT 1 FROM a UNION SELECT 1 FROM a WHERE (a.n > 0))",
            "EXISTS (WITH a AS (SELECT 1 AS n) SELECT 1 FROM a UNION SELECT 1 FROM a WHERE (n > 0))",
        ),
        (
            "EXISTS (WITH a AS (SELECT 1 AS n) SELECT 1 FROM members WHERE (members.rank IN (SELECT a.n FROM a)))",
            "EXISTS (WITH a AS (SELECT 1 AS n) SELECT 1 FROM members WHERE (rank IN (SELECT n FROM a)))",
        ),
    ] {
        assert_bare_scoped(stored, written);
        assert_bare_scoped(written, written);
    }
}

/// An expression hides the table of its name after its own query, and an
/// outer expression of its name until its query ends.
#[test]
fn a_common_table_expression_hides_its_name_only_where_it_is_visible() {
    for (stored, written) in [
        (
            "EXISTS (WITH members AS (SELECT members_1.rank AS level FROM members members_1 WHERE (members_1.team = 'k'::text)) SELECT 1 FROM members WHERE (members.level > 0))",
            "EXISTS (WITH members AS (SELECT rank AS level FROM members WHERE (team = 'k')) SELECT 1 FROM members WHERE (level > 0))",
        ),
        (
            "EXISTS (WITH b AS (SELECT members_1.team AS t FROM members members_1), members AS (SELECT 1 AS n) SELECT 1 FROM b WHERE ((b.t = 'q'::text) AND EXISTS (SELECT 1 FROM members WHERE (members.n = 1))))",
            "EXISTS (WITH b AS (SELECT team AS t FROM members), members AS (SELECT 1 AS n) SELECT 1 FROM b WHERE ((t = 'q') AND EXISTS (SELECT 1 FROM members WHERE (n = 1))))",
        ),
        (
            "EXISTS (WITH a AS (SELECT 1 AS n) SELECT 1 FROM a WHERE EXISTS (WITH a AS (SELECT a_2.n AS m FROM a a_2) SELECT 1 FROM a z WHERE (z.m > 0)) AND EXISTS (SELECT 1 FROM a a_1 WHERE (a_1.n > 0)))",
            "EXISTS (WITH a AS (SELECT 1 AS n) SELECT 1 FROM a WHERE EXISTS (WITH a AS (SELECT n AS m FROM a) SELECT 1 FROM a AS z WHERE (m > 0)) AND EXISTS (SELECT 1 FROM a WHERE (n > 0)))",
        ),
        (
            "EXISTS (WITH members AS (SELECT 1 AS n) SELECT 1 FROM members WHERE (members.n > 0)) AND EXISTS (SELECT 1 FROM members WHERE (members.rank > 0))",
            "EXISTS (WITH members AS (SELECT 1 AS n) SELECT 1 FROM members WHERE (n > 0)) AND EXISTS (SELECT 1 FROM members WHERE (rank > 0))",
        ),
    ] {
        assert_bare_scoped(stored, written);
        assert_bare_scoped(written, written);
    }
}

/// A `WITH` inside a select the context does not enter stays unread, and an
/// expression the context cannot read hides the table of its name.
#[test]
fn a_common_table_expression_the_context_cannot_read_keeps_the_qualifiers() {
    for kept in [
        "EXISTS (SELECT 1 FROM ledger WHERE EXISTS (WITH a AS (SELECT 1 AS x) SELECT a.x FROM a))",
        "EXISTS (WITH members AS (SELECT 1 AS rank FROM ledger) SELECT 1 FROM members WHERE members.rank > 0)",
        "EXISTS (WITH a AS (SELECT ledger.x FROM ledger), b AS (SELECT a.x FROM a) SELECT b.x FROM b)",
    ] {
        assert_bare_scoped(kept, kept);
    }
}

#[test]
fn a_failing_common_table_expression_fails_the_rewrite_and_drops_every_declaration() {
    for failing in [
        "EXISTS (WITH a AS (SELECT 1 AS n), b AS (SELECT n FROM a WHERE broken = 'x'::text) SELECT 1 FROM b)",
        "EXISTS (WITH a AS (SELECT 1 AS n), b AS (SELECT broken AS m FROM a) SELECT 1 FROM b)",
        "EXISTS (WITH RECURSIVE a AS (SELECT 1 AS n), b AS (SELECT n FROM broken) SELECT 1 FROM b)",
        "EXISTS (WITH RECURSIVE a AS (SELECT 1 AS n UNION ALL SELECT n FROM broken) SELECT 1 FROM a)",
        "EXISTS (WITH a AS (SELECT 1 AS n) SELECT 1 FROM a WHERE EXISTS (WITH b AS (SELECT 1 AS m) SELECT 1 FROM broken))",
    ] {
        assert_eq!(
            bare_scoped(failing),
            Err(ParserError::ParserError("broken".to_string())),
            "{failing}"
        );
    }
}

/// `Scoped::docs` with `docs` also a table a subquery reads.
fn docs_twice() -> Scoped {
    let mut context = Scoped::docs();
    let columns = context.row.columns.clone();
    context.tables.push(("docs", columns));
    context
}

fn assert_ranges(stored: &str, written: &str) {
    let mut context = docs_twice();
    let rewritten = bare_literals(parse(stored), None, &mut context).expect("the columns resolve");
    assert_eq!(rewritten.to_string(), parse(written).to_string(), "{stored}");
}

/// Each stored spelling is the one PostgreSQL 18 prints for the written one,
/// naming the table a subquery repeats `docs_1`.
#[test]
fn a_range_name_invented_for_a_repeated_table_is_dropped() {
    for (stored, written) in [
        (
            "EXISTS (SELECT 1 FROM docs docs_1 WHERE docs_1.owner = 'eng'::text)",
            "EXISTS (SELECT 1 FROM docs WHERE owner = 'eng')",
        ),
        (
            "owner IN (SELECT docs_1.owner FROM docs docs_1 ORDER BY docs_1.luck)",
            "owner IN (SELECT owner FROM docs ORDER BY docs.luck)",
        ),
        ("EXISTS (SELECT docs_1.* FROM docs docs_1)", "EXISTS (SELECT docs.* FROM docs)"),
        (
            "EXISTS (SELECT 1 FROM charms WHERE EXISTS (SELECT 1 FROM docs docs_1 WHERE docs_1.luck = charms.luck))",
            "EXISTS (SELECT 1 FROM charms WHERE EXISTS (SELECT 1 FROM docs WHERE luck = charms.luck))",
        ),
        (
            "EXISTS (SELECT 1 FROM ledger ledger_1 WHERE ledger_1.owner = 'eng')",
            "EXISTS (SELECT 1 FROM ledger WHERE ledger.owner = 'eng')",
        ),
        (
            "EXISTS (SELECT 1 FROM docs docs_1 WHERE docs_1.owner = 'a' UNION SELECT 1 FROM docs docs_2 WHERE docs_2.owner = 'b')",
            "EXISTS (SELECT 1 FROM docs WHERE owner = 'a' UNION SELECT 1 FROM docs WHERE owner = 'b')",
        ),
        (
            "EXISTS (( SELECT 1 FROM docs docs_1 WHERE (docs_1.owner = 'a'::text) LIMIT 1) UNION SELECT 1 FROM docs docs_1 WHERE (docs_1.owner = 'b'::text))",
            "EXISTS ((SELECT 1 FROM docs WHERE (owner = 'a') LIMIT 1) UNION SELECT 1 FROM docs WHERE (owner = 'b'))",
        ),
        (
            "EXISTS (SELECT 1 FROM docs docs_1 WHERE (docs_1.owner = 'x'::text) AND EXISTS (SELECT 1 FROM public.charms WHERE (public.charms.* IS NOT NULL)))",
            "EXISTS (SELECT 1 FROM docs WHERE (owner = 'x') AND EXISTS (SELECT 1 FROM public.charms WHERE (public.charms.* IS NOT NULL)))",
        ),
        (
            "NOT EXISTS (SELECT 1 FROM (docs docs_1 JOIN charms ON ((charms.luck = docs_1.luck))) WHERE (docs_1.owner = 'eng'::text))",
            "NOT EXISTS (SELECT 1 FROM (docs JOIN charms ON ((charms.luck = docs.luck))) WHERE (docs.owner = 'eng'::text))",
        ),
        (
            "EXISTS (SELECT 1 FROM ((docs docs_1 JOIN charms ON ((charms.luck = docs_1.luck))) JOIN charms c2 ON ((c2.team = docs_1.owner))))",
            "EXISTS (SELECT 1 FROM ((docs JOIN charms ON ((charms.luck = docs.luck))) JOIN charms AS c2 ON ((c2.team = docs.owner))))",
        ),
        (
            "EXISTS (SELECT 1 FROM docs docs_1 WHERE (docs_1.* IS NOT NULL))",
            "EXISTS (SELECT 1 FROM docs WHERE (docs.* IS NOT NULL))",
        ),
        (
            "EXISTS (SELECT 1 FROM docs docs_1 WHERE ((docs_1.luck)::double precision IN ( SELECT charms.luck FROM charms)))",
            "EXISTS (SELECT 1 FROM docs WHERE ((luck)::double precision IN (SELECT luck FROM charms)))",
        ),
    ] {
        assert_ranges(stored, written);
        assert_ranges(written, written);
    }
}

/// A range name stays where dropping it would let a reference to the outer
/// `docs` reach the inner one, where two ranges would expose one name, and
/// where it names the columns or was not invented for the table.
#[test]
fn a_range_name_the_bare_table_name_would_rebind_is_kept() {
    for (stored, written) in [
        (
            "EXISTS (SELECT 1 FROM docs docs_1 WHERE docs_1.owner = docs.owner)",
            "EXISTS (SELECT 1 FROM docs AS docs_1 WHERE owner = docs.owner)",
        ),
        (
            "EXISTS (SELECT 1 FROM docs docs_1 WHERE EXISTS (SELECT 1 FROM charms WHERE charms.luck = docs.luck))",
            "EXISTS (SELECT 1 FROM docs AS docs_1 WHERE EXISTS (SELECT 1 FROM charms WHERE luck = docs.luck))",
        ),
        (
            "EXISTS (SELECT 1 FROM docs docs_1 WHERE f(docs) AND docs_1.owner = 'x')",
            "EXISTS (SELECT 1 FROM docs AS docs_1 WHERE f(docs) AND owner = 'x')",
        ),
        (
            "EXISTS (SELECT 1 FROM docs docs_1 WHERE (docs_1.owner = 'a'::text) UNION SELECT 1 FROM docs docs_1 WHERE (docs_1.owner = docs.owner))",
            "EXISTS (SELECT 1 FROM docs WHERE (owner = 'a') UNION SELECT 1 FROM docs AS docs_1 WHERE (owner = docs.owner))",
        ),
        (
            "EXISTS (SELECT 1 FROM docs docs_1, docs docs_2 WHERE docs_1.owner = docs_2.owner)",
            "EXISTS (SELECT 1 FROM docs AS docs_1, docs AS docs_2 WHERE docs_1.owner = docs_2.owner)",
        ),
        (
            "EXISTS (SELECT 1 FROM (docs docs_1 JOIN charms ON ((charms.luck = docs_1.luck))) WHERE (docs_1.owner = docs.owner))",
            "EXISTS (SELECT 1 FROM (docs AS docs_1 JOIN charms ON ((charms.luck = docs_1.luck))) WHERE (docs_1.owner = docs.owner))",
        ),
        (
            "EXISTS (SELECT 1 FROM (docs docs_1 JOIN docs docs_2 ON ((docs_2.luck = docs_1.luck))))",
            "EXISTS (SELECT 1 FROM (docs AS docs_1 JOIN docs AS docs_2 ON ((docs_2.luck = docs_1.luck))))",
        ),
        (
            "EXISTS (SELECT 1 FROM docs docs_1 WHERE EXISTS (SELECT 1 FROM ledger docs_1 WHERE docs_1.owner = 'x'))",
            "EXISTS (SELECT 1 FROM docs AS docs_1 WHERE EXISTS (SELECT 1 FROM ledger AS docs_1 WHERE docs_1.owner = 'x'))",
        ),
        ("EXISTS (SELECT docs_1 FROM docs docs_1)", "EXISTS (SELECT docs_1 FROM docs AS docs_1)"),
        (
            "EXISTS (SELECT 1 FROM docs docs_1(o, l) WHERE docs_1.o = 'x')",
            "EXISTS (SELECT 1 FROM docs AS docs_1(o, l) WHERE docs_1.o = 'x')",
        ),
        (
            "EXISTS (SELECT 1 FROM docs earlier WHERE earlier.owner = 'x')",
            "EXISTS (SELECT 1 FROM docs AS earlier WHERE owner = 'x')",
        ),
        (
            "EXISTS (SELECT 1 FROM docs docs_x WHERE docs_x.owner = 'x')",
            "EXISTS (SELECT 1 FROM docs AS docs_x WHERE owner = 'x')",
        ),
    ] {
        assert_ranges(stored, written);
        assert_ranges(written, written);
    }
}

/// Bare, `user` is PostgreSQL's `CURRENT_USER`, and `value` is the column.
#[test]
fn a_qualifier_is_kept_where_the_bare_name_reads_as_a_call() {
    let mut context = Scoped::docs();
    context.tables.push((
        "prefs",
        ["user", "value"]
            .into_iter()
            .map(|name| (name.to_string(), column(Type::Builtin(BuiltinType::Text), true)))
            .collect(),
    ));
    let written = bare_literals(
        parse("EXISTS (SELECT 1 FROM prefs WHERE prefs.user = prefs.value)"),
        None,
        &mut context,
    )
    .expect("the columns resolve");
    assert_eq!(
        written.to_string(),
        parse("EXISTS (SELECT 1 FROM prefs WHERE prefs.user = value)").to_string()
    );
}
