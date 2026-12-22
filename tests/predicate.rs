//! Predicate implication over resolved column names.

extern crate alloc;

use alloc::borrow::Cow;
use core::{cell::RefCell, convert::Infallible};

use sqlparser::{
    ast::{DataType, Expr, Function, Ident, ObjectName, Query, Select},
    dialect::{PostgreSqlDialect, SnowflakeDialect},
    parser::Parser,
};
use sqlparser_expr_eval::{
    Context, Evaluation, Resolved, Type,
    predicate::{
        Columns, Condition, KEPT, Matching, ParameterValues, Quantifier, StoredRelation, Term,
        clause_implies, erroring_setting, every_row_of, exclusion, is_row_call, keeps_existence,
        membership, pattern_match, quantified_pattern_match, query_members, renamed, unlisted,
        witnessed,
    },
    sql_values::postgres::BuiltinType,
};

#[derive(Default)]
struct Names {
    parameters: Vec<ParameterValues>,
    strict: bool,
    contained: Vec<(Expr, Expr)>,
    settled: Option<Expr>,
    drawn: bool,
    constrained: Option<Expr>,
    beside: RefCell<Vec<Expr>>,
    inlined: Option<(&'static str, Expr)>,
}

/// The stored tables a condition's subquery may read, `memberships` and
/// `grants`, under the schema `public`.
fn stored(name: &ObjectName) -> Option<StoredRelation> {
    let columns: &[&str] = match name.to_string().as_str() {
        "memberships" | "public.memberships" => &["user_id", "organization_id"],
        "grants" | "public.grants" => &["id", "user_id"],
        _ => return None,
    };
    let table = name.0.last()?.as_ident()?.value.clone();
    Some(StoredRelation {
        name: ObjectName::from(vec![Ident::new("public"), Ident::new(table)]),
        columns: columns.iter().map(|column| (*column).to_owned()).collect(),
    })
}

impl Columns for Names {
    type Tested = String;
    type Error = &'static str;

    fn is_set_within(&self, narrower: &Expr, wider: &Expr) -> Result<bool, Self::Error> {
        if let Expr::Function(function) = narrower
            && function.name.to_string() == "error"
        {
            return Err("unresolved set");
        }
        Ok(narrower == wider
            || self.contained.iter().any(|(source, target)| source == narrower && target == wider))
    }

    fn tested(&self, column: &Expr) -> Option<String> {
        match column {
            Expr::Identifier(name) if name.value != "unresolved" => Some(name.value.clone()),
            Expr::CompoundIdentifier(names) => names.last().map(|name| name.value.clone()),
            _ => None,
        }
    }

    fn tests(&self, column: &Expr, tested: &String) -> bool {
        self.tested(column).as_ref() == Some(tested)
    }

    fn rename(&self, column: Cow<'_, str>) -> Option<String> {
        (column != "unresolved").then(|| column.into_owned())
    }

    fn relation(&self, name: &ObjectName) -> Option<StoredRelation> {
        stored(name)
    }

    fn inlined(&self, call: &Function) -> Option<Expr> {
        let (name, value) = self.inlined.as_ref()?;
        (call.name.to_string() == *name).then(|| value.clone())
    }

    fn settles(&self, clause: &Expr) -> Result<bool, Self::Error> {
        Ok(self.settled.as_ref() == Some(clause))
    }

    fn is_enum(&self, data_type: &DataType) -> bool {
        matches!(data_type, DataType::Custom(name, _) if name.to_string() == "kind")
    }

    fn constrained(
        &self,
        condition: &Expr,
        beside: impl FnOnce() -> Vec<Expr>,
    ) -> Result<bool, Self::Error> {
        if self.constrained.as_ref() != Some(condition) {
            return Ok(false);
        }
        *self.beside.borrow_mut() = beside();
        Ok(true)
    }

    fn draws_implied(
        &self,
        _clause: &Expr,
        _condition: &Condition<'_, String>,
        _context: &[&Expr],
    ) -> Result<bool, Self::Error> {
        Ok(self.drawn)
    }

    fn parameter_values(&self, ordinal: usize) -> Option<&ParameterValues> {
        self.parameters.get(ordinal)
    }

    fn returns_null_on_null_argument(&self, _call: &Function, _index: usize) -> bool {
        self.strict
    }
}

fn expression(source: &str) -> Expr {
    Parser::new(&PostgreSqlDialect {}).try_with_sql(source).unwrap().parse_expr().unwrap()
}

fn query(source: &str) -> Query {
    *Parser::new(&PostgreSqlDialect {}).try_with_sql(source).unwrap().parse_query().unwrap()
}

/// Whether `clause` implies `condition` for [`Names::default`], with no
/// context.
fn implies(condition: &str, clause: &str) -> Result<bool, &'static str> {
    implies_for(&Names::default(), condition, clause)
}

fn implies_for(names: &Names, condition: &str, clause: &str) -> Result<bool, &'static str> {
    let condition = expression(condition);
    clause_implies(names, &expression(clause), &Condition::new(names, &condition), &[])
}

/// The parts of the pattern match `source` reads as, rendered.
fn pattern_parts(source: &str) -> Option<(String, Matching, bool, String, Option<String>)> {
    let expression = expression(source);
    pattern_match(&expression).map(|reading| {
        (
            reading.subject.to_string(),
            reading.matching,
            reading.negated,
            reading.pattern.to_string(),
            reading.escape.map(ToString::to_string),
        )
    })
}

#[test]
fn printed_pattern_matches_read_as_their_written_forms() {
    for (printed, written) in [
        ("x ~~ 'a%'::text", "x LIKE 'a%'::text"),
        ("x ~~* 'a%'", "x ILIKE 'a%'"),
        ("x !~~ 'a%'", "x NOT LIKE 'a%'"),
        ("x !~~* 'a%'", "x NOT ILIKE 'a%'"),
        ("x ~~ like_escape('a#%'::text, '#'::text)", "x LIKE 'a#%'::text ESCAPE '#'::text"),
        ("x !~~* pg_catalog.like_escape('a#%', '#')", "x NOT ILIKE 'a#%' ESCAPE '#'"),
        ("x ~ similar_to_escape('a%'::text)", "x SIMILAR TO 'a%'::text"),
        ("x ~ (similar_to_escape('a#%', '#'))", "x SIMILAR TO 'a#%' ESCAPE '#'"),
        ("x !~ similar_to_escape('a%')", "x NOT SIMILAR TO 'a%'"),
    ] {
        assert!(pattern_parts(printed).is_some(), "{printed}");
        assert_eq!(pattern_parts(printed), pattern_parts(written), "{printed}");
    }
    assert_eq!(
        pattern_parts("x ~~ app.like_escape('a#%', '#')"),
        Some((
            String::from("x"),
            Matching::Like,
            false,
            String::from("app.like_escape('a#%', '#')"),
            None
        )),
    );
    for unread in [
        "x ~ 'a.*'",
        "x ~* similar_to_escape('a%')",
        "x ~ app.similar_to_escape('a%')",
        "x ~ similar_to_escape(DISTINCT 'a%')",
        "x ~ similar_to_escape(pattern => 'a%')",
        "x ~ similar_to_escape('a%', '#', '!')",
        "x IS NULL",
    ] {
        assert_eq!(pattern_parts(unread), None, "{unread}");
    }
}

type QuantifiedParts = (String, Matching, bool, Quantifier, String, Option<Vec<String>>);

/// The parts of the quantified pattern match `source` reads as, rendered.
fn quantified_parts(source: &str) -> Option<QuantifiedParts> {
    let expression = expression(source);
    quantified_pattern_match(&expression).map(|reading| {
        (
            reading.subject.to_string(),
            reading.matching,
            reading.negated,
            reading.quantifier,
            reading.array.to_string(),
            reading.elements().map(|elements| elements.iter().map(ToString::to_string).collect()),
        )
    })
}

/// Each printed form is how PostgreSQL 18.7 prints the written one in a
/// check constraint.
#[test]
fn quantified_pattern_matches_read_their_arrays() {
    for (printed, written) in [
        ("x ~~ ANY (ARRAY['a%'::text, 'b%'::text])", "x LIKE ANY (ARRAY['a%'::text, 'b%'::text])"),
        ("x !~~ ANY (ARRAY['a%'::text])", "x NOT LIKE ANY (ARRAY['a%'::text])"),
        ("x ~~* ANY (ARRAY['a%'::text])", "x ILIKE ANY (ARRAY['a%'::text])"),
        ("x !~~* ANY (ARRAY['a%'::text])", "x NOT ILIKE ANY (ARRAY['a%'::text])"),
        ("x ~~ ANY (arr)", "x LIKE ANY (arr)"),
        ("x ~~ SOME (ARRAY['a%'::text])", "x LIKE ANY (ARRAY['a%'::text])"),
    ] {
        assert!(quantified_parts(printed).is_some(), "{printed}");
        assert_eq!(quantified_parts(printed), quantified_parts(written), "{printed}");
    }
    let text = |parts: &[&str]| parts.iter().map(|part| (*part).to_owned()).collect::<Vec<_>>();
    assert_eq!(
        quantified_parts("x !~~* ALL (ARRAY['a%'::text])"),
        Some((
            String::from("x"),
            Matching::ILike,
            true,
            Quantifier::All,
            String::from("ARRAY['a%'::TEXT]"),
            Some(text(&["'a%'::TEXT"])),
        )),
    );
    assert_eq!(
        quantified_parts(
            "(v)::text ~~ ANY ((ARRAY['a%'::character varying, 'b%'::character varying])::text[])"
        ),
        Some((
            String::from("(v)::TEXT"),
            Matching::Like,
            false,
            Quantifier::Any,
            String::from("(ARRAY['a%'::CHARACTER VARYING, 'b%'::CHARACTER VARYING])::TEXT[]"),
            Some(text(&["'a%'::CHARACTER VARYING", "'b%'::CHARACTER VARYING"])),
        )),
    );
    assert_eq!(
        quantified_parts("x ~~ ANY ('{a%,b%}'::text[])"),
        Some((
            String::from("x"),
            Matching::Like,
            false,
            Quantifier::Any,
            String::from("'{a%,b%}'::TEXT[]"),
            None,
        )),
    );
    for unread in [
        "x LIKE ANY (SELECT 'a%')",
        "x ~~ ANY (SELECT 'a%')",
        "x LIKE ANY (ARRAY['a%']) ESCAPE '#'",
        "x LIKE ANY ('a%', 'b%')",
        "x LIKE ANY 'a%'",
        "x = ANY (ARRAY['a%'])",
        "x ~ ANY (ARRAY['a%'])",
        "x ~~ 'a%'",
        "x LIKE 'a%'",
    ] {
        assert_eq!(quantified_parts(unread), None, "{unread}");
    }
}

#[test]
fn printed_row_comparisons_read_row_constructors() {
    let Expr::Nested(comparison) = expression("(ROW(a, b) < ROW(1, 2))") else {
        panic!("PostgreSQL prints the row comparison parenthesized");
    };
    let Expr::BinaryOp { left, right, .. } = *comparison else {
        panic!("the printed row comparison is a binary operation");
    };
    assert!(is_row_call(&left));
    assert!(is_row_call(&right));
    assert!(is_row_call(&expression("(row(1))")));
    for call in [
        "(1, 2)",
        "row_to_json(t)",
        "\"row\"(1, 2)",
        "pg_catalog.row(1, 2)",
        "ROW(t.*)",
        "ROW()",
        "ROW(1) FILTER (WHERE true)",
    ] {
        assert!(!is_row_call(&expression(call)), "{call}");
    }
}

#[test]
fn printed_not_in_reads_as_its_written_form() {
    let parts = |source: &str| {
        let expression = expression(source);
        unlisted(&expression).map(|(operand, values)| {
            (operand.to_string(), values.iter().map(ToString::to_string).collect::<Vec<_>>())
        })
    };
    for (printed, written) in [
        ("x <> ALL (ARRAY[1, 2])", "x NOT IN (1, 2)"),
        (
            "(x)::text <> ALL ((ARRAY['a'::character varying, 'b'::character varying])::text[])",
            "(x)::text NOT IN ('a'::character varying, 'b'::character varying)",
        ),
    ] {
        assert!(parts(printed).is_some(), "{printed}");
        assert_eq!(parts(printed), parts(written), "{printed}");
    }
    for unread in ["x <> ALL (ARRAY[1.5]::int[])", "x = ALL (ARRAY[1])", "x IN (1, 2)"] {
        assert_eq!(parts(unread), None, "{unread}");
    }
}

#[test]
fn boolean_filters_require_every_branch() {
    for (condition, clause, expected) in [
        ("id = 1 OR id = 2", "id = 1", true),
        ("id = 1 OR id = 2", "id = 2", true),
        ("id = 1 OR id = 2", "id = 3", false),
        ("id = 1 OR id = 2", "id IN (1, 2)", true),
        ("id = 1 OR id = 2", "id IN (1, 3)", false),
        ("id = 1", "(id = 1 AND active) OR (id = 1 AND NOT active)", true),
        ("id = 1", "(id = 1 AND active) OR id = 2", false),
        ("id = 1 AND active", "(id = 1 AND active) AND body <> ''", true),
        ("id = 1 AND active", "id = 1", false),
        ("id = 1", "id = (SELECT 1 AS chosen)", true),
        ("id = (SELECT 1)", "id = 1", true),
    ] {
        let names = Names::default();
        let target = expression(condition);
        assert_eq!(
            clause_implies(&names, &expression(clause), &Condition::new(&names, &target), &[]),
            Ok(expected),
            "{condition} / {clause}"
        );
    }
}

#[test]
fn tuple_membership_uses_neighboring_equalities() {
    for (condition, clause, expected) in [
        (
            "(id, kind) IN (SELECT * FROM allowed())",
            "kind = 'note' AND (id, 'note') IN (SELECT * FROM allowed())",
            true,
        ),
        (
            "(id, 'note') IN (SELECT * FROM allowed())",
            "'note' = kind AND (id, kind) IN (SELECT * FROM allowed())",
            true,
        ),
        (
            "(id, kind) IN (SELECT * FROM allowed())",
            "kind = 'other' AND (id, 'note') IN (SELECT * FROM allowed())",
            false,
        ),
        (
            "(id, kind) IN (SELECT * FROM allowed())",
            "(id, 'note') IN (SELECT * FROM allowed())",
            false,
        ),
        ("(id, kind) IN (SELECT * FROM allowed())", "id IN (SELECT allowed())", false),
    ] {
        let names = Names::default();
        let target = expression(condition);
        assert_eq!(
            clause_implies(&names, &expression(clause), &Condition::new(&names, &target), &[]),
            Ok(expected),
            "{condition} / {clause}"
        );
    }
}

#[test]
fn a_neighboring_equality_fixes_the_value_its_casts_yield() {
    for (condition, clause, expected) in [
        (
            "(id, 'note') IN (SELECT * FROM allowed())",
            "(id, kind) IN (SELECT * FROM allowed()) AND kind = 'note'::varchar(3)",
            false,
        ),
        (
            "(id, 'note') IN (SELECT * FROM allowed())",
            "(id, kind) IN (SELECT * FROM allowed()) AND kind = VARCHAR(3) 'note'",
            false,
        ),
        (
            "(id, 'note'::varchar(3)) IN (SELECT * FROM allowed())",
            "(id, kind) IN (SELECT * FROM allowed()) AND kind = 'note'",
            false,
        ),
        (
            "(id, kind) IN (SELECT * FROM allowed())",
            "(id, 'note'::varchar(3)) IN (SELECT * FROM allowed()) AND kind = 'note'",
            false,
        ),
        (
            "(id, 'note') IN (SELECT * FROM allowed())",
            "(id, kind) IN (SELECT * FROM allowed()) AND kind = ('note')",
            true,
        ),
        (
            "(id, 'note') IN (SELECT * FROM allowed())",
            "(id, kind) IN (SELECT * FROM allowed()) AND kind = 'note'::text",
            true,
        ),
        (
            "(id, 'note'::text) IN (SELECT * FROM allowed())",
            "(id, kind) IN (SELECT * FROM allowed()) AND kind = 'note'",
            true,
        ),
        (
            "(id, 'note') IN (SELECT * FROM allowed())",
            "(id, kind) IN (SELECT * FROM allowed()) AND kind = 'note'::kind",
            true,
        ),
    ] {
        let names = Names::default();
        let target = expression(condition);
        assert_eq!(
            clause_implies(&names, &expression(clause), &Condition::new(&names, &target), &[]),
            Ok(expected),
            "{condition} / {clause}"
        );
    }
}

#[test]
fn membership_reads_equivalent_row_sources() {
    for source in [
        "id IN (SELECT allowed())",
        "id IN (SELECT * FROM allowed())",
        "id = ANY (ARRAY(SELECT allowed()))",
    ] {
        let source = expression(source);
        let (row, members) = membership(&source).unwrap();
        assert_eq!(row, &[expression("id")]);
        assert_eq!(members.as_ref(), &expression("allowed()"));
    }
    for source in [
        "id = ANY (ARRAY[id])",
        "id = (SELECT 1 WHERE true)",
        "id IN (SELECT id FROM grants)",
        "id + 1 IN (SELECT allowed())",
        "(id + 1, kind) IN (SELECT * FROM allowed())",
    ] {
        assert!(membership(&expression(source)).is_none(), "{source}");
    }
}

/// PostgreSQL 18.7 admits by `NOT (row IN (q))` no row `NOT (row IN (p))`
/// refuses, over every pair of sets drawn from `NULL`, `1` and `2` where `q`
/// holds each member of `p`, and admits some over the other pairs.
#[test]
fn a_row_kept_out_of_a_set_is_kept_out_of_every_set_within_it() {
    let names = Names {
        contained: vec![(expression("some()"), expression("every()"))],
        ..Names::default()
    };
    for (condition, clause, expected) in [
        ("NOT (id IN (SELECT some()))", "NOT (id IN (SELECT every()))", true),
        ("NOT (id IN (SELECT every()))", "NOT (id IN (SELECT some()))", false),
        ("NOT (id IN (SELECT some()))", "NOT (id IN (SELECT other()))", false),
        (
            "NOT (id IN (SELECT some.key FROM some() some(key)))",
            "NOT (item.id IN (SELECT * FROM some()))",
            true,
        ),
        (
            "NOT (id IN (SELECT * FROM some()))",
            "item.id NOT IN (SELECT some.key FROM some() some(key))",
            true,
        ),
        ("NOT (id IN (SELECT some()))", "NOT (owner IN (SELECT every()))", false),
        ("NOT (id IN (SELECT some()))", "id IN (SELECT every())", false),
        ("NOT (id IN (SELECT some()))", "id IN (SELECT some())", false),
        ("id IN (SELECT some())", "NOT (id IN (SELECT every()))", false),
        ("id IN (SELECT every())", "NOT (id IN (SELECT some()))", false),
        (
            "NOT ((id, kind) IN (SELECT * FROM some()))",
            "NOT ((item.id, item.kind) IN (SELECT * FROM every()))",
            true,
        ),
        (
            "NOT ((id, kind) IN (SELECT * FROM some()))",
            "NOT ((item.kind, item.id) IN (SELECT * FROM every()))",
            false,
        ),
        (
            "NOT ((id, kind) IN (SELECT * FROM some()))",
            "NOT (item.id IN (SELECT * FROM every()))",
            false,
        ),
        (
            "NOT ((id, kind) IN (SELECT * FROM some()))",
            "kind = 'note' AND NOT ((id, 'note') IN (SELECT * FROM every()))",
            true,
        ),
        (
            "NOT ((id, kind) IN (SELECT * FROM some()))",
            "kind = 'other' AND NOT ((id, 'note') IN (SELECT * FROM every()))",
            false,
        ),
        ("active AND NOT (id IN (SELECT some()))", "NOT (id IN (SELECT every())) AND active", true),
        ("NOT (id IN (SELECT some()))", "NOT (id IN (SELECT every())) OR active", false),
    ] {
        assert_eq!(implies_for(&names, condition, clause), Ok(expected), "{condition} / {clause}");
    }
    assert_eq!(
        implies("NOT (id IN (SELECT error()))", "NOT (id IN (SELECT every()))"),
        Err("unresolved set")
    );
}

#[test]
fn a_call_projected_through_its_alias_list_yields_the_unaliased_call() {
    let printed = "NOT (id IN (SELECT hidden_keys.id FROM hidden_keys() hidden_keys(id)))";
    let written = expression("NOT (id IN (SELECT * FROM hidden_keys()))");
    let printed = expression(printed);
    assert_eq!(exclusion(&printed), exclusion(&written));
    assert_eq!(exclusion(&printed).unwrap().1.as_ref(), &expression("hidden_keys()"));
    for (source, expected) in [
        ("SELECT f.a FROM f() f(a)", "f()"),
        ("SELECT f.a, f.b FROM f(1) AS f(a, b)", "f(1)"),
        ("SELECT F.\"A\" FROM f(owner.id) f(\"A\")", "f(owner.id)"),
        ("SELECT f.a FROM f() AS f(a integer)", "f()"),
    ] {
        assert_eq!(
            query_members(&query(source)).as_deref(),
            Some(&expression(expected)),
            "{source}"
        );
    }
    for source in [
        "SELECT f.a FROM f() f(a, b)",
        "SELECT f.b FROM f() f(a, b)",
        "SELECT f.b, f.a FROM f() f(a, b)",
        "SELECT f.a, f.a FROM f() f(a, b)",
        "SELECT f.\"A\" FROM f() f(a)",
        "SELECT g.a FROM f() f(a)",
        "SELECT f.a FROM f() f(a) WHERE f.a > 0",
        "SELECT f.a FROM f() WITH ORDINALITY f(a)",
    ] {
        assert_eq!(query_members(&query(source)), None, "{source}");
    }
    for (condition, clause) in [
        (
            "NOT (id IN (SELECT hidden_keys.id FROM hidden_keys() hidden_keys(id)))",
            "NOT (id IN (SELECT hidden_keys.id FROM hidden_keys() hidden_keys(id)))",
        ),
        ("id IN (SELECT * FROM allowed())", "id IN (SELECT a.id FROM allowed() a(id))"),
        ("id IN (SELECT a.id FROM allowed() a(id))", "id IN (SELECT * FROM allowed())"),
    ] {
        assert_eq!(implies(condition, clause), Ok(true), "{condition} / {clause}");
    }
}

#[test]
fn renaming_binds_the_columns_a_call_lists_under_its_alias() {
    let rename = |column: &Expr| {
        match column.to_string().as_str() {
            "item.id" | "other.id" => Some(Term::Column("key".into())),
            "input" => Some(Term::Parameter(0)),
            _ => None,
        }
    };
    for (source, expected) in [
        (
            "item.id IN (SELECT f.id FROM f() f(id))",
            Some("\"key\" IN (SELECT \"1.0\".\"id\" FROM f() AS \"1.0\" (\"id\"))"),
        ),
        (
            "item.id IN (SELECT ID FROM f(other.id, input) AS F(Id) WHERE f.id > 0)",
            Some(
                "\"key\" IN (SELECT \"1.0\".\"id\" FROM f(\"0\".\"key\", $1) AS \"1.0\" (\"id\") \
                 WHERE \"1.0\".\"id\" > 0)",
            ),
        ),
        (
            "item.id IN (SELECT f.id FROM grants g, f(g.user_id) f(id))",
            Some(
                "\"key\" IN (SELECT \"1.1\".\"id\" FROM public.grants AS \"1.0\", \
                 f(\"1.0\".\"user_id\") AS \"1.1\" (\"id\"))",
            ),
        ),
        (
            "item.id IN (SELECT f.id FROM LATERAL f() AS f(id))",
            Some("\"key\" IN (SELECT \"1.0\".\"id\" FROM LATERAL f() AS \"1.0\" (\"id\"))"),
        ),
        ("item.id IN (SELECT f.id FROM f() f(id), (SELECT 1 AS id) d)", None),
        ("item.id IN (SELECT f.id FROM f(f.id) f(id))", None),
        ("item.id IN (SELECT f.id FROM f() f(id) WHERE input)", None),
        ("item.id IN (SELECT f.other FROM f() f(id))", None),
        ("item.id IN (SELECT f.id FROM f() f)", None),
    ] {
        assert_eq!(
            renamed(&expression(source), rename, stored, |_| None, |_| None),
            expected.map(expression),
            "{source}"
        );
    }
}

#[test]
fn renaming_resolves_columns_and_parameters_without_capture() {
    let rename = |column: &Expr| {
        match column.to_string().as_str() {
            "item.id" | "other.id" => Some(Term::Column("key".into())),
            "input" => Some(Term::Parameter(0)),
            _ => None,
        }
    };
    for (source, expected) in [
        ("item.id = (SELECT input)", Some("\"key\" = $1")),
        ("item.id = (SELECT other.id)", Some("\"key\" = \"key\"")),
        (
            "item.id IN (SELECT id FROM grants)",
            Some("\"key\" IN (SELECT \"1.0\".\"id\" FROM public.grants AS \"1.0\")"),
        ),
        (
            "item.id IN (SELECT g.id FROM grants g WHERE g.user_id = other.id)",
            Some(
                "\"key\" IN (SELECT \"1.0\".\"id\" FROM public.grants AS \"1.0\" \
                 WHERE \"1.0\".\"user_id\" = \"0\".\"key\")",
            ),
        ),
        ("item.id IN (SELECT id FROM unknown)", None),
        ("item.id IN (SELECT other.id FROM unknown)", None),
        ("item.id IN (SELECT input FROM unknown)", Some("\"key\" IN (SELECT $1 FROM unknown)")),
        ("item.id IN (SELECT public.grants.id FROM grants)", None),
        ("item.id IN (SELECT id FROM grants UNION SELECT id FROM grants)", None),
        ("item.id IN (SELECT user_id FROM grants, memberships)", None),
        ("item.id IN (SELECT missing FROM grants)", None),
        ("unresolved = 1", None),
    ] {
        assert_eq!(
            renamed(&expression(source), rename, stored, |_| None, |_| None),
            expected.map(expression),
            "{source}"
        );
    }
    let kept = format!("item.id IN (SELECT id FROM grants \"{KEPT}\")");
    assert_eq!(renamed(&expression(&kept), rename, stored, |_| None, |_| None), None);
}

#[test]
fn renaming_keeps_the_name_an_argument_is_passed_under() {
    let rename = |column: &Expr| {
        match column.to_string().as_str() {
            "owner" | "item.owner" => Some(Term::Column("key".into())),
            "input" => Some(Term::Parameter(0)),
            _ => None,
        }
    };
    for (source, expected) in [
        ("f(table_name => 'items')", Some("f(table_name => 'items')")),
        ("f(owner => owner)", Some("f(owner => \"key\")")),
        ("f(input => input, owner := input)", Some("f(input => $1, owner := $1)")),
        (
            "f(first => g(input => item.owner, h(owner => 1)), second => owner) = owner",
            Some("f(first => g(input => \"key\", h(owner => 1)), second => \"key\") = \"key\""),
        ),
        (
            "EXISTS (SELECT 1 FROM grants g WHERE f(user_id => g.id, id => user_id))",
            Some(
                "EXISTS (SELECT 1 FROM public.grants AS \"1.0\" \
                 WHERE f(user_id => \"1.0\".\"id\", id => \"1.0\".\"user_id\"))",
            ),
        ),
        (
            "owner IN (SELECT f.id FROM f(owner => owner, input => g(id => input)) f(id))",
            Some(
                "\"key\" IN (SELECT \"1.0\".\"id\" \
                 FROM f(owner => \"0\".\"key\", input => g(id => $1)) AS \"1.0\" (\"id\"))",
            ),
        ),
        (
            "owner IN (SELECT f.id FROM LATERAL f(owner => input) f(id))",
            Some(
                "\"key\" IN (SELECT \"1.0\".\"id\" \
                 FROM LATERAL f(owner => $1) AS \"1.0\" (\"id\"))",
            ),
        ),
        ("f(table_name => missing)", None),
        // PostgreSQL evaluates the key of a `json_object` pair.
        ("json_object(owner : input)", Some("json_object(\"key\" : $1)")),
        ("json_object(owner VALUE input)", Some("json_object(\"key\" VALUE $1)")),
        ("json_object(missing : input)", None),
    ] {
        assert_eq!(
            renamed(&expression(source), rename, stored, |_| None, |_| None),
            expected.map(expression),
            "{source}"
        );
    }
}

#[test]
fn a_condition_passing_an_argument_by_name_is_met_by_its_own_text() {
    // `Names` resolves no column named `unresolved`.
    for condition in [
        "scope_allows(unresolved => 'items')",
        "scope_allows(unresolved => owner)",
        "owner = scope_owner(unresolved => 'items')",
        "id IN (SELECT m.organization_id FROM memberships m \
         WHERE scope_allows(unresolved => m.user_id))",
    ] {
        assert_eq!(implies(condition, condition), Ok(true), "{condition}");
    }
    assert_eq!(
        implies("scope_allows(unresolved => 'items')", "scope_allows(unresolved => 'other')"),
        Ok(false)
    );
    assert_eq!(
        implies("scope_allows(unresolved => 'items')", "scope_allows(other => 'items')"),
        Ok(false)
    );
}

#[test]
fn a_value_passing_a_constant_by_name_reads_no_column() {
    for (source, members) in [
        ("owner = f(owner => 'items')", Some("f(owner => 'items')")),
        ("owner = f(owner => g(id := 1), id => 2)", Some("f(owner => g(id := 1), id => 2)")),
        ("owner = f(id => owner)", None),
        ("owner = json_object(id : 1)", None),
        ("owner IN (SELECT f.id FROM f(owner => 'items') f(id))", Some("f(owner => 'items')")),
    ] {
        assert_eq!(
            membership(&expression(source)).map(|(_, members)| members.into_owned()),
            members.map(expression),
            "{source}"
        );
    }
}

#[test]
fn renaming_writes_a_with_item_read_whole_as_its_body() {
    let bodies = [
        ("visible", query("SELECT * FROM memberships WHERE user_id = input")),
        ("outer", query("SELECT * FROM memberships WHERE user_id = owner")),
        ("foreign", query("SELECT * FROM unknown")),
    ];
    let item = |name: &ObjectName| {
        bodies.iter().find(|(item, _)| name.to_string() == *item).map(|(_, body)| body)
    };
    let rename = |column: &Expr| {
        match column.to_string().as_str() {
            "input" => Some(Term::Parameter(0)),
            _ => Some(Term::Column(column.to_string())),
        }
    };
    let direct = renamed(
        &expression("EXISTS (SELECT * FROM memberships WHERE user_id = $1)"),
        rename,
        stored,
        |_| None,
        |_| None,
    );
    assert!(direct.is_some());
    assert_eq!(
        renamed(&expression("EXISTS (SELECT * FROM visible)"), rename, stored, item, |_| None),
        direct
    );
    for kept in [
        "EXISTS (WITH visible AS (SELECT 1) SELECT * FROM (SELECT * FROM visible) v)",
        "EXISTS (SELECT * FROM outer)",
        "EXISTS (SELECT * FROM foreign)",
    ] {
        let kept = expression(kept);
        assert_eq!(
            renamed(&kept, rename, stored, item, |_| None),
            renamed(&kept, rename, stored, |_| None, |_| None),
            "{kept}"
        );
    }
}

#[test]
fn setting_reads_with_or_without_missing_ok_compare_alike_where_null_rejects_the_row() {
    for (condition, clause, expected) in [
        (
            "owner = current_setting('app.user_id')",
            "resource.owner = current_setting('app.user_id', true)",
            true,
        ),
        (
            "owner = current_setting('app.user_id', false)",
            "owner = current_setting('app.user_id', true)",
            true,
        ),
        (
            "owner = pg_catalog.current_setting('app.user_id')",
            "owner = pg_catalog.current_setting('app.user_id', true)",
            true,
        ),
        (
            "owner = current_setting('app.user_id', true)",
            "owner = current_setting('app.user_id')",
            true,
        ),
        (
            "(owner, 1) = (current_setting('app.user_id'), 1)",
            "(owner, 1) = (current_setting('app.user_id', true), 1)",
            true,
        ),
        (
            "COALESCE(current_setting('app.user_id'), 'anonymous') = owner",
            "COALESCE(current_setting('app.user_id', true), 'anonymous') = resource.owner",
            false,
        ),
        (
            "NOT EXISTS (SELECT 1 FROM grants g WHERE g.user_id = current_setting('app.user_id'))",
            "NOT EXISTS (SELECT 1 FROM grants g \
             WHERE g.user_id = current_setting('app.user_id', true))",
            false,
        ),
        (
            "owner NOT IN (SELECT g.user_id FROM grants g \
             WHERE g.user_id = current_setting('app.user_id'))",
            "owner NOT IN (SELECT g.user_id FROM grants g \
             WHERE g.user_id = current_setting('app.user_id', true))",
            false,
        ),
        (
            "owner <> current_setting('app.user_id')",
            "owner <> current_setting('app.user_id', true)",
            true,
        ),
        (
            "current_setting('app.role') IN ('admin', 'owner')",
            "current_setting('app.role', true) IN ('admin', 'owner')",
            true,
        ),
        (
            "owner = current_setting(DISTINCT 'app.user_id')",
            "owner = current_setting(DISTINCT 'app.user_id', true)",
            false,
        ),
        (
            "owner = current_setting(setting_name => 'app.user_id')",
            "owner = current_setting(setting_name => 'app.user_id', missing_ok => true)",
            false,
        ),
        (
            "owner IS NOT DISTINCT FROM current_setting('app.user_id')",
            "owner IS NOT DISTINCT FROM current_setting('app.user_id', true)",
            false,
        ),
        (
            "owner = current_setting('app.other')",
            "owner = current_setting('app.user_id', true)",
            false,
        ),
    ] {
        assert_eq!(implies(condition, clause), Ok(expected), "{condition} / {clause}");
    }
}

#[test]
fn comparisons_with_a_boolean_read_as_the_operand_or_its_negation() {
    for (condition, clause, expected) in [
        ("archived = false", "NOT archived", true),
        ("NOT archived", "archived = false", true),
        ("archived = true", "archived", true),
        ("archived", "true = archived", true),
        ("archived <> false", "archived", true),
        ("archived <> true", "NOT archived", true),
        ("archived = true", "NOT archived", false),
        ("archived IS NOT FALSE", "archived", false),
    ] {
        assert_eq!(implies(condition, clause), Ok(expected), "{condition} / {clause}");
    }
}

#[test]
fn enum_labels_cast_to_their_type_compare_as_the_bare_label() {
    for (condition, clause, expected) in [
        ("kind = 'note'::kind", "kind = 'note'", true),
        ("kind = 'note'", "kind = 'note'::kind", true),
        ("kind = ('note'::kind)", "kind = 'note'", true),
        ("kind = 'note'::mood", "kind = 'note'", false),
        ("kind = $$note$$::kind", "kind = $$note$$", true),
        ("kind = 'note'::kind", "kind = 'other'", false),
        ("kind NOT IN ('note'::kind, 'task'::kind)", "kind NOT IN ('note', 'task')", true),
        ("kind NOT IN ('note'::kind, 'task'::kind)", "kind NOT IN ('note', 'other')", false),
        (
            "(id, 'note'::kind) IN (SELECT * FROM allowed())",
            "(id, 'note') IN (SELECT * FROM allowed())",
            true,
        ),
    ] {
        assert_eq!(implies(condition, clause), Ok(expected), "{condition} / {clause}");
    }
}

#[test]
fn national_literal_enum_cast_is_required() {
    assert_eq!(implies("kind = N'note'::kind", "kind = N'note'"), Ok(false));
    assert_eq!(implies("kind = N'note'", "kind = N'note'::kind"), Ok(false));
}

#[test]
fn a_limit_keeps_existence_when_its_count_folds_positive_or_null() {
    for (limit, expected) in [
        ("", true),
        (" LIMIT 1", true),
        (" LIMIT 1 + 1", true),
        (" LIMIT '3'", true),
        (" LIMIT 1.5", true),
        (" LIMIT NULL", true),
        (" LIMIT ALL", true),
        (" LIMIT 0", false),
        (" LIMIT 0.4", false),
        (" LIMIT -1", false),
        (" LIMIT 1 OFFSET 1", false),
        (" LIMIT $1", false),
        (" LIMIT 'many'", false),
        (" LIMIT 9223372036854775808", false),
    ] {
        let source = format!("SELECT 1 FROM grants{limit}");
        assert_eq!(keeps_existence(&query(&source)), expected, "{source}");
    }
}

#[test]
fn a_subquery_confines_when_every_row_it_finds_is_one_the_conditions_finds() {
    for (condition, clause, expected) in [
        (
            "EXISTS (SELECT 1 FROM memberships m WHERE m.organization_id = \
             resources.organization_id AND m.user_id = current_setting('app.user_id', true))",
            "EXISTS (SELECT 1 FROM memberships m WHERE current_setting('app.user_id', true) = \
             m.user_id AND resource.organization_id = m.organization_id)",
            true,
        ),
        (
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x')",
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x' LIMIT 1)",
            true,
        ),
        (
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x')",
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x' LIMIT 0)",
            false,
        ),
        (
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x')",
            "EXISTS (SELECT m.user_id FROM memberships AS m JOIN grants g \
             ON g.user_id = m.user_id WHERE 'x' = m.user_id)",
            true,
        ),
        (
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x' \
             AND m.organization_id = resources.organization_id)",
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x')",
            false,
        ),
        (
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x')",
            "EXISTS (SELECT 1 FROM grants m WHERE m.user_id = 'x')",
            false,
        ),
        (
            "organization_id IN (SELECT m.organization_id FROM memberships m \
             WHERE m.user_id = 'x')",
            "organization_id IN (SELECT n.organization_id FROM memberships n \
             WHERE 'x' = n.user_id AND n.organization_id IS NOT NULL)",
            true,
        ),
        (
            "organization_id IN (SELECT m.organization_id FROM memberships m \
             WHERE m.user_id = 'x')",
            "organization_id IN (SELECT m.user_id FROM memberships m WHERE m.user_id = 'x')",
            false,
        ),
        (
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x')",
            "NOT EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x')",
            false,
        ),
        (
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x')",
            "EXISTS (SELECT count(*) FROM memberships m WHERE m.user_id = 'x')",
            false,
        ),
        (
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x')",
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x' HAVING true)",
            false,
        ),
    ] {
        assert_eq!(implies(condition, clause), Ok(expected), "{condition} / {clause}");
    }
}

#[test]
fn a_setting_read_passing_a_subquery_names_no_setting() {
    let read = expression("current_setting('app.user_id')");
    assert_eq!(erroring_setting(&read), Some(&expression("'app.user_id'")));
    let passing_subquery = Parser::new(&SnowflakeDialect {})
        .try_with_sql("current_setting(SELECT 'app.user_id')")
        .unwrap()
        .parse_expr()
        .unwrap();
    assert_eq!(erroring_setting(&passing_subquery), None);
}

#[test]
fn containment_reads_joins_nested_subqueries_and_cast_columns() {
    let once = "EXISTS (SELECT 1 FROM memberships a, memberships b WHERE a.user_id = 'x' \
                AND b.organization_id = resources.organization_id)";
    for (condition, clause, expected) in [
        (
            once,
            "EXISTS (SELECT 1 FROM memberships a CROSS JOIN memberships b WHERE a.user_id = 'x' \
             AND b.organization_id = resources.organization_id)",
            true,
        ),
        (
            once,
            "EXISTS (SELECT 1 FROM memberships a LEFT JOIN memberships b ON true \
             WHERE a.user_id = 'x' AND b.organization_id = resources.organization_id)",
            false,
        ),
        (
            "EXISTS (SELECT 1 FROM memberships m WHERE EXISTS \
             (SELECT 1 FROM grants g WHERE g.id = 1 AND g.user_id = m.user_id))",
            "EXISTS (SELECT 1 FROM memberships m WHERE EXISTS \
             (SELECT 1 FROM grants g WHERE g.user_id = m.user_id AND g.id = 1))",
            true,
        ),
        (
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id::text = 'x')",
            "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id::text IN ('x'))",
            true,
        ),
        (
            "organization_id IN (SELECT m.organization_id, m.user_id FROM memberships m)",
            "organization_id IN (SELECT m.organization_id, m.user_id FROM memberships m)",
            true,
        ),
        (
            "organization_id IN (SELECT m.organization_id, m.user_id FROM memberships m)",
            "organization_id IN (SELECT m.user_id, m.organization_id FROM memberships m)",
            false,
        ),
    ] {
        assert_eq!(implies(condition, clause), Ok(expected), "{condition} / {clause}");
    }
    assert!(witnessed(&query("SELECT 1 UNION SELECT 2")).is_none());
}

#[test]
fn a_columns_answering_only_its_required_methods_proves_only_what_it_reads() {
    struct Bare;

    impl Columns for Bare {
        type Tested = String;
        type Error = ();

        fn is_set_within(&self, narrower: &Expr, wider: &Expr) -> Result<bool, ()> {
            Ok(narrower == wider)
        }

        fn tested(&self, column: &Expr) -> Option<String> {
            Some(column.to_string())
        }

        fn tests(&self, column: &Expr, tested: &String) -> bool {
            column.to_string() == *tested
        }
    }

    struct Nullable(ParameterValues);

    impl Columns for Nullable {
        type Tested = String;
        type Error = ();

        fn is_set_within(&self, narrower: &Expr, wider: &Expr) -> Result<bool, ()> {
            Ok(narrower == wider)
        }

        fn tested(&self, column: &Expr) -> Option<String> {
            Some(column.to_string())
        }

        fn tests(&self, column: &Expr, tested: &String) -> bool {
            column.to_string() == *tested
        }

        fn parameter_values(&self, _ordinal: usize) -> Option<&ParameterValues> {
            Some(&self.0)
        }
    }

    fn holds<C: Columns<Tested = String, Error = ()>>(
        columns: &C,
        condition: &str,
        clause: &str,
    ) -> bool {
        let condition = expression(condition);
        clause_implies(columns, &expression(clause), &Condition::new(columns, &condition), &[])
            == Ok(true)
    }

    assert!(holds(&Bare, "id = 1", "id = 1"));
    assert!(!holds(
        &Bare,
        "EXISTS (SELECT 1 FROM grants g WHERE g.user_id = 'x')",
        "EXISTS (SELECT 1 FROM grants g WHERE g.user_id = 'x')"
    ));
    assert!(!holds(&Bare, "id IN (SELECT allowed(1))", "id IN (SELECT allowed($1))"));
    assert!(!holds(&Bare, "kind = 'note'::kind", "kind = 'note'"));
    for (null, expected) in [(false, true), (true, false)] {
        let nullable = Nullable(ParameterValues { literals: vec![expression("1")], null });
        assert_eq!(
            holds(&nullable, "id IN (SELECT allowed(1))", "id IN (SELECT allowed($1))"),
            expected
        );
    }
}

#[test]
fn a_subquery_reading_a_table_twice_is_met_by_one_read_of_it() {
    let once = "EXISTS (SELECT 1 FROM memberships m WHERE m.user_id = 'x' \
                AND m.organization_id = resources.organization_id)";
    let twice = "EXISTS (SELECT 1 FROM memberships a, memberships b WHERE a.user_id = 'x' \
                 AND b.organization_id = resources.organization_id)";
    assert_eq!(implies(twice, once), Ok(true));
    assert_eq!(implies(once, twice), Ok(false));
}

#[test]
fn containment_gives_up_beyond_256_maps() {
    let clause = "EXISTS (SELECT 1 FROM memberships a, memberships b WHERE a.user_id = 'x')";
    for (reads, expected) in [(8, true), (9, false)] {
        let relations =
            (0..reads).map(|index| format!("memberships c{index}")).collect::<Vec<_>>().join(", ");
        let condition = format!("EXISTS (SELECT 1 FROM {relations} WHERE c0.user_id = 'x')");
        assert_eq!(implies(&condition, clause), Ok(expected), "{reads}");
    }
}

#[test]
fn lists_and_arrays_of_values_read_as_one_equality_per_value() {
    for (condition, clause, expected) in [
        ("id = 1 OR id = 2", "id = ANY (ARRAY[1, 2])", true),
        ("id = 1 OR id = 2", "id = ANY (ARRAY[1, 3])", false),
        ("id IN (1, 2)", "id = 2", true),
        ("id = ANY (ARRAY[1, 2])", "id = 1", true),
        ("id IN (1, 2)", "id = 3", false),
        ("id IN (1, 2)", "id IN (2, 1)", true),
        ("id = 1", "id = ANY (allowed())", false),
    ] {
        assert_eq!(implies(condition, clause), Ok(expected), "{condition} / {clause}");
    }
}

#[test]
fn a_cast_keeping_its_constant_value_is_read_through_and_one_changing_it_is_kept() {
    let listed = "role = ANY ((ARRAY['a'::character varying, 'b'::character varying])::text[])";
    for (condition, clause, expected) in [
        (listed, "role = 'a'", true),
        (listed, "role IN ('a')", true),
        (listed, "role IN ('b', 'a')", true),
        (listed, "role = 'c'", false),
        (listed, "role IN ('a', 'c')", false),
        ("id = 1.5", "id = 1.5::int", false),
        ("id = 1.5::int", "id = 1.5", false),
        ("id = 1", "id = 1::bigint", true),
    ] {
        assert_eq!(implies(condition, clause), Ok(expected), "{condition} / {clause}");
    }
    for (source, members) in [
        ("id = ANY ((ARRAY(SELECT allowed()))::text[])", "(ARRAY(SELECT allowed()))::text[]"),
        ("id = (SELECT allowed())::int", "(SELECT allowed())::int"),
        ("id = 1.5::int", "1.5::int"),
        ("id = 'a'::character varying", "'a'"),
    ] {
        let source = expression(source);
        assert_eq!(membership(&source).unwrap().1.as_ref(), &expression(members), "{source}");
    }
    assert!(membership(&expression("id = other::text")).is_none());
}

#[test]
fn a_policy_call_is_compared_as_the_value_it_inlines_to() {
    let names = Names {
        inlined: Some(("auth.uid", expression("current_setting('app.user_id', true)"))),
        ..Names::default()
    };
    assert_eq!(
        implies_for(&names, "owner = auth.uid()", "owner = current_setting('app.user_id', true)"),
        Ok(true)
    );
    assert_eq!(
        implies("owner = auth.uid()", "owner = current_setting('app.user_id', true)"),
        Ok(false)
    );
}

#[test]
fn settled_drawn_and_constrained_clauses_answer_through_the_hooks() {
    let names = Names { settled: Some(expression("trusted")), ..Names::default() };
    assert_eq!(implies_for(&names, "id = 1", "trusted"), Ok(true));
    assert_eq!(implies_for(&names, "id = 1", "untrusted"), Ok(false));
    let names = Names { drawn: true, ..Names::default() };
    assert_eq!(implies_for(&names, "id = 1", "id = 2"), Ok(true));
    let names = Names { constrained: Some(expression("\"total\" > 0")), ..Names::default() };
    let condition = expression("total > 0");
    let clause = expression("item.amount = 2");
    let context =
        expression("item.tax = 1 AND EXISTS (SELECT 1 FROM grants g WHERE g.id = item.id)");
    assert_eq!(
        clause_implies(&names, &clause, &Condition::new(&names, &condition), &[&context]),
        Ok(true)
    );
    assert_eq!(
        *names.beside.borrow(),
        vec![
            expression("\"amount\" = 2"),
            expression("\"tax\" = 1"),
            expression(
                "EXISTS (SELECT 1 FROM public.grants AS \"1.0\" WHERE \"1.0\".\"id\" = \"0\".\"id\")"
            ),
        ]
    );
    assert_eq!(implies_for(&names, "1 > 0", "id = 2"), Ok(false));
}

#[test]
fn boolean_parameters_take_true_and_false_in_turn() {
    for (contained, expected) in
        [(&["allowed(true)", "allowed(false)"][..], true), (&["allowed(true)"], false)]
    {
        let names = Names {
            parameters: vec![ParameterValues {
                literals: vec![expression("true"), expression("false")],
                null: false,
            }],
            contained: contained
                .iter()
                .map(|source| (expression(source), expression("allowed()")))
                .collect(),
            ..Names::default()
        };
        assert_eq!(
            implies_for(&names, "id IN (SELECT allowed())", "id IN (SELECT allowed($1))"),
            Ok(expected)
        );
    }
}

#[test]
fn a_row_value_equality_or_a_cast_literal_pins_a_column_of_the_tested_row() {
    for (context, expected) in [
        ("(kind, owner) = ('note', 'x')", true),
        ("kind = 'note'::text", true),
        ("(kind, owner) = ('other', 'x')", false),
    ] {
        let names = Names::default();
        let condition = expression("(id, 'note') IN (SELECT * FROM allowed())");
        let clause = expression("(id, kind) IN (SELECT * FROM allowed())");
        let context = expression(context);
        assert_eq!(
            clause_implies(&names, &clause, &Condition::new(&names, &condition), &[&context]),
            Ok(expected),
            "{context}"
        );
    }
}

#[test]
fn exclusions_rows_of_columns_and_whole_relations_are_read() {
    for source in ["NOT id IN (SELECT allowed())", "id NOT IN (SELECT allowed())"] {
        let source = expression(source);
        assert_eq!(exclusion(&source).unwrap().1.as_ref(), &expression("allowed()"));
    }
    assert!(exclusion(&expression("id IN (SELECT allowed())")).is_none());
    let rows = query("SELECT s.id, s.kind FROM allowed() s");
    assert_eq!(
        query_members(&rows).unwrap().as_ref(),
        &expression("((allowed()).id, (allowed()).kind)")
    );
    assert_eq!(
        every_row_of(&query("SELECT * FROM grants")).map(ToString::to_string),
        Some("grants".into())
    );
    for source in [
        "SELECT * FROM grants WHERE true",
        "SELECT DISTINCT * FROM grants",
        "SELECT * FROM grants ORDER BY id",
        "SELECT id FROM grants",
        "SELECT * FROM grants, memberships",
        "SELECT * FROM grants JOIN memberships ON true",
        "SELECT * FROM grants LIMIT 1",
    ] {
        assert!(every_row_of(&query(source)).is_none(), "{source}");
    }
}

#[test]
fn set_resolution_errors_propagate() {
    let names = Names::default();
    let target = expression("id IN (SELECT allowed())");
    assert_eq!(
        clause_implies(
            &names,
            &expression("id IN (SELECT error())"),
            &Condition::new(&names, &target),
            &[]
        ),
        Err("unresolved set")
    );
}

#[test]
fn finite_parameters_require_every_combination_and_null_case() {
    for (nullable, strict, expected) in
        [(false, false, true), (true, true, true), (true, false, false)]
    {
        let names = Names {
            parameters: vec![
                ParameterValues {
                    literals: vec![expression("'reader'"), expression("'writer'")],
                    null: nullable,
                },
                ParameterValues {
                    literals: vec![expression("'first'"), expression("'second'")],
                    null: false,
                },
            ],
            strict,
            contained: [
                "allowed('reader', 'first')",
                "allowed('reader', 'second')",
                "allowed('writer', 'first')",
                "allowed('writer', 'second')",
            ]
            .into_iter()
            .map(|source| (expression(source), expression("allowed()")))
            .collect(),
            ..Names::default()
        };
        let target = expression("id IN (SELECT allowed())");
        assert_eq!(
            clause_implies(
                &names,
                &expression("id IN (SELECT allowed($1, $2))"),
                &Condition::new(&names, &target),
                &[]
            ),
            Ok(expected)
        );
    }
    let names = Names {
        parameters: vec![ParameterValues {
            literals: vec![expression("'reader'"), expression("'guest'")],
            null: false,
        }],
        strict: true,
        contained: vec![(expression("allowed('reader')"), expression("allowed()"))],
        ..Names::default()
    };
    let target = expression("id IN (SELECT allowed())");
    for source in ["id IN (SELECT allowed($1))", "id IN (SELECT allowed($2))"] {
        assert_eq!(
            clause_implies(&names, &expression(source), &Condition::new(&names, &target), &[]),
            Ok(false)
        );
    }
    let names = Names {
        parameters: vec![ParameterValues { literals: vec![expression("1")], null: true }],
        ..Names::default()
    };
    let target = expression("id = 1");
    assert_eq!(
        clause_implies(&names, &expression("id = $1"), &Condition::new(&names, &target), &[]),
        Ok(false)
    );
}

#[test]
fn projected_fields_preserve_identifier_spelling() {
    for (source, expected) in [
        ("id IN (SELECT source.field FROM allowed() source)", "(allowed()).field"),
        ("id IN (SELECT SOURCE.FIELD FROM allowed() source)", "(allowed()).field"),
        ("id IN (SELECT source.\"Mixed\" FROM allowed() source)", "(allowed()).\"Mixed\""),
        ("id IN (SELECT \" spaced \".field FROM allowed() \" spaced \")", "(allowed()).field"),
        ("id IN (SELECT source.\" spaced \" FROM allowed() source)", "(allowed()).\" spaced \""),
    ] {
        let source = expression(source);
        assert_eq!(membership(&source).unwrap().1.as_ref(), &expression(expected));
    }
    for source in [
        "id IN (SELECT spaced.field FROM allowed() \" spaced \")",
        "id IN (SELECT \"é\".field FROM allowed() \"e\u{301}\")",
        "id IN (SELECT source.field FROM allowed() other)",
        "id IN (SELECT source.field FROM allowed() source(renamed))",
        "id IN (SELECT source.field FROM allowed(id) source)",
        "id IN (SELECT source.field FROM allowed($1) source)",
        "id IN (SELECT allowed.field FROM allowed())",
        "id IN (SELECT schema.source.field FROM allowed() source)",
    ] {
        assert!(membership(&expression(source)).is_none(), "{source}");
    }
}

#[test]
fn filtered_or_multiple_row_sources_remain_unread() {
    for source in [
        "id IN (SELECT allowed() WHERE true)",
        "id IN (SELECT allowed() LIMIT 1)",
        "id IN (SELECT allowed() FETCH FIRST 1 ROW ONLY)",
        "id IN (WITH nested AS (SELECT 1) SELECT allowed())",
        "id IN (SELECT DISTINCT ON (1) allowed())",
        "id IN (SELECT allowed() HAVING true)",
        "id IN (SELECT * FROM allowed() WITH ORDINALITY)",
        "id IN (SELECT * FROM allowed(), other())",
        "id IN (SELECT * FROM allowed() JOIN other() ON true)",
        "id IN (SELECT * FROM ordinary_table)",
        "id IN (SELECT 1, 2)",
        "id IN (SELECT 1 UNION SELECT 2)",
        "id NOT IN (SELECT allowed())",
        "id <> ANY (ARRAY[1])",
        "id + 1 = ANY (ARRAY[1])",
        "id = other",
    ] {
        assert!(membership(&expression(source)).is_none(), "{source}");
    }
}

#[test]
fn literal_and_parameter_readers_keep_their_structural_contract() {
    use sqlparser_expr_eval::predicate::{
        call_reads_column_or_parameter, is_column, literal, parameter, parameter_ordinal,
        reads_column_or_parameter, unwrapped,
    };
    for source in ["1", "'text'::text", "DATE '2020-01-01'", "((NULL))"] {
        assert!(literal(&expression(source)).is_some());
        assert!(!reads_column_or_parameter(&expression(source)));
    }
    assert!(literal(&expression("1 + 2")).is_none());
    assert!(is_column(&expression("CAST((item.id) AS bigint)")));
    assert!(!is_column(&expression("1 + 2")));
    assert_eq!(unwrapped(&expression("((1::int))")), &expression("1"));
    for source in ["id", "item.id", "call($1)"] {
        assert!(reads_column_or_parameter(&expression(source)));
    }
    for (source, reads) in [
        ("f(id => 1)", false),
        ("f(id => g(id => 1), other := 2)", false),
        ("f(id => id)", true),
        ("f(id => $1)", true),
        ("json_object(id : 1)", true),
    ] {
        let parsed = expression(source);
        assert_eq!(reads_column_or_parameter(&parsed), reads, "{source}");
        let Expr::Function(call) = &parsed else { panic!("{source}") };
        assert_eq!(call_reads_column_or_parameter(call), reads, "{source}");
    }
    assert_eq!(parameter(3), expression("$4"));
    for source in ["$0", "'literal'", "identifier"] {
        assert_eq!(parameter_ordinal(&expression(source)), None);
    }
    assert_eq!(parameter_ordinal(&expression("$123")), Some(122));
}

#[test]
fn unresolved_columns_and_unrelated_facts_supply_no_witness() {
    let names = Names::default();
    for (target, source, facts) in [
        ("CAST(id AS bigint) = 1", "id = 1", vec![]),
        ("id = 1", "unresolved = 1", vec![]),
        ("unresolved = 1", "id = 1", vec![]),
        (
            "(id, kind) IN (SELECT * FROM allowed())",
            "(id, 'note') IN (SELECT * FROM allowed())",
            vec![expression("active")],
        ),
        (
            "(id, 'note') IN (SELECT * FROM allowed())",
            "(id, kind) IN (SELECT * FROM allowed())",
            vec![expression("active")],
        ),
    ] {
        let target = expression(target);
        assert_eq!(
            clause_implies(
                &names,
                &expression(source),
                &Condition::new(&names, &target),
                &facts.iter().collect::<Vec<_>>()
            ),
            Ok(false)
        );
    }
}

#[test]
fn set_resolution_errors_survive_parameter_expansion() {
    let names = Names {
        parameters: vec![ParameterValues { literals: vec![expression("1")], null: false }],
        ..Names::default()
    };
    let target = expression("id IN (SELECT allowed())");
    assert_eq!(
        clause_implies(
            &names,
            &expression("id IN (SELECT error($1))"),
            &Condition::new(&names, &target),
            &[]
        ),
        Err("unresolved set")
    );
}

#[test]
fn lateral_sources_keep_members_and_wildcard_exclusions_refuse_them() {
    let source = expression("id IN (SELECT * FROM LATERAL allowed())");
    assert_eq!(membership(&source).unwrap().1.as_ref(), &expression("allowed()"));
    let source = Parser::new(&sqlparser::dialect::GenericDialect {})
        .try_with_sql("id IN (SELECT * EXCLUDE field FROM allowed())")
        .unwrap()
        .parse_expr()
        .unwrap();
    assert!(membership(&source).is_none());
}

#[test]
fn nested_boolean_proofs_propagate_resolution_errors() {
    let names = Names::default();
    for (target, source) in [
        ("id = 1", "id = error() OR id = 2"),
        ("id = 1", "id IN (error(), 2)"),
        ("id = 1 AND active", "id = error()"),
        ("id = 1", "id = error() AND active"),
        ("id = 1 OR active", "id = error()"),
    ] {
        let target = expression(target);
        assert_eq!(
            clause_implies(&names, &expression(source), &Condition::new(&names, &target), &[]),
            Err("unresolved set"),
            "{source}"
        );
    }
}

#[test]
fn unreadable_parameters_and_table_sources_are_not_reinterpreted() {
    use sqlparser::ast::Value;
    use sqlparser_expr_eval::predicate::parameter_ordinal;
    for placeholder in ["?", "$invalid", "$184467440737095516160"] {
        let parameter = Expr::Value(Value::Placeholder(placeholder.into()).into());
        assert_eq!(parameter_ordinal(&parameter), None);
    }
    assert!(
        membership(&expression("id IN (SELECT source.field FROM ordinary_table source)")).is_none()
    );
}

/// [`Names`] over a row whose `kind` and `label` are `text` and whose `n` and
/// `m` are `integer`, beside `memberships` and `grants` of `text` columns.
#[derive(Default)]
struct Typed(Names);

/// The types of [`Typed`]'s columns, with whether each `SELECT` was entered.
#[derive(Default)]
struct Types(Vec<()>);

impl Context for Types {
    type Reference = String;
    type Type = Infallible;
    type Operator = Infallible;
    type Function = Infallible;
    type Cast = Infallible;
    type OperatorFamily = Infallible;
    type Error = Infallible;

    fn reference(&mut self, expression: &Expr) -> Result<Option<Resolved<String>>, Infallible> {
        let ty = match expression {
            Expr::Identifier(name) if self.0.is_empty() => {
                match name.value.as_str() {
                    "kind" | "label" => BuiltinType::Text,
                    "n" | "m" => BuiltinType::Integer,
                    _ => return Ok(None),
                }
            }
            Expr::CompoundIdentifier(_) => BuiltinType::Text,
            _ => return Ok(None),
        };
        Ok(Some(Resolved {
            reference: expression.to_string(),
            evaluation: Evaluation::unknown(Type::Builtin(ty)),
        }))
    }

    fn enter_select(&mut self, _select: &Select) -> Result<bool, Infallible> {
        self.0.push(());
        Ok(true)
    }

    fn leave_select(&mut self) {
        self.0.pop();
    }
}

impl Columns for Typed {
    type Tested = String;
    type Error = &'static str;

    fn is_set_within(&self, narrower: &Expr, wider: &Expr) -> Result<bool, Self::Error> {
        self.0.is_set_within(narrower, wider)
    }

    fn tested(&self, column: &Expr) -> Option<String> {
        self.0.tested(column)
    }

    fn tests(&self, column: &Expr, tested: &String) -> bool {
        self.0.tests(column, tested)
    }

    fn relation(&self, name: &ObjectName) -> Option<StoredRelation> {
        stored(name)
    }

    fn call_context(&self) -> Option<impl Context<Error = Infallible>> {
        Some(Types::default())
    }
}

fn implies_typed(condition: &str, clause: &str) -> bool {
    let columns = Typed::default();
    let condition = expression(condition);
    clause_implies(&columns, &expression(clause), &Condition::new(&columns, &condition), &[])
        .unwrap()
}

/// Each pair is a condition as written and as PostgreSQL 18 stores it.
#[test]
fn a_condition_and_the_spelling_postgres_stores_it_in_imply_each_other() {
    for (written, stored) in [
        ("n NOT IN (1, 2)", "(n <> ALL (ARRAY[1, 2]))"),
        ("NOT (n IN (1, 2))", "(NOT (n = ANY (ARRAY[1, 2])))"),
        ("kind NOT IN ('x', 'y')", "(kind <> ALL (ARRAY['x'::text, 'y'::text]))"),
        ("kind <> 'x'", "(kind <> 'x'::text)"),
        ("kind LIKE 'a%'", "(kind ~~ 'a%'::text)"),
        ("kind NOT LIKE 'a%'", "(kind !~~ 'a%'::text)"),
        ("kind ILIKE 'a%'", "(kind ~~* 'a%'::text)"),
        ("kind NOT ILIKE 'a%'", "(kind !~~* 'a%'::text)"),
        ("kind LIKE 'a#%' ESCAPE '#'", "(kind ~~ like_escape('a#%', '#'))"),
        ("kind SIMILAR TO 'a%'", "(kind ~ similar_to_escape('a%'))"),
        ("kind NOT SIMILAR TO 'a#%' ESCAPE '#'", "(kind !~ (similar_to_escape('a#%', '#')))"),
        ("NOT (kind LIKE 'a%')", "(NOT (kind ~~ 'a%'::text))"),
        ("n BETWEEN 1 AND 3", "((n >= 1) AND (n <= 3))"),
        ("n NOT BETWEEN 1 AND 3", "((n < 1) OR (n > 3))"),
        ("n IN (m, 4)", "((n = m) OR (n = 4))"),
        ("n NOT IN (m, 4)", "((n <> m) AND (n <> 4))"),
        ("n IS NOT DISTINCT FROM 1", "(NOT (n IS DISTINCT FROM 1))"),
        ("NOT (n = 1 AND flag OR hidden)", "(NOT (((n = 1) AND flag) OR hidden))"),
        ("n BETWEEN 1 AND 3 AND flag", "(((n >= 1) AND (n <= 3)) AND flag)"),
        ("LOWER(kind) = 'x'", "(lower(kind) = 'x')"),
        (
            "NOT EXISTS (SELECT 1 FROM grants g WHERE g.user_id = label)",
            "(NOT (EXISTS ( SELECT 1 FROM grants g WHERE (g.user_id = label))))",
        ),
        (
            "NOT EXISTS (SELECT 1 FROM grants g WHERE g.user_id = kind AND g.id = 'x')",
            "(NOT (EXISTS ( SELECT 1 FROM grants g WHERE ((g.user_id = kind) AND (g.id = 'x'::text)))))",
        ),
        (
            "EXISTS (SELECT 1 FROM grants g WHERE g.user_id = kind AND g.id NOT IN ('x', 'y'))",
            "(EXISTS ( SELECT 1 FROM grants g WHERE ((g.user_id = kind) AND (g.id <> ALL (ARRAY['x'::text, 'y'::text])))))",
        ),
        (
            "kind NOT IN (SELECT g.user_id FROM grants g WHERE g.id = 'x')",
            "(NOT (kind IN ( SELECT g.user_id FROM grants g WHERE (g.id = 'x'::text))))",
        ),
        (
            "NOT (kind IN (SELECT g.user_id FROM grants g WHERE g.id = 'x' AND g.user_id > 'a'))",
            "(NOT (kind IN ( SELECT g.user_id FROM grants g WHERE ((g.id = 'x'::text) AND (g.user_id > 'a'::text)))))",
        ),
        (
            "id <> ALL (ARRAY(SELECT * FROM blocked()))",
            "(id <> ALL (ARRAY( SELECT blocked.id FROM blocked() blocked(id))))",
        ),
        ("id <> ALL (ARRAY(SELECT blocked()))", "(NOT (id IN ( SELECT blocked() AS blocked)))"),
        (
            "ARRAY(SELECT blocked()) @> ARRAY[n]",
            "(ARRAY( SELECT blocked() AS blocked) @> ARRAY[n])",
        ),
        ("n = (SELECT max(g.id) FROM grants g)", "(n = ( SELECT max(g.id) AS max FROM grants g))"),
    ] {
        assert!(implies_typed(stored, written), "{written} implies {stored}");
        assert!(implies_typed(written, stored), "{stored} implies {written}");
    }
}

#[test]
fn a_spelling_postgres_stores_apart_implies_nothing() {
    for (condition, clause) in [
        ("(n <> ALL (ARRAY[1, 2, 3]))", "n NOT IN (1, 2)"),
        ("(n = ANY (ARRAY[1, 2]))", "n NOT IN (1, 2)"),
        ("(kind <> 'x'::bpchar)", "kind <> 'x'"),
        ("(kind <> 'xy'::varchar(1))", "kind <> 'xy'"),
        ("(kind !~~ 'a%'::text)", "kind LIKE 'a%'"),
        ("(kind !~~ 'a%'::text)", "kind NOT ILIKE 'a%'"),
        ("(kind ~~ like_escape('a#%', '#'))", "kind LIKE 'a#%'"),
        ("((n >= 1) AND (n <= 3))", "n BETWEEN 1 AND 4"),
        ("n BETWEEN 1 AND 3", "n >= 1"),
        ("((n >= 1) AND (n <= 3))", "n NOT BETWEEN 1 AND 3"),
        ("(NOT (n IS DISTINCT FROM 1))", "n IS DISTINCT FROM 1"),
        ("(NOT ((n = 1) AND (flag OR hidden)))", "NOT (n = 1 AND flag OR hidden)"),
        (
            "(NOT EXISTS (SELECT 1 FROM grants g)) IS NULL",
            "NOT EXISTS (SELECT 1 FROM grants g) IS NULL",
        ),
        (
            "(NOT (EXISTS ( SELECT 1 FROM grants g WHERE (g.user_id = kind))))",
            "NOT EXISTS (SELECT 1 FROM grants g WHERE g.user_id = kind AND g.id = 'x')",
        ),
        (
            "(NOT (kind IN ( SELECT g.user_id FROM grants g)))",
            "kind NOT IN (SELECT g.user_id FROM grants g WHERE g.user_id IS NOT NULL)",
        ),
        (
            "(NOT (kind IN ( SELECT g.user_id FROM grants g)))",
            "kind IN (SELECT g.user_id FROM grants g)",
        ),
        ("id <> ALL (ARRAY(SELECT blocked()))", "id = ANY (ARRAY(SELECT blocked()))"),
        ("id <> ALL (ARRAY(SELECT blocked()))", "id <> ANY (ARRAY(SELECT blocked()))"),
        (
            "ARRAY(SELECT g.id AS k FROM grants g ORDER BY k) = ARRAY['a']",
            "ARRAY(SELECT g.id AS j FROM grants g ORDER BY k) = ARRAY['a']",
        ),
    ] {
        assert!(!implies_typed(condition, clause), "{clause} implies {condition}");
    }
}

#[test]
fn a_range_is_met_by_its_bounds_stated_apart() {
    assert!(implies_typed("n BETWEEN 1 AND 3", "n >= 1 AND flag AND n <= 3"));
    assert!(!implies_typed("n BETWEEN 1 AND 3", "n >= 1 AND flag AND n <= 4"));
}

#[test]
fn an_output_alias_no_clause_names_is_read_through() {
    for (condition, clause, implied) in [
        (
            "(ARRAY( SELECT blocked() AS blocked ORDER BY 1) = ARRAY[n])",
            "ARRAY(SELECT blocked() ORDER BY 1) = ARRAY[n]",
            true,
        ),
        (
            "(ARRAY( SELECT blocked() AS k ORDER BY k) = ARRAY[n])",
            "ARRAY(SELECT blocked() AS j ORDER BY k) = ARRAY[n]",
            false,
        ),
        (
            "(ARRAY( SELECT blocked() UNION SELECT 1) = ARRAY[n])",
            "ARRAY(SELECT blocked() UNION SELECT 1) = ARRAY[n]",
            true,
        ),
        (
            "(ARRAY( SELECT blocked() UNION SELECT 1) = ARRAY[n])",
            "ARRAY(SELECT blocked() UNION SELECT 2) = ARRAY[n]",
            false,
        ),
    ] {
        assert_eq!(implies_typed(condition, clause), implied, "{clause} beside {condition}");
    }
}

/// With no catalog the casts stay and every other spelling still reads alike.
#[test]
fn stored_spellings_read_alike_with_no_context() {
    assert_eq!(implies("((n >= 1) AND (n <= 3))", "n BETWEEN 1 AND 3"), Ok(true));
    assert_eq!(implies("(kind !~~ 'a%')", "kind NOT LIKE 'a%'"), Ok(true));
    assert_eq!(implies("(kind <> 'x'::text)", "kind <> 'x'"), Ok(false));
}
