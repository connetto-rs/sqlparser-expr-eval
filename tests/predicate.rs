//! Predicate implication over resolved column names.

use sqlparser::{
    ast::{Expr, Function},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::predicate::{
    Columns, Condition, ParameterValues, Term, clause_implies, membership, renamed,
};

#[derive(Default)]
struct Names {
    parameters: Vec<ParameterValues>,
    strict: bool,
    contained: Vec<(Expr, Expr)>,
}

impl Columns for Names {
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

    fn tests(&self, column: &Expr, tested: &str) -> bool {
        self.tested(column).as_deref() == Some(tested)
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
        ("item.id = (SELECT input)", Some(expression("\"key\" = $1"))),
        ("item.id = (SELECT other.id)", None),
        ("unresolved = 1", None),
    ] {
        assert_eq!(renamed(&expression(source), rename), expected);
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
                    labels: vec![expression("'reader'"), expression("'writer'")],
                    null: nullable,
                },
                ParameterValues {
                    labels: vec![expression("'first'"), expression("'second'")],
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
            labels: vec![expression("'reader'"), expression("'guest'")],
            null: false,
        }],
        strict: true,
        contained: vec![(expression("allowed('reader')"), expression("allowed()"))],
    };
    let target = expression("id IN (SELECT allowed())");
    for source in ["id IN (SELECT allowed($1))", "id IN (SELECT allowed($2))"] {
        assert_eq!(
            clause_implies(&names, &expression(source), &Condition::new(&names, &target), &[]),
            Ok(false)
        );
    }
    let names = Names {
        parameters: vec![ParameterValues { labels: vec![expression("1")], null: true }],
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
        is_column, literal, parameter, parameter_ordinal, reads_column_or_parameter, unwrapped,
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
        parameters: vec![ParameterValues { labels: vec![expression("1")], null: false }],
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
