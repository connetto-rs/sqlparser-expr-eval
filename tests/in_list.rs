//! Stored `= ANY (ARRAY[...])` over literals written back as the `IN` list
//! PostgreSQL stored it from.

use core::convert::Infallible;

use sql_values::postgres::{BuiltinType, CharLength};
use sqlparser::ast::{Expr, Function};
use sqlparser_expr_eval::{Callee, Context, Resolved, Type, bare_literals};

#[expect(dead_code, reason = "the lists read no callee")]
mod common;

use common::{Ctx, column, parse};

fn table() -> Ctx {
    let builtin = |ty| column(Type::Builtin(ty), true);
    Ctx::with_columns(vec![
        ("luck".to_string(), builtin(BuiltinType::DoublePrecision)),
        ("r".to_string(), builtin(BuiltinType::Real)),
        ("n".to_string(), builtin(BuiltinType::Numeric(None))),
        ("s".to_string(), builtin(BuiltinType::Smallint)),
        ("i".to_string(), builtin(BuiltinType::Integer)),
        ("b".to_string(), builtin(BuiltinType::Bigint)),
        ("t".to_string(), builtin(BuiltinType::Text)),
        ("d".to_string(), builtin(BuiltinType::Date)),
        ("v".to_string(), builtin(BuiltinType::Varchar(CharLength::new(10)))),
        ("c".to_string(), builtin(BuiltinType::Bpchar(CharLength::new(3)))),
    ])
}

fn assert_bare(stored: &str, written: &str) {
    let bare = bare_literals(parse(stored), None, &mut table()).expect("the columns resolve");
    assert_eq!(bare.to_string(), parse(written).to_string(), "{stored}");
}

/// Each stored spelling is the one PostgreSQL 18.7 prints for the written
/// list, and the written list parses back to the stored tree.
#[test]
fn a_stored_literal_list_reads_back_as_the_written_in_list() {
    for (stored, written) in [
        ("t = ANY (ARRAY['folder'::text, 'project'::text])", "t IN ('folder', 'project')"),
        (
            "t = ANY (ARRAY['read'::text, 'write'::text, 'admin'::text])",
            "t IN ('read', 'write', 'admin')",
        ),
        (
            "d = ANY (ARRAY['2020-01-01'::date, '2020-01-02'::date])",
            "d IN ('2020-01-01', '2020-01-02')",
        ),
        ("c = ANY (ARRAY['a'::bpchar, 'b'::bpchar])", "c IN ('a', 'b')"),
        ("i = ANY (ARRAY[1, 2])", "i IN (1, 2)"),
        ("i = ANY (ARRAY['-1'::integer, 2])", "i IN (-1, 2)"),
        ("s = ANY (ARRAY[1, 2])", "s IN (1, 2)"),
        ("b = ANY (ARRAY[(1)::bigint, (2)::bigint])", "b IN (1, 2)"),
        ("b = ANY (ARRAY[(1)::bigint, '3000000000'::bigint])", "b IN (1, 3000000000)"),
        ("n = ANY (ARRAY[(1)::numeric, 2.5])", "n IN (1, 2.5)"),
        ("(i)::numeric = ANY (ARRAY[(1)::numeric, 2.5])", "(i)::numeric IN (1, 2.5)"),
        ("luck = ANY (ARRAY[(0.5)::double precision, (1)::double precision])", "luck IN (0.5, 1)"),
        ("r = ANY (ARRAY[(0.5)::real, (1)::real])", "r IN (0.5, 1)"),
        ("(t = ANY (ARRAY['a'::text, 'b'::text])) AND (i > 0)", "(t IN ('a', 'b')) AND (i > 0)"),
    ] {
        assert_bare(stored, written);
    }
}

/// On PostgreSQL 18.7 the `IN` list of each reads another array or operator
/// than the stored one, is refused, or is no array at all.
#[test]
fn a_list_whose_in_form_reads_otherwise_stays() {
    for kept in [
        "r = ANY (ARRAY[(0.5)::double precision, (1)::double precision])",
        "i = ANY (ARRAY[(1)::bigint, (2)::bigint])",
        "b = ANY (ARRAY[1, 2])",
        "t = ANY (ARRAY[(1)::text, (2)::text])",
        "luck = ANY ((ARRAY[0.5, 1.5])::double precision[])",
    ] {
        assert_bare(kept, kept);
    }
}

/// PostgreSQL 18.7 stores each array alike with and without the casts.
#[test]
fn an_array_that_is_no_list_loses_its_literal_casts() {
    for (stored, written) in [
        ("t = ANY (ARRAY['a'::text])", "t = ANY (ARRAY['a'])"),
        ("t = ANY (ARRAY['a'::text, t])", "t = ANY (ARRAY['a', t])"),
        ("t = ANY (ARRAY[t, 'a'::text])", "t = ANY (ARRAY[t, 'a'])"),
        ("v = ANY (ARRAY['a'::text, 'b'::text])", "v = ANY (ARRAY['a', 'b'])"),
        (
            "unknown_column = ANY (ARRAY['a'::text, 'b'::text])",
            "unknown_column = ANY (ARRAY['a', 'b'])",
        ),
        ("t <> ANY (ARRAY['a'::text, 'b'::text])", "t <> ANY (ARRAY['a', 'b'])"),
        ("t = ALL (ARRAY['a'::text, 'b'::text])", "t = ALL (ARRAY['a', 'b'])"),
    ] {
        assert_bare(stored, written);
        assert_bare(written, written);
    }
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
fn a_compared_operand_the_context_fails_to_read_fails_the_rewrite() {
    assert_eq!(
        bare_literals(parse("t = ANY (ARRAY['a'::text, 'b'::text])"), None, &mut Unreadable),
        Err("unreadable")
    );
}

#[test]
fn an_operand_cast_beside_names_the_context_fails_to_read_fails_the_rewrite() {
    let stored = parse("(t)::text = ANY (ARRAY['a'::name, 'b'::name])");
    assert_eq!(bare_literals(stored, None, &mut Unreadable), Err("unreadable"));
}
