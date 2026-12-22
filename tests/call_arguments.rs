//! Casts PostgreSQL stores on the literal arguments of a call, dropped where
//! the call reads the bare literal alike.

use core::convert::Infallible;

use sql_values::postgres::BuiltinType;
use sqlparser::{
    ast::{DataType, Expr, Function, FunctionArg, FunctionArgExpr, FunctionArguments},
    parser::ParserError,
};
use sqlparser_expr_eval::{
    CallCoercions, CallResolution, Callee, Coercion, CoercionStep, Context, Resolved, Type,
    bare_literals,
    predicate::{Columns, Condition, clause_implies},
};

#[expect(dead_code, reason = "the calls read no built-in callee")]
mod common;

use common::{Ctx, parse};

const TEXT: Type<String> = Type::Builtin(BuiltinType::Text);
const VARCHAR: Type<String> = Type::Builtin(BuiltinType::Varchar(None));

/// A function's parameters, each with its name and type.
type Parameters = Vec<(&'static str, Type<String>)>;

/// A function a call may resolve to, with its argument conversions and how
/// many arguments are of their parameter's type and how many bare literals
/// are read as `text`.
type Candidate = (usize, Vec<Option<Coercion<u32, String>>>, (usize, usize));

/// A context resolving calls to its declared functions as PostgreSQL's
/// overload resolution does for the argument kinds the tests write, and a
/// call to `varchar` as a cast.
struct Calls {
    row: Ctx,
    /// Each function's name and parameters.
    functions: Vec<(&'static str, Parameters)>,
    /// Whether an argument passed unconverted is answered as a coercion with
    /// no steps to its own type, modifier included, rather than as `None`.
    stepless: bool,
}

impl Calls {
    fn new() -> Self {
        let doc_role = Type::Catalog("doc_role".to_string());
        let doc_tag = Type::Catalog("doc_tag".to_string());
        let mut row = Ctx::with_columns(vec![("owner".to_string(), common::column(TEXT, true))]);
        row.domains.push(("doc_tag".to_string(), TEXT));
        Self {
            row,
            functions: vec![
                ("docs_text", vec![("min_role", TEXT)]),
                ("docs_labelled", vec![("wanted", VARCHAR)]),
                ("docs_with", vec![("min_role", doc_role)]),
                ("docs_tagged", vec![("wanted", doc_tag)]),
                ("pair", vec![("first", TEXT), ("min_role", TEXT)]),
                ("pick", vec![("x", TEXT)]),
                ("pick", vec![("x", VARCHAR)]),
            ],
            stepless: false,
        }
    }

    fn stepless() -> Self {
        Self { stepless: true, ..Self::new() }
    }

    /// The coercion of an argument of type `argument`, `None` for a bare
    /// string literal, to `parameter`, `Err` where none is implicit.
    fn coercion(
        &self,
        argument: Option<&Type<String>>,
        parameter: &Type<String>,
    ) -> Result<Option<Coercion<u32, String>>, ()> {
        let identity = |ty: &Type<String>| {
            match ty {
                Type::Builtin(builtin) => Type::Builtin(builtin.pg_type()),
                Type::Catalog(_) => ty.clone(),
            }
        };
        let coercion = |steps| Ok(Some(Coercion { target: parameter.clone(), steps }));
        let Some(argument) = argument else {
            let input = CoercionStep::LiteralInput { type_name: parameter.clone() };
            return match parameter {
                Type::Catalog(domain) if self.row.domain_base(domain).is_some() => {
                    coercion(vec![input, CoercionStep::DomainCheck { domain: domain.clone() }])
                }
                _ => coercion(vec![input]),
            };
        };
        if identity(argument) == *parameter {
            return Ok(self
                .stepless
                .then(|| Coercion { target: argument.clone(), steps: Vec::new() }));
        }
        match (identity(argument), parameter) {
            (TEXT, &VARCHAR) | (VARCHAR, &TEXT) => coercion(vec![CoercionStep::Relabel(0)]),
            (base, Type::Catalog(domain))
                if self.row.domain_base(domain).as_ref() == Some(&base) =>
            {
                coercion(vec![CoercionStep::DomainCheck { domain: domain.clone() }])
            }
            _ => Err(()),
        }
    }
}

impl Context for Calls {
    type Reference = String;
    type Type = String;
    type Operator = u32;
    type Function = usize;
    type Cast = u32;
    type OperatorFamily = u32;
    type Error = ParserError;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, String>>, ParserError> {
        self.row.reference(expression)
    }

    fn callees(&mut self, call: &Function) -> Result<Vec<Callee<String>>, ParserError> {
        self.row.callees(call)
    }

    fn data_type(&self, data_type: &DataType) -> Option<Type<String>> {
        self.row.data_type(data_type)
    }

    fn domain_base(&self, handle: &String) -> Option<Type<String>> {
        self.row.domain_base(handle)
    }

    /// The declared function with the most arguments of its parameter's
    /// own type, then with the most bare literals read as `text`, `None`
    /// when no function or more than one is first.
    fn call_resolution(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<CallResolution<usize, u32, String>>, ParserError> {
        let Expr::Function(call) = expression else { return Ok(None) };
        let name = call.name.to_string();
        if name == "broken" {
            return Err(ParserError::ParserError("broken".to_string()));
        }
        if name == "varchar" {
            let cast = Coercion { target: VARCHAR, steps: Vec::new() };
            return Ok(Some(CallResolution::Coercion(cast)));
        }
        let FunctionArguments::List(list) = &call.args else { return Ok(None) };
        let mut arguments = Vec::new();
        for argument in &list.args {
            let (named, FunctionArgExpr::Expr(value)) = (match argument {
                FunctionArg::Unnamed(value) => (None, value),
                FunctionArg::ExprNamed { name: Expr::Identifier(name), arg, .. } => {
                    (Some(name.value.clone()), arg)
                }
                FunctionArg::ExprNamed { .. } => return Ok(None),
                FunctionArg::Named { name, arg, .. } => (Some(name.value.clone()), arg),
            }) else {
                return Ok(None);
            };
            let value = match value {
                Expr::Nested(nested) => nested.as_ref(),
                value => value,
            };
            let ty = match value {
                Expr::Value(_) => None,
                Expr::Cast { data_type, .. } => self.row.data_type(data_type),
                _ => return Ok(None),
            };
            arguments.push((named, ty));
        }
        let mut best: Vec<Candidate> = Vec::new();
        for (function, (declared, parameters)) in self.functions.iter().enumerate() {
            if *declared != name || parameters.len() != arguments.len() {
                continue;
            }
            let mut coercions = Vec::new();
            let mut score = (0, 0);
            for (position, (named, ty)) in arguments.iter().enumerate() {
                let parameter = match named {
                    Some(named) => parameters.iter().find(|(name, _)| name == named),
                    None => parameters.get(position),
                };
                let Some((_, parameter)) = parameter else { break };
                let Ok(coercion) = self.coercion(ty.as_ref(), parameter) else { break };
                match ty {
                    Some(_) if coercion.as_ref().is_none_or(|made| made.steps.is_empty()) => {
                        score.0 += 1;
                    }
                    None if *parameter == TEXT => score.1 += 1,
                    _ => {}
                }
                coercions.push(coercion);
            }
            if coercions.len() == arguments.len() {
                best.push((function, coercions, score));
            }
        }
        let Some(top) = best.iter().map(|(_, _, score)| *score).max() else { return Ok(None) };
        best.retain(|(_, _, score)| *score == top);
        let [(function, arguments, _)] = best.as_slice() else { return Ok(None) };
        Ok(Some(CallResolution::Function(CallCoercions {
            function: *function,
            arguments: arguments.clone(),
            parameters: None,
        })))
    }
}

fn bare_in<C: Context<Error = ParserError>>(stored: &str, context: &mut C) -> String {
    bare_literals(parse(stored), None, context).expect("the calls resolve").to_string()
}

fn assert_bare(stored: &str, written: &str) {
    let written = parse(written).to_string();
    assert_eq!(bare_in(stored, &mut Calls::new()), written, "{stored}");
    assert_eq!(bare_in(stored, &mut Calls::stepless()), written, "{stored} with no steps");
}

/// Each stored spelling is the one PostgreSQL 18.7 prints for the written
/// one.
#[test]
fn a_literal_cast_to_its_parameter_type_is_dropped() {
    for (stored, written) in [
        ("docs_text('write'::text)", "docs_text('write')"),
        ("docs_text(min_role => 'write'::text)", "docs_text(min_role => 'write')"),
        ("docs_text(min_role := 'write'::text)", "docs_text(min_role := 'write')"),
        ("docs_labelled('write'::character varying)", "docs_labelled('write')"),
        ("docs_with('write'::doc_role)", "docs_with('write')"),
        ("pair('a'::text, min_role => 'write'::text)", "pair('a', min_role => 'write')"),
        ("pick('a'::text)", "pick('a')"),
        ("docs_text('write'::text) AND owner = 'x'::text", "docs_text('write') AND owner = 'x'"),
    ] {
        assert_bare(stored, written);
    }
}

/// PostgreSQL relabels a written `text` passed as a `varchar` and a written
/// `varchar` passed as a `text`, and the written cast stays.
#[test]
fn a_relabel_over_a_literal_cast_is_dropped() {
    for (stored, written) in [
        ("docs_labelled(('write'::text)::character varying)", "docs_labelled('write'::text)"),
        (
            "docs_labelled(wanted => ('write'::text)::character varying)",
            "docs_labelled(wanted => 'write'::text)",
        ),
        ("docs_text(('write'::character varying)::text)", "docs_text('write'::character varying)"),
    ] {
        assert_bare(stored, written);
    }
}

/// PostgreSQL 18.7 stores `docs_tagged('write'::doc_tag)` with a cast to the
/// type under the domain.
#[test]
fn a_literal_cast_to_a_domain_parameter_keeps_the_domain_cast_alone() {
    assert_bare("docs_tagged(('write'::text)::doc_tag)", "docs_tagged('write'::doc_tag)");
}

/// A cast picking another overload than the bare literal does, one whose
/// modifier may cut the literal, one to another type than the parameter's
/// and a domain's checks stay, as do casts of a call nothing resolves or
/// one written as a cast.
#[test]
fn casts_changing_the_function_or_the_value_are_kept() {
    for kept in [
        "pick('a'::character varying)",
        "docs_labelled('write'::character varying(3))",
        "docs_with(('write'::text)::doc_role)",
        "docs_tagged('write'::doc_tag)",
        "docs_text(owner::text)",
        "nowhere('write'::text)",
        "varchar('write'::text)",
        "count(*)",
    ] {
        assert_bare(kept, kept);
    }
}

#[test]
fn a_context_resolving_no_call_keeps_every_cast() {
    let stored = "docs_text(min_role => 'write'::text)";
    assert_eq!(bare_in(stored, &mut Ctx::with_columns(Vec::new())), parse(stored).to_string());
}

#[test]
fn a_call_the_context_fails_to_resolve_fails_the_rewrite() {
    assert_eq!(
        bare_literals(parse("broken('write'::text)"), None, &mut Calls::new()),
        Err(ParserError::ParserError("broken".to_string()))
    );
}

/// The calls of [`Calls`] as a condition's comparison asks for them.
struct Known(Calls);

impl Context for Known {
    type Reference = String;
    type Type = String;
    type Operator = u32;
    type Function = usize;
    type Cast = u32;
    type OperatorFamily = u32;
    type Error = Infallible;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, String>>, Infallible> {
        Ok(self.0.reference(expression).expect("the reference reads"))
    }

    fn callees(&mut self, call: &Function) -> Result<Vec<Callee<String>>, Infallible> {
        Ok(self.0.callees(call).expect("the callees read"))
    }

    fn data_type(&self, data_type: &DataType) -> Option<Type<String>> {
        self.0.data_type(data_type)
    }

    fn call_resolution(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<CallResolution<usize, u32, String>>, Infallible> {
        Ok(self.0.call_resolution(expression).expect("the call reads"))
    }
}

/// Columns named alike by the condition and the filter, with a catalog
/// resolving the calls of [`Calls`] where `catalog` holds.
struct Row {
    catalog: bool,
}

impl Columns for Row {
    type Tested = String;
    type Error = Infallible;

    fn is_set_within(&self, narrower: &Expr, wider: &Expr) -> Result<bool, Infallible> {
        Ok(narrower == wider)
    }

    fn tested(&self, column: &Expr) -> Option<String> {
        Some(column.to_string())
    }

    fn tests(&self, column: &Expr, tested: &String) -> bool {
        column.to_string() == *tested
    }

    fn call_context(&self) -> Option<impl Context<Error = Infallible>> {
        self.catalog.then(|| Known(Calls::new()))
    }
}

/// Whether `clause` implies `condition` and the other way round.
fn implied_both_ways(catalog: bool, condition: &str, clause: &str) -> [bool; 2] {
    let row = Row { catalog };
    let (condition, clause) = (parse(condition), parse(clause));
    [(&clause, &condition), (&condition, &clause)].map(|(clause, condition)| {
        let Ok(implied) = clause_implies(&row, clause, &Condition::new(&row, condition), &[]);
        implied
    })
}

#[test]
fn a_condition_is_stated_by_its_calls_with_bare_literal_arguments() {
    for (stored, written) in [
        ("(SELECT docs_text('write'::text) AS docs_text)", "(SELECT docs_text('write'))"),
        ("docs_text(min_role => 'write'::text)", "docs_text(min_role => 'write')"),
        ("NOT docs_labelled('write'::character varying)", "NOT docs_labelled('write')"),
        ("docs_with('write'::doc_role)", "docs_with('write')"),
        ("pick('a'::text)", "pick('a')"),
        (
            "owner IN (SELECT docs_text.owner FROM docs_text('a'::text) docs_text(owner))",
            "owner IN (SELECT * FROM docs_text('a'))",
        ),
        (
            "NOT (owner IN (SELECT docs_text.owner FROM docs_text('a'::text) docs_text(owner)))",
            "NOT (owner IN (SELECT * FROM docs_text('a')))",
        ),
        (
            "(owner, docs_text('a'::text)) IN (SELECT * FROM pair('a', 'b'))",
            "(owner, docs_text('a')) IN (SELECT * FROM pair('a', 'b'))",
        ),
    ] {
        assert_eq!(implied_both_ways(true, stored, written), [true; 2], "{stored} / {written}");
        assert_eq!(implied_both_ways(false, stored, written), [false; 2], "{stored} / {written}");
    }
}

/// On PostgreSQL 18.7 `pick('a')` runs the `text` overload and
/// `pick('a'::varchar)` the other, and `docs_labelled` reads
/// `'write'::varchar(3)` as `wri`.
#[test]
fn a_call_running_another_function_or_reading_another_value_states_no_condition() {
    for (stored, written) in [
        ("pick('a'::character varying)", "pick('a')"),
        ("pick('a'::character varying)", "pick('a'::text)"),
        ("docs_labelled('write'::character varying(3))", "docs_labelled('write')"),
        ("docs_text('write'::text)", "docs_text('read')"),
        ("nowhere('write'::text)", "nowhere('write')"),
        (
            "owner IN (SELECT * FROM pick('a'::character varying))",
            "owner IN (SELECT * FROM pick('a'))",
        ),
    ] {
        assert_eq!(implied_both_ways(true, stored, written), [false; 2], "{stored} / {written}");
    }
}
