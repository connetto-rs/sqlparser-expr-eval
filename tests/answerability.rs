//! Whether a rule settles for every binding of the references it reads.

extern crate alloc;

use alloc::collections::BTreeSet;

use sqlparser::{
    ast::{Expr, Function},
    dialect::{GenericDialect, PostgreSqlDialect},
    parser::Parser,
};
use sqlparser_expr_eval::{
    Answerability, Builtin, Callee, CalleeKind, Context, EvalDialect, Evaluation, Guarantees,
    NullInput, NullResult, PostgreSqlOptions, Raises, Resolved, Type, Unlisted, Values, Volatility,
    answerability, evaluate,
    sql_values::postgres::{BuiltinType, PgArray, PgNumeric, PgValue},
};

const FOLDING: usize = 1;
const OPAQUE: usize = 2;

/// A rule's scope, each reference declared by type or bound to one value.
struct Rule {
    references: Vec<(&'static str, BuiltinType, bool)>,
    binding: Option<Vec<(&'static str, Option<PgValue>)>>,
}

impl Rule {
    fn declared(references: &[(&'static str, BuiltinType, bool)]) -> Self {
        Self { references: references.to_vec(), binding: None }
    }

    fn bound(&self, binding: Vec<(&'static str, Option<PgValue>)>) -> Self {
        Self { references: self.references.clone(), binding: Some(binding) }
    }
}

impl Context for Rule {
    type Type = core::convert::Infallible;
    type Reference = String;
    type Operator = core::convert::Infallible;
    type Function = core::convert::Infallible;
    type Cast = core::convert::Infallible;
    type OperatorFamily = core::convert::Infallible;
    type Error = core::convert::Infallible;

    fn reference(&mut self, expression: &Expr) -> Result<Option<Resolved<String>>, Self::Error> {
        let Expr::Identifier(identifier) = expression else { return Ok(None) };
        let Some(&(name, ty, nullable)) =
            self.references.iter().find(|(name, ..)| *name == identifier.value)
        else {
            return Ok(None);
        };
        let ty = Type::Builtin(ty);
        let evaluation = match &self.binding {
            None => Evaluation::new(ty, nullable, Raises::Never, Values::Unlisted(Unlisted::any())),
            Some(binding) => {
                match binding.iter().find(|(bound, _)| *bound == name) {
                    Some((_, Some(value))) => Evaluation::known(value.clone(), ty),
                    _ => Evaluation::null(ty),
                }
            }
        };
        Ok(Some(Resolved { reference: name.to_string(), evaluation }))
    }

    fn callees(&mut self, call: &Function) -> Result<Vec<Callee>, Self::Error> {
        let name = call.name.to_string();
        let Some((_, builtin, returns, null_input)) =
            CALLEES.iter().find(|(callee, ..)| *callee == name)
        else {
            return Ok(Vec::new());
        };
        let token = match name.as_str() {
            "folding" | "lenient_folding" => FOLDING,
            "opaque" | "babs" => OPAQUE,
            _ => 0,
        };
        let kind = if name == "total" { CalleeKind::Aggregate } else { CalleeKind::Normal };
        Ok(returns
            .iter()
            .map(|returns| {
                let null_input = match null_input {
                    Some(positions) => NullInput::CalledOnNull(positions.to_vec()),
                    None => NullInput::Strict,
                };
                Callee::new(
                    *builtin,
                    null_input,
                    NullResult::OnlyOnNullInput,
                    Volatility::Immutable,
                    kind,
                    Type::Builtin(*returns),
                    false,
                    true,
                    false,
                    token,
                )
                .with_body_folds(token == FOLDING)
            })
            .collect())
    }

    fn evaluate_body(
        &mut self,
        callee: &Callee,
        arguments: &[Evaluation],
    ) -> Result<Option<Evaluation>, Self::Error> {
        if callee.token != FOLDING && callee.token != OPAQUE {
            return Ok(None);
        }
        let [argument] = arguments else { return Ok(None) };
        let numeric = Type::Builtin(NUMERIC);
        Ok(if argument.is_always_null() {
            Some(Evaluation::null(numeric))
        } else if argument.constant().is_some() {
            Some(Evaluation::known(PgValue::Numeric(PgNumeric::from(1)), numeric))
        } else {
            // An opaque body reads without values as any number.
            (callee.token == OPAQUE).then(|| {
                Evaluation::new(numeric, false, Raises::Never, Values::Unlisted(Unlisted::any()))
            })
        })
    }
}

type Overloads = (&'static str, Option<Builtin>, &'static [BuiltinType], Option<&'static [usize]>);

const NUMERIC: BuiltinType = BuiltinType::Numeric(None);
const FLOAT: BuiltinType = BuiltinType::DoublePrecision;

const CALLEES: &[Overloads] = &[
    ("abs", Some(Builtin::Abs), &[FLOAT, NUMERIC], None),
    ("nabs", Some(Builtin::Abs), &[NUMERIC], None),
    ("ceil", Some(Builtin::Ceil), &[FLOAT, NUMERIC], None),
    ("floor", Some(Builtin::Floor), &[FLOAT], None),
    ("nceil", Some(Builtin::Ceil), &[NUMERIC], None),
    ("nfloor", Some(Builtin::Floor), &[NUMERIC], None),
    ("sqrt", Some(Builtin::Sqrt), &[FLOAT], None),
    ("round", Some(Builtin::Round), &[NUMERIC, FLOAT], None),
    ("fround", Some(Builtin::Round), &[FLOAT], None),
    ("trunc", Some(Builtin::Trunc), &[NUMERIC], None),
    ("sign", Some(Builtin::Sign), &[NUMERIC], None),
    ("fsign", Some(Builtin::Sign), &[FLOAT], None),
    ("mod", Some(Builtin::Mod), &[NUMERIC], None),
    ("length", Some(Builtin::Length), &[BuiltinType::Integer], None),
    ("octet_length", Some(Builtin::OctetLength), &[BuiltinType::Integer], None),
    ("btrim", Some(Builtin::Btrim), &[BuiltinType::Text], None),
    ("upper", Some(Builtin::Upper), &[BuiltinType::Text], None),
    ("concat", Some(Builtin::Concat), &[BuiltinType::Text], Some(&[])),
    ("concat_ws", Some(Builtin::ConcatWs), &[BuiltinType::Text], Some(&[0])),
    ("string_to_array", Some(Builtin::StringToArray), &[BuiltinType::TextArray], Some(&[0])),
    ("num_nonnulls", Some(Builtin::NumNonnulls), &[BuiltinType::Integer], Some(&[])),
    ("num_nulls", Some(Builtin::NumNulls), &[BuiltinType::Integer], Some(&[])),
    ("left", Some(Builtin::Left), &[BuiltinType::Text], None),
    ("right", Some(Builtin::Right), &[BuiltinType::Text], None),
    ("substr", Some(Builtin::Substring), &[BuiltinType::Text], None),
    ("strpos", Some(Builtin::Strpos), &[BuiltinType::Integer], None),
    ("starts_with", Some(Builtin::StartsWith), &[BuiltinType::Boolean], None),
    ("replace", Some(Builtin::Replace), &[BuiltinType::Text], None),
    ("folding", None, &[NUMERIC], None),
    ("opaque", None, &[NUMERIC], None),
    ("lenient_folding", None, &[NUMERIC], Some(&[0])),
    ("iabs", Some(Builtin::Abs), &[BuiltinType::Integer], None),
    ("babs", Some(Builtin::Abs), &[NUMERIC], None),
    ("labs", Some(Builtin::Abs), &[NUMERIC], Some(&[])),
    ("cardinality", Some(Builtin::Cardinality), &[BuiltinType::Integer], None),
    ("twice", None, &[NUMERIC, FLOAT], None),
    ("total", None, &[NUMERIC], None),
];

fn parse(sql: &str) -> Expr {
    Parser::new(&PostgreSqlDialect {}).try_with_sql(sql).unwrap().parse_expr().unwrap()
}

/// The nodes `sql` answers open at under `dialect`, written back, none when
/// it is definite.
fn open_under<D: EvalDialect>(sql: &str, dialect: &D, options: &D::Options) -> Vec<String> {
    let expression = parse(sql);
    let Ok(answer) = answerability(&expression, dialect, options, &mut scope(), &Guarantees::new());
    match answer {
        Answerability::Definite => Vec::new(),
        Answerability::Open(nodes) => nodes.iter().map(ToString::to_string).collect(),
    }
}

fn answer<'expression>(
    expression: &'expression Expr,
    rule: &mut Rule,
) -> Answerability<'expression> {
    let Ok(answer) = answerability(
        expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        rule,
        &Guarantees::new(),
    );
    answer
}

/// The nodes `sql` answers open at, written back, none when it is definite.
fn open_at(sql: &str, rule: &mut Rule) -> Vec<String> {
    let expression = parse(sql);
    match answer(&expression, rule) {
        Answerability::Definite => Vec::new(),
        Answerability::Open(nodes) => nodes.iter().map(ToString::to_string).collect(),
    }
}

fn settles(expression: &Expr, rule: &mut Rule) -> bool {
    let Ok(evaluation) = evaluate(
        expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        rule,
        &Guarantees::new(),
    );
    evaluation.constant().is_some() || evaluation.is_always_null() || evaluation.always_raises()
}

fn float(value: f64) -> PgValue {
    PgValue::Float8(value.into())
}

fn numeric(value: &str) -> PgValue {
    PgValue::Numeric(PgNumeric::parse(value).unwrap())
}

fn masses() -> Rule {
    Rule::declared(&[
        ("mass", FLOAT, false),
        ("previous_mass", FLOAT, false),
        ("yield", NUMERIC, false),
    ])
}

/// A reference of each type the forms below read.
fn scope() -> Rule {
    Rule::declared(&[
        ("mass", FLOAT, false),
        ("yield", NUMERIC, false),
        ("count", BuiltinType::Integer, false),
        ("label", BuiltinType::Text, false),
        ("tags", BuiltinType::TextArray, false),
        ("x", NUMERIC, true),
    ])
}

const REQUESTED: [(&str, &[&str]); 10] = [
    ("abs(mass - previous_mass) < 0.1", &[]),
    ("ceil(mass) = 2", &[]),
    ("ceil(yield) = 3", &[]),
    ("nceil(yield) = 3", &[]),
    ("nfloor(yield) = 2", &[]),
    ("1 / (mass - 1.25) > 0", &[]),
    ("mass::text = '1.25'", &["mass::TEXT"]),
    ("mass > (SELECT 1)", &["(SELECT 1)"]),
    ("CASE WHEN mass > 1 THEN mass::text ELSE 'light' END = 'light'", &["mass::TEXT"]),
    ("mass::text IS NOT NULL", &[]),
];

#[test]
fn the_requested_rules_answer_where_they_stay_open() {
    for (sql, open) in REQUESTED {
        assert_eq!(open_at(sql, &mut masses()), open, "{sql}");
    }
}

#[test]
fn a_definite_rule_settles_and_an_open_one_does_not_for_some_binding() {
    let masses_of = [float(0.5), float(1.2), float(1.25), float(2.0), float(3.5)];
    let yields = [numeric("2.5"), numeric("-1"), numeric("0")];
    for (sql, open) in REQUESTED {
        let expression = parse(sql);
        let mut unsettled = false;
        for mass in &masses_of {
            for previous_mass in &masses_of {
                for yield_value in &yields {
                    let binding = vec![
                        ("mass", Some(mass.clone())),
                        ("previous_mass", Some(previous_mass.clone())),
                        ("yield", Some(yield_value.clone())),
                    ];
                    unsettled |= !settles(&expression, &mut masses().bound(binding));
                }
            }
        }
        assert_eq!(unsettled, !open.is_empty(), "{sql}");
    }
}

#[test]
fn a_nullable_reference_settles_where_its_null_is_handled() {
    let mut nullable = Rule::declared(&[("x", NUMERIC, true)]);
    for sql in [
        "x IS NULL",
        "x > 1",
        "x IS NULL OR x > 1",
        "coalesce(x, 0) > 1",
        "CASE WHEN x IS NULL THEN false ELSE x > 1 END",
    ] {
        assert_eq!(open_at(sql, &mut nullable), Vec::<String>::new(), "{sql}");
    }
    assert_eq!(open_at("x::text IS NOT NULL", &mut nullable), Vec::<String>::new());
    let mut nullable_float = Rule::declared(&[("x", FLOAT, true)]);
    assert_eq!(open_at("x::text IS NOT NULL", &mut nullable_float), ["x::TEXT"]);
    let mut float = Rule::declared(&[("x", FLOAT, false)]);
    assert_eq!(open_at("x::text IS NOT NULL", &mut float), Vec::<String>::new());
}

#[test]
fn a_row_comparison_settles_where_each_field_comparison_does() {
    for sql in [
        "(mass, count) = (1.5, 2)",
        "ROW(count, label) <> ROW(3, 'a')",
        "(count, label) IS DISTINCT FROM (2, 'b')",
        "(count, label) IS NOT DISTINCT FROM (3, label)",
        "(mass, count) = (1.5, 2, 3)",
    ] {
        assert_eq!(open_at(sql, &mut scope()), Vec::<String>::new(), "{sql}");
    }
    assert_eq!(open_at("(mass, count) = (opaque(mass), 2)", &mut scope()), ["opaque(mass)"]);
}

#[test]
fn a_callee_settles_only_where_the_context_declares_its_body_folds() {
    assert_eq!(open_at("folding(mass) > 2", &mut masses()), Vec::<String>::new());
    assert_eq!(open_at("opaque(mass) > 2", &mut masses()), ["opaque(mass)"]);
}

#[test]
fn a_form_the_crate_cannot_vouch_for_answers_open_at_itself() {
    for (sql, open) in [
        ("mass ^ 2 > 1", &["mass ^ 2"][..]),
        ("LOCALTIMESTAMP", &["LOCALTIMESTAMP"]),
        ("localtimestamp(2)", &["localtimestamp(2)"]),
        ("sum(mass) OVER ()", &["sum(mass) OVER ()"]),
        ("count(*)", &["count(*)"]),
        ("unnamed(mass) > 1", &["unnamed(mass)"]),
        ("total(yield) > 1", &["total(yield)"]),
        ("twice(mass) > 1", &["twice(mass)"]),
        ("cardinality(tags) > 1", &["cardinality(tags)"]),
        ("CAST(label AS TEXT[])", &["CAST(label AS TEXT[])"]),
        ("mass::molecule", &["mass::molecule"]),
        ("label::date", &["label::DATE"]),
    ] {
        assert_eq!(open_at(sql, &mut scope()), open, "{sql}");
    }
}

#[test]
fn a_builtin_settles_only_where_its_fold_reads_every_binding() {
    for sql in ["iabs(count) > 1", "+yield > 1", "lenient_folding(yield) > 1"] {
        assert_eq!(open_at(sql, &mut scope()), Vec::<String>::new(), "{sql}");
    }
    // The context evaluates the body without vouching that it folds.
    assert_eq!(open_at("babs(yield) > 1", &mut scope()), ["babs(yield)"]);
    // A `NULL` argument reaches a fold that reads none, or a body that raises.
    assert_eq!(open_at("labs(x) > 1", &mut scope()), ["labs(x)"]);
    assert_eq!(open_at("lenient_folding(x) > 1", &mut scope()), ["lenient_folding(x)"]);
}

#[test]
fn a_branch_no_binding_reaches_leaves_the_case_settled() {
    let sql = "CASE WHEN mass IS NOT NULL THEN mass WHEN mass > 1 THEN length(mass::text) END > 1";
    assert_eq!(open_at(sql, &mut scope()), Vec::<String>::new());
    let reached = "CASE WHEN mass > 1 THEN mass WHEN mass > 0 THEN length(mass::text) END > 1";
    assert_eq!(open_at(reached, &mut scope()), ["mass::TEXT"]);
}

#[test]
fn an_equality_to_null_settles_as_a_null_test_where_the_setting_rewrites_it() {
    let mut options = PostgreSqlOptions::default();
    options.transform_null_equals = true;
    assert_eq!(open_under("x::text = NULL", &PostgreSqlDialect {}, &options), Vec::<String>::new());
}

/// A dialect that recognises PostgreSQL's named calls and vouches for no fold.
struct Recognising;

impl EvalDialect for Recognising {
    type Options = ();

    fn named_call<C: Context>(
        &self,
        name: &str,
        arguments: &[Evaluation<C::Type>],
        options: &(),
        context: &C,
    ) -> Option<Evaluation<C::Type>> {
        let () = options;
        PostgreSqlDialect {}.named_call(name, arguments, &PostgreSqlOptions::default(), context)
    }
}

#[test]
fn a_dialect_vouching_for_no_fold_answers_every_operator_open() {
    for (sql, open) in [
        ("mass + 1 > 2", "mass + 1"),
        ("mass = 1", "mass = 1"),
        ("label || 'a' = 'b'", "label || 'a'"),
        ("CAST(label AS INT) = 1", "CAST(label AS INT)"),
    ] {
        assert_eq!(open_under(sql, &GenericDialect {}, &()), [open], "{sql}");
    }
    assert_eq!(
        open_under("coalesce(yield, 1)", &PostgreSqlDialect {}, &PostgreSqlOptions::default()),
        Vec::<String>::new()
    );
    assert_eq!(open_under("coalesce(yield, 1)", &Recognising, &()), ["coalesce(yield, 1)"]);
}

/// A deterministic xorshift generator.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, bound: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(bound).unwrap()).unwrap()
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

const REFERENCES: &[(&str, BuiltinType, bool)] = &[
    ("s", BuiltinType::Smallint, false),
    ("i", BuiltinType::Integer, false),
    ("b", BuiltinType::Bigint, false),
    ("n", NUMERIC, false),
    ("f", FLOAT, false),
    ("t", BuiltinType::Text, false),
    ("p", BuiltinType::Boolean, false),
    ("i0", BuiltinType::Integer, true),
    ("n0", NUMERIC, true),
    ("f0", FLOAT, true),
    ("t0", BuiltinType::Text, true),
    ("p0", BuiltinType::Boolean, true),
];

fn corpus(ty: BuiltinType) -> Vec<PgValue> {
    let integers = |values: &[i64]| values.iter().map(|value| PgValue::Integer(*value)).collect();
    match ty {
        BuiltinType::Smallint => integers(&[-32768, -1, 0, 1, 2, 32767]),
        BuiltinType::Integer => {
            integers(&[i64::from(i32::MIN), -7, -1, 0, 1, 2, 3, 10, i64::from(i32::MAX)])
        }
        BuiltinType::Bigint => integers(&[i64::MIN, -1, 0, 1, 2, i64::MAX]),
        BuiltinType::Numeric(_) => {
            ["0", "1", "-1", "1.25", "2.5", "-2.5", "0.1", "-0.0001", "NaN", "123456789.987654321"]
                .iter()
                .map(|value| numeric(value))
                .collect()
        }
        BuiltinType::DoublePrecision => {
            [
                0.0,
                -0.0,
                1.25,
                1.2,
                -3.5,
                0.5,
                2.0,
                1e308,
                -1e308,
                f64::INFINITY,
                f64::NEG_INFINITY,
                f64::NAN,
                5e-324,
            ]
            .iter()
            .map(|value| float(*value))
            .collect()
        }
        BuiltinType::Text => {
            ["", "a", "A", "light", "1.25", "true", " x ", "ä", "2", "a,b"]
                .iter()
                .map(|value| PgValue::Text((*value).to_string()))
                .collect()
        }
        BuiltinType::Boolean => vec![PgValue::Boolean(true), PgValue::Boolean(false)],
        _ => Vec::new(),
    }
}

/// The type family an expression the generator writes evaluates to.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Int,
    Numeric,
    Float,
    Text,
    Bool,
}

const KINDS: [Kind; 5] = [Kind::Int, Kind::Numeric, Kind::Float, Kind::Text, Kind::Bool];

impl Kind {
    fn of(ty: BuiltinType) -> Self {
        match ty {
            BuiltinType::Smallint | BuiltinType::Integer | BuiltinType::Bigint => Self::Int,
            BuiltinType::Numeric(_) => Self::Numeric,
            BuiltinType::DoublePrecision => Self::Float,
            BuiltinType::Boolean => Self::Bool,
            _ => Self::Text,
        }
    }

    fn literals(self) -> &'static [&'static str] {
        match self {
            Self::Int => &["0", "1", "2", "-3", "2147483647", "(SELECT 1)"],
            Self::Numeric => &["0.1", "1.25", "1e3", "-2.5"],
            Self::Float => &["1.5::float8", "'-0'::float8", "'1e308'::float8"],
            Self::Text => &["'a'", "'1.25'", "'true'", "''"],
            Self::Bool => &["TRUE", "FALSE"],
        }
    }

    fn types(self) -> &'static [&'static str] {
        match self {
            Self::Int => &["integer", "smallint", "bigint"],
            Self::Numeric => &["numeric", "numeric(5,2)"],
            Self::Float => &["double precision"],
            Self::Text => &["text", "varchar(3)"],
            Self::Bool => &["boolean"],
        }
    }

    fn number(self) -> bool {
        matches!(self, Self::Int | Self::Numeric | Self::Float)
    }
}

/// The calls of the fixture's callees, each with its argument kinds.
const CALLS: &[(&str, &[Kind], Kind)] = &[
    ("abs", &[Kind::Float], Kind::Float),
    ("nabs", &[Kind::Numeric], Kind::Numeric),
    ("ceil", &[Kind::Float], Kind::Float),
    ("floor", &[Kind::Float], Kind::Float),
    ("sqrt", &[Kind::Float], Kind::Float),
    ("fround", &[Kind::Float], Kind::Float),
    ("fsign", &[Kind::Float], Kind::Float),
    ("round", &[Kind::Numeric], Kind::Numeric),
    ("round", &[Kind::Numeric, Kind::Int], Kind::Numeric),
    ("trunc", &[Kind::Numeric], Kind::Numeric),
    ("trunc", &[Kind::Numeric, Kind::Int], Kind::Numeric),
    ("sign", &[Kind::Numeric], Kind::Numeric),
    ("mod", &[Kind::Numeric, Kind::Numeric], Kind::Numeric),
    ("folding", &[Kind::Numeric], Kind::Numeric),
    ("opaque", &[Kind::Numeric], Kind::Numeric),
    ("lenient_folding", &[Kind::Numeric], Kind::Numeric),
    ("labs", &[Kind::Numeric], Kind::Numeric),
    ("iabs", &[Kind::Int], Kind::Int),
    ("length", &[Kind::Text], Kind::Int),
    ("octet_length", &[Kind::Text], Kind::Int),
    ("strpos", &[Kind::Text, Kind::Text], Kind::Int),
    ("btrim", &[Kind::Text], Kind::Text),
    ("btrim", &[Kind::Text, Kind::Text], Kind::Text),
    ("upper", &[Kind::Text], Kind::Text),
    ("left", &[Kind::Text, Kind::Int], Kind::Text),
    ("right", &[Kind::Text, Kind::Int], Kind::Text),
    ("substr", &[Kind::Text, Kind::Int], Kind::Text),
    ("substr", &[Kind::Text, Kind::Int, Kind::Int], Kind::Text),
    ("replace", &[Kind::Text, Kind::Text, Kind::Text], Kind::Text),
    ("concat", &[Kind::Text, Kind::Int], Kind::Text),
    ("concat_ws", &[Kind::Text, Kind::Numeric, Kind::Bool], Kind::Text),
    ("starts_with", &[Kind::Text, Kind::Text], Kind::Bool),
];

/// A random expression of `kind` over `REFERENCES` no deeper than `depth`.
fn generate(random: &mut Random, depth: usize, kind: Kind) -> String {
    if depth == 0 || random.below(4) == 0 {
        let references: Vec<&str> = REFERENCES
            .iter()
            .filter(|(_, ty, _)| Kind::of(*ty) == kind)
            .map(|(name, ..)| *name)
            .collect();
        return match random.below(8) {
            0 => "NULL".to_string(),
            1..=3 => (*random.pick(kind.literals())).to_string(),
            _ => (*random.pick(&references)).to_string(),
        };
    }
    let depth = depth - 1;
    let any = |random: &mut Random| {
        let kind = *random.pick(&KINDS);
        (kind, generate(random, depth, kind))
    };
    match random.below(9) {
        0 => {
            let condition = generate(random, depth, Kind::Bool);
            let result = generate(random, depth, kind);
            let otherwise = generate(random, depth, kind);
            if random.below(2) == 0 {
                format!("(CASE WHEN {condition} THEN {result} ELSE {otherwise} END)")
            } else {
                let (operand_kind, operand) = any(random);
                let when = generate(random, depth, operand_kind);
                format!("(CASE {operand} WHEN {when} THEN {result} ELSE {otherwise} END)")
            }
        }
        1 => {
            let (from, value) = any(random);
            let castable = kind == Kind::Text
                || from == Kind::Text
                || from == kind
                || (kind.number() && from.number());
            let value = if castable { value } else { generate(random, depth, Kind::Text) };
            format!("CAST(({value}) AS {})", random.pick(kind.types()))
        }
        2 => {
            let calls: Vec<_> = CALLS.iter().filter(|(.., returns)| *returns == kind).collect();
            let (name, arguments, _) = **random.pick(&calls);
            let arguments: Vec<String> =
                arguments.iter().map(|argument| generate(random, depth, *argument)).collect();
            format!("{name}({})", arguments.join(", "))
        }
        3 if kind != Kind::Bool => {
            let name = random.pick(&["coalesce", "nullif", "greatest", "least"]);
            let (left, right) = (generate(random, depth, kind), generate(random, depth, kind));
            format!("{name}({left}, {right})")
        }
        _ => {
            match kind {
                Kind::Int | Kind::Numeric | Kind::Float => {
                    let operators: &[&str] = if kind == Kind::Float {
                        &["+", "-", "*", "/"]
                    } else {
                        &["+", "-", "*", "/", "%"]
                    };
                    if random.below(5) == 0 {
                        return format!("-({})", generate(random, depth, kind));
                    }
                    let (left, right) =
                        (generate(random, depth, kind), generate(random, depth, kind));
                    format!("({left} {} {right})", random.pick(operators))
                }
                Kind::Text => {
                    let (_, right) = any(random);
                    format!("({} || {right})", generate(random, depth, Kind::Text))
                }
                Kind::Bool => condition(random, depth),
            }
        }
    }
}

/// A random `boolean` operator expression no deeper than `depth`.
fn condition(random: &mut Random, depth: usize) -> String {
    let bool = |random: &mut Random| generate(random, depth, Kind::Bool);
    let kind = *random.pick(&KINDS);
    let operand = |random: &mut Random| generate(random, depth, kind);
    match random.below(8) {
        0 => format!("NOT ({})", bool(random)),
        1 => format!("({} {} {})", bool(random), random.pick(&["AND", "OR"]), bool(random)),
        2 => {
            let test = random.pick(&["IS NULL", "IS NOT NULL"]);
            format!("(({}) {test})", operand(random))
        }
        3 => {
            let test = random.pick(&["IS TRUE", "IS NOT FALSE", "IS UNKNOWN"]);
            format!("(({}) {test})", bool(random))
        }
        4 => {
            let (value, low, high) = (operand(random), operand(random), operand(random));
            format!("(({value}) BETWEEN ({low}) AND ({high}))")
        }
        5 => {
            let (value, first, second) = (operand(random), operand(random), operand(random));
            format!("(({value}) IN ({first}, {second}))")
        }
        6 => format!("(({}) IS DISTINCT FROM ({}))", operand(random), operand(random)),
        _ => {
            let operators: &[&str] =
                if kind == Kind::Bool { &["=", "<>"] } else { &["=", "<>", "<", "<=", ">", ">="] };
            format!("({} {} {})", operand(random), random.pick(operators), operand(random))
        }
    }
}

/// The references `sql` names.
fn named(sql: &str) -> BTreeSet<&'static str> {
    sql.split(|character: char| !(character.is_ascii_alphanumeric() || character == '_'))
        .filter_map(|word| REFERENCES.iter().find(|(name, ..)| *name == word))
        .map(|(name, ..)| *name)
        .collect()
}

#[test]
fn a_definite_answer_settles_every_sampled_binding() {
    let mut random = Random(0x9E37_79B9_7F4A_7C15);
    let declared = Rule::declared(REFERENCES);
    for _ in 0..6000 {
        let sql = generate(&mut random, 4, Kind::Bool);
        let Ok(expression) = Parser::new(&PostgreSqlDialect {})
            .try_with_sql(&sql)
            .and_then(|mut parser| parser.parse_expr())
        else {
            continue;
        };
        if answer(&expression, &mut Rule::declared(REFERENCES)) != Answerability::Definite {
            continue;
        }
        let names = named(&sql);
        for _ in 0..24 {
            let binding: Vec<(&'static str, Option<PgValue>)> = names
                .iter()
                .map(|name| {
                    let (_, ty, nullable) =
                        REFERENCES.iter().find(|(reference, ..)| reference == name).unwrap();
                    let value = if *nullable && random.below(4) == 0 {
                        None
                    } else {
                        Some(random.pick(&corpus(*ty)).clone())
                    };
                    (*name, value)
                })
                .collect();
            assert!(
                settles(&expression, &mut declared.bound(binding.clone())),
                "{sql} under {binding:?}"
            );
        }
    }
}

#[test]
fn null_counts_settle_over_nullable_arguments() {
    let mut rule =
        Rule::declared(&[("t", BuiltinType::Text, true), ("i", BuiltinType::Integer, true)]);
    for sql in ["num_nonnulls(t, i)", "num_nulls(t, i)"] {
        assert_eq!(open_at(sql, &mut rule), Vec::<String>::new(), "{sql}");
    }
    let expression = parse("num_nonnulls(t, i)");
    let mut bound = rule.bound(vec![("t", Some(PgValue::Text("a".into()))), ("i", None)]);
    let Ok(evaluation) = evaluate(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut bound,
        &Guarantees::new(),
    );
    assert_eq!(evaluation.constant(), Some(&PgValue::Integer(1)));
}

#[test]
fn string_to_array_settles_over_a_constant_delimiter() {
    let mut rule = Rule::declared(&[("t", BuiltinType::Text, false)]);
    assert_eq!(open_at("string_to_array(t, ',')", &mut rule), Vec::<String>::new());
    let expression = parse("string_to_array(t, ',')");
    let mut bound = rule.bound(vec![("t", Some(PgValue::Text("a,b".into())))]);
    let Ok(evaluation) = evaluate(
        &expression,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        &mut bound,
        &Guarantees::new(),
    );
    let elements = vec![Some(PgValue::Text("a".into())), Some(PgValue::Text("b".into()))];
    assert_eq!(evaluation.constant(), Some(&PgValue::Array(PgArray::new(elements))));
}
