//! Casts PostgreSQL stores on string literal operands and arguments, dropped
//! where PostgreSQL reads the bare literal alike.
//!
//! Each stored spelling is the one PostgreSQL 18.7 prints for the written one.

use sql_values::postgres::{BuiltinType, CharLength, IntervalTypmod};
use sqlparser::{
    ast::{BinaryOperator, DataType, Expr, Function, Value},
    parser::ParserError,
};
use sqlparser_expr_eval::{
    Callee, Coercion, CoercionStep, Context, OperatorCoercions, QuantifiedCoercions,
    QuantifiedElements, Resolved, Type, bare_literals,
};

#[expect(dead_code, reason = "the operands read no built-in callee")]
mod common;

use common::{Ctx, column, parse};

type Resolution = OperatorCoercions<usize, u32, String>;

/// A side of a declared operator.
#[derive(Clone, Copy, PartialEq)]
enum Input {
    /// PostgreSQL's `anynonarray`.
    NonArray,
    Of(BuiltinType),
}

/// How a context answers for an operand passed unconverted, and for an
/// expression it was not given.
#[derive(Clone, Copy, PartialEq)]
enum Answer {
    /// No coercion.
    None,
    /// A coercion with no steps.
    Stepless,
    /// Each expression as it was first asked about.
    Stored,
}

/// A row and the operators `pg_operator` declares over its types.
struct Operators {
    row: Ctx,
    declared: Vec<(&'static str, Input, Input, BuiltinType)>,
    answer: Answer,
    first: Option<Resolution>,
}

impl Operators {
    fn new(answer: Answer) -> Self {
        use BuiltinType as Ty;
        use Input::{NonArray, Of};
        let builtin = |name: &str, ty| (name.to_string(), column(Type::Builtin(ty), true));
        let mut row = Ctx::with_columns(vec![
            builtin("t", Ty::Text),
            builtin("v", Ty::Varchar(CharLength::new(10))),
            builtin("c", Ty::Bpchar(CharLength::new(3))),
            builtin("na", Ty::Name),
            builtin("i", Ty::Integer),
            builtin("n", Ty::Numeric(None)),
            builtin("d", Ty::Date),
            builtin("ts", Ty::Timestamp(None)),
            builtin("j", Ty::Jsonb),
            builtin("arr", Ty::TextArray),
            ("e".to_string(), column(Type::Catalog("mood".to_string()), true)),
        ]);
        row.types.push(("mood".to_string(), Type::Catalog("mood".to_string())));
        Self {
            row,
            declared: vec![
                ("||", Of(Ty::Text), Of(Ty::Text), Ty::Text),
                ("||", NonArray, Of(Ty::Text), Ty::Text),
                ("||", Of(Ty::Text), NonArray, Ty::Text),
                ("||", Of(Ty::Jsonb), Of(Ty::Jsonb), Ty::Jsonb),
                ("||", Of(Ty::TextArray), Of(Ty::TextArray), Ty::TextArray),
                ("||", Of(Ty::TextArray), Of(Ty::Text), Ty::TextArray),
                ("~~", Of(Ty::Text), Of(Ty::Text), Ty::Boolean),
                ("~~", Of(Ty::Bpchar(None)), Of(Ty::Text), Ty::Boolean),
                ("~", Of(Ty::Text), Of(Ty::Text), Ty::Boolean),
                ("=", Of(Ty::Text), Of(Ty::Text), Ty::Boolean),
                ("=", Of(Ty::Name), Of(Ty::Text), Ty::Boolean),
                ("=", Of(Ty::Name), Of(Ty::Name), Ty::Boolean),
                ("->", Of(Ty::Jsonb), Of(Ty::Text), Ty::Jsonb),
                ("->", Of(Ty::Jsonb), Of(Ty::Integer), Ty::Jsonb),
                ("->>", Of(Ty::Jsonb), Of(Ty::Text), Ty::Text),
                ("->>", Of(Ty::Jsonb), Of(Ty::Integer), Ty::Text),
                ("-", Of(Ty::Date), Of(Ty::Date), Ty::Integer),
                (
                    "-",
                    Of(Ty::Timestamp(None)),
                    Of(Ty::Timestamp(None)),
                    Ty::Interval(IntervalTypmod::UNMODIFIED),
                ),
                (
                    "-",
                    Of(Ty::Timestamp(None)),
                    Of(Ty::Interval(IntervalTypmod::UNMODIFIED)),
                    Ty::Timestamp(None),
                ),
                (
                    "+",
                    Of(Ty::Timestamp(None)),
                    Of(Ty::Interval(IntervalTypmod::UNMODIFIED)),
                    Ty::Timestamp(None),
                ),
            ],
            answer,
            first: None,
        }
    }

    /// The type of `operand`, `None` for a bare literal.
    fn operand_type(&self, operand: &Expr) -> Option<Type<String>> {
        match operand {
            Expr::Nested(inner) => self.operand_type(inner),
            Expr::Cast { data_type, .. } => self.row.data_type(data_type),
            Expr::BinaryOp { .. } => {
                let selected = self.select(operand)?;
                Some(Type::Builtin(self.declared[selected.operator].3))
            }
            Expr::Identifier(name) => {
                let (_, evaluation) =
                    self.row.columns.iter().find(|(key, _)| *key == name.value)?;
                evaluation.ty().cloned()
            }
            _ => None,
        }
    }

    /// The operator PostgreSQL's `oper` selects for `expression`: an untyped
    /// operand reads as the other operand's type where an operator takes that
    /// type on both sides, else as `text` where one of the candidates does.
    fn select(&self, expression: &Expr) -> Option<Resolution> {
        let Expr::BinaryOp { left, op, right } = expression else { return None };
        let identity = |ty: Option<Type<String>>| {
            ty.map(|ty| {
                match ty {
                    Type::Builtin(builtin) => Type::Builtin(builtin.pg_type()),
                    Type::Catalog(_) => ty,
                }
            })
        };
        let types = [identity(self.operand_type(left)), identity(self.operand_type(right))];
        let takes = |input: Input, ty: &Option<Type<String>>| {
            match (input, ty) {
                (_, None) => true,
                (Input::NonArray, Some(ty)) => *ty != Type::Builtin(BuiltinType::TextArray),
                (Input::Of(input), Some(ty)) => *ty == Type::Builtin(input),
            }
        };
        let named = self
            .declared
            .iter()
            .enumerate()
            .filter(|(_, (name, ..))| *name == op.to_string())
            .collect::<Vec<_>>();
        let known = types.iter().flatten().next();
        let exact = named.iter().find(|(_, (_, left, right, _))| {
            [left, right].into_iter().zip(&types).all(|(input, ty)| {
                let ty = ty.as_ref().or(known);
                matches!(input, Input::Of(input) if ty == Some(&Type::Builtin(*input)))
            })
        });
        let text = |input: &Input, ty: &Option<Type<String>>| {
            ty.is_some() || *input == Input::Of(BuiltinType::Text)
        };
        let candidates = named
            .iter()
            .filter(|(_, (_, left, right, _))| takes(*left, &types[0]) && takes(*right, &types[1]))
            .collect::<Vec<_>>();
        let (position, (_, left, right, _)) = *exact
            .or_else(|| {
                candidates
                    .iter()
                    .find(|(_, (_, left, right, _))| {
                        text(left, &types[0]) && text(right, &types[1])
                    })
                    .copied()
            })
            .or_else(|| candidates.first().copied())?;
        let coercion = |input: &Input, ty: &Option<Type<String>>| {
            let target = match (input, ty) {
                (Input::Of(input), _) => Type::Builtin(*input),
                (Input::NonArray, ty) => ty.clone()?,
            };
            let steps = match ty {
                None => vec![CoercionStep::LiteralInput { type_name: target.clone() }],
                Some(_) if self.answer == Answer::None => return None,
                Some(_) => Vec::new(),
            };
            Some(Coercion { target, steps })
        };
        Some(OperatorCoercions {
            operator: position,
            left: coercion(left, &types[0]),
            right: coercion(right, &types[1]),
        })
    }
}

impl Context for Operators {
    type Reference = String;
    type Type = String;
    type Operator = usize;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = u32;
    type Error = ParserError;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, String>>, ParserError> {
        if expression.to_string() == "broken" {
            return Err(ParserError::ParserError("broken".to_string()));
        }
        self.row.reference(expression)
    }

    fn callees(&mut self, call: &Function) -> Result<Vec<Callee<String>>, ParserError> {
        self.row.callees(call)
    }

    fn data_type(&self, data_type: &DataType) -> Option<Type<String>> {
        self.row.data_type(data_type)
    }

    fn operator_coercions(&mut self, expression: &Expr) -> Result<Option<Resolution>, ParserError> {
        if self.answer == Answer::Stored {
            self.first = self.first.take().or_else(|| self.select(expression));
            return Ok(self.first.clone());
        }
        Ok(self.select(expression))
    }
}

fn bare_in<C: Context<Error = ParserError>>(stored: &str, context: &mut C) -> String {
    bare_literals(parse(stored), None, context).expect("the columns resolve").to_string()
}

fn assert_bare(stored: &str, written: &str) {
    let written = parse(written).to_string();
    for answer in [Answer::None, Answer::Stepless] {
        assert_eq!(bare_in(stored, &mut Operators::new(answer)), written, "{stored}");
    }
}

#[test]
fn an_operand_cast_the_operator_gives_the_bare_literal_is_dropped() {
    for (stored, written) in [
        ("t || '!'::text", "t || '!'"),
        ("'!'::text || t", "'!' || t"),
        ("i || '!'::text", "i || '!'"),
        ("'!'::text || i", "'!' || i"),
        ("((i || 'a'::text) || t) || 'b'::text", "((i || 'a') || t) || 'b'"),
        ("'a'::text || 'b'::text", "'a' || 'b'"),
        ("arr || '{a}'::text[]", "arr || '{a}'"),
        ("j || '{}'::jsonb", "j || '{}'"),
        ("(j -> 'a'::text) ->> 'b'::text", "(j -> 'a') ->> 'b'"),
        ("(j ->> 'a'::text) = 'x'::text", "(j ->> 'a') = 'x'"),
        ("t ~ 'a'::text", "t ~ 'a'"),
        ("c ~~ 'a%'::text", "c ~~ 'a%'"),
        ("ts + '1 day'::interval", "ts + '1 day'"),
        ("ts - '2020-01-01 00:00:00'::timestamp", "ts - '2020-01-01 00:00:00'"),
        ("d - '2020-01-01'::date", "d - '2020-01-01'"),
        ("t = (na || '!'::text)", "t = (na || '!')"),
    ] {
        assert_bare(stored, written);
    }
}

/// Bare, each literal selects another operator, or is cut by the modifier or
/// relabelled by the cast it keeps.
#[test]
fn an_operand_cast_selecting_another_operator_is_kept() {
    for kept in [
        "arr || 'a'::text",
        "j || 'a'::text",
        "ts - '1 day'::interval",
        "na = 'x'::text",
        "t || ('abcdef'::character varying(3))::text",
        "t || ('!'::character varying)::text",
        "t || i::text",
    ] {
        assert_bare(kept, kept);
    }
}

#[test]
fn a_context_resolving_no_operator_keeps_an_operand_cast() {
    let stored = "t || '!'::text";
    let mut row = Operators::new(Answer::None).row;
    assert_eq!(bare_in(stored, &mut row), parse(stored).to_string());
}

/// A context answering for the stored occurrence says nothing of the bare
/// literal.
#[test]
fn an_answer_for_the_stored_operand_keeps_its_cast() {
    let stored = "ts - '1 day'::interval";
    assert_eq!(bare_in(stored, &mut Operators::new(Answer::Stored)), parse(stored).to_string());
}

#[test]
fn an_argument_cast_to_the_common_type_is_dropped() {
    for (stored, written) in [
        ("COALESCE(t, ''::text)", "coalesce(t, '')"),
        ("COALESCE(t, ''::text) <> ''::text", "coalesce(t, '') <> ''"),
        ("COALESCE(v, ''::character varying)", "coalesce(v, '')"),
        ("COALESCE(c, ''::bpchar)", "coalesce(c, '')"),
        ("COALESCE(na, ''::name)", "coalesce(na, '')"),
        ("COALESCE(d, '2020-01-01'::date)", "coalesce(d, '2020-01-01')"),
        ("COALESCE(j, '{}'::jsonb)", "coalesce(j, '{}')"),
        ("COALESCE(arr, '{}'::text[])", "coalesce(arr, '{}')"),
        ("COALESCE(n, 'NaN'::numeric)", "coalesce(n, 'NaN')"),
        ("COALESCE(e, 'a'::mood)", "coalesce(e, 'a')"),
        ("COALESCE('a'::text, 'b'::text)", "coalesce('a', 'b')"),
        ("COALESCE(NULL::text, 'b'::text)", "coalesce(NULL::text, 'b')"),
        ("GREATEST(t, 'a'::text, 'b'::text)", "greatest(t, 'a', 'b')"),
        ("LEAST(d, '2020-01-01'::date)", "least(d, '2020-01-01')"),
        ("NULLIF(t, ''::text)", "nullif(t, '')"),
        ("NULLIF('a'::text, t)", "nullif('a', t)"),
        ("NULLIF('a'::text, 'b'::text)", "nullif('a', 'b')"),
        ("NULLIF(c, ''::bpchar)", "nullif(c, '')"),
        ("NULLIF(na, ''::name)", "nullif(na, '')"),
    ] {
        assert_bare(stored, written);
    }
}

/// Bare, each literal joins the arguments into another type or compares them
/// with another operator, or a modifier cuts it.
#[test]
fn an_argument_cast_to_another_type_is_kept() {
    for kept in [
        "coalesce(v, (''::text)::character varying)",
        "coalesce(t, ('a'::character varying)::text)",
        "coalesce(v, 'a'::character varying(3))",
        "coalesce((d)::timestamp without time zone, '2020-01-01 00:00:00'::timestamp(3) without time zone)",
        "coalesce(na, (''::text)::name)",
        "nullif(na, ''::text)",
        "nullif(d, '2020-01-01 00:00:00'::timestamp without time zone)",
        "coalesce(t, v)",
    ] {
        assert_bare(kept, kept);
    }
}

/// An untyped argument takes no part in the type the others join into.
#[test]
fn an_argument_cast_beside_an_untyped_one_is_dropped() {
    assert_bare("coalesce(NULL, 'a'::text)", "coalesce(NULL, 'a')");
    assert_bare("coalesce(d, NULL, '2020-01-01'::date)", "coalesce(d, NULL, '2020-01-01')");
    assert_bare("coalesce(NULL, '2020-01-01'::date)", "coalesce(NULL, '2020-01-01'::date)");
}

/// PostgreSQL stores none of these, and each stays as written.
#[test]
fn operands_and_arguments_postgresql_refuses_are_kept() {
    for kept in [
        "t || '!'::nowhere",
        "i * '5'::text",
        "coalesce(unknown_column, 'a'::text)",
        "coalesce(t, i, 'a'::text)",
        "coalesce('a'::nowhere, t)",
        "coalesce(*)",
        "coalesce",
    ] {
        assert_bare(kept, kept);
    }
}

#[test]
fn an_argument_the_context_fails_to_read_fails_the_rewrite() {
    assert_eq!(
        bare_literals(
            parse("COALESCE(broken, 'a'::text)"),
            None,
            &mut Operators::new(Answer::None)
        ),
        Err(ParserError::ParserError("broken".to_string()))
    );
}

/// A row and the operators each pair of its types selects, answered as
/// `pg_operator` and `pg_cast` have them.
struct Relabels {
    row: Ctx,
    answer: Answer,
    first: Option<Resolution>,
}

impl Relabels {
    fn new(answer: Answer) -> Self {
        use BuiltinType as Ty;
        let mut row = Operators::new(answer).row;
        for (name, ty) in [("ci", Ty::Cidr), ("ip", Ty::Inet), ("b", Ty::Bigint)] {
            row.columns.push((name.to_string(), column(Type::Builtin(ty), true)));
        }
        for (name, domain, base) in [
            ("dv", "short_text", Ty::Varchar(CharLength::new(4))),
            ("dt", "long_text", Ty::Text),
            ("di", "whole", Ty::Integer),
            ("dn", "exact", Ty::Numeric(None)),
        ] {
            row.columns.push((name.into(), column(Type::Catalog(domain.into()), true)));
            row.domains.push((domain.into(), Type::Builtin(base)));
        }
        row.columns.push(("m".into(), column(Type::Catalog("mood".into()), true)));
        row.enums.push(("mood".into(), vec!["sad".into(), "ok".into()]));
        row.columns.push(("varr".into(), column(Type::Catalog("varchar[]".into()), true)));
        Self { row, answer, first: None }
    }

    /// The unmodified type of `operand`, `None` for a bare literal.
    fn operand_type(&self, operand: &Expr) -> Result<Option<Type<String>>, ParserError> {
        let ty = match operand {
            Expr::Nested(inner) => return self.operand_type(inner),
            Expr::Value(value) => {
                match &value.value {
                    Value::Number(digits, _) if digits.contains('.') => {
                        Some(Type::Builtin(BuiltinType::Numeric(None)))
                    }
                    Value::Number(..) => Some(Type::Builtin(BuiltinType::Integer)),
                    _ => return Ok(None),
                }
            }
            Expr::Cast { data_type, .. } => self.row.data_type(data_type),
            Expr::BinaryOp { op: BinaryOperator::Plus, .. } => {
                Some(Type::Builtin(BuiltinType::Bigint))
            }
            Expr::BinaryOp { .. } => Some(Type::Builtin(BuiltinType::Text)),
            Expr::Array(array) => {
                let mut element = Type::Builtin(BuiltinType::Text);
                for held in &array.elem {
                    if let Some(ty) = self.operand_type(held)? {
                        element = ty;
                    }
                }
                Some(match element {
                    Type::Builtin(BuiltinType::Text) => Type::Builtin(BuiltinType::TextArray),
                    Type::Builtin(BuiltinType::Integer) => Type::Catalog("integer[]".to_string()),
                    Type::Builtin(BuiltinType::Numeric(_)) => {
                        Type::Catalog("numeric[]".to_string())
                    }
                    _ => Type::Catalog("varchar[]".to_string()),
                })
            }
            Expr::Identifier(name) if name.value == "broken" => {
                return Err(ParserError::ParserError("broken".to_string()));
            }
            Expr::Identifier(name) => {
                let known = self.row.columns.iter().find(|(key, _)| *key == name.value);
                known.map_or_else(
                    || Some(Type::Catalog(name.value.clone())),
                    |(_, evaluation)| evaluation.ty().cloned(),
                )
            }
            _ => None,
        };
        Ok(ty.map(|ty| {
            match ty {
                Type::Builtin(builtin) => Type::Builtin(builtin.pg_type()),
                Type::Catalog(_) => ty,
            }
        }))
    }

    /// The operator over `left` and `right`, by the type it reads each as.
    fn select(
        &self,
        op: &str,
        left: Option<Type<String>>,
        right: Option<Type<String>>,
    ) -> Option<Resolution> {
        use BuiltinType as Ty;
        let base = |ty: &Option<Type<String>>| {
            match ty {
                None => Some(Ty::Unknown),
                Some(ty) => ty.base(&self.row).builtin().map(BuiltinType::pg_type),
            }
        };
        let string = |ty| matches!(ty, Ty::Text | Ty::Varchar(_) | Ty::Name | Ty::Unknown);
        let number = |ty| matches!(ty, Ty::Integer | Ty::Bigint | Ty::Numeric(_));
        let (operator, reads) = match (op, base(&left)?, base(&right)?) {
            ("~" | "~~" | "=", Ty::Bpchar(_), Ty::Text | Ty::Unknown) if op != "=" => {
                (1, [Ty::Bpchar(None), Ty::Text])
            }
            ("=", Ty::Bpchar(_), Ty::Text) => (2, [Ty::Text; 2]),
            ("=", Ty::Integer, Ty::Integer) => (9, [Ty::Integer; 2]),
            ("=" | "<>", left, right) if number(left) && number(right) => {
                (10, [Ty::Numeric(None); 2])
            }
            ("=", Ty::Bpchar(_), _) | ("=", _, Ty::Bpchar(_)) => (1, [Ty::Bpchar(None); 2]),
            ("||", Ty::Bpchar(_), right) if string(right) => (2, [Ty::Text; 2]),
            ("||", left, Ty::Integer) if string(left) => (3, [Ty::Text, Ty::Integer]),
            ("||", Ty::Integer, right) if string(right) => (4, [Ty::Integer, Ty::Text]),
            ("~" | "~~" | "~~*" | "!~~" | "^@" | "||" | "=" | "<>" | "<", left, right)
                if string(left) && string(right) =>
            {
                (2, [Ty::Text; 2])
            }
            ("<<" | "&&", Ty::Cidr | Ty::Inet, _) => (5, [Ty::Inet; 2]),
            ("+", left, right) if number(left) && number(right) => {
                match (left, right) {
                    (Ty::Numeric(_), _) | (_, Ty::Numeric(_)) => (6, [Ty::Numeric(None); 2]),
                    (Ty::Bigint, Ty::Bigint) => (7, [Ty::Bigint; 2]),
                    _ => (8, [left, right]),
                }
            }
            _ => return None,
        };
        let coercion = |target: Ty, ty: Option<Type<String>>| {
            let target = Type::Builtin(target);
            let steps = match ty {
                None => vec![CoercionStep::LiteralInput { type_name: target.clone() }],
                Some(ty) if ty != target => vec![CoercionStep::Relabel(0)],
                Some(_) if self.answer == Answer::None => return None,
                Some(_) => Vec::new(),
            };
            Some(Coercion { target, steps })
        };
        Some(OperatorCoercions {
            operator,
            left: coercion(reads[0], left),
            right: coercion(reads[1], right),
        })
    }
}

impl Context for Relabels {
    type Reference = String;
    type Type = String;
    type Operator = usize;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = u32;
    type Error = ParserError;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, String>>, ParserError> {
        self.row.reference(expression)
    }

    fn data_type(&self, data_type: &DataType) -> Option<Type<String>> {
        self.row.data_type(data_type)
    }

    fn domain_base(&self, handle: &String) -> Option<Type<String>> {
        self.row.domain_base(handle)
    }

    fn operator_coercions(&mut self, expression: &Expr) -> Result<Option<Resolution>, ParserError> {
        let Expr::BinaryOp { left, op, right } = expression else { return Ok(None) };
        let selected =
            self.select(&op.to_string(), self.operand_type(left)?, self.operand_type(right)?);
        if self.answer == Answer::Stored {
            self.first = self.first.take().or(selected);
            return Ok(self.first.clone());
        }
        Ok(selected)
    }

    fn quantified_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<QuantifiedCoercions<usize, u32, String>>, ParserError> {
        let (Expr::AnyOp { left, compare_op, right, .. } | Expr::AllOp { left, compare_op, right }) =
            expression
        else {
            return Ok(None);
        };
        let array = self.operand_type(right)?;
        let text_array = Type::Builtin(BuiltinType::TextArray);
        let element = match &array {
            None => None,
            Some(ty) if *ty == text_array => Some(Type::Builtin(BuiltinType::Text)),
            Some(Type::Catalog(name)) if name == "varchar[]" => {
                Some(Type::Builtin(BuiltinType::Varchar(None)))
            }
            Some(Type::Catalog(name)) if name == "integer[]" => {
                Some(Type::Builtin(BuiltinType::Integer))
            }
            Some(Type::Catalog(name)) if name == "numeric[]" => {
                Some(Type::Builtin(BuiltinType::Numeric(None)))
            }
            Some(_) => return Ok(None),
        };
        let selected = self.select(&compare_op.to_string(), self.operand_type(left)?, element);
        Ok(selected.map(|comparison| {
            let array = comparison
                .right
                .filter(|element| !element.steps.is_empty())
                .map(|_| Coercion { target: text_array, steps: vec![CoercionStep::Relabel(1)] });
            QuantifiedCoercions::Scalar {
                comparison: OperatorCoercions { right: None, ..comparison },
                elements: QuantifiedElements::Whole,
                array,
            }
        }))
    }
}

fn assert_relabelled(stored: &str, written: &str) {
    let written = parse(written).to_string();
    for answer in [Answer::None, Answer::Stepless] {
        for sql in [stored, &written] {
            assert_eq!(bare_in(sql, &mut Relabels::new(answer)), written, "{sql}");
        }
    }
}

#[test]
fn an_operand_cast_the_operator_applies_itself_is_dropped() {
    for (stored, written) in [
        ("(v)::text || '!'::text", "v || '!'"),
        ("'!'::text || (v)::text", "'!' || v"),
        ("(v)::text || (v)::text", "v || v"),
        ("(dv)::text || t", "dv || t"),
        ("(dt)::text || 'a'::text", "dt || 'a'"),
        ("(c)::text || 'a'::text", "c || 'a'"),
        ("(na)::text || 'a'::text", "na || 'a'"),
        ("(v)::text || i", "v || i"),
        ("((v)::text || 'a'::text) || (v)::text", "(v || 'a') || v"),
        ("(v)::text ~ 'a'::text", "v ~ 'a'"),
        ("(dv)::text ^@ 'a'::text", "dv ^@ 'a'"),
        ("t || ('x'::character varying)::text", "t || 'x'::character varying"),
        ("((v)::character varying(3))::text || 'a'::text", "(v)::character varying(3) || 'a'"),
        ("(ci)::inet << '10.0.0.0/8'::inet", "ci << '10.0.0.0/8'"),
        ("(ci)::inet && ip", "ci && ip"),
        ("(i)::numeric + n", "i + n"),
        ("n + ((i + b))::numeric", "n + (i + b)"),
        ("CAST(i + b AS numeric) + n", "(i + b) + n"),
    ] {
        assert_relabelled(stored, written);
    }
}

/// PostgreSQL 18.7 stores each otherwise than without the cast.
#[test]
fn an_operand_cast_picking_the_operator_is_kept() {
    for kept in [
        "(c)::text ~ 'a'",
        "(c)::text = v",
        "(i)::bigint + b",
        "t || (i)::text",
        "(v)::character varying(3) || 'a'",
        "(v)::text || nowhere",
        "(c)::text ~ ANY (ARRAY['a', 'b'])",
        "(c)::text ~~ ANY (arr)",
        "(v)::text ~~ ANY (nowhere)",
    ] {
        assert_relabelled(kept, kept);
    }
}

#[test]
fn an_answer_for_the_stored_operand_keeps_its_relabel() {
    let stored = "(v)::text || t";
    assert_eq!(bare_in(stored, &mut Relabels::new(Answer::Stored)), parse(stored).to_string());
}

#[test]
fn the_casts_of_a_quantified_comparison_are_dropped() {
    for (stored, written) in [
        ("t ~~ ANY (ARRAY['a%'::text, 'b%'::text])", "t ~~ ANY (ARRAY['a%', 'b%'])"),
        ("(v)::text ~~ ANY (ARRAY['a%'::text, 'b%'::text])", "v ~~ ANY (ARRAY['a%', 'b%'])"),
        ("(dv)::text !~~ ALL (ARRAY['a%'::text])", "dv !~~ ALL (ARRAY['a%'])"),
        ("c ~~ ANY (ARRAY['a%'::text])", "c ~~ ANY (ARRAY['a%'])"),
        ("(v)::text ~ ANY (ARRAY[t, 'b'::text])", "v ~ ANY (ARRAY[t, 'b'])"),
        ("(v)::text < ANY ('{a,b}'::text[])", "v < ANY ('{a,b}')"),
        ("(v)::text ~~* ANY (arr)", "v ~~* ANY (arr)"),
        ("(c)::text = ANY ('{a,b}'::text[])", "(c)::text = ANY ('{a,b}')"),
        ("(c)::text = ANY ((varr)::text[])", "(c)::text = ANY (varr)"),
        ("(v)::text ~~ ANY ((varr)::text[])", "v ~~ ANY (varr)"),
        ("t ~~ ANY ((ARRAY['a'::character varying, v])::text[])", "t ~~ ANY (ARRAY['a', v])"),
        (
            "t ~~ ANY ((ARRAY['a'::character varying, 'b'::character varying])::text[])",
            "t ~~ ANY (ARRAY['a'::character varying, 'b'])",
        ),
        (
            "t ~~ ANY (ARRAY['a'::text, ('b'::character varying)::text])",
            "t ~~ ANY (ARRAY['a', ('b'::character varying)::text])",
        ),
        ("t LIKE ANY (ARRAY['a%'::text, 'b%'::text])", "t LIKE ANY (ARRAY['a%', 'b%'])"),
        ("t ILIKE ANY (ARRAY['a%'::text])", "t ILIKE ANY (ARRAY['a%'])"),
    ] {
        assert_relabelled(stored, written);
    }
}

/// The elements of a cast array take the cast's type.
#[test]
fn an_array_reading_otherwise_without_a_cast_is_kept() {
    for kept in [
        "t ~~ ANY (ARRAY['a'::character varying(3)])",
        "t ~~ ANY (ARRAY['a'::text, 'b'::text]::text[])",
        "t ~~ ANY (ARRAY[t, nowhere, 'a'::text])",
    ] {
        assert_relabelled(kept, kept);
    }
}

/// A context resolving no quantified comparison still reads the elements.
#[test]
fn a_context_resolving_no_comparison_keeps_the_operand_relabel() {
    let mut row = Relabels::new(Answer::None).row;
    assert_eq!(
        bare_in("(v)::text ~~ ANY (ARRAY['a'::text])", &mut row),
        parse("(v)::text ~~ ANY (ARRAY['a'])").to_string()
    );
}

#[test]
fn a_quantified_operand_the_context_fails_to_read_fails_the_rewrite() {
    let broken = Err(ParserError::ParserError("broken".to_string()));
    for stored in ["(broken)::text || t", "(v)::text ~~ ANY (broken)"] {
        let read = bare_literals(parse(stored), None, &mut Relabels::new(Answer::None));
        assert_eq!(read, broken, "{stored}");
    }
    let stored = parse("t ~~ ANY (ARRAY[broken, 'a'::text])");
    assert_eq!(bare_literals(stored, None, &mut Operators::new(Answer::None)), broken);
}

/// PostgreSQL 18.7 prints each first spelling for the second.
#[test]
fn the_operand_cast_of_a_stored_list_is_dropped() {
    for (stored, written) in [
        ("(dt)::text = ANY (ARRAY['a'::text, 'b'::text])", "dt IN ('a', 'b')"),
        ("(dt)::text <> ALL (ARRAY['a'::text, 'b'::text])", "dt NOT IN ('a', 'b')"),
        ("(di)::integer = ANY (ARRAY[1, 2])", "di IN (1, 2)"),
        ("(dn)::numeric = ANY (ARRAY[(1)::numeric, (2)::numeric])", "dn IN (1, 2)"),
        ("(i)::numeric = ANY (ARRAY[1.5, 2.5])", "i IN (1.5, 2.5)"),
        ("(i)::numeric <> ALL (ARRAY[1.5, 2.5])", "i NOT IN (1.5, 2.5)"),
        (
            "(dv)::text = ANY ((ARRAY['a'::character varying, 'b'::character varying])::text[])",
            "dv IN ('a', 'b')",
        ),
    ] {
        assert_relabelled(stored, written);
    }
}

/// PostgreSQL 18.7 stores each first spelling as it stores the second.
#[test]
fn a_written_list_loses_the_operand_cast_its_stored_form_loses() {
    for (cast, written) in [
        ("dt::text IN ('a', 'b')", "dt IN ('a', 'b')"),
        ("dt::text NOT IN ('a', 'b')", "dt NOT IN ('a', 'b')"),
        ("dt::text IN ('a'::text, 'b')", "dt IN ('a'::text, 'b')"),
        ("di::integer IN (1, 2)", "di IN (1, 2)"),
        ("dn::numeric IN (1, 2)", "dn IN (1, 2)"),
        ("i::numeric IN (1.5, 2.5)", "i IN (1.5, 2.5)"),
        ("(i + b)::numeric IN (1.5, 2.5)", "(i + b) IN (1.5, 2.5)"),
    ] {
        assert_relabelled(cast, written);
    }
}

/// PostgreSQL 18.7 stores a list over the bare operand with other casts, or
/// the context resolves no operator or type for it.
#[test]
fn an_operand_cast_that_types_the_list_is_kept() {
    for kept in [
        "v::TEXT IN ('a', 'b')",
        "v::TEXT NOT IN ('a', 'b')",
        "c::TEXT IN ('a', 'b')",
        "dv::TEXT IN ('a', 'b')",
        "i::NUMERIC IN (1, 2)",
        "di::INTEGER IN (1.5, 2.5)",
        "t IN ('a', 'b')",
        "v::name IN ('a', 'b')",
        "v::unknown_type IN ('a', 'b')",
        "unknown_column::TEXT IN ('a', 'b')",
        "v::TEXT IN (unknown_function(), 'b')",
        "'a'::TEXT IN ('a', 'b')",
        "m::mood IN ('sad', 'ok')",
        "v::TEXT IN (SELECT t)",
    ] {
        assert_relabelled(kept, kept);
    }
}

/// PostgreSQL 18.7 stores each first spelling as it stores the second.
#[test]
fn an_array_compared_as_another_type_reads_as_the_list_over_the_cast() {
    for (array, list) in [
        ("v = ANY (ARRAY['a', 'b'])", "v::TEXT IN ('a', 'b')"),
        ("(v)::text = ANY (ARRAY['a'::text, 'b'::text])", "(v)::TEXT IN ('a', 'b')"),
        ("v <> ALL (ARRAY['a', 'b'])", "v::TEXT NOT IN ('a', 'b')"),
        ("c = ANY (ARRAY['a', 'b'])", "c::TEXT IN ('a', 'b')"),
        ("dv = ANY (ARRAY['a', 'b'])", "dv::TEXT IN ('a', 'b')"),
        ("v COLLATE \"C\" = ANY (ARRAY['a', 'b'])", "(v COLLATE \"C\")::TEXT IN ('a', 'b')"),
        ("(v || c) = ANY (ARRAY['a', 'b'])", "(v || c) IN ('a', 'b')"),
        ("v = ANY (ARRAY['a'])", "v = ANY (ARRAY['a'])"),
        ("'a' = ANY (ARRAY['a', 'b'])", "'a' = ANY (ARRAY['a', 'b'])"),
        ("v = ANY (ARRAY['a', t])", "v = ANY (ARRAY['a', t])"),
        ("v < ANY (ARRAY['a', 'b'])", "v < ANY (ARRAY['a', 'b'])"),
    ] {
        assert_relabelled(array, list);
    }
}
