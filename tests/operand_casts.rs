//! Casts PostgreSQL stores on string literal operands and arguments, dropped
//! where PostgreSQL reads the bare literal alike.
//!
//! Each stored spelling is the one PostgreSQL 18.7 prints for the written one.

use sql_values::postgres::{BuiltinType, CharLength, IntervalTypmod};
use sqlparser::{
    ast::{DataType, Expr, Function},
    parser::ParserError,
};
use sqlparser_expr_eval::{
    Callee, Coercion, CoercionStep, Context, OperatorCoercions, Resolved, Type, bare_literals,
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
