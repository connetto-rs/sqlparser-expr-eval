//! Whether an expression settles for every binding of its references.

use alloc::vec::Vec;

use sqlparser::ast::{
    BinaryOperator, CaseWhen, Expr, Function, FunctionArguments, InTarget, UnaryOperator,
};

use super::{
    EvaluationSettings, ExpressionFacts, PATH_BUDGET, evaluate_with_facts, fold, functions,
};
use crate::{
    context::{Callee, CalleeKind, Context, NullInput},
    dialect::EvalDialect,
    domain::{Evaluation, Outcomes},
    guarantees::Guarantees,
    scalar::ScalarType,
    support, syntax,
};

/// Whether every binding of an expression's references settles it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answerability<'expression> {
    /// Every binding evaluates to one value, always `NULL` or always raises.
    Definite,
    /// The nodes some binding may leave unsettled while their operands
    /// settle.
    Open(Vec<&'expression Expr>),
}

/// Reads whether [`evaluate`](crate::evaluate) settles `expression` once the
/// context binds each reference to one value or `NULL` its
/// [`Resolved`](crate::Resolved) evaluation admits under `guarantees`.
///
/// A node settles where its reading over every binding does, or where the
/// crate folds it over settled operands, so a node it cannot vouch for
/// answers open even when every binding would settle it.
///
/// # Errors
///
/// Returns the context's error when a reference, a call, a subquery or an
/// expression it is asked about fails to resolve.
pub fn answerability<'expression, D: EvalDialect, C: Context>(
    expression: &'expression Expr,
    dialect: &D,
    options: &D::Options,
    context: &mut C,
    guarantees: &Guarantees<C::Reference, C::Type>,
) -> Result<Answerability<'expression>, C::Error> {
    let settings = EvaluationSettings { correlation_budget: PATH_BUDGET, chain_readings: false };
    let facts = evaluate_with_facts(expression, dialect, options, context, guarantees, settings)?;
    let mut walk = Walk { dialect, options, context, guarantees, facts: &facts, open: Vec::new() };
    walk.read(expression)?;
    Ok(if walk.open.is_empty() { Answerability::Definite } else { Answerability::Open(walk.open) })
}

/// What a node's operands and its own fold leave it.
enum Verdict {
    Settles,
    /// An operand may stay unsettled.
    Below,
    /// The node may stay unsettled over settled operands.
    Here,
}

/// What the walk read of one node.
struct Reading<'walk, Handle> {
    /// The node over every binding, `None` where the pass left no reading.
    evaluation: Option<&'walk Evaluation<Handle>>,
    settles: bool,
}

type Readings<'walk, Handle> = Vec<&'walk Evaluation<Handle>>;

struct Walk<'walk, 'expression, D: EvalDialect, C: Context> {
    dialect: &'walk D,
    options: &'walk D::Options,
    context: &'walk mut C,
    guarantees: &'walk Guarantees<C::Reference, C::Type>,
    facts: &'walk ExpressionFacts<'expression, C::Type, C::Cast>,
    open: Vec<&'expression Expr>,
}

impl<'walk, 'expression, D: EvalDialect, C: Context> Walk<'walk, 'expression, D, C> {
    fn read(&mut self, expression: &'expression Expr) -> Result<Reading<'walk, C::Type>, C::Error> {
        let node = syntax::unnest(expression);
        // The pass leaves no reading on a node past its depth limit or below
        // one the context answers.
        let facts: &'walk ExpressionFacts<'expression, C::Type, C::Cast> = self.facts;
        let Some(evaluation) = facts.get(node).map(super::NodeFacts::base) else {
            self.open.push(node);
            return Ok(Reading { evaluation: None, settles: false });
        };
        // A raise over every binding may read as a value beside a raise once
        // the pass knows the operands, so only the node's rule vouches for it.
        let settled = evaluation.constant().is_some() || evaluation.is_always_null();
        let verdict = if settled { Verdict::Settles } else { self.node(node, evaluation)? };
        let settles = match verdict {
            Verdict::Settles => true,
            Verdict::Below => false,
            Verdict::Here => {
                self.open.push(node);
                false
            }
        };
        Ok(Reading { evaluation: Some(evaluation), settles })
    }

    /// The operands' readings, `None` once one may stay unsettled, every
    /// operand read so each unsettled node is named.
    fn operands(
        &mut self,
        operands: &[&'expression Expr],
    ) -> Result<Option<Readings<'walk, C::Type>>, C::Error> {
        let mut evaluations = Vec::with_capacity(operands.len());
        let mut settles = true;
        for operand in operands {
            let reading = self.read(operand)?;
            match reading.evaluation {
                Some(evaluation) if reading.settles => evaluations.push(evaluation),
                _ => settles = false,
            }
        }
        Ok(settles.then_some(evaluations))
    }

    fn node(
        &mut self,
        node: &'expression Expr,
        evaluation: &Evaluation<C::Type>,
    ) -> Result<Verdict, C::Error> {
        if syntax::is_reference(node) {
            let resolved = self.context.reference(node)?.is_some();
            return Ok(if resolved { Verdict::Settles } else { Verdict::Here });
        }
        match node {
            Expr::IsNull { expr, .. } | Expr::IsNotNull { expr, .. } => {
                self.settled_operands(&[expr], |_, _| Ok(true))
            }
            // A condition reads a `boolean` operand whole and a raising one
            // in part.
            Expr::UnaryOp { op: UnaryOperator::Not, expr }
            | Expr::IsTrue(expr)
            | Expr::IsNotTrue(expr)
            | Expr::IsFalse(expr)
            | Expr::IsNotFalse(expr)
            | Expr::IsUnknown(expr)
            | Expr::IsNotUnknown(expr) => {
                self.settled_operands(&[expr], |walk, [operand]| {
                    Ok(!operand.may_raise() && walk.condition(operand))
                })
            }
            Expr::BinaryOp { left, op: BinaryOperator::And | BinaryOperator::Or, right } => {
                let raises = evaluation.may_raise();
                self.settled_operands(&[left, right], |walk, [left, right]| {
                    Ok(!raises && walk.condition(left) && walk.condition(right))
                })
            }
            // A catalog resolves the other nodes through the operators,
            // casts and functions it names.
            _ if self.context.has_catalog() => Ok(Verdict::Here),
            Expr::BinaryOp { left, op, right } => self.binary(left, op, right),
            Expr::UnaryOp { op: UnaryOperator::Minus, expr } => {
                self.settled_operands(&[expr], |walk, [operand]| {
                    Ok(!operand.may_raise()
                        && (operand.scalar(walk.context).is_number()
                            || crate::scalar::is_double_precision(operand.ty(), walk.context)))
                })
            }
            Expr::UnaryOp { op: UnaryOperator::Plus, expr } => {
                self.settled_operands(&[expr], |walk, [operand]| {
                    Ok(!operand.may_raise()
                        && walk.dialect.unary_plus_preserves(operand, walk.options, walk.context))
                })
            }
            Expr::Cast { kind, expr, data_type, format: None } => {
                self.settled_operands(&[expr], |walk, [source]| {
                    let to = walk.context.data_type(data_type);
                    Ok(!source.may_raise()
                        && walk.dialect.cast_settles(
                            source,
                            kind,
                            data_type,
                            to.as_ref(),
                            walk.options,
                            walk.context,
                        ))
                })
            }
            Expr::IsDistinctFrom(left, right) | Expr::IsNotDistinctFrom(left, right) => {
                if let Some((left_fields, right_fields)) =
                    support::row_operands(self.dialect, self.options, left, right)
                {
                    return self.row(&left_fields, &right_fields);
                }
                self.settled_operands(&[left, right], |walk, [left, right]| {
                    Ok(!left.may_raise()
                        && !right.may_raise()
                        && walk.comparison_settles(left, &BinaryOperator::Eq, right))
                })
            }
            Expr::Between { expr, low, high, .. } => {
                self.settled_operands(&[expr, low, high], |walk, [value, low, high]| {
                    Ok(![value, low, high].iter().any(|operand| operand.may_raise())
                        && walk.comparison_settles(value, &BinaryOperator::GtEq, low)
                        && walk.comparison_settles(value, &BinaryOperator::LtEq, high))
                })
            }
            Expr::In { expr, target: InTarget::List(list), .. } => {
                self.in_list(expr, list, evaluation)
            }
            Expr::Case { operand, conditions, else_result, .. } => {
                self.case(operand.as_deref(), conditions, else_result.as_deref(), evaluation)
            }
            Expr::Function(function) => self.call(function, evaluation),
            _ => self.syntax(node),
        }
    }

    fn in_list(
        &mut self,
        value: &'expression Expr,
        list: &'expression [Expr],
        evaluation: &Evaluation<C::Type>,
    ) -> Result<Verdict, C::Error> {
        let mut operands = Vec::with_capacity(list.len() + 1);
        operands.push(value);
        operands.extend(list);
        let Some(evaluations) = self.operands(&operands)? else {
            return Ok(Verdict::Below);
        };
        let (value, members) = (evaluations[0], &evaluations[1..]);
        let compared = members
            .iter()
            .all(|member| self.comparison_settles(value, &BinaryOperator::Eq, member));
        Ok(if compared && !evaluation.may_raise() { Verdict::Settles } else { Verdict::Here })
    }

    /// A special syntax settles where the call the dialect reads it as does.
    /// The call holds copies of the operands, so an open one is named as the
    /// syntax holding it.
    fn syntax(&mut self, node: &Expr) -> Result<Verdict, C::Error> {
        let Some(function) = self.dialect.syntax_call(node, self.options) else {
            return Ok(Verdict::Here);
        };
        let call = Expr::Function(function);
        let answer =
            answerability(&call, self.dialect, self.options, self.context, self.guarantees)?;
        Ok(if answer == Answerability::Definite { Verdict::Settles } else { Verdict::Here })
    }

    /// [`Verdict::Below`] when an operand may stay unsettled, else whether
    /// `folds` vouches for the node over the operands' readings.
    fn settled_operands<const N: usize>(
        &mut self,
        operands: &[&'expression Expr; N],
        folds: impl FnOnce(&mut Self, [&'walk Evaluation<C::Type>; N]) -> Result<bool, C::Error>,
    ) -> Result<Verdict, C::Error> {
        let Some(evaluations) = self.operands(operands)? else {
            return Ok(Verdict::Below);
        };
        let evaluations: [&'walk Evaluation<C::Type>; N] =
            core::array::from_fn(|index| evaluations[index]);
        Ok(if folds(self, evaluations)? { Verdict::Settles } else { Verdict::Here })
    }

    fn comparison_settles(
        &self,
        left: &Evaluation<C::Type>,
        op: &BinaryOperator,
        right: &Evaluation<C::Type>,
    ) -> bool {
        self.dialect.comparison_settles(left, op, right, self.options, self.context)
    }

    /// Whether `operand` reads as a condition with every value it holds.
    fn condition(&self, operand: &Evaluation<C::Type>) -> bool {
        matches!(operand.scalar(self.context), ScalarType::Boolean | ScalarType::Unknown)
    }

    fn binary(
        &mut self,
        left: &'expression Expr,
        op: &BinaryOperator,
        right: &'expression Expr,
    ) -> Result<Verdict, C::Error> {
        if let Some((left_fields, right_fields)) =
            support::row_equality_operands(self.dialect, self.options, left, op, right)
        {
            return self.row(&left_fields, &right_fields);
        }
        if *op == BinaryOperator::Eq
            && let Some(operand) = self.dialect.null_equals_operand(left, right, self.options)
        {
            return self.settled_operands(&[operand], |_, _| Ok(true));
        }
        self.settled_operands(&[left, right], |walk, [left_evaluation, right_evaluation]| {
            let (dialect, options) = (walk.dialect, walk.options);
            let folds = match op {
                BinaryOperator::Eq
                | BinaryOperator::NotEq
                | BinaryOperator::Lt
                | BinaryOperator::LtEq
                | BinaryOperator::Gt
                | BinaryOperator::GtEq => {
                    walk.comparison_settles(left_evaluation, op, right_evaluation)
                }
                BinaryOperator::Plus
                | BinaryOperator::Minus
                | BinaryOperator::Multiply
                | BinaryOperator::Divide
                | BinaryOperator::Modulo => {
                    dialect.arithmetic_settles(
                        left_evaluation,
                        op,
                        right_evaluation,
                        options,
                        walk.context,
                    )
                }
                BinaryOperator::StringConcat => {
                    dialect.concat_settles(left_evaluation, right_evaluation, options, walk.context)
                }
                _ => false,
            };
            Ok(folds
                && walk.raise_settles((left, left_evaluation), (right, right_evaluation))?
                && walk.raise_settles((right, right_evaluation), (left, left_evaluation))?)
        })
    }

    /// A comparison of rows of `left` and `right` fields settles where each
    /// field pair compares settled operands that never raise, and rows of
    /// different widths always raise.
    fn row(
        &mut self,
        left: &[&'expression Expr],
        right: &[&'expression Expr],
    ) -> Result<Verdict, C::Error> {
        if left.len() != right.len() {
            return Ok(Verdict::Settles);
        }
        let operands: Vec<&'expression Expr> = left.iter().chain(right).copied().collect();
        let Some(evaluations) = self.operands(&operands)? else {
            return Ok(Verdict::Below);
        };
        let (left, right) = evaluations.split_at(left.len());
        let settles = left.iter().zip(right).all(|(left, right)| {
            !left.may_raise()
                && !right.may_raise()
                && self.comparison_settles(left, &BinaryOperator::Eq, right)
        });
        Ok(if settles { Verdict::Settles } else { Verdict::Here })
    }

    /// Whether a strict operator always raises in every binding where its
    /// `raising` operand does.
    fn raise_settles(
        &mut self,
        (raising, raising_evaluation): (&Expr, &Evaluation<C::Type>),
        (other, other_evaluation): (&Expr, &Evaluation<C::Type>),
    ) -> Result<bool, C::Error> {
        Ok(!raising_evaluation.may_raise()
            || (self.dialect.strict_operators_raise_with_operands(self.options)
                && (!other_evaluation.may_be_null()
                    || fold::raise_settles(self.context, raising, other)?)))
    }

    /// A `CASE` settles where every branch some binding reaches settles and
    /// none raises, a raise beside a value leaving the binding unsettled.
    fn case(
        &mut self,
        operand: Option<&'expression Expr>,
        conditions: &'expression [CaseWhen],
        else_result: Option<&'expression Expr>,
        evaluation: &Evaluation<C::Type>,
    ) -> Result<Verdict, C::Error> {
        let mut settles = true;
        let mut compared = true;
        let operand = match operand {
            Some(operand) => {
                let reading = self.read(operand)?;
                settles &= reading.settles;
                Some(reading.evaluation)
            }
            None => None,
        };
        let mut reachable = true;
        for when in conditions {
            if !reachable {
                break;
            }
            let condition = self.read(&when.condition)?;
            settles &= condition.settles;
            let outcomes = match (operand, condition.evaluation) {
                (Some(operand), value) => {
                    compared &= operand.zip(value).is_some_and(|(operand, value)| {
                        self.comparison_settles(operand, &BinaryOperator::Eq, value)
                    });
                    Outcomes::ANY
                }
                // `as_condition` takes the reading it converts.
                (None, condition) => {
                    condition.map_or(Outcomes::ANY, |condition| {
                        support::as_condition(condition.clone(), self.context).outcomes()
                    })
                }
            };
            if outcomes.truth {
                settles &= self.read(&when.result)?.settles;
            }
            reachable = outcomes.falsity || outcomes.null;
        }
        if reachable && let Some(else_result) = else_result {
            settles &= self.read(else_result)?.settles;
        }
        Ok(if !settles {
            Verdict::Below
        } else if compared && !evaluation.may_raise() {
            Verdict::Settles
        } else {
            Verdict::Here
        })
    }

    fn call(
        &mut self,
        function: &'expression Function,
        evaluation: &Evaluation<C::Type>,
    ) -> Result<Verdict, C::Error> {
        let FunctionArguments::List(list) = &function.args else {
            return Ok(Verdict::Here);
        };
        if function.over.is_some()
            || function.filter.is_some()
            || function.null_treatment.is_some()
            || !function.within_group.is_empty()
            || !matches!(function.parameters, FunctionArguments::None)
            || list.duplicate_treatment.is_some()
            || !list.clauses.is_empty()
        {
            return Ok(Verdict::Here);
        }
        let Some(expressions) =
            list.args.iter().map(syntax::argument_expression).collect::<Option<Vec<_>>>()
        else {
            return Ok(Verdict::Here);
        };
        let Some(evaluations) = self.operands(&expressions)? else {
            return Ok(Verdict::Below);
        };
        // The dialect and the context read the arguments as a slice.
        let arguments: Vec<Evaluation<C::Type>> = evaluations.into_iter().cloned().collect();
        // The pass asks the dialect about a name before the context.
        if !arguments.is_empty()
            && let Some(name) = support::simple_name(&function.name)
            && self.dialect.named_call(&name, &arguments, self.options, self.context).is_some()
        {
            let folds =
                self.dialect.named_call_settles(&name, &arguments, self.options, self.context);
            return Ok(if folds && !evaluation.may_raise() {
                Verdict::Settles
            } else {
                Verdict::Here
            });
        }
        let callees = self.context.callees(function)?;
        let raising_settles = self.dialect.strict_operators_raise_with_operands(self.options);
        for (raising, argument) in arguments.iter().enumerate() {
            if argument.may_raise()
                && !(raising_settles
                    && functions::raises_with_argument(
                        self.context,
                        &callees,
                        &expressions,
                        &arguments,
                        raising,
                    )?)
            {
                return Ok(Verdict::Here);
            }
        }
        Ok(if self.callees_settle(&callees, &arguments)? {
            Verdict::Settles
        } else {
            Verdict::Here
        })
    }

    fn callees_settle(
        &mut self,
        callees: &[Callee<C::Type>],
        arguments: &[Evaluation<C::Type>],
    ) -> Result<bool, C::Error> {
        let Some(first) = callees.first() else {
            return Ok(false);
        };
        if callees.iter().any(|callee| callee.kind != CalleeKind::Normal) {
            return Ok(false);
        }
        // A `NULL` argument where every callee answers `NULL` never reaches a
        // fold or a body.
        let reads_null = arguments.iter().enumerate().any(|(position, argument)| {
            argument.may_be_null()
                && !callees.iter().all(|callee| callee.null_input.nulls_at(position))
        });
        if let Some(builtin) = first.builtin
            && builtin.folds()
            && callees.iter().all(|callee| callee.builtin == Some(builtin))
        {
            for callee in callees {
                if !callee.body_folds && self.context.evaluate_body(callee, arguments)?.is_some() {
                    return Ok(false);
                }
            }
            return Ok(functions::builtin_settles(
                builtin,
                arguments,
                first.returns.as_ref(),
                reads_null,
                self.context,
            ));
        }
        let [callee] = callees else {
            return Ok(false);
        };
        // A `NULL` the callee answers for still carries the raise it declares.
        let nulled_raise = callee.null_input != NullInput::Strict
            && callee.error
            && arguments.iter().enumerate().any(|(position, argument)| {
                argument.may_be_null() && callee.null_input.nulls_at(position)
            });
        Ok(callee.builtin.is_none_or(|builtin| !builtin.folds())
            && callee.body_folds
            && !nulled_raise)
    }
}
