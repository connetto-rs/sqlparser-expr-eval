//! A `CASE` taking an outcome narrows through its arms, and a shape that
//! narrows no input still takes no outcome its reading rules out.
#![cfg(test)]

use core::convert::Infallible;

use sqlparser::{
    ast::{BinaryOperator, Expr, Function},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    Callee, Coercion, CoercionStep, CommonType, CommonTypeKind, Context, Evaluation, Guarantees,
    OperatorCoercions, OperatorDescription, Outcomes, PostgreSqlOptions, Raises, Resolved, Subject,
    Type, implied, implied_comparison,
    sql_values::postgres::{BuiltinType, PgValue},
};

const BOOLEAN_DOMAIN: u32 = 7;

const SEARCHED: &str = "CASE WHEN audience = 'everyone' THEN role <> 'admin' ELSE true END";
const SIMPLE: &str = "CASE audience WHEN 'everyone' THEN role <> 'admin' ELSE true END";

/// A context reading `audience` and `role` as non-`NULL` `text`, under a
/// catalog selecting the built-in operators when `catalog`. `results`
/// selects the common type of a `CASE`, and with `text_round_trips` the left
/// operand of every comparison converts through its text output, a
/// conversion that may change a value.
#[derive(Default)]
struct Grants {
    catalog: bool,
    results: Results,
    text_round_trips: bool,
}

/// The common type a catalog selects for the results of a `CASE`.
#[derive(Clone, Copy, Debug, Default)]
enum Results {
    /// `boolean`, which every result already is.
    #[default]
    Boolean,
    /// A domain over `boolean`, each result converting through its check,
    /// which may change a value.
    Checked,
    /// None, the context answering the `CASE` itself as never `NULL`.
    Unresolved,
}

impl Grants {
    fn catalog() -> Self {
        Self { catalog: true, ..Self::default() }
    }

    fn comparison(&self, operator: BinaryOperator) -> OperatorCoercions<BinaryOperator, u32, u32> {
        let text = Type::Builtin(BuiltinType::Text);
        let left = self.text_round_trips.then(|| {
            Coercion {
                target: text.clone(),
                steps: vec![CoercionStep::AutomaticInOut { target: text.clone() }],
            }
        });
        let right = Coercion {
            target: text.clone(),
            steps: vec![CoercionStep::LiteralInput { type_name: text }],
        };
        OperatorCoercions { operator, left, right: Some(right) }
    }
}

impl Context for Grants {
    type Reference = String;
    type Type = u32;
    type Operator = BinaryOperator;
    type Function = u32;
    type Cast = u32;
    type OperatorFamily = Infallible;
    type Error = Infallible;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, u32>>, Infallible> {
        let Expr::Identifier(identifier) = expression else { return Ok(None) };
        Ok(["audience", "role"].contains(&identifier.value.as_str()).then(|| {
            Resolved {
                reference: identifier.value.clone(),
                evaluation: Evaluation::unknown(Type::Builtin(BuiltinType::Text))
                    .with_null(false)
                    .with_raises(Raises::Never),
            }
        }))
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Infallible> {
        Ok(Vec::new())
    }

    fn has_catalog(&self) -> bool {
        self.catalog
    }

    fn expression(&mut self, expression: &Expr) -> Result<Option<Evaluation<u32>>, Infallible> {
        Ok((matches!(self.results, Results::Unresolved) && matches!(expression, Expr::Case { .. }))
            .then(|| Evaluation::unknown(None).with_null(false)))
    }

    fn domain_base(&self, handle: &u32) -> Option<Type<u32>> {
        (*handle == BOOLEAN_DOMAIN).then_some(Type::Builtin(BuiltinType::Boolean))
    }

    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<OperatorCoercions<BinaryOperator, u32, u32>>, Infallible> {
        Ok(match expression {
            Expr::BinaryOp { op, .. } => Some(self.comparison(op.clone())),
            _ => None,
        })
    }

    fn case_comparison(
        &mut self,
        _: &Expr,
        _: usize,
    ) -> Result<Option<OperatorCoercions<BinaryOperator, u32, u32>>, Infallible> {
        Ok(Some(self.comparison(BinaryOperator::Eq)))
    }

    fn operator(
        &mut self,
        operator: &BinaryOperator,
    ) -> Result<Option<OperatorDescription<BinaryOperator, u32, Infallible, u32>>, Infallible> {
        Ok(Some(OperatorDescription::builtin(
            operator.clone(),
            Type::Builtin(BuiltinType::Boolean),
        )))
    }

    fn common_type(
        &mut self,
        _: CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<CommonType<u32, u32>>, Infallible> {
        let (target, steps) = match self.results {
            Results::Boolean => (Type::Builtin(BuiltinType::Boolean), Vec::new()),
            Results::Checked => {
                (
                    Type::Catalog(BOOLEAN_DOMAIN),
                    vec![CoercionStep::DomainCheck { domain: BOOLEAN_DOMAIN }],
                )
            }
            Results::Unresolved => return Ok(None),
        };
        Ok(Some(CommonType {
            target: target.clone(),
            inputs: inputs
                .iter()
                .map(|_| Coercion { target: target.clone(), steps: steps.clone() })
                .collect(),
        }))
    }
}

/// The PostgreSQL expression `sql`.
fn parse(sql: &str) -> Expr {
    Parser::new(&PostgreSqlDialect {})
        .try_with_sql(sql)
        .expect("SQL parses")
        .parse_expr()
        .expect("expression parses")
}

/// `guarantees` with `column` holding only `value`.
fn pinned(
    mut guarantees: Guarantees<String, u32>,
    column: &str,
    value: &str,
) -> Guarantees<String, u32> {
    guarantees.restrict(
        Subject::Reference(column.to_owned()),
        Evaluation::known(PgValue::Text(value.to_owned()), Type::Builtin(BuiltinType::Text)),
    );
    guarantees
}

/// What `sql` taking one of `outcomes` under `guarantees` implies in
/// `context`.
fn implied_by(
    context: &mut Grants,
    sql: &str,
    outcomes: Outcomes,
    guarantees: &Guarantees<String, u32>,
) -> Guarantees<String, u32> {
    implied(
        &parse(sql),
        outcomes,
        &PostgreSqlDialect {},
        &PostgreSqlOptions::default(),
        context,
        guarantees,
    )
    .expect("infallible context")
}

/// Whether `column` may still hold `value` under `guarantees`.
fn may_hold(guarantees: &Guarantees<String, u32>, column: &str, value: &str) -> bool {
    guarantees
        .reference(&column.to_owned())
        .is_none_or(|evaluation| evaluation.may_be(&PgValue::Text(value.to_owned())))
}

/// The one value `column` holds under `guarantees`.
fn held<'a>(guarantees: &'a Guarantees<String, u32>, column: &str) -> Option<&'a str> {
    match guarantees.reference(&column.to_owned())?.constant()? {
        PgValue::Text(value) => Some(value),
        _ => None,
    }
}

#[test]
fn a_case_check_refutes_the_row_it_forbids() {
    let row = pinned(pinned(Guarantees::new(), "audience", "everyone"), "role", "admin");
    for results in [Results::Boolean, Results::Checked] {
        let mut context = Grants { results, ..Grants::catalog() };
        for sql in [SEARCHED, SIMPLE] {
            assert!(
                implied_by(&mut context, sql, Outcomes::NOT_FALSE, &row).is_impossible(),
                "{sql} {results:?}",
            );
        }
    }
}

#[test]
fn a_case_check_narrows_the_column_its_taken_arm_reads() {
    let everyone = pinned(Guarantees::new(), "audience", "everyone");
    for (mut context, narrows) in [
        (Grants::catalog(), true),
        (Grants::default(), true),
        // A checked result may change its value, so its inputs stay open.
        (Grants { results: Results::Checked, ..Grants::catalog() }, false),
    ] {
        for sql in [SEARCHED, SIMPLE] {
            let narrowed = implied_by(&mut context, sql, Outcomes::NOT_FALSE, &everyone);
            assert!(!narrowed.is_impossible(), "{sql}");
            assert_eq!(may_hold(&narrowed, "role", "admin"), !narrows, "{sql}");
        }
    }
}

#[test]
fn a_false_case_takes_the_only_arm_that_can_be_false() {
    for mut context in [Grants::catalog(), Grants::default()] {
        for sql in [SEARCHED, SIMPLE] {
            let narrowed = implied_by(&mut context, sql, Outcomes::FALSE, &Guarantees::new());
            assert_eq!(held(&narrowed, "audience"), Some("everyone"), "{sql}");
            assert_eq!(held(&narrowed, "role"), Some("admin"), "{sql}");
        }
    }
}

#[test]
fn a_later_arm_needs_every_earlier_condition_untrue() {
    for mut context in [Grants::catalog(), Grants::default()] {
        for sql in [
            "CASE WHEN audience = 'a' THEN false WHEN role = 'b' THEN true END",
            "CASE audience WHEN 'a' THEN false ELSE role = 'b' END",
        ] {
            let narrowed = implied_by(&mut context, sql, Outcomes::TRUE, &Guarantees::new());
            assert!(!may_hold(&narrowed, "audience", "a"), "{sql}");
            assert_eq!(held(&narrowed, "role"), Some("b"), "{sql}");
        }
    }
}

#[test]
fn a_case_without_else_is_null_past_its_arms() {
    let sql = "CASE WHEN audience = 'a' THEN true END";
    for mut context in [Grants::catalog(), Grants::default()] {
        let narrowed = implied_by(&mut context, sql, Outcomes::NULL, &Guarantees::new());
        assert!(!may_hold(&narrowed, "audience", "a"));
        assert!(implied_by(&mut context, sql, Outcomes::FALSE, &Guarantees::new()).is_impossible());
    }
}

#[test]
fn a_decisive_arm_leaves_no_row_for_later_arms() {
    let sql = "CASE WHEN audience = 'everyone' THEN role <> 'admin' \
               WHEN role = 'admin' THEN true ELSE true END";
    let everyone = pinned(Guarantees::new(), "audience", "everyone");
    for mut context in [Grants::catalog(), Grants::default()] {
        let narrowed = implied_by(&mut context, sql, Outcomes::TRUE, &everyone);
        assert!(!may_hold(&narrowed, "role", "admin"));
    }
}

#[test]
fn a_case_without_a_common_type_narrows_no_arm() {
    let sql = "CASE WHEN audience = 'a' THEN true END";
    let resolved = implied_by(&mut Grants::catalog(), sql, Outcomes::TRUE, &Guarantees::new());
    assert_eq!(held(&resolved, "audience"), Some("a"));
    let mut context = Grants { results: Results::Unresolved, ..Grants::catalog() };
    let narrowed = implied_by(&mut context, sql, Outcomes::TRUE, &Guarantees::new());
    assert!(!narrowed.is_impossible());
    assert!(may_hold(&narrowed, "audience", "b"));
}

#[test]
fn a_comparison_that_narrows_nothing_still_refutes() {
    let mut context = Grants { text_round_trips: true, ..Grants::catalog() };
    let admin = pinned(Guarantees::new(), "role", "admin");
    assert!(implied_by(&mut context, "role = 'guest'", Outcomes::TRUE, &admin).is_impossible());
    let open = implied_by(&mut context, "role = 'guest'", Outcomes::FALSE, &Guarantees::new());
    assert!(!open.is_impossible());
    assert!(may_hold(&open, "role", "guest"));
    let expression = parse("role = 'guest'");
    let Expr::BinaryOp { left, right, .. } = &expression else { panic!("comparison") };
    let plan = context.comparison(BinaryOperator::Eq);
    for (outcomes, refuted) in [(Outcomes::TRUE, true), (Outcomes::FALSE, false)] {
        let narrowed = implied_comparison(
            left,
            right,
            Some(&plan),
            outcomes,
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            &mut context,
            &admin,
        )
        .expect("infallible context");
        assert_eq!(narrowed.is_impossible(), refuted, "{outcomes:?}");
    }
}
