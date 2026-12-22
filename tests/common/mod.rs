//! The context and helpers the integration tests and the benchmarks read
//! the public API through.

use sqlparser::{
    ast::{
        ArrayElemTypeDef, DataType, Expr, Function, ObjectName, ObjectNamePart, Query, SelectItem,
        SetExpr, Statement, Value, ValueWithSpan,
    },
    dialect::PostgreSqlDialect,
    parser::{Parser, ParserError},
};
use sqlparser_expr_eval::{
    Builtin, Callee, CalleeKind, Context, Evaluation, Guarantees, NullInput, NullResult, Planning,
    QueryEvaluation, Raises, Resolved, TextRules, Type, Unlisted, Values, Volatility, builtin_type,
    syntax::is_reference,
};

/// What a checking type's checks make of a value converted to it.
pub type Check = fn(Evaluation<String>) -> Evaluation<String>;

/// A context that resolves a fixed set of columns, callees, collations,
/// named types and domain checks and one nested query.
pub struct Ctx {
    pub columns: Vec<(String, Evaluation<String>)>,
    pub callees: Vec<(String, Callee<String>)>,
    pub collations: Vec<(String, TextRules)>,
    pub types: Vec<(String, Type<String>)>,
    pub enums: Vec<(String, Vec<String>)>,
    pub domains: Vec<(String, Type<String>)>,
    /// The named types that check a converted value, each with what its
    /// checks make of one, read the same over an array of the type.
    pub checks: Vec<(String, Check)>,
    pub query: Option<QueryEvaluation<String>>,
    /// How the engine plans the references and answered nodes named by
    /// their SQL text, each other one planned as the default plans it.
    pub plannings: Vec<(String, Planning)>,
    /// The nodes the context answers through `expression`, keyed by their
    /// SQL text.
    pub answers: Vec<(String, Evaluation<String>)>,
    /// The scope the columns are read in, which names each reference it
    /// resolves, as a nested query's column is another one than an outer
    /// column spelled alike.
    pub scope: Option<String>,
}

impl Ctx {
    /// A context resolving `columns` and nothing else.
    pub fn with_columns(columns: Vec<(String, Evaluation<String>)>) -> Self {
        Self {
            columns,
            callees: Vec::new(),
            collations: Vec::new(),
            types: Vec::new(),
            enums: Vec::new(),
            domains: Vec::new(),
            checks: Vec::new(),
            query: None,
            plannings: Vec::new(),
            answers: Vec::new(),
            scope: None,
        }
    }

    /// The context with `callee` resolving calls to `name`.
    pub fn with_callee(mut self, name: &str, callee: Callee<String>) -> Self {
        self.callees.push((name.to_string(), callee));
        self
    }

    fn check(&self, handle: &str) -> Option<Check> {
        self.checks.iter().find(|(known, _)| handle == known).map(|(_, check)| *check)
    }
}

impl Context for Ctx {
    type Reference = String;
    type Type = String;
    type Operator = core::convert::Infallible;
    type Function = core::convert::Infallible;
    type Cast = core::convert::Infallible;
    type OperatorFamily = core::convert::Infallible;
    type Error = ParserError;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<Self::Reference, String>>, Self::Error> {
        let name = match expression {
            Expr::Identifier(ident) => Some(ident.value.clone()),
            Expr::CompoundIdentifier(parts) if parts.len() == 1 => Some(parts[0].value.clone()),
            Expr::Value(ValueWithSpan { value: Value::Placeholder(name), .. }) => {
                Some(name.clone())
            }
            _ => None,
        };
        let Some(name) = name else {
            return Ok(None);
        };
        let Some((_, evaluation)) = self.columns.iter().find(|(key, _)| *key == name) else {
            return Ok(None);
        };
        let reference = match &self.scope {
            Some(scope) => format!("{scope}.{name}"),
            None => name,
        };
        Ok(Some(Resolved { reference, evaluation: evaluation.clone() }))
    }

    fn callees(&mut self, call: &Function) -> Result<Vec<Callee<String>>, Self::Error> {
        let Some(name) = call.name.0.last().and_then(ObjectNamePart::as_ident) else {
            return Ok(Vec::new());
        };
        let name = name.value.to_lowercase();
        Ok(self
            .callees
            .iter()
            .filter(|(callee_name, _)| *callee_name == name)
            .map(|(_, callee)| callee.clone())
            .collect())
    }

    fn expression(&mut self, expression: &Expr) -> Result<Option<Evaluation<String>>, Self::Error> {
        if self.answers.is_empty() {
            return Ok(None);
        }
        let sql = expression.to_string();
        Ok(self.answers.iter().find(|(known, _)| *known == sql).map(|(_, answer)| answer.clone()))
    }

    fn query(
        &mut self,
        _query: &Query,
        _guarantees: &Guarantees<Self::Reference, String>,
    ) -> Result<QueryEvaluation<String>, Self::Error> {
        Ok(self.query.clone().unwrap_or_else(QueryEvaluation::unknown))
    }

    fn collation(&mut self, name: &ObjectName) -> Result<TextRules, Self::Error> {
        let name = name.0.last().and_then(ObjectNamePart::as_ident);
        Ok(self
            .collations
            .iter()
            .find(|(known, _)| name.is_some_and(|name| name.value == *known))
            .map_or(TextRules::UNKNOWN, |(_, rules)| *rules))
    }

    fn data_type(&self, data_type: &DataType) -> Option<Type<String>> {
        if let Some(builtin) = builtin_type(data_type) {
            return Some(Type::Builtin(builtin));
        }
        if let DataType::Array(ArrayElemTypeDef::SquareBracket(element, _)) = data_type {
            return self.data_type(element)?.array(self);
        }
        let DataType::Custom(name, modifiers) = data_type else { return None };
        if !modifiers.is_empty() {
            return Some(Type::Catalog(data_type.to_string()));
        }
        let name = &name.0.last()?.as_ident()?.value;
        Some(
            self.types
                .iter()
                .find(|(known, _)| name == known)
                .map_or_else(|| Type::Catalog(name.clone()), |(_, ty)| ty.clone()),
        )
    }

    fn enum_labels(&self, handle: &String) -> Option<&[String]> {
        self.enums.iter().find(|(name, _)| name == handle).map(|(_, labels)| labels.as_slice())
    }

    fn type_name(&self, handle: &String) -> Option<std::borrow::Cow<'_, str>> {
        Some(handle.clone().into())
    }

    fn domain_base(&self, handle: &String) -> Option<Type<String>> {
        self.domains.iter().find(|(name, _)| name == handle).map(|(_, base)| base.clone())
    }

    fn array_element(&self, handle: &String) -> Option<Type<String>> {
        handle.strip_suffix("[]").map(|name| Type::Catalog(name.into()))
    }

    fn array_type(&self, element: &Type<String>) -> Option<Type<String>> {
        match element {
            Type::Builtin(_) => None,
            Type::Catalog(handle) => Some(Type::Catalog(format!("{handle}[]"))),
        }
    }

    fn cast_checks(&mut self, handle: &String) -> Result<bool, Self::Error> {
        Ok(self.check(handle).is_some())
    }

    fn checked_cast(
        &mut self,
        handle: &String,
        converted: Evaluation<String>,
    ) -> Result<Evaluation<String>, Self::Error> {
        Ok(match self.check(handle) {
            Some(check) => check(converted),
            None => converted,
        })
    }

    fn planning(&mut self, expression: &Expr) -> Result<Planning, Self::Error> {
        let sql = if self.plannings.is_empty() { None } else { Some(expression.to_string()) };
        let named = self.plannings.iter().find(|(known, _)| Some(known) == sql.as_ref());
        Ok(match named {
            Some((_, planning)) => *planning,
            None if is_reference(expression) => Planning::RunTime,
            None => Planning::MaybeConstant,
        })
    }
}

/// A non-raising column of `ty` with unlisted values, nullable when `null`.
pub fn column(ty: Type<String>, null: bool) -> Evaluation<String> {
    Evaluation::new(ty, null, Raises::Never, Values::Unlisted(Unlisted::any()))
}

/// The expression of `SELECT expression`, parsed as PostgreSQL.
pub fn parse(expression: &str) -> Expr {
    let statements =
        Parser::parse_sql(&PostgreSqlDialect {}, &format!("SELECT {expression}")).expect("parses");
    let Statement::Query(query) = &statements[0] else {
        panic!("the test statement is a query");
    };
    let SetExpr::Select(select) = query.body.as_ref() else {
        panic!("the test query is a select");
    };
    let [SelectItem::UnnamedExpr(expr)] = select.projection.as_slice() else {
        panic!("the test select projects one expression");
    };
    expr.clone()
}

/// A callee that folds the built-in `builtin`, returns `returns`, is strict,
/// returns `NULL` only on `NULL` input and raises where its fold does.
pub fn builtin_callee(builtin: Builtin, returns: Type<String>) -> Callee<String> {
    Callee::new(
        Some(builtin),
        NullInput::Strict,
        NullResult::OnlyOnNullInput,
        Volatility::Immutable,
        CalleeKind::Normal,
        returns,
        false,
        true,
        false,
        0,
    )
}
