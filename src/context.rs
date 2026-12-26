//! What the evaluator asks of the scope an expression is read in.

use alloc::{borrow::Cow, string::String, vec::Vec};
use core::{convert::Infallible, fmt::Debug};

use sqlparser::ast::{Cte, DataType, Expr, Function, ObjectName, Query, Select};

use super::{Evaluation, Guarantees, TextRules, Type, builtin_type};
use crate::{Parsing, Raises};

/// A reference the context resolved, with what it can hold.
#[derive(Debug, Clone)]
pub struct Resolved<Reference, Handle = core::convert::Infallible> {
    /// The identity guarantees about the reference are keyed by. Two
    /// spellings resolve to equal references only where they reach the same
    /// column, which [`crate::bare_literals`] reads as leave to write a
    /// qualified name bare.
    pub reference: Reference,
    /// What the reference can hold before any guarantee narrows it.
    pub evaluation: Evaluation<Handle>,
}

/// What a `NULL` argument does to a call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NullInput {
    /// Any `NULL` argument makes the call `NULL`.
    Strict,
    /// The function runs on `NULL` input, and a `NULL` at one of these
    /// argument positions makes the call `NULL`.
    CalledOnNull(Vec<usize>),
}

impl NullInput {
    /// Whether a `NULL` argument at `position` makes the call `NULL`.
    pub(crate) fn nulls_at(&self, position: usize) -> bool {
        match self {
            Self::Strict => true,
            Self::CalledOnNull(positions) => positions.contains(&position),
        }
    }
}

/// Where a `NULL` result of a call comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NullResult {
    /// Only from a `NULL` argument at a position [`NullInput`] names, so a
    /// call with no such argument never returns `NULL`.
    OnlyOnNullInput,
    /// From any input, `NULL` or not.
    AnyInput,
}

/// How a function's result may change between calls with equal arguments,
/// ordered from the least volatile.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Volatility {
    /// Fixed by the arguments.
    Immutable,
    /// Fixed within one statement.
    Stable,
    /// May change at every call.
    Volatile,
}

/// How the engine plans a node whose parts the evaluator does not read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Planning {
    /// Computed as the expression runs.
    RunTime,
    /// Folded to a constant by some plans and computed at run time by others.
    MaybeConstant,
    /// Folded to a constant before the expression runs.
    Constant,
}

/// The kind of routine a call reaches.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CalleeKind {
    /// An ordinary function.
    Normal,
    /// An aggregate.
    Aggregate,
    /// A window function.
    Window,
}

/// The PostgreSQL built-in functions the evaluator recognises. Each one with a
/// fold is read as raising only where its fold does, and the others as any
/// declared function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Builtin {
    /// `length(text)`, `char_length`, `character_length`: characters.
    Length,
    /// `octet_length(text)`: bytes in the database encoding.
    OctetLength,
    /// `lower(text)`.
    Lower,
    /// `upper(text)`.
    Upper,
    /// `btrim(text[, text])`.
    Btrim,
    /// `abs` over integers, `numeric` and `double precision`.
    Abs,
    /// `concat("any", ...)`.
    Concat,
    /// `concat_ws(text, "any", ...)`.
    ConcatWs,
    /// `num_nonnulls(VARIADIC "any")` counts the arguments that are not
    /// `NULL`.
    NumNonnulls,
    /// `num_nulls(VARIADIC "any")` counts the `NULL` arguments.
    NumNulls,
    /// `string_to_array(text, text[, text])`.
    StringToArray,
    /// `ceil` and `ceiling` over `numeric` and `double precision`.
    Ceil,
    /// `floor` over `numeric` and `double precision`.
    Floor,
    /// `sign(numeric)`, `sign(double precision)`.
    Sign,
    /// `mod` over two integers of one width or two `numeric`.
    Mod,
    /// `extract(text, date | time | timetz | timestamp | timestamptz |
    /// interval)`.
    Extract,
    /// `cardinality(anyarray)` counts every element over all dimensions.
    Cardinality,
    /// `array_length(anyarray, integer)` is the length of one dimension.
    ArrayLength,
    /// `array_lower(anyarray, integer)` is the lower bound of one dimension.
    ArrayLower,
    /// `array_upper(anyarray, integer)` is the upper bound of one dimension.
    ArrayUpper,
    /// `array_ndims(anyarray)` counts the dimensions.
    ArrayNdims,
    /// `date_trunc(text, timestamp | interval | timestamptz[, text])`.
    DateTrunc,
    /// `left(text, integer)`.
    Left,
    /// `right(text, integer)`.
    Right,
    /// `substr`, `substring` over `(text, integer[, integer])`.
    Substring,
    /// `strpos(text, text)`, `position(text, text)`.
    Strpos,
    /// `starts_with(text, text)`.
    StartsWith,
    /// `replace(text, text, text)`.
    Replace,
    /// `round(numeric[, integer])`, `round(double precision)`.
    Round,
    /// `trunc(numeric[, integer])`, `trunc(double precision)`.
    Trunc,
    /// `sqrt(double precision)`.
    Sqrt,
    /// `count`.
    Count,
    /// `min`, the aggregate and SQLite's function of several arguments.
    Min,
    /// `max`, the aggregate and SQLite's function of several arguments.
    Max,
    /// `avg`.
    Avg,
    /// `sum`.
    Sum,
    /// `power` and `pow`.
    Power,
    /// `make_date(integer, integer, integer)`.
    MakeDate,
    /// `make_timestamp(integer, integer, integer, integer, integer, double
    /// precision)`.
    MakeTimestamp,
    /// `to_timestamp(double precision)` and `to_timestamp(text, text)`.
    ToTimestamp,
}

impl Builtin {
    /// Resolves an unqualified lowercase `pg_catalog` function name.
    #[must_use]
    pub fn from_postgres_name(name: &str) -> Option<Self> {
        Some(match name {
            "length" | "char_length" | "character_length" => Self::Length,
            "octet_length" => Self::OctetLength,
            "lower" => Self::Lower,
            "upper" => Self::Upper,
            "btrim" => Self::Btrim,
            "abs" => Self::Abs,
            "concat" => Self::Concat,
            "concat_ws" => Self::ConcatWs,
            "num_nonnulls" => Self::NumNonnulls,
            "num_nulls" => Self::NumNulls,
            "string_to_array" => Self::StringToArray,
            "ceil" | "ceiling" => Self::Ceil,
            "floor" => Self::Floor,
            "sign" => Self::Sign,
            "mod" => Self::Mod,
            "extract" => Self::Extract,
            "cardinality" => Self::Cardinality,
            "array_length" => Self::ArrayLength,
            "array_lower" => Self::ArrayLower,
            "array_upper" => Self::ArrayUpper,
            "array_ndims" => Self::ArrayNdims,
            "date_trunc" => Self::DateTrunc,
            "left" => Self::Left,
            "right" => Self::Right,
            "substr" | "substring" => Self::Substring,
            "strpos" | "position" => Self::Strpos,
            "starts_with" => Self::StartsWith,
            "replace" => Self::Replace,
            "round" => Self::Round,
            "trunc" => Self::Trunc,
            "sqrt" => Self::Sqrt,
            "count" => Self::Count,
            "min" => Self::Min,
            "max" => Self::Max,
            "avg" => Self::Avg,
            "sum" => Self::Sum,
            "power" | "pow" => Self::Power,
            "make_date" => Self::MakeDate,
            "make_timestamp" => Self::MakeTimestamp,
            "to_timestamp" => Self::ToTimestamp,
            _ => return None,
        })
    }

    /// Whether the evaluator folds the builtin's values.
    pub(crate) const fn folds(self) -> bool {
        !matches!(self, Self::Min | Self::Max | Self::Avg | Self::Sum | Self::Power)
    }
}

/// One function a call may reach.
#[expect(clippy::struct_excessive_bools, reason = "each flag is an independent catalog property")]
#[derive(Debug, Clone)]
#[non_exhaustive]
pub struct Callee<Handle = core::convert::Infallible> {
    /// The built-in this is, when the evaluator knows how to fold it.
    pub builtin: Option<Builtin>,
    /// What a `NULL` argument does.
    pub null_input: NullInput,
    /// Where a `NULL` result comes from.
    pub null_result: NullResult,
    /// Whether equal arguments give equal results.
    pub volatility: Volatility,
    /// Ordinary, aggregate or window.
    pub kind: CalleeKind,
    /// The declared result type.
    pub returns: Option<Type<Handle>>,
    /// Whether the function returns a set of rows.
    pub returns_set: bool,
    /// Whether running the function may raise an error. The evaluator
    /// tightens it with what it reads of a builtin and of a body
    /// [`Context::evaluate_body`] answers.
    pub error: bool,
    /// Whether the planner may inline the function's body into the call and
    /// fold the constants of the inlined body before the call runs, which
    /// PostgreSQL does for a `LANGUAGE sql` function.
    pub inlinable: bool,
    /// A token the context reads back in [`Context::evaluate_body`].
    pub token: usize,
    /// Whether [`Context::evaluate_body`] answers one value, `NULL` or a raise
    /// whenever every argument is one value or `NULL`.
    pub body_folds: bool,
}

impl<Handle> Callee<Handle> {
    /// The callee with its declared reading.
    #[must_use]
    #[expect(
        clippy::too_many_arguments,
        reason = "every field is a separate fact a context states, and the struct is non-exhaustive"
    )]
    pub fn new(
        builtin: Option<Builtin>,
        null_input: NullInput,
        null_result: NullResult,
        volatility: Volatility,
        kind: CalleeKind,
        returns: impl Into<Option<Type<Handle>>>,
        returns_set: bool,
        error: bool,
        inlinable: bool,
        token: usize,
    ) -> Self {
        Self {
            builtin,
            null_input,
            null_result,
            volatility,
            kind,
            returns: returns.into(),
            returns_set,
            error,
            inlinable,
            token,
            body_folds: false,
        }
    }

    /// The callee with `body_folds` declared.
    #[must_use]
    pub fn with_body_folds(mut self, body_folds: bool) -> Self {
        self.body_folds = body_folds;
        self
    }

    /// Whether a call writing `arity` arguments may return `NULL` while
    /// every argument at a position [`NullInput`] names is non-`NULL`. A
    /// position past the written arguments names a defaulted one, whose
    /// value the call does not show.
    pub(crate) fn nulls_on_non_null_arguments(&self, arity: usize) -> bool {
        match (self.null_result, &self.null_input) {
            (NullResult::AnyInput, _) => true,
            (NullResult::OnlyOnNullInput, NullInput::Strict) => false,
            (NullResult::OnlyOnNullInput, NullInput::CalledOnNull(positions)) => {
                positions.iter().any(|&position| position >= arity)
            }
        }
    }
}

/// Which row counts a query may return.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub struct Rows {
    /// Whether it may return no row.
    pub none: bool,
    /// Whether it may return exactly one row.
    pub one: bool,
    /// Whether it may return more than one row.
    pub many: bool,
}

impl Rows {
    /// The row counts a query may return.
    #[must_use]
    pub fn new(none: bool, one: bool, many: bool) -> Self {
        Self { none, one, many }
    }

    /// Any number of rows.
    pub const ANY: Self = Self { none: true, one: true, many: true };
    /// No row at all.
    pub const NONE: Self = Self { none: true, one: false, many: false };
    /// Exactly one row.
    pub const ONE: Self = Self { none: false, one: true, many: false };
}

/// What a query can return.
#[derive(Debug, Clone)]
#[non_exhaustive]
pub struct QueryEvaluation<Handle = core::convert::Infallible> {
    /// The row counts it may return.
    pub rows: Rows,
    /// What each output column can hold over the rows it returns, `None`
    /// when the outputs are not enumerated.
    pub columns: Option<Vec<Evaluation<Handle>>>,
    /// Whether running it may raise an error.
    pub error: bool,
    /// What PostgreSQL may raise while it parses the query, `None` where the
    /// context does not tell.
    parsing: Option<Parsing>,
}

impl<Handle> QueryEvaluation<Handle> {
    /// The query's reading, with its row counts, output columns and error.
    ///
    /// Until [`Self::with_parsing`] tells otherwise, PostgreSQL may raise the
    /// `error` while it parses the query, which leaves unknown what it reports
    /// for an expression it refuses around the query.
    #[must_use]
    pub fn new(rows: Rows, columns: Option<Vec<Evaluation<Handle>>>, error: bool) -> Self {
        Self { rows, columns, error, parsing: None }
    }

    /// The same reading where PostgreSQL may raise `parsing` while it parses
    /// the query, every clause included, and any other error only once it
    /// runs the query, such as a missing `SELECT` privilege.
    ///
    /// ```
    /// use sqlparser_expr_eval::{Parsing, QueryEvaluation, Rows};
    ///
    /// // `SELECT id FROM t WHERE id / 0 > 1` parses.
    /// let query = QueryEvaluation::<()>::new(Rows::ANY, None, true).with_parsing(Parsing::default());
    /// assert!(query.error);
    /// ```
    #[must_use]
    pub fn with_parsing(mut self, parsing: Parsing) -> Self {
        self.parsing = Some(parsing);
        self
    }

    /// Takes what PostgreSQL may raise while it parses the query.
    pub(crate) fn take_parsing(&mut self) -> Parsing {
        self.parsing
            .take()
            .unwrap_or_else(|| if self.error { Parsing::unmodelled() } else { Parsing::default() })
    }

    /// A query about which nothing is known.
    #[must_use]
    pub fn unknown() -> Self {
        Self::new(Rows::ANY, None, true)
    }
}

/// The scope an expression is evaluated in.
///
/// The context resolves names, calls and subqueries, and may answer a whole
/// expression it knows better than its parts tell. The dialect an
/// expression is evaluated under is passed to the entry points, and nothing
/// the context answers depends on it.
pub trait Context {
    /// The identity of a resolved reference.
    type Reference: Clone + Ord + Debug;
    /// The identity of a catalog type.
    type Type: Clone + Ord + Debug;
    /// The identity of a catalog operator.
    type Operator: Clone + Ord + Debug;
    /// The identity of a catalog function.
    type Function: Clone + Ord + Debug;
    /// The identity of a catalog cast.
    type Cast: Clone + Ord + Debug;
    /// The identity of a btree operator family.
    type OperatorFamily: Clone + Ord + Debug;
    /// The error resolution may raise.
    type Error;

    /// Whether catalog resolution replaces built-in inference.
    fn has_catalog(&self) -> bool {
        false
    }

    /// Describes a catalog operator.
    ///
    /// # Errors
    /// Returns the catalog's lookup error.
    #[expect(clippy::type_complexity, reason = "catalog identities have distinct handle kinds")]
    fn operator(
        &mut self,
        handle: &Self::Operator,
    ) -> Result<
        Option<
            crate::OperatorDescription<
                Self::Operator,
                Self::Function,
                Self::OperatorFamily,
                Self::Type,
            >,
        >,
        Self::Error,
    > {
        let _ = handle;
        Ok(None)
    }

    /// Describes a catalog function.
    ///
    /// # Errors
    /// Returns the catalog's lookup error.
    fn function(
        &mut self,
        handle: &Self::Function,
    ) -> Result<Option<Callee<Self::Type>>, Self::Error> {
        let _ = handle;
        Ok(None)
    }

    /// Describes a catalog cast.
    ///
    /// # Errors
    /// Returns the catalog's lookup or type modifier error.
    fn cast(
        &mut self,
        handle: &Self::Cast,
        typmod: Option<i32>,
    ) -> Result<Option<crate::CastDescription<Self::Function>>, Self::Error> {
        let _ = (handle, typmod);
        Ok(None)
    }

    /// Resolves a written cast at its original occurrence.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    fn explicit_cast(
        &mut self,
        cast: &Expr,
        source: &Type<Self::Type>,
    ) -> Result<crate::CastResolution<Self::Cast, Self::Type>, Self::Error> {
        let _ = (cast, source);
        Ok(crate::CastResolution::Unresolved)
    }

    /// Resolves an explicit cast from `source` to `target`, applying the type
    /// modifier a built-in `target` carries, as PostgreSQL casts each element
    /// of an `ARRAY[...]` constructor a written cast is pushed into.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    fn explicit_coercion(
        &mut self,
        source: &Type<Self::Type>,
        target: &Type<Self::Type>,
    ) -> Result<crate::CastResolution<Self::Cast, Self::Type>, Self::Error> {
        let _ = (source, target);
        Ok(crate::CastResolution::Unresolved)
    }

    /// Resolves an operator at its original occurrence, or as
    /// [`crate::bare_literals`] writes its operands, including the equality
    /// selected by `NULLIF`, `None` when the context does not resolve it.
    ///
    /// Backward inference requires a modeled built-in and value-preserving
    /// conversions.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    #[expect(
        clippy::type_complexity,
        reason = "resolution preserves distinct catalog handle kinds"
    )]
    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<crate::OperatorCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error>
    {
        let _ = expression;
        Ok(None)
    }

    /// Resolves the equality of a simple `CASE` arm at its zero-based position.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    #[expect(
        clippy::type_complexity,
        reason = "resolution preserves distinct catalog handle kinds"
    )]
    fn case_comparison(
        &mut self,
        expression: &Expr,
        position: usize,
    ) -> Result<Option<crate::OperatorCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error>
    {
        let _ = (expression, position);
        Ok(None)
    }

    /// Resolves the conversion surrounding a stored expression's root.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    #[expect(clippy::type_complexity, reason = "conversions preserve catalog handle kinds")]
    fn root_conversion(
        &mut self,
        root: &Expr,
    ) -> Result<Option<crate::Coercion<Self::Cast, Self::Type>>, Self::Error> {
        let _ = root;
        Ok(None)
    }

    /// Resolves a function call at its original occurrence, or as
    /// [`crate::bare_literals`] or [`crate::predicate::clause_implies`]
    /// writes its arguments, `None` when the context does not resolve it.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    #[expect(
        clippy::type_complexity,
        reason = "resolution preserves distinct catalog handle kinds"
    )]
    fn call_resolution(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<crate::CallResolution<Self::Function, Self::Cast, Self::Type>>, Self::Error>
    {
        let _ = expression;
        Ok(None)
    }

    /// Resolves a membership list at its original occurrence.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    #[expect(
        clippy::type_complexity,
        reason = "resolution preserves distinct catalog handle kinds"
    )]
    fn membership_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<
        Option<crate::MembershipCoercions<Self::Operator, Self::Cast, Self::Type>>,
        Self::Error,
    > {
        let _ = expression;
        Ok(None)
    }

    /// Resolves a quantified comparison at its original occurrence, or as
    /// [`crate::bare_literals`] writes its operands, `None` when the context
    /// does not resolve it.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    #[expect(
        clippy::type_complexity,
        reason = "resolution preserves distinct catalog handle kinds"
    )]
    fn quantified_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<
        Option<crate::QuantifiedCoercions<Self::Operator, Self::Cast, Self::Type>>,
        Self::Error,
    > {
        let _ = expression;
        Ok(None)
    }

    /// Resolves a comparison between two row constructors at its original
    /// occurrence, one field comparison per field pair in written order with
    /// `None` for an unproved field.
    ///
    /// The comparison is `=`, `<>`, `<`, `<=`, `>` or `>=`, each field
    /// compared by the operator of that name, or `IS [NOT] DISTINCT FROM`,
    /// each field compared by `=`.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    #[expect(
        clippy::type_complexity,
        reason = "resolution preserves distinct catalog handle kinds"
    )]
    fn row_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<
        Option<Vec<Option<crate::OperatorCoercions<Self::Operator, Self::Cast, Self::Type>>>>,
        Self::Error,
    > {
        let _ = expression;
        Ok(None)
    }

    /// Resolves a range comparison at its original occurrence.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    #[expect(
        clippy::type_complexity,
        reason = "resolution preserves distinct catalog handle kinds"
    )]
    fn range_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<crate::RangeCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error>
    {
        let _ = expression;
        Ok(None)
    }

    /// Resolves a pattern match at its original occurrence.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    #[expect(
        clippy::type_complexity,
        reason = "resolution preserves distinct catalog handle kinds"
    )]
    fn pattern_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<
        Option<crate::PatternCoercions<Self::Operator, Self::Function, Self::Cast, Self::Type>>,
        Self::Error,
    > {
        let _ = expression;
        Ok(None)
    }

    /// The SQLSTATE PostgreSQL raises while it parses `expression` when it
    /// cannot resolve the operator, function or common type `expression`
    /// names, such as `42725` for an operator it cannot choose among
    /// candidates.
    ///
    /// Where it refuses a comparison of two rows, the first field
    /// [`Self::row_coercions`] leaves unproved is the refused one. Where it
    /// refuses the lower comparison of a range, it does so whatever the upper
    /// bound, since PostgreSQL resolves that comparison first. Where it
    /// refuses a comparison of a simple `CASE`, the first arm
    /// [`Self::case_comparison`] leaves unresolved is the refused one.
    ///
    /// Only a dialect that resolves operators while it parses asks.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    fn parse_refusal(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<sqlstate::SqlState>, Self::Error> {
        let _ = expression;
        Ok(None)
    }

    /// The primary message PostgreSQL reports for the refusal
    /// [`Self::parse_refusal`] answers for `expression`, such as `function
    /// lower(integer) does not exist`.
    ///
    /// Without one, the reading words the refusal of an operator from the
    /// types of its operands.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    fn parse_refusal_message(&mut self, expression: &Expr) -> Result<Option<String>, Self::Error> {
        let _ = expression;
        Ok(None)
    }

    /// Resolves a construct's common type in supplied input order.
    ///
    /// # Errors
    /// Returns the catalog's resolution error.
    #[expect(
        clippy::type_complexity,
        reason = "resolution preserves distinct catalog handle kinds"
    )]
    fn common_type(
        &mut self,
        kind: crate::CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<crate::CommonType<Self::Cast, Self::Type>>, Self::Error> {
        let _ = (kind, inputs);
        Ok(None)
    }

    /// Resolves an identifier, a compound identifier or a positional
    /// parameter, `None` when the scope holds no such name.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails.
    #[expect(
        clippy::type_complexity,
        reason = "resolution carries independent reference, type, and error identities"
    )]
    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<Self::Reference, Self::Type>>, Self::Error> {
        let _ = expression;
        Ok(None)
    }

    /// The functions `call` may reach, empty when none is known.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails.
    fn callees(&mut self, call: &Function) -> Result<Vec<Callee<Self::Type>>, Self::Error> {
        let _ = call;
        Ok(Vec::new())
    }

    /// Evaluates the body of a `LANGUAGE sql` callee with its parameters
    /// bound to `arguments`, `None` when the body is not read.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails.
    fn evaluate_body(
        &mut self,
        callee: &Callee<Self::Type>,
        arguments: &[Evaluation<Self::Type>],
    ) -> Result<Option<Evaluation<Self::Type>>, Self::Error> {
        let _ = (callee, arguments);
        Ok(None)
    }

    /// What `expression` evaluates to when the context knows it better than
    /// its parts tell, `None` to evaluate it as written. The evaluator asks
    /// about every node but a reference, with its parentheses stripped, and
    /// the answer stands for the node and its operands, so the context
    /// answers for what they would raise, with [`Evaluation::with_parsing`]
    /// for what PostgreSQL raises while it parses them. The answer is met
    /// with the guarantee the node's subject satisfies.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails.
    fn expression(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Evaluation<Self::Type>>, Self::Error> {
        let _ = expression;
        Ok(None)
    }

    /// What `query`, nested in the expression, can return when the outer
    /// references it reads satisfy `guarantees`.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails.
    fn query(
        &mut self,
        query: &Query,
        guarantees: &Guarantees<Self::Reference, Self::Type>,
    ) -> Result<QueryEvaluation<Self::Type>, Self::Error> {
        let _ = (query, guarantees);
        Ok(QueryEvaluation::unknown())
    }

    /// Enters `select`, nested in the expression, so that
    /// [`Context::reference`] resolves names in its scope and then in the
    /// scopes around it until the matching [`Context::leave_select`], `false`
    /// when the context cannot read its scope. [`crate::bare_literals`] reads
    /// a subquery through it, asking only where every `SELECT` around
    /// `select` was entered.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails.
    fn enter_select(&mut self, select: &Select) -> Result<bool, Self::Error> {
        let _ = select;
        Ok(false)
    }

    /// Leaves the innermost select [`Context::enter_select`] entered.
    fn leave_select(&mut self) {}

    /// Declares `ctes`, common table expressions of one `WITH` clause, so that
    /// a `FROM` naming one reads it rather than a table or an expression
    /// declared before it, until the matching [`Context::leave_ctes`]. Their
    /// own queries read the scopes around the declaration, and each of `ctes`
    /// too when `recursive`. A context that cannot read one still answers
    /// `false` to an [`Context::enter_select`] naming it, since the name
    /// reaches no table.
    ///
    /// [`crate::bare_literals`] declares the expressions of a `WITH RECURSIVE`
    /// together before it reads their queries, and those of a plain `WITH` one
    /// by one, each after its own query, asking only where every `SELECT`
    /// around the clause was entered.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails, declaring nothing.
    fn enter_ctes(&mut self, ctes: &[Cte], recursive: bool) -> Result<(), Self::Error> {
        let _ = (ctes, recursive);
        Ok(())
    }

    /// Drops the declaration of the innermost [`Context::enter_ctes`].
    fn leave_ctes(&mut self) {}

    /// Resolves a cast or typed literal's type.
    fn data_type(&self, data_type: &DataType) -> Option<Type<Self::Type>> {
        builtin_type(data_type).map(Type::Builtin)
    }

    /// The labels of an enum in declaration order.
    fn enum_labels(&self, handle: &Self::Type) -> Option<&[String]> {
        let _ = handle;
        None
    }

    /// The name PostgreSQL's `format_type` gives a catalog type in an error
    /// message, `None` where the message is to stay unknown.
    fn type_name(&self, handle: &Self::Type) -> Option<Cow<'_, str>> {
        let _ = handle;
        None
    }

    /// The underlying type of a domain.
    fn domain_base(&self, handle: &Self::Type) -> Option<Type<Self::Type>> {
        let _ = handle;
        None
    }

    /// The named fields of a composite type.
    #[expect(
        clippy::type_complexity,
        reason = "composite metadata borrows named fields with their exact type identities"
    )]
    fn composite_fields(&self, handle: &Self::Type) -> Option<&[(String, Type<Self::Type>)]> {
        let _ = handle;
        None
    }

    /// The element type of a catalog array.
    fn array_element(&self, handle: &Self::Type) -> Option<Type<Self::Type>> {
        let _ = handle;
        None
    }

    /// The catalog array type for an element.
    fn array_type(&self, element: &Type<Self::Type>) -> Option<Type<Self::Type>> {
        let _ = element;
        None
    }

    /// Whether converting to this catalog type requires value checks.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails.
    fn cast_checks(&mut self, handle: &Self::Type) -> Result<bool, Self::Error> {
        let _ = handle;
        Ok(false)
    }

    /// Applies catalog checks to the converted value, including `NULL`.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails.
    fn checked_cast(
        &mut self,
        handle: &Self::Type,
        converted: Evaluation<Self::Type>,
    ) -> Result<Evaluation<Self::Type>, Self::Error> {
        let _ = handle;
        Ok(converted.with_raises(Raises::Any))
    }

    /// The rules of the collation `name` names, under the identity a column
    /// declared with it carries, [`TextRules::UNKNOWN`] when the context
    /// cannot identify it. The evaluator marks them
    /// [`explicit`](TextRules::explicit) itself.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails.
    fn collation(&mut self, name: &ObjectName) -> Result<TextRules, Self::Error> {
        let _ = name;
        Ok(TextRules::UNKNOWN)
    }

    /// How the engine plans `expression`, a reference or a node the context
    /// answers through [`expression`](Self::expression). The default plans a
    /// reference at run time and an answered node either way. A PostgreSQL
    /// context answers [`Planning::MaybeConstant`] for a function parameter
    /// and a PL/pgSQL variable, which a custom plan binds as a constant, and
    /// [`Planning::Constant`] for the parameter of an inlined SQL function
    /// bound to an argument the planner folds.
    ///
    /// # Errors
    ///
    /// Returns the context's error when resolution fails.
    fn planning(&mut self, expression: &Expr) -> Result<Planning, Self::Error> {
        Ok(if crate::syntax::is_reference(expression) {
            Planning::RunTime
        } else {
            Planning::MaybeConstant
        })
    }
}

/// A context resolving no reference and no call and holding no catalog,
/// under which only constants fold and only built-in types compare.
///
/// ```
/// use sqlparser_expr_eval::{
///     ComparisonOperator, PreparedComparison, TextRules, Truth, Type, Unresolved,
///     sql_values::postgres::{BuiltinType, PgNumeric, PgValueRef},
/// };
///
/// let comparison = PreparedComparison::new(
///     &Type::Builtin(BuiltinType::Bigint),
///     TextRules::ABSENT,
///     ComparisonOperator::Gt,
///     &Type::Builtin(BuiltinType::Numeric(None)),
///     TextRules::ABSENT,
///     &Unresolved,
/// )
/// .unwrap();
/// let threshold = PgNumeric::parse("2.5").unwrap();
/// let threshold = PgValueRef::Numeric(&threshold);
/// assert_eq!(comparison.apply(Some(&PgValueRef::Integer(3)), Some(&threshold)), Truth::True);
/// ```
#[derive(Debug, Clone, Copy, Default)]
pub struct Unresolved;

impl Context for Unresolved {
    type Reference = ();
    type Type = Infallible;
    type Operator = Infallible;
    type Function = Infallible;
    type Cast = Infallible;
    type OperatorFamily = Infallible;
    type Error = Infallible;
}

#[cfg(test)]
mod tests {
    use core::convert::Infallible;

    use sql_values::postgres::BuiltinType;
    use sqlparser::{
        ast::{Expr, Function, Ident, ObjectNamePart},
        dialect::{GenericDialect, PostgreSqlDialect},
    };

    use super::*;
    use crate::{
        CalleeKind, Evaluation, NullInput, Outcomes, TextRules, Type, Values, Volatility,
        forward::evaluate, guarantees::Guarantees, test_context::parse,
    };

    /// A context that answers only `reference` and `callees`, so the default
    /// bodies of the remaining methods carry the reading.
    #[derive(Default)]
    struct Minimal;

    impl Context for Minimal {
        type Reference = &'static str;
        type Type = Infallible;
        type Operator = Infallible;
        type Function = Infallible;
        type Cast = Infallible;
        type OperatorFamily = Infallible;
        type Error = Infallible;

        fn reference(
            &mut self,
            expression: &Expr,
        ) -> Result<Option<Resolved<&'static str>>, Infallible> {
            match expression {
                Expr::Identifier(Ident { value, .. }) if value.as_str() == "x" => {
                    Ok(Some(Resolved {
                        reference: "x",
                        evaluation: Evaluation::unknown(Type::Builtin(BuiltinType::Text)),
                    }))
                }
                _ => Ok(None),
            }
        }

        fn callees(&mut self, call: &Function) -> Result<Vec<Callee>, Infallible> {
            let Some(name) = call.name.0.last().and_then(ObjectNamePart::as_ident) else {
                return Ok(Vec::new());
            };
            if name.value.as_str() != "f" {
                return Ok(Vec::new());
            }
            Ok(Vec::from([Callee {
                builtin: None,
                null_input: NullInput::Strict,
                null_result: NullResult::AnyInput,
                volatility: Volatility::Immutable,
                kind: CalleeKind::Normal,
                returns: Some(Type::Builtin(BuiltinType::Integer)),
                returns_set: false,
                error: false,
                inlinable: false,
                token: 0,
                body_folds: false,
            }]))
        }
    }

    #[test]
    fn a_call_with_no_body_reads_the_callee() {
        let evaluation =
            evaluate(&parse("f('a')"), &GenericDialect, &mut Minimal, &Guarantees::new()).unwrap();
        assert_eq!(evaluation.ty(), Some(&Type::Builtin(BuiltinType::Integer)));
        // An unknown routine may return `NULL` on non-`NULL` input, and `f`
        // is declared not to raise
        assert!(evaluation.may_be_null());
        assert!(!evaluation.may_raise());
        assert!(matches!(evaluation.values(), Values::Unlisted(_)));
    }

    /// [`Minimal`] answering `CAST($1 AS TEXT)` as the text `alice`, with
    /// no planning stated for it.
    struct Answering;

    impl Context for Answering {
        type Reference = &'static str;
        type Type = Infallible;
        type Operator = Infallible;
        type Function = Infallible;
        type Cast = Infallible;
        type OperatorFamily = Infallible;
        type Error = Infallible;

        fn reference(
            &mut self,
            expression: &Expr,
        ) -> Result<Option<Resolved<&'static str>>, Infallible> {
            Minimal.reference(expression)
        }

        fn callees(&mut self, call: &Function) -> Result<Vec<Callee>, Infallible> {
            Minimal.callees(call)
        }

        fn expression(&mut self, expression: &Expr) -> Result<Option<Evaluation>, Infallible> {
            Ok((*expression == parse("CAST($1 AS TEXT)")).then(|| {
                Evaluation::new(
                    Type::Builtin(BuiltinType::Text),
                    false,
                    Raises::Never,
                    Values::Listed([sql_values::postgres::PgValue::Text("alice".into())].into()),
                )
            }))
        }
    }

    /// An answered node may fold either way by default, so it never decides
    /// a chain ahead of a term that may raise.
    #[test]
    fn an_answered_node_may_fold_either_way_by_default() {
        let evaluation = evaluate(
            &parse("CAST(x AS INT) = f('a') AND CAST($1 AS TEXT) = 'bob'"),
            &PostgreSqlDialect {},
            &mut Answering,
            &Guarantees::new(),
        )
        .unwrap();
        assert_eq!((evaluation.outcomes(), evaluation.may_raise()), (Outcomes::FALSE, true));
    }

    /// A reference plans at run time by default, so it never folds a strict
    /// operator to `NULL` beside an operand that always raises.
    #[test]
    fn a_reference_plans_at_run_time_by_default() {
        let evaluation = evaluate(
            &parse("x || (CASE WHEN x IS NULL THEN 1 ELSE 2 END / 0)"),
            &PostgreSqlDialect {},
            &mut Minimal,
            &Guarantees::new(),
        )
        .unwrap();
        assert!(evaluation.always_raises());
    }

    /// A context that names no collation leaves an explicit one unknown,
    /// over text and over a text array alike.
    #[test]
    fn an_unnamed_collation_is_unknown() {
        let explicit = TextRules { explicit: true, ..TextRules::UNKNOWN };
        for (sql, ty) in [
            (r#"x COLLATE "C""#, Type::Builtin(BuiltinType::Text)),
            (r#"ARRAY[x] COLLATE "C""#, Type::Builtin(BuiltinType::TextArray)),
        ] {
            let evaluation =
                evaluate(&parse(sql), &GenericDialect, &mut Minimal, &Guarantees::new()).unwrap();
            assert_eq!(evaluation.ty(), Some(&ty), "{sql}");
            assert_eq!(evaluation.collation(), explicit, "{sql}");
        }
    }

    #[test]
    fn a_nested_query_reads_unknown() {
        let evaluation = evaluate(
            &parse("EXISTS (SELECT 1)"),
            &GenericDialect,
            &mut Minimal,
            &Guarantees::new(),
        )
        .unwrap();
        // The default query reads a row count of any, so `EXISTS` may be
        // true and false, never `NULL`, and the read may raise
        assert!(evaluation.may_raise());
        assert!(!evaluation.may_be_null());
        assert_eq!(
            evaluation.values(),
            &Values::Listed(alloc::collections::BTreeSet::from([
                sql_values::postgres::PgValue::Boolean(true),
                sql_values::postgres::PgValue::Boolean(false)
            ]))
        );
    }

    #[test]
    fn a_cast_reads_the_default_type() {
        let evaluation =
            evaluate(&parse("1::text"), &GenericDialect, &mut Minimal, &Guarantees::new()).unwrap();
        assert_eq!(evaluation.ty(), Some(&Type::Builtin(BuiltinType::Text)));
        assert!(!evaluation.is_always_null());
        // The default cast is conservative and may raise on a type change
        assert!(evaluation.may_raise());
        // A `NULL` source keeps its values absent
        let evaluation =
            evaluate(&parse("NULL::text"), &GenericDialect, &mut Minimal, &Guarantees::new())
                .unwrap();
        assert!(evaluation.is_always_null());
        assert!(!evaluation.may_raise());
    }

    /// A context whose every type checks its values, reading none of the
    /// checks.
    struct Checking;

    impl Context for Checking {
        type Reference = &'static str;
        type Type = ();
        type Operator = Infallible;
        type Function = Infallible;
        type Cast = Infallible;
        type OperatorFamily = Infallible;
        type Error = Infallible;

        fn reference(
            &mut self,
            _expression: &Expr,
        ) -> Result<Option<Resolved<&'static str, ()>>, Infallible> {
            Ok(None)
        }

        fn callees(&mut self, _call: &Function) -> Result<Vec<Callee<()>>, Infallible> {
            Ok(Vec::new())
        }

        fn cast_checks(&mut self, _handle: &()) -> Result<bool, Infallible> {
            Ok(true)
        }

        fn data_type(&self, _data_type: &DataType) -> Option<Type<()>> {
            Some(Type::Catalog(()))
        }

        fn domain_base(&self, _handle: &()) -> Option<Type<()>> {
            Some(Type::Builtin(BuiltinType::Integer))
        }
    }

    #[test]
    fn catalog_metadata_defaults_to_unknown() {
        let context = Checking;
        assert!(context.enum_labels(&()).is_none());
        assert!(context.composite_fields(&()).is_none());
        assert!(context.array_element(&()).is_none());
        assert!(context.array_type(&Type::Catalog(())).is_none());
    }

    /// A type whose checks the context does not read may refuse any value,
    /// `NULL` included.
    #[test]
    fn an_unread_check_may_refuse_any_value() {
        for sql in ["5::int", "NULL::int", "x::int", "f(1)::int"] {
            let evaluation =
                evaluate(&parse(sql), &PostgreSqlDialect {}, &mut Checking, &Guarantees::new())
                    .unwrap();
            assert!(evaluation.may_raise() && !evaluation.always_raises(), "{sql}");
            assert_eq!(evaluation.ty(), Some(&Type::Catalog(())), "{sql}");
        }
    }

    #[test]
    fn a_column_and_an_unnamed_call_read_their_context() {
        // `x` resolves to the column the context spells
        let evaluation =
            evaluate(&parse("x"), &GenericDialect, &mut Minimal, &Guarantees::new()).unwrap();
        assert_eq!(evaluation.ty(), Some(&Type::Builtin(BuiltinType::Text)));
        assert!(evaluation.may_be_null());
        // `y` resolves to nothing, so the node reads unknown
        let evaluation =
            evaluate(&parse("y"), &GenericDialect, &mut Minimal, &Guarantees::new()).unwrap();
        assert!(evaluation.ty().is_none());
        // A call the context does not know keeps any value of an unknown type
        let evaluation =
            evaluate(&parse("g('a')"), &GenericDialect, &mut Minimal, &Guarantees::new()).unwrap();
        assert!(matches!(evaluation.values(), Values::Unlisted(_)));
        // A call whose name the context cannot read as an identifier reaches
        // no callee at all
        let call = Expr::Function(sqlparser::ast::Function {
            name: sqlparser::ast::ObjectName(vec![sqlparser::ast::ObjectNamePart::Function(
                sqlparser::ast::ObjectNamePartFunction { name: Ident::new("f"), args: Vec::new() },
            )]),
            uses_odbc_syntax: false,
            parameters: sqlparser::ast::FunctionArguments::None,
            args: sqlparser::ast::FunctionArguments::None,
            within_group: Vec::new(),
            filter: None,
            keep: None,
            null_treatment: None,
            over: None,
        });
        let evaluation =
            evaluate(&call, &GenericDialect, &mut Minimal, &Guarantees::new()).unwrap();
        assert!(matches!(evaluation.values(), Values::Unlisted(_)));
    }

    #[test]
    fn the_rows_constructor_keeps_each_row_count() {
        let rows = Rows::new(true, false, true);
        assert!(rows.none);
        assert!(!rows.one);
        assert!(rows.many);
    }
}
