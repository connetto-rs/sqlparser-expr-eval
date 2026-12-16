//! A prepared comparison applied to a column answers, at each position, what
//! it answers for that position's value alone.

use sqlparser_expr_eval::{
    Collation, ComparisonOperator, PreparedComparison, PreparedMembership, Quantifier, TextRules,
    Truth, Type,
    sql_values::postgres::{
        BuiltinType, IntervalTypmod, PgArray, PgBpchar, PgBytea, PgByteaColumn, PgColumnRef,
        PgDate, PgFloat4, PgFloat8, PgInterval, PgJsonb, PgNumeric, PgTextColumn, PgTime, PgTimeTz,
        PgTimestamp, PgTimestampTz, PgUuid, PgValue, PgValueRef, parse_interval,
    },
};

#[expect(dead_code, reason = "the comparisons read no expression")]
mod common;

const OPERATORS: [ComparisonOperator; 8] = [
    ComparisonOperator::Eq,
    ComparisonOperator::NotEq,
    ComparisonOperator::Lt,
    ComparisonOperator::LtEq,
    ComparisonOperator::Gt,
    ComparisonOperator::GtEq,
    ComparisonOperator::IsDistinctFrom,
    ComparisonOperator::IsNotDistinctFrom,
];

/// A deterministic xorshift generator.
struct Draws(u64);

impl Draws {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % u64::try_from(bound).expect("a small bound"))
            .expect("below a usize bound")
    }
}

/// A side of a comparison, its type and collation with the values drawn
/// for it.
#[derive(Clone)]
struct Side {
    ty: Type<String>,
    rules: TextRules,
    values: Vec<PgValue>,
}

impl Side {
    fn new(ty: impl Into<Type<String>>, values: impl IntoIterator<Item = PgValue>) -> Self {
        Self { ty: ty.into(), rules: TextRules::DEFAULT, values: values.into_iter().collect() }
    }

    fn collated(mut self, rules: TextRules) -> Self {
        self.rules = rules;
        self
    }
}

/// Values of one variant, owned in the layout a column borrows.
enum Owned {
    Boolean(Vec<bool>),
    Integer(Vec<i64>),
    Numeric(Vec<PgNumeric>),
    Text(PgTextColumn),
    Bpchar(PgTextColumn),
    Date(Vec<PgDate>),
    Timestamp(Vec<PgTimestamp>),
    TimestampTz(Vec<PgTimestampTz>),
    Time(Vec<PgTime>),
    TimeTz(Vec<PgTimeTz>),
    Interval(Vec<PgInterval>),
    Uuid(Vec<PgUuid>),
    Float4(Vec<PgFloat4>),
    Float8(Vec<PgFloat8>),
    Bytea(PgByteaColumn),
    Array(Vec<PgArray>),
    Jsonb(Vec<PgJsonb>),
}

impl Owned {
    /// `values`, every one of the first one's variant, in that variant's
    /// layout.
    fn of(values: &[PgValue]) -> Self {
        macro_rules! typed {
            ($variant:ident) => {
                Self::$variant(
                    values
                        .iter()
                        .map(|value| {
                            match value {
                                PgValue::$variant(value) => value.clone(),
                                other => panic!("{other:?} among {}", stringify!($variant)),
                            }
                        })
                        .collect(),
                )
            };
        }
        match values.first() {
            None | Some(PgValue::Integer(_)) => typed!(Integer),
            Some(PgValue::Boolean(_)) => typed!(Boolean),
            Some(PgValue::Numeric(_)) => typed!(Numeric),
            Some(PgValue::Date(_)) => typed!(Date),
            Some(PgValue::Timestamp(_)) => typed!(Timestamp),
            Some(PgValue::TimestampTz(_)) => typed!(TimestampTz),
            Some(PgValue::Time(_)) => typed!(Time),
            Some(PgValue::TimeTz(_)) => typed!(TimeTz),
            Some(PgValue::Interval(_)) => typed!(Interval),
            Some(PgValue::Uuid(_)) => typed!(Uuid),
            Some(PgValue::Float4(_)) => typed!(Float4),
            Some(PgValue::Float8(_)) => typed!(Float8),
            Some(PgValue::Array(_)) => typed!(Array),
            Some(PgValue::Jsonb(_)) => typed!(Jsonb),
            Some(PgValue::Text(_)) => {
                let mut column = PgTextColumn::new();
                for value in values {
                    let PgValue::Text(text) = value else { panic!("{value:?} among texts") };
                    column.push(text).expect("a small column");
                }
                Self::Text(column)
            }
            Some(PgValue::Bpchar(_)) => {
                let mut column = PgTextColumn::new();
                for value in values {
                    let PgValue::Bpchar(text) = value else { panic!("{value:?} among chars") };
                    column.push(text.as_str()).expect("a small column");
                }
                Self::Bpchar(column)
            }
            Some(PgValue::Bytea(_)) => {
                let mut column = PgByteaColumn::new();
                for value in values {
                    let PgValue::Bytea(bytes) = value else { panic!("{value:?} among bytea") };
                    column.push(bytes.as_bytes()).expect("a small column");
                }
                Self::Bytea(column)
            }
        }
    }

    fn view(&self) -> PgColumnRef<'_> {
        match self {
            Self::Boolean(values) => PgColumnRef::Boolean(values),
            Self::Integer(values) => PgColumnRef::Integer(values),
            Self::Numeric(values) => PgColumnRef::Numeric(values),
            Self::Text(values) => PgColumnRef::Text(values.as_texts()),
            Self::Bpchar(values) => PgColumnRef::Bpchar(values.as_texts()),
            Self::Date(values) => PgColumnRef::Date(values),
            Self::Timestamp(values) => PgColumnRef::Timestamp(values),
            Self::TimestampTz(values) => PgColumnRef::TimestampTz(values),
            Self::Time(values) => PgColumnRef::Time(values),
            Self::TimeTz(values) => PgColumnRef::TimeTz(values),
            Self::Interval(values) => PgColumnRef::Interval(values),
            Self::Uuid(values) => PgColumnRef::Uuid(values),
            Self::Float4(values) => PgColumnRef::Float4(values),
            Self::Float8(values) => PgColumnRef::Float8(values),
            Self::Bytea(values) => PgColumnRef::Bytea(values.as_bytes()),
            Self::Array(values) => PgColumnRef::Array(values),
            Self::Jsonb(values) => PgColumnRef::Jsonb(values),
        }
    }
}

/// Draws `length` values of `side`, each `NULL` about one time in five.
fn draw(draws: &mut Draws, side: &Side, length: usize) -> (Vec<PgValue>, Vec<bool>) {
    (0..length)
        .map(|_| (side.values[draws.below(side.values.len())].clone(), draws.below(5) == 0))
        .unzip()
}

/// The value at `index`, `None` where `nulls` marks it.
fn at<'a, 'v>(
    values: &'a [PgValueRef<'v>],
    nulls: Option<&[bool]>,
    index: usize,
) -> Option<&'a PgValueRef<'v>> {
    (!nulls.is_some_and(|nulls| nulls[index])).then(|| &values[index])
}

/// Every comparison `PreparedComparison::new` builds between `left` and
/// `right`, applied to random columns, answers as `apply` at each position.
fn check(name: &str, left: &Side, right: &Side, context: &common::Ctx) {
    let mut draws = Draws(0x9E37_79B9_7F4A_7C15);
    let mut built = 0;
    for operator in OPERATORS {
        let Some(comparison) = PreparedComparison::new(
            &left.ty,
            left.rules,
            operator,
            &right.ty,
            right.rules,
            context,
        ) else {
            continue;
        };
        built += 1;
        for round in 0..64 {
            let length = draws.below(40);
            let (lefts, left_nulls) = draw(&mut draws, left, length);
            let (rights, right_nulls) = draw(&mut draws, right, length);
            let (left_owned, right_owned) = (Owned::of(&lefts), Owned::of(&rights));
            let left_refs: Vec<_> = lefts.iter().map(PgValueRef::from).collect();
            let right_refs: Vec<_> = rights.iter().map(PgValueRef::from).collect();
            let constant = (draws.below(6) != 0)
                .then(|| PgValueRef::from(&right.values[draws.below(right.values.len())]));
            let case = format!("{name} {operator:?} round {round}");
            let mut out = vec![Truth::Undecided; length];
            for (column, nulls) in [
                (left_owned.view(), Some(left_nulls.as_slice())),
                (PgColumnRef::Values(&left_refs), Some(left_nulls.as_slice())),
                (left_owned.view(), None),
            ] {
                comparison.apply_column(&column, nulls, constant.as_ref(), &mut out);
                for (index, truth) in out.iter().enumerate() {
                    let value = at(&left_refs, nulls, index);
                    let expected = comparison.apply(value, constant.as_ref());
                    assert_eq!(*truth, expected, "{case}: {value:?} against {constant:?}");
                }
            }
            for (left_column, left_marks, right_column, right_marks) in [
                (left_owned.view(), None, right_owned.view(), None),
                (
                    left_owned.view(),
                    Some(&left_nulls[..]),
                    right_owned.view(),
                    Some(&right_nulls[..]),
                ),
                (PgColumnRef::Values(&left_refs), None, right_owned.view(), Some(&right_nulls[..])),
                (left_owned.view(), Some(&left_nulls[..]), PgColumnRef::Values(&right_refs), None),
            ] {
                comparison.apply_columns(
                    &left_column,
                    left_marks,
                    &right_column,
                    right_marks,
                    &mut out,
                );
                for (index, truth) in out.iter().enumerate() {
                    let (left, right) =
                        (at(&left_refs, left_marks, index), at(&right_refs, right_marks, index));
                    let expected = comparison.apply(left, right);
                    assert_eq!(*truth, expected, "{case}: {left:?} against {right:?}");
                }
            }
        }
    }
    assert!(built > 0, "{name} builds no comparison");
}

/// Every membership of `left` in random lists of `right`'s values, under
/// every comparison `PreparedComparison::new` builds and each quantifier,
/// answers as `apply` at each position of a random column.
fn check_membership(name: &str, left: &Side, right: &Side, context: &common::Ctx) {
    let mut draws = Draws(0x2545_F491_4F6C_DD1D);
    for operator in OPERATORS {
        let Some(comparison) = PreparedComparison::new(
            &left.ty,
            left.rules,
            operator,
            &right.ty,
            right.rules,
            context,
        ) else {
            continue;
        };
        for quantifier in [Quantifier::Any, Quantifier::All] {
            for round in 0..32 {
                let count = draws.below(5);
                let (elements, element_nulls) = draw(&mut draws, right, count);
                let elements = elements
                    .into_iter()
                    .zip(element_nulls)
                    .map(|(element, null)| (!null).then_some(element));
                let membership = PreparedMembership::new(comparison.clone(), quantifier, elements);
                let length = draws.below(40);
                let (values, nulls) = draw(&mut draws, left, length);
                let owned = Owned::of(&values);
                let refs: Vec<_> = values.iter().map(PgValueRef::from).collect();
                let mut out = vec![Truth::Undecided; length];
                for (column, marks) in [
                    (owned.view(), Some(nulls.as_slice())),
                    (PgColumnRef::Values(&refs), Some(nulls.as_slice())),
                    (owned.view(), None),
                ] {
                    membership.apply_column(&column, marks, &mut out);
                    for (index, truth) in out.iter().enumerate() {
                        let value = at(&refs, marks, index);
                        assert_eq!(
                            *truth,
                            membership.apply(value),
                            "{name} {operator:?} {quantifier:?} round {round}: {value:?} in {membership:?}"
                        );
                    }
                }
            }
        }
    }
}

/// A constant of another type than its side's settles nothing, as `apply`
/// answers it.
#[test]
fn a_constant_of_another_type_answers_as_apply() {
    let context = context();
    let mut names = PgTextColumn::new();
    for name in ["alice", "bob  "] {
        names.push(name).expect("a small column");
    }
    let floats = [PgFloat8::from(1.5), PgFloat8::from(2.0)];
    let reals = [PgFloat4::from(1.5), PgFloat4::from(2.0)];
    for (ty, column, constant) in [
        (BuiltinType::Text, PgColumnRef::Text(names.as_texts()), PgValueRef::Integer(1)),
        (BuiltinType::Bpchar(None), PgColumnRef::Bpchar(names.as_texts()), PgValueRef::Integer(1)),
        (BuiltinType::DoublePrecision, PgColumnRef::Float8(&floats), PgValueRef::Text("1.5")),
        (BuiltinType::Real, PgColumnRef::Float4(&reals), PgValueRef::Text("1.5")),
    ] {
        let ty = Type::Builtin(ty);
        let comparison = PreparedComparison::new(
            &ty,
            TextRules::DEFAULT,
            ComparisonOperator::Eq,
            &ty,
            TextRules::DEFAULT,
            &context,
        )
        .expect("the type compares with itself");
        let mut out = [Truth::True; 2];
        comparison.apply_column(&column, None, Some(&constant), &mut out);
        let expected: Vec<_> =
            column.iter().map(|value| comparison.apply(Some(&value), Some(&constant))).collect();
        assert_eq!(out.to_vec(), expected, "{ty:?} against {constant:?}");
        assert_eq!(expected, [Truth::Undecided; 2], "{ty:?} against {constant:?}");
    }
}

fn context() -> common::Ctx {
    let mut context = common::Ctx::with_columns(Vec::new());
    context.types = vec![("mood".into(), Type::Catalog("mood".into()))];
    context.enums = vec![("mood".into(), ["sad", "ok", "happy"].map(String::from).to_vec())];
    context
}

fn integers() -> Vec<PgValue> {
    (0..5).map(PgValue::Integer).collect()
}

fn numerics(texts: &[&str]) -> Vec<PgValue> {
    texts.iter().map(|text| PgValue::Numeric(PgNumeric::parse(text).expect("a numeric"))).collect()
}

fn texts(texts: &[&str]) -> Vec<PgValue> {
    texts.iter().map(|text| PgValue::Text((*text).into())).collect()
}

fn floats() -> Vec<PgValue> {
    [0.0, -0.0, 1.5, 2.0, f64::NAN, f64::INFINITY]
        .map(|float| PgValue::Float8(PgFloat8::from(float)))
        .to_vec()
}

#[test]
fn dates_and_times_answer_as_apply() {
    let context = context();
    let micros = |key: i64| key * 3_600_000_000;
    let cases = [
        (
            "date",
            Side::new(
                BuiltinType::Date,
                (1..4).map(|day| PgValue::Date(PgDate::from_ymd(2026, 1, day).expect("a date"))),
            ),
        ),
        (
            "timestamp",
            Side::new(
                BuiltinType::Timestamp(None),
                (0..4).map(|key| {
                    PgValue::Timestamp(
                        PgTimestamp::from_pg_micros(micros(key)).expect("a timestamp"),
                    )
                }),
            ),
        ),
        (
            "timestamptz",
            Side::new(
                BuiltinType::TimestampTz(None),
                (0..4).map(|key| {
                    PgValue::TimestampTz(
                        PgTimestampTz::from_pg_micros(micros(key)).expect("an instant"),
                    )
                }),
            ),
        ),
        (
            "time",
            Side::new(
                BuiltinType::Time(None),
                (0..4).map(|key| PgValue::Time(PgTime::from_micros(micros(key)).expect("a time"))),
            ),
        ),
        (
            "timetz",
            Side::new(
                BuiltinType::TimeTz(None),
                (0..4).map(|key| {
                    let time = PgTime::from_micros(micros(key % 2)).expect("a time");
                    PgValue::TimeTz(
                        PgTimeTz::new(time, i32::from(key > 1) * 3600).expect("a timetz"),
                    )
                }),
            ),
        ),
        (
            "interval",
            Side::new(
                BuiltinType::Interval(IntervalTypmod::UNMODIFIED),
                ["1 day", "24 hours", "1 mon", "30 days", "-1 hour", "01:00"]
                    .map(|text| PgValue::Interval(parse_interval(text).expect("an interval"))),
            ),
        ),
    ];
    for (name, side) in &cases {
        check(name, side, side, &context);
        check_membership(name, side, side, &context);
    }
    let (time, interval) = (&cases[3].1, &cases[5].1);
    for (name, left, right) in
        [("time against interval", time, interval), ("interval against time", interval, time)]
    {
        check(name, left, right, &context);
        check_membership(name, left, right, &context);
    }
}

#[test]
fn ordered_values_answer_as_apply() {
    let context = context();
    let uuid = |key: u8| {
        PgValue::Uuid(
            PgUuid::parse(&format!("8f14e45f-ceea-467f-a0e6-{key:012x}")).expect("a uuid"),
        )
    };
    let cases = [
        ("boolean", Side::new(BuiltinType::Boolean, [false, true].map(PgValue::Boolean))),
        ("integer", Side::new(BuiltinType::Integer, integers())),
        (
            "numeric",
            Side::new(BuiltinType::Numeric(None), numerics(&["0", "1.0", "1", "2.5", "-3"])),
        ),
        ("uuid", Side::new(BuiltinType::Uuid, (0..4).map(uuid))),
        (
            "real",
            Side::new(
                BuiltinType::Real,
                [0.0, -0.0, 1.5, f32::NAN].map(|float| PgValue::Float4(PgFloat4::from(float))),
            ),
        ),
        ("double precision", Side::new(BuiltinType::DoublePrecision, floats())),
        (
            "bytea",
            Side::new(
                BuiltinType::Bytea,
                [&b""[..], b"\x00", b"\x00\x00", b"\x01", b"\xff"]
                    .map(|bytes| PgValue::Bytea(PgBytea::from(bytes.to_vec()))),
            ),
        ),
        (
            "jsonb",
            Side::new(
                BuiltinType::Jsonb,
                [r#"{"a": 1}"#, r#"{"a":1}"#, "[1, 2]", "null", r#""x""#]
                    .map(|text| PgValue::Jsonb(PgJsonb::parse(text).expect("a jsonb"))),
            ),
        ),
        (
            "integer[]",
            Side::new(
                BuiltinType::IntegerArray,
                [&[1][..], &[1, 2], &[2], &[]].map(|elements| {
                    PgValue::Array(PgArray::new(
                        elements.iter().map(|element| Some(PgValue::Integer(*element))).collect(),
                    ))
                }),
            ),
        ),
    ];
    for (name, side) in &cases {
        check(name, side, side, &context);
        check_membership(name, side, side, &context);
    }
}

#[test]
fn mixed_types_answer_as_apply() {
    let context = context();
    let cases = [
        (
            "integer against numeric",
            Side::new(BuiltinType::Integer, integers()),
            Side::new(BuiltinType::Numeric(None), numerics(&["1", "1.5", "4.00"])),
        ),
        (
            "numeric against double precision",
            Side::new(BuiltinType::Numeric(None), numerics(&["1", "1.5", "1e400", "-1e400"])),
            Side::new(BuiltinType::DoublePrecision, floats()),
        ),
        (
            "integer against double precision",
            Side::new(BuiltinType::Integer, integers()),
            Side::new(BuiltinType::DoublePrecision, floats()),
        ),
        (
            "real against double precision",
            Side::new(
                BuiltinType::Real,
                [1.5, 0.1, f32::NAN].map(|float| PgValue::Float4(PgFloat4::from(float))),
            ),
            Side::new(BuiltinType::DoublePrecision, floats()),
        ),
        (
            "double precision against numeric",
            Side::new(BuiltinType::DoublePrecision, floats()),
            Side::new(BuiltinType::Numeric(None), numerics(&["1.5", "1e400"])),
        ),
        (
            "date against timestamp",
            Side::new(
                BuiltinType::Date,
                (1..3).map(|day| PgValue::Date(PgDate::from_ymd(2000, 1, day).expect("a date"))),
            ),
            Side::new(
                BuiltinType::Timestamp(None),
                [0, 3_600_000_000, 86_400_000_000].map(|micros| {
                    PgValue::Timestamp(PgTimestamp::from_pg_micros(micros).expect("a timestamp"))
                }),
            ),
        ),
    ];
    for (name, left, right) in &cases {
        check(name, left, right, &context);
        check_membership(name, left, right, &context);
    }
}

#[test]
fn texts_answer_as_apply_under_every_rule() {
    let context = context();
    let words = ["", "a", "a ", "ab", "b", "B", "é"];
    let (one, two) = (
        TextRules { collation: Collation::Named(1), ..TextRules::DEFAULT },
        TextRules { collation: Collation::Named(2), ..TextRules::DEFAULT },
    );
    let text = |rules| Side::new(BuiltinType::Text, texts(&words)).collated(rules);
    let bpchar = Side::new(
        BuiltinType::Bpchar(None),
        words.map(|word| PgValue::Bpchar(PgBpchar::new(String::from(word)))),
    );
    let varchar = Side::new(BuiltinType::Varchar(None), texts(&words));
    let name = Side::new(BuiltinType::Name, texts(&words)).collated(TextRules::C);
    let cases = [
        ("text under C", text(TextRules::C), text(TextRules::C)),
        ("text under the default collation", text(TextRules::DEFAULT), text(TextRules::DEFAULT)),
        ("text under an unknown collation", text(TextRules::UNKNOWN), text(TextRules::UNKNOWN)),
        ("text under conflicting collations", text(one), text(two)),
        ("char", bpchar.clone(), bpchar.clone()),
        ("char against text", bpchar.clone(), text(TextRules::DEFAULT)),
        ("char against varchar", bpchar.clone(), varchar.clone()),
        (
            "varchar against char",
            varchar.collated(TextRules::C),
            bpchar.clone().collated(TextRules::C),
        ),
        ("char against name", bpchar.clone(), name.clone()),
        ("name against char", name, bpchar.clone()),
        ("text against char", text(TextRules::C), bpchar.collated(TextRules::C)),
    ];
    for (name, left, right) in &cases {
        check(name, left, right, &context);
        check_membership(name, left, right, &context);
    }
}

#[test]
fn labels_and_unmodelled_values_answer_as_apply() {
    let context = context();
    let mood = Side::new(
        Type::Catalog("mood".into()),
        ["sad", "ok", "happy"].map(|label| PgValue::Text(label.into())),
    );
    let reals = Side::new(
        BuiltinType::RealArray,
        [&[1.5_f32][..], &[0.5], &[]].map(|elements| {
            PgValue::Array(PgArray::new(
                elements
                    .iter()
                    .map(|element| Some(PgValue::Float4(PgFloat4::from(*element))))
                    .collect(),
            ))
        }),
    );
    for (name, side) in [("enum", &mood), ("real[]", &reals)] {
        check(name, side, side, &context);
        check_membership(name, side, side, &context);
    }
}
