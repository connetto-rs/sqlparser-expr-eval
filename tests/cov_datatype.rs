#![cfg(test)]
//! PostgreSQL catalog modifiers and domain coercion.

use sqlparser::{
    ast::{
        ArrayElemTypeDef, CharacterLength, DataType, Ident, ObjectName, ObjectNamePart,
        TypeModifier,
    },
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{Raises, builtin_type};

/// Builds a catalog type with numeric modifiers.
fn catalog(name: &str, modifiers: &[i64]) -> DataType {
    DataType::Custom(
        ObjectName(vec![ObjectNamePart::Identifier(Ident::new(name))]),
        modifiers.iter().map(|number| TypeModifier::Number(number.to_string(), false)).collect(),
    )
}

#[test]
fn catalog_modifiers_preserve_scalar_and_array_identity() {
    for (name, modifiers, expected, typmod) in [
        ("numeric", vec![8], "numeric(8,0)", 524_292),
        ("numeric", vec![8, -2], "numeric(8,-2)", 526_338),
        ("bpchar", vec![7], "character(7)", 11),
        ("varchar", vec![7], "character varying(7)", 11),
        ("bit", vec![7], "bit(7)", 7),
        ("varbit", vec![7], "bit varying(7)", 7),
        ("time", vec![3], "time(3) without time zone", 3),
        ("timetz", vec![3], "time(3) with time zone", 3),
        ("timestamp", vec![3], "timestamp(3) without time zone", 3),
        ("timestamptz", vec![3], "timestamp(3) with time zone", 3),
        ("time", vec![300], "time(6) without time zone", 6),
        ("interval", vec![32767], "interval", -1),
        ("interval", vec![32767, 3], "interval(3)", 2_147_418_115),
    ] {
        for (prefix, suffix) in [("", ""), ("_", "[]")] {
            let resolved = builtin_type(&catalog(&format!("{prefix}{name}"), &modifiers))
                .expect("valid catalog modifiers");
            assert_eq!(resolved.to_string(), format!("{expected}{suffix}"));
            assert_eq!(resolved.typmod(), typmod);
            let parsed = Parser::new(&PostgreSqlDialect {})
                .try_with_sql(&format!("{expected}{suffix}"))
                .expect("tokenize type")
                .parse_data_type()
                .expect("parse type");
            assert_eq!(builtin_type(&parsed), Some(resolved));
        }
    }
}

#[test]
fn interval_field_masks_resolve_to_sql_field_ranges() {
    for (mask, fields) in [
        (4, "year"),
        (2, "month"),
        (8, "day"),
        (1024, "hour"),
        (2048, "minute"),
        (4096, "second"),
        (6, "year to month"),
        (1032, "day to hour"),
        (3080, "day to minute"),
        (7176, "day to second"),
        (3072, "hour to minute"),
        (7168, "hour to second"),
        (6144, "minute to second"),
    ] {
        let spelling = format!("interval {fields}");
        let parsed = Parser::new(&PostgreSqlDialect {})
            .try_with_sql(&spelling)
            .expect("tokenize interval")
            .parse_data_type()
            .expect("parse interval");
        let resolved = builtin_type(&parsed).expect("valid interval fields");
        assert_eq!(resolved.to_string(), spelling);
        assert_eq!(resolved.typmod(), (mask << 16) | 65535);
        assert_eq!(builtin_type(&catalog("interval", &[i64::from(mask)])), Some(resolved));
    }
}

#[test]
fn invalid_catalog_modifiers_and_array_bounds_are_rejected() {
    for (name, modifiers) in [
        ("numeric", vec![1, 2, 3]),
        ("numeric", vec![-1]),
        ("numeric", vec![1001]),
        ("varchar", vec![0]),
        ("varchar", vec![-1]),
        ("bit", vec![-1]),
        ("time", vec![-1]),
        ("time", vec![2_147_483_648]),
        ("time", vec![1, 2]),
        ("int4", vec![1]),
        ("interval", vec![1]),
        ("interval", vec![32767, -1]),
        ("interval", vec![32767, 2_147_483_648]),
    ] {
        assert_eq!(builtin_type(&catalog(name, &modifiers)), None, "{name} {modifiers:?}");
    }
    for modifier in
        [TypeModifier::Number("3".into(), true), TypeModifier::Number("overflow".into(), false)]
    {
        let mut data_type = catalog("numeric", &[]);
        if let DataType::Custom(_, modifiers) = &mut data_type {
            modifiers.push(modifier);
        }
        assert_eq!(builtin_type(&data_type), None);
    }
    assert_eq!(
        builtin_type(&DataType::Custom(
            ObjectName(vec![ObjectNamePart::Identifier(Ident::with_quote('`', "int4"))]),
            vec![]
        )),
        None
    );
    assert_eq!(builtin_type(&DataType::Varchar(Some(CharacterLength::Max))), None);
    assert_eq!(
        builtin_type(&DataType::Array(ArrayElemTypeDef::SquareBracket(
            Box::new(DataType::Int(None)),
            Some(u64::MAX)
        ))),
        None
    );
}

struct DomainContext {
    catalog: bool,
}

impl sqlparser_expr_eval::Context for DomainContext {
    type Reference = ();
    type Type = &'static str;
    type Operator = core::convert::Infallible;
    type Function = core::convert::Infallible;
    type Cast = core::convert::Infallible;
    type OperatorFamily = core::convert::Infallible;
    type Error = core::convert::Infallible;

    fn reference(
        &mut self,
        _: &sqlparser::ast::Expr,
    ) -> Result<Option<sqlparser_expr_eval::Resolved<(), Self::Type>>, Self::Error> {
        Ok(None)
    }

    fn callees(
        &mut self,
        _: &sqlparser::ast::Function,
    ) -> Result<Vec<sqlparser_expr_eval::Callee<Self::Type>>, Self::Error> {
        Ok(Vec::new())
    }

    fn domain_base(&self, handle: &Self::Type) -> Option<sqlparser_expr_eval::Type<Self::Type>> {
        use sqlparser_expr_eval::{Type, sql_values::postgres::BuiltinType};
        match *handle {
            "smallint_domain" => Some(Type::Builtin(BuiltinType::Smallint)),
            "uuid_domain" => Some(Type::Builtin(BuiltinType::Uuid)),
            _ => None,
        }
    }

    fn has_catalog(&self) -> bool {
        self.catalog
    }
}

#[test]
fn common_types_respect_domains_real_and_unresolved_arguments() {
    use sqlparser_expr_eval::{
        EvalDialect, Evaluation, PostgreSqlOptions, Type, sql_values::postgres::BuiltinType,
    };
    let context = DomainContext { catalog: false };
    let dialect = PostgreSqlDialect {};
    for (arguments, expected, raises) in [
        (
            vec![Type::Catalog("smallint_domain"), Type::Builtin(BuiltinType::Smallint)],
            Some(Type::Builtin(BuiltinType::Smallint)),
            false,
        ),
        (
            vec![Type::Builtin(BuiltinType::Real), Type::Builtin(BuiltinType::Integer)],
            Some(Type::Builtin(BuiltinType::Real)),
            false,
        ),
        (
            vec![
                Type::Builtin(BuiltinType::Uuid),
                Type::Builtin(BuiltinType::Integer),
                Type::Builtin(BuiltinType::Integer),
            ],
            None,
            true,
        ),
    ] {
        let arguments = arguments
            .into_iter()
            .map(|identity| Evaluation::unknown(identity).with_raises(Raises::Never))
            .collect::<Vec<_>>();
        let evaluation = dialect
            .named_call("coalesce", &arguments, &PostgreSqlOptions::default(), &context)
            .expect("recognized coalesce");
        assert_eq!(evaluation.ty(), expected.as_ref());
        assert_eq!(evaluation.may_raise(), raises);
    }
    let evaluation = dialect
        .named_call(
            "coalesce",
            &[Evaluation::unknown(Type::Builtin(BuiltinType::Integer))],
            &PostgreSqlOptions::default(),
            &DomainContext { catalog: true },
        )
        .expect("recognized coalesce");
    assert!(evaluation.always_raises());
}

#[test]
fn casts_between_domains_and_their_unmodelled_base_keep_values() {
    use sqlparser_expr_eval::{
        EvalDialect, Evaluation, PostgreSqlOptions, Type, sql_values::postgres::BuiltinType,
    };
    let context = DomainContext { catalog: false };
    let domain = Type::Catalog("uuid_domain");
    let base = Type::Builtin(BuiltinType::Uuid);
    for (source, target) in [(domain.clone(), base.clone()), (base, domain)] {
        let evaluation = PostgreSqlDialect {}.cast(
            Evaluation::unknown(source).with_raises(Raises::Never),
            &sqlparser::ast::CastKind::Cast,
            &DataType::Uuid,
            Some(target.clone()),
            &PostgreSqlOptions::default(),
            &context,
        );
        assert!(!evaluation.may_raise());
        assert_eq!(evaluation.ty(), Some(&target));
        assert!(!evaluation.is_impossible());
    }
}

#[test]
fn absent_catalog_answers_leave_expression_unknown() {
    let mut context = DomainContext { catalog: false };
    for spelling in ["missing", "unknown_function(missing)"] {
        let expression = Parser::new(&PostgreSqlDialect {})
            .try_with_sql(spelling)
            .expect("tokenize expression")
            .parse_expr()
            .expect("parse expression");
        let evaluation = sqlparser_expr_eval::evaluate(
            &expression,
            &PostgreSqlDialect {},
            &sqlparser_expr_eval::PostgreSqlOptions::default(),
            &mut context,
            &sqlparser_expr_eval::Guarantees::new(),
        )
        .expect("resolve expression");
        assert!(evaluation.ty().is_none());
        assert!(evaluation.may_raise());
    }
}
