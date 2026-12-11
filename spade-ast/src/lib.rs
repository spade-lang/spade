use itertools::Itertools;
use num::{BigInt, BigUint, Signed, Zero};
use serde::{Deserialize, Serialize};
use spade_common::{
    location_info::{Loc, WithLocation},
    name::{Identifier, Path, Visibility},
    namespace::ModuleNamespace,
    num_ext::InfallibleToBigInt,
};
use spade_diagnostics::Diagnostic;
use std::{fmt::Display, path::PathBuf, rc::Rc};

pub use crate::token::TokenKind;

pub mod testutil;
pub mod token;

#[derive(PartialEq, Debug, Clone)]
pub struct ParseCtx {
    pub file_id: usize,
    pub working_dir: Option<PathBuf>,
}

#[derive(PartialEq, Debug, Clone)]
pub enum TypeExpression {
    TypeSpec(Box<Loc<TypeSpec>>),
    Bool(bool),
    Integer(BigInt),
    String(String),
    ConstGeneric(Box<Loc<Expression>>),
}

impl std::fmt::Display for TypeExpression {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            TypeExpression::TypeSpec(inner) => write!(f, "{inner}"),
            TypeExpression::Bool(inner) => write!(f, "{inner}"),
            TypeExpression::Integer(inner) => write!(f, "{inner}"),
            TypeExpression::String(inner) => write!(f, "{inner:?}"),
            TypeExpression::ConstGeneric(_) => write!(f, "{{...}}"),
        }
    }
}

#[derive(PartialEq, Debug, Clone)]
pub enum NamedTurbofish {
    Short(Loc<Identifier>),
    Full(Loc<Identifier>, Loc<TypeExpression>),
}

#[derive(PartialEq, Debug, Clone)]
pub enum TurbofishInner {
    Named(Vec<Loc<NamedTurbofish>>),
    Positional(Vec<Loc<TypeExpression>>),
}

/// A specification of a type to be used. For example, the types of input/output arguments the type
/// of fields in a struct etc.
#[derive(PartialEq, Debug, Clone)]
pub enum TypeSpec {
    Tuple(Vec<Loc<TypeExpression>>),
    Array {
        inner: Box<Loc<TypeExpression>>,
        size: Box<Loc<TypeExpression>>,
    },
    Named(Loc<Path>, Option<Loc<Vec<Loc<TypeExpression>>>>),
    /// An inverted signal (`~`), its "direction" is the inverse of normal. A `~&T` taken as an
    /// argument is an output, and a returned `~&T` is an input. This used to be expressed as `&mut
    /// T` Inversions cancel each other, i.e. `~~&T` is effectively `&T` Inverted signals are
    /// ports.
    /// If applied to a struct port, all fields are inverted.
    Inverted(Box<Loc<TypeExpression>>),
    CopyView(Box<Loc<TypeExpression>>),
    Impl(Vec<Loc<TraitSpec>>),
    Wildcard,
}

impl TypeSpec {
    pub fn is_tuple(&self) -> bool {
        match self {
            TypeSpec::Tuple(_) => true,
            TypeSpec::Array { .. }
            | TypeSpec::Named(_, _)
            | TypeSpec::Inverted(_)
            | TypeSpec::CopyView(_)
            | TypeSpec::Impl(_)
            | TypeSpec::Wildcard => false,
        }
    }

    pub fn is_empty_tuple(&self) -> bool {
        match self {
            TypeSpec::Tuple(ts) => ts.is_empty(),
            TypeSpec::Array { .. }
            | TypeSpec::Named(_, _)
            | TypeSpec::Inverted(_)
            | TypeSpec::CopyView(_)
            | TypeSpec::Impl(_)
            | TypeSpec::Wildcard => false,
        }
    }
}

impl std::fmt::Display for TypeSpec {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            TypeSpec::Tuple(inner) => {
                write!(f, "({})", inner.iter().map(|i| format!("{i}")).join(", "))
            }
            TypeSpec::Array { inner, size } => write!(f, "[{inner}; {size}]"),
            TypeSpec::Named(name, args) => {
                let args = match args {
                    Some(a) => format!("<{}>", a.iter().map(|a| format!("{a}")).join(", ")),
                    None => String::new(),
                };
                write!(f, "{name}{args}")
            }
            TypeSpec::Inverted(inner) => write!(f, "inv {inner}"),
            TypeSpec::CopyView(inner) => write!(f, "&{inner}"),
            TypeSpec::Impl(trait_specs) => write!(
                f,
                "impl {}",
                trait_specs.iter().map(|s| format!("{s}")).join(" + ")
            ),
            TypeSpec::Wildcard => write!(f, "_"),
        }
    }
}

#[derive(PartialEq, Debug, Clone)]
pub enum ArgumentPattern {
    Named(Vec<(Loc<Identifier>, Option<Loc<Pattern>>)>),
    Positional(Vec<Loc<Pattern>>),
}

#[derive(PartialEq, Debug, Clone)]
pub enum Pattern {
    Integer(IntLiteral),
    Bool(bool),
    Bound(Loc<Identifier>, Box<Loc<Pattern>>),
    Path {
        wire: Option<Loc<()>>,
        path: Loc<Path>,
    },
    Tuple(Vec<Loc<Pattern>>),
    Array(Vec<Loc<Pattern>>),
    Type(Loc<Path>, Loc<ArgumentPattern>),
}

// Helper constructors for writing neater tests
impl Pattern {
    pub fn integer(val: i32) -> Self {
        Pattern::Integer(IntLiteral::Unsized(val.to_bigint()))
    }
    pub fn name(name: &str) -> Loc<Self> {
        Pattern::Path {
            wire: None,
            path: Path::from_strs(&[name]).nowhere(),
        }
        .nowhere()
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum MacroFragment {
    Block,
    Expr,
    Ident,
    Item,
    Literal,
    Pattern,
    Path,
    Statement,
    Tokens,
    Type,
    Visibility,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum MacroRepetitions {
    Optional,
    Many0,
    Many1,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum MacroPattern {
    Token(Loc<TokenKind>),
    RepeatedSubpattern {
        parts: Vec<Loc<MacroPattern>>,
        delim: Option<Loc<TokenKind>>,
        reps: Loc<MacroRepetitions>,
    },
    EnclosedSubpattern {
        parts: Vec<Loc<MacroPattern>>,
        open_delim: Loc<TokenKind>,
        close_delim: Loc<TokenKind>,
    },
    Fragment {
        name: Loc<Identifier>,
        kind: Loc<Identifier>,
    },
}

#[derive(PartialEq, Debug, Clone)]
pub enum NamedArgument {
    Full(Loc<Identifier>, Loc<Expression>),
    /// Binds a local variable to an argument with the same name
    Short(Loc<Identifier>),
}

#[derive(PartialEq, Debug, Clone)]
pub enum ArgumentList {
    Positional(Vec<Loc<Expression>>),
    Named(Vec<NamedArgument>),
}

#[derive(PartialEq, Debug, Clone)]
pub enum Inequality {
    Eq,
    Neq,
    Lt,
    Leq,
    Gt,
    Geq,
}

#[derive(PartialEq, Debug, Clone)]
pub enum WhereClause {
    GenericInt {
        target: Loc<Path>,
        kind: Inequality,
        expression: Loc<Expression>,
        if_unsatisfied: Option<String>,
    },
    TraitBounds {
        target: Loc<Path>,
        traits: Vec<Loc<TraitSpec>>,
    },
}
impl WhereClause {
    pub fn target(&self) -> &Loc<Path> {
        match self {
            WhereClause::GenericInt {
                target,
                kind: _,
                expression: _,
                if_unsatisfied: _,
            } => target,
            WhereClause::TraitBounds { target, traits: _ } => target,
        }
    }
}

#[derive(PartialEq, Debug, Clone)]
pub struct AssocType {
    pub name: Loc<Identifier>,
    pub type_params: Option<Loc<Vec<Loc<TypeParam>>>>,
}

#[derive(PartialEq, Debug, Clone)]
pub enum BinaryOperator {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Neq,
    Lt,
    Gt,
    Le,
    Ge,
    LogicalAnd,
    LogicalOr,
    LogicalXor,
    LeftShift,
    RightShift,
    ArithmeticRightShift,
    LeftRotate,
    RightRotate,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    WrappingLeftShift,
    WrappingRightShift,
}

impl std::fmt::Display for BinaryOperator {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            BinaryOperator::Add => write!(f, "+"),
            BinaryOperator::Sub => write!(f, "-"),
            BinaryOperator::Mul => write!(f, "*"),
            BinaryOperator::Div => write!(f, "/"),
            BinaryOperator::Mod => write!(f, "%"),
            BinaryOperator::Eq => write!(f, "=="),
            BinaryOperator::Neq => write!(f, "!="),
            BinaryOperator::Lt => write!(f, "<"),
            BinaryOperator::Gt => write!(f, ">"),
            BinaryOperator::Le => write!(f, "<="),
            BinaryOperator::Ge => write!(f, ">="),
            BinaryOperator::LogicalAnd => write!(f, "&"),
            BinaryOperator::LogicalOr => write!(f, "|"),
            BinaryOperator::LogicalXor => write!(f, "^"),
            BinaryOperator::LeftShift => write!(f, "<<"),
            BinaryOperator::RightShift => write!(f, ">>"),
            BinaryOperator::LeftRotate => write!(f, "<><"),
            BinaryOperator::RightRotate => write!(f, "><>"),
            BinaryOperator::ArithmeticRightShift => write!(f, ">>>"),
            BinaryOperator::BitwiseAnd => write!(f, "&&"),
            BinaryOperator::BitwiseOr => write!(f, "||"),
            BinaryOperator::BitwiseXor => write!(f, "^^"),
            BinaryOperator::WrappingAdd => write!(f, "+."),
            BinaryOperator::WrappingSub => write!(f, "-."),
            BinaryOperator::WrappingMul => write!(f, "*."),
            BinaryOperator::WrappingLeftShift => write!(f, "<<."),
            BinaryOperator::WrappingRightShift => write!(f, ">>."),
        }
    }
}

#[derive(PartialEq, Debug, Clone)]
pub enum UnaryOperator {
    Sub,
    Not,
    BitwiseNot,
    WrappingSub,
    Dereference,
    Reference,
}

impl std::fmt::Display for UnaryOperator {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            UnaryOperator::Sub => write!(f, "-"),
            UnaryOperator::Not => write!(f, "!"),
            UnaryOperator::BitwiseNot => write!(f, "~"),
            UnaryOperator::WrappingSub => write!(f, "-."),
            UnaryOperator::Dereference => write!(f, "*"),
            UnaryOperator::Reference => write!(f, "&"),
        }
    }
}

#[derive(PartialEq, Debug, Clone)]
pub enum PipelineStageReference {
    Relative(Loc<TypeExpression>),
    Absolute(Loc<Identifier>),
}

#[derive(PartialEq, Debug, Clone)]
pub enum CallKind {
    Function,
    Entity(Loc<()>),
    Pipeline(Loc<()>, PipelineLatency),
}

#[derive(PartialEq, Debug, Clone)]
pub enum BitLiteral {
    Low,
    High,
    HighImp,
}

#[derive(PartialEq, Debug, Clone)]
pub enum IncompleteExpression {
    IncompleteDot {
        base: Box<Loc<Expression>>,
        has_inst: bool,
        has_latency: bool,
    },
}

#[derive(PartialEq, Debug, Clone)]
pub enum Expression {
    Identifier(Loc<Path>),
    IntLiteral(Loc<IntLiteral>),
    BoolLiteral(Loc<bool>),
    StrLiteral(Loc<String>),
    TriLiteral(Loc<BitLiteral>),
    /// `[1, 2, 3]`. The Option contains a label, if present
    ArrayLiteral(Vec<(Option<Loc<Identifier>>, Loc<Expression>)>),
    /// `[<expr>; <amount>]`
    /// amount is a const generic
    ArrayShorthandLiteral(Box<Loc<Expression>>, Box<Loc<Expression>>),
    Index(Box<Loc<Expression>>, Box<Loc<Expression>>),
    RangeIndex {
        target: Box<Loc<Expression>>,
        // NOTE: These are const generics
        start: Option<Box<Loc<Expression>>>,
        end: Option<Box<Loc<Expression>>>,
    },
    Parenthesized(Box<Loc<Expression>>),
    TupleLiteral(Vec<Loc<Expression>>),
    TupleIndex {
        target: Box<Loc<Expression>>,
        index: Loc<u128>,
        deprecated_syntax: bool,
    },
    FieldAccess(Box<Loc<Expression>>, Loc<Identifier>),
    TypeCast(Box<Loc<Expression>>, Loc<TypeExpression>),
    Lambda {
        unit_kind: Loc<UnitKind>,
        args: Loc<Vec<Loc<Pattern>>>,
        body: Box<Loc<Block>>,
    },
    InvCtor {
        inv_loc: Loc<()>,
        callee: Loc<Path>,
        args: Option<Loc<ArgumentList>>,
        turbofish: Option<Loc<TurbofishInner>>,
    },
    /// A call to a standalone or associated function, will be differentiated in ast lowering.
    Call {
        kind: CallKind,
        callee: Loc<Path>,
        args: Loc<ArgumentList>,
        turbofish: Option<Loc<TurbofishInner>>,
    },
    MethodCall {
        target: Box<Loc<Expression>>,
        name: Loc<Identifier>,
        args: Loc<ArgumentList>,
        kind: CallKind,
        turbofish: Option<Loc<TurbofishInner>>,
    },
    MacroCall {
        callee: Loc<Path>,
        tokens: Vec<Loc<TokenKind>>,
        parse_ctx: Rc<ParseCtx>,
    },
    If {
        cond: Box<Loc<Expression>>,
        on_true: Box<Loc<Expression>>,
        on_false: Box<Loc<Expression>>,
    },
    TypeLevelIf {
        cond: Box<Loc<Expression>>,
        on_true: Box<Loc<Expression>>,
        on_false: Box<Loc<Expression>>,
    },
    TypeLevelMatch {
        expression: Box<Loc<Expression>>,
        branches: Loc<Vec<(Loc<TypeExpression>, Loc<Expression>)>>,
    },
    Match {
        expression: Box<Loc<Expression>>,
        branches: Loc<Vec<(Loc<Pattern>, Option<Loc<Expression>>, Loc<Expression>)>>,
        if_let: bool,
    },
    UnaryOperator(Loc<UnaryOperator>, Box<Loc<Expression>>),
    BinaryOperator(
        Box<Loc<Expression>>,
        Loc<BinaryOperator>,
        Box<Loc<Expression>>,
    ),
    Block(Box<Block>),
    ConstTypeExpr(Box<Loc<Expression>>),
    Unsafe(Box<Loc<Block>>),
    /// E.g. `stage(-5).x`, `stage('b).y`
    PipelineReference {
        /// ```text
        /// stage(-5).xyz
        /// ^^^^^^^^^
        /// ```
        stage_kw_and_reference_loc: Loc<()>,
        /// ```text
        /// stage(-5).xyz
        ///       ^^
        /// ```
        stage: PipelineStageReference,
        /// ```text
        /// stage(-5).xyz
        ///           ^^^
        /// ```
        name: Loc<Identifier>,
    },
    LabelAccess {
        label: Loc<Path>,
        field: Loc<Identifier>,
    },
    StageValid,
    StageReady,
    StaticUnreachable(Loc<String>),
    /// An expression which is incomplete, but which downstream passes can still
    /// use. The `Diagnostic` is the parse error that would have been emitted
    /// by the parser, and it is the responsibility of some downstream pass
    /// to emit this diagnostic.
    Incomplete(Diagnostic, IncompleteExpression),
}

impl Expression {
    pub fn int_literal_signed(val: i32) -> Self {
        Self::IntLiteral(IntLiteral::unsized_(val).nowhere())
    }

    pub fn bool_literal(val: bool) -> Self {
        Self::BoolLiteral(val.nowhere())
    }

    pub fn as_int_literal(self) -> Option<IntLiteral> {
        match self {
            Expression::IntLiteral(lit) => Some(lit.inner),
            _ => None,
        }
    }

    pub fn assume_block(&self) -> &Block {
        if let Expression::Block(inner) = self {
            inner
        } else {
            panic!("Expected block")
        }
    }

    pub fn variant_str(&self) -> &'static str {
        match self {
            Expression::Identifier(_) => "identifier",
            Expression::IntLiteral(_) => "int literal",
            Expression::BoolLiteral(_) => "bool literal",
            Expression::StrLiteral(_) => "str literal",
            Expression::TriLiteral(_) => "tri-state literal",
            Expression::ArrayLiteral(_) => "array literal",
            Expression::ArrayShorthandLiteral(_, _) => "array shorthand literal",
            Expression::Index(_, _) => "index",
            Expression::RangeIndex { .. } => "range index",
            Expression::Parenthesized(_) => "parenthesized",
            Expression::TupleLiteral(_) => "tuple literal",
            Expression::TupleIndex { .. } => "tuple index",
            Expression::FieldAccess(_, _) => "field access",
            Expression::Incomplete { .. } => "incomplete",
            Expression::TypeCast(_, _) => "type cast",
            Expression::If { .. } => "if",
            Expression::TypeLevelIf { .. } => "type-level if",
            Expression::TypeLevelMatch { .. } => "type-level match",
            Expression::Match { if_let: false, .. } => "match",
            Expression::Match { if_let: true, .. } => "if let",
            Expression::Lambda { .. } => "lambda",
            Expression::InvCtor { .. } => "inv constructor",
            Expression::Call { .. } => "call",
            Expression::MethodCall { .. } => "method call",
            Expression::MacroCall { .. } => "macro call",
            Expression::UnaryOperator(_, _) => "unary operator",
            Expression::BinaryOperator(_, _, _) => "binary operator",
            Expression::ConstTypeExpr(_) => "const type expression",
            Expression::Block(_) => "block",
            Expression::Unsafe(_) => "unsafe",
            Expression::PipelineReference { .. } => "pipeline reference",
            Expression::LabelAccess { .. } => "label access",
            Expression::StageValid => "stage.valid",
            Expression::StageReady => "stage.ready",
            Expression::StaticUnreachable(_) => "static_unreachable",
        }
    }
}

/// An integer literal, which may or may not have been suffixed with `U` to indicate
/// it being an unsigned literal.
#[derive(PartialEq, Debug, Clone)]
pub enum IntLiteral {
    Unsized(BigInt),
    Signed { val: BigInt, size: Option<BigUint> },
    Unsigned { val: BigUint, size: Option<BigUint> },
}

impl IntLiteral {
    pub fn unsized_(val: i32) -> IntLiteral {
        IntLiteral::Unsized(val.to_bigint())
    }

    /// Returns this number as a signed number. Unsigned numbers are losslessly converted to
    /// signed
    pub fn as_signed(self) -> BigInt {
        match self {
            IntLiteral::Signed { val, size: _ } => val,
            IntLiteral::Unsigned { val, size: _ } => val.to_bigint(),
            IntLiteral::Unsized(val) => val,
        }
    }

    // Returns the signed, or unsigned number as a BigUint if it is positive, otherwise,
    // None
    pub fn as_unsigned(self) -> Option<BigUint> {
        match self {
            IntLiteral::Signed { val, size: _ } | IntLiteral::Unsized(val) => {
                if val >= BigInt::zero() {
                    Some(val.to_biguint().unwrap())
                } else {
                    None
                }
            }
            IntLiteral::Unsigned { val, size: _ } => Some(val),
        }
    }

    pub fn is_negative(&self) -> bool {
        match self {
            IntLiteral::Unsized(val) | IntLiteral::Signed { val, size: _ } => val.is_negative(),
            IntLiteral::Unsigned { .. } => false,
        }
    }
}

impl Display for IntLiteral {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            // this is not dry
            IntLiteral::Unsized(val) | IntLiteral::Signed { val, .. } => write!(f, "{}", val),
            IntLiteral::Unsigned { val, .. } => write!(f, "{}", val),
        }
    }
}

#[derive(PartialEq, Debug, Clone, Default)]
pub struct Block {
    pub statements: Vec<Loc<Statement>>,
    pub result: Option<Loc<Expression>>,
}

#[derive(PartialEq, Debug, Clone)]
pub struct Binding {
    pub pattern: Loc<Pattern>,
    pub ty: Option<Loc<TypeSpec>>,
    pub value: Loc<Expression>,
    pub attrs: AttributeList,
}

#[derive(PartialEq, Debug, Clone)]
pub enum Statement {
    Label(Loc<Identifier>),
    Declaration(Vec<Loc<Identifier>>),
    Binding(Binding),
    Expression(Loc<Expression>, AttributeList),
    Memory(Loc<Memory>),
    PipelineRegMarker(Option<Loc<TypeExpression>>, Option<Loc<Expression>>),
    Register(Loc<Register>),
    /// Sets the value of the target expression, which must be a Backward port to
    /// the value of `value`
    Set {
        target: Loc<Expression>,
        value: Loc<Expression>,
    },
    Assert(Loc<Expression>),
    Type(Loc<TypeDeclaration>),
}

impl Statement {
    // Creates a binding from name, type and values without any attributes.
    pub fn binding(
        pattern: Loc<Pattern>,
        ty: Option<Loc<TypeSpec>>,
        value: Loc<Expression>,
    ) -> Self {
        Self::Binding(Binding {
            pattern,
            ty,
            value,
            attrs: AttributeList::empty(),
        })
    }
}

/// A generic type parameter
#[derive(PartialEq, Debug, Clone)]
pub enum TypeParam {
    TypeName {
        name: Loc<Identifier>,
        traits: Vec<Loc<TraitSpec>>,
        default: Option<Loc<TypeExpression>>,
    },
    TypeWithMeta {
        meta: Loc<Identifier>,
        name: Loc<Identifier>,
        default: Option<Loc<TypeExpression>>,
    },
}
impl TypeParam {
    pub fn name(&self) -> &Loc<Identifier> {
        match self {
            TypeParam::TypeName {
                name,
                traits: _,
                default: _,
            } => name,
            TypeParam::TypeWithMeta {
                meta: _,
                name,
                default: _,
            } => name,
        }
    }

    pub fn default(&self) -> &Option<Loc<TypeExpression>> {
        match self {
            TypeParam::TypeName {
                name: _,
                traits: _,
                default,
            } => default,
            TypeParam::TypeWithMeta {
                meta: _,
                name: _,
                default,
            } => default,
        }
    }
}

#[derive(PartialEq, Debug, Clone)]
pub enum GenericBound {
    IntegerConstraint(Loc<Path>, Loc<Expression>),
    TypeConstraint(Loc<Path>, Vec<Loc<Identifier>>),
}

impl GenericBound {
    pub fn path(&self) -> &Loc<Path> {
        match self {
            GenericBound::IntegerConstraint(path, _) => path,
            GenericBound::TypeConstraint(path, _) => path,
        }
    }
}

#[derive(PartialEq, Debug, Clone)]
pub enum Attribute {
    SpadecIntrinsic,
    SpadecParenSugar,
    VerilogAttrs {
        entries: Vec<(Loc<Identifier>, Option<Loc<String>>)>,
    },
    Optimize {
        passes: Vec<Loc<String>>,
    },
    Deprecated {
        since: Option<Loc<String>>,
        note: Option<Loc<String>>,
    },
    NoMangle {
        all: bool,
    },
    Fsm {
        state: Option<Loc<Identifier>>,
    },
    Documentation {
        content: String,
    },
    SurferTranslator(String),
    Inline,
}

impl Attribute {
    pub fn name(&self) -> &str {
        match self {
            Attribute::SpadecIntrinsic => "spadec_intrinsic",
            Attribute::SpadecParenSugar => "spadec_paren_sugar",
            Attribute::VerilogAttrs { .. } => "verilog_attrs",
            Attribute::Optimize { passes: _ } => "optimize",
            Attribute::Deprecated { .. } => "deprecated",
            Attribute::NoMangle { .. } => "no_mangle",
            Attribute::Fsm { .. } => "fsm",
            Attribute::Documentation { .. } => "doc",
            Attribute::SurferTranslator(_) => "surfer_translator",
            Attribute::Inline => "inline",
        }
    }
}

#[derive(PartialEq, Debug, Clone)]
pub struct AttributeList(pub Vec<Loc<Attribute>>);
impl AttributeList {
    pub fn empty() -> Self {
        Self(vec![])
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn from_vec(attrs: Vec<Loc<Attribute>>) -> Self {
        Self(attrs)
    }

    pub fn merge_docs(&self) -> String {
        self.0
            .iter()
            .filter_map(|attr| {
                if let Attribute::Documentation { content } = &attr.inner {
                    Some(content)
                } else {
                    None
                }
            })
            .join("\n")
    }
}

#[derive(PartialEq, Debug, Clone, Copy)]
pub struct WireMarker {}

#[derive(PartialEq, Debug, Clone)]
pub struct ParameterList {
    pub self_: Option<(Loc<AttributeList>, Option<Loc<WireMarker>>, Option<Loc<()>>)>,
    pub args: Vec<(
        AttributeList,
        Option<Loc<WireMarker>>,
        Loc<Identifier>,
        Loc<TypeSpec>,
    )>,
}

impl ParameterList {
    pub fn without_self(
        args: Vec<(
            AttributeList,
            Option<Loc<WireMarker>>,
            Loc<Identifier>,
            Loc<TypeSpec>,
        )>,
    ) -> Self {
        Self { self_: None, args }
    }
}

#[derive(PartialEq, Debug, Clone)]
pub enum PipelineLatency {
    Dynamic(Loc<()>),
    Fixed(Loc<TypeExpression>),
}

#[derive(PartialEq, Debug, Clone)]
pub enum UnitKind {
    Function,
    Entity,
    Pipeline(PipelineLatency),
}

impl UnitKind {
    pub fn is_pipeline(&self) -> bool {
        match self {
            UnitKind::Function => false,
            UnitKind::Entity => false,
            UnitKind::Pipeline(_) => true,
        }
    }
}

impl std::fmt::Display for UnitKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            UnitKind::Function => write!(f, "fn"),
            UnitKind::Entity => write!(f, "entity"),
            UnitKind::Pipeline(_) => write!(f, "pipeline"),
        }
    }
}

#[derive(PartialEq, Debug, Clone)]
pub struct UnitHead {
    pub visibility: Loc<Visibility>,
    pub unsafe_token: Option<Loc<()>>,
    pub extern_token: Option<Loc<()>>,
    pub attributes: AttributeList,
    pub unit_kind: Loc<UnitKind>,
    pub name: Loc<Identifier>,
    pub inputs: Loc<ParameterList>,
    pub output_type: Option<(Loc<()>, Loc<TypeSpec>)>,
    pub type_params: Option<Loc<Vec<Loc<TypeParam>>>>,
    pub where_clauses: Vec<WhereClause>,
}

#[derive(PartialEq, Debug, Clone)]
pub struct Unit {
    pub head: UnitHead,
    pub after_head_loc: Loc<()>,
    /// The body is an expression for ID assignment purposes, but semantic analysis
    /// ensures that it is always a block. If body is `None`, the entity is `extern`.
    pub body: Option<Loc<Expression>>,
}

// FIXME: This shares structural similarity with ParameterList and was previously using
// the same code as those. With the addition of explicit clocks, that's no longer possible
// but in the future when we have implicit clocks throughout the language, we can consider
// re-merging them
#[derive(PartialEq, Debug, Clone)]
pub struct MemoryPort {
    pub name: Loc<Identifier>,
    pub clock: Option<Loc<Expression>>,
    pub ty: Loc<TypeSpec>,
}

#[derive(PartialEq, Debug, Clone)]
pub struct Memory {
    pub keyword: Loc<()>,
    // Backing array type
    pub ty: Option<Loc<TypeSpec>>,
    pub initial: Option<Loc<Expression>>,
    pub members: Loc<Vec<MemoryPort>>,
}

#[derive(PartialEq, Debug, Clone)]
pub struct Register {
    pub keyword: Loc<()>,
    pub pattern: Loc<Pattern>,
    pub clock: Option<Loc<Expression>>,
    pub reset: Option<(Loc<Expression>, Loc<Expression>)>,
    pub initial: Option<Loc<Expression>>,
    pub value: Loc<Expression>,
    pub value_type: Option<Loc<TypeSpec>>,
    pub attributes: AttributeList,
}

pub type MacroRules = Vec<(Loc<MacroPattern>, Vec<Loc<TokenKind>>)>;

/// A definition of a macro
#[derive(PartialEq, Debug, Clone)]
pub struct MacroDef {
    pub visibility: Loc<Visibility>,
    pub name: Loc<Identifier>,
    pub rules: MacroRules,
    pub attributes: AttributeList,
}

/// A definition of a trait
#[derive(PartialEq, Debug, Clone)]
pub struct TraitDef {
    pub visibility: Loc<Visibility>,
    pub name: Loc<Identifier>,
    pub type_params: Option<Loc<Vec<Loc<TypeParam>>>>,
    pub subtraits: Vec<Loc<TraitSpec>>,
    pub where_clauses: Vec<WhereClause>,
    pub attributes: AttributeList,
    pub assoc_types: Vec<Loc<AssocType>>,
    pub methods: Vec<Loc<UnitHead>>,
}

/// A specification of a trait with type parameters
#[derive(PartialEq, Debug, Clone)]
pub struct TraitSpec {
    pub path: Loc<Path>,
    pub type_params: Option<Loc<Vec<Loc<TypeExpression>>>>,
    pub paren_syntax: bool,
}

impl std::fmt::Display for TraitSpec {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Self {
            path,
            type_params,
            paren_syntax,
        } = self;

        if *paren_syntax {
            let mut type_params = type_params.clone().unwrap();
            let return_type = type_params.pop().unwrap();
            let param_tuple = type_params.pop().unwrap();

            let type_params_string = match type_params.as_slice() {
                [] => String::new(),
                params => format!("<{}>", params.iter().map(|p| format!("{p}")).join(", ")),
            };

            let return_type_string = match return_type.inner {
                TypeExpression::TypeSpec(ts) if ts.is_empty_tuple() => String::new(),
                ty => format!(" -> {ty}"),
            };

            write!(
                f,
                "{path}{type_params_string}{param_tuple}{return_type_string}",
            )
        } else {
            write!(
                f,
                "{path}{}",
                type_params
                    .as_ref()
                    .map(|tp| { format!("<{}>", tp.iter().map(|e| format!("{e}")).join(", ")) })
                    .unwrap_or(String::new())
            )
        }
    }
}

#[derive(PartialEq, Debug, Clone)]
pub struct ImplBlock {
    pub r#trait: Option<Loc<TraitSpec>>,
    pub type_params: Option<Loc<Vec<Loc<TypeParam>>>>,
    pub where_clauses: Vec<WhereClause>,
    pub target: Loc<TypeSpec>,
    pub assoc_types: Vec<Loc<TypeDeclaration>>,
    pub units: Vec<Loc<Unit>>,
}

/// Declaration of an enum
#[derive(PartialEq, Debug, Clone)]
pub struct Enum {
    pub attributes: AttributeList,
    pub name: Loc<Identifier>,
    pub variants: Vec<EnumVariant>,
}

#[derive(PartialEq, Debug, Clone)]
pub struct EnumVariant {
    pub attributes: AttributeList,
    pub name: Loc<Identifier>,
    pub args: Option<Loc<ParameterList>>,
}

#[derive(PartialEq, Debug, Clone)]
pub struct Struct {
    pub attributes: AttributeList,
    pub name: Loc<Identifier>,
    pub members: Loc<ParameterList>,
}

#[derive(PartialEq, Debug, Clone)]
pub struct TypeAlias {
    pub attributes: AttributeList,
    pub name: Loc<Identifier>,
    pub type_spec: Loc<TypeSpec>,
}

#[derive(PartialEq, Debug, Clone)]
pub enum TypeDeclKind {
    Enum(Loc<Enum>),
    Struct(Loc<Struct>),
    Alias(Loc<TypeAlias>),
}

/// A declaration of a new type
#[derive(PartialEq, Debug, Clone)]
pub struct TypeDeclaration {
    pub visibility: Loc<Visibility>,
    pub name: Loc<Identifier>,
    pub kind: TypeDeclKind,
    pub generic_args: Option<Loc<Vec<Loc<TypeParam>>>>,
}

#[derive(PartialEq, Debug, Clone)]
pub struct UseStatement {
    pub visibility: Loc<Visibility>,
    pub path: Loc<Path>,
    pub alias: Option<Loc<Identifier>>,
}

/// Items are things typically present at the top level of a module such as
/// entities, pipelines, submodules etc.
#[derive(PartialEq, Debug, Clone)]
pub enum Item {
    Unit(Loc<Unit>),
    MacroDef(Loc<MacroDef>),
    TraitDef(Loc<TraitDef>),
    Type(Loc<TypeDeclaration>),
    ExternalMod(Loc<ExternalMod>),
    Module(Loc<Module>),
    Use(AttributeList, Loc<Vec<UseStatement>>),
    ImplBlock(Loc<ImplBlock>),
}

impl Item {
    pub fn name(&self) -> Option<&Identifier> {
        match self {
            Item::Unit(u) => Some(&u.head.name.inner),
            Item::MacroDef(m) => Some(&m.name.inner),
            Item::TraitDef(t) => Some(&t.name.inner),
            Item::Type(t) => Some(&t.name.inner),
            Item::Module(m) => Some(&m.name.inner),
            Item::ExternalMod(m) => Some(&m.name.inner),
            Item::Use(_, _) => None,
            Item::ImplBlock(_) => None,
        }
    }

    pub fn variant_str(&self) -> &'static str {
        match self {
            Item::Unit(_) => "unit",
            Item::MacroDef(_) => "macro definition",
            Item::TraitDef(_) => "trait definition",
            Item::Type(_) => "type",
            Item::Module(_) => "module",
            Item::ExternalMod(_) => "module",
            Item::Use(_, _) => "use",
            Item::ImplBlock(_) => "impl",
        }
    }
}

#[derive(PartialEq, Debug, Clone)]
pub struct ExternalMod {
    pub visibility: Loc<Visibility>,
    pub name: Loc<Identifier>,
    pub attributes: AttributeList,
}

#[derive(PartialEq, Debug, Clone)]
pub struct Module {
    pub visibility: Loc<Visibility>,
    pub name: Loc<Identifier>,
    pub body: Loc<ModuleBody>,
    pub attributes: AttributeList,
}

#[derive(PartialEq, Debug, Clone)]
pub struct ModuleBody {
    pub members: Vec<Item>,
    pub documentation: Vec<String>,
}

/// Contains AST nodes that were found during parsing even if they did not end
/// up being part of a complete ast node.
///
/// For example,
/// ```
/// match something {
///     path::
/// }
/// ```
///
/// would result in `path::` being added to `paths` even though the match expression
/// is missing a branch which makes the parser bail
///
/// This is primarily used by completion
#[derive(Clone, Default, Serialize, Deserialize)]
pub struct FloatingNodes {
    pub paths: Vec<Loc<Path>>,
    /// Locs that track where namespaces are created
    /// The paths here are _not_ absolute, they are relative to to any more broad module locs
    ///
    /// For example
    ///
    /// ```spade
    /// src/submod/subfile.spade:
    /// mod a {}
    /// ```
    ///
    /// results in two modules:
    /// `proj::submod::subfile` and `a`, Loc'd appropriately
    ///
    /// To infer the actual path, the modules have to be walked in expanding order
    pub namespaces: Vec<Loc<ModuleNamespace>>,
}

impl FloatingNodes {
    pub fn add_path(&mut self, path: Loc<Path>) {
        self.paths.push(path)
    }

    pub fn merge(&mut self, other: FloatingNodes) {
        let FloatingNodes { paths, namespaces } = other;
        self.paths.extend(paths);
        self.namespaces.extend(namespaces);
    }
}
