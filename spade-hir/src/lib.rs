pub mod auto_traits;
pub mod expression;
pub mod impl_tab;
pub mod param_util;
pub mod pretty_debug;
pub mod pretty_print;
pub mod symbol_table;
pub mod testutil;

use std::collections::BTreeMap;
use std::fmt::Formatter;

pub use expression::{Argument, ArgumentKind, ArgumentList, ExprKind, Expression};
use itertools::Itertools;
use num::BigInt;
use rustc_hash::FxHashMap as HashMap;
use serde::{Deserialize, Serialize};
use spade_common::id_tracker::{ExprID, GenericID, ImplID};
use spade_common::{
    location_info::{Loc, WithLocation},
    name::{Identifier, NameID, Path, PathSegment},
    num_ext::InfallibleToBigInt,
};
use spade_diagnostics::Diagnostic;
use spade_types::{PrimitiveType, meta_types::MetaType};

use crate::impl_tab::ImplTab;
use crate::pretty_print::PrettyPrint;

/**
  Representation of the language with most language constructs still present, with
  more correctness guaranatees than the AST, such as types actually existing.
*/

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct Block {
    pub statements: Vec<Loc<Statement>>,
    pub result: Option<Loc<Expression>>,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct PatternArgument {
    pub target: Loc<Identifier>,
    pub value: Loc<Pattern>,
    pub kind: ArgumentKind,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum PatternKind {
    Integer(BigInt),
    Bool(bool),
    Bound {
        name: Loc<NameID>,
        inner: Option<Box<Loc<Pattern>>>,
        pre_declared: bool,
        wire: Option<Loc<()>>,
    },
    Tuple(Vec<Loc<Pattern>>),
    Array(Vec<Loc<Pattern>>),
    /// Instantiation of an entity. While the argument contains information about
    /// argument names, for codegen purposes, the arguments must be ordered in
    /// the target order. I.e. they should all act as positioanl arguments
    Type(Loc<NameID>, Vec<PatternArgument>),
}
impl PatternKind {
    pub fn name(name: Loc<NameID>) -> Self {
        PatternKind::Bound {
            name,
            inner: None,
            pre_declared: false,
            wire: None,
        }
    }

    pub fn integer(val: i32) -> Self {
        Self::Integer(val.to_bigint())
    }
}
impl PatternKind {
    pub fn with_id(self, id: ExprID) -> Pattern {
        Pattern { id, kind: self }
    }

    pub fn idless(self) -> Pattern {
        Pattern {
            id: ExprID(0),
            kind: self,
        }
    }
}
impl std::fmt::Display for PatternKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PatternKind::Integer(val) => write!(f, "{val}"),
            PatternKind::Bool(val) => write!(f, "{val}"),
            PatternKind::Bound {
                name, inner: None, ..
            } => write!(f, "{name}"),
            PatternKind::Bound {
                name,
                inner: Some(pat),
                ..
            } => write!(f, "{name} @ {}", pat.kind),
            PatternKind::Tuple(members) => {
                write!(
                    f,
                    "({})",
                    members.iter().map(|m| format!("{}", m.kind)).join(", ")
                )
            }
            PatternKind::Array(members) => {
                write!(
                    f,
                    "[{}]",
                    members.iter().map(|m| format!("{}", m.kind)).join(", ")
                )
            }
            PatternKind::Type(name, _) => write!(f, "{name}(..)"),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Pattern {
    // Unique ID of the pattern for use in type inference. Shared with expressions
    // meaning there are no expression/pattern id collisions
    pub id: ExprID,
    pub kind: PatternKind,
}

impl Pattern {
    pub fn get_names(&self) -> Vec<Loc<NameID>> {
        match &self.kind {
            PatternKind::Integer(_) => vec![],
            PatternKind::Bool(_) => vec![],
            PatternKind::Bound {
                name,
                inner,
                pre_declared: _,
                wire: _,
            } => Some(name.clone())
                .iter()
                .cloned()
                .chain(inner.iter().flat_map(|i| i.get_names()))
                .collect(),
            PatternKind::Tuple(inner) => inner.iter().flat_map(|i| i.get_names()).collect(),
            PatternKind::Type(_, args) => {
                args.iter().flat_map(|arg| arg.value.get_names()).collect()
            }
            PatternKind::Array(inner) => inner.iter().flat_map(|i| i.get_names()).collect(),
        }
    }

    pub fn get_names_and_wireness(&self) -> Vec<(Loc<NameID>, Option<Loc<()>>)> {
        match &self.kind {
            PatternKind::Integer(_) => vec![],
            PatternKind::Bool(_) => vec![],
            PatternKind::Bound {
                name,
                pre_declared: _,
                inner,
                wire,
            } => vec![(name.clone(), *wire)]
                .into_iter()
                .chain(inner.iter().flat_map(|i| i.get_names_and_wireness()))
                .collect(),
            PatternKind::Tuple(inner) => inner
                .iter()
                .flat_map(|i| i.get_names_and_wireness())
                .collect(),
            PatternKind::Type(_, args) => args
                .iter()
                .flat_map(|arg| arg.value.get_names_and_wireness())
                .collect(),
            PatternKind::Array(inner) => inner
                .iter()
                .flat_map(|i| i.get_names_and_wireness())
                .collect(),
        }
    }
}

impl PartialEq for Pattern {
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct Binding {
    pub pattern: Loc<Pattern>,
    pub ty: Option<Loc<TypeSpec>>,
    pub value: Loc<Expression>,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum PipelineRegMarkerExtra {
    Condition(Loc<Expression>),
    Count {
        count: Loc<TypeExpression>,
        count_typeexpr_id: ExprID,
    },
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum Statement {
    Error,
    Binding(Binding),
    Expression(Loc<Expression>),
    Memory(Memory),
    Register(Register),
    Declaration(Vec<Loc<NameID>>),
    PipelineRegMarker(Option<PipelineRegMarkerExtra>),
    Label(Loc<NameID>),
    Assert(Loc<Expression>),
}

impl Statement {
    /// NOTE: For use in tests
    pub fn named_let(pattern_id: ExprID, name_id: Loc<NameID>, val: Expression) -> Self {
        Self::Binding(Binding {
            pattern: PatternKind::name(name_id).with_id(pattern_id).nowhere(),
            ty: None,
            value: val.nowhere(),
        })
    }

    pub fn binding(
        pattern: Loc<Pattern>,
        ty: Option<Loc<TypeSpec>>,
        value: Loc<Expression>,
    ) -> Statement {
        Statement::Binding(Binding { pattern, ty, value })
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct MemoryPort {
    pub name: Loc<NameID>,
    pub clock: Option<Loc<Expression>>,
    pub ty: Loc<TypeSpec>,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct MemoryPortList(pub Vec<MemoryPort>);

impl MemoryPortList {
    pub fn get_names(&self) -> Vec<Loc<NameID>> {
        self.0.iter().map(|port| port.name.clone()).collect()
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct Memory {
    // Backing array type
    pub ty: Option<Loc<TypeSpec>>,
    pub array_typespec_id: ExprID,
    pub keyword: Loc<()>,
    pub initial: Option<Loc<Expression>>,
    pub ports: Loc<MemoryPortList>,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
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

#[derive(PartialEq, Debug, Clone, PartialOrd, Eq, Ord, Serialize, Deserialize)]
pub struct Module {
    pub name: Loc<NameID>,
    pub documentation: String,
}

/// Type params have both an identifier and a NameID since they go through the
/// ast lowering process in a few separate steps, and the identifier needs to be
/// re-added to the symtab multiple times
#[derive(PartialEq, Debug, Clone, Hash, Eq, Serialize, Deserialize)]
pub struct TypeParam {
    pub name: Generic,
    pub trait_bounds: Vec<Loc<TraitSpec>>,
    pub meta: MetaType,
    pub default: Option<Box<Loc<TypeExpression>>>,
}
impl TypeParam {
    pub fn name_id(&self) -> Option<&Loc<NameID>> {
        self.name.name_id()
    }

    pub fn ident(&self) -> Option<&Loc<Identifier>> {
        self.name.ident()
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize, Hash, Eq)]
pub enum TypeExpression {
    /// A boolean value
    Bool(bool),
    /// An integer value
    Integer(BigInt),
    /// A string value
    String(String),
    /// Another type
    TypeSpec(TypeSpec),
    ConstGeneric(Loc<ConstGeneric>),
}

impl TypeExpression {
    fn replace_in(self, from: &TypeSpec, to: &TypeSpec) -> Self {
        match self {
            TypeExpression::TypeSpec(type_spec) => {
                TypeExpression::TypeSpec(type_spec.replace_in(from, to))
            }
            TypeExpression::Bool(_) => self,
            TypeExpression::Integer(_) => self,
            TypeExpression::String(_) => self,
            TypeExpression::ConstGeneric(_) => self,
        }
    }

    fn replace_expr_in(self, from: &TypeExpression, to: &TypeExpression) -> Self {
        if &self == from {
            to.clone()
        } else {
            match self {
                TypeExpression::TypeSpec(type_spec) => {
                    TypeExpression::TypeSpec(type_spec.replace_expr_in(from, to))
                }
                TypeExpression::Bool(_) => self,
                TypeExpression::Integer(_) => self,
                TypeExpression::String(_) => self,
                TypeExpression::ConstGeneric(_) => self,
            }
        }
    }
}

impl std::fmt::Display for TypeExpression {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            TypeExpression::Bool(val) => write!(f, "{val}"),
            TypeExpression::Integer(val) => write!(f, "{val}"),
            TypeExpression::String(val) => write!(f, "{val:?}"),
            TypeExpression::TypeSpec(val) => write!(f, "{val}"),
            TypeExpression::ConstGeneric(val) => write!(f, "{val}"),
        }
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize, Hash, Eq, PartialOrd, Ord)]
pub enum Generic {
    Named(Loc<NameID>),
    Hidden(Loc<GenericID>),
}

impl Generic {
    pub fn loc(&self) -> Loc<()> {
        match self {
            Generic::Named(name_id) => name_id.loc(),
            Generic::Hidden(id) => id.loc(),
        }
    }

    pub fn name_id(&self) -> Option<&Loc<NameID>> {
        match &self {
            Generic::Named(name_id) => Some(name_id),
            Generic::Hidden(_) => None,
        }
    }

    pub fn ident(&self) -> Option<&Loc<Identifier>> {
        match self.name_id() {
            Some(id) => id.1.0.last().map(PathSegment::unwrap_named),
            None => None,
        }
    }
}

/// A specification of a type to be used. For example, the types of input/output arguments the type
/// of fields in a struct etc.
#[derive(PartialEq, Debug, Clone, Serialize, Deserialize, Hash, Eq)]
pub enum TypeSpec {
    /// The type is a declared type (struct, enum, typedef etc.) with n arguments
    Declared(Loc<NameID>, Vec<Loc<TypeExpression>>),
    /// The type is a generic argument visible in the current scope
    Generic(Generic),
    /// The type is a tuple of other variables
    Tuple(Vec<Loc<TypeSpec>>),
    Array {
        inner: Box<Loc<TypeSpec>>,
        size: Box<Loc<TypeExpression>>,
    },
    Inverted(Box<Loc<TypeSpec>>),
    CopyView(Box<Loc<TypeSpec>>),
    /// The type of the `self` parameter in a trait method spec. Should not
    /// occur in non-traits. The Loc is only used for diag_bails, so an approximate
    /// reference is fine.
    TraitSelf(Loc<()>),
    /// A wildcard, cannot occur everywhere, but ast lowering enusres that wildcards are valid,
    /// i.e. it is safe to emit a Diagnostic::bug if this is encountered where it is invalid
    Wildcard(Loc<()>),
}

// Quick functions for creating types without typing so much
impl TypeSpec {
    pub fn unit() -> Self {
        TypeSpec::Tuple(Vec::new())
    }

    pub fn is_empty_tuple(&self) -> bool {
        match self {
            TypeSpec::Tuple(_) => true,
            TypeSpec::Declared(_, _)
            | TypeSpec::Generic(_)
            | TypeSpec::Array { .. }
            | TypeSpec::Inverted(_)
            | TypeSpec::CopyView(_)
            | TypeSpec::TraitSelf(_)
            | TypeSpec::Wildcard(_) => false,
        }
    }

    pub fn type_params(&self) -> Vec<TypeExpression> {
        match self {
            TypeSpec::Declared(_, exprs) => exprs.clone().into_iter().map(|e| e.inner).collect(),
            TypeSpec::Generic(_) => vec![],
            TypeSpec::Tuple(_) => vec![],
            TypeSpec::Array { inner, size } => {
                vec![
                    TypeExpression::TypeSpec(inner.inner.clone()),
                    size.inner.clone(),
                ]
            }
            TypeSpec::Inverted(inner) => vec![TypeExpression::TypeSpec(inner.inner.clone())],
            TypeSpec::CopyView(_) => vec![],
            TypeSpec::TraitSelf(_) => vec![],
            TypeSpec::Wildcard(_) => vec![],
        }
    }

    pub fn replace_in(self, from: &TypeSpec, to: &TypeSpec) -> Self {
        if &self == from {
            to.clone()
        } else {
            match self {
                TypeSpec::Declared(base, inner) => TypeSpec::Declared(
                    base.clone(),
                    inner
                        .into_iter()
                        .map(|expr| expr.map(|s| s.replace_in(from, to)))
                        .collect(),
                ),
                TypeSpec::Generic(_) => self.clone(),
                TypeSpec::Tuple(inner) => TypeSpec::Tuple(
                    inner
                        .into_iter()
                        .map(|s| s.map(|s| s.replace_in(from, to)))
                        .collect(),
                ),
                TypeSpec::Array { inner, size } => TypeSpec::Array {
                    inner: Box::new(inner.map(|s| s.replace_in(from, to))),
                    size: Box::new(size.map(|s| s.replace_in(from, to))),
                },
                TypeSpec::Inverted(inner) => {
                    TypeSpec::Inverted(Box::new(inner.map(|s| s.replace_in(from, to))))
                }
                TypeSpec::CopyView(inner) => {
                    TypeSpec::CopyView(Box::new(inner.map(|s| s.replace_in(from, to))))
                }
                TypeSpec::TraitSelf(_) => self,
                TypeSpec::Wildcard(_) => self,
            }
        }
    }

    pub fn replace_expr_in(self, from: &TypeExpression, to: &TypeExpression) -> Self {
        match self {
            TypeSpec::Declared(base, inner) => TypeSpec::Declared(
                base.clone(),
                inner
                    .into_iter()
                    .map(|expr| expr.map(|s| s.replace_expr_in(from, to)))
                    .collect(),
            ),
            TypeSpec::Generic(_) => self.clone(),
            TypeSpec::Tuple(inner) => TypeSpec::Tuple(
                inner
                    .into_iter()
                    .map(|s| s.map(|s| s.replace_expr_in(from, to)))
                    .collect(),
            ),
            TypeSpec::Array { inner, size } => TypeSpec::Array {
                inner: Box::new(inner.map(|s| s.replace_expr_in(from, to))),
                size: Box::new(size.map(|s| s.replace_expr_in(from, to))),
            },
            TypeSpec::Inverted(inner) => {
                TypeSpec::Inverted(Box::new(inner.map(|s| s.replace_expr_in(from, to))))
            }
            TypeSpec::CopyView(inner) => {
                TypeSpec::CopyView(Box::new(inner.map(|s| s.replace_expr_in(from, to))))
            }
            TypeSpec::TraitSelf(_) => self,
            TypeSpec::Wildcard(_) => self,
        }
    }
}

impl std::fmt::Display for TypeSpec {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let str = match self {
            TypeSpec::Declared(name, params) => {
                let type_params = if params.is_empty() {
                    String::from("")
                } else {
                    format!(
                        "<{}>",
                        params
                            .iter()
                            .map(|g| format!("{g}"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                };
                format!("{name}{type_params}")
            }
            TypeSpec::Generic(Generic::Named(name)) => format!("{name}"),
            TypeSpec::Generic(Generic::Hidden(_)) => "(hidden generic)".to_string(),
            TypeSpec::Tuple(members) => {
                format!(
                    "({})",
                    members
                        .iter()
                        .map(|m| format!("{m}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
            TypeSpec::Array { inner, size } => format!("[{inner}; {size}]"),
            TypeSpec::Inverted(inner) => format!("~{inner}"),
            TypeSpec::CopyView(inner) => format!("&{inner}"),
            TypeSpec::TraitSelf(_) => "Self".into(),
            TypeSpec::Wildcard(_) => "_".into(),
        };
        write!(f, "{str}")
    }
}

/// A specification of a trait with type parameters
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize, Hash, Eq)]
pub struct TraitSpec {
    pub name: TraitName,
    pub type_params: Option<Loc<Vec<Loc<TypeExpression>>>>,
    pub paren_syntax: bool,
}

impl TraitSpec {
    pub fn replace_in(self, from: &TypeSpec, to: &TypeSpec) -> Self {
        TraitSpec {
            name: self.name,
            paren_syntax: self.paren_syntax,
            type_params: self.type_params.as_ref().map(|tp| {
                tp.iter()
                    .map(|e| e.inner.clone().replace_in(from, to).at_loc(e))
                    .collect::<Vec<_>>()
                    .at_loc(tp)
            }),
        }
    }
}

impl std::fmt::Display for TraitSpec {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Self {
            name,
            type_params,
            paren_syntax,
        } = self;

        let path = match name.path_loc() {
            None => "(anonymous)".to_string(),
            Some(path) => format!("{path}"),
        };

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
                "{name}{}",
                type_params
                    .as_ref()
                    .map(|tp| { format!("<{}>", tp.iter().map(|e| format!("{e}")).join(", ")) })
                    .unwrap_or(String::new())
            )
        }
    }
}

/// Declaration of an enum
#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct Enum {
    pub options: Vec<(Loc<NameID>, Loc<ParameterList>)>,
    pub documentation: String,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct Struct {
    pub members: Loc<ParameterList>,
    pub attributes: AttributeList,
    pub documentation: String,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct TypeAlias {
    pub type_spec: Loc<TypeSpec>,
    pub documentation: String,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum TypeDeclKind {
    Enum(Loc<Enum>),
    Primitive(PrimitiveType),
    Struct(Loc<Struct>),
    Alias(Loc<TypeAlias>),
}
impl TypeDeclKind {
    pub fn name(&self) -> &str {
        match self {
            TypeDeclKind::Enum(_) => "enum",
            TypeDeclKind::Primitive(_) => "primitive",
            TypeDeclKind::Struct(_) => "struct",
            TypeDeclKind::Alias(_) => "type alias",
        }
    }
}

/// A declaration of a new type
#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct TypeDeclaration {
    pub name: Loc<NameID>,
    pub kind: TypeDeclKind,
    pub generic_args: Vec<Loc<TypeParam>>,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize, Hash, Eq)]
pub enum ConstGeneric {
    Name(Loc<NameID>),
    Bool(bool),
    Int(BigInt),
    Str(String),
    Add(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    Sub(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    Mul(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    Div(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    Mod(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    IntBitsFor(Box<Loc<ConstGeneric>>),
    UintBitsFor(Box<Loc<ConstGeneric>>),
    Eq(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    NotEq(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    Lt(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    Gt(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    Le(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    Ge(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    LogicalNot(Box<Loc<ConstGeneric>>),
    LogicalAnd(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    LogicalOr(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    LogicalXor(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    LeftShift(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
    RightShift(Box<Loc<ConstGeneric>>, Box<Loc<ConstGeneric>>),
}

impl ConstGeneric {
    pub fn with_id(self, id: ExprID) -> ConstGenericWithId {
        ConstGenericWithId { id, inner: self }
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct ConstGenericWithId {
    pub id: ExprID,
    pub inner: ConstGeneric,
}

impl std::fmt::Display for ConstGeneric {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ConstGeneric::Name(n) => write!(f, "{n}"),
            ConstGeneric::Bool(val) => write!(f, "{val}"),
            ConstGeneric::Int(val) => write!(f, "{val}"),
            ConstGeneric::Str(val) => write!(f, "{val:?}"),
            ConstGeneric::Add(l, r) => write!(f, "({l} + {r})"),
            ConstGeneric::Sub(l, r) => write!(f, "({l} - {r})"),
            ConstGeneric::Mul(l, r) => write!(f, "({l} * {r})"),
            ConstGeneric::Div(l, r) => write!(f, "({l} / {r})"),
            ConstGeneric::Mod(l, r) => write!(f, "({l} % {r})"),
            ConstGeneric::Eq(l, r) => write!(f, "({l} == {r})"),
            ConstGeneric::NotEq(l, r) => write!(f, "({l} != {r})"),
            ConstGeneric::Lt(l, r) => write!(f, "({l} < {r})"),
            ConstGeneric::Gt(l, r) => write!(f, "({l} > {r})"),
            ConstGeneric::Le(l, r) => write!(f, "({l} <= {r})"),
            ConstGeneric::Ge(l, r) => write!(f, "({l} >= {r})"),
            ConstGeneric::LogicalNot(a) => write!(f, "(!{a})"),
            ConstGeneric::LogicalAnd(l, r) => write!(f, "({l} && {r})"),
            ConstGeneric::LogicalOr(l, r) => write!(f, "({l} || {r})"),
            ConstGeneric::LogicalXor(l, r) => write!(f, "({l} ^^ {r})"),
            ConstGeneric::IntBitsFor(a) => write!(f, "int::bits_for({a})"),
            ConstGeneric::UintBitsFor(a) => write!(f, "uint::bits_for({a})"),
            ConstGeneric::LeftShift(l, r) => write!(f, "({l} << {r})"),
            ConstGeneric::RightShift(l, r) => write!(f, "({l} >> {r})"),
        }
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize, Hash, Eq, Copy)]
pub enum WhereClauseKind {
    Eq,
    Neq,
    Lt,
    Leq,
    Gt,
    Geq,
}

impl std::fmt::Display for WhereClauseKind {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            WhereClauseKind::Eq => write!(f, "=="),
            WhereClauseKind::Neq => write!(f, "!="),
            WhereClauseKind::Lt => write!(f, "<"),
            WhereClauseKind::Leq => write!(f, "<="),
            WhereClauseKind::Gt => write!(f, ">"),
            WhereClauseKind::Geq => write!(f, ">="),
        }
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize, Hash, Eq)]
pub enum WhereClause {
    Int {
        target: Generic,
        kind: WhereClauseKind,
        constraint: Loc<ConstGeneric>,
        if_unsatisfied: Option<String>,
    },
    Type {
        target: Generic,
        traits: Vec<Loc<TraitSpec>>,
    },
}

impl std::fmt::Display for WhereClause {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        let str = match self {
            WhereClause::Int {
                target,
                kind,
                constraint,
                if_unsatisfied,
            } => {
                format!(
                    "{} {kind} {constraint} else {if_unsatisfied:?}",
                    target.pretty_print()
                )
            }
            WhereClause::Type { target, traits } => {
                format!(
                    "{}: {}",
                    target.pretty_print(),
                    traits.iter().map(|trait_spec| &trait_spec.name).join(" + ")
                )
            }
        };
        write!(f, "{}", str)
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize, Hash, Eq)]
pub enum UnitName {
    /// The name will be mangled down to contain the NameID in order to ensure
    /// uniqueness. Emitted by generic functions
    WithID(Loc<NameID>),
    /// The name will contain the full path to the name but the ID section of the
    /// nameID will not be included. Used by non-generic functions
    FullPath(Loc<NameID>),
    /// The name will not be mangled. In the output code it will appear as String
    /// but the compiler will still refer to it by the NameID
    Unmangled(String, Loc<NameID>),
}

impl UnitName {
    pub fn name_id(&self) -> &Loc<NameID> {
        match self {
            UnitName::WithID(name) => name,
            UnitName::FullPath(name) => name,
            UnitName::Unmangled(_, name) => name,
        }
    }
}

impl std::fmt::Display for UnitName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            UnitName::WithID(name) | UnitName::FullPath(name) | UnitName::Unmangled(_, name) => {
                write!(f, "{name}")
            }
        }
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct Input {
    pub wire: Option<Loc<()>>,
    pub name: Loc<NameID>,
    pub ty: Loc<TypeSpec>,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct Unit {
    pub name: UnitName,
    pub head: UnitHead,
    pub attributes: AttributeList,
    // This is needed here because the head does not have NameIDs
    pub inputs: Vec<Input>,
    pub body: Loc<Expression>,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct Parameter {
    /// If the #[no_mangle] attribute is present, this field is set
    /// with the Loc pointing to the attribute
    pub no_mangle: Option<Loc<()>>,
    pub wire: Option<Loc<()>>,
    pub name: Loc<Identifier>,
    pub ty: Loc<TypeSpec>,
    pub field_translator: Option<String>,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct ParameterList(pub Vec<Parameter>, pub Selfness);

impl ParameterList {
    pub fn argument_num(&self) -> usize {
        self.0.len()
    }

    /// Look up the type of an argument. Panics if no such argument exists
    pub fn arg_type(&self, name: &Identifier) -> &TypeSpec {
        if let Some(result) = self.try_get_arg_type(name) {
            result
        } else {
            panic!(
                "Tried to get type of an argument which is not part of the parameter list. {}",
                name
            )
        }
    }

    /// Look up the type of an argument, returning None if no such argument exists
    pub fn try_get_arg_type(&self, name: &Identifier) -> Option<&Loc<TypeSpec>> {
        for Parameter {
            name: arg,
            wire: _,
            ty,
            no_mangle: _,
            field_translator: _,
        } in &self.0
        {
            if &arg.inner == name {
                return Some(ty);
            }
        }
        None
    }

    pub fn arg_index(&self, target: &Identifier) -> Option<usize> {
        let indices = self
            .0
            .iter()
            .enumerate()
            .filter_map(
                |(
                    i,
                    Parameter {
                        name,
                        wire: _,
                        ty: _,
                        no_mangle: _,
                        field_translator: _,
                    },
                )| { if &name.inner == target { Some(i) } else { None } },
            )
            .collect::<Vec<_>>();

        if indices.len() > 1 {
            panic!("Duplicate arguments with the same name")
        } else {
            indices.first().cloned()
        }
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum FunctionKind {
    Fn,
    Struct,
    Enum,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum PipelineLatency {
    Dynamic(Loc<()>),
    Fixed {
        depth: Loc<TypeExpression>,
        /// An expression ID for which the type inferer will infer the depth of the instantiated
        /// pipeline, i.e. inst(<this>)
        tid: ExprID,
    },
}

impl PipelineLatency {
    pub fn loc(&self) -> Loc<()> {
        match self {
            PipelineLatency::Dynamic(dyn_loc) => *dyn_loc,
            PipelineLatency::Fixed { depth, .. } => depth.loc(),
        }
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum UnitKind {
    Function(FunctionKind),
    Entity,
    Pipeline(PipelineLatency),
}

impl UnitKind {
    pub fn name(&self) -> &'static str {
        match self {
            UnitKind::Function(FunctionKind::Fn) => "function",
            UnitKind::Function(FunctionKind::Struct) => "struct",
            UnitKind::Function(FunctionKind::Enum) => "enum variant",
            UnitKind::Entity => "entity",
            UnitKind::Pipeline { .. } => "pipeline",
        }
    }

    pub fn is_function_like(&self) -> bool {
        matches!(self, UnitKind::Function(_))
    }

    pub fn is_pipeline(&self) -> bool {
        matches!(self, UnitKind::Pipeline { .. })
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct UnitHead {
    pub name: Loc<Identifier>,
    pub inputs: Loc<ParameterList>,
    pub is_nonstatic_method: bool,
    /// (-> token, type)
    pub output_type: Option<Loc<TypeSpec>>,
    pub unit_type_params: Vec<Loc<TypeParam>>,
    pub hidden_type_params: Vec<Loc<TypeParam>>,
    pub scope_type_params: Vec<Loc<TypeParam>>,
    pub unit_kind: Loc<UnitKind>,
    pub where_clauses: Vec<Loc<WhereClause>>,
    pub unsafe_marker: Option<Loc<()>>,
    pub documentation: String,
    pub deprecation_note: Option<Option<Loc<String>>>,
}

impl UnitHead {
    pub fn output_type(&self) -> Loc<TypeSpec> {
        match &self.output_type {
            Some(t) => t.clone(),
            None => {
                // FIXME: We should point to the end of the argument list here
                TypeSpec::unit().at_loc(&self.name.loc())
            }
        }
    }
    pub fn get_type_params(&self) -> Vec<Loc<TypeParam>> {
        self.unit_type_params
            .iter()
            .chain(self.hidden_type_params.iter())
            .chain(self.scope_type_params.iter())
            .cloned()
            .collect_vec()
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum Item {
    Unit(Loc<Unit>),
    IntrinsicUnit(UnitName, Loc<UnitHead>),
    ExternUnit(UnitName, Loc<UnitHead>),
}

impl Item {
    pub fn assume_unit(&self) -> &Unit {
        match self {
            Item::Unit(u) => &u.inner,
            Item::IntrinsicUnit(_, _) => panic!("Expected unit, got intrinsic unit"),
            Item::ExternUnit(_, _) => panic!("Expected unit, got extern unit"),
        }
    }
}

/// Items which have associated code that can be executed. This is different from
/// type declarations which are items, but which do not have code on their own
#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum ExecutableItem {
    EnumInstance { base_enum: NameID, variant: usize },
    StructInstance,
    Unit(Loc<Unit>),
    IntrinsicUnit(UnitName, Loc<UnitHead>),
    ExternUnit(UnitName, Loc<UnitHead>),
}

pub type TypeList = BTreeMap<NameID, Loc<TypeDeclaration>>;

// Helper to implement std traits for `TraitName`
#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
enum StrippedTraitName<'t> {
    Named(&'t Loc<NameID>),
    Anonymous(&'t ImplID),
}

impl<'t> From<&'t TraitName> for StrippedTraitName<'t> {
    fn from(value: &'t TraitName) -> Self {
        match value {
            TraitName::Named(_, id) => StrippedTraitName::Named(id),
            TraitName::Anonymous(id) => StrippedTraitName::Anonymous(id),
        }
    }
}

#[derive(Serialize, Deserialize, Debug, Clone)]
pub enum TraitName {
    // The path stored in the named variant supports error reporting, making it
    // possible to use more concise names instead of absolute paths.
    // That field does not participate in comparison operations.
    Named(Option<Path>, Loc<NameID>),
    Anonymous(ImplID),
}

impl std::cmp::PartialEq for TraitName {
    fn eq(&self, other: &Self) -> bool {
        StrippedTraitName::from(self) == StrippedTraitName::from(other)
    }
}

impl std::cmp::Eq for TraitName {}

impl std::cmp::PartialOrd for TraitName {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        StrippedTraitName::from(self).partial_cmp(&StrippedTraitName::from(other))
    }
}

impl std::cmp::Ord for TraitName {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        StrippedTraitName::from(self).cmp(&StrippedTraitName::from(other))
    }
}

impl std::hash::Hash for TraitName {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        StrippedTraitName::from(self).hash(state)
    }
}

impl TraitName {
    pub fn is_anonymous(&self) -> bool {
        matches!(self, Self::Anonymous(_))
    }

    /// Returns the loc of the path of this trait, if it exists. None otherwise
    pub fn name_loc(&self) -> Option<Loc<NameID>> {
        match self {
            TraitName::Named(_, n) => Some(n.clone()),
            TraitName::Anonymous(_) => None,
        }
    }

    /// Returns the loc of the path of this trait, if it exists. None otherwise
    pub fn path_loc(&self) -> Option<Loc<Path>> {
        match self {
            TraitName::Named(r#override, name) => Some(
                r#override
                    .clone()
                    .unwrap_or_else(|| name.1.clone())
                    .at_loc(name),
            ),
            TraitName::Anonymous(_) => None,
        }
    }
}

impl std::fmt::Display for TraitName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            TraitName::Named(r#override, default) => {
                let path = r#override.as_ref().unwrap_or(&default.1);
                write!(f, "{path}")
            }
            TraitName::Anonymous(id) => write!(f, "Anonymous({})", id.0),
        }
    }
}

/// Attributes that are still present as attributes in the HIR. Not all AST
/// attributes are in this list, as some are consumed and inlined into the corresponding
/// ast node
#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub enum Attribute {
    VerilogAttrs {
        entries: Vec<(Loc<Identifier>, Option<Loc<String>>)>,
    },
    Optimize {
        passes: Vec<Loc<String>>,
    },
    Fsm {
        state: NameID,
    },
    Inline,
}
impl Attribute {
    pub fn name(&self) -> &str {
        match self {
            Attribute::VerilogAttrs { entries: _ } => "verilog_attrs",
            Attribute::Optimize { passes: _ } => "optimize",
            Attribute::Fsm { state: _ } => "fsm",
            Attribute::Inline => "inline",
        }
    }
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct AttributeList(pub Vec<Loc<Attribute>>);

impl AttributeList {
    pub fn empty() -> Self {
        Self(vec![])
    }
}

#[derive(PartialEq, Debug, Clone, Copy, Serialize, Deserialize, Eq, PartialOrd, Ord)]
pub enum Selfness {
    /// Pure self, e.g. `fn inner(self)`
    Value,
    /// CopyView self, e.g. `fn is_some(&self)`
    CopyView,
    /// No self, e.g. `fn default()`
    Static,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct TraitUnitImpl {
    pub name: NameID,
    pub fn_loc: Loc<()>,
    pub selfness: Selfness,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct ImplBlock {
    /// Mapping of identifiers to the NameID of the entity which is the implementation
    /// for the specified function
    pub fns: HashMap<Identifier, TraitUnitImpl>,
    pub type_params: Vec<Loc<TypeParam>>,
    pub target: Loc<TypeSpec>,
    pub id: ImplID,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct AssocType {
    pub name: Loc<Identifier>,
    pub name_id: Loc<NameID>,
    pub type_params: Vec<Loc<TypeParam>>,
}

#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct TraitDef {
    pub type_params: Option<Loc<Vec<Loc<TypeParam>>>>,
    pub subtraits: Vec<Loc<TraitSpec>>,
    pub assoc_types: HashMap<Identifier, AssocType>,
    pub fns: HashMap<Identifier, Loc<UnitHead>>,
    pub paren_sugar: bool,
    pub documentation: String,
}

#[derive(PartialEq, Hash, Eq, Debug, Clone, Serialize, Deserialize, PartialOrd, Ord)]
pub enum ImplTarget {
    Array,
    Inverted,
    CopyView,
    Tuple,
    Named(NameID),
}

impl ImplTarget {
    pub fn display(&self, args: &[TypeExpression]) -> String {
        match self {
            ImplTarget::Array => {
                format!(
                    "[{}; {}]",
                    args.first()
                        .map(|a| format!("{}", a))
                        .unwrap_or_else(|| "<(bug) Missing param 0>".to_string()),
                    args.get(1)
                        .map(|a| format!("{}", a))
                        .unwrap_or_else(|| "<(bug) Missing param 1>".to_string())
                )
            }
            ImplTarget::Inverted => {
                format!(
                    "inv {}",
                    args.first()
                        .map(|a| format!("{}", a))
                        .unwrap_or_else(|| "<(bug) Missing param 0>".to_string()),
                )
            }
            ImplTarget::CopyView => {
                format!(
                    "&{}",
                    args.first()
                        .map(|a| format!("{}", a))
                        .unwrap_or_else(|| "<(bug) Missing param 0>".to_string()),
                )
            }
            ImplTarget::Tuple => {
                format!("({})", args.iter().map(|arg| format!("{arg}")).join(","))
            }
            ImplTarget::Named(name) => {
                format!(
                    "{}{}",
                    name,
                    if args.is_empty() {
                        String::new()
                    } else {
                        format!("<{}>", args.iter().map(|arg| format!("{}", arg)).join(", "))
                    }
                )
            }
        }
    }
}

/// A list of all the items present in the whole AST, flattened to remove module
/// hierarchies.
///
/// That is, `mod a { mod b{ entity X {} } } will result in members containing `a::b::X`, but the
/// module hierarchy no longer has to be traversed.
///
/// The modules themselves however still exist in the `modules` set.
#[derive(PartialEq, Debug, Clone, Serialize, Deserialize)]
pub struct ItemList {
    pub executables: BTreeMap<NameID, ExecutableItem>,
    pub types: TypeList,
    /// All modules, including empty ones.
    pub modules: BTreeMap<NameID, Module>,
    // FIXME: Support entities and pipelines as trait members.
    /// All traits in the compilation unit. Traits consist of a list of functions
    /// by name. Anonymous impl blocks are also members here, but their name is never
    /// visible to the user.
    pub traits: HashMap<TraitName, TraitDef>,
    pub impls: ImplTab,
    pub hidden_constraints: Vec<Loc<Vec<Loc<TraitSpec>>>>,
}

impl Default for ItemList {
    fn default() -> Self {
        Self::new()
    }
}

impl ItemList {
    pub fn new() -> Self {
        Self {
            executables: BTreeMap::new(),
            types: TypeList::default(),
            modules: BTreeMap::new(),
            traits: HashMap::default(),
            impls: ImplTab::new(),
            hidden_constraints: vec![],
        }
    }

    pub fn add_executable(
        &mut self,
        name: Loc<NameID>,
        item: ExecutableItem,
    ) -> Result<(), Diagnostic> {
        if self.executables.get_key_value(&name).is_some() {
            Err(
                Diagnostic::error(&name, format!("Multiple definitions of thing {name}"))
                    .primary_label("New definition"),
            )
        } else {
            self.executables.insert(name.inner, item);
            Ok(())
        }
    }

    pub fn add_trait(
        &mut self,
        name: TraitName,
        type_params: Option<Loc<Vec<Loc<TypeParam>>>>,
        subtraits: Vec<Loc<TraitSpec>>,
        assoc_types: Vec<(Identifier, AssocType)>,
        members: Vec<(Identifier, Loc<UnitHead>)>,
        paren_sugar: bool,
        documentation: String,
    ) -> Result<(), Diagnostic> {
        if let Some((prev, _)) = self.traits.get_key_value(&name) {
            Err(
                // NOTE: unwrap here is safe *unless* we have got duplicate trait IDs which
                // means we have bigger problems
                Diagnostic::error(
                    name.name_loc().unwrap(),
                    format!("Multiple definitions of trait {name}"),
                )
                .primary_label("New definition")
                .secondary_label(prev.name_loc().unwrap(), "Previous definition"),
            )
        } else {
            self.traits.insert(
                name,
                TraitDef {
                    type_params,
                    subtraits,
                    assoc_types: assoc_types.into_iter().collect(),
                    fns: members.into_iter().collect(),
                    paren_sugar,
                    documentation,
                },
            );
            Ok(())
        }
    }

    pub fn get_trait(&self, name: &TraitName) -> Option<&TraitDef> {
        self.traits.get(name)
    }

    pub fn traits(&self) -> &HashMap<TraitName, TraitDef> {
        &self.traits
    }
}
