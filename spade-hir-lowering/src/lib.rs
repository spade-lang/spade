mod attributes;
mod const_generic;
pub mod error;
pub mod inline;
mod linear_check;
pub mod monomorphisation;
pub mod name_map;
pub mod passes;
mod pattern;
pub mod pipelines;
mod statement_list;
pub mod substitution;
mod usefulness;

use std::collections::BTreeMap;
use std::sync::RwLock;

use attributes::AttributeListExt;
use attributes::LocAttributeExt;
use const_generic::ConstGenericExt;
use error::format_witnesses;
use error::refutable_pattern_diagnostic;
use error::undefined_variable;
use hir::Attribute;
use hir::Parameter;
use hir::TypeSpec;
use hir::expression::CallKind;
use hir::expression::TriLiteral;
use itertools::Itertools;
use local_impl::local_impl;
use mir::passes::MirPass;
use num::BigInt;
use num::ToPrimitive;

use hir::param_util::{Argument, match_args_with_params};
use hir::symbol_table::{FrozenSymtab, PatternableKind};
use hir::{ItemList, Pattern, PatternArgument, UnitKind, UnitName};
use mir::MirInput;
use mir::ValueNameSource;
use mir::types::Type as MirType;
use mir::{ConstantValue, ValueName};
use monomorphisation::MonoItem;
use monomorphisation::MonoState;
use name_map::NameSource;
pub use name_map::NameSourceMap;
use num::{BigUint, One, Zero};
use pattern::DeconstructedPattern;
use pipelines::MaybePipelineContext;
use pipelines::lower_pipeline;
use spade_common::doc_links::GENERIC_PARAM_INTRO;
use spade_common::id_tracker::ExprIdTracker;
use spade_common::location_info::WithLocation;
use spade_common::name::{Identifier, Path, PathSegment};
use spade_common::num_ext::InfallibleToBigInt;
use spade_common::num_ext::InfallibleToBigUint;
use spade_diagnostics::codespan::Span;
use spade_diagnostics::diag_anyhow;
use spade_diagnostics::diagnostic::SuggestionParts;
use spade_diagnostics::{Diagnostic, diag_assert, diag_bail};
use spade_hir::Generic;
use spade_hir::Input;
use spade_hir::PipelineLatency;
use spade_hir::UnitHead;
use spade_hir::expression::Safety;
use spade_hir::pretty_print::PrettyPrint;
use spade_mir::MemoryPortKind;
use spade_typeinference::GenericListToken;
use spade_typeinference::HasType;
use spade_typeinference::equation::KnownTypeVar;
use spade_typeinference::traits::TraitImplList;
use spade_types::KnownType;
use spade_types::meta_types::MetaType;
use statement_list::StatementList;
use substitution::Substitution;
use substitution::Substitutions;
use usefulness::{PatStack, Usefulness, is_useful};

use crate::error::Result;
use spade_common::{location_info::Loc, name::NameID};
use spade_hir as hir;
use spade_hir::{
    ExprKind, Expression, Statement, Unit, expression::BinaryOperator, expression::UnaryOperator,
};
use spade_mir as mir;
use spade_typeinference::TypeState;
use spade_types::{ConcreteType, PrimitiveType};

pub trait LocExprExt {
    fn runtime_requirement_witness(&self, ctx: &mut Context) -> Option<Loc<Expression>>;
}

impl LocExprExt for Loc<hir::Expression> {
    /// Checks if the expression is evaluable at compile time, returning a Loc of
    /// a (sub)-expression which requires runtime, and None if it is comptime evaluable.
    ///
    /// If this method returns None, `.eval()` on the resulting list of mir statements is
    /// guaranteed to work
    fn runtime_requirement_witness(&self, ctx: &mut Context) -> Option<Loc<Expression>> {
        match &self.kind {
            ExprKind::Error => Some(self.clone()),
            ExprKind::Identifier(_) => Some(self.clone()),
            ExprKind::TypeLevelBool(_) => None,
            ExprKind::TypeLevelInteger(_) => None,
            ExprKind::IntLiteral(_, _) => None,
            ExprKind::BoolLiteral(_) => None,
            ExprKind::TriLiteral(_) => Some(self.clone()),
            ExprKind::TupleLiteral(inner) => inner
                .iter()
                .find_map(|e| e.runtime_requirement_witness(ctx)),
            ExprKind::ArrayLiteral(inner) => inner
                .iter()
                .find_map(|e| e.runtime_requirement_witness(ctx)),
            ExprKind::ArrayShorthandLiteral(inner, _) => inner.runtime_requirement_witness(ctx),
            ExprKind::Index(l, r) => l
                .runtime_requirement_witness(ctx)
                .or_else(|| r.runtime_requirement_witness(ctx)),
            ExprKind::RangeIndex { .. } => Some(self.clone()),
            ExprKind::TupleIndex(l, _) => l.runtime_requirement_witness(ctx),
            ExprKind::FieldAccess(l, _) => l.runtime_requirement_witness(ctx),
            ExprKind::TypeCast(l, _) => l.runtime_requirement_witness(ctx),
            ExprKind::InvCtor { .. } => Some(self.clone()),
            ExprKind::Call {
                kind: CallKind::Function,
                callee,
                args,
                ..
            } => match ctx.item_list.executables.get(callee) {
                Some(hir::ExecutableItem::EnumInstance { .. })
                | Some(hir::ExecutableItem::StructInstance) => args
                    .inner
                    .expressions()
                    .iter()
                    .find_map(|e| e.runtime_requirement_witness(ctx)),
                Some(_) => Some(self.clone()),
                None => {
                    unreachable!("Instantiating an item which is not known ({callee})")
                }
            },
            // NOTE: We probably shouldn't see this here since we'll have lowered
            // methods at this point, but this function doesn't throw
            ExprKind::MethodCall { .. }
            | ExprKind::Call { .. }
            | ExprKind::AssociatedCall { .. } => Some(self.clone()),
            ExprKind::BinaryOperator(l, operator, r) => {
                if let Some(witness) = l
                    .runtime_requirement_witness(ctx)
                    .or_else(|| r.runtime_requirement_witness(ctx))
                {
                    Some(witness)
                } else {
                    match &operator.inner {
                        BinaryOperator::Add => None,
                        BinaryOperator::Sub => None,
                        BinaryOperator::Mul
                        | BinaryOperator::Div
                        | BinaryOperator::Mod
                        | BinaryOperator::LeftShift
                        | BinaryOperator::RightShift => Some(self.clone()),
                    }
                }
            }
            ExprKind::UnaryOperator(op, operand) => {
                if let Some(witness) = operand.runtime_requirement_witness(ctx) {
                    Some(witness)
                } else {
                    match op.inner {
                        UnaryOperator::Sub => None,
                        UnaryOperator::Not
                        | UnaryOperator::BitwiseNot
                        | UnaryOperator::Dereference
                        | UnaryOperator::Reference => Some(self.clone()),
                    }
                }
            }
            ExprKind::Match(_, _) => Some(self.clone()),
            ExprKind::ConstTypeExpr(_) => None,
            ExprKind::Block(_) => Some(self.clone()),
            ExprKind::If { .. } => Some(self.clone()),
            ExprKind::TypeLevelIf { .. } => Some(self.clone()),
            ExprKind::TypeLevelMatch { .. } => Some(self.clone()),
            ExprKind::PipelineRef { .. } => Some(self.clone()),
            ExprKind::StageReady => Some(self.clone()),
            ExprKind::StageValid => Some(self.clone()),
            ExprKind::LambdaDef { .. } => Some(self.clone()),
            ExprKind::StaticUnreachable(_) => None,

            ExprKind::Incomplete(_, _) => None,

            ExprKind::Null => None,
        }
    }
}

pub trait Manglable {
    fn mangled(&self) -> String;
}
impl Manglable for NameID {
    fn mangled(&self) -> String {
        let str_name = self.1.to_strings().join("_");
        format!("{}_n{}", str_name, self.0)
    }
}

pub trait UnitNameExt {
    fn as_mir(&self) -> mir::UnitName;
}

impl UnitNameExt for UnitName {
    fn as_mir(&self) -> mir::UnitName {
        let kind = match self {
            UnitName::WithID(name) => mir::unit_name::UnitNameKind::Escaped {
                name: format!("{}[{}]", name.inner.1.to_strings().join("::"), name.inner.0),
                path: name.inner.1.to_strings(),
            },
            UnitName::FullPath(name) => mir::unit_name::UnitNameKind::Escaped {
                name: name.inner.1.to_strings().join("::"),
                path: name.inner.1.to_strings(),
            },
            UnitName::Unmangled(name, _) => mir::unit_name::UnitNameKind::Unescaped(name.clone()),
        };

        mir::UnitName {
            kind,
            source: match self {
                UnitName::WithID(name) => name.inner.clone(),
                UnitName::FullPath(name) => name.inner.clone(),
                UnitName::Unmangled(_, name) => name.inner.clone(),
            },
        }
    }
}

pub trait MirLowerable {
    fn to_mir_type(&self) -> mir::types::Type;
}

impl MirLowerable for ConcreteType {
    fn to_mir_type(&self) -> mir::types::Type {
        use ConcreteType as CType;
        use mir::types::Type;

        match self {
            CType::Error => {
                // Returning a 1 size int to avoid trouble with size checking
                Type::uint(1)
            }
            CType::Tuple(inner) => {
                Type::Tuple(inner.iter().map(MirLowerable::to_mir_type).collect())
            }
            CType::Array { inner, size } => Type::Array {
                inner: Box::new(inner.to_mir_type()),
                length: size.to_biguint().expect("Found negative array size"),
            },
            CType::Single {
                base: PrimitiveType::Bool | PrimitiveType::Clock | PrimitiveType::Tri,
                params: _,
            } => Type::Bool,
            CType::Single {
                base: PrimitiveType::Int,
                params,
            } => match params.as_slice() {
                [CType::Integer(val)] => {
                    Type::Int(val.to_biguint().expect("Found negative int size"))
                }
                t => unreachable!("{:?} is an invalid generic parameter for an integer", t),
            },
            CType::Single {
                base: PrimitiveType::Uint,
                params,
            } => match params.as_slice() {
                [CType::Integer(val)] => {
                    Type::UInt(val.to_biguint().expect("Found negative uint size"))
                }
                t => unreachable!("{:?} is an invalid generic parameter for an integer", t),
            },
            CType::Single {
                base: PrimitiveType::InOut,
                params,
            } => match params.as_slice() {
                [inner] => Type::InOut(Box::new(inner.to_mir_type())),
                t => unreachable!("{:?} is an invalid generic parameter for inout", t),
            },
            CType::Integer(_) => {
                unreachable!("Found an integer at the base level of a type")
            }
            CType::Bool(_) => {
                unreachable!("Found a bool at the base level of a type")
            }
            CType::String(_) => {
                unreachable!("Found a string at the base level of a type")
            }
            CType::Enum { options } => {
                let inner = options
                    .iter()
                    .map(|o| o.1.iter().map(|t| t.1.to_mir_type()).collect())
                    .collect();
                Type::Enum(inner)
            }
            CType::Struct {
                name: _,
                members,
                field_translators: _,
            } => {
                let members = members
                    .iter()
                    .map(|(n, t)| (n.as_str().to_owned(), t.to_mir_type()))
                    .collect();
                Type::Struct(members)
            }
            CType::Backward(inner) => Type::Backward(Box::new(inner.to_mir_type())),
            CType::CopyView(inner) => Type::CopyView(Box::new(inner.to_mir_type())),
        }
    }
}

pub trait NameIDExt {
    /// Return the corresponding MIR value name for this NameID
    fn value_name(&self) -> mir::ValueName;

    fn value_name_with_alternate_source(&self, source: ValueNameSource) -> mir::ValueName;
}

impl NameIDExt for NameID {
    fn value_name(&self) -> mir::ValueName {
        self.value_name_with_alternate_source(ValueNameSource::Name(self.clone()))
    }

    fn value_name_with_alternate_source(&self, source: ValueNameSource) -> mir::ValueName {
        let mangled = format!("{}", self.1.tail());
        mir::ValueName::Named(self.0, mangled, source)
    }
}

struct PatternCondition {
    pub statements: Vec<Loc<mir::Statement>>,
    pub result_name: Loc<ValueName>,
}

/// Returns a name which is `true` if all of `ops` are true, along with helper
/// statements required for that computation. If `ops` is empt, a single `true` constant
/// is returned
pub fn all_conditions(
    loc: Loc<()>,
    ops: Vec<Loc<ValueName>>,
    ctx: &mut Context,
) -> (Vec<Loc<mir::Statement>>, Loc<ValueName>) {
    if ops.is_empty() {
        let id = ctx.idtracker.next();
        (
            vec![
                mir::Statement::Constant(
                    ValueName::Expr(id).at_loc(&loc),
                    MirType::Bool,
                    ConstantValue::Bool(true),
                )
                .near_loc(&loc),
            ],
            ValueName::Expr(id).near_loc(&loc),
        )
    } else if ops.len() == 1 {
        (vec![], ops[0].clone())
    } else {
        let mut result_name = ops[0].clone();
        let mut statements = vec![];
        for op in &ops[1..] {
            let new_name = ValueName::Expr(ctx.idtracker.next()).at_loc(&loc);
            statements.push(
                mir::Statement::Binding(mir::Binding {
                    name: new_name.clone(),
                    operator: mir::Operator::LogicalAnd,
                    operands: vec![result_name, op.clone()],
                    ty: MirType::Bool,
                    loc: None,
                })
                .near_loc(&loc),
            );
            result_name = new_name;
        }
        (statements, result_name)
    }
}

#[local_impl]
impl PatternLocal for Loc<Pattern> {
    /// Does the same thing as lower but does not create an alias binding for
    /// self_name. Used if this is handled elsewhere
    fn lower_no_initial_binding(
        &self,
        self_name: Loc<ValueName>,
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = StatementList::new();

        if let ConcreteType::Error =
            &ctx.types
                .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
        {
            result.push_primary(spade_mir::Statement::Error.at_loc(self), self);

            return Ok(result);
        }

        match &self.kind {
            hir::PatternKind::Integer(_) => {}
            hir::PatternKind::Bool(_) => {}
            hir::PatternKind::Bound { inner, .. } => {
                if let Some(pat) = inner {
                    let ty = ctx
                        .types
                        .concrete_type_of(pat, ctx.symtab.symtab(), &ctx.item_list.types)?
                        .to_mir_type();

                    result.push_primary(
                        mir::Statement::Binding(mir::Binding {
                            name: pat.value_name(),
                            operator: mir::Operator::Alias,
                            operands: vec![self_name.clone()],
                            ty,
                            loc: Some(self.loc()),
                        })
                        .at_loc(self),
                        pat.as_ref(),
                    );

                    result.append(pat.lower_no_initial_binding(pat.value_name(), ctx)?)
                }
            }
            hir::PatternKind::Tuple(inner) => {
                for (i, p) in inner.iter().enumerate() {
                    let ty = ctx
                        .types
                        .concrete_type_of(p, ctx.symtab.symtab(), &ctx.item_list.types)?
                        .to_mir_type();

                    result.push_primary(
                        mir::Statement::Binding(mir::Binding {
                            name: p.value_name(),
                            operator: mir::Operator::IndexTuple(i as u64),
                            operands: vec![self_name.clone()],
                            ty,
                            loc: Some(self.loc()),
                        })
                        .at_loc(self),
                        p,
                    );

                    result.append(p.lower_no_initial_binding(p.value_name(), ctx)?)
                }
            }
            hir::PatternKind::Array(inner) => {
                let index_ty = MirType::Int((inner.len().ilog2() as u128 + 1).to_biguint());
                for (i, p) in inner.iter().enumerate() {
                    let idx_id = ctx.idtracker.next();
                    result.push_secondary(
                        mir::Statement::Constant(
                            ValueName::Expr(idx_id).at_loc(self),
                            index_ty.clone(),
                            mir::ConstantValue::Int(i.to_bigint()),
                        )
                        .at_loc(self),
                        p,
                        "destructured array index",
                    );
                    result.push_primary(
                        mir::Statement::Binding(mir::Binding {
                            name: p.value_name(),
                            operator: mir::Operator::IndexArray,
                            operands: vec![self_name.clone(), ValueName::Expr(idx_id).at_loc(self)],
                            ty: ctx
                                .types
                                .concrete_type_of(p, ctx.symtab.symtab(), &ctx.item_list.types)?
                                .to_mir_type(),
                            loc: Some(self.loc()),
                        })
                        .at_loc(self),
                        p,
                    );

                    result.append(p.lower_no_initial_binding(p.value_name(), ctx)?)
                }
            }
            hir::PatternKind::Type(path, args) => {
                let patternable = ctx.symtab.symtab().patternable_type_by_id(path);

                let ty = ctx
                    .types
                    .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
                    .to_mir_type();

                match patternable.kind {
                    PatternableKind::Struct => {
                        let s = ctx.symtab.symtab().struct_by_id(path);

                        for PatternArgument {
                            target,
                            value,
                            kind: _,
                        } in args
                        {
                            let i = s.params.arg_index(target).unwrap();

                            result.push_primary(
                                mir::Statement::Binding(mir::Binding {
                                    name: value.value_name(),
                                    operator: mir::Operator::IndexTuple(i as u64),
                                    operands: vec![self_name.clone()],
                                    ty: ctx
                                        .types
                                        .concrete_type_of(
                                            value,
                                            ctx.symtab.symtab(),
                                            &ctx.item_list.types,
                                        )?
                                        .to_mir_type(),
                                    loc: Some(self.loc()),
                                })
                                .at_loc(self),
                                value,
                            );

                            result.append(value.lower_no_initial_binding(value.value_name(), ctx)?);
                        }
                    }
                    PatternableKind::Enum => {
                        let enum_variant = ctx.symtab.symtab().enum_variant_by_id(path);

                        for (i, p) in args.iter().enumerate() {
                            result.push_primary(
                                mir::Statement::Binding(mir::Binding {
                                    name: p.value.value_name(),
                                    operator: mir::Operator::EnumMember {
                                        variant: enum_variant.option,
                                        member_index: i,
                                    },
                                    operands: vec![self_name.clone()],
                                    ty: ctx
                                        .types
                                        .concrete_type_of(
                                            &p.value,
                                            ctx.symtab.symtab(),
                                            &ctx.item_list.types,
                                        )?
                                        .to_mir_type(),
                                    loc: Some(self.loc()),
                                })
                                .at_loc(self),
                                &p.value,
                            );

                            result.append(
                                p.value
                                    .lower_no_initial_binding(p.value.value_name(), ctx)?,
                            )
                        }

                        result.push_secondary(
                            mir::Statement::Seal {
                                name: self_name,
                                ty,
                                variant: enum_variant.option,
                            }
                            .at_loc(self),
                            self,
                            "Seal local alias' backward wires",
                        );
                    }
                }
            }
        }

        Ok(result)
    }

    /// Lower a pattern to its individual parts. Requires the `Pattern::id` to be
    /// present in the code before this
    /// self_name is the name of the operand which this pattern matches
    #[tracing::instrument(name = "Pattern::lower", level = "trace", skip(self, self_ty, ctx))]
    fn lower(
        &self,
        self_name: Loc<ValueName>,
        self_ty: MirType,
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = StatementList::new();

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.value_name(),
                operator: mir::Operator::Alias,
                operands: vec![self_name.clone()],
                ty: self_ty.clone(),
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        result.append(self.lower_no_initial_binding(self_name, ctx)?);

        Ok(result)
    }

    /// Returns MIR code for a condition that must hold for `expr` to satisfy
    /// this pattern.
    #[tracing::instrument(level = "trace", skip(self, ctx))]
    fn condition(
        &self,
        value_name: &Loc<ValueName>,
        if_cond_name: Option<Loc<ValueName>>,
        ctx: &mut Context,
    ) -> Result<PatternCondition> {
        let output_id = ctx.idtracker.next();
        let result_name = ValueName::Expr(output_id);
        match (&self.kind, if_cond_name) {
            (hir::PatternKind::Integer(val), c) => {
                let self_type =
                    ctx.types
                        .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?;
                let const_id = ctx.idtracker.next();
                let statements = match c {
                    Some(c) => {
                        let intermediate_name =
                            ValueName::Expr(ctx.idtracker.next()).near_loc(self);
                        vec![
                            mir::Statement::Constant(
                                ValueName::Expr(const_id).at_loc(self),
                                self_type.to_mir_type(),
                                ConstantValue::Int(val.clone()),
                            ),
                            mir::Statement::Binding(mir::Binding {
                                name: intermediate_name.clone(),
                                ty: MirType::Bool,
                                operator: mir::Operator::Eq,
                                operands: vec![
                                    value_name.clone(),
                                    ValueName::Expr(const_id).near_loc(self),
                                ],
                                loc: None,
                            }),
                            mir::Statement::Binding(mir::Binding {
                                name: result_name.clone().at_loc(self),
                                ty: MirType::Bool,
                                operator: mir::Operator::LogicalAnd,
                                operands: vec![intermediate_name, c],
                                loc: None,
                            }),
                        ]
                    }
                    None => vec![
                        mir::Statement::Constant(
                            ValueName::Expr(const_id).near_loc(self),
                            self_type.to_mir_type(),
                            ConstantValue::Int(val.clone()),
                        ),
                        mir::Statement::Binding(mir::Binding {
                            name: result_name.clone().near_loc(self),
                            ty: MirType::Bool,
                            operator: mir::Operator::Eq,
                            operands: vec![
                                value_name.clone(),
                                ValueName::Expr(const_id).near_loc(self),
                            ],
                            loc: None,
                        }),
                    ],
                };

                Ok(PatternCondition {
                    statements: statements
                        .into_iter()
                        .map(|stmt| stmt.at_loc(self))
                        .collect(),
                    result_name: result_name.near_loc(self),
                })
            }
            (hir::PatternKind::Bool(true), Some(c)) => Ok(PatternCondition {
                statements: vec![
                    mir::Statement::Binding(mir::Binding {
                        name: result_name.clone().near_loc(self),
                        ty: MirType::Bool,
                        operator: mir::Operator::LogicalAnd,
                        operands: vec![value_name.clone(), c],
                        loc: None,
                    })
                    .near_loc(self),
                ],
                result_name: result_name.near_loc(self),
            }),
            (hir::PatternKind::Bool(true), None) => Ok(PatternCondition {
                statements: vec![],
                result_name: value_name.clone(),
            }),
            (hir::PatternKind::Bool(false), Some(c)) => {
                let negated_value_name = ValueName::Expr(ctx.idtracker.next());

                Ok(PatternCondition {
                    statements: vec![
                        mir::Statement::Binding(mir::Binding {
                            name: negated_value_name.clone().near_loc(self),
                            ty: MirType::Bool,
                            operator: mir::Operator::LogicalNot,
                            operands: vec![value_name.clone()],
                            loc: None,
                        })
                        .near_loc(self),
                        mir::Statement::Binding(mir::Binding {
                            name: result_name.clone().near_loc(self),
                            ty: MirType::Bool,
                            operator: mir::Operator::LogicalAnd,
                            operands: vec![negated_value_name.near_loc(self), c],
                            loc: None,
                        })
                        .near_loc(self),
                    ],
                    result_name: result_name.near_loc(self),
                })
            }
            (hir::PatternKind::Bool(false), None) => Ok(PatternCondition {
                statements: vec![
                    mir::Statement::Binding(mir::Binding {
                        name: result_name.clone().near_loc(self),
                        ty: MirType::Bool,
                        operator: mir::Operator::LogicalNot,
                        operands: vec![value_name.clone()],
                        loc: None,
                    })
                    .near_loc(self),
                ],
                result_name: result_name.near_loc(self),
            }),
            (
                hir::PatternKind::Bound {
                    inner: Some(pat), ..
                },
                c,
            ) => {
                let mut pat_cond = pat.condition(&pat.value_name(), c, ctx)?;

                pat_cond.statements.push(
                    mir::Statement::Binding(mir::Binding {
                        name: result_name.clone().near_loc(self),
                        ty: MirType::Bool,
                        operator: mir::Operator::Alias,
                        operands: vec![pat_cond.result_name.clone()],
                        loc: None,
                    })
                    .near_loc(self),
                );

                Ok(pat_cond)
            }
            (hir::PatternKind::Bound { inner: None, .. }, Some(c)) => Ok(PatternCondition {
                statements: vec![
                    mir::Statement::Binding(mir::Binding {
                        name: result_name.clone().near_loc(self),
                        ty: MirType::Bool,
                        operator: mir::Operator::Alias,
                        operands: vec![c],
                        loc: None,
                    })
                    .near_loc(self),
                ],
                result_name: result_name.near_loc(self),
            }),
            (hir::PatternKind::Bound { inner: None, .. }, None) => Ok(PatternCondition {
                statements: vec![
                    mir::Statement::Constant(
                        ValueName::Expr(output_id).near_loc(self),
                        MirType::Bool,
                        mir::ConstantValue::Bool(true),
                    )
                    .near_loc(self),
                ],
                result_name: result_name.near_loc(self),
            }),
            (hir::PatternKind::Tuple(branches), c) | (hir::PatternKind::Array(branches), c) => {
                let subpatterns = branches
                    .iter()
                    .map(|pat| pat.condition(&pat.value_name(), None, ctx))
                    .collect::<Result<Vec<_>>>()?;

                let conditions = subpatterns
                    .iter()
                    .map(|sub| sub.result_name.clone())
                    .chain(c)
                    .collect::<Vec<_>>();

                let mut statements = subpatterns
                    .into_iter()
                    .flat_map(|sub| sub.statements.into_iter())
                    .collect::<Vec<_>>();

                let (mut new_statements, result_name) = all_conditions(self.loc(), conditions, ctx);
                statements.append(&mut new_statements);

                Ok(PatternCondition {
                    statements,
                    result_name,
                })
            }
            (hir::PatternKind::Type(path, args), c) => {
                let patternable = ctx.symtab.symtab().patternable_type_by_id(path);

                let self_condition_id = ctx.idtracker.next();
                let self_condition_name = ValueName::Expr(self_condition_id);
                let self_condition = match patternable.kind {
                    PatternableKind::Enum => {
                        let enum_variant = ctx.symtab.symtab().enum_variant_by_id(path);

                        mir::Statement::Binding(mir::Binding {
                            name: self_condition_name.clone().near_loc(self),
                            operator: mir::Operator::IsEnumVariant {
                                variant: enum_variant.option,
                            },
                            operands: vec![value_name.clone()],
                            ty: MirType::Bool,
                            loc: None,
                        })
                    }
                    PatternableKind::Struct => mir::Statement::Constant(
                        ValueName::Expr(self_condition_id).near_loc(self),
                        MirType::Bool,
                        ConstantValue::Bool(true),
                    ),
                };

                // let enum_variant = ctx.symtab.symtab().enum_variant_by_id(path);

                let mut conditions = vec![self_condition_name.near_loc(self)];
                let mut cond_statements = vec![];
                cond_statements.push(self_condition.near_loc(self));
                for p in args.iter() {
                    // NOTE: We know that `lower` will generate a binding for this
                    // argument with the specified value_name, so we can just use that
                    let value_name = p.value.value_name();

                    let mut cond = p.value.condition(&value_name, None, ctx)?;
                    conditions.push(cond.result_name.clone());
                    cond_statements.append(&mut cond.statements);
                }

                if let Some(if_cond_name) = c {
                    conditions.push(if_cond_name);
                }

                let (mut extra_statements, result_name) =
                    all_conditions(self.loc(), conditions, ctx);
                cond_statements.append(&mut extra_statements);

                Ok(PatternCondition {
                    statements: cond_statements,
                    result_name,
                })
            }
        }
    }

    /// Get the name which the whole pattern should be bound. In practice,
    /// this will be the pattern ID unless the pattern is just a name, in
    /// which case it will be a name
    ///
    /// This is done to avoid creating too many unnecessary ExprID variables
    /// in the output code to make it more readable
    fn value_name(&self) -> Loc<ValueName> {
        match &self.kind {
            hir::PatternKind::Bound {
                name,
                inner: _,
                pre_declared: _,
                wire: _,
            } => name.value_name().at_loc(self),
            hir::PatternKind::Integer(_)
            | hir::PatternKind::Bool(_)
            | hir::PatternKind::Tuple(_)
            | hir::PatternKind::Type(_, _)
            | hir::PatternKind::Array(_) => ValueName::Expr(self.id).at_loc(self),
        }
    }

    /// Return true if this pattern is just an alias for another name. If this is not
    /// the case, an alias from its true name to `value_name` must be generated
    fn is_alias(&self) -> bool {
        match self.kind {
            hir::PatternKind::Bound { .. } => true,
            hir::PatternKind::Integer(_) => false,
            hir::PatternKind::Bool(_) => false,
            hir::PatternKind::Tuple(_) => false,
            hir::PatternKind::Type(_, _) => false,
            hir::PatternKind::Array(_) => false,
        }
    }

    fn is_trivially_irrefutable(&self) -> bool {
        match &self.kind {
            spade_hir::PatternKind::Integer(_) => false,
            spade_hir::PatternKind::Bool(_) => false,
            spade_hir::PatternKind::Bound { inner, .. } => inner
                .as_ref()
                .map(|pat| pat.is_trivially_irrefutable())
                .unwrap_or(true),
            spade_hir::PatternKind::Tuple(inner) | spade_hir::PatternKind::Array(inner) => {
                inner.iter().all(Self::is_trivially_irrefutable)
            }
            spade_hir::PatternKind::Type(_, inner) => {
                inner.iter().all(|arg| arg.value.is_trivially_irrefutable())
            }
        }
    }

    /// Returns an error if the pattern is refutable, i.e. it does not match all possible
    /// values it binds to
    #[tracing::instrument(level = "trace", skip(self, ctx))]
    fn is_refutable(&self, ctx: &Context) -> Usefulness {
        let operand_ty = ctx.types.concrete_type_of_infallible(
            self.id,
            ctx.symtab.symtab(),
            &ctx.item_list.types,
        );

        let pat_stacks = vec![PatStack::new(vec![DeconstructedPattern::from_hir(
            self, ctx,
        )])];

        // The patterns which make a wildcard useful are the ones that are missing
        // from the match statement
        is_useful(
            &PatStack::new(vec![DeconstructedPattern::wildcard(&operand_ty)]),
            &usefulness::Matrix::new(&pat_stacks),
        )
    }

    fn check_irrefutable(&self, binding_kind: &str, ctx: &Context) -> Result<()> {
        if self.is_trivially_irrefutable() {
            return Ok(());
        }

        let refutability = self.is_refutable(ctx);
        if refutability.is_useful() {
            Err(refutable_pattern_diagnostic(
                self.loc(),
                &refutability,
                binding_kind,
            ))
        } else {
            Ok(())
        }
    }
}

#[local_impl]
impl StatementLocal for Loc<Statement> {
    #[tracing::instrument(name = "Statement::lower", level = "trace", skip(self, ctx))]
    fn lower(&self, ctx: &mut Context) -> Result<StatementList> {
        let mut result = StatementList::new();
        match &self.inner {
            Statement::Error => result.push_anonymous(mir::Statement::Error.at_loc(self)),
            Statement::Binding(hir::Binding {
                pattern,
                ty: _,
                value,
            }) => {
                result.append(value.lower(ctx)?);

                pattern.check_irrefutable("let", ctx)?;

                let concrete_ty = ctx.types.concrete_type_of(
                    pattern,
                    ctx.symtab.symtab(),
                    &ctx.item_list.types,
                )?;

                let mir_ty = concrete_ty.to_mir_type();

                result.append(pattern.lower(value.variable(ctx)?, mir_ty, ctx)?);
            }
            Statement::Expression(expr) => {
                result.append(expr.lower(ctx)?);

                let concrete_ty =
                    ctx.types
                        .concrete_type_of(expr, ctx.symtab.symtab(), &ctx.item_list.types)?;

                let mir_ty = concrete_ty.to_mir_type();

                let Some(ty) = expr.try_get_type(ctx.types) else {
                    diag_bail!(
                        expr,
                        "Did not find non-concrete type type that was concreteized"
                    );
                };

                if concrete_ty != ConcreteType::Error && mir_ty.must_use() {
                    return Err(Diagnostic::error(
                        expr,
                        format!(
                            "Values of type {} must be used",
                            ty.resolve(ctx.types).display(ctx.types)
                        ),
                    )
                    .primary_label("This must be used")
                    .span_suggest_insert_before(
                        "consider discarding value explicitly",
                        expr,
                        "let _ = ",
                    ));
                }
            }
            Statement::Memory(memory) => {
                let hir::Memory {
                    ty,
                    array_typespec_id,
                    keyword: _,
                    initial,
                    ports,
                } = &memory;

                let initial = if let Some(init) = initial {
                    if let Some(witness) = init.runtime_requirement_witness(ctx) {
                        return Err(Diagnostic::error(
                            init,
                            "Memory initial values must be known at compile time",
                        )
                        .primary_label("Value not known at compile time")
                        .secondary_label(
                            witness,
                            "This subexpression cannot be computed at compile time",
                        ));
                    };

                    match &init.kind {
                        ExprKind::ArrayLiteral(elems) => {
                            let values = elems
                                .iter()
                                .map(|e| Ok(e.lower(ctx)?.to_vec_no_source_map()))
                                .collect::<Result<Vec<_>>>()?;

                            Some(values)
                        }
                        ExprKind::ArrayShorthandLiteral(elem, amount) => {
                            let value = elem.lower(ctx)?.to_vec_no_source_map();

                            let amount = amount.resolve_int(ctx)?.to_usize().ok_or_else(|| {
                                Diagnostic::error(
                                    amount,
                                    format!(
                                        "Array using shorthand initialization cannot contain more than usize::max ({}) elements",
                                        usize::MAX
                                    ),
                                )
                            })?;

                            Some(vec![value; amount])
                        }
                        _ => diag_bail!(init, "Memory initial value was not array"),
                    }
                } else {
                    None
                };

                let ro_name = ctx
                    .symtab
                    .symtab()
                    .lang_item(hir::symbol_table::LangItem::RoType);

                let wo_name = ctx
                    .symtab
                    .symtab()
                    .lang_item(hir::symbol_table::LangItem::WoType);

                let main_statement = mir::Statement::Memory {
                        storage: ValueName::Expr(*array_typespec_id).at_loc(self),
                        ty: ctx
                            .types
                            .concrete_type_of(
                                array_typespec_id
                                    .at_loc(&ty.as_ref().map(Loc::loc).unwrap_or(self.loc())),
                                ctx.symtab.symtab(),
                                &ctx.item_list.types,
                            )?
                            .to_mir_type(),
                        initial,
                        ports: ports
                            .0
                            .iter()
                            .map(|port| {
                                let clock = if let Some(clock) = &port.clock {
                                    result.append(clock.lower(ctx)?);
                                    Some(clock.variable(ctx)?)
                                } else {
                                    None
                                };

                                let name = port.name.value_name().at_loc(&port.name);

                                let Some(KnownTypeVar(_, _, params)) = port
                                    .name
                                    .get_type(ctx.types)
                                    .resolve(ctx.types)
                                    .into_known(ctx.types)
                                else {
                                    return Err(Diagnostic::bug(
                                        port.ty.loc(),
                                        "Memory port type must be known at this point",
                                    ));
                                };

                                let extract_latency_param = |idx: usize, kind: &'static str| match &params[idx].1 {
                                    KnownType::Integer(i) => {
                                        if i <= &BigInt::ONE {
                                            Ok(i.to_biguint().unwrap())
                                        } else {
                                            // FIXME: codegen does not support memory latencies greater than one
                                            Err(Diagnostic::error(
                                                &port.ty,
                                                "Memory latencies greater than one are not supported"
                                            )
                                            .primary_label(format!("{kind} latency is set to {i}")))
                                        }
                                    }
                                    _ => Err(Diagnostic::bug(
                                        &port.ty,
                                        "Expected #uint type param but found something else",
                                    )),
                                };

                                // Shortcuts to extract latency parameters from the params list
                                let r = |idx: usize| extract_latency_param(idx, "Read");
                                let w = |idx: usize| extract_latency_param(idx, "Write");

                                let concrete_ty = ctx.types.concrete_type_of(
                                    &port.name,
                                    ctx.symtab.symtab(),
                                    &ctx.item_list.types,
                                )?;

                                let ty_name = concrete_ty.assume_struct().0;
                                let mir_ty = concrete_ty.to_mir_type();

                                let kind = match () {
                                    _ if ty_name == ro_name => MemoryPortKind::Ro(r(2)?),
                                    _ if ty_name == wo_name => MemoryPortKind::Wo(w(2)?),
                                    _ => {
                                        return Err(Diagnostic::bug(
                                            &port.ty,
                                            "Unexpected memory port type",
                                        ));
                                    }
                                };

                                // Error on latency/clock mismatches
                                let latency = match &kind {
                                    MemoryPortKind::Ro(l) => l,
                                    MemoryPortKind::Wo(l) => l,
                                };
                                match (latency.is_zero(), &clock) {
                                    (true, None) => {},
                                    (false, Some(_)) => {},

                                    (true, Some(clk)) => {
                                        return Err(Diagnostic::error(clk, "Unexpected clock for zero latency memory port")
                                            .primary_label("Unexpected clock")
                                            .secondary_label(&port.ty, "Since this has 0 latency, it does not use a clock")
                                            .span_suggest_remove("Consider removing the clock parameter", clk))
                                    },
                                    (false, None) => {
                                        return Err(Diagnostic::error(&port.name, "Expected a clock for memory port")
                                            .primary_label("Expected a clock for this port")
                                            .secondary_label(&port.ty, "Since this has non-zero latency, it requires a clock")
                                        .span_suggest_insert_after("Consider specifying a clock", &port.name, "(/* clk */)"))
                                    },
                                }

                                Ok(mir::MemoryPort{ clock, name, ty: mir_ty, kind })
                            })
                            .collect::<Result<Vec<_>>>()?,
                    }
                    .at_loc(self);

                result.push_anonymous(main_statement)
            }
            Statement::Register(register) => {
                let hir::Register {
                    keyword,
                    clock,
                    reset,
                    initial,
                    pattern,
                    value,
                    value_type: _,
                    attributes,
                } = &register;
                let clock = if let Some(clock) = clock {
                    result.append(clock.lower(ctx)?);
                    clock.variable(ctx)?
                } else {
                    match ctx.unit_kind.inner {
                        UnitKind::Function(_) => {
                            return Err(Diagnostic::bug(self, "Register found inside function"));
                        }
                        UnitKind::Entity => {
                            return Err(Diagnostic::error(
                                self,
                                "Register with implicit clock inside entity",
                            )
                            .primary_label("This `reg` has no clock")
                            .note("Only pipelines may have registers with implicit clock signals")
                            .span_suggest_insert_after(
                                "Consider adding an explicit clock to the register",
                                keyword,
                                "(/* clk */)",
                            ));
                        }
                        UnitKind::Pipeline { .. } => {
                            ctx.pipeline_context.get(self)?.clock_signal.clone()
                        }
                    }
                };

                if let Some((trig, value)) = &reset {
                    result.append(trig.lower(ctx)?);
                    result.append(value.lower(ctx)?);
                }

                if let Some(initial) = initial {
                    result.append(initial.lower(ctx)?);
                }

                result.append(value.lower(ctx)?);

                pattern.check_irrefutable("reg", ctx)?;

                let mut traced = None;
                attributes.lower(&mut |attr| match &attr.inner {
                    Attribute::Fsm { state } => {
                        traced = Some(state.value_name());
                        Ok(())
                    }
                    Attribute::Inline => Err(attr.report_unused("register")),
                    Attribute::VerilogAttrs { .. } | Attribute::Optimize { .. } => {
                        Err(attr.report_unused("register"))
                    }
                })?;

                let initial = if let Some(init) = initial {
                    if let Some(witness) = init.runtime_requirement_witness(ctx) {
                        return Err(Diagnostic::error(
                            init,
                            "Register initial values must be known at compile time",
                        )
                        .primary_label("Value not known at compile time")
                        .secondary_label(
                            witness,
                            "This subexpression cannot be computed at compile time",
                        ));
                    };

                    Some(init.lower(ctx)?.to_vec_no_source_map())
                } else {
                    None
                };

                result.push_primary(
                    mir::Statement::Register(mir::Register {
                        name: pattern.value_name(),
                        ty: ctx
                            .types
                            .concrete_type_of(pattern, ctx.symtab.symtab(), &ctx.item_list.types)?
                            .to_mir_type(),
                        clock,
                        reset: reset
                            .as_ref()
                            .map::<Result<_>, _>(|(value, trig)| {
                                Ok((value.variable(ctx)?, trig.variable(ctx)?))
                            })
                            .transpose()?,
                        initial,
                        value: value.variable(ctx)?,
                        loc: Some(pattern.loc()),
                    })
                    .at_loc(self),
                    pattern,
                );

                result.append(pattern.lower_no_initial_binding(pattern.value_name(), ctx)?);
            }
            Statement::Declaration(_) => {}
            Statement::PipelineRegMarker(_cond) => {
                // NOTE: Cond is handled by pipeline lowering
                ctx.subs.current_stage += 1;
            }
            Statement::Label(_) => {}
            Statement::Assert(expr) => {
                result.append(expr.lower(ctx)?);
                result.push_anonymous(mir::Statement::Assert(expr.variable(ctx)?).at_loc(self))
            }
        }
        Ok(result)
    }
}

pub fn expr_to_mir(expr: Loc<Expression>, ctx: &mut Context) -> Result<StatementList> {
    expr.lower(ctx)
}

#[local_impl]
impl ExprLocal for Loc<Expression> {
    /// If the verilog code for this expression is just an alias for another variable
    /// that is returned here. This allows us to skip generating wires that we don't
    /// really need
    fn alias(&self, ctx: &Context) -> Result<Option<Loc<mir::ValueName>>> {
        let subs = &ctx.subs;
        match &self.kind {
            ExprKind::Error => Ok(None),
            ExprKind::Identifier(ident) => match subs.lookup(ident) {
                Substitution::Undefined => Err(undefined_variable(&ident.clone().at_loc(self))),
                Substitution::Waiting {
                    stages_left,
                    original_stage,
                    available_at,
                    definition: ref name,
                } => {
                    let plural = if stages_left == 1 { "" } else { "s" };

                    Err(
                        Diagnostic::error(self, format!("Use of {name} before it is ready"))
                            .primary_label(format!(
                                "{name} is unavailable for another {stages_left} stage{plural}"
                            ))
                            .secondary_label(
                                self,
                                format!("This is stage {}", available_at - stages_left),
                            )
                            .secondary_label(
                                name,
                                format!(
                                    "{name} is defined here at stage {} with a latency of {}",
                                    original_stage,
                                    available_at - original_stage
                                ),
                            )
                            .note(format!(
                                "Requesting {name} at stage {}",
                                available_at - stages_left
                            ))
                            .note(format!(
                                "But it will not be available until stage {}",
                                available_at
                            ))
                            .help(format!(
                                "Consider adding more reg; statements between the definition and use of {name}"
                            )),
                    )
                }
                Substitution::Available(current) => Ok(Some(current.value_name().at_loc(self))),
                Substitution::Wire | Substitution::ZeroSized => {
                    Ok(Some(ident.value_name().at_loc(self)))
                }
            },
            ExprKind::IntLiteral(_, _) => Ok(None),
            ExprKind::TypeLevelBool(_) => Ok(None),
            ExprKind::TypeLevelInteger(_) => Ok(None),
            ExprKind::BoolLiteral(_) => Ok(None),
            ExprKind::TriLiteral(_) => Ok(None),
            ExprKind::TupleLiteral(_) => Ok(None),
            ExprKind::TupleIndex(_, _) => Ok(None),
            ExprKind::FieldAccess(_, _) => Ok(None),
            ExprKind::TypeCast(_, _) => Ok(None),
            ExprKind::ArrayLiteral { .. } => Ok(None),
            ExprKind::ArrayShorthandLiteral { .. } => Ok(None),
            ExprKind::RangeIndex { .. } => Ok(None),
            ExprKind::Index(_, _) => Ok(None),
            ExprKind::ConstTypeExpr(_) => Ok(None),
            ExprKind::Block(block) => {
                if let Some(result) = &block.result {
                    result.variable(ctx).map(Some)
                } else {
                    Ok(None)
                }
            }
            ExprKind::If { .. } => Ok(None),
            ExprKind::Match(_, _) => Ok(None),
            ExprKind::BinaryOperator(_, _, _) => Ok(None),
            ExprKind::UnaryOperator(_, _) => Ok(None),
            ExprKind::PipelineRef {
                stage,
                name,
                declares_name: _,
                depth_typeexpr_id,
            } => {
                let depth = match ctx.types.concrete_type_of(
                    depth_typeexpr_id.at_loc(stage),
                    ctx.symtab.symtab(),
                    &ctx.item_list.types
                ) {
                    Ok(ConcreteType::Integer(val)) => val.to_usize().ok_or_else(|| {
                        diag_anyhow!(stage, "Inferred a pipeline offset that does not fit in usize::MAX ({val})")
                    })?,
                    Ok(_) => diag_bail!(stage, "Inferred non-integer for pipeline ref offset"),
                    Err(_) => return Err(Diagnostic::error(stage, "Could not infer pipeline stage offset")
                        .primary_label("Unknown pipeline stage offset")
                        .help("This is likely caused by a type variable that is not fully known being used."))
                };

                match subs.lookup_referenced(depth, name) {
                    Substitution::Undefined => Err(undefined_variable(name)),
                    Substitution::Waiting {
                        stages_left: _,
                        original_stage,
                        available_at,
                        definition,
                    } => {
                        // Available at is the amount of cycles left at the stage
                        // from which the variable is requested.
                        Err(Diagnostic::error(name, format!("Use of {name} before it is ready"))
                            .primary_label(format!("{name} is unavailable at stage {depth}"))
                            .secondary_label(stage, format!("This refers to stage {depth}"))
                            .secondary_label(definition, format!("{name} is originally defined here at stage {original_stage}"))
                            .note(format!("Since {name} is defined at stage {} with latency {}, it cannot be accessed before stage {}", original_stage, available_at - original_stage, available_at))
                        )
                    }
                    Substitution::Available(name) => Ok(Some(name.value_name().at_loc(self))),
                    Substitution::Wire | Substitution::ZeroSized => {
                        Ok(Some(name.value_name().at_loc(self)))
                    }
                }
            }
            ExprKind::StageReady => Ok(None),
            ExprKind::StageValid => Ok(None),
            ExprKind::InvCtor { .. } => Ok(None),
            ExprKind::Call { .. } => Ok(None),
            ExprKind::TypeLevelIf { .. } => diag_bail!(
                self,
                "Type level if should have been lowered to function by this point"
            ),
            ExprKind::TypeLevelMatch { .. } => diag_bail!(
                self,
                "Type level match should have been lowered to function by this point"
            ),
            ExprKind::MethodCall { .. } => diag_bail!(
                self,
                "method call should have been lowered to function by this point"
            ),
            ExprKind::AssociatedCall { .. } => diag_bail!(
                self,
                "associated fn call should have been lowered to function by this point"
            ),
            ExprKind::LambdaDef { .. } => diag_bail!(
                self,
                "lambda def call should have been lowered to function by this point"
            ),
            ExprKind::Null => {
                diag_bail!(self, "Null expression found during hir lowering")
            }
            ExprKind::StaticUnreachable(_) => Ok(None),
            ExprKind::Incomplete(_, _) => Ok(None),
        }
    }

    // NOTE: this impl and a few others could be moved to a impl block that does not have
    // the Loc requirement if desired
    fn variable(&self, ctx: &Context) -> Result<Loc<mir::ValueName>> {
        // If this expressions should not use the standard __expr__{} variable,
        // that is specified here

        Ok(self
            .alias(ctx)?
            .unwrap_or(mir::ValueName::Expr(self.id).at_loc(self)))
    }

    fn lower(&self, ctx: &mut Context) -> Result<StatementList> {
        let mut result = StatementList::new();

        let hir_type =
            ctx.types
                .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?;
        let self_type = hir_type.to_mir_type();

        match &self.kind {
            ExprKind::Error => result.push_primary(mir::Statement::Error.at_loc(self), self),
            ExprKind::Identifier(_) => {
                // Empty. The identifier will be defined elsewhere
            }
            ExprKind::IntLiteral(value, _) => {
                let ty = self_type;
                result.push_primary(
                    mir::Statement::Constant(
                        ValueName::Expr(self.id).at_loc(self),
                        ty,
                        mir::ConstantValue::Int(value.clone()),
                    )
                    .at_loc(self),
                    self,
                );
            }
            ExprKind::TypeLevelInteger(name) => {
                let ty = self_type;
                if let Some(generic_list) = ctx.unit_generic_list {
                    let value = ctx.types.type_var_from_hir(
                        self.loc(),
                        &hir::TypeSpec::Generic(Generic::Named(name.clone().nowhere())),
                        generic_list,
                        ctx.type_ctx,
                    )?;

                    let value = match ctx.types.ungenerify_type(
                        &value,
                        ctx.symtab.symtab(),
                        &ctx.item_list.types,
                    )? {
                        Some(ConcreteType::Integer(value)) => value,
                        Some(other) => diag_bail!(self, "Inferred {other} for type level integer"),
                        None => {
                            return Err(Diagnostic::error(
                                self,
                                "This type level value is not fully known",
                            )
                            .primary_label("Unknown type level value"));
                        }
                    };

                    result.push_primary(
                        mir::Statement::Constant(
                            ValueName::Expr(self.id).at_loc(self),
                            ty,
                            mir::ConstantValue::Int(value.clone()),
                        )
                        .at_loc(self),
                        self,
                    )
                } else {
                    diag_bail!(
                        self,
                        "Attempted to use type level integer in non-generic function"
                    )
                }
            }
            ExprKind::BoolLiteral(value) => {
                let ty = self_type;
                result.push_primary(
                    mir::Statement::Constant(
                        ValueName::Expr(self.id).at_loc(self),
                        ty,
                        mir::ConstantValue::Bool(*value),
                    )
                    .at_loc(self),
                    self,
                );
            }
            ExprKind::TypeLevelBool(name) => {
                let ty = self_type;
                if let Some(generic_list) = ctx.unit_generic_list {
                    let value = ctx.types.type_var_from_hir(
                        self.loc(),
                        &hir::TypeSpec::Generic(Generic::Named(name.clone().nowhere())),
                        generic_list,
                        ctx.type_ctx,
                    )?;

                    let value = match ctx.types.ungenerify_type(
                        &value,
                        ctx.symtab.symtab(),
                        &ctx.item_list.types,
                    )? {
                        Some(ConcreteType::Bool(value)) => value,
                        Some(other) => diag_bail!(self, "Inferred {other} for type level bool"),
                        None => {
                            return Err(Diagnostic::error(
                                self,
                                "This type level value is not fully known",
                            )
                            .primary_label("Unknown type level value"));
                        }
                    };

                    result.push_primary(
                        mir::Statement::Constant(
                            ValueName::Expr(self.id).at_loc(self),
                            ty,
                            mir::ConstantValue::Bool(value),
                        )
                        .at_loc(self),
                        self,
                    )
                } else {
                    diag_bail!(
                        self,
                        "Attempted to use type level bool in non-generic function"
                    )
                }
            }
            ExprKind::TriLiteral(value) => {
                let ty = self_type;
                let cv = match value {
                    TriLiteral::Low => mir::ConstantValue::Bool(false),
                    TriLiteral::High => mir::ConstantValue::Bool(true),
                    TriLiteral::HighImp => mir::ConstantValue::HighImp,
                };
                result.push_primary(
                    mir::Statement::Constant(ValueName::Expr(self.id).at_loc(self), ty, cv)
                        .at_loc(self),
                    self,
                );
            }
            ExprKind::BinaryOperator(lhs, op, rhs) => {
                macro_rules! dual_binop_builder {
                    ($sop:ident, $uop:ident) => {{
                        result.append(lhs.lower(ctx)?);
                        result.append(rhs.lower(ctx)?);

                        let op = match &ctx
                            .types
                            .concrete_type_of(lhs, ctx.symtab.symtab(), &ctx.item_list.types)?
                            .to_mir_type()
                        {
                            mir::types::Type::Int(_) => $sop,
                            mir::types::Type::UInt(_) => $uop,
                            other => panic!("Dual binop on {other} which is not int or uint"),
                        };

                        result.push_primary(
                            mir::Statement::Binding(mir::Binding {
                                name: self.variable(ctx)?,
                                operator: op,
                                operands: vec![lhs.variable(ctx)?, rhs.variable(ctx)?],
                                ty: self_type,
                                loc: Some(self.loc()),
                            })
                            .at_loc(&self),
                            self,
                        );
                    }};
                }

                use mir::Operator::*;
                match op.inner {
                    BinaryOperator::Add => dual_binop_builder!(Add, UnsignedAdd),
                    BinaryOperator::Sub => dual_binop_builder!(Sub, UnsignedSub),
                    BinaryOperator::Mul => dual_binop_builder!(Mul, UnsignedMul),
                    BinaryOperator::LeftShift => dual_binop_builder!(LeftShift, UnsignedLeftShift),
                    BinaryOperator::RightShift => dual_binop_builder!(RightShift, UnsignedRightShift),
                    BinaryOperator::Div => {
                        match &rhs.inner.kind {
                            ExprKind::IntLiteral(val, _) => {
                                let val_u128 = val.to_u128()
                                    .ok_or_else(|| Diagnostic::error(
                                        rhs.loc(),
                                        "Division by constants larger than 2^128 is unsupported"
                                    ))?;

                                if val_u128.count_ones() == 1 {
                                    dual_binop_builder!(Div, UnsignedDiv)
                                } else {
                                    return Err(Diagnostic::error(rhs.loc(), "Division can only be performed on powers of two")
                                    .primary_label("Division by non-power-of-two value")
                                    .help("Non-power-of-two division is generally slow and should usually be done over multiple cycles.")
                                    .span_suggest_replace(
                                        format!("If you are sure you want to divide by {val}, use `std::ops::comb_div`"),
                                        op,
                                        "`std::ops::comb_div`"
                                    ))
                                }
                            }
                            _ => {
                                return Err(Diagnostic::error(self, "Division can only be performed on constant powers of two")
                                    .primary_label("Division by non-constant value")
                                    .help("Division is generally slow and should be done over multiple cycles.")
                                    .span_suggest_replace(
                                        "If you are sure you want to divide by a non-constant, use `std::ops::comb_div`",
                                        op,
                                        "`std::ops::comb_div`"
                                    ))
                            }
                        }
                    }
                    BinaryOperator::Mod => {
                        match &rhs.inner.kind {
                            ExprKind::IntLiteral(val, _) => {
                                let val_u128 = val.to_u128()
                                    .ok_or_else(|| Diagnostic::error(
                                        rhs.loc(),
                                        "Modulo by constants larger than 2^128 is unsupported"
                                    ))?;

                                if val_u128.count_ones() == 1 {
                                    dual_binop_builder!(Mod, UnsignedMod)
                                } else {
                                    return Err(Diagnostic::error(rhs.loc(), "Modulo can only be performed on powers of two")
                                    .primary_label("Modulo by non-power-of-two value")
                                    .help("Non-power-of-two modulo is generally slow and should usually be done over multiple cycles.")
                                    .span_suggest_replace(
                                        format!("If you are sure you want to divide by {val}, use `std::ops::comb_mod`"),
                                        op,
                                        "`std::ops::comb_mod`"
                                    ))
                                }
                            }
                            _ => {
                                return Err(Diagnostic::error(self, "Modulo can only be performed on constant powers of two")
                                    .primary_label("Modulo by non-constant value")
                                    .help("Modulo is generally slow and should be done over multiple cycles.")
                                    .span_suggest_replace(
                                        "If you are sure you want to divide by a non-constant, use `std::ops::comb_mod`",
                                        op,
                                        "`std::ops::comb_mod`"
                                    ))
                            }
                        }
                    }
                };
            }
            ExprKind::UnaryOperator(op, operand) => {
                let unop_builder = |op| -> Result<()> {
                    result.append(operand.lower(ctx)?);

                    result.push_primary(
                        mir::Statement::Binding(mir::Binding {
                            name: self.variable(ctx)?,
                            operator: op,
                            operands: vec![operand.variable(ctx)?],
                            ty: self_type,
                            loc: Some(self.loc()),
                        })
                        .at_loc(self),
                        self,
                    );
                    Ok(())
                };
                use mir::Operator::*;
                match &op.inner {
                    hir::expression::UnaryOperator::Sub => unop_builder(USub)?,
                    hir::expression::UnaryOperator::Not => unop_builder(Not)?,
                    hir::expression::UnaryOperator::BitwiseNot => unop_builder(BitwiseNot)?,
                    // Dereferences do nothing for codegen of the actual operator. It only
                    // strips copy views, hence BlackBoxAlias is fine here
                    hir::expression::UnaryOperator::Dereference => unop_builder(BlackBoxAlias)?,
                    hir::expression::UnaryOperator::Reference => unop_builder(ConstructCopyView)?,
                };
            }
            ExprKind::TupleLiteral(elems) => {
                for elem in elems {
                    result.append(elem.lower(ctx)?)
                }

                result.push_primary(
                    mir::Statement::Binding(mir::Binding {
                        name: self.variable(ctx)?,
                        operator: mir::Operator::ConstructTuple,
                        operands: elems
                            .iter()
                            .map(|e| e.variable(ctx))
                            .collect::<Result<_>>()?,
                        ty: self_type,
                        loc: Some(self.loc()),
                    })
                    .at_loc(self),
                    self,
                )
            }
            ExprKind::TupleIndex(tup, idx) => {
                result.append(tup.lower(ctx)?);

                result.push_primary(
                    mir::Statement::Binding(mir::Binding {
                        name: self.variable(ctx)?,
                        operator: mir::Operator::IndexTuple(idx.inner as u64),
                        operands: vec![tup.variable(ctx)?],
                        ty: self_type,
                        loc: Some(self.loc()),
                    })
                    .at_loc(self),
                    self,
                )
            }
            ExprKind::FieldAccess(target, field) => {
                result.append(target.lower(ctx)?);

                let mut ctype = &ctx.types.concrete_type_of(
                    target,
                    ctx.symtab.symtab(),
                    &ctx.item_list.types,
                )?;

                while let ConcreteType::CopyView(inner) = ctype {
                    ctype = inner;
                }

                let field_index = if let ConcreteType::Struct {
                    name: _,
                    members,
                    field_translators: _,
                } = ctype
                {
                    let field_indices = members
                        .iter()
                        .enumerate()
                        .filter_map(
                            |(i, (name, _))| {
                                if name == &field.inner { Some(i) } else { None }
                            },
                        )
                        .collect::<Vec<_>>();

                    diag_assert!(
                        self,
                        field_indices.len() == 1,
                        "Expected exactly 1 field with the name {field}, got {}",
                        field_indices.len()
                    );

                    *field_indices.first().unwrap()
                } else {
                    unreachable!("Field access on non-struct {:?}", self_type)
                };

                result.push_primary(
                    mir::Statement::Binding(mir::Binding {
                        name: self.variable(ctx)?,
                        operator: mir::Operator::IndexTuple(field_index as u64),
                        operands: vec![target.variable(ctx)?],
                        ty: self_type,
                        loc: Some(self.loc()),
                    })
                    .at_loc(self),
                    self,
                )
            }
            ExprKind::TypeCast(target, _) => {
                result.append(target.lower(ctx)?);
                result.push_primary(
                    mir::Statement::Binding(mir::Binding {
                        name: self.variable(ctx)?,
                        operator: mir::Operator::Alias,
                        operands: vec![target.variable(ctx)?],
                        ty: self_type,
                        loc: Some(self.loc()),
                    })
                    .at_loc(self),
                    self,
                )
            }
            ExprKind::ArrayLiteral(values) => {
                for elem in values {
                    result.append(elem.lower(ctx)?);
                }
                result.push_primary(
                    mir::Statement::Binding(mir::Binding {
                        name: self.variable(ctx)?,
                        operator: mir::Operator::ConstructArray,
                        operands: values
                            .iter()
                            .map(|v| v.variable(ctx))
                            .collect::<Result<_>>()?,
                        ty: self_type,
                        loc: Some(self.loc()),
                    })
                    .at_loc(self),
                    self,
                )
            }
            ExprKind::ArrayShorthandLiteral(value, amount) => {
                // This could be caught earlier, but if we for some reason want to allow
                // arrays longer than usize::MAX elements (why?) we should report
                // it as a diagnostic when we actually want to _use_ the amount as a usize.
                let amount = amount.resolve_int(ctx)?.to_usize().ok_or_else(|| {
                    Diagnostic::error(
                        amount,
                        format!(
                            "Array using shorthand initialization cannot contain more than usize::max ({}) elements",
                            usize::MAX
                        ),
                    )
                })?;
                result.append(value.lower(ctx)?);
                result.push_primary(
                    mir::Statement::Binding(mir::Binding {
                        name: self.variable(ctx)?,
                        operator: mir::Operator::ConstructArray,
                        operands: (0..amount)
                            .map(|_| value.variable(ctx))
                            .collect::<Result<_>>()?,
                        ty: self_type,
                        loc: Some(self.loc()),
                    })
                    .at_loc(self),
                    self,
                )
            }
            ExprKind::Index(target, index) => {
                result.append(target.lower(ctx)?);
                result.append(index.lower(ctx)?);

                result.push_primary(
                    mir::Statement::Binding(mir::Binding {
                        name: self.variable(ctx)?,
                        operator: mir::Operator::IndexArray,
                        operands: vec![target.variable(ctx)?, index.variable(ctx)?],
                        ty: self_type,
                        loc: Some(self.loc()),
                    })
                    .at_loc(self),
                    self,
                )
            }
            ExprKind::RangeIndex { target, start, end } => {
                result.append(target.lower(ctx)?);

                let start = if let Some(s) = start {
                    let val = s.resolve_int(ctx)?;
                    val.to_biguint().ok_or_else(|| {
                        Diagnostic::error(s, "The start of a range cannot be negative")
                            .primary_label(format!("Inferred negative range start ({val})"))
                    })?
                } else {
                    BigUint::ZERO
                };

                let end = if let Some(e) = end {
                    let val = e.resolve_int(ctx)?;
                    val.to_biguint().ok_or_else(|| {
                        Diagnostic::error(e, "The start of a range cannot be negative")
                            .primary_label(format!("Inferred negative range start ({val})"))
                    })?
                } else {
                    let ty = ctx.types.concrete_type_of(
                        target,
                        ctx.symtab.symtab(),
                        &ctx.item_list.types,
                    )?;

                    let (_, size) = ty.assume_array();
                    size.to_biguint().unwrap()
                };

                result.push_primary(
                    mir::Statement::Binding(mir::Binding {
                        name: self.variable(ctx)?,
                        operator: mir::Operator::RangeIndexArray {
                            start: start.clone(),
                            end_exclusive: end.clone(),
                        },
                        operands: vec![target.variable(ctx)?],
                        ty: self_type,
                        loc: Some(self.loc()),
                    })
                    .at_loc(self),
                    self,
                )
            }
            ExprKind::ConstTypeExpr(c) => {
                let ty =
                    ctx.types
                        .concrete_type_of(c, ctx.symtab.symtab(), &ctx.item_list.types)?;

                let val = match ty {
                    ConcreteType::Integer(i) => mir::ConstantValue::Int(i),
                    ConcreteType::Bool(b) => mir::ConstantValue::Bool(b),
                    // Those are not possible const generic expression results
                    ConcreteType::Error
                    | ConcreteType::Tuple(_)
                    | ConcreteType::Struct { .. }
                    | ConcreteType::Array { .. }
                    | ConcreteType::Enum { .. }
                    | ConcreteType::Single { .. }
                    | ConcreteType::String(_)
                    | ConcreteType::Backward(_)
                    | ConcreteType::CopyView(_) => {
                        return Err(Diagnostic::bug(
                            c,
                            "Invalid concrete type for const generic",
                        ));
                    }
                };

                result.push_primary(
                    mir::Statement::Constant(self.variable(ctx)?, self_type, val).at_loc(self),
                    self,
                )
            }
            ExprKind::Block(block) => {
                for statement in &block.statements {
                    result.append(statement.lower(ctx)?);
                }
                if let Some(block_result) = &block.result {
                    result.append(block_result.lower(ctx)?);
                } else {
                    result.push_primary(
                        mir::Statement::Binding(mir::Binding {
                            name: self.variable(ctx)?,
                            operator: spade_mir::Operator::Nop,
                            operands: vec![],
                            ty: MirType::unit(),
                            loc: Some(self.loc()),
                        })
                        .at_loc(self),
                        self,
                    )
                }

                // Empty. The block result will always be the last expression
            }
            ExprKind::If {
                cond,
                on_true,
                on_false,
            } => {
                result.append(cond.lower(ctx)?);
                result.append(on_true.lower(ctx)?);
                result.append(on_false.lower(ctx)?);

                result.push_primary(
                    mir::Statement::Binding(mir::Binding {
                        name: self.variable(ctx)?,
                        operator: mir::Operator::Select,
                        operands: vec![
                            cond.variable(ctx)?,
                            on_true.variable(ctx)?,
                            on_false.variable(ctx)?,
                        ],
                        ty: ctx
                            .types
                            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
                            .to_mir_type(),
                        loc: Some(self.loc()),
                    })
                    .at_loc(self),
                    self,
                );
            }
            ExprKind::Match(operand, branches) => {
                let operand_ty = ctx.types.concrete_type_of(
                    operand,
                    ctx.symtab.symtab(),
                    &ctx.item_list.types,
                )?;

                if !operand_ty.is_error_recursively() {
                    // Check for missing branches
                    let mut pat_stacks = branches
                        .iter()
                        .filter_map(|(pat, if_cond, _)| match if_cond {
                            Some(_) => None,
                            None => Some(PatStack::new(vec![DeconstructedPattern::from_hir(
                                pat, ctx,
                            )])),
                        })
                        .collect::<Vec<_>>();

                    // The patterns which make a wildcard useful are the ones that are missing
                    // from the match statement
                    let wildcard_useful = is_useful(
                        &PatStack::new(vec![DeconstructedPattern::wildcard(&operand_ty)]),
                        &usefulness::Matrix::new(&pat_stacks),
                    );

                    let mut predicated_branch_diagnosed = false;

                    if wildcard_useful.is_useful() {
                        let witness_string = format_witnesses(&wildcard_useful.witnesses);

                        let mut diagnostics = Diagnostic::error(
                            self.loc(),
                            format!("Non-exhaustive match: {witness_string} not covered"),
                        )
                        .primary_label(format!("{witness_string} not covered",));

                        for witness in &wildcard_useful.witnesses {
                            for (pat, _, _) in branches.iter().filter(|(_, c, _)| c.is_some()) {
                                // Try adding each predicated branch to the end and checking if the
                                // witness pattern stacks stop being useful. That means this branch,
                                // if unpredicated, could prevent the witness from existing.

                                let extra_pat_stack =
                                    PatStack::new(vec![DeconstructedPattern::from_hir(pat, ctx)]);

                                pat_stacks.push(extra_pat_stack);

                                let witness_useful = is_useful(
                                    &PatStack::new(witness.0.clone()),
                                    &usefulness::Matrix::new(&pat_stacks),
                                );

                                pat_stacks.pop();

                                if !witness_useful.is_useful() {
                                    diagnostics = diagnostics.secondary_label(
                                        pat,
                                        format!(
                                            "This provides {witness} but the branch has a predicate"
                                        ),
                                    );
                                    predicated_branch_diagnosed = true;
                                }
                            }
                        }

                        if predicated_branch_diagnosed {
                            diagnostics.add_note(
                                "Predicated branches are ignored when checking exhaustiveness",
                            );
                        }

                        return Err(diagnostics);
                    }
                }

                result.append(operand.lower(ctx)?);
                let mut operands = vec![operand.variable(ctx)?];
                for (pat, if_cond, result_expr) in branches {
                    let pat_ty = ctx
                        .types
                        .concrete_type_of(pat, ctx.symtab.symtab(), &ctx.item_list.types)?
                        .to_mir_type();

                    let local_op_name = mir::ValueName::Expr(ctx.idtracker.next()).near_loc(self);

                    result.append_secondary(
                        vec![
                            mir::Statement::Binding(mir::Binding {
                                name: local_op_name.clone(),
                                operator: mir::Operator::Nop,
                                operands: vec![],
                                ty: pat_ty.clone(),
                                loc: Some(self.loc()),
                            })
                            .near_loc(self),
                        ],
                        self,
                        "Local operand",
                    );

                    result.append(pat.lower(local_op_name.clone(), pat_ty, ctx)?);

                    let if_cond = match if_cond {
                        Some(c) => {
                            result.append(c.lower(ctx)?);
                            Some(c.variable(ctx)?)
                        }
                        None => None,
                    };

                    let cond = pat.condition(&local_op_name, if_cond, ctx)?;

                    result.append_secondary(cond.statements, pat, "Pattern condition");

                    result.append(result_expr.lower(ctx)?);

                    operands.push(local_op_name);
                    operands.push(cond.result_name);
                    operands.push(result_expr.variable(ctx)?);
                }

                result.push_primary(
                    mir::Statement::Binding(mir::Binding {
                        name: self.variable(ctx)?,
                        operator: mir::Operator::Match,
                        operands,
                        ty: ctx
                            .types
                            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
                            .to_mir_type(),
                        loc: Some(self.loc()),
                    })
                    .near_loc(self),
                    self,
                )
            }
            ExprKind::InvCtor {
                inv_loc: _,
                callee,
                args,
                turbofish: _,
            } => {
                let head = ctx.symtab.symtab().unit_by_id(callee);
                let args = match_args_with_params(args, &head.inputs.inner, false)
                    .map_err(Diagnostic::from)?;

                result.append(self.handle_call(callee, &args, &head, &vec![], ctx)?);
            }
            ExprKind::Call {
                kind,
                callee,
                args,
                turbofish: _,
                safety,
                verilog_attr_groups,
            } => {
                let head = ctx.symtab.symtab().unit_by_id(callee);
                let args = match_args_with_params(args, &head.inputs.inner, false)
                    .map_err(Diagnostic::from)?;

                if *safety == Safety::Default && head.unsafe_marker.is_some() {
                    return Err(Diagnostic::error(
                        callee,
                        "You cannot call unsafe code in safe context",
                    )
                    .primary_label("This is missing an unsafe block")
                    .span_suggest_multipart(
                        "Consider wrapping the code in an unsafe block",
                        SuggestionParts::new()
                            .part(
                                (
                                    Span::new(self.span.start(), self.span.start()),
                                    self.file_id,
                                ),
                                "unsafe { ",
                            )
                            .part(
                                (Span::new(self.span.end(), self.span.end()), self.file_id),
                                " }",
                            ),
                    ));
                }

                match (&head.unit_kind.inner, kind) {
                    (UnitKind::Function(_), CallKind::Function)
                    | (UnitKind::Entity, CallKind::Entity(_))
                    | (
                        UnitKind::Pipeline(PipelineLatency::Dynamic { .. }),
                        CallKind::Dynamic { .. },
                    )
                    | (
                        UnitKind::Pipeline(PipelineLatency::Fixed { .. }),
                        CallKind::FixedPipeline { .. },
                    ) => {
                        result.append(self.handle_call(
                            callee,
                            &args,
                            &head,
                            verilog_attr_groups,
                            ctx,
                        )?);
                    }
                    (
                        UnitKind::Function(_),
                        CallKind::Entity(loc)
                        | CallKind::Dynamic { inst_loc: loc, .. }
                        | CallKind::FixedPipeline { inst_loc: loc, .. },
                    ) => {
                        return Err(
                            Diagnostic::error(loc, "Unexpected `inst` for function call")
                                .primary_label("Unexpected `inst`")
                                .secondary_label(
                                    callee,
                                    format!("Because `{}` is a function", head.name),
                                )
                                .secondary_label(
                                    &head.unit_kind,
                                    format!("`{}` is defined as a function here", head.name),
                                )
                                .span_suggest_remove("Consider removing the `inst`", loc),
                        );
                    }
                    (UnitKind::Entity, CallKind::Function) => {
                        return Err(Diagnostic::error(
                            callee,
                            "Expected `inst` to instantiate entity",
                        )
                        .primary_label("Expected `inst`")
                        .secondary_label(callee, format!("Because `{}` is an entity", head.name))
                        .secondary_label(
                            &head.unit_kind,
                            format!("`{}` is defined as an entity here", head.name),
                        )
                        .span_suggest_insert_before(
                            "Consider adding `inst`",
                            callee,
                            "inst ",
                        ));
                    }
                    (UnitKind::Entity, CallKind::Dynamic { inst_loc, .. }) => {
                        return Err(Diagnostic::error(
                            inst_loc,
                            "Unexpected dynamic instantiation for entity",
                        )
                        .primary_label("Expected plain `inst`")
                        .secondary_label(callee, format!("Because `{}` is an entity", head.name))
                        .secondary_label(
                            &head.unit_kind,
                            format!("`{}` is defined as an entity here", head.name),
                        )
                        .span_suggest_replace(
                            "Consider removing the dynamic instantiation",
                            inst_loc,
                            "inst",
                        ));
                    }
                    (UnitKind::Entity, CallKind::FixedPipeline { inst_loc, .. }) => {
                        return Err(Diagnostic::error(
                            inst_loc,
                            "Unexpected pipeline depth for entity",
                        )
                        .primary_label("Expected plain `inst`")
                        .secondary_label(callee, format!("Because `{}` is an entity", head.name))
                        .secondary_label(
                            &head.unit_kind,
                            format!("`{}` is defined as an entity here", head.name),
                        )
                        .span_suggest_replace(
                            "Consider removing the pipeline depth",
                            inst_loc,
                            "inst",
                        ));
                    }
                    (UnitKind::Pipeline(PipelineLatency::Dynamic { .. }), CallKind::Function) => {
                        return Err(Diagnostic::error(
                            callee,
                            "Expected `inst(dyn)` for dynamic pipeline instantiation",
                        )
                        .primary_label("Expected pipeline instantiation")
                        .secondary_label(callee, format!("Because `{}` is a pipeline", head.name))
                        .secondary_label(
                            &head.unit_kind,
                            format!("`{}` is defined as a pipeline here", head.name),
                        )
                        .span_suggest_insert_before(
                            "Consider instantiating the pipeline",
                            callee,
                            "inst(dyn) ",
                        ));
                    }
                    (UnitKind::Pipeline(PipelineLatency::Fixed { .. }), CallKind::Function) => {
                        return Err(Diagnostic::error(
                            callee,
                            "Expected `inst` and pipeline depth for fixed-depth pipeline instantiation",
                        )
                        .primary_label("Expected pipeline instantiation")
                        .secondary_label(callee, format!("Because `{}` is a pipeline", head.name))
                        .secondary_label(
                            &head.unit_kind,
                            format!("`{}` is defined as a pipeline here", head.name),
                        )
                        .span_suggest_insert_before(
                            "Consider instantiating the pipeline with a depth",
                            callee,
                            "inst(/*depth*/) ",
                        ));
                    }
                    (
                        UnitKind::Pipeline(PipelineLatency::Dynamic { .. }),
                        CallKind::Entity(loc),
                    ) => {
                        return Err(Diagnostic::error(loc, "Expected `(dyn)`")
                            .primary_label("Expected `(dyn)`")
                            .secondary_label(
                                callee,
                                format!("Because `{}` is a pipeline", head.name),
                            )
                            .secondary_label(
                                &head.unit_kind,
                                format!("`{}` is defined as a pipeline here", head.name),
                            )
                            .span_suggest_insert_after(
                                "Consider specifying `inst(dyn)`",
                                loc,
                                "(dyn)",
                            ));
                    }
                    (UnitKind::Pipeline(PipelineLatency::Fixed { .. }), CallKind::Entity(loc)) => {
                        return Err(Diagnostic::error(loc, "Missing pipeline depth")
                            .primary_label("Expected pipeline depth after `inst`")
                            .secondary_label(
                                callee,
                                format!("Because `{}` is a pipeline", head.name),
                            )
                            .secondary_label(
                                &head.unit_kind,
                                format!("`{}` is defined as a pipeline here", head.name),
                            )
                            .span_suggest_insert_after(
                                "Consider specifying the pipeline depth after `inst`",
                                loc,
                                "(/* depth */)",
                            ));
                    }
                    (
                        UnitKind::Pipeline(PipelineLatency::Dynamic { .. }),
                        CallKind::FixedPipeline { inst_loc: loc, .. },
                    ) => {
                        return Err(Diagnostic::error(
                            loc,
                            "Fixed latency in dynamic pipeline instantiation",
                        )
                        .primary_label("Expected `inst(dyn)`")
                        .secondary_label(
                            callee,
                            format!("Because `{}` is a dynamic pipeline", head.name),
                        )
                        .secondary_label(
                            &head.unit_kind,
                            format!("`{}` is defined as a dynamic pipeline here", head.name),
                        )
                        .span_suggest_replace(
                            "Consider specifying `inst(dyn)`",
                            loc,
                            "inst(dyn)",
                        ));
                    }
                    (
                        UnitKind::Pipeline(PipelineLatency::Fixed { .. }),
                        CallKind::Dynamic { inst_loc: loc, .. },
                    ) => {
                        return Err(Diagnostic::error(
                            loc,
                            "Dynamic latency in fixed-latency pipeline instantiation",
                        )
                        .primary_label("Expected `inst(/* depth */)`")
                        .secondary_label(
                            callee,
                            format!("Because `{}` is a fixed-latency pipeline", head.name),
                        )
                        .secondary_label(
                            &head.unit_kind,
                            format!(
                                "`{}` is defined as a fixed-latency pipeline here",
                                head.name
                            ),
                        )
                        .span_suggest_replace(
                            "Consider specifying the pipeline depth inside `inst`",
                            loc,
                            "inst(/* depth */)",
                        ));
                    }
                }
            }
            ExprKind::PipelineRef { .. } => {
                // Empty: Pipeline refs are lowered in the alias checking
            }
            ExprKind::StageReady => {
                let signal = ctx
                    .pipeline_context
                    .get(self)?
                    .ready_signals
                    .get(ctx.subs.current_stage)
                    .ok_or_else(|| Diagnostic::bug(self, "Pipeline ready signal overflow"))?
                    .clone();

                // If there is no enable signal, valid will be true, generate a constant
                match signal {
                    Some(signal_name) => {
                        // NOTE: we could use the aliases method here, but that
                        // would require duplicating the logic to check if the enable
                        // signal is set
                        result.push_primary(
                            mir::Statement::Binding(mir::Binding {
                                name: self.variable(ctx)?,
                                operator: mir::Operator::Alias,
                                operands: vec![signal_name.near_loc(self).clone()],
                                ty: mir::types::Type::Bool,
                                loc: Some(self.loc()),
                            })
                            .at_loc(self),
                            self,
                        )
                    }
                    None => result.push_primary(
                        mir::Statement::Constant(
                            ValueName::Expr(self.id).at_loc(self),
                            mir::types::Type::Bool,
                            mir::ConstantValue::Bool(true),
                        )
                        .at_loc(self),
                        self,
                    ),
                }
            }
            ExprKind::StageValid => {
                let signal = ctx
                    .pipeline_context
                    .get(self)?
                    .valid_signals
                    .get(ctx.subs.current_stage)
                    .ok_or_else(|| Diagnostic::bug(self, "Pipeline valid signal overflow"))?
                    .clone();

                match signal {
                    Some(signal_name) => {
                        // NOTE: we could use the aliases method here, but that
                        // would require duplicating the logic to check if the enable
                        // signal is set
                        result.push_primary(
                            mir::Statement::Binding(mir::Binding {
                                name: self.variable(ctx)?,
                                operator: mir::Operator::Alias,
                                operands: vec![signal_name.at_loc(self).clone()],
                                ty: mir::types::Type::Bool,
                                loc: Some(self.loc()),
                            })
                            .at_loc(self),
                            self,
                        )
                    }
                    None => result.push_primary(
                        mir::Statement::Constant(
                            ValueName::Expr(self.id).at_loc(self),
                            mir::types::Type::Bool,
                            mir::ConstantValue::Bool(true),
                        )
                        .at_loc(self),
                        self,
                    ),
                }
            }
            ExprKind::TypeLevelIf { .. } => {
                diag_bail!(
                    self,
                    "Type level if should already have been lowered at this point"
                )
            }
            ExprKind::TypeLevelMatch { .. } => {
                diag_bail!(
                    self,
                    "Type level match should already have been lowered at this point"
                )
            }
            ExprKind::MethodCall { .. } => {
                diag_bail!(
                    self,
                    "Method should already have been lowered at this point"
                )
            }
            ExprKind::AssociatedCall { .. } => {
                diag_bail!(
                    self,
                    "Associated fn should already have been lowered at this point"
                )
            }
            ExprKind::LambdaDef { .. } => {
                diag_bail!(self, "Lambda def expression found during hir lowering")
            }
            ExprKind::Null => {
                diag_bail!(self, "Null expression found during hir lowering")
            }
            ExprKind::StaticUnreachable(message) => {
                return Err(Diagnostic::error(
                    message,
                    format!("Reached unreachable code '{message}'"),
                )
                .primary_label(message.inner.clone()));
            }
            ExprKind::Incomplete(diag, _) => return Err(diag.clone()),
        }

        Ok(result)
    }

    fn handle_call(
        &self,
        name: &Loc<NameID>,
        args: &[Argument<Expression, TypeSpec>],
        unit_head: &Loc<UnitHead>,
        verilog_attr_groups: &Vec<Vec<(Loc<Identifier>, Option<Loc<String>>)>>,
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = StatementList::new();
        for param in args {
            result.append(param.value.lower(ctx)?);
        }

        let verilog_attr_groups = verilog_attr_groups
            .iter()
            .map(|attrs| {
                attrs
                    .iter()
                    .map(|(key, val)| {
                        let key = key.inner.to_string();
                        let val = val.as_ref().map(|v| v.inner.clone());
                        (key, val)
                    })
                    .collect()
            })
            .collect();

        let tok = GenericListToken::Expression(self.id);
        let instance_list = &ctx
            .types
            .get_generic_list(&tok)
            .ok_or_else(|| diag_anyhow!(name, "Found no generic list for call"))?;

        for (param, var) in unit_head
            .get_type_params()
            .iter()
            .map(|p| (p, instance_list.get(&p.name)))
        {
            let param_name = &param.name.pretty_print();
            let Some(var) = var else {
                diag_bail!(self, "Did not find a type for {param_name}");
            };

            if ctx
                .types
                .ungenerify_type(var, ctx.symtab.symtab(), &ctx.item_list.types)?
                .is_none()
            {
                return Err(Diagnostic::error(
                    self,
                    format!("The type of {param_name} is not fully known in this call"),
                )
                .primary_label(format!(
                    "Type of type parameter {param_name} is not fully known"
                ))
                .secondary_label(param, format!("{param_name} is defined here"))
                .help(format!(
                    "Consider specifying the type parameters explicitly {}",
                    GENERIC_PARAM_INTRO
                )));
            };
        }

        // Check if this is a standard library function which we are supposed to
        // handle
        macro_rules! handle_special_function {
            ([$($path:expr),*] $allow_port:expr => $handler:ident {allow_port}) => {
                handle_special_function!([$($path),*] => $handler)
            };
            ([$($path:expr),*] $allow_port:expr => $handler:ident) => {
                handle_special_function!([$($path),*] => $handler)
            };
            ([$($path:expr),*] => $handler:ident) => {
                let path = Path(vec![$(PathSegment::Named(Identifier::intern($path).nowhere())),*]).nowhere();
                let final_id = ctx.symtab.symtab().try_lookup_id(&path, false);
                if final_id
                    .map(|n| &n == &name.inner)
                    .unwrap_or(false)
                {
                    return self.$handler(&name, result, args, ctx);
                };
            }
        }
        macro_rules! handle_special_functions {
            ($([$($path:expr),*] => $handler:ident $({$extra:tt})?),*) => {
                $(
                    handle_special_function!([$($path),*] true => $handler $({$extra})?)
                );*
            };
        }

        // Look up the name in the executable list to see if this is a type instantiation
        match ctx.item_list.executables.get(name) {
            Some(hir::ExecutableItem::EnumInstance {
                base_enum: _,
                variant,
            }) => result.push_primary(
                mir::Statement::Binding(mir::Binding {
                    name: self.variable(ctx)?,
                    ty: ctx
                        .types
                        .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
                        .to_mir_type(),
                    operator: mir::Operator::ConstructEnum { variant: *variant },
                    operands: args
                        .iter()
                        .map(|arg| arg.value.variable(ctx))
                        .collect::<Result<_>>()?,
                    loc: Some(self.loc()),
                })
                .at_loc(self),
                self,
            ),
            Some(hir::ExecutableItem::StructInstance) => result.push_primary(
                mir::Statement::Binding(mir::Binding {
                    name: self.variable(ctx)?,
                    ty: ctx
                        .types
                        .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
                        .to_mir_type(),
                    operator: mir::Operator::ConstructTuple,
                    operands: args
                        .iter()
                        .map(|arg| arg.value.variable(ctx))
                        .collect::<Result<Vec<_>>>()?,
                    loc: Some(self.loc()),
                })
                .at_loc(self),
                self,
            ),
            Some(hir::ExecutableItem::Unit(u)) => {
                let (type_params, unit_name) = (&u.head.get_type_params(), u.name.clone());

                let instance_name = if !type_params.is_empty() {
                    let t = type_params
                        .iter()
                        .map(|param| {
                            let name = param.name.clone();

                            let t = instance_list[&name].resolve(ctx.types);
                            t.into_known(ctx.types)
                                .ok_or_else(|| {
                                    diag_anyhow!(
                                        param,
                                        "This type is not fully known, it is {}",
                                        t.display(ctx.types),
                                    )
                                })
                                .clone()
                        })
                        .collect::<Result<_>>()?;

                    UnitName::WithID(
                        ctx.mono_state
                            .request_compilation(
                                unit_name,
                                false,
                                t,
                                ctx.symtab,
                                ctx.self_mono_item.clone().map(|item| (item, self.loc())),
                            )
                            .nowhere(),
                    )
                } else {
                    unit_name
                };

                let argument_names = args
                    .iter()
                    .zip(&u.head.inputs.0)
                    .map(|(_, input)| mir::ParamName {
                        name: input.name.inner.as_str().to_owned(),
                        no_mangle: input.no_mangle,
                    })
                    .collect();

                result.push_primary(
                    mir::Statement::Binding(mir::Binding {
                        name: self.variable(ctx)?,
                        operator: mir::Operator::Instance {
                            name: instance_name.as_mir(),
                            params: vec![],
                            argument_names,
                            loc: Some(self.loc()),
                            verilog_attr_groups,
                        },
                        operands: args
                            .iter()
                            .map(|arg| arg.value.variable(ctx))
                            .collect::<Result<_>>()?,
                        ty: ctx
                            .types
                            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
                            .to_mir_type(),
                        loc: Some(self.loc()),
                    })
                    .at_loc(self),
                    self,
                );
            }
            Some(hir::ExecutableItem::IntrinsicUnit(_, head)) => {
                handle_special_functions! {
                    // core
                    ["core", "conv", "transmute"] => handle_transmute { allow_port },
                    ["core", "ops", "intrinsics", "eq"] => handle_eq,
                    ["core", "ops", "intrinsics", "ne"] => handle_ne,
                    ["core", "ops", "intrinsics", "bit_not"] => handle_bit_not,
                    ["core", "ops", "intrinsics", "bit_and"] => handle_bit_and,
                    ["core", "ops", "intrinsics", "bit_or"] => handle_bit_or,
                    ["core", "ops", "intrinsics", "bit_xor"] => handle_bit_xor,
                    ["core", "ops", "intrinsics", "lt"] => handle_lt,
                    ["core", "ops", "intrinsics", "le"] => handle_le,
                    ["core", "ops", "intrinsics", "gt"] => handle_gt,
                    ["core", "ops", "intrinsics", "ge"] => handle_ge,
                    ["core", "ops", "intrinsics", "connect"] => handle_connect,
                    ["core", "ports", "inspect"] => handle_inspect,
                    ["core", "ports", "port"] => handle_port,
                    ["core", "undef", "undef"] => handle_undef,
                    // std
                    ["std", "mem", "clocked_memory"] => handle_clocked_memory_decl,
                    ["std", "mem", "clocked_memory_init"] => handle_clocked_memory_initial_decl,
                    ["std", "mem", "read_memory"] => handle_read_memory,
                    ["std", "conv", "trunc"] => handle_trunc,
                    ["std", "conv", "sext"] => handle_sext,
                    ["std", "conv", "zext"] => handle_zext,
                    ["std", "conv", "concat"] => handle_concat,
                    ["std", "io", "intrinsics", "read_write_inout"] => handle_read_write_inout,
                    ["std", "io", "intrinsics", "read_write_items_inout"] => handle_read_write_items_inout,
                    ["std", "num", "trunc"] => handle_trunc,
                    ["std", "num", "sext"] => handle_sext,
                    ["std", "num", "zext"] => handle_zext,
                    ["std", "num", "concat"] => handle_concat,
                    ["std", "ops", "reduce_and"] => handle_reduce_and,
                    ["std", "ops", "reduce_or"] => handle_reduce_or,
                    ["std", "ops", "reduce_xor"] => handle_reduce_xor,
                    ["std", "ops", "comb_div"] => handle_comb_div,
                    ["std", "ops", "comb_mod"] => handle_comb_mod
                }

                return Err(Diagnostic::bug(
                    head,
                    "Intrinsic unit with no compiler handler",
                ));
            }
            Some(hir::ExecutableItem::ExternUnit(name, head)) => {
                let (unit_name, type_params) = (name, &head.get_type_params());

                // Grab the number-like type vars and pair them with their monomorphized values
                let verilog_parameters = type_params
                    .iter()
                    .flat_map(|type_param| match type_param.inner.meta {
                        MetaType::Number | MetaType::Int | MetaType::Uint => {
                            instance_list.get(&type_param.name).and_then(|type_var| {
                                type_var
                                    .resolve(ctx.types)
                                    .expect_integer(
                                        BigInt::try_from,
                                        || unreachable!(),
                                        |_| unreachable!(),
                                        || Ok(BigInt::ZERO),
                                    )
                                    .ok()
                                    .map(|value| {
                                        (
                                            type_param.ident().unwrap().inner.as_str().to_owned(),
                                            ConstantValue::Int(value),
                                        )
                                    })
                            })
                        }

                        MetaType::Str => instance_list.get(&type_param.name).and_then(|type_var| {
                            type_var
                                .resolve(ctx.types)
                                .expect_string(
                                    Result::Ok,
                                    || unreachable!(),
                                    |_| unreachable!(),
                                    || Ok(String::new()),
                                )
                                .ok()
                                .map(|value| {
                                    (
                                        type_param.ident().unwrap().as_str().to_owned(),
                                        ConstantValue::String(value),
                                    )
                                })
                        }),

                        _ => None,
                    })
                    .collect_vec();

                // NOTE: Ideally this check would be done earlier, when defining the generic
                // extern. However, at the moment, the compiler does not know if the generic
                // is an intrinsic until here when it has gone through the list of intrinsics
                if type_params.len() > verilog_parameters.len() {
                    let mut error = Diagnostic::error(
                        self.loc(),
                        "Generic `extern`s can only be instantiated with number or string parameters",
                    )
                    .primary_label("Invalid instance")
                    .secondary_label(head, "Because this generic `extern` has a type parameter");

                    if let Some(example) = type_params.iter().find(|type_param| {
                        !matches!(
                            type_param.inner.meta,
                            MetaType::Int | MetaType::Uint | MetaType::Number | MetaType::Str,
                        )
                    }) {
                        error = error.span_suggest_remove("Remove this parameter", example);
                    }

                    return Err(error);
                }

                let argument_names = args
                    .iter()
                    .zip(&head.inputs.0)
                    .map(|(_, input)| mir::ParamName {
                        name: input.name.inner.as_str().to_string(),
                        no_mangle: input.no_mangle,
                    })
                    .collect();

                // NOTE: Extern entities are not part of the item list, but we
                // should still emit the code for instantiating them
                result.push_primary(
                    mir::Statement::Binding(mir::Binding {
                        name: self.variable(ctx)?,
                        operator: mir::Operator::Instance {
                            name: unit_name.as_mir(),
                            params: verilog_parameters,
                            argument_names,
                            loc: Some(self.loc()),
                            verilog_attr_groups,
                        },
                        operands: args
                            .iter()
                            .map(|arg| arg.value.variable(ctx))
                            .collect::<Result<_>>()?,
                        ty: ctx
                            .types
                            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
                            .to_mir_type(),
                        loc: Some(self.loc()),
                    })
                    .at_loc(self),
                    self,
                );
            }
            None => {
                diag_bail!(name, "Instantiating an item which is not known ({name})")
            }
        };

        Ok(result)
    }

    /// Result is the initial statement list to expand and return
    fn handle_clocked_memory_decl(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        self.handle_clocked_memory(result, args, ctx, false)
    }

    fn handle_clocked_memory_initial_decl(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        self.handle_clocked_memory(result, args, ctx, true)
    }

    fn handle_clocked_memory(
        &self,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
        has_initial: bool,
    ) -> Result<StatementList> {
        // The localimpl macro is a bit stupid
        let mut result = result;

        let initial = if has_initial {
            let initial_arg = &args[2];

            if let Some(witness) = initial_arg.value.runtime_requirement_witness(ctx) {
                return Err(Diagnostic::error(
                    initial_arg.value,
                    "Memory initial values must be known at compile time",
                )
                .primary_label("Value not known at compile time")
                .secondary_label(
                    witness,
                    "This subexpression cannot be computed at compile time",
                ));
            }

            match &initial_arg.value.kind {
                ExprKind::ArrayLiteral(elems) => {
                    let values = elems
                        .iter()
                        .map(|e| Ok(e.lower(ctx)?.to_vec_no_source_map()))
                        .collect::<Result<Vec<_>>>()?;

                    Some(values)
                }
                ExprKind::ArrayShorthandLiteral(elem, amount) => {
                    let value = elem.lower(ctx)?.to_vec_no_source_map();

                    let amount = amount.resolve_int(ctx)?.to_usize().ok_or_else(|| {
                        Diagnostic::error(
                            amount,
                            format!(
                                "Array using shorthand initialization cannot contain more than usize::max ({}) elements",
                                usize::MAX
                            ),
                        )
                    })?;

                    Some(vec![value; amount])
                }
                _ => diag_bail!(initial_arg.value, "Memory initial value was not array"),
            }
        } else {
            None
        };

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::DeclClockedMemory { initial },
                operands: args
                    .iter()
                    // The third argument (if present) is the initial values which
                    // are passed in the operand
                    .take(2)
                    .map(|arg| arg.value.variable(ctx))
                    .collect::<Result<Vec<_>>>()?,
                ty: ctx
                    .types
                    .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
                    .to_mir_type(),
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    /// Result is the initial statement list to expand and return
    fn handle_read_memory(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        // The localimpl macro is a bit stupid
        let mut result = result;

        let target = &args[0].value;
        let index = &args[1].value;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::IndexMemory,
                operands: vec![target.variable(ctx)?, index.variable(ctx)?],
                ty: self_type,
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_trunc(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        let input_type = ctx
            .types
            .concrete_type_of(args[0].value, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        if self_type.size() > input_type.size() {
            let input_loc = args[0].value.loc();
            return Err(Diagnostic::error(input_loc, "Truncating to a larger value")
                .primary_label(format!("This value is {}", bits_str(input_type.size()),))
                .secondary_label(
                    self,
                    format!("The value is truncated to {} bits here", self_type.size()),
                )
                .note("Truncation can only remove bits"));
        }

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::Truncate,
                operands: vec![args[0].value.variable(ctx)?],
                ty: ctx
                    .types
                    .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
                    .to_mir_type(),
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_sext(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        let input_type = ctx
            .types
            .concrete_type_of(args[0].value, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        if self_type.size() < input_type.size() {
            let input_loc = args[0].value.loc();
            return Err(Diagnostic::error(self, "Sign-extending to a shorter value")
                .primary_label(format!(
                    "The value is sign-extended to {} here",
                    bits_str(self_type.size()),
                ))
                .secondary_label(
                    input_loc,
                    format!("This value is {} bits", input_type.size()),
                )
                .note("")
                .span_suggest_replace(
                    "Sign-extension cannot decrease width, use trunc instead",
                    path,
                    "trunc",
                ));
        }

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::SignExtend,
                operands: vec![args[0].value.variable(ctx)?],
                ty: self_type,
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_zext(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        let input_type = ctx
            .types
            .concrete_type_of(args[0].value, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        if self_type.size() < input_type.size() {
            let input_loc = args[0].value.loc();
            return Err(Diagnostic::error(self, "Zero-extending to a shorter value")
                .primary_label(format!(
                    "The value is zero-extended to {} here",
                    bits_str(self_type.size()),
                ))
                .secondary_label(
                    input_loc,
                    format!("This value is {}", bits_str(input_type.size())),
                )
                .span_suggest_replace(
                    "Zero-extension cannot decrease width, use trunc instead",
                    path,
                    "trunc",
                ));
        }

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::ZeroExtend,
                operands: vec![args[0].value.variable(ctx)?],
                ty: self_type,
                loc: None,
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_transmute(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type_hir =
            ctx.types
                .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?;
        let self_type = self_type_hir.to_mir_type();

        let input_type_hir =
            ctx.types
                .concrete_type_of(args[0].value, ctx.symtab.symtab(), &ctx.item_list.types)?;
        let input_type = input_type_hir.to_mir_type();

        if self_type.size() != input_type.size() {
            let input_loc = args[0].value.loc();
            return Err(Diagnostic::error(
                self,
                format!(
                    "Type size mismatch. Attempting to transmute {} to {}",
                    bits_str(input_type.size()),
                    bits_str(self_type.size())
                ),
            )
            .primary_label(format!(
                "The output type has {}",
                bits_str(self_type.size())
            ))
            .secondary_label(
                input_loc,
                format!("The source has {}", bits_str(input_type.size()),),
            )
            .note("transmute can only convert between types of identical size"));
        }

        if self_type.backward_size() != input_type.backward_size() {
            let input_loc = args[0].value.loc();
            return Err(Diagnostic::error(
                self,
                format!(
                    "Type inv size mismatch. Attempting to transmute {} to {}",
                    bits_str(input_type.backward_size()),
                    bits_str(self_type.backward_size())
                ),
            )
            .primary_label(format!(
                "The output type has {} inverted bits",
                bits_str(self_type.backward_size())
            ))
            .secondary_label(
                input_loc,
                format!(
                    "The source has {} inverted bits",
                    bits_str(input_type.backward_size()),
                ),
            )
            .note("transmute can only convert between types of identical size"));
        }

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::BlackBoxAlias,
                operands: vec![args[0].value.variable(ctx)?],
                ty: self_type,
                loc: None,
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_eqne(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        operator: mir::Operator,
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator,
                operands: vec![args[0].value.variable(ctx)?, args[1].value.variable(ctx)?],
                ty: self_type,
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_eq(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        self.handle_eqne(path, result, args, mir::Operator::Eq, ctx)
    }

    fn handle_ne(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        self.handle_eqne(path, result, args, mir::Operator::NotEq, ctx)
    }

    fn handle_bit_not(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::BitwiseNot,
                operands: vec![args[0].value.variable(ctx)?],
                ty: self_type,
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_bitwise_op(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        operator: mir::Operator,
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator,
                operands: vec![args[0].value.variable(ctx)?, args[1].value.variable(ctx)?],
                ty: self_type,
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_bit_and(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        self.handle_bitwise_op(path, result, args, mir::Operator::BitwiseAnd, ctx)
    }

    fn handle_bit_or(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        self.handle_bitwise_op(path, result, args, mir::Operator::BitwiseOr, ctx)
    }

    fn handle_bit_xor(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        self.handle_bitwise_op(path, result, args, mir::Operator::BitwiseXor, ctx)
    }

    fn handle_comparison_op(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        signed_operator: mir::Operator,
        unsigned_operator: mir::Operator,
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let arg0_type = ctx
            .types
            .concrete_type_of(args[0].value, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        let arg1_type = ctx
            .types
            .concrete_type_of(args[1].value, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        // Must be guaranteed by the function signature
        assert_eq!(arg0_type, arg1_type);

        let operator = match &arg0_type {
            mir::types::Type::Int(_) => signed_operator,
            mir::types::Type::UInt(_) => unsigned_operator,
            // Must be guaranteed by the function signature
            _ => unreachable!(),
        };

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator,
                operands: vec![args[0].value.variable(ctx)?, args[1].value.variable(ctx)?],
                ty: self_type,
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_lt(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        self.handle_comparison_op(
            path,
            result,
            args,
            mir::Operator::Lt,
            mir::Operator::UnsignedLt,
            ctx,
        )
    }

    fn handle_le(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        self.handle_comparison_op(
            path,
            result,
            args,
            mir::Operator::Le,
            mir::Operator::UnsignedLe,
            ctx,
        )
    }

    fn handle_gt(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        self.handle_comparison_op(
            path,
            result,
            args,
            mir::Operator::Gt,
            mir::Operator::UnsignedGt,
            ctx,
        )
    }

    fn handle_ge(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        self.handle_comparison_op(
            path,
            result,
            args,
            mir::Operator::Ge,
            mir::Operator::UnsignedGe,
            ctx,
        )
    }

    fn handle_connect(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        result.push_primary(
            mir::Statement::Set {
                target: args[0].value.variable(ctx)?,
                value: args[1].value.variable(ctx)?,
            }
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_inspect(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::Inspect,
                operands: vec![args[0].value.variable(ctx)?],
                ty: self_type,
                loc: None,
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_port(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        _args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        let (left_mir_type, right_mir_type) = match &self_type {
            MirType::Tuple(items) => {
                if items.len() != 2 {
                    // Must be guaranteed by the function signature
                    return Err(Diagnostic::bug(
                        self,
                        format!(
                            "Inferred non-dyadic tuple return type `{self_type}` for port built-in"
                        ),
                    ));
                }
                (items[0].clone(), items[1].clone())
            }
            // Must be guaranteed by the function signature
            _ => {
                return Err(Diagnostic::bug(
                    self,
                    format!("Inferred non-tuple return type `{self_type}` for port built-in"),
                ));
            }
        };

        let lname = mir::ValueName::Expr(ctx.idtracker.next());
        let rname = mir::ValueName::Expr(ctx.idtracker.next());

        result.append_secondary(
            vec![
                mir::Statement::Binding(mir::Binding {
                    name: lname.clone().near_loc(self),
                    operator: mir::Operator::Nop,
                    operands: vec![],
                    ty: left_mir_type,
                    loc: Some(self.loc()),
                })
                .near_loc(self),
                mir::Statement::Binding(mir::Binding {
                    name: rname.clone().near_loc(self),
                    operator: mir::Operator::FlipPort,
                    operands: vec![lname.clone().near_loc(self)],
                    ty: right_mir_type,
                    loc: Some(self.loc()),
                })
                .near_loc(self),
            ],
            self,
            "Port construction",
        );

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::ConstructTuple,
                operands: vec![lname.near_loc(self), rname.near_loc(self)],
                ty: self_type,
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_undef(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        _args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        let width = self_type.size();

        result.push_primary(
            mir::Statement::Constant(
                ValueName::Expr(self.id).at_loc(self),
                self_type,
                ConstantValue::Undef(width),
            )
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_concat(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let arg0_type = ctx
            .types
            .concrete_type_of(args[0].value, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();
        let arg1_type = ctx
            .types
            .concrete_type_of(args[1].value, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        if self_type.size() != arg0_type.size() + arg1_type.size() {
            Err(Diagnostic::bug(
                self_type.size().at_loc(self),
                format!(
                    "Concatenation produces {result} bits, expected {expected}",
                    expected = arg0_type.size() + arg1_type.size()
                ),
            ))
        } else {
            result.push_primary(
                mir::Statement::Binding(mir::Binding {
                    name: self.variable(ctx)?,
                    operator: mir::Operator::Concat,
                    operands: vec![args[0].value.variable(ctx)?, args[1].value.variable(ctx)?],
                    ty: self_type,
                    loc: Some(path.loc()),
                })
                .at_loc(self),
                self,
            );

            Ok(result)
        }
    }

    fn handle_reduce_and(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::ReduceAnd,
                operands: vec![args[0].value.variable(ctx)?],
                ty: self_type,
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_reduce_or(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::ReduceOr,
                operands: vec![args[0].value.variable(ctx)?],
                ty: self_type,
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_reduce_xor(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::ReduceXor,
                operands: vec![args[0].value.variable(ctx)?],
                ty: self_type,
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_comb_div(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        let operator = match self_type {
            mir::types::Type::Int(_) => mir::Operator::Div,
            mir::types::Type::UInt(_) => mir::Operator::UnsignedDiv,
            other => {
                return Err(Diagnostic::bug(
                    self,
                    format!("Inferred non-integer type ({other}) for division operand"),
                ));
            }
        };

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator,
                operands: vec![args[0].value.variable(ctx)?, args[1].value.variable(ctx)?],
                ty: self_type,
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_comb_mod(
        &self,
        _path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        let operator = match self_type {
            mir::types::Type::Int(_) => mir::Operator::Mod,
            mir::types::Type::UInt(_) => mir::Operator::UnsignedMod,
            other => {
                return Err(Diagnostic::bug(
                    self,
                    format!("Inferred non-integer type ({other}) for modulo operand"),
                ));
            }
        };

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator,
                operands: vec![args[0].value.variable(ctx)?, args[1].value.variable(ctx)?],
                ty: self_type,
                loc: Some(self.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_read_write_inout(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        if args.len() != 1 {
            diag_bail!(
                path,
                "Invalid number of arguments (expected 1, got {})",
                args.len()
            );
        }

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::ReadWriteItemsInOut(BigUint::one()),
                operands: vec![args[0].value.variable(ctx)?],
                ty: self_type,
                loc: Some(path.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }

    fn handle_read_write_items_inout(
        &self,
        path: &Loc<NameID>,
        result: StatementList,
        args: &[Argument<Expression, TypeSpec>],
        ctx: &mut Context,
    ) -> Result<StatementList> {
        let mut result = result;

        if args.len() != 1 {
            diag_bail!(
                path,
                "Invalid number of arguments (expected 1, got {})",
                args.len()
            );
        }

        let self_type = ctx
            .types
            .concrete_type_of(self, ctx.symtab.symtab(), &ctx.item_list.types)?
            .to_mir_type();

        let num_items = match self_type {
            MirType::Array { ref length, .. } => length.clone(),
            other => {
                return Err(Diagnostic::bug(
                    self,
                    format!("Inferred non-integer type ({other}) for `read_write_items_inout`"),
                ));
            }
        };

        result.push_primary(
            mir::Statement::Binding(mir::Binding {
                name: self.variable(ctx)?,
                operator: mir::Operator::ReadWriteItemsInOut(num_items),
                operands: vec![args[0].value.variable(ctx)?],
                ty: self_type,
                loc: Some(path.loc()),
            })
            .at_loc(self),
            self,
        );

        Ok(result)
    }
}

pub fn bits_str(bits: BigUint) -> String {
    format!("{} bit{}", bits, if bits == One::one() { "" } else { "s" })
}

pub struct Context<'a> {
    pub symtab: &'a FrozenSymtab,
    pub idtracker: &'a ExprIdTracker,
    pub types: &'a mut TypeState,
    pub item_list: &'a ItemList,
    pub mono_state: &'a MonoState,
    // The generic list token of the currently generated uint if it is generic, otherwise None
    pub unit_generic_list: &'a Option<GenericListToken>,
    pub subs: &'a mut Substitutions,
    pub pipeline_context: &'a mut MaybePipelineContext,
    pub self_mono_item: Option<MonoItem>,
    pub unit_kind: Loc<UnitKind>,
    pub trait_impls: &'a TraitImplList,
    pub type_ctx: &'a spade_typeinference::Context<'a>,
}

pub fn generate_unit<'a>(
    unit: &Unit,
    name: UnitName,
    types: &mut TypeState,
    type_ctx: &spade_typeinference::Context,
    symtab: &FrozenSymtab,
    idtracker: &ExprIdTracker,
    item_list: &ItemList,
    unit_generic_list: &Option<GenericListToken>,
    // Map of names generated by codegen to the original name in the source code.
    name_map: &mut BTreeMap<NameID, NameID>,
    mono_state: &MonoState,
    name_source_map: &RwLock<NameSourceMap>,
    self_mono_item: Option<MonoItem>,
    unit_kind: Loc<UnitKind>,
    opt_passes: &[&(dyn MirPass + Send + Sync)],
    trait_impls: &TraitImplList,
) -> Result<mir::Entity> {
    let mir_inputs = unit
        .head
        .inputs
        .0
        .iter()
        .zip(&unit.inputs)
        .map(
            |(
                Parameter {
                    name: _,
                    ty: type_spec,
                    no_mangle,
                    wire: _,
                    field_translator: _,
                },
                Input {
                    wire: _,
                    name: name_id,
                    ty: _,
                },
            )| {
                let name = name_id.1.tail().to_string();
                let val_name = name_id.value_name();
                let ty = types
                    .concrete_type_of_name(name_id, symtab.symtab(), &item_list.types)?
                    .to_mir_type();

                if ty.backward_size() != BigUint::zero()
                    && ty.size() != BigUint::zero()
                    && let Some(no_mangle) = no_mangle
                {
                    return Err(Diagnostic::error(
                        no_mangle,
                        "Parameters with both `inv` and non-`inv` contents cannot be #[no_mangle]",
                    )
                    .primary_label("Not allowed on mixed-direction parameters")
                    .secondary_label(type_spec, "This has both `inv` and non-`inv` components"));
                }

                name_source_map
                    .write()
                    .unwrap()
                    .insert_primary(&val_name, NameSource::Name(name_id.clone()));

                Ok(MirInput {
                    name,
                    val_name: val_name.at_loc(name_id),
                    ty,
                    no_mangle: *no_mangle,
                })
            },
        )
        .collect::<Result<_>>()?;

    let mut statements = StatementList::new();
    let subs = &mut Substitutions::new();
    let pipeline_context = &mut MaybePipelineContext::NotPipeline;

    let mut ctx = Context {
        symtab,
        idtracker,
        types,
        type_ctx,
        subs,
        item_list,
        unit_generic_list,
        mono_state,
        pipeline_context,
        self_mono_item,
        unit_kind,
        trait_impls,
    };

    if let UnitKind::Pipeline(_) = unit.head.unit_kind.inner {
        lower_pipeline(
            &unit.inputs,
            &unit.body,
            &mut statements,
            &mut ctx,
            name_map,
            unit.head.is_nonstatic_method,
        )?;
    }

    statements.append(unit.body.lower(&mut ctx)?);

    let output_t = ctx
        .types
        .concrete_type_of(&unit.body, ctx.symtab.symtab(), &item_list.types)?
        .to_mir_type();

    linear_check::check_linear_types(
        &unit.inputs,
        &unit.body,
        ctx.types,
        ctx.symtab.symtab(),
        &item_list.types,
    )?;

    let mut local_passes = opt_passes.to_vec();
    let mut verilog_attr_groups = vec![];
    let pass_impls = spade_mir::passes::mir_passes();
    let mut inline = false;
    unit.attributes.lower(&mut |attr| match &attr.inner {
        Attribute::Optimize { passes: new_passes } => {
            for new_pass in new_passes {
                if let Some(pass) = pass_impls.get(new_pass.inner.as_str()) {
                    local_passes.push(pass.as_ref());
                } else {
                    Err(Diagnostic::error(
                        new_pass,
                        format!("There is no optimization pass named {new_pass}"),
                    )
                    .primary_label("No such pass"))?;
                }
            }
            Ok(())
        }
        Attribute::VerilogAttrs { entries } => {
            let group = entries
                .iter()
                .map(|(key, value)| {
                    let key = key.inner.to_string();
                    let value = value.clone().map(|v| v.inner);
                    (key, value)
                })
                .collect();

            verilog_attr_groups.push(group);
            Ok(())
        }
        Attribute::Inline => {
            inline = true;
            Ok(())
        }
        Attribute::Fsm { .. } => Err(attr.report_unused("unit")),
    })?;

    let mut statements = statements.to_vec(&mut *name_source_map.write().unwrap());

    for pass in local_passes.iter().chain(opt_passes) {
        statements = pass.transform_statements(&statements, ctx.idtracker);
    }

    Ok(mir::Entity {
        name: name.as_mir(),
        inputs: mir_inputs,
        output: unit.body.variable(&ctx)?,
        output_type: output_t,
        verilog_attr_groups,
        statements,
        inline,
    })
}
