use std::collections::BTreeMap;
use std::rc::Rc;

use spade_common::id_tracker::{ExprIdTracker, NameIdTracker};
use spade_common::location_info::{Loc, WithLocation};
use spade_common::name::{NameID, Path};
use spade_diagnostics::diag_anyhow;
use spade_mir::types::Type;
use spade_mir::{Binding, MemoryPort, Operator, Register, Statement, UnitName, ValueName};
use spade_typeinference::equation::{KnownTypeVar, TypedExpression};
use spade_typeinference::{HasType, TypeState};

use crate::Result;
use crate::monomorphisation::MirOutput;

#[derive(Clone)]
enum InlinedStatements<'a> {
    Normal(Vec<&'a Loc<Statement>>),
    InlinedCall {
        outer_output_name: &'a Loc<ValueName>,
        inner_output_name: &'a Loc<ValueName>,
        ty: &'a Type,
        loc: Loc<()>,
        target: InlinedEntity<'a>,
        name_map: Rc<BTreeMap<Loc<ValueName>, Loc<ValueName>>>,
        input_expr_map: Rc<Vec<(Loc<ValueName>, Loc<ValueName>)>>,
        type_map: Rc<Vec<(Loc<ValueName>, KnownTypeVar)>>,
    },
}

impl<'a> InlinedStatements<'a> {
    fn finalize(
        &self,
        name_map: &BTreeMap<Loc<ValueName>, Loc<ValueName>>,
        idtracker: &ExprIdTracker,
        type_state: &mut TypeState,
        new_statements: &mut Vec<Loc<Statement>>,
        nameidtracker: &NameIdTracker,
    ) -> Result<()> {
        let get_final_name = |source_name| name_map.get(source_name).unwrap_or(source_name).clone();
        match self {
            InlinedStatements::Normal(stmts) => {
                new_statements.reserve(stmts.len());
                for stmt in stmts {
                    let new = match &stmt.inner {
                        Statement::Error => Statement::Error,
                        Statement::Binding(binding) => Statement::Binding(Binding {
                            name: get_final_name(&binding.name),
                            operator: binding.operator.clone(),
                            operands: binding.operands.iter().map(&get_final_name).collect(),
                            ty: binding.ty.clone(),
                            loc: binding.loc,
                        }),
                        Statement::Register(reg) => Statement::Register(Register {
                            name: get_final_name(&reg.name),
                            ty: reg.ty.clone(),
                            clock: get_final_name(&reg.clock),
                            reset: reg
                                .reset
                                .as_ref()
                                .map(|(trig, val)| (get_final_name(trig), get_final_name(val))),
                            initial: reg.initial.clone(),
                            value: get_final_name(&reg.value),
                            loc: reg.loc,
                        }),
                        Statement::Constant(value_name, ty, constant_value) => Statement::Constant(
                            get_final_name(value_name),
                            ty.clone(),
                            constant_value.clone(),
                        ),
                        Statement::Assert(val) => Statement::Assert(get_final_name(val)),
                        Statement::Memory {
                            storage,
                            ty,
                            initial,
                            ports,
                        } => Statement::Memory {
                            storage: get_final_name(storage),
                            ty: ty.clone(),
                            initial: initial.clone(),
                            ports: ports
                                .into_iter()
                                .map(
                                    |MemoryPort {
                                         clock,
                                         name,
                                         ty,
                                         kind,
                                     }| {
                                        MemoryPort {
                                            clock: clock
                                                .as_ref()
                                                .map(|clock| get_final_name(clock)),
                                            name: get_final_name(name),
                                            ty: ty.clone(),
                                            kind: kind.clone(),
                                        }
                                    },
                                )
                                .collect(),
                        },
                        Statement::Set { target, value } => Statement::Set {
                            target: get_final_name(target),
                            value: get_final_name(value),
                        },
                        Statement::Seal { name, ty, variant } => Statement::Seal {
                            name: get_final_name(name),
                            ty: ty.clone(),
                            variant: *variant,
                        },
                    };
                    new_statements.push(new.at_loc(stmt));
                }
                Ok(())
            }
            InlinedStatements::InlinedCall {
                outer_output_name,
                inner_output_name,
                type_map,
                ty,
                loc,
                target,
                input_expr_map,
                name_map: target_name_map,
            } => {
                let new_name_map = target_name_map
                    .keys()
                    .chain(name_map.keys())
                    .chain(type_map.iter().map(|(n, _)| n))
                    .map(|k| {
                        let new_name = match &k.inner {
                            ValueName::Named(_, name, value_name_source) => ValueName::Named(
                                nameidtracker.next(),
                                name.clone(),
                                value_name_source.clone(),
                            )
                            .at_loc(k),
                            ValueName::Expr(_) => ValueName::Expr(idtracker.next()).at_loc(k),
                        };
                        (k.clone(), new_name)
                    })
                    .chain(
                        input_expr_map
                            .iter()
                            .map(|(from, to)| (from.clone(), get_final_name(to))),
                    )
                    .collect::<BTreeMap<_, _>>();

                for (dest, source_ty) in type_map.iter() {
                    let dest = new_name_map.get(dest).unwrap_or(dest);
                    let dest_type = match &dest.inner {
                        ValueName::Named(id, name, _) => {
                            // NOTE: The name here is somewhat artificial, but since we only do actual
                            // comparison based on the ID, it is fine
                            TypedExpression::Name(NameID(*id, Path::from_strs(&[name])))
                        }
                        ValueName::Expr(expr_id) => TypedExpression::Id(*expr_id),
                    };

                    let tvar = source_ty.insert(type_state);
                    type_state.add_equation(dest_type.clone(), tvar);
                }

                let result_binding = Statement::Binding(Binding {
                    name: name_map
                        .get(outer_output_name)
                        .unwrap_or(outer_output_name)
                        .clone(),
                    operator: Operator::Alias,
                    operands: vec![
                        new_name_map
                            .get(inner_output_name)
                            .ok_or_else(|| {
                                diag_anyhow!(
                                    *loc,
                                    "Did not find the output in an entity being inlined"
                                )
                            })?
                            .clone(),
                    ],
                    ty: (*ty).clone(),
                    loc: Some(*loc),
                })
                .at_loc(loc);

                for stmts in &target.statements {
                    stmts.finalize(
                        &new_name_map,
                        idtracker,
                        type_state,
                        new_statements,
                        nameidtracker,
                    )?;
                }
                new_statements.push(result_binding);

                Ok(())
            }
        }
    }
}

#[derive(Clone)]
struct InlinedEntity<'a> {
    base_entity: &'a MirOutput,
    statements: Vec<InlinedStatements<'a>>,
}

impl<'a> InlinedEntity<'a> {
    fn finalize(
        &self,
        idtracker: &ExprIdTracker,
        nameidtracker: &NameIdTracker,
    ) -> Result<MirOutput> {
        let mut result = self.base_entity.clone();
        let mut new_statements = vec![];
        for stmt in &self.statements {
            stmt.finalize(
                &BTreeMap::new(),
                idtracker,
                &mut result.type_state,
                &mut new_statements,
                nameidtracker,
            )?;
        }
        result.mir.statements = new_statements;
        Ok(result)
    }
}

fn perform_inlining<'a>(
    target: &'a MirOutput,
    source_map: &'a BTreeMap<UnitName, MirOutput>,
    idtracker: &ExprIdTracker,
    nameidtracker: &NameIdTracker,
    cache: &'_ mut BTreeMap<UnitName, InlinedEntity<'a>>,
) -> Result<InlinedEntity<'a>> {
    if let Some(cached) = cache.get(&target.mir.name) {
        Ok(cached.clone())
    } else {
        let Some(source) = source_map.get(&target.mir.name) else {
            panic!(
                "Attempted to inline an entity which did not exist ({})",
                target.mir.name
            );
        };

        let mut stmts_iter = source.mir.statements.iter();
        let mut current_normal = vec![];
        let mut new_stmts = vec![];
        while let Some(stmt) = stmts_iter.next() {
            match &stmt.inner {
                Statement::Binding(Binding {
                    name: output_name,
                    operator:
                        Operator::Instance {
                            name: callee,
                            params: _, // Type parameters are not important for inlining
                            argument_names: _, // Argument names are also unimportant
                            loc: _,
                            verilog_attr_groups: _,
                        },
                    operands,
                    ty,
                    loc: _,
                }) => {
                    // Check if this should be inlined
                    if let Some(callee) = source_map.get(callee) {
                        if callee.mir.inline {
                            new_stmts.push(InlinedStatements::Normal(std::mem::take(
                                &mut current_normal,
                            )));

                            let input_expr_map = callee
                                .mir
                                .inputs
                                .iter()
                                .zip(operands.iter())
                                .map(|(input, operand)| (input.val_name.clone(), operand.clone()))
                                .collect::<Vec<_>>();

                            let name_generator = |current_name: &Loc<ValueName>| match &current_name
                                .inner
                            {
                                ValueName::Named(_, path, value_name_source) => ValueName::Named(
                                    nameidtracker.next(),
                                    path.clone(),
                                    value_name_source.clone(),
                                )
                                .at_loc(current_name),
                                ValueName::Expr(_) => {
                                    ValueName::Expr(idtracker.next()).at_loc(current_name)
                                }
                            };

                            // Build a map of names in the callee to new unique names in the caller
                            let inner_expr_map = callee
                                .mir
                                .statements
                                .iter()
                                .filter_map(|stmt| {
                                    match &stmt.inner {
                                    Statement::Binding(binding) => Some(vec![(
                                        binding.name.clone(),
                                        name_generator(&binding.name),
                                    )]),
                                    Statement::Register(register) => Some(vec![(
                                        register.name.clone(),
                                        name_generator(&register.name),
                                    )]),
                                    Statement::Constant(name, _, _) => {
                                        Some(vec![(name.clone(), name_generator(name))])
                                    }
                                    Statement::Memory {
                                        storage,
                                        ty: _,
                                        initial: _,
                                        ports,
                                    } => Some(
                                        ports
                                            .iter()
                                            .map(|MemoryPort{clock: _, name, ty: _, kind: _}| {
                                                (name.clone(), name_generator(name))
                                            })
                                            .chain(Some((storage.clone(), name_generator(storage))))
                                            .collect(),
                                    ),
                                    Statement::Error => None,
                                    Statement::Assert(_) => None,
                                    Statement::Set { .. } => None,
                                    Statement::Seal { .. } => None,
                                }
                                })
                                .flatten()
                                .collect::<Vec<_>>();

                            let mut type_map = vec![];
                            for (source, dest) in &inner_expr_map {
                                let source_type = match &source.inner {
                                    ValueName::Named(id, name, _) => {
                                        // NOTE: The path::from_strs here is a lie,
                                        // but we only need this for lookups so
                                        // we're fine
                                        TypedExpression::Name(NameID(*id, Path::from_strs(&[name])))
                                    }
                                    ValueName::Expr(expr_id) => TypedExpression::Id(*expr_id),
                                };

                                let source_ty =
                                    source_type.try_get_type(&callee.type_state).and_then(|ty| {
                                        ty.resolve(&callee.type_state)
                                            .into_known(&callee.type_state)
                                    });

                                if let Some(source_ty) = source_ty {
                                    type_map.push((dest.clone(), source_ty));
                                };
                            }

                            let expr_map = inner_expr_map.into_iter().collect::<BTreeMap<_, _>>();

                            let inlined_callee = perform_inlining(
                                callee,
                                source_map,
                                idtracker,
                                nameidtracker,
                                cache,
                            )?;

                            new_stmts.push(InlinedStatements::InlinedCall {
                                outer_output_name: output_name,
                                target: inlined_callee,
                                name_map: Rc::new(expr_map),
                                type_map: Rc::new(type_map),
                                inner_output_name: &callee.mir.output,
                                input_expr_map: Rc::new(input_expr_map),
                                ty,
                                loc: stmt.loc(),
                            });
                        } else {
                            current_normal.push(stmt)
                        }
                    } else {
                        current_normal.push(stmt)
                    }
                }
                _ => current_normal.push(stmt),
            }
        }
        new_stmts.push(InlinedStatements::Normal(current_normal));

        cache.insert(
            target.mir.name.clone(),
            InlinedEntity {
                base_entity: target,
                statements: new_stmts,
            },
        );
        Ok(cache.get(&target.mir.name).unwrap().clone())
    }
}

pub fn do_inlining(
    mut mir_entities: Vec<MirOutput>,
    idtracker: &ExprIdTracker,
    nameidtracker: &NameIdTracker,
) -> Result<Vec<MirOutput>> {
    let source_map = mir_entities
        .iter()
        .map(|e| (e.mir.name.clone(), e.clone()))
        .collect::<BTreeMap<_, _>>();

    let mut cache = BTreeMap::new();
    let partial = mir_entities
        .iter_mut()
        .filter(|entity| !entity.mir.inline)
        .map(|entity| perform_inlining(entity, &source_map, idtracker, nameidtracker, &mut cache))
        .collect::<Result<Vec<_>>>()?;

    partial
        .into_iter()
        .map(|inlined| inlined.finalize(idtracker, nameidtracker))
        .collect()
}
