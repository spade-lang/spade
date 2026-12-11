use num::BigUint;
use rustc_hash::FxHashMap as HashMap;
use spade_common::location_info::{Loc, WithLocation};

use crate::{Binding, MemoryPort, Operator, Statement, ValueName};

use super::MirPass;

pub struct DeduplicateMutWires {}

impl MirPass for DeduplicateMutWires {
    fn name(&self) -> &'static str {
        "DeduplicateMutWires"
    }

    fn transform_statements(
        &self,
        stmts: &[Loc<Statement>],
        _expr_idtracker: &spade_common::id_tracker::ExprIdTracker,
    ) -> Vec<Loc<Statement>> {
        replace_duplicate_mut_wires(stmts)
    }
}

fn recursive_lookup(
    map: &HashMap<Loc<ValueName>, Loc<ValueName>>,
    name: Loc<ValueName>,
) -> Option<Loc<ValueName>> {
    if let n @ Some(next) = map.get(&name) {
        if let Some(deeper) = recursive_lookup(map, next.clone()) {
            Some(deeper)
        } else {
            n.cloned()
        }
    } else {
        None
    }
}

fn op_needs_deduplication(op: &Operator) -> bool {
    match op {
        Operator::IndexArray
        | Operator::Alias
        | Operator::IndexMemory
        | Operator::RangeIndexArray { .. }
        | Operator::RangeIndexBits { .. }
        | Operator::ConstructTuple
        | Operator::ConstructCopyView
        | Operator::IsEnumVariant { .. }
        | Operator::EnumMember { .. }
        | Operator::Select
        | Operator::IndexTuple(_) => true,

        Operator::Add
        | Operator::UnsignedAdd
        | Operator::Sub
        | Operator::UnsignedSub
        | Operator::Mul
        | Operator::UnsignedMul
        | Operator::Div
        | Operator::UnsignedDiv
        | Operator::Mod
        | Operator::UnsignedMod
        | Operator::Eq
        | Operator::NotEq
        | Operator::Gt
        | Operator::UnsignedGt
        | Operator::Lt
        | Operator::UnsignedLt
        | Operator::Ge
        | Operator::UnsignedGe
        | Operator::Le
        | Operator::UnsignedLe
        | Operator::LeftShift
        | Operator::UnsignedLeftShift
        | Operator::RightShift
        | Operator::UnsignedRightShift
        | Operator::LogicalAnd
        | Operator::LogicalOr
        | Operator::LogicalXor
        | Operator::LogicalNot
        | Operator::BitwiseAnd
        | Operator::BitwiseOr
        | Operator::BitwiseXor
        | Operator::ReduceAnd
        | Operator::ReduceOr
        | Operator::ReduceXor
        | Operator::USub
        | Operator::Not
        | Operator::ReadWriteItemsInOut(_)
        | Operator::BitwiseNot
        | Operator::DivPow2
        | Operator::SignExtend
        | Operator::ZeroExtend
        | Operator::Truncate
        | Operator::Concat
        | Operator::Match
        | Operator::ConstructArray
        | Operator::DeclClockedMemory { .. }
        | Operator::FlipPort
        | Operator::Instance { .. }
        | Operator::BlackBoxAlias
        | Operator::Inspect
        | Operator::ConstructEnum { .. }
        | Operator::Nop => false,
    }
}

fn replace_duplicate_mut_wires(stmts: &[Loc<Statement>]) -> Vec<Loc<Statement>> {
    let mut seen_statements: HashMap<
        (&Operator, &Vec<Loc<ValueName>>, &crate::types::Type),
        ValueName,
    > = HashMap::default();
    let mut replaced_names = HashMap::default();

    for stmt in stmts {
        match &stmt.inner {
            Statement::Binding(Binding {
                name,
                operator,
                operands,
                ty,
                loc: _,
            }) => {
                // We're only interested in mut wires
                if ty.backward_size() != BigUint::ZERO
                    && op_needs_deduplication(operator)
                    && let Some(prev_name) = seen_statements.get(&(operator, operands, ty))
                {
                    replaced_names.insert(
                        name.clone(),
                        recursive_lookup(&replaced_names, prev_name.clone().at_loc(stmt))
                            .unwrap_or(prev_name.clone().at_loc(stmt)),
                    );
                }
                seen_statements.insert((operator, operands, ty), name.inner.clone());
            }
            Statement::Register(_) => {
                // Empty, registers cannot contain inv wires
            }
            Statement::Memory { .. } => {}
            Statement::Constant(_, _, _)
            | Statement::Assert(_)
            | Statement::Set { .. }
            | Statement::Seal { .. }
            | Statement::Error => {}
        }
    }

    let get_replacement = |v: Loc<ValueName>| replaced_names.get(&v).cloned().unwrap_or(v);

    let iter_result = stmts
        .iter()
        .filter_map(|stmt| {
            match stmt.inner.clone() {
                Statement::Binding(Binding {
                    name,
                    operator,
                    operands,
                    ty,
                    loc,
                }) => {
                    if replaced_names.contains_key(&name.clone().nowhere()) {
                        None
                    } else {
                        Some(Statement::Binding(Binding {
                            name,
                            operator,
                            operands: operands.into_iter().map(get_replacement).collect(),
                            ty,
                            loc,
                        }))
                    }
                }
                Statement::Memory {
                    storage,
                    ty,
                    initial,
                    ports,
                } => {
                    // Initial values cannot contain inv wires
                    Some(Statement::Memory {
                        storage,
                        ty,
                        initial,
                        ports: ports
                            .into_iter()
                            .map(
                                |MemoryPort {
                                     clock,
                                     name,
                                     ty,
                                     kind,
                                 }| MemoryPort {
                                    clock: clock.map(|clock| get_replacement(clock)),
                                    name: get_replacement(name),
                                    ty,
                                    kind,
                                },
                            )
                            .collect(),
                    })
                }
                // Unchanged things since they don't consume nor create mut wires
                s @ Statement::Register(_)
                | s @ Statement::Constant(_, _, _)
                | s @ Statement::Error
                | s @ Statement::Seal { .. }
                | s @ Statement::Assert(_) => Some(s),
                Statement::Set { target, value } => {
                    // If we replaced an inv wire with another, the other one is going to do
                    // the assignment. Doing it here is going to cause issues
                    if replaced_names.contains_key(&target) {
                        None
                    } else {
                        Some(Statement::Set { target, value })
                    }
                }
            }
            .map(|s| s.at_loc(stmt))
        })
        .collect::<Vec<_>>();

    if !replaced_names.is_empty() {
        replace_duplicate_mut_wires(&iter_result)
    } else {
        iter_result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{self as spade_mir, assert_same_mir, entity, types::Type};
    use colored::Colorize;
    use spade_common::id_tracker::ExprIdTracker;

    #[test]
    fn deduplicate_pass_works() {
        // For now, it doesn't matter that this is riddled with type errors :)
        let input = entity! {&["name"]; (
                "c", n(0, "c"), Type::Bool,
                "a", n(1, "a"), Type::int(16),
                "b", n(2, "b"), Type::int(16)
            ) -> Type::int(16); {
                // These should not be deduplicated since they have zero backward size
                (e(0); Type::int(16); Select; n(0, "c"), n(1, "a"), n(2, "b"));
                (e(1); Type::int(16); Select; n(0, "c"), n(1, "a"), n(2, "b"));

                // These should be deduplicated since they have non-zero backward size
                (e(1); Type::backward(Type::int(16)); Select; n(0, "c"), n(1, "a"), n(2, "b"));
                (e(2); Type::backward(Type::int(16)); Select; n(0, "c"), n(1, "a"), n(2, "b"));

                // Users have the relevant thing removed
                (e(3); Type::int(16); Sub; e(1));
                (e(4); Type::int(16); Sub; e(2));

                // Recursive replacement once the above have been resolved
                (e(11); Type::backward(Type::int(16)); Select; n(0, "c"), n(1, "a"), e(1));
                (e(12); Type::backward(Type::int(16)); Select; n(0, "c"), n(1, "a"), e(2));

                (e(13); Type::int(16); Sub; e(11));
                (e(14); Type::int(16); Sub; e(12));

                // NOPs should not be replaced
                (e(21); Type::backward(Type::int(16)); Nop; );
                (e(22); Type::backward(Type::int(16)); Nop; );

                (e(13); Type::int(16); Sub; e(21));
                (e(14); Type::int(16); Sub; e(22));
            } => e(0)
        };
        let expected = entity! {&["name"]; (
                "c", n(0, "c"), Type::Bool,
                "a", n(1, "a"), Type::int(16),
                "b", n(2, "b"), Type::int(16)
            ) -> Type::int(16); {
                // These should not be deduplicated since they have zero backward size
                (e(0); Type::int(16); Select; n(0, "c"), n(1, "a"), n(2, "b"));
                (e(1); Type::int(16); Select; n(0, "c"), n(1, "a"), n(2, "b"));

                // These should be deduplicated since they have non-zero backward size
                (e(1); Type::backward(Type::int(16)); Select; n(0, "c"), n(1, "a"), n(2, "b"));

                // Users have the relevant thing removed
                (e(3); Type::int(16); Sub; e(1));
                (e(4); Type::int(16); Sub; e(1));

                // Recursive replacement once the above have been resolved
                (e(11); Type::backward(Type::int(16)); Select; n(0, "c"), n(1, "a"), e(1));

                (e(13); Type::int(16); Sub; e(11));
                (e(14); Type::int(16); Sub; e(11));

                // NOPs should not be replaced
                (e(21); Type::backward(Type::int(16)); Nop; );
                (e(22); Type::backward(Type::int(16)); Nop; );

                (e(13); Type::int(16); Sub; e(21));
                (e(14); Type::int(16); Sub; e(22));
            } => e(0)
        };

        let mut deduplicated = input.clone();
        deduplicated.statements =
            DeduplicateMutWires {}.transform_statements(&input.statements, &ExprIdTracker::new());

        assert_same_mir!(&expected, &deduplicated);
    }
}
