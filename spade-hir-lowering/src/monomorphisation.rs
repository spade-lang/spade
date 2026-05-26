use std::collections::{BTreeMap, VecDeque};
use std::panic::{self, set_hook};
use std::sync::atomic::{AtomicBool, AtomicU64};
use std::sync::{Arc, Mutex, RwLock};

use itertools::Itertools;
use mir::passes::MirPass;
use rustc_hash::FxHashMap as HashMap;
use spade_common::location_info::Loc;
use spade_common::{id_tracker::ExprIdTracker, location_info::WithLocation, name::NameID};
use spade_diagnostics::codespan::Span;
use spade_diagnostics::diagnostic::{Message, Subdiagnostic};
use spade_diagnostics::{Diagnostic, diag_anyhow};
use spade_hir::Unit;
use spade_hir::pretty_print::PrettyPrint;
use spade_hir::{ExecutableItem, ItemList, UnitName, symbol_table::FrozenSymtab};
use spade_mir as mir;
use spade_typeinference::equation::KnownTypeVar;
use spade_typeinference::error::UnificationErrorExt;
use spade_typeinference::traits::TraitImplList;
use spade_typeinference::{GenericListToken, HasType, TypeState};

use crate::error::Result;
use crate::generate_unit;
use crate::name_map::NameSourceMap;
use crate::passes::disallow_inout_bindings::InOutChecks;
use crate::passes::disallow_zero_size::DisallowZeroSize;
use crate::passes::flatten_regs::FlattenRegs;
use crate::passes::lower_gen_expr::LowerGenExpr;
use crate::passes::lower_lambda_defs::{LambdaReplacement, LowerLambdaDefs};
use crate::passes::lower_methods::LowerMethods;
use crate::passes::pass::Passable;

/// An item to be monomorphised
#[derive(Clone, Hash, PartialEq, Eq)]
pub struct MonoItem {
    /// The name of the original item which this is a monomorphised version of
    pub source_name: Loc<NameID>,
    /// The new name of the new item
    pub new_name: UnitName,
    /// The types to replace the generic types in the item. Positional replacement.
    /// These are TypeVars which have to be fully known
    pub params: Vec<KnownTypeVar>,
}

impl MonoItem {
    fn key(&self) -> MonoKey {
        MonoKey {
            span: self.source_name.span,
            source_name: self.source_name.clone(),
            params: self.params.clone(),
        }
    }
}

/// Used to get deterministic ordering of units in the output, primarily to simplify
/// MIR testing
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MonoKey {
    source_name: Loc<NameID>,
    params: Vec<KnownTypeVar>,
    span: Span,
}

pub struct MonoStateInner {
    /// List of mono items left to compile
    to_compile: VecDeque<MonoItem>,
    /// Mapping between items with types specified and names
    translation: BTreeMap<(NameID, Vec<KnownTypeVar>), NameID>,
    /// Locations in the code where compilation of the Mono item was requested. None
    /// if this is non-generic
    request_points: HashMap<MonoItem, Option<(MonoItem, Loc<()>)>>,
}

pub struct MonoState {
    inner: Mutex<MonoStateInner>,

    /// The number of units we have asked to compile but not finished compiling. Used
    /// to ensure that we compile everything and don't exit the queue thread early
    remaining_units: AtomicU64,
}

impl Default for MonoState {
    fn default() -> Self {
        Self::new()
    }
}

impl MonoState {
    pub fn new() -> MonoState {
        let inner = MonoStateInner {
            to_compile: VecDeque::new(),
            translation: BTreeMap::new(),
            request_points: HashMap::default(),
        };

        MonoState {
            inner: Mutex::new(inner),
            remaining_units: AtomicU64::new(0),
        }
    }

    /// Request compilation of a unit with the specified type parameters, returning the name of the
    /// unit which will be compiled with these parameters. It is up to the caller of this
    /// function to ensure that the type params are valid for this item.
    pub fn request_compilation(
        &self,
        source_name: UnitName,
        reuse_nameid: bool,
        params: Vec<KnownTypeVar>,
        symtab: &FrozenSymtab,
        request_point: Option<(MonoItem, Loc<()>)>,
    ) -> NameID {
        let mut inner = self.inner.lock().unwrap();

        match inner
            .translation
            .get(&(source_name.name_id().inner.clone(), params.clone()))
        {
            Some(prev) => prev.clone(),
            None => {
                let new_name = if reuse_nameid {
                    source_name.name_id().inner.clone()
                } else {
                    symtab.new_name(source_name.name_id().1.clone())
                };

                // Wrap the new name in a UnitName to match the source. Previous steps
                // ensure that the unit name is general enough to not cause name collisions
                let new_unit_name = match &source_name {
                    UnitName::WithID(_) => UnitName::WithID(new_name.clone().nowhere()),
                    UnitName::FullPath(_) => UnitName::FullPath(new_name.clone().nowhere()),
                    UnitName::Unmangled(source, _) => {
                        UnitName::Unmangled(source.clone(), new_name.clone().nowhere())
                    }
                };

                let item = MonoItem {
                    source_name: source_name.name_id().clone(),
                    new_name: new_unit_name,
                    params: params.clone(),
                };
                inner.request_points.insert(item.clone(), request_point);

                inner.translation.insert(
                    (source_name.name_id().inner.clone(), params.clone()),
                    new_name.clone(),
                );
                inner.to_compile.push_back(item);

                self.remaining_units
                    .fetch_add(1, std::sync::atomic::Ordering::SeqCst);

                new_name
            }
        }
    }

    fn next_target(&self, panic_marker: &AtomicBool) -> Option<MonoItem> {
        loop {
            let next = self.inner.lock().unwrap().to_compile.pop_front();
            if let Some(result) = next {
                return Some(result);
            } else {
                match rayon::yield_now() {
                    Some(rayon::Yield::Idle) => {
                        if self
                            .remaining_units
                            .load(std::sync::atomic::Ordering::SeqCst)
                            == 0
                            || panic_marker.load(std::sync::atomic::Ordering::SeqCst)
                        {
                            break None;
                        }
                    }
                    Some(rayon::Yield::Executed) => {}
                    None => {
                        println!("next_target was called without a thread pool");
                        break None;
                    }
                }
            }
        }
    }

    fn add_mono_traceback(&self, mut diagnostic: Diagnostic, item: &MonoItem) -> Diagnostic {
        let tb = self.get_mono_traceback(item);
        for (loc, message) in tb {
            diagnostic = diagnostic.subdiagnostic(Subdiagnostic::TemplateTraceback {
                span: loc.into(),
                message: Message::from(message),
            });
        }

        diagnostic
    }

    pub fn get_mono_traceback(&self, item: &MonoItem) -> Vec<(Loc<()>, String)> {
        let parent = self
            .inner
            .lock()
            .unwrap()
            .request_points
            .get(item)
            .and_then(|x| x.clone());
        if let Some((next_parent, loc)) = parent {
            let generic_params = item.params.iter().map(|p| format!("{p}")).join(", ");

            let mut result = vec![(loc, format!("{}<{}>", item.source_name, generic_params))];

            result.extend(self.get_mono_traceback(&next_parent));

            result
        } else {
            vec![]
        }
    }
}

#[derive(Clone)]
pub struct MirOutput {
    pub mir: mir::Entity,
    pub type_state: TypeState,
    /// Mapping between new names for registers and their previous value. Used
    /// to add type information for registers generated by pipelines
    pub reg_name_map: BTreeMap<NameID, NameID>,

    pub mono_traceback: Vec<(Loc<()>, String)>,
}

type BodyReplacements = HashMap<(NameID, Vec<KnownTypeVar>), LambdaReplacement>;

pub fn compile_items(
    items: &BTreeMap<&NameID, (&ExecutableItem, TypeState)>,
    symtab: &FrozenSymtab,
    idtracker: &Arc<ExprIdTracker>,
    name_source_map: &Arc<RwLock<NameSourceMap>>,
    item_list: &ItemList,
    opt_passes: &[&(dyn MirPass + Send + Sync)],
    impl_type_state: &TypeState,
    trait_impls: &TraitImplList,
) -> Vec<Result<MirOutput>> {
    // Build a map of items to use for compilation later. Also push all non
    // generic items to the compilation queue

    let state = Arc::new(MonoState::new());

    for (item, _) in items.values() {
        match item {
            ExecutableItem::Unit(u) => {
                if u.head.get_type_params().is_empty() {
                    state.request_compilation(u.name.clone(), true, vec![], symtab, None);
                }
            }
            ExecutableItem::StructInstance => {}
            ExecutableItem::EnumInstance { .. } => {}
            ExecutableItem::IntrinsicUnit(_, _) => {}
            ExecutableItem::ExternUnit(_, _) => {}
        }
    }

    let body_replacements: Arc<RwLock<BodyReplacements>> =
        Arc::new(RwLock::new(HashMap::default()));

    let result = Arc::new(RwLock::new(vec![]));
    {
        let result = Arc::clone(&result);
        let state = Arc::clone(&state);
        let panic_marker = Arc::new(AtomicBool::new(false));

        // Because we're doing DIY multithreading with rayon here, and because rayon only
        // panics once all threads have executed, we have to do some panic hook wrangling here, yeehaw
        let old_hook = panic::take_hook();
        {
            let panic_marker = Arc::clone(&panic_marker);
            set_hook(Box::new(move |p| {
                panic_marker.store(true, std::sync::atomic::Ordering::SeqCst);
                old_hook(p)
            }));
        }

        rayon::scope_fifo(move |s| {
            while let Some(item) = state.next_target(&panic_marker) {
                let state = Arc::clone(&state);
                let name_source_map = Arc::clone(name_source_map);
                let result = Arc::clone(&result);
                let idtracker = Arc::clone(idtracker);
                let body_replacements = Arc::clone(&body_replacements);

                s.spawn_fifo(move |_s| {
                    let key = item.key();

                    let local = monomorphize_item(
                        item,
                        items,
                        body_replacements,
                        &idtracker,
                        &state,
                        symtab,
                        item_list,
                        impl_type_state,
                        &name_source_map,
                        opt_passes,
                        trait_impls,
                    );

                    state
                        .remaining_units
                        .fetch_sub(1, std::sync::atomic::Ordering::SeqCst);

                    match local {
                        Ok(Some(u)) => result.write().unwrap().push((key, Ok(u))),
                        Ok(None) => {}
                        Err(errs) => result
                            .write()
                            .unwrap()
                            .extend(errs.into_iter().map(|e| (key.clone(), Err(e)))),
                    }
                });
            }
        });
    }
    let mut result = result.write().unwrap();
    let result = std::mem::take(&mut *result);
    result
        .into_iter()
        .sorted_by_key(|(k, _)| k.clone())
        .map(|(_, v)| v)
        .collect::<Vec<_>>()
}

fn monomorphize_item(
    item: MonoItem,
    items: &BTreeMap<&NameID, (&ExecutableItem, TypeState)>,
    body_replacements: Arc<RwLock<BodyReplacements>>,
    idtracker: &Arc<ExprIdTracker>,
    state: &Arc<MonoState>,
    symtab: &FrozenSymtab,
    item_list: &ItemList,
    impl_type_state: &TypeState,
    name_source_map: &Arc<RwLock<NameSourceMap>>,
    opt_passes: &[&(dyn MirPass + Send + Sync)],
    trait_impls: &TraitImplList,
) -> std::result::Result<Option<MirOutput>, Vec<Diagnostic>> {
    let original_item = items.get(&item.source_name.inner);

    let mut reg_name_map = BTreeMap::new();
    let unit;
    match original_item {
        Some((ExecutableItem::Unit(u), old_type_state)) => {
            let type_ctx = &spade_typeinference::Context {
                symtab: symtab.symtab(),
                items: item_list,
                trait_impls,
            };

            let (u, mut preprocessor) = if let Some(replacement) = body_replacements
                .write()
                .unwrap()
                .remove(&(u.name.name_id().inner.clone(), item.params.clone()))
            {
                let new_unit = match replacement.replace_in(u.clone(), idtracker) {
                    Ok(u) => {
                        unit = u;
                        &unit
                    }
                    Err(e) => return Err(vec![state.add_mono_traceback(e, &item)]),
                };

                (
                    new_unit,
                    Some(
                        move |type_state: &mut TypeState,
                              unit: &Loc<Unit>,
                              generic_list: &GenericListToken,
                              ctx: &spade_typeinference::Context|
                              -> Result<_> {
                            let gl = type_state
                                .get_generic_list(generic_list)
                                .ok_or_else(|| diag_anyhow!(unit, "Did not have a generic list"))?
                                .clone();
                            for (i, (_, ty)) in replacement.arguments.into_iter().enumerate() {
                                let old_ty = *gl
                                    .get(&unit.head.get_type_params()[i].name)
                                    .ok_or_else(|| {
                                        diag_anyhow!(unit, "Did not have an entry for argument {i}")
                                    })?;

                                ty.insert(type_state)
                                    .unify_with(&old_ty, type_state)
                                    .commit(type_state, ctx)
                                    .into_default_diagnostic(unit, type_state)?;
                            }

                            Ok(())
                        },
                    ),
                )
            } else {
                (u, None)
            };

            // If the unit is generic, we're going to re-do type inference from scratch
            // with the known types from the outer context
            let (mut type_state, generic_list_token) = if !u.head.get_type_params().is_empty() {
                let mut type_state = impl_type_state.create_child();

                let preprocessor = preprocessor.take();
                let u = &u;
                let item = &item;
                let revisit_result = type_state.visit_unit_with_preprocessing(
                    u,
                    move |type_state, unit, generic_list, ctx| {
                        let gl = type_state
                            .get_generic_list(generic_list)
                            .ok_or_else(|| diag_anyhow!(unit, "Did not have a generic list"))?
                            .clone();

                        let generic_map = u
                            .head
                            .get_type_params()
                            .iter()
                            .zip(item.params.iter())
                            .map(|(param, outer_var)| (param.name.clone(), outer_var.clone()))
                            .collect::<Vec<_>>();

                        for (name, outer_var) in generic_map {
                            let inner_var = gl.get(&name).ok_or_else(|| {
                                diag_anyhow!(
                                    name.loc(),
                                    "Did not find a generic type for {}",
                                    name.pretty_print()
                                )
                            })?;

                            let outer_var = outer_var.insert(type_state);
                            type_state
                                .unify(&inner_var.clone(), &outer_var, ctx)
                                .into_default_diagnostic(name.loc(), type_state)?;
                        }

                        if let Some(preprocessor) = preprocessor {
                            preprocessor(type_state, unit, generic_list, ctx)?;
                        }

                        Ok(())
                    },
                    type_ctx,
                );

                type_state.emit_trace_if_enabled(
                    || {
                        println!("After mono of {} with {:?}", u.inner.name, item.params);
                    },
                    &u.name,
                );

                let mut errors = vec![];
                for diag in type_state.owned.diags.drain() {
                    errors.push(state.add_mono_traceback(diag, item));
                }

                match revisit_result {
                    Ok(_) => {}
                    Err(e) => {
                        errors.push(state.add_mono_traceback(e, item));
                    }
                }

                if !errors.is_empty() {
                    return Err(errors);
                }

                let tok = Some(GenericListToken::Definition(u.name.name_id().inner.clone()));

                (type_state, tok)
            } else {
                (old_type_state.clone(), None)
            };

            // Apply passes to the type checked module
            let mut u = u.clone();

            macro_rules! run_pass (
                ($pass:expr) => {
                    let pass_result = u.apply(&mut $pass);
                    if let Err(e) = pass_result {
                        return Err(vec![e]);
                    }
                };
            );

            run_pass!(LowerLambdaDefs {
                type_state: &mut type_state,
                idtracker,
                replacements: body_replacements,
            });
            run_pass!(FlattenRegs {
                type_state: &type_state,
                items: item_list,
                symtab,
            });
            run_pass!(LowerMethods {
                type_state: &mut type_state,
                items: item_list,
                symtab,
                impls: trait_impls,
                idtracker,
            });
            run_pass!(LowerGenExpr {
                type_state: &type_state,
                items: item_list,
                symtab,
                allowed_ids: Default::default(),
            });
            run_pass!(InOutChecks {
                type_state: &type_state,
                items: item_list,
                symtab,
            });
            run_pass!(DisallowZeroSize {
                type_state: &type_state,
                items: item_list,
                symtab,
            });

            let mut errors = vec![];
            for diag in type_state.owned.diags.drain() {
                errors.push(state.add_mono_traceback(diag, &item));
            }

            if !errors.is_empty() {
                return Err(errors);
            }

            let self_mono_item = Some(item.clone());
            let out = generate_unit(
                &u.inner,
                item.new_name.clone(),
                &mut type_state,
                type_ctx,
                symtab,
                idtracker,
                item_list,
                &generic_list_token,
                &mut reg_name_map,
                state,
                name_source_map,
                self_mono_item,
                u.head.unit_kind.clone(),
                opt_passes,
                trait_impls,
            )
            .map_err(|e| vec![state.add_mono_traceback(e, &item)])
            .map(|mir| MirOutput {
                mir,
                type_state,
                reg_name_map,
                mono_traceback: state.get_mono_traceback(&item)
            });
            out.map(Some)
        }
        Some((ExecutableItem::StructInstance, _)) => {
            panic!("Requesting compilation of struct instance as module")
        }
        Some((ExecutableItem::EnumInstance { .. }, _)) => {
            panic!("Requesting compilation of enum instance as module")
        }
        Some((ExecutableItem::IntrinsicUnit(_, _), _)) => {
            panic!("Requesting compilation of intrinsic unit")
        }
        Some((ExecutableItem::ExternUnit(_, _), _)) => {
            panic!("Requesting compilation of extern unit")
        }
        None => Ok(None),
    }
}
