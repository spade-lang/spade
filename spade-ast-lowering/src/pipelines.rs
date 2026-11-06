use hir::symbol_table::TypeSymbol;
use spade_ast as ast;
use spade_common::location_info::Loc;
use spade_common::location_info::WithLocation;
use spade_common::name::Path;
use spade_diagnostics::Diagnostic;
use spade_hir as hir;
use spade_types::meta_types::MetaType;

use crate::{Context, error::Result};

#[derive(Debug)]
pub struct PipelineContext {
    /// Scope of the pipeline body
    pub scope: usize,
}

pub fn visit_pipeline_statement(statement: &ast::Statement, ctx: &mut Context) -> Result<()> {
    match &statement {
        ast::Statement::Label(name) => {
            ctx.symtab.add_unique_type(
                Path::ident_with_loc(*name),
                TypeSymbol::GenericMeta(MetaType::Int).at_loc(name),
                None,
                None,
            )?;
        }
        ast::Statement::Declaration(_) => {}
        ast::Statement::Binding(_) => {}
        ast::Statement::Expression(_, _) => {}
        ast::Statement::Memory(_) => {}
        ast::Statement::PipelineRegMarker(_, _) => {}
        ast::Statement::Register(_) => {}
        ast::Statement::Assert(_) => {}
        ast::Statement::Set { .. } => {}
        ast::Statement::Type(_) => {}
    };
    Ok(())
}

pub fn perform_pipelining_tasks(
    clock_index: usize,
    arg_count: usize,
    ast_inputs: Loc<()>,
    body: &ast::Block,
    ctx: &mut Context,
) -> Result<Option<PipelineContext>> {
    let context = PipelineContext {
        scope: ctx.symtab.current_scope() + 1,
    };

    if arg_count <= clock_index {
        return Err(
            Diagnostic::error(ast_inputs, "Missing clock argument for pipeline")
                .note("All pipelines need to take at least a clock as an argument"),
        );
    }

    for statement in &body.statements {
        visit_pipeline_statement(statement, ctx)?;
    }

    Ok(Some(context))
}

/// Performs the pipelining tasks we need to do before visiting staements during
/// ast lowering. In particular, this adds type symbols for each pipeline stage
pub fn maybe_perform_pipelining_tasks(
    unit: &Loc<ast::Unit>,
    head: &Loc<hir::UnitHead>,
    ctx: &mut Context,
) -> Result<Option<PipelineContext>> {
    let ast::Unit {
        head:
            ast::UnitHead {
                unit_kind,
                inputs: ast_inputs,
                ..
            },
        after_head_loc: _,
        body,
    } = &unit.inner;

    match &unit_kind.inner {
        ast::UnitKind::Function => Ok(None),
        ast::UnitKind::Entity => Ok(None),
        ast::UnitKind::Pipeline(_) => {
            let clock_index = if head.is_nonstatic_method { 1 } else { 0 };
            let body = body.as_ref().unwrap().assume_block();
            perform_pipelining_tasks(
                clock_index,
                head.inputs.0.len(),
                ast_inputs.loc(),
                body,
                ctx,
            )
        }
    }
}
