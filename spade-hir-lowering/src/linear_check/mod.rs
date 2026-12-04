use num::ToPrimitive;
use spade_hir::Memory;
use tracing::trace;

use spade_common::location_info::{Loc, WithLocation};
use spade_diagnostics::diagnostic::Subdiagnostic;
use spade_diagnostics::{Diagnostic, diag_bail};
use spade_hir::{
    ArgumentList, Binding, ExprKind, Expression, Input, PipelineRegMarkerExtra, Register,
    Statement, TypeList,
    expression::{NamedArgument, UnaryOperator},
    symbol_table::SymbolTable,
};
use spade_typeinference::TypeState;

use self::linear_state::{LinearState, is_linear};
use crate::error::Result;

mod linear_state;

pub struct LinearCtx<'a> {
    pub type_state: &'a TypeState,
    pub symtab: &'a SymbolTable,
    pub types: &'a TypeList,
}

/// Checks for linear type errors in a function-like. Reports errors if an linear
/// type is not used exactly once
pub fn check_linear_types(
    inputs: &[Input],
    body: &Loc<Expression>,
    type_state: &TypeState,
    symtab: &SymbolTable,
    types: &TypeList,
) -> Result<()> {
    let ctx = LinearCtx {
        types,
        symtab,
        type_state,
    };

    let mut linear_state = LinearState::new();

    let depth = 0;

    for Input {
        wire: _,
        name,
        ty: _,
    } in inputs
    {
        linear_state.push_new_name(name, depth, &ctx)
    }

    visit_expression(body, &mut linear_state, depth, &ctx)?;

    linear_state.consume_expression(body, depth)?;

    linear_state.check_unused().map_err(|(alias, witness)| {
        let self_description = match &alias.inner {
            linear_state::ItemReference::Name(n) => format!("`{n}{}`", witness.motivation().1),
            linear_state::ItemReference::Anonymous(_) => {
                let (kind, path) = witness.motivation();

                if kind == "" {
                    "This is a value containing inverted wires that".to_string()
                } else {
                    format!("This has a {kind} `{path}` that")
                }
            }
        };
        Diagnostic::error(&alias, "Unused value with inverted wires".to_string())
            .primary_label(format!("{self_description} is unused"))
            .note("Inverted wires must be set exactly once")
    })?;

    Ok(())
}

pub fn visit_statement(
    stmt: &Loc<Statement>,
    linear_state: &mut LinearState,
    depth: u64,
    ctx: &LinearCtx,
) -> Result<()> {
    match &stmt.inner {
        Statement::Error => {}
        Statement::Binding(Binding {
            pattern,
            ty: _,
            value,
        }) => {
            visit_expression(value, linear_state, depth, ctx)?;
            linear_state.consume_expression(value, depth)?;
            linear_state.push_pattern(pattern, depth, ctx)?
        }
        Statement::Expression(expr) => {
            visit_expression(expr, linear_state, depth, ctx)?;
        }
        Statement::Memory(mem) => {
            let Memory {
                ty: _,
                array_typespec_id: _,
                keyword: _,
                initial: _,
                ports,
            } = &mem;

            for port in &ports.0 {
                linear_state.push_new_name(&port.name, depth, ctx);
            }
        }
        Statement::Register(reg) => {
            let Register {
                keyword: _,
                pattern,
                clock,
                reset,
                initial: _,
                value,
                value_type: _,
                attributes: _,
            } = &reg;

            linear_state.push_pattern(pattern, depth, ctx)?;

            if let Some(clock) = clock {
                visit_expression(clock, linear_state, depth, ctx)?;
            }

            if let Some((trig, val)) = &reset {
                visit_expression(trig, linear_state, depth, ctx)?;
                visit_expression(val, linear_state, depth, ctx)?;
            }

            visit_expression(value, linear_state, depth, ctx)?;

            linear_state.consume_expression(value, depth)?;
        }
        Statement::Declaration(names) => {
            for name in names {
                linear_state.push_new_name(name, depth, ctx)
            }
        }
        Statement::PipelineRegMarker(cond) => match cond {
            Some(PipelineRegMarkerExtra::Count {
                count: _,
                count_typeexpr_id: _,
            }) => {}
            Some(PipelineRegMarkerExtra::Condition(cond)) => {
                visit_expression(cond, linear_state, depth, ctx)?;
            }
            None => {}
        },
        Statement::Label(_) => {}
        Statement::Assert(expr) => {
            visit_expression(expr, linear_state, depth, ctx)?;
        }
    }
    Ok(())
}

#[tracing::instrument(level = "trace", skip_all)]
fn visit_expression(
    expr: &Loc<Expression>,
    linear_state: &mut LinearState,
    depth: u64,
    ctx: &LinearCtx,
) -> Result<()> {
    let produces_new_resource = match &expr.kind {
        spade_hir::ExprKind::Identifier(_)
        | spade_hir::ExprKind::TupleIndex(_, _)
        | spade_hir::ExprKind::FieldAccess(_, _)
        | spade_hir::ExprKind::PipelineRef { .. }
        | spade_hir::ExprKind::Null
        | spade_hir::ExprKind::StaticUnreachable(_) => false,
        spade_hir::ExprKind::Error
        | spade_hir::ExprKind::Incomplete(_, _)
        | spade_hir::ExprKind::IntLiteral(_, _)
        | spade_hir::ExprKind::TypeLevelInteger(_)
        | spade_hir::ExprKind::BoolLiteral(_)
        | spade_hir::ExprKind::TypeLevelBool(_)
        | spade_hir::ExprKind::TriLiteral(_)
        | spade_hir::ExprKind::TupleLiteral(_)
        | spade_hir::ExprKind::ArrayLiteral(_)
        | spade_hir::ExprKind::ArrayShorthandLiteral(_, _)
        | spade_hir::ExprKind::Index(_, _)
        | spade_hir::ExprKind::RangeIndex { .. }
        | spade_hir::ExprKind::TypeCast(_, _)
        | spade_hir::ExprKind::BinaryOperator(_, _, _)
        | spade_hir::ExprKind::UnaryOperator(_, _)
        | spade_hir::ExprKind::Match(_, _)
        | spade_hir::ExprKind::ConstTypeExpr(_)
        | spade_hir::ExprKind::Block(_)
        | spade_hir::ExprKind::InvCtor { .. }
        | spade_hir::ExprKind::Call { .. }
        | spade_hir::ExprKind::If { .. }
        | spade_hir::ExprKind::TypeLevelIf { .. }
        | spade_hir::ExprKind::TypeLevelMatch { .. }
        | spade_hir::ExprKind::StageValid
        | spade_hir::ExprKind::StageReady => true,
        spade_hir::ExprKind::LambdaDef { .. } => diag_bail!(
            expr,
            "Lambda def should have been lowered to function by this point"
        ),
        spade_hir::ExprKind::MethodCall { .. } => diag_bail!(
            expr,
            "method call should have been lowered to function by this point"
        ),
        spade_hir::ExprKind::AssociatedCall { .. } => diag_bail!(
            expr,
            "associated fn call should have been lowered to function by this point"
        ),
    };

    if produces_new_resource {
        trace!("Pushing expression {}", expr.id.0);
        linear_state.push_new_expression(&expr.map_ref(|e| e.id), depth, ctx);
    }

    match &expr.kind {
        spade_hir::ExprKind::Error => {}
        spade_hir::ExprKind::Identifier(name) => {
            linear_state.add_alias_name(expr.id.at_loc(expr), &name.clone().at_loc(expr))?
        }
        spade_hir::ExprKind::IntLiteral(_, _) => {}
        spade_hir::ExprKind::TypeLevelInteger(_) => {}
        spade_hir::ExprKind::BoolLiteral(_) => {}
        spade_hir::ExprKind::TypeLevelBool(_) => {}
        spade_hir::ExprKind::TriLiteral(_) => {}
        spade_hir::ExprKind::StageValid | spade_hir::ExprKind::StageReady => {}
        spade_hir::ExprKind::TupleLiteral(inner) => {
            for (i, expr) in inner.iter().enumerate() {
                visit_expression(expr, linear_state, depth, ctx)?;
                trace!("visited tuple literal member {i}");
                linear_state.consume_expression(expr, depth)?;
            }
        }
        spade_hir::ExprKind::ArrayLiteral(inner) => {
            for expr in inner {
                visit_expression(expr, linear_state, depth, ctx)?;
                trace!("Consuming array literal inner");
                linear_state.consume_expression(expr, depth)?;
            }
        }
        spade_hir::ExprKind::ArrayShorthandLiteral(inner, _) => {
            visit_expression(inner, linear_state, depth, ctx)?;
            // FIXME: should allow `[instance of ~&T; 0]` and `[instance of ~&T; 1]` here
            // try to consume twice. if we get an error, add a note
            linear_state.consume_expression(inner, depth)?;
            if let Err(mut diag) = linear_state.consume_expression(inner, depth) {
                diag.push_subdiagnostic(Subdiagnostic::span_note(
                    expr,
                    "The resource is used in this array initialization",
                ));
                return Err(diag);
            }
        }
        spade_hir::ExprKind::Index(target, idx_expr) => {
            visit_expression(target, linear_state, depth, ctx)?;
            visit_expression(idx_expr, linear_state, depth, ctx)?;

            if is_linear(
                &ctx.type_state
                    .concrete_type_of(target, ctx.symtab, ctx.types)?,
            ) {
                let idx = match &idx_expr.kind {
                    ExprKind::IntLiteral(value, _) => value,
                    _ => {
                        return Err(Diagnostic::error(
                            expr,
                            "Array with mutable wires cannot be indexed by non-constant values",
                        )
                        .primary_label("Array with mutable wires indexed by non-constant")
                        .secondary_label(idx_expr.loc(), "Expected constant"));
                    }
                };

                let idx = idx.to_u128().ok_or_else(|| {
                    Diagnostic::error(
                        target.loc(),
                        "Array indices > 2^64 are not allowed on mutable wires",
                    )
                })?;

                // If the array has mutable wires, we need to guarantee statically that they are
                // used exactly once. To do that, we need to ensure that the array is indexed by a
                // statically known index. However, this check is only required if the array actually
                // has linear type
                linear_state.alias_array_member(
                    expr.id.at_loc(expr),
                    target.id,
                    &idx.at_loc(idx_expr),
                )?;
            } else {
                linear_state.consume_expression(target, depth)?;
            }

            linear_state.consume_expression(idx_expr, depth)?;
        }
        spade_hir::ExprKind::RangeIndex {
            target,
            start: _,
            end: _,
        } => {
            visit_expression(target, linear_state, depth, ctx)?;
            // We don't track individual elements of arrays, so we'll have to consume the
            // whole thing here
            linear_state.consume_expression(target, depth)?;
        }
        spade_hir::ExprKind::TupleIndex(base, idx) => {
            visit_expression(base, linear_state, depth, ctx)?;
            linear_state.alias_tuple_member(expr.id.at_loc(expr), base.id, idx)?
        }
        spade_hir::ExprKind::FieldAccess(base, field) => {
            visit_expression(base, linear_state, depth, ctx)?;
            linear_state.alias_struct_member(expr.id.at_loc(expr), base.id, field)?
        }
        spade_hir::ExprKind::TypeCast(base, _) => {
            visit_expression(base, linear_state, depth, ctx)?;
            linear_state.consume_expression(base, depth)?;
        }
        spade_hir::ExprKind::BinaryOperator(lhs, _, rhs) => {
            visit_expression(lhs, linear_state, depth, ctx)?;
            visit_expression(rhs, linear_state, depth, ctx)?;
            linear_state.consume_expression(lhs, depth)?;
            linear_state.consume_expression(rhs, depth)?;
        }
        spade_hir::ExprKind::UnaryOperator(op, operand) => {
            visit_expression(operand, linear_state, depth, ctx)?;
            match op.inner {
                UnaryOperator::Sub | UnaryOperator::Not | UnaryOperator::BitwiseNot => {
                    linear_state.consume_expression(operand, depth)?;
                }
                UnaryOperator::Reference | UnaryOperator::Dereference => {}
            }
        }
        spade_hir::ExprKind::Match(cond, variants) => {
            visit_expression(cond, linear_state, depth, ctx)?;
            linear_state.consume_expression(cond, depth)?;

            for (pat, if_cond, expr) in variants {
                let depth = depth + 1;

                linear_state.push_pattern(pat, depth, ctx)?;
                if let Some(if_cond) = if_cond {
                    visit_expression(if_cond, linear_state, depth, ctx)?;
                }
                visit_expression(expr, linear_state, depth, ctx)?;
                linear_state.consume_expression(expr, depth)?;
            }
        }
        spade_hir::ExprKind::ConstTypeExpr(_) => {}
        spade_hir::ExprKind::Block(b) => {
            for statement in &b.statements {
                visit_statement(statement, linear_state, depth, ctx)?;
            }
            if let Some(result) = &b.result {
                visit_expression(result, linear_state, depth, ctx)?;
                trace!("Consuming block {}", expr.id.0);
                linear_state.consume_expression(result, depth)?;
            }
        }
        spade_hir::ExprKind::InvCtor {
            inv_loc: _,
            callee: _,
            args: list,
            turbofish: _,
        }
        | spade_hir::ExprKind::Call {
            kind: _,
            callee: _,
            args: list,
            turbofish: _,
            safety: _,
            verilog_attr_groups: _,
        } => match &list.inner {
            ArgumentList::Named(args) => {
                for arg in args {
                    match arg {
                        NamedArgument::Full(_, expr) | NamedArgument::Short(_, expr) => {
                            visit_expression(expr, linear_state, depth, ctx)?;
                            linear_state.consume_expression(expr, depth)?;
                        }
                    }
                }
            }
            ArgumentList::Positional(args) => {
                for arg in args {
                    visit_expression(arg, linear_state, depth, ctx)?;
                    linear_state.consume_expression(arg, depth)?;
                }
            }
        },
        spade_hir::ExprKind::If {
            cond,
            on_true,
            on_false,
        } => {
            visit_expression(cond, linear_state, depth, ctx)?;

            let depth = depth + 1;
            visit_expression(on_true, linear_state, depth, ctx)?;
            linear_state.consume_expression(on_true, depth)?;

            visit_expression(on_false, linear_state, depth, ctx)?;
            linear_state.consume_expression(on_false, depth)?;
        }
        spade_hir::ExprKind::PipelineRef {
            stage: _,
            name,
            declares_name,
            depth_typeexpr_id: _,
        } => {
            if *declares_name {
                linear_state.push_new_name(name, depth, ctx);
            }
            linear_state.add_alias_name(expr.id.at_loc(expr), &name.clone())?
        }
        spade_hir::ExprKind::TypeLevelIf { .. } => {
            diag_bail!(expr, "Type level if should have been lowered")
        }
        spade_hir::ExprKind::TypeLevelMatch { .. } => {
            diag_bail!(expr, "Type level match should have been lowered")
        }
        spade_hir::ExprKind::MethodCall { .. } => diag_bail!(
            expr,
            "method call should have been lowered to function by this point"
        ),
        spade_hir::ExprKind::AssociatedCall { .. } => diag_bail!(
            expr,
            "associated fn call should have been lowered to function by this point"
        ),
        spade_hir::ExprKind::LambdaDef { .. } => diag_bail!(
            expr,
            "lambda def should have been lowered to function by this point"
        ),
        spade_hir::ExprKind::Null => {
            diag_bail!(expr, "Null expression created before linear check")
        }
        spade_hir::ExprKind::StaticUnreachable(_) => {}
        spade_hir::ExprKind::Incomplete(_, _) => {}
    }
    Ok(())
}
