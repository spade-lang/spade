use num::ToPrimitive;
use spade_ast::token::TokenKind;
use spade_ast::{
    ArgumentList, BinaryOperator, Block, CallKind, Expression, IncompleteExpression, IntLiteral,
    UnaryOperator,
};
use spade_common::location_info::{Loc, WithLocation};
use spade_diagnostics::Diagnostic;
use spade_diagnostics::diag_list::ResultExt;
use spade_macros::trace_parser;

use crate::error::{CSErrorTransformations, ExpectedArgumentList, Result, UnexpectedToken};
use crate::item_type::UnitKindLocal;
use crate::{ExprBraces, ParseStackEntry, Parser};

#[derive(PartialEq, PartialOrd, Eq, Ord)]
enum OpBindingPower {
    None,
    LogicalOr,
    LogicalAnd,
    LogicalXor,
    Equality,
    RelationalCmp,
    BitwiseOr,
    BitwiseXor,
    BitwiseAnd,
    Shift,
    AddLike,
    MulLike,
    // Unary operator appearing before the expression it applies to such as
    // - and !
    PrefixUnary,
}

fn binop_binding_power(op: &BinaryOperator) -> OpBindingPower {
    match op {
        BinaryOperator::Add => OpBindingPower::AddLike,
        BinaryOperator::Sub => OpBindingPower::AddLike,
        BinaryOperator::Mul => OpBindingPower::MulLike,
        BinaryOperator::Div => OpBindingPower::MulLike,
        BinaryOperator::Mod => OpBindingPower::MulLike,
        BinaryOperator::Eq => OpBindingPower::Equality,
        BinaryOperator::Neq => OpBindingPower::Equality,
        BinaryOperator::Lt => OpBindingPower::RelationalCmp,
        BinaryOperator::Gt => OpBindingPower::RelationalCmp,
        BinaryOperator::Le => OpBindingPower::RelationalCmp,
        BinaryOperator::Ge => OpBindingPower::RelationalCmp,
        BinaryOperator::LogicalAnd => OpBindingPower::LogicalAnd,
        BinaryOperator::LogicalOr => OpBindingPower::LogicalOr,
        BinaryOperator::LogicalXor => OpBindingPower::LogicalXor,
        BinaryOperator::LeftShift => OpBindingPower::Shift,
        BinaryOperator::RightShift => OpBindingPower::Shift,
        BinaryOperator::LeftRotate => OpBindingPower::Shift,
        BinaryOperator::RightRotate => OpBindingPower::Shift,
        BinaryOperator::ArithmeticRightShift => OpBindingPower::Shift,
        BinaryOperator::BitwiseAnd => OpBindingPower::BitwiseAnd,
        BinaryOperator::BitwiseOr => OpBindingPower::BitwiseOr,
        BinaryOperator::BitwiseXor => OpBindingPower::BitwiseXor,
        BinaryOperator::WrappingAdd => OpBindingPower::AddLike,
        BinaryOperator::WrappingSub => OpBindingPower::AddLike,
        BinaryOperator::WrappingMul => OpBindingPower::MulLike,
        BinaryOperator::WrappingLeftShift => OpBindingPower::Shift,
        BinaryOperator::WrappingRightShift => OpBindingPower::Shift,
    }
}

fn unop_binding_power(op: &UnaryOperator) -> OpBindingPower {
    match op {
        UnaryOperator::Sub => OpBindingPower::PrefixUnary,
        UnaryOperator::Not => OpBindingPower::PrefixUnary,
        UnaryOperator::BitwiseNot => OpBindingPower::PrefixUnary,
        UnaryOperator::WrappingSub => OpBindingPower::PrefixUnary,
        UnaryOperator::Dereference => OpBindingPower::PrefixUnary,
        UnaryOperator::Reference => OpBindingPower::PrefixUnary,
    }
}

impl<'a> Parser<'a> {
    fn binop_from_kind(kind: &TokenKind) -> Option<BinaryOperator> {
        match kind {
            TokenKind::Plus => Some(BinaryOperator::Add),
            TokenKind::Minus => Some(BinaryOperator::Sub),
            TokenKind::Asterisk => Some(BinaryOperator::Mul),
            TokenKind::Slash => Some(BinaryOperator::Div),
            TokenKind::Percentage => Some(BinaryOperator::Mod),
            TokenKind::Equals => Some(BinaryOperator::Eq),
            TokenKind::NotEquals => Some(BinaryOperator::Neq),
            // We have to handle left and right shifts separately because otherwise
            // their parsing interferes with generic arguments
            TokenKind::Lt => Some(BinaryOperator::Lt),
            TokenKind::Gt => Some(BinaryOperator::Gt),
            TokenKind::Le => Some(BinaryOperator::Le),
            TokenKind::Ge => Some(BinaryOperator::Ge),
            TokenKind::RightShift => Some(BinaryOperator::RightShift),
            TokenKind::ArithmeticRightShift => Some(BinaryOperator::ArithmeticRightShift),
            TokenKind::LeftShift => Some(BinaryOperator::LeftShift),
            TokenKind::RightFish => Some(BinaryOperator::RightRotate),
            TokenKind::LeftFish => Some(BinaryOperator::LeftRotate),
            TokenKind::PlusDot => Some(BinaryOperator::WrappingAdd),
            TokenKind::MinusDot => Some(BinaryOperator::WrappingSub),
            TokenKind::AsteriskDot => Some(BinaryOperator::WrappingMul),
            TokenKind::RightShiftDot => Some(BinaryOperator::WrappingRightShift),
            TokenKind::LeftShiftDot => Some(BinaryOperator::WrappingLeftShift),
            TokenKind::DoublePipe => Some(BinaryOperator::LogicalOr),
            TokenKind::LogicalAnd => Some(BinaryOperator::LogicalAnd),
            TokenKind::LogicalXor => Some(BinaryOperator::LogicalXor),
            TokenKind::Ampersand => Some(BinaryOperator::BitwiseAnd),
            TokenKind::Pipe => Some(BinaryOperator::BitwiseOr),
            TokenKind::BitwiseXor => Some(BinaryOperator::BitwiseXor),
            _ => None,
        }
    }

    fn unop_from_kind(kind: &TokenKind) -> Option<UnaryOperator> {
        match kind {
            TokenKind::Minus => Some(UnaryOperator::Sub),
            TokenKind::MinusDot => Some(UnaryOperator::WrappingSub),
            TokenKind::Not => Some(UnaryOperator::Not),
            TokenKind::Tilde => Some(UnaryOperator::BitwiseNot),
            TokenKind::Ampersand => Some(UnaryOperator::Reference),
            TokenKind::Asterisk => Some(UnaryOperator::Dereference),
            _ => None,
        }
    }

    #[tracing::instrument(skip(self))]
    pub fn maybe_expression(&mut self, braces: ExprBraces) -> Result<Option<Loc<Expression>>> {
        self.maybe_non_comptime_expression(braces)
    }

    #[tracing::instrument(skip(self))]
    pub fn expression(&mut self, braces: ExprBraces) -> Result<Loc<Expression>> {
        match self.maybe_expression(braces)? {
            Some(expr) => Ok(expr),
            None => Err(Diagnostic::from(UnexpectedToken {
                got: self.peek()?,
                expected: vec!["expression"],
            })),
        }
    }

    /// We need a function like this in order to not run into parser conflicts when
    /// parsing blocks, since both statements and expressions can start with $if.
    #[tracing::instrument(skip(self))]
    pub fn maybe_non_comptime_expression(
        &mut self,
        braces: ExprBraces,
    ) -> Result<Option<Loc<Expression>>> {
        self.custom_infix_operator(braces)
    }

    #[tracing::instrument(skip(self))]
    pub fn non_comptime_expression(&mut self, braces: ExprBraces) -> Result<Loc<Expression>> {
        match self.maybe_non_comptime_expression(braces)? {
            Some(expr) => Ok(expr),
            None => Err(Diagnostic::from(UnexpectedToken {
                got: self.peek()?,
                expected: vec!["expression"],
            })),
        }
    }

    fn custom_infix_operator(&mut self, braces: ExprBraces) -> Result<Option<Loc<Expression>>> {
        let Some(lhs_val) = self.maybe_expr_bp(OpBindingPower::None, braces)? else {
            return Ok(None);
        };

        if self.peek_kind(&TokenKind::InfixOperatorSeparator)? {
            let (Some((callee, _, turbofish)), _) = self.surrounded(
                &TokenKind::InfixOperatorSeparator,
                Self::path_with_turbofish,
                &TokenKind::InfixOperatorSeparator,
            )?
            else {
                return Err(Diagnostic::from(UnexpectedToken {
                    got: self.peek()?,
                    expected: vec!["Identifier"],
                }));
            };

            let rhs_val = self.custom_infix_operator(braces)?.ok_or_else(|| {
                Diagnostic::from(UnexpectedToken {
                    got: self.peek().unwrap(),
                    expected: vec!["expression"],
                })
            })?;

            Ok(Some(
                Expression::Call {
                    kind: CallKind::Function,
                    callee,
                    args: ArgumentList::Positional(vec![lhs_val.clone(), rhs_val.clone()]).between(
                        self.file_id(),
                        &lhs_val,
                        &rhs_val,
                    ),
                    turbofish,
                }
                .between(self.file_id(), &lhs_val, &rhs_val),
            ))
        } else {
            Ok(Some(lhs_val))
        }
    }

    /// If `op` is a subtraction, and `rhs` is an integer literal, construct a negative integer literal instead.
    fn inline_negative_literal(
        &self,
        op: Loc<UnaryOperator>,
        rhs: Loc<Expression>,
    ) -> Result<Loc<Expression>> {
        let (op, op_loc) = op.split_loc();
        let (rhs, rhs_loc) = rhs.split_loc();
        let expr_loc = ().between_locs(&op_loc, &rhs_loc);
        let expr: Result<Expression> = match (op, rhs) {
            (UnaryOperator::Sub, Expression::IntLiteral(int)) => {
                let int_literal = match &int.inner {
                    IntLiteral::Unsized(val) => Ok(IntLiteral::Unsized(-val)),
                    IntLiteral::Signed { val, size } => Ok(IntLiteral::Signed {
                        val: -val,
                        size: size.clone(),
                    }),
                    IntLiteral::Unsigned { val, size } => Err(Diagnostic::error(
                        expr_loc,
                        "Cannot apply unary minus to unsigned integer literal",
                    )
                    .help("Only signed integers can have negative values")
                    .span_suggest_replace(
                        "Try making the integer signed",
                        expr_loc,
                        format!(
                            "-{val}i{}",
                            if let Some(sz) = size {
                                format!("{sz}")
                            } else {
                                String::new()
                            }
                        ),
                    )),
                }?;
                Ok(Expression::IntLiteral(int_literal.at_loc(&int)))
            }
            (op, rhs) => Ok(Expression::UnaryOperator(
                op.at_loc(&op_loc),
                Box::new(rhs.at_loc(&rhs_loc)),
            )),
        };
        Ok(expr?.at_loc(&expr_loc))
    }

    fn expr_bp(
        &mut self,
        min_power: OpBindingPower,
        braces: ExprBraces,
    ) -> Result<Loc<Expression>> {
        match self.maybe_expr_bp(min_power, braces)? {
            Some(expr) => Ok(expr),
            None => Err(Diagnostic::from(UnexpectedToken {
                got: self.peek()?,
                expected: vec!["expression"],
            })),
        }
    }

    // Based on matklads blog post on pratt parsing:
    // https://matklad.github.io/2020/04/13/simple-but-powerful-pratt-parsing.html
    fn maybe_expr_bp(
        &mut self,
        min_power: OpBindingPower,
        braces: ExprBraces,
    ) -> Result<Option<Loc<Expression>>> {
        let next_tok = self.peek()?;
        let lhs = if let Some((tok, op)) =
            Self::unop_from_kind(&next_tok.kind).map(|op| (next_tok, op))
        {
            self.eat_unconditional()?;
            let op_power = unop_binding_power(&op);
            let rhs = self.expr_bp(op_power, braces)?;
            Some(self.inline_negative_literal(op.at_loc(&tok.loc()), rhs)?)
        } else {
            self.base_expression(braces)?
        };

        if let Some(mut lhs) = lhs {
            while let Some(op) = Self::binop_from_kind(&self.peek()?.kind) {
                let op_power = binop_binding_power(&op);

                if op_power <= min_power {
                    break;
                }

                let op_tok = self.eat_unconditional()?;

                let rhs = self.expr_bp(op_power, braces)?;

                if op == BinaryOperator::ArithmeticRightShift {
                    self.diags.errors.push(
                        Diagnostic::warning(op_tok.loc(), "Use of deprecated shift syntax")
                            .primary_label("`>>>` is deprecated")
                            .note("`>>` already performs both arithmetic and logical shifts and based on operand types")
                            .span_suggest_replace(
                                "Consider replacing it with `>>`",
                                op_tok.loc(),
                                ">>",
                            ),
                    );
                }

                lhs = Expression::BinaryOperator(
                    Box::new(lhs.clone()),
                    op.at(self.file_id(), &op_tok),
                    Box::new(rhs.clone()),
                )
                .between(self.file_id(), &lhs, &rhs)
            }

            Ok(Some(lhs))
        } else {
            Ok(None)
        }
    }

    // Expression parsing

    #[trace_parser]
    fn base_expression(&mut self, braces: ExprBraces) -> Result<Option<Loc<Expression>>> {
        let expr = if let Some(tuple) = self.tuple_literal()? {
            tuple
        } else if let Some(lambda) = self.lambda()? {
            lambda
        } else if let Some(array) = self.array_literal()? {
            array
        } else if let Some(instance) = self.entity_instance(braces)? {
            instance
        } else if let Some(val) = self.bool_literal()? {
            Expression::BoolLiteral(val).at_loc(&val)
        } else if let Some(val) = self.str_literal()? {
            Expression::StrLiteral(val.clone()).at_loc(&val)
        } else if let Some(val) = self.tri_literal()? {
            Expression::TriLiteral(val.clone()).at_loc(&val)
        } else if let Some(val) = self.int_literal()? {
            Expression::IntLiteral(val.clone()).at_loc(&val)
        } else if let Some(val) = self.ascii_char_literal()? {
            Expression::IntLiteral(val.clone()).at_loc(&val)
        } else if let Some(val) = self.ascii_string_literal()? {
            val
        } else if let Some(block) = self.block(false)? {
            block.map(Box::new).map(Expression::Block)
        } else if let Some(if_expr) = self.if_expression(false, true, false)? {
            if_expr
        } else if let Some(gen_expr) = self.gen_expression()? {
            gen_expr
        } else if let Some(match_expr) = self.match_expression()? {
            match_expr
        } else if let Some(stageref) = self.pipeline_reference()? {
            stageref
        } else if let Some(label_access) = self.label_access()? {
            label_access
        } else if let Some(unsafe_expr) = self.unsafe_block()? {
            unsafe_expr
        } else if let Some(const_expr) = self.const_block()? {
            const_expr
        } else if let Some(inv_ctor) = self.inv_constructor(braces)? {
            inv_ctor
        } else if let Some((path, macro_loc, turbofish)) = self.path_with_turbofish()? {
            if let Some(loc) = &macro_loc {
                let opening_token = self.peek()?;
                let closing_delimiter = match opening_token.kind {
                    TokenKind::OpenBrace => TokenKind::CloseBrace,
                    TokenKind::OpenBracket => TokenKind::CloseBracket,
                    TokenKind::OpenParen => TokenKind::CloseParen,
                    _ => {
                        return Err(Diagnostic::from(UnexpectedToken {
                            got: opening_token,
                            expected: vec![
                                TokenKind::CloseParen.as_str(),
                                TokenKind::CloseBracket.as_str(),
                                TokenKind::CloseBrace.as_str(),
                            ],
                        }));
                    }
                };

                let tokens = self.enclosed_token_stream(&opening_token.kind, &closing_delimiter)?;
                let end_loc = tokens.loc();

                Expression::MacroCall {
                    callee: path.inner.clone().between_locs(&path, loc),
                    tokens: tokens.inner,
                    parse_ctx: self.parse_ctx.clone(),
                }
                .between(self.file_id(), &path, &end_loc)
            } else {
                let span = path.span;
                match (turbofish, self.argument_list(braces)?) {
                    (None, None) => Expression::Identifier(path).at(self.file_id(), &span),
                    (Some(tf), None) => {
                        return Err(Diagnostic::error(self.peek()?, "Expected argument list")
                            .primary_label("Expected argument list")
                            .secondary_label(
                                tf,
                                "Type parameters can only be specified on function calls",
                            ));
                    }
                    (tf, Some(args)) => {
                        // Doing this avoids cloning result and args
                        let span = ().between(self.file_id(), &path, &args);

                        Expression::Call {
                            kind: CallKind::Function,
                            callee: path,
                            args,
                            turbofish: tf,
                        }
                        .at_loc(&span)
                    }
                }
            }
        } else {
            return Ok(None);
        };

        self.expression_suffix(expr, braces).map(Some)
    }

    #[trace_parser]
    fn lambda(&mut self) -> Result<Option<Loc<Expression>>> {
        let start_token = self.peek()?;
        let Some(unit_kind) = self.unit_kind(&start_token)? else {
            return Ok(None);
        };

        let (args, args_loc) = match self.peek_and_eat(&TokenKind::DoublePipe)? {
            Some(thing) => (vec![], thing.loc()),
            None => self.surrounded(
                &TokenKind::Pipe,
                |s| {
                    let args = s
                        .comma_separated(|s| s.pattern(), &TokenKind::Pipe)
                        .no_context()?;

                    Ok(args)
                },
                &TokenKind::Pipe,
            )?,
        };

        let args = args.at_loc(&args_loc);

        let body = if self.peek_kind(&TokenKind::OpenBrace)? {
            // It is safe to unwrap the value, as it can only be `None` if
            // there is no opening brace but it is guaranteed by the `if`
            // condition.
            self.block(unit_kind.is_pipeline())?.unwrap()
        } else {
            let expr = self.expression(ExprBraces::Allow).map_err(|diag| {
                diag.primary_label("expected lambda body here")
                    .span_suggest_insert_after(
                        "you might have meant to place the body there",
                        args_loc,
                        "{ /* ... */ }",
                    )
            })?;

            let loc = expr.loc();

            let block = Block {
                statements: vec![],
                result: Some(expr),
            };

            block.at_loc(&loc)
        };

        let loc = ().between(self.file_id(), &start_token, &body);

        Ok(Some(
            Expression::Lambda {
                unit_kind,
                args,
                body: Box::new(body),
            }
            .at_loc(&loc),
        ))
    }

    #[trace_parser]
    fn expression_suffix(
        &mut self,
        expr: Loc<Expression>,
        braces: ExprBraces,
    ) -> Result<Loc<Expression>> {
        let base = if let Some(hash) = self.peek_and_eat(&TokenKind::Hash)? {
            if let Some(index) = self.int_literal()? {
                let index = index
                    .try_map_ref(|idx| -> Result<u128> {
                        let as_u128 = idx
                            .clone()
                            .as_unsigned()
                            .ok_or_else(|| {
                                Diagnostic::error(&index, "Tuple indices must be non-negative")
                                    .primary_label("Negative tuple index")
                            })?
                            .to_u128()
                            .ok_or_else(|| {
                                Diagnostic::bug(&index, "Tuple index too large")
                                    .primary_label("Tuple index too large")
                                    .note(format!("Tuple index can be at most {}", u128::MAX))
                            })?;

                        Ok(as_u128)
                    })?
                    .between(self.file_id(), &hash, &index);
                Ok(Expression::TupleIndex {
                    target: Box::new(expr.clone()),
                    index: *index,
                    deprecated_syntax: true,
                }
                .between(self.file_id(), &expr, &index))
            } else {
                Err(
                    Diagnostic::error(self.peek()?.loc(), "expected an index after #")
                        .primary_label("expected index here"),
                )
            }
        } else if let Some(dot) = self.peek_and_eat(&TokenKind::Dot)? {
            if let Some(index) = self.int_literal()? {
                let index = index
                    .try_map_ref(|idx| -> Result<u128> {
                        let as_u128 = idx
                            .clone()
                            .as_unsigned()
                            .ok_or_else(|| {
                                Diagnostic::error(&index, "Tuple indices must be non-negative")
                                    .primary_label("Negative tuple index")
                            })?
                            .to_u128()
                            .ok_or_else(|| {
                                Diagnostic::bug(&index, "Tuple index too large")
                                    .primary_label("Tuple index too large")
                                    .note(format!("Tuple index can be at most {}", u128::MAX))
                            })?;

                        Ok(as_u128)
                    })?
                    .between(self.file_id(), &dot, &index);
                Ok(Expression::TupleIndex {
                    target: Box::new(expr.clone()),
                    index: *index,
                    deprecated_syntax: false,
                }
                .between(self.file_id(), &expr, &index))
            } else {
                let inst = self.peek_and_eat(&TokenKind::Instance)?;

                // Check if this is a pipeline or not
                let pipeline_latency = if inst.is_some() {
                    if self.peek_kind(&TokenKind::OpenParen)? {
                        Some(self.surrounded(
                            &TokenKind::OpenParen,
                            Self::pipeline_latency,
                            &TokenKind::CloseParen,
                        )?)
                    } else {
                        None
                    }
                } else {
                    None
                };

                if !self.peek_cond(|tok| matches!(tok, TokenKind::Identifier(_)), "Identifier")? {
                    let next = self.peek()?;
                    let loc = ().at(self.file_id(), &next);
                    return Ok(Expression::Incomplete(
                        Diagnostic::error(next, "Expected an identifier after `.`")
                            .primary_label("Expected identifier")
                            .secondary_label(dot, "To complete this `.`"),
                        IncompleteExpression::IncompleteDot {
                            has_inst: inst.is_some(),
                            has_latency: pipeline_latency.is_some(),
                            base: Box::new(expr.clone()),
                        },
                    )
                    .between_locs(&expr, &loc));
                }
                let field = self.identifier()?;

                let turbofish = self.turbofish()?;

                if let Some(inst) = &inst {
                    self.unit_context
                        .ensure_unit_allows_inst(().at(self.file_id(), inst))
                        .handle_in(&mut self.diags);
                }

                if let Some(args) = self.argument_list(braces)? {
                    Ok(Expression::MethodCall {
                        target: Box::new(expr.clone()),
                        name: field,
                        args: args.clone(),
                        kind: pipeline_latency
                            .map(|(depth, _)| {
                                CallKind::Pipeline(
                                    ().at(self.file_id(), &inst.clone().unwrap()),
                                    depth,
                                )
                            })
                            .or_else(|| inst.map(|i| CallKind::Entity(().at(self.file_id(), &i))))
                            .unwrap_or(CallKind::Function),
                        turbofish,
                    }
                    .between(self.file_id(), &expr, &args))
                } else if let Some(inst_keyword) = inst {
                    let base_loc = ().between(self.file_id(), &inst_keyword, &field);
                    let base_expr = if let Some(turbofish) = turbofish {
                        ().between_locs(&base_loc, &turbofish)
                    } else {
                        base_loc
                    };
                    Err(ExpectedArgumentList {
                        next_token: self.peek()?,
                        base_expr,
                    }
                    .with_suggestions())
                } else if let Some(turbofish) = turbofish {
                    Err(ExpectedArgumentList {
                        next_token: self.peek()?,
                        base_expr: ().between(self.file_id(), &turbofish, &field),
                    }
                    .with_suggestions())
                } else {
                    Ok(
                        Expression::FieldAccess(Box::new(expr.clone()), field).between(
                            self.file_id(),
                            &expr,
                            &field,
                        ),
                    )
                }
            }
        } else if self.peek_kind(&TokenKind::OpenBracket)? {
            let (inner_expr, loc) = self.surrounded(
                &TokenKind::OpenBracket,
                |s| {
                    if s.peek_and_eat(&TokenKind::DotDot)?.is_some() {
                        let end = if s.peek_kind(&TokenKind::CloseBracket)? {
                            None
                        } else {
                            Some(s.expression(ExprBraces::Allow)?)
                        };

                        Ok(Expression::RangeIndex {
                            target: Box::new(expr.clone()),
                            start: None,
                            end: end.map(Box::new),
                        })
                    } else {
                        // `start` is parsed as an expression since at this point we are parsing
                        // either:
                        //
                        // - an array index (`a[2]`) which allows an expression (`a[2+offset]`)
                        // - a range index (`a[1..2]`) which does not allow an expression
                        let start = s.expression(braces)?;

                        if s.peek_and_eat(&TokenKind::DotDot)?.is_some() {
                            let end = if s.peek_kind(&TokenKind::CloseBracket)? {
                                None
                            } else {
                                Some(s.expression(ExprBraces::Allow)?)
                            };

                            Ok(Expression::RangeIndex {
                                target: Box::new(expr.clone()),
                                start: Some(Box::new(start)),
                                end: end.map(Box::new),
                            })
                        } else {
                            Ok(Expression::Index(Box::new(expr.clone()), Box::new(start)))
                        }
                    }
                },
                &TokenKind::CloseBracket,
            )?;

            Ok(inner_expr.between_locs(&expr, &loc))
        } else if self.peek_and_eat(&TokenKind::As)?.is_some() {
            let expr_loc = expr.loc();
            let ty = self.type_expression()?;
            let ty_loc = ty.loc();
            return Ok(Expression::TypeCast(Box::new(expr), ty).between_locs(&expr_loc, &ty_loc));
        } else {
            return Ok(expr);
        }?;

        self.expression_suffix(base, braces)
    }
}

#[cfg(test)]
mod test {
    use spade_ast::testutil::{ast_ident, ast_path};
    use spade_ast::*;

    use super::*;
    use crate::{check_parse, format_parse_stack};

    use colored::Colorize;

    use spade_common::location_info::WithLocation;

    #[test]
    fn addition_operatoins_are_expressions() {
        let expected_value = Expression::BinaryOperator(
            Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            BinaryOperator::Add.nowhere(),
            Box::new(Expression::Identifier(ast_path("b")).nowhere()),
        )
        .nowhere();

        check_parse!("a + b", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn unary_suptraction_works() {
        let expected_value = Expression::UnaryOperator(
            UnaryOperator::Sub.nowhere(),
            Box::new(Expression::Identifier(ast_path("b")).nowhere()),
        )
        .nowhere();

        check_parse!("- b", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn not_operator_works() {
        let expected_value = Expression::UnaryOperator(
            UnaryOperator::Not.nowhere(),
            Box::new(Expression::Identifier(ast_path("b")).nowhere()),
        )
        .nowhere();

        check_parse!("!b", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn bitwise_and_operatoins_are_expressions() {
        let expected_value = Expression::BinaryOperator(
            Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            BinaryOperator::BitwiseAnd.nowhere(),
            Box::new(Expression::Identifier(ast_path("b")).nowhere()),
        )
        .nowhere();

        check_parse!("a & b", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn bitwise_or_operatoins_are_expressions() {
        let expected_value = Expression::BinaryOperator(
            Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            BinaryOperator::BitwiseOr.nowhere(),
            Box::new(Expression::Identifier(ast_path("b")).nowhere()),
        )
        .nowhere();

        check_parse!("a | b", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn multiplications_are_expressions() {
        let expected_value = Expression::BinaryOperator(
            Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            BinaryOperator::Mul.nowhere(),
            Box::new(Expression::Identifier(ast_path("b")).nowhere()),
        )
        .nowhere();

        check_parse!("a * b", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn multiplication_before_addition() {
        let expected_value = Expression::BinaryOperator(
            Box::new(
                Expression::BinaryOperator(
                    Box::new(Expression::Identifier(ast_path("a")).nowhere()),
                    BinaryOperator::Mul.nowhere(),
                    Box::new(Expression::Identifier(ast_path("b")).nowhere()),
                )
                .nowhere(),
            ),
            BinaryOperator::Add.nowhere(),
            Box::new(Expression::Identifier(ast_path("c")).nowhere()),
        )
        .nowhere();

        check_parse!("a*b + c", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn equals_after_addition() {
        let expected_value = Expression::BinaryOperator(
            Box::new(
                Expression::BinaryOperator(
                    Box::new(Expression::Identifier(ast_path("a")).nowhere()),
                    BinaryOperator::Add.nowhere(),
                    Box::new(Expression::Identifier(ast_path("b")).nowhere()),
                )
                .nowhere(),
            ),
            BinaryOperator::Eq.nowhere(),
            Box::new(Expression::Identifier(ast_path("c")).nowhere()),
        )
        .nowhere();

        check_parse!(
            "a+b == c",
            expression(ExprBraces::Allow),
            Ok(expected_value)
        );
    }

    #[test]
    fn and_after_equals() {
        {
            let expected_value = Expression::BinaryOperator(
                Box::new(
                    Expression::BinaryOperator(
                        Box::new(Expression::Identifier(ast_path("a")).nowhere()),
                        BinaryOperator::Eq.nowhere(),
                        Box::new(Expression::Identifier(ast_path("b")).nowhere()),
                    )
                    .nowhere(),
                ),
                BinaryOperator::LogicalAnd.nowhere(),
                Box::new(Expression::Identifier(ast_path("c")).nowhere()),
            )
            .nowhere();

            check_parse!(
                "a == b && c",
                expression(ExprBraces::Allow),
                Ok(expected_value)
            );
        }
        {
            let expected_value = Expression::BinaryOperator(
                Box::new(Expression::Identifier(ast_path("a")).nowhere()),
                BinaryOperator::LogicalAnd.nowhere(),
                Box::new(
                    Expression::BinaryOperator(
                        Box::new(Expression::Identifier(ast_path("b")).nowhere()),
                        BinaryOperator::Eq.nowhere(),
                        Box::new(Expression::Identifier(ast_path("c")).nowhere()),
                    )
                    .nowhere(),
                ),
            )
            .nowhere();

            check_parse!(
                "a && b == c",
                expression(ExprBraces::Allow),
                Ok(expected_value)
            );
        }
    }

    #[test]
    fn bracketed_expressions_are_expressions() {
        let expected_value = Expression::BinaryOperator(
            Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            BinaryOperator::Add.nowhere(),
            Box::new(
                Expression::Parenthesized(Box::new(
                    Expression::BinaryOperator(
                        Box::new(Expression::Identifier(ast_path("b")).nowhere()),
                        BinaryOperator::Add.nowhere(),
                        Box::new(Expression::Identifier(ast_path("c")).nowhere()),
                    )
                    .nowhere(),
                ))
                .nowhere(),
            ),
        )
        .nowhere();

        check_parse!(
            "a + (b + c)",
            expression(ExprBraces::Allow),
            Ok(expected_value)
        );
    }

    #[test]
    fn repeated_bracketed_expressions_work() {
        let expected_value = Expression::Parenthesized(Box::new(
            Expression::BinaryOperator(
                Box::new(
                    Expression::Parenthesized(Box::new(
                        Expression::BinaryOperator(
                            Box::new(Expression::Identifier(ast_path("b")).nowhere()),
                            BinaryOperator::Add.nowhere(),
                            Box::new(Expression::Identifier(ast_path("c")).nowhere()),
                        )
                        .nowhere(),
                    ))
                    .nowhere(),
                ),
                BinaryOperator::Add.nowhere(),
                Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            )
            .nowhere(),
        ))
        .nowhere();

        check_parse!(
            "((b + c) + a)",
            expression(ExprBraces::Allow),
            Ok(expected_value)
        );
    }

    #[test]
    fn functions_work() {
        let code = "test(1, 2)";

        let expected = Expression::Call {
            kind: CallKind::Function,
            callee: ast_path("test"),
            args: ArgumentList::Positional(vec![
                Expression::int_literal_signed(1).nowhere(),
                Expression::int_literal_signed(2).nowhere(),
            ])
            .nowhere(),
            turbofish: None,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn functions_with_brace_named_arguments_work() {
        let code = "test { a, b }";

        let expected = Expression::Call {
            kind: CallKind::Function,
            callee: ast_path("test"),
            args: ArgumentList::Named(vec![
                NamedArgument::Short(ast_ident("a")),
                NamedArgument::Short(ast_ident("b")),
            ])
            .nowhere(),
            turbofish: None,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn functions_with_paren_named_arguments_work() {
        let code = "test(a:, b:)";

        let expected = Expression::Call {
            kind: CallKind::Function,
            callee: ast_path("test"),
            args: ArgumentList::Named(vec![
                NamedArgument::Short(ast_ident("a")),
                NamedArgument::Short(ast_ident("b")),
            ])
            .nowhere(),
            turbofish: None,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn functions_with_dollar_named_arguments_work() {
        let code = "test$(a, b)";

        let expected = Expression::Call {
            kind: CallKind::Function,
            callee: ast_path("test"),
            args: ArgumentList::Named(vec![
                NamedArgument::Short(ast_ident("a")),
                NamedArgument::Short(ast_ident("b")),
            ])
            .nowhere(),
            turbofish: None,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn tuple_literals_parse() {
        let code = "(1, true)";

        let expected = Expression::TupleLiteral(vec![
            Expression::int_literal_signed(1).nowhere(),
            Expression::bool_literal(true).nowhere(),
        ])
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn array_indexing_works() {
        let code = "a[0]";

        let expected = Expression::Index(
            Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            Box::new(Expression::int_literal_signed(0).nowhere()),
        )
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn tuple_indexing_parsese() {
        let code = "a.0";

        let expected = Expression::TupleIndex {
            target: Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            index: Loc::new(0, ().nowhere().span, 0),
            deprecated_syntax: false,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn field_access_parses() {
        let code = "a.b";
        let expected = Expression::FieldAccess(
            Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            ast_ident("b"),
        )
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn method_call_parses() {
        let code = "a.b(x)";

        let expected = Expression::MethodCall {
            target: Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            name: ast_ident("b"),
            args: ArgumentList::Positional(vec![Expression::Identifier(ast_path("x")).nowhere()])
                .nowhere(),
            kind: CallKind::Function,
            turbofish: None,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn inst_method_call_parses() {
        let code = "a.inst b(x)";

        let expected = Expression::MethodCall {
            target: Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            name: ast_ident("b"),
            args: ArgumentList::Positional(vec![Expression::Identifier(ast_path("x")).nowhere()])
                .nowhere(),
            kind: CallKind::Entity(().nowhere()),
            turbofish: None,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn method_call_with_brace_named_args_works() {
        let code = "a.b { x: y }";

        let expected = Expression::MethodCall {
            target: Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            name: ast_ident("b"),
            args: ArgumentList::Named(vec![NamedArgument::Full(
                ast_ident("x"),
                Expression::Identifier(ast_path("y")).nowhere(),
            )])
            .nowhere(),
            kind: CallKind::Function,
            turbofish: None,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn method_call_with_paren_named_args_works() {
        let code = "a.b$(x: y)";

        let expected = Expression::MethodCall {
            target: Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            name: ast_ident("b"),
            args: ArgumentList::Named(vec![NamedArgument::Full(
                ast_ident("x"),
                Expression::Identifier(ast_path("y")).nowhere(),
            )])
            .nowhere(),
            kind: CallKind::Function,
            turbofish: None,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn method_call_with_dollar_named_args_works() {
        let code = "a.b$(x: y)";

        let expected = Expression::MethodCall {
            target: Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            name: ast_ident("b"),
            args: ArgumentList::Named(vec![NamedArgument::Full(
                ast_ident("x"),
                Expression::Identifier(ast_path("y")).nowhere(),
            )])
            .nowhere(),
            kind: CallKind::Function,
            turbofish: None,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn if_expressions_work() {
        let code = r#"
        if a {b} else {c}
        "#;

        let expected = Expression::If {
            cond: Box::new(Expression::Identifier(ast_path("a")).nowhere()),
            on_true: Box::new(
                Expression::Block(Box::new(Block {
                    statements: vec![],
                    result: Some(Expression::Identifier(ast_path("b")).nowhere()),
                }))
                .nowhere(),
            ),
            on_false: Box::new(
                Expression::Block(Box::new(Block {
                    statements: vec![],
                    result: Some(Expression::Identifier(ast_path("c")).nowhere()),
                }))
                .nowhere(),
            ),
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn match_expressions_work() {
        let code = r#"
        match x {
            (0, y) => y,
            (x, y) => x,
        }
        "#;

        let expected = Expression::Match {
            expression: Box::new(Expression::Identifier(ast_path("x")).nowhere()),
            branches: vec![
                (
                    Pattern::Tuple(vec![Pattern::integer(0).nowhere(), Pattern::name("y")])
                        .nowhere(),
                    None,
                    Expression::Identifier(ast_path("y")).nowhere(),
                ),
                (
                    Pattern::Tuple(vec![Pattern::name("x"), Pattern::name("y")]).nowhere(),
                    None,
                    Expression::Identifier(ast_path("x")).nowhere(),
                ),
            ]
            .nowhere(),
            if_let: false,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn if_let_expressions_work() {
        let code = r#"
        if let (0, y) = x {
            y
        } else {
            x
        }
        "#;

        let expected = Expression::Match {
            expression: Box::new(Expression::Identifier(ast_path("x")).nowhere()),
            branches: vec![
                (
                    Pattern::Tuple(vec![Pattern::integer(0).nowhere(), Pattern::name("y")])
                        .nowhere(),
                    None,
                    Expression::Block(Box::new(Block {
                        statements: vec![],
                        result: Some(Expression::Identifier(ast_path("y")).nowhere()),
                    }))
                    .nowhere(),
                ),
                (
                    Pattern::Path {
                        wire: None,
                        path: ast_path("_"),
                    }
                    .nowhere(),
                    None,
                    Expression::Block(Box::new(Block {
                        statements: vec![],
                        result: Some(Expression::Identifier(ast_path("x")).nowhere()),
                    }))
                    .nowhere(),
                ),
            ]
            .nowhere(),
            if_let: true,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn blocks_work() {
        let code = r#"
            {
                let a = 0;
                1
            }
            "#;

        let expected = Block {
            statements: vec![
                Statement::binding(
                    Pattern::name("a"),
                    None,
                    Expression::int_literal_signed(0).nowhere(),
                )
                .nowhere(),
            ],
            result: Some(Expression::int_literal_signed(1).nowhere()),
        }
        .nowhere();

        check_parse!(code, block(false), Ok(Some(expected)));
    }

    #[test]
    fn blocks_are_expressions() {
        let code = r#"
            {
                let a = 0;
                1
            }
            "#;

        let expected = Expression::Block(Box::new(Block {
            statements: vec![
                Statement::binding(
                    Pattern::name("a"),
                    None,
                    Expression::int_literal_signed(0).nowhere(),
                )
                .nowhere(),
            ],
            result: Some(Expression::int_literal_signed(1).nowhere()),
        }))
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn infix_operators_work() {
        let code = r#"
            1 `infix` 2
            "#;

        let expected = Expression::Call {
            kind: CallKind::Function,
            callee: ast_path("infix"),
            args: ArgumentList::Positional(vec![
                Expression::int_literal_signed(1).nowhere(),
                Expression::int_literal_signed(2).nowhere(),
            ])
            .nowhere(),
            turbofish: None,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn infix_operator_precedence_is_unchanged() {
        // NOTE: the exact ordering here is somewhat unimportant, in general one
        // should probably put parentheses around infix operators anyway. The main
        // purpose of this test is to prevent accidental changes to the order in the future
        let code = r#"
            0 || 1 `infix` 2 `infix` 3
            "#;

        let expected = Expression::Call {
            kind: CallKind::Function,
            callee: ast_path("infix"),
            args: ArgumentList::Positional(vec![
                Expression::BinaryOperator(
                    Box::new(Expression::int_literal_signed(0).nowhere()),
                    BinaryOperator::LogicalOr.nowhere(),
                    Box::new(Expression::int_literal_signed(1).nowhere()),
                )
                .nowhere(),
                Expression::Call {
                    kind: CallKind::Function,
                    callee: ast_path("infix"),
                    args: ArgumentList::Positional(vec![
                        Expression::int_literal_signed(2).nowhere(),
                        Expression::int_literal_signed(3).nowhere(),
                    ])
                    .nowhere(),
                    turbofish: None,
                }
                .nowhere(),
            ])
            .nowhere(),
            turbofish: None,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn field_access_operator_does_not_require_parens() {
        let code = r#"x.y.z"#;

        let expected = Expression::FieldAccess(
            Box::new(
                Expression::FieldAccess(
                    Box::new(Expression::Identifier(ast_path("x")).nowhere()),
                    ast_ident("y"),
                )
                .nowhere(),
            ),
            ast_ident("z"),
        )
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn array_index_operator_precedence_is_correct() {
        let code = r#"x && y[z]"#;

        let expected = Expression::BinaryOperator(
            Box::new(Expression::Identifier(ast_path("x")).nowhere()),
            BinaryOperator::LogicalAnd.nowhere(),
            Box::new(
                Expression::Index(
                    Box::new(Expression::Identifier(ast_path("y")).nowhere()),
                    Box::new(Expression::Identifier(ast_path("z")).nowhere()),
                )
                .nowhere(),
            ),
        )
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn tuple_index_operator_precedence_is_correct() {
        let code = r#"y.1.2"#;

        let expected = Expression::TupleIndex {
            target: Box::new(
                Expression::TupleIndex {
                    target: Box::new(Expression::Identifier(ast_path("y")).nowhere()),
                    index: 1u128.nowhere(),
                    deprecated_syntax: false,
                }
                .nowhere(),
            ),
            index: 2.nowhere(),
            deprecated_syntax: false,
        }
        .nowhere();

        check_parse!(code, expression(ExprBraces::Allow), Ok(expected));
    }

    // Precedence related tests
    #[test]
    fn subtraction_occurs_in_correct_order() {
        let expected_value = Expression::BinaryOperator(
            Box::new(
                Expression::BinaryOperator(
                    Box::new(Expression::Identifier(ast_path("a")).nowhere()),
                    BinaryOperator::Sub.nowhere(),
                    Box::new(Expression::Identifier(ast_path("b")).nowhere()),
                )
                .nowhere(),
            ),
            BinaryOperator::Sub.nowhere(),
            Box::new(Expression::Identifier(ast_path("c")).nowhere()),
        )
        .nowhere();

        check_parse!(
            "a - b - c",
            expression(ExprBraces::Allow),
            Ok(expected_value)
        );
    }

    #[test]
    fn not_function_call_does_not_invert_function() {
        let expected_value = Expression::UnaryOperator(
            UnaryOperator::Not.nowhere(),
            Box::new(
                Expression::Call {
                    kind: CallKind::Function,
                    callee: ast_path("a"),
                    args: ArgumentList::Positional(vec![]).nowhere(),
                    turbofish: None,
                }
                .nowhere(),
            ),
        )
        .nowhere();

        check_parse!("!a()", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn chained_array_indexing_is_left_to_right() {
        let expected_value = Expression::Index(
            Box::new(
                Expression::Index(
                    Box::new(Expression::Identifier(ast_path("a")).nowhere()),
                    Box::new(Expression::Identifier(ast_path("b")).nowhere()),
                )
                .nowhere(),
            ),
            Box::new(Expression::Identifier(ast_path("c")).nowhere()),
        )
        .nowhere();

        check_parse!("a[b][c]", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn not_index_result_inverts_whole_result() {
        let expected_value = Expression::UnaryOperator(
            UnaryOperator::Not.nowhere(),
            Box::new(
                Expression::Index(
                    Box::new(Expression::Identifier(ast_path("a")).nowhere()),
                    Box::new(Expression::Identifier(ast_path("b")).nowhere()),
                )
                .nowhere(),
            ),
        )
        .nowhere();

        check_parse!("!a[b]", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn unary_sub_binds_correctly() {
        let expected_value = Expression::BinaryOperator(
            Box::new(
                Expression::UnaryOperator(
                    UnaryOperator::Sub.nowhere(),
                    Box::new(Expression::Identifier(ast_path("a")).nowhere()),
                )
                .nowhere(),
            ),
            BinaryOperator::Add.nowhere(),
            Box::new(Expression::Identifier(ast_path("b")).nowhere()),
        )
        .nowhere();

        check_parse!("-a + b", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn unary_sub_binds_correctly_without_spaces() {
        let expected_value = Expression::BinaryOperator(
            Box::new(Expression::Identifier(ast_path("b")).nowhere()),
            BinaryOperator::Add.nowhere(),
            Box::new(
                Expression::UnaryOperator(
                    UnaryOperator::Sub.nowhere(),
                    Box::new(Expression::Identifier(ast_path("a")).nowhere()),
                )
                .nowhere(),
            ),
        )
        .nowhere();

        check_parse!("b+-a", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn binary_sub_binds_correctly_without_spaces() {
        let expected_value = Expression::BinaryOperator(
            Box::new(Expression::Identifier(ast_path("b")).nowhere()),
            BinaryOperator::Sub.nowhere(),
            Box::new(Expression::Identifier(ast_path("a")).nowhere()),
        )
        .nowhere();

        check_parse!("b-a", expression(ExprBraces::Allow), Ok(expected_value));
    }

    #[test]
    fn deref_operator_works() {
        let expected = Expression::UnaryOperator(
            UnaryOperator::Dereference.nowhere(),
            Box::new(Expression::Identifier(ast_path("a")).nowhere()),
        )
        .nowhere();

        check_parse!("*a", expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn deref_operator_precedence() {
        let expected = Expression::BinaryOperator(
            Box::new(
                Expression::UnaryOperator(
                    UnaryOperator::Dereference.nowhere(),
                    Box::new(Expression::Identifier(ast_path("a")).nowhere()),
                )
                .nowhere(),
            ),
            BinaryOperator::Add.nowhere(),
            Box::new(Expression::Identifier(ast_path("b")).nowhere()),
        )
        .nowhere();

        check_parse!("*a + b", expression(ExprBraces::Allow), Ok(expected));
    }

    #[test]
    fn ref_operator_works() {
        let expected = Expression::UnaryOperator(
            UnaryOperator::Reference.nowhere(),
            Box::new(Expression::Identifier(ast_path("a")).nowhere()),
        )
        .nowhere();

        check_parse!("&a", expression(ExprBraces::Allow), Ok(expected));
    }
}
