use spade_ast::{
    AttributeList, Binding, Expression, Memory, MemoryPort, Register, Statement, token::TokenKind,
};
use spade_common::{
    location_info::{AsLabel, Loc, WithLocation, lspan},
    name::Visibility,
};
use spade_diagnostics::{Diagnostic, diag_bail};
use spade_macros::trace_parser;

use crate::{
    ExprBraces, KeywordPeekingParser, ParseStackEntry, Parser, Token,
    error::{CSErrorTransformations, Result},
    item_type::UnitKindLocal,
    peek_for,
};

pub(crate) struct BindingParser {}

impl KeywordPeekingParser<Loc<Statement>> for BindingParser {
    fn is_leading_token(&self) -> fn(&TokenKind) -> bool {
        |kind| kind == &TokenKind::Let
    }

    fn parse(
        &self,
        parser: &mut Parser,
        attributes: &AttributeList,
        visibility: &Loc<Visibility>,
    ) -> Result<Loc<Statement>> {
        let start_token = parser.eat_unconditional()?;
        parser.disallow_visibility(visibility, &start_token)?;

        let (pattern, start_span) = parser.pattern()?.separate();

        let ty = if parser.peek_and_eat(&TokenKind::Colon)?.is_some() {
            Some(parser.type_spec(false)?)
        } else {
            None
        };

        parser.eat(&TokenKind::Assignment)?;
        let (value, end_span) = parser.expression(ExprBraces::Allow)?.separate();

        Ok(Statement::Binding(Binding {
            pattern,
            ty,
            value,
            attrs: attributes.clone(),
        })
        .between(parser.file_id(), &start_span, &end_span))
    }
}

pub(crate) struct MemoryParser {}

impl KeywordPeekingParser<Loc<Statement>> for MemoryParser {
    fn is_leading_token(&self) -> fn(&TokenKind) -> bool {
        |kind| kind == &TokenKind::Memory
    }

    fn parse(
        &self,
        parser: &mut Parser,
        attributes: &AttributeList,
        visibility: &Loc<Visibility>,
    ) -> Result<Loc<Statement>> {
        let start_token = parser.eat_unconditional()?;
        parser.disallow_attributes(attributes, &start_token)?;
        parser.disallow_visibility(visibility, &start_token)?;

        parser
            .unit_context
            .ensure_unit_allows_memory(().at(parser.file_id(), &start_token.span()))?;

        let ty = parser
            .peek_and_eat(&TokenKind::Colon)?
            .map(|_| parser.type_spec(false))
            .transpose()?;
        let initial = parser.register_initial()?;

        let (members, members_loc) = parser.surrounded(
            &TokenKind::OpenBrace,
            |s| {
                s.comma_separated(
                    |s| {
                        let name = s.identifier()?;

                        let clock = if let Some(start) = s.peek_and_eat(&TokenKind::OpenParen)? {
                            let clock = s.expression(ExprBraces::Allow)?;
                            let end = s.eat(&TokenKind::CloseParen)?;
                            // NOTE: the loc here includes the () to make the suggestion to remove
                            // the clock easier to write, but it will be slightly off for diagnostics
                            // which report errors with the clock itself. If this turns out to be an issue,
                            // using 2 layers of Loc is probably the right approach
                            Some(clock.inner.between(s.file_id(), &start, &end))
                        } else {
                            None
                        };

                        s.eat(&TokenKind::Colon).map_err(|d| {
                            d.help("Each memory port needs a type which is written after `:`")
                        })?;
                        let ty = s.type_spec(false)?;

                        Ok(MemoryPort { name, clock, ty })
                    },
                    &TokenKind::CloseBrace,
                )
                .no_context()
            },
            &TokenKind::CloseBrace,
        )?;

        let members = members.at_loc(&members_loc);
        let span = ().between(parser.file_id(), &start_token, &members_loc);

        Ok(Statement::Memory(
            Memory {
                keyword: start_token.loc(),
                ty,
                initial,
                members,
            }
            .at(parser.file_id(), &span),
        )
        .at(parser.file_id(), &span))
    }
}

pub(crate) struct RegisterParser {}

impl KeywordPeekingParser<Loc<Statement>> for RegisterParser {
    fn is_leading_token(&self) -> fn(&TokenKind) -> bool {
        |kind| kind == &TokenKind::Reg
    }

    fn parse(
        &self,
        parser: &mut Parser,
        attributes: &AttributeList,
        visibility: &Loc<Visibility>,
    ) -> Result<Loc<Statement>> {
        let start_token = parser.eat_unconditional()?;
        parser.disallow_visibility(visibility, &start_token)?;

        // NOTE: It might be nicer to use () but that complicates the compiler slightly more
        // annoying to write, so I'll use [] initially as a proof of concept
        let cond = if parser.peek_kind(&TokenKind::OpenBracket)? {
            Some(
                parser
                    .surrounded(
                        &TokenKind::OpenBracket,
                        |p| p.expression(ExprBraces::Allow),
                        &TokenKind::CloseBracket,
                    )?
                    .0,
            )
        } else {
            None
        };

        // If this is a reg marker for a pipeline
        if parser.peek_kind(&TokenKind::Semi)? || parser.peek_kind(&TokenKind::Asterisk)? {
            let count = if let Some(ast) = parser.peek_and_eat(&TokenKind::Asterisk)? {
                match parser.type_expression() {
                    Ok(t) => Some(t),
                    Err(diag) => {
                        return Err(
                            diag.secondary_label(ast, "* is used to specify a register count")
                        );
                    }
                }
            } else {
                None
            };

            let full_loc = if let Some(c) = &count {
                ().between(parser.file_id(), &start_token, &c.loc())
            } else {
                ().at(parser.file_id(), &start_token)
            };

            return Ok(Statement::PipelineRegMarker(count, cond).at_loc(&full_loc));
        }

        parser
            .unit_context
            .ensure_unit_allows_reg(().at(parser.file_id(), &start_token.span()))?;

        // Clock selection
        let clock = if parser.peek_kind(&TokenKind::OpenParen)? {
            let (c, _) = parser.surrounded(
                &TokenKind::OpenParen,
                |s| s.expression(ExprBraces::Allow),
                &TokenKind::CloseParen,
            )?;

            Some(c)
        } else {
            None
        };

        // Name
        let pattern = parser.pattern()?;

        // Optional type
        let value_type = if parser.peek_and_eat(&TokenKind::Colon)?.is_some() {
            Some(parser.type_spec(false)?)
        } else {
            None
        };

        // Optional reset
        let reset = parser.register_reset()?;
        let initial = parser.register_initial()?;
        // Try parsing reset again, if we find two resets, error out
        let reset = match (reset, parser.register_reset()?) {
            (Some(first), None) => Some(first),
            (None, Some(second)) => Some(second),
            (Some(first), Some(second)) => {
                return Err(Diagnostic::error(
                    ().between_locs(&second.0, &second.1),
                    "Multiple resets specified",
                )
                .primary_label("Second reset")
                .secondary_label(().between_locs(&first.0, &first.1), "First reset"));
            }
            (None, None) => None,
        };

        // Value
        parser.eat(&TokenKind::Assignment)?;
        let (value, end_span) = parser.expression(ExprBraces::Allow)?.separate();

        let span = lspan(start_token.span.clone()).merge(end_span);
        let result = Statement::Register(
            Register {
                keyword: ().at(parser.file_id(), &start_token),
                pattern,
                clock,
                reset,
                initial,
                value,
                value_type,
                attributes: attributes.clone(),
            }
            .at(parser.file_id(), &span),
        )
        .at(parser.file_id(), &span);
        Ok(result)
    }
}

impl<'a> Parser<'a> {
    #[trace_parser]
    pub fn register_reset_definition(&mut self) -> Result<(Loc<Expression>, Loc<Expression>)> {
        let condition = self.expression(ExprBraces::Allow)?;
        self.eat(&TokenKind::Colon)?;
        let value = self.expression(ExprBraces::Allow)?;

        Ok((condition, value))
    }

    #[trace_parser]
    pub fn register_reset(&mut self) -> Result<Option<(Loc<Expression>, Loc<Expression>)>> {
        peek_for!(self, &TokenKind::Reset);
        let (reset, _) = self.surrounded(
            &TokenKind::OpenParen,
            |s| s.register_reset_definition().map(Some),
            &TokenKind::CloseParen,
        )?;
        // NOTE: Safe unwrap, register_reset_definition can not fail
        Ok(Some(reset.unwrap()))
    }

    #[trace_parser]
    pub fn register_initial(&mut self) -> Result<Option<Loc<Expression>>> {
        peek_for!(self, &TokenKind::Initial);
        let (reset, _) = self.surrounded(
            &TokenKind::OpenParen,
            |p| p.expression(ExprBraces::Allow),
            &TokenKind::CloseParen,
        )?;
        Ok(Some(reset))
    }
}

pub(crate) struct DeclParser {}

impl KeywordPeekingParser<Loc<Statement>> for DeclParser {
    fn is_leading_token(&self) -> fn(&TokenKind) -> bool {
        |kind| kind == &TokenKind::Decl
    }

    fn parse(
        &self,
        parser: &mut Parser,
        attributes: &AttributeList,
        visibility: &Loc<Visibility>,
    ) -> Result<Loc<Statement>> {
        let start_token = parser.eat_unconditional()?;
        parser.disallow_attributes(attributes, &start_token)?;
        parser.disallow_visibility(visibility, &start_token)?;

        let mut identifiers = vec![];
        while parser.peek_cond(|t| t.is_identifier(), "expected identifier")? {
            identifiers.push(parser.identifier()?);

            if parser.peek_and_eat(&TokenKind::Comma)?.is_none() {
                break;
            }
        }

        if identifiers.is_empty() {
            return Err(Diagnostic::error(start_token.loc(), "empty decl statement")
                .primary_label("this decl does not declare anything"));
        }

        let last_ident = *identifiers.last().unwrap();

        Ok(Statement::Declaration(identifiers).between(
            parser.file_id(),
            &start_token.span,
            &last_ident,
        ))
    }
}

pub(crate) struct LabelParser {}

impl KeywordPeekingParser<Loc<Statement>> for LabelParser {
    fn is_leading_token(&self) -> fn(&TokenKind) -> bool {
        |kind| matches!(kind, TokenKind::Label(_))
    }

    fn parse(
        &self,
        parser: &mut Parser,
        attributes: &AttributeList,
        visibility: &Loc<Visibility>,
    ) -> Result<Loc<Statement>> {
        let tok @ Token {
            kind: TokenKind::Label(l),
            ..
        } = &parser.eat_unconditional()?
        else {
            diag_bail!(
                parser.peek()?,
                "Label parser was called but it did not get a label"
            )
        };
        parser.disallow_attributes(attributes, tok)?;
        parser.disallow_visibility(visibility, tok)?;

        Ok(Statement::Label((*l).at(parser.file_id(), &tok.span)).at(parser.file_id(), &tok.span))
    }
}

pub(crate) struct AssertParser {}

impl KeywordPeekingParser<Loc<Statement>> for AssertParser {
    fn is_leading_token(&self) -> fn(&TokenKind) -> bool {
        |kind| kind == &TokenKind::Assert
    }

    fn parse(
        &self,
        parser: &mut Parser,
        attributes: &AttributeList,
        visibility: &Loc<Visibility>,
    ) -> Result<Loc<Statement>> {
        let tok = parser.eat_unconditional()?;
        parser.disallow_attributes(attributes, &tok)?;
        parser.disallow_visibility(visibility, &tok)?;

        let expr = parser.expression(ExprBraces::Allow)?;

        Ok(Statement::Assert(expr.clone()).between(parser.file_id(), &tok.span, &expr))
    }
}

pub(crate) struct SetParser {}

impl KeywordPeekingParser<Loc<Statement>> for SetParser {
    fn is_leading_token(&self) -> fn(&TokenKind) -> bool {
        |kind| kind == &TokenKind::Set
    }

    fn parse(
        &self,
        parser: &mut Parser,
        attributes: &AttributeList,
        visibility: &Loc<Visibility>,
    ) -> Result<Loc<Statement>> {
        let tok = parser.eat_unconditional()?;
        parser.disallow_attributes(attributes, &tok)?;
        parser.disallow_visibility(visibility, &tok)?;

        let target = parser.expression(ExprBraces::Allow)?;

        parser.eat(&TokenKind::Assignment)?;

        let value = parser.expression(ExprBraces::Allow)?;

        Ok(Statement::Set {
            target,
            value: value.clone(),
        }
        .between(parser.file_id(), &tok.span, &value))
    }
}
