pub mod error;
mod expression;
pub mod item_type;
mod items;
mod statements;

use std::marker::PhantomData;
use std::path::PathBuf;
use std::rc::Rc;

use colored::*;
use itertools::Itertools;
use local_impl::local_impl;
use logos::{Lexer, Span};
use spade_ast::token::{LiteralKind, TokenKind};
use spade_diagnostics::diag_list::{DiagList, ResultExt};
use statements::{AssertParser, BindingParser, DeclParser, LabelParser, RegisterParser, SetParser};
use tracing::{Level, event};

use spade_ast::{
    ArgumentList, ArgumentPattern, Attribute, AttributeList, BitLiteral, Block, CallKind,
    EnumVariant, Expression, FloatingNodes, Inequality, IntLiteral, Item, MacroPattern,
    MacroRepetitions, ModuleBody, NamedArgument, NamedTurbofish, ParameterList, ParseCtx, Pattern,
    PipelineLatency, PipelineStageReference, Statement, TraitSpec, TurbofishInner, TypeDeclaration,
    TypeExpression, TypeParam, TypeSpec, Unit, UnitHead, UnitKind, WhereClause, WireMarker,
};
use spade_common::location_info::{AsLabel, FullSpan, HasCodespan, Loc, WithLocation, lspan};
use spade_common::name::{Identifier, Path, PathSegment, Visibility};
use spade_common::num_ext::{InfallibleToBigInt, InfallibleToBigUint};
use spade_diagnostics::Diagnostic;
use spade_macros::trace_parser;

use crate::error::{
    CSErrorTransformations, CommaSeparatedResult, ExpectedArgumentList, Result,
    SuggestBraceEnumVariant, TokenSeparatedError, UnexpectedToken, unexpected_token_message,
};
use crate::item_type::UnitKindLocal;
use crate::items::{EnumParser, StructParser, TypeAliasParser};
use crate::statements::MemoryParser;

pub use logos;

/// A token with location info
#[derive(Clone, Debug, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: logos::Span,
    pub file_id: usize,
}

impl Token {
    pub fn new(kind: TokenKind, span: logos::Span, file_id: usize) -> Self {
        Self {
            kind,
            span,
            file_id,
        }
    }

    pub fn loc(&self) -> Loc<()> {
        Loc::new((), self.span.codespan(), self.file_id)
    }
}

impl HasCodespan for Token {
    fn codespan(&self) -> spade_codespan::Span {
        self.span().codespan()
    }
}

impl AsLabel for Token {
    fn file_id(&self) -> usize {
        self.file_id
    }

    fn span(&self) -> std::ops::Range<usize> {
        self.span.clone()
    }
}

impl From<Token> for FullSpan {
    fn from(token: Token) -> FullSpan {
        (token.codespan(), token.file_id)
    }
}

#[derive(Debug, Clone)]
pub enum Comment {
    Line(Token),
    Block(Token, Token),
}

#[derive(Clone)]
pub enum TokenSource<'source> {
    Lexer(Lexer<'source, TokenKind>),
    Slice(&'source [Loc<TokenKind>]),
}

impl<'source> TokenSource<'source> {
    fn next(&mut self) -> Option<std::result::Result<TokenKind, ()>> {
        match self {
            TokenSource::Lexer(l) => l.next(),
            TokenSource::Slice([]) => None,
            TokenSource::Slice(a) => {
                let token = a[0].clone();
                *a = &a[1..];
                Some(Ok(token.inner))
            }
        }
    }

    fn span(&self) -> Span {
        match self {
            TokenSource::Lexer(l) => l.span(),
            TokenSource::Slice([t, ..]) => t.span(),
            // The actual value should not be important (fingers crossed tho)
            TokenSource::Slice([]) => 0..0,
        }
    }
}

// Whether brace named argument syntax is allowed (the normal setting) or not (for expressions
// preceding braces themselves, like `if` conditions and `match` operands).
#[derive(Debug, Copy, Clone)]
pub enum ExprBraces {
    Allow,
    Forbid,
}

// Clone for when you want to call a parse function but maybe discard the new parser state
// depending on some later condition.
#[derive(Clone)]
pub struct Parser<'a> {
    lex: TokenSource<'a>,
    peeked: Option<Token>,
    // The last token that was eaten. Used in eof diagnostics
    last_token: Option<Token>,
    pub parse_stack: Vec<ParseStackEntry>,
    parse_ctx: Rc<ParseCtx>,
    unit_context: Option<Loc<UnitKind>>,
    pub diags: DiagList,
    pub floating_nodes: FloatingNodes,
    recovering_tokens: Vec<fn(&TokenKind) -> bool>,
    comments: Vec<Comment>,
}

impl<'a> Parser<'a> {
    pub fn new(src: &'a str, file_id: usize, working_dir: Option<PathBuf>) -> Self {
        let parse_ctx = Rc::new(ParseCtx {
            file_id,
            working_dir,
        });

        Self::from_source(TokenSource::Lexer(Lexer::new(src)), parse_ctx)
    }

    pub fn from_tokens(tokens: &'a [Loc<TokenKind>], parse_ctx: Rc<ParseCtx>) -> Self {
        Self::from_source(TokenSource::Slice(tokens), parse_ctx)
    }

    fn from_source(src: TokenSource<'a>, parse_ctx: Rc<ParseCtx>) -> Self {
        Self {
            lex: src,
            peeked: None,
            last_token: None,
            parse_stack: vec![],
            parse_ctx,
            unit_context: None,
            diags: DiagList::new(),
            floating_nodes: FloatingNodes::default(),
            recovering_tokens: vec![|tok| tok == &TokenKind::Eof],
            comments: vec![],
        }
    }

    pub fn file_id(&self) -> usize {
        self.parse_ctx.file_id
    }

    pub fn comments(&self) -> &[Comment] {
        &self.comments
    }
}

/// Peek the next token. If it matches the specified token, get that token
/// otherwise return Ok(none)
#[macro_export]
macro_rules! peek_for {
    ($self:expr, $token:expr) => {
        if let Some(t) = $self.peek_and_eat($token)? {
            t
        } else {
            return Ok(None);
        }
    };
}

// Actual parsing functions
impl<'a> Parser<'a> {
    pub fn expect_eof(&mut self, actual_expected: &'static str) -> Result<()> {
        self.eat_cond(|tok| matches!(tok, TokenKind::Eof), actual_expected)
            .map(|_| ())
    }

    #[trace_parser]
    #[tracing::instrument(level = "trace", skip(self))]
    pub fn identifier(&mut self) -> Result<Loc<Identifier>> {
        let token = self.eat_cond(TokenKind::is_identifier, "Identifier")?;

        if let TokenKind::Identifier(name) = token.kind {
            Ok(name.at(self.file_id(), &token.span))
        } else {
            unreachable!("eat_cond should have checked this");
        }
    }

    #[trace_parser]
    pub fn path(&mut self) -> Result<Loc<Path>> {
        self.path_allow_trailing_separator().map(|(path, _)| path)
    }

    pub fn path_allow_trailing_separator(&mut self) -> Result<(Loc<Path>, bool)> {
        let first = self.identifier()?;

        let result = self.continue_path(Path::ident(first).at_loc(&first))?;
        self.floating_nodes.add_path(result.0.clone());
        Ok(result)
    }

    /// Continue parsing a path that has been parsed with `leading` so far. This allows
    /// a trailing `::`, primarily to improve completion. If the trailing `::` is present `(_, true)`
    /// is returned, otherwise `(_, false)`
    #[trace_parser]
    pub fn continue_path(&mut self, mut leading: Loc<Path>) -> Result<(Loc<Path>, bool)> {
        if self.peek_and_eat(&TokenKind::PathSeparator)?.is_some() {
            let next = self.peek()?;
            let next_loc = next.loc();

            if let TokenKind::Identifier(_) = next.kind {
                let next = self.identifier()?;

                leading.0.push(PathSegment::Named(next));

                let leading_loc = leading.loc();
                self.continue_path(leading.inner.between_locs(&leading_loc, &next_loc))
            } else {
                let leading_loc = leading.loc();
                Ok((leading.inner.between_locs(&leading_loc, &next_loc), true))
            }
        } else {
            Ok((leading, false))
        }
    }

    #[trace_parser]
    pub fn path_tree_with_as_alias(&mut self) -> Result<Vec<(Loc<Path>, Option<Loc<Identifier>>)>> {
        let mut prefix = Path(vec![]);
        let mut alias = None;

        loop {
            if self.peek_cond(TokenKind::is_identifier, "Identifier")? {
                let ident = self.identifier()?;
                prefix = prefix.push_ident(ident);
            } else if self.peek_and_eat(&TokenKind::OpenBrace)?.is_some() {
                let result = self
                    .comma_separated(Self::path_tree_with_as_alias, &TokenKind::CloseBrace)
                    .no_context()?
                    .into_iter()
                    .flatten()
                    .map(|(p, a)| {
                        let loc = p.loc();
                        let path = prefix.join(p.inner);
                        (path.at_loc(&loc), a)
                    })
                    .collect::<Vec<_>>();
                self.eat(&TokenKind::CloseBrace)?;
                return Ok(result);
            } else {
                let next = self.peek()?;
                return Err(UnexpectedToken {
                    got: next,
                    expected: vec!["identifier", "{", "::"],
                }
                .into());
            }

            if self.peek_and_eat(&TokenKind::As)?.is_some() {
                alias = Some(self.identifier()?);
                break;
            } else if self.peek_and_eat(&TokenKind::PathSeparator)?.is_none() {
                break;
            }
        }

        let start = prefix.0.first().unwrap().loc();
        let end = prefix.0.last().unwrap().loc();
        return Ok(vec![(prefix.between_locs(&start, &end), alias)]);
    }

    pub fn named_turbofish(&mut self) -> Result<Loc<NamedTurbofish>> {
        // This is a named arg
        let name = self.identifier()?;
        if self.peek_and_eat(&TokenKind::Colon)?.is_some() {
            let value = self.type_expression()?;

            let span = name.span.merge(value.span);

            Ok(NamedTurbofish::Full(name, value).at(self.file_id(), &span))
        } else {
            Ok(NamedTurbofish::Short(name).at(self.file_id(), &name))
        }
    }

    #[trace_parser]
    pub fn turbofish(&mut self) -> Result<Option<Loc<TurbofishInner>>> {
        let start = peek_for!(self, &TokenKind::PathSeparator);

        if self.peek_kind(&TokenKind::Lt)? {
            // safe unwrap, only None for token kind != Lt
            let params = self.generic_spec_list()?.unwrap();

            Ok(Some(params.map(TurbofishInner::Positional)))
        } else if self.peek_kind(&TokenKind::Dollar)? {
            self.eat_unconditional()?;
            let (params, loc) = self.surrounded(
                &TokenKind::Lt,
                |s| {
                    s.comma_separated(Self::named_turbofish, &TokenKind::Gt)
                        .extra_expected(vec!["identifier", "type spec"])
                },
                &TokenKind::Gt,
            )?;

            Ok(Some(TurbofishInner::Named(params).at_loc(&loc)))
        } else {
            let next = self.peek()?;
            return Err(Diagnostic::error(next, "Expected $ or <")
                .primary_label("Expected $ or <")
                .secondary_label(
                    start,
                    ":: after an method is used to specify type parameters",
                ));
        }
    }

    #[trace_parser]
    pub fn path_with_turbofish(
        &mut self,
    ) -> Result<Option<(Loc<Path>, Option<Loc<()>>, Option<Loc<TurbofishInner>>)>> {
        if !self.peek_cond(TokenKind::is_identifier, "Identifier")? {
            return Ok(None);
        }

        let (path, has_trailing_separator) = self.path_allow_trailing_separator()?;

        let macro_loc = self.peek_and_eat(&TokenKind::Not)?.map(|tok| tok.loc());

        if has_trailing_separator {
            if self.peek_kind(&TokenKind::Lt)? {
                // safe unwrap, only None for token kind != Lt
                let params = self.generic_spec_list()?.unwrap();

                Ok(Some((
                    path,
                    macro_loc,
                    Some(params.map(TurbofishInner::Positional)),
                )))
            } else if self.peek_kind(&TokenKind::Dollar)? {
                self.eat_unconditional()?;
                let (params, loc) = self.surrounded(
                    &TokenKind::Lt,
                    |s| {
                        s.comma_separated(Self::named_turbofish, &TokenKind::Gt)
                            .extra_expected(vec!["identifier", "type spec"])
                    },
                    &TokenKind::Gt,
                )?;

                Ok(Some((
                    path,
                    macro_loc,
                    Some(TurbofishInner::Named(params).at_loc(&loc)),
                )))
            } else {
                Ok(Some((path, macro_loc, None)))
            }
        } else {
            Ok(Some((path, macro_loc, None)))
        }
    }

    #[trace_parser]
    fn array_label(&mut self) -> Result<Option<Loc<Identifier>>> {
        if let ref tok @ Token {
            kind: TokenKind::Label(l),
            ..
        } = self.peek()?
        {
            self.eat_unconditional()?;
            Ok(Some(l.at(self.file_id(), tok)))
        } else {
            Ok(None)
        }
    }

    #[trace_parser]
    fn array_literal(&mut self) -> Result<Option<Loc<Expression>>> {
        let start = peek_for!(self, &TokenKind::OpenBracket);

        // empty array
        if let Some(end) = self.peek_and_eat(&TokenKind::CloseBracket)? {
            return Ok(Some(Expression::ArrayLiteral(vec![]).between(
                self.file_id(),
                &start,
                &end,
            )));
        }

        // non-empty array => must be an expression
        let first_label = self.array_label()?;
        let first = self.expression(ExprBraces::Allow)?;

        let expr = if self.peek_and_eat(&TokenKind::Semi).unwrap().is_some() {
            // array shorthand ([<expr>; N])
            Expression::ArrayShorthandLiteral(
                Box::new(first),
                Box::new(self.expression(ExprBraces::Allow)?),
            )
        } else {
            // eat comma, if any
            let _ = self.peek_and_eat(&TokenKind::Comma)?;

            // now we can continue with the rest of the elements
            let mut inner = self
                .comma_separated(
                    |s| Ok((s.array_label()?, s.expression(ExprBraces::Allow)?)),
                    &TokenKind::CloseBracket,
                )
                .no_context()?;
            inner.insert(0, (first_label, first));
            Expression::ArrayLiteral(inner)
        };

        let end = self.eat(&TokenKind::CloseBracket)?;

        Ok(Some(expr.between(self.file_id(), &start, &end)))
    }

    fn map_escape_char(c: Loc<char>, string_delimiter: char) -> Result<char> {
        match c.inner {
            '0' => Ok('\0'),
            't' => Ok('\t'),
            'n' => Ok('\n'),
            'r' => Ok('\r'),
            other if other == string_delimiter => Ok(string_delimiter),
            other => Err(Diagnostic::error(
                c.loc(),
                format!("{} is not a valid byte escape character", other),
            )),
        }
    }

    fn ascii_string_literal(&mut self) -> Result<Option<Loc<Expression>>> {
        let next = self.peek()?;
        let TokenKind::AsciiStringLiteral(val) = &next.kind else {
            return Ok(None);
        };

        self.eat_unconditional()?;

        let mut escape_next = false;
        let array_elements = val
            .char_indices()
            .map(|(i, c)| {
                // +1 because the token starts with b"
                let span = (next.span.start + i + 2)..(next.span.start + i + 2 + c.len_utf8());
                let loc = ().at(self.file_id(), &span);
                if !c.is_ascii() {
                    return Err(Diagnostic::error(
                        loc,
                        "ASCII literals can only contain ASCII value, not unicode",
                    )
                    .primary_label("Unicode character in ASCII literal"));
                }

                let result;
                (escape_next, result) = match (escape_next, c) {
                    (false, '\\') => (true, None),
                    (true, esc) => (false, Some(Self::map_escape_char(esc.at_loc(&loc), '"')?)),
                    (_, other) => (false, Some(other)),
                };
                Ok(result.map(|c| c.at_loc(&loc)))
            })
            .collect::<Result<Vec<_>>>()?;

        let elems = array_elements
            .iter()
            .filter_map(|maybe_loc_c| {
                maybe_loc_c.map(|loc_c| {
                    let mut byte = [0; 1];
                    loc_c.inner.encode_utf8(&mut byte);
                    (
                        None,
                        Expression::IntLiteral(
                            IntLiteral::Unsigned {
                                val: byte[0].to_biguint(),
                                size: Some(8u32.to_biguint()),
                            }
                            .at_loc(&loc_c),
                        )
                        .at_loc(&loc_c),
                    )
                })
            })
            .collect();
        Ok(Some(
            Expression::ArrayLiteral(elems).at(self.file_id(), &next),
        ))
    }

    #[trace_parser]
    fn ascii_char_literal(&mut self) -> Result<Option<Loc<IntLiteral>>> {
        let next = self.peek()?;
        if let TokenKind::Utf8CharLiteral = &next.kind {
            return Err(
                Diagnostic::error(next.loc(), "Unicode char literals are unsupported.")
                    .primary_label("Unicode char literal")
                    .span_suggest_insert_before("Consider making this an ASCII literal", next.loc(), "b")
                    .help("The `b` prefix is used to denote ASCII literals as opposed to full Unicode"),
            );
        }
        let TokenKind::AsciiCharLiteral(val) = &next.kind else {
            return Ok(None);
        };
        self.eat_unconditional()?;

        if !val.is_ascii() {
            return Err(Diagnostic::error(
                next.loc(),
                "ASCII literals can only be ASCII values, not Unicode",
            ));
        }

        let actual_char = if val.len() == 2 && val.starts_with('\\') {
            Self::map_escape_char(val.chars().nth(1).unwrap().at_loc(&next.loc()), '\'')?
        } else if val.len() > 1 {
            return Err(Diagnostic::error(
                next,
                "Only a single character is supported in ASCII char literals.",
            ));
        } else if val.len() == 1 {
            val.chars().next().unwrap()
        } else {
            return Err(Diagnostic::bug(next.loc(), "Found an empty char literal"));
        };

        let mut byte = [0; 1];
        actual_char.encode_utf8(&mut byte);
        Ok(Some(
            IntLiteral::Unsigned {
                val: byte[0].to_biguint(),
                size: Some(8u32.to_biguint()),
            }
            .at(self.file_id(), &next),
        ))
    }

    #[trace_parser]
    fn tuple_literal(&mut self) -> Result<Option<Loc<Expression>>> {
        let start = peek_for!(self, &TokenKind::OpenParen);
        if self.peek_kind(&TokenKind::CloseParen)? {
            return Ok(Some(Expression::TupleLiteral(vec![]).between(
                self.file_id(),
                &start,
                &self.eat_unconditional()?,
            )));
        }
        if self.peek_and_eat(&TokenKind::Comma)?.is_some() {
            let closer = self.eat(&TokenKind::CloseParen)?;
            return Ok(Some(Expression::TupleLiteral(vec![]).between(
                self.file_id(),
                &start,
                &closer,
            )));
        }

        let first = self.expression(ExprBraces::Allow)?;
        let first_sep = self.eat_unconditional()?;

        match &first_sep.kind {
            TokenKind::CloseParen => {
                let inner = first.inner.between(self.file_id(), &start, &first_sep);
                Ok(Some(Expression::Parenthesized(Box::new(inner)).between(
                    self.file_id(),
                    &start,
                    &first_sep,
                )))
            }
            TokenKind::Comma => {
                let rest = self
                    .comma_separated(|p| p.expression(ExprBraces::Allow), &TokenKind::CloseParen)
                    .no_context()?;

                let end = self.eat(&TokenKind::CloseParen)?;

                Ok(Some(
                    Expression::TupleLiteral(vec![first].into_iter().chain(rest).collect())
                        .between(self.file_id(), &start, &end),
                ))
            }
            _ => Err(UnexpectedToken {
                got: first_sep,
                expected: vec!["expression", ",", ")"],
            }
            .into()),
        }
    }

    #[trace_parser]
    #[tracing::instrument(skip(self))]
    fn entity_instance(&mut self, braces: ExprBraces) -> Result<Option<Loc<Expression>>> {
        let start = peek_for!(self, &TokenKind::Instance);
        let start_loc = ().at(self.file_id(), &start);

        // inst is only allowed in entity/pipeline, so check that we are in one of those
        self.unit_context
            .ensure_unit_allows_inst(().at(self.file_id(), &start.span()))?;

        // Check if this is a pipeline or not
        let pipeline_depth = if self.peek_kind(&TokenKind::OpenParen)? {
            Some(self.surrounded(
                &TokenKind::OpenParen,
                Self::pipeline_latency,
                &TokenKind::CloseParen,
            )?)
        } else {
            None
        };

        let peeked = self.peek()?;
        let (name, _, turbofish) = self.path_with_turbofish()?.ok_or_else(|| {
            Diagnostic::from(UnexpectedToken {
                got: peeked,
                expected: vec!["identifier", "pipeline depth"],
            })
        })?;
        let next_token = self.peek()?;

        let args = self.argument_list(braces)?.ok_or_else(|| {
            ExpectedArgumentList {
                next_token,
                base_expr: ().between(self.file_id(), &start, &name),
            }
            .with_suggestions()
        })?;

        if let Some((depth, end_paren)) = pipeline_depth {
            Ok(Some(
                Expression::Call {
                    kind: CallKind::Pipeline(
                        ().between(self.file_id(), &start_loc, &end_paren),
                        depth,
                    ),
                    callee: name,
                    args: args.clone(),
                    turbofish,
                }
                .between(self.file_id(), &start.span, &args),
            ))
        } else {
            Ok(Some(
                Expression::Call {
                    kind: CallKind::Entity(start_loc),
                    callee: name,
                    args: args.clone(),
                    turbofish,
                }
                .between(self.file_id(), &start.span, &args),
            ))
        }
    }

    // FIXME: Before changing this, merge it with type_level_if
    #[trace_parser]
    #[tracing::instrument(skip(self))]
    pub fn if_expression(
        &mut self,
        allow_stages: bool,
        allow_let: bool,
        is_gen: bool,
    ) -> Result<Option<Loc<Expression>>> {
        let start = peek_for!(self, &TokenKind::If);

        let let_pattern = if allow_let && self.peek_and_eat(&TokenKind::Let)?.is_some() {
            let pat = self.pattern()?;
            self.eat(&TokenKind::Assignment)?;
            Some(pat)
        } else {
            None
        };

        let cond = self.expression(ExprBraces::Forbid)?;

        let on_true = if let Some(block) = self.block(allow_stages)? {
            block.map(Box::new).map(Expression::Block)
        } else {
            let got = self.peek()?;
            return Err(Diagnostic::error(
                got.loc(),
                format!("Unexpected `{}`, expected a block", got.kind.as_str()),
            )
            .primary_label("expected a block here"));
        };

        let else_tok = self.peek_and_eat(&TokenKind::Else)?;

        let (end_span, on_false) = if else_tok.is_some() {
            let on_false = if let Some(block) = self.block(allow_stages)? {
                block.map(Box::new).map(Expression::Block)
            } else if let Some(expr) = self.if_expression(allow_stages, allow_let, is_gen)? {
                expr
            } else {
                let got = self.peek()?;
                return Err(Diagnostic::error(
                    got.loc(),
                    format!(
                        "Unexpected `{}`, expected `if` or a block",
                        got.kind.as_str()
                    ),
                )
                .primary_label("expected a block here"));
            };
            (on_false.span, Some(on_false))
        } else {
            (on_true.span, None)
        };

        if is_gen {
            let on_false = on_false
                .unwrap_or(Expression::Block(Box::default()).at(self.file_id(), &start.span));

            Ok(Some(
                Expression::TypeLevelIf {
                    cond: Box::new(cond),
                    on_true: Box::new(on_true),
                    on_false: Box::new(on_false),
                }
                .between(self.file_id(), &start.span, &end_span),
            ))
        } else {
            let (Some(else_tok), Some(on_false)) = (else_tok, on_false) else {
                let loc = ().between(self.file_id(), &start.span, &end_span);
                return Err(
                    Diagnostic::error(loc, "`if` expression requires an `else` branch")
                        .span_suggest_insert_after(
                            "Consider adding an `else` branch",
                            loc,
                            " else { /* ... */ }",
                        ),
                );
            };

            match let_pattern {
                None => Ok(Some(
                    Expression::If {
                        cond: Box::new(cond),
                        on_true: Box::new(on_true),
                        on_false: Box::new(on_false),
                    }
                    .between(self.file_id(), &start.span, &end_span),
                )),
                Some(pat) => Ok(Some(
                    Expression::Match {
                        expression: Box::new(cond),
                        branches: vec![
                            (pat.clone(), None, on_true),
                            (
                                Pattern::Path {
                                    wire: None,
                                    path: Path::ident_with_loc(
                                        Identifier::intern("_").at(self.file_id(), &else_tok),
                                    ),
                                }
                                .at(self.file_id(), &else_tok),
                                None,
                                on_false,
                            ),
                        ]
                        .nowhere(),
                        if_let: true,
                    }
                    .between(self.file_id(), &start.span, &end_span),
                )),
            }
        }
    }

    pub fn gen_expression(&mut self) -> Result<Option<Loc<Expression>>> {
        let start = peek_for!(self, &TokenKind::Gen);

        if let Some(if_expr) = self.if_expression(true, false, true)? {
            let end_loc = if_expr.loc();

            Ok(Some(if_expr.inner.between(
                self.file_id(),
                &start.span,
                &end_loc,
            )))
        } else if self.peek_and_eat(&TokenKind::Match)?.is_some() {
            let expr = self.expression(ExprBraces::Forbid)?;

            let (branches, body_loc) = self.surrounded(
                &TokenKind::OpenBrace,
                |s| {
                    s.comma_separated(
                        |s| {
                            let pattern = s.type_expression()?;

                            s.eat(&TokenKind::FatArrow)?;

                            let value = s.expression(ExprBraces::Allow)?;

                            Ok((pattern, value))
                        },
                        &TokenKind::CloseBrace,
                    )
                    .no_context()
                },
                &TokenKind::CloseBrace,
            )?;

            let branches = branches.at_loc(&body_loc);

            Ok(Some(
                Expression::TypeLevelMatch {
                    expression: Box::new(expr),
                    branches,
                }
                .between(self.file_id(), &start.span, &body_loc),
            ))
        } else {
            Err(Diagnostic::from(UnexpectedToken {
                got: self.peek()?,
                expected: vec!["`if`", "`match`"],
            }))
        }
    }

    #[trace_parser]
    pub fn match_expression(&mut self) -> Result<Option<Loc<Expression>>> {
        let start = peek_for!(self, &TokenKind::Match);

        let expression = self.expression(ExprBraces::Forbid)?;

        let (patterns, body_loc) = self.surrounded(
            &TokenKind::OpenBrace,
            |s| {
                s.comma_separated(
                    |s| {
                        let pattern = s.pattern()?;
                        let if_condition = if s.peek_kind(&TokenKind::If)? {
                            s.eat_unconditional()?;
                            Some(s.expression(ExprBraces::Allow)?)
                        } else {
                            None
                        };
                        s.eat(&TokenKind::FatArrow)?;
                        let value = s.expression(ExprBraces::Allow)?;

                        Ok((pattern, if_condition, value))
                    },
                    &TokenKind::CloseBrace,
                )
                .no_context()
            },
            &TokenKind::CloseBrace,
        )?;
        let patterns = patterns.at_loc(&body_loc);

        Ok(Some(
            Expression::Match {
                expression: Box::new(expression),
                branches: patterns,
                if_let: false,
            }
            .between(self.file_id(), &start.span, &body_loc),
        ))
    }

    #[trace_parser]
    pub fn unsafe_block(&mut self) -> Result<Option<Loc<Expression>>> {
        let start = peek_for!(self, &TokenKind::Unsafe);

        let Some(block) = self.block(false)? else {
            let got = self.peek()?;
            return Err(Diagnostic::error(
                got.loc(),
                format!("Unexpected `{}`, expected a block", got.kind.as_str()),
            )
            .primary_label("expected a block here"));
        };

        let block_loc = block.loc();
        Ok(Some(Expression::Unsafe(Box::new(block)).between(
            self.file_id(),
            &start.span,
            &block_loc,
        )))
    }

    #[trace_parser]
    pub fn const_block(&mut self) -> Result<Option<Loc<Expression>>> {
        let start = peek_for!(self, &TokenKind::Const);
        self.eat(&TokenKind::Type)?;

        let (type_expr, block_loc) = self.surrounded(
            &TokenKind::OpenBrace,
            |s| s.expression(ExprBraces::Allow),
            &TokenKind::CloseBrace,
        )?;

        Ok(Some(
            Expression::ConstTypeExpr(Box::new(type_expr)).between(
                self.file_id(),
                &start.span,
                &block_loc,
            ),
        ))
    }

    #[trace_parser]
    pub fn inv_constructor(&mut self, braces: ExprBraces) -> Result<Option<Loc<Expression>>> {
        let inv = peek_for!(self, &TokenKind::Inv);

        let peeked = self.peek()?;
        let Some((path, macro_loc, turbofish)) = self.path_with_turbofish()? else {
            return Err(Diagnostic::from(UnexpectedToken {
                got: peeked,
                expected: vec!["identifier"],
            }));
        };

        if let Some(loc) = &macro_loc {
            return Err(Diagnostic::error(
                ().between_locs(&path, loc),
                "Unexpected path to macro while parsing inverted constructor",
            )
            .span_suggest_remove("Consider removing the `!` symbol", loc));
        }

        let (full_loc, tf, args) = match (turbofish, self.argument_list(braces)?) {
            (None, None) => {
                let full_loc = ().between(self.file_id(), &inv, &path);
                (full_loc, None, None)
            }
            (Some(tf), None) => {
                return Err(Diagnostic::error(self.peek()?, "Expected argument list")
                    .primary_label("Expected argument list")
                    .secondary_label(
                        tf,
                        "Type parameters can only be specified on function calls",
                    ));
            }
            (tf, Some(args)) => {
                let full_loc = ().between(self.file_id(), &inv, &args);
                (full_loc, tf, Some(args))
            }
        };

        Ok(Some(
            Expression::InvCtor {
                inv_loc: inv.loc(),
                callee: path,
                args,
                turbofish: tf,
            }
            .at_loc(&full_loc),
        ))
    }

    #[trace_parser]
    #[tracing::instrument(skip(self))]
    pub fn int_literal(&mut self) -> Result<Option<Loc<IntLiteral>>> {
        let plusminus = match &self.peek()?.kind {
            TokenKind::Plus | TokenKind::Minus => Some(self.eat_unconditional()?),
            _ => None,
        };
        if self.peek_cond(TokenKind::is_integer, "integer")? {
            let token = self.eat_unconditional()?;
            match &token.kind {
                TokenKind::Integer(val)
                | TokenKind::HexInteger(val)
                | TokenKind::OctInteger(val)
                | TokenKind::BinInteger(val) => {
                    let (val_int, val_signed) = val;

                    let signed_val = || {
                        if plusminus.as_ref().map(|tok| &tok.kind) == Some(&TokenKind::Minus) {
                            -val_int.to_bigint()
                        } else {
                            val_int.to_bigint()
                        }
                    };

                    let inner = match val_signed {
                        LiteralKind::Signed(size) => IntLiteral::Signed {
                            val: signed_val(),
                            size: size.clone(),
                        },
                        LiteralKind::Unsized => IntLiteral::Unsized(signed_val()),
                        LiteralKind::Unsigned(size) => IntLiteral::Unsigned {
                            val: val_int.clone(),
                            size: size.clone(),
                        },
                    };
                    let loc = if let Some(pm) = plusminus {
                        ().between(self.file_id(), &pm, &token)
                    } else {
                        token.loc()
                    };
                    Ok(Some(inner.at_loc(&loc)))
                }
                _ => unreachable!(),
            }
        } else if let Some(pm) = plusminus {
            Err(Diagnostic::error(
                pm.loc(),
                format!("expected a number after '{}'", pm.kind.as_str()),
            ))
        } else {
            Ok(None)
        }
    }

    #[trace_parser]
    fn bool_literal(&mut self) -> Result<Option<Loc<bool>>> {
        if let Some(tok) = self.peek_and_eat(&TokenKind::True)? {
            Ok(Some(true.at(self.file_id(), &tok.span)))
        } else if let Some(tok) = self.peek_and_eat(&TokenKind::False)? {
            Ok(Some(false.at(self.file_id(), &tok.span)))
        } else {
            Ok(None)
        }
    }

    #[trace_parser]
    fn str_literal(&mut self) -> Result<Option<Loc<String>>> {
        if self.peek_cond(TokenKind::is_string, "string")? {
            let token = self.eat_unconditional()?;
            match &token.kind {
                TokenKind::String(val) => Ok(Some(val.clone().at_loc(&token.loc()))),
                _ => unreachable!(),
            }
        } else {
            Ok(None)
        }
    }

    #[trace_parser]
    fn tri_literal(&mut self) -> Result<Option<Loc<BitLiteral>>> {
        if let Some(tok) = self.peek_and_eat(&TokenKind::Low)? {
            Ok(Some(BitLiteral::Low.at(self.file_id(), &tok.span)))
        } else if let Some(tok) = self.peek_and_eat(&TokenKind::High)? {
            Ok(Some(BitLiteral::High.at(self.file_id(), &tok.span)))
        } else if let Some(tok) = self.peek_and_eat(&TokenKind::HighImp)? {
            Ok(Some(BitLiteral::HighImp.at(self.file_id(), &tok.span)))
        } else {
            Ok(None)
        }
    }

    #[trace_parser]
    #[tracing::instrument(skip(self))]
    pub fn block(&mut self, is_pipeline: bool) -> Result<Option<Loc<Block>>> {
        let start = peek_for!(self, &TokenKind::OpenBrace);

        let (statements, result) = self.statements(is_pipeline)?;

        let end = self.eat(&TokenKind::CloseBrace)?;

        Ok(Some(Block { statements, result }.between(
            self.file_id(),
            &start.span,
            &end.span,
        )))
    }

    pub fn label_access(&mut self) -> Result<Option<Loc<Expression>>> {
        if let ref tok @ Token {
            kind: TokenKind::LabelRef(l),
            ..
        } = self.peek()?
        {
            self.eat_unconditional()?;
            self.eat(&TokenKind::Dot)?;

            let field = self.identifier()?;

            let loc = ().between(self.file_id(), tok, &field);
            Ok(Some(
                Expression::LabelAccess {
                    label: Path::ident(l.at(self.file_id(), tok)).at(self.file_id(), tok),
                    field,
                }
                .at_loc(&loc),
            ))
        } else {
            Ok(None)
        }
    }

    #[trace_parser]
    pub fn pipeline_reference(&mut self) -> Result<Option<Loc<Expression>>> {
        let start = peek_for!(self, &TokenKind::Stage);
        // Peek here because we can't peek in the .ok_or_else below
        let next = self.peek()?;

        let parsed = self.first_successful(vec![
            &|s: &mut Self| s.pipeline_stage_reference(&start),
            &|s: &mut Self| s.pipeline_stage_status(&start),
        ])?;
        match parsed {
            Some(e) => Ok(Some(e)),
            None => Err(Diagnostic::from(UnexpectedToken {
                got: next,
                expected: vec![".", "("],
            })),
        }
    }

    #[trace_parser]
    pub fn pipeline_stage_reference(
        &mut self,
        stage_keyword: &Token,
    ) -> Result<Option<Loc<Expression>>> {
        peek_for!(self, &TokenKind::OpenParen);

        self.unit_context
            .ensure_unit_allows_pipeline_ref(stage_keyword.loc())?;

        let next = self.peek()?;
        let reference = match next.kind {
            TokenKind::Plus => {
                let start = self.eat_unconditional()?;
                let offset = self.expression(ExprBraces::Allow)?;

                PipelineStageReference::Relative(
                    TypeExpression::ConstGeneric(Box::new(offset.clone())).between(
                        self.file_id(),
                        &start,
                        &offset,
                    ),
                )
            }
            TokenKind::Minus => {
                let start = self.eat_unconditional()?;
                let offset = self.expression(ExprBraces::Allow)?;
                let texpr = TypeExpression::ConstGeneric(Box::new(
                    Expression::UnaryOperator(
                        spade_ast::UnaryOperator::Sub.at(self.file_id(), &next.span),
                        Box::new(offset.clone()),
                    )
                    .between(self.file_id(), &start, &offset),
                ))
                .between(self.file_id(), &start, &offset);
                PipelineStageReference::Relative(texpr)
            }
            TokenKind::Identifier(_) => PipelineStageReference::Absolute(self.identifier()?),
            _ => {
                return Err(Diagnostic::from(UnexpectedToken {
                    got: next,
                    expected: vec!["+", "-", "identifier"],
                }));
            }
        };

        let close_paren = self.eat(&TokenKind::CloseParen)?;

        self.eat(&TokenKind::Dot)?;

        let ident = self.identifier()?;

        Ok(Some(
            Expression::PipelineReference {
                stage_kw_and_reference_loc: ().between(
                    self.file_id(),
                    &stage_keyword.span,
                    &close_paren.span,
                ),
                stage: reference,
                name: ident,
            }
            .between(self.file_id(), &stage_keyword.span, &ident),
        ))
    }

    #[trace_parser]
    pub fn pipeline_stage_status(
        &mut self,
        stage_keyword: &Token,
    ) -> Result<Option<Loc<Expression>>> {
        peek_for!(self, &TokenKind::Dot);

        let ident = self.identifier()?;

        match ident.inner.as_str() {
            "valid" => Ok(Some(Expression::StageValid.between(
                self.file_id(),
                stage_keyword,
                &ident,
            ))),
            "ready" => Ok(Some(Expression::StageReady.between(
                self.file_id(),
                stage_keyword,
                &ident,
            ))),
            other => Err(Diagnostic::error(
                ident,
                format!("Expected `ready` or `valid`, got `{other}`"),
            )
            .primary_label("Expected `ready` or `valid`")),
        }
    }

    #[trace_parser]
    fn argument_list(&mut self, braces: ExprBraces) -> Result<Option<Loc<ArgumentList>>> {
        enum ListKind {
            Paren, // (expr, expr, ...) / (id: expr, id:, ...)
            Brace, // { id: expr, id, ... } / $(id: expr, id, ...)
        }

        enum ArgKind {
            Positional(Loc<Expression>),
            Named(Loc<NamedArgument>, Loc<()>),
        }

        let (closer_kind, list_kind) = match (self.peek()?.kind, braces) {
            (TokenKind::Dollar, _) => {
                let dollar = self.eat_unconditional()?;
                let loc = ().at(self.file_id(), &dollar.span);

                self.diags.errors.push(
                    Diagnostic::warning(loc, "`$` syntax for named arguments is deprecated")
                        .primary_label("Use of deprecated named argument syntax"),
                );

                (TokenKind::CloseParen, ListKind::Brace)
            }
            (TokenKind::OpenBrace, ExprBraces::Forbid) => return Ok(None),
            (TokenKind::OpenBrace, ExprBraces::Allow) => (TokenKind::CloseBrace, ListKind::Brace),
            (TokenKind::OpenParen, _) => (TokenKind::CloseParen, ListKind::Paren),
            _ => return Ok(None),
        };

        let opener = self.eat_unconditional()?;

        let argument_list = match list_kind {
            ListKind::Brace => {
                let args = self
                    .comma_separated(Self::named_argument, &closer_kind)
                    .extra_expected(vec![":"])
                    .map_err(|e| {
                        let Ok(tok) = self.peek() else {
                            return e;
                        };
                        if tok.kind == TokenKind::Assignment {
                            e.span_suggest_replace(
                                "named arguments are specified with `:`",
                                // FIXME: expand into whitespace
                                // lifeguard: spade#309
                                tok.loc(),
                                ":",
                            )
                        } else {
                            e
                        }
                    })?
                    .into_iter()
                    .map(Loc::strip)
                    .collect();

                ArgumentList::Named(args)
            }
            ListKind::Paren => {
                let args = self
                    .comma_separated(
                        |s| {
                            let base = s.expression(ExprBraces::Allow)?;

                            if let Expression::Identifier(path) = &base.inner {
                                let next = s.peek()?;
                                if path.0.len() == 1 && matches!(next.kind, TokenKind::Colon) {
                                    s.eat_unconditional()?;

                                    // Safe index since we check the length earlier
                                    let name = *path.tail().unwrap_named();

                                    if let Some(value) = s.maybe_expression(ExprBraces::Allow)? {
                                        let loc = ().between(s.file_id(), &next, &value);
                                        Ok(ArgKind::Named(
                                            NamedArgument::Full(name, value)
                                                .between_locs(&name, &loc),
                                            loc,
                                        ))
                                    } else {
                                        let loc = ().at(s.file_id(), &next);
                                        Ok(ArgKind::Named(
                                            NamedArgument::Short(name).between_locs(&name, &loc),
                                            loc,
                                        ))
                                    }
                                } else {
                                    Ok(ArgKind::Positional(base))
                                }
                            } else {
                                Ok(ArgKind::Positional(base))
                            }
                        },
                        &closer_kind,
                    )
                    .extra_expected(vec![":"])
                    .map_err(|e| {
                        let Ok(tok) = self.peek() else {
                            return e;
                        };
                        if tok.kind == TokenKind::Assignment {
                            e.span_suggest_replace(
                                "named arguments are specified with `:`",
                                // FIXME: expand into whitespace
                                // lifeguard: spade#309
                                tok.loc(),
                                ":",
                            )
                        } else {
                            e
                        }
                    })?
                    .into_iter()
                    .collect::<Vec<_>>();

                match args.as_slice() {
                    [] => ArgumentList::Positional(vec![]),
                    [ArgKind::Positional(pos), rest @ ..] => {
                        let mut all_args = vec![pos.clone()];

                        for arg in rest {
                            match arg {
                                ArgKind::Named(named, named_part) => {
                                    return Err(Diagnostic::error(
                                        named,
                                        "Mixing positional and named arguments",
                                    )
                                    .primary_label("Expected another positional argument")
                                    .secondary_label(pos, "Because this is a positional argument")
                                    .span_suggest_remove(
                                        "If you meant to just pass `{name}`, remove the colon",
                                        named_part,
                                    ));
                                }
                                ArgKind::Positional(arg) => all_args.push(arg.clone()),
                            }
                        }
                        ArgumentList::Positional(all_args)
                    }
                    [ArgKind::Named(named, _), rest @ ..] => {
                        let mut all_args = vec![named.inner.clone()];

                        for arg in rest {
                            match arg {
                                ArgKind::Named(named, _) => all_args.push(named.inner.clone()),
                                ArgKind::Positional(arg) => {
                                    let base_diag = Diagnostic::error(
                                        arg,
                                        "Mixing positional and named arguments",
                                    )
                                    .primary_label("Expected a named argument")
                                    .secondary_label(named, "Because this is a named argument");

                                    return Err(if let Expression::Identifier(_) = &arg.inner {
                                        base_diag.span_suggest_insert_after("Consider adding `:` to make this a shorthand named argument", arg, ":")
                                    } else {
                                        base_diag.span_suggest_insert_before(
                                            "Consider specifying the argument name",
                                            arg,
                                            "/* name */: ",
                                        )
                                    });
                                }
                            }
                        }

                        ArgumentList::Named(all_args)
                    }
                }
            }
        };
        let end = self.eat_unconditional()?;
        let span = lspan(opener.span).merge(lspan(end.span));
        Ok(Some(argument_list.at(self.file_id(), &span)))
    }
    #[trace_parser]
    fn named_argument(&mut self) -> Result<Loc<NamedArgument>> {
        // This is a named arg
        let name = self.identifier()?;
        if self.peek_and_eat(&TokenKind::Colon)?.is_some() {
            let value = self.expression(ExprBraces::Allow)?;

            let span = name.span.merge(value.span);

            Ok(NamedArgument::Full(name, value).at(self.file_id(), &span))
        } else {
            Ok(NamedArgument::Short(name).at(self.file_id(), &name))
        }
    }

    #[trace_parser]
    pub fn type_expression(&mut self) -> Result<Loc<TypeExpression>> {
        if let Some(val) = self.bool_literal()? {
            Ok(TypeExpression::Bool(val.inner).at_loc(&val))
        } else if let Some(val) = self.int_literal()? {
            Ok(TypeExpression::Integer(val.inner.clone().as_signed()).at_loc(&val))
        } else if let Some(val) = self.str_literal()? {
            Ok(TypeExpression::String(val.inner.clone()).at_loc(&val))
        } else if self.peek_kind(&TokenKind::OpenBrace)? {
            let (expr, span) = self.surrounded(
                &TokenKind::OpenBrace,
                |s| s.expression(ExprBraces::Allow),
                &TokenKind::CloseBrace,
            )?;
            Ok(TypeExpression::ConstGeneric(Box::new(expr)).at(self.file_id(), &span))
        } else {
            let inner = self.type_spec(false)?;

            Ok(TypeExpression::TypeSpec(Box::new(inner.clone())).at_loc(&inner))
        }
    }

    // Types
    #[trace_parser]
    pub fn type_spec(&mut self, accept_impl: bool) -> Result<Loc<TypeSpec>> {
        if let Some(inv) = self.peek_and_eat(&TokenKind::Inv)? {
            let rest = self.type_expression()?;
            Ok(TypeSpec::Inverted(Box::new(rest.clone())).between(self.file_id(), &inv, &rest))
        } else if let Some(tilde) = self.peek_and_eat(&TokenKind::Tilde)? {
            return Err(Diagnostic::error(
                tilde.clone(),
                "The syntax for inverted ports has changed from ~ to inv",
            )
            .primary_label("~ cannot be used in a type")
            .span_suggest("Consider using inv", tilde, "inv "));
        } else if let Some(amp) = self.peek_and_eat(&TokenKind::Ampersand)? {
            if let Some(mut_) = self.peek_and_eat(&TokenKind::Mut)? {
                return Err(Diagnostic::error(
                    ().at(self.file_id(), &mut_),
                    "The syntax of `&mut` has changed to `inv`",
                )
                .primary_label("`&mut` is now written as `inv`")
                .span_suggest_replace(
                    "Consider using `inv`",
                    ().between(self.file_id(), &amp, &mut_),
                    "inv",
                ));
            }

            let rest = self.type_expression()?;
            Ok(TypeSpec::CopyView(Box::new(rest.clone())).between(self.file_id(), &amp, &rest))
        } else if let Some(amp) = self.peek_and_eat(&TokenKind::LogicalAnd)? {
            let rest = self.type_expression()?;
            Ok(TypeSpec::CopyView(Box::new(
                TypeExpression::TypeSpec(Box::new(
                    TypeSpec::CopyView(Box::new(rest.clone())).between(self.file_id(), &amp, &rest),
                ))
                .between(self.file_id(), &amp, &rest),
            ))
            .between(self.file_id(), &amp, &rest))
        } else if let Some(r#impl) = self.peek_and_eat(&TokenKind::Impl)? {
            let traits = self
                .token_separated(
                    Self::trait_spec,
                    &TokenKind::Plus,
                    vec![
                        TokenKind::Assignment,
                        TokenKind::Comma,
                        TokenKind::CloseBrace,
                        TokenKind::CloseParen,
                        TokenKind::Gt,
                        TokenKind::OpenBrace,
                    ],
                )
                .extra_expected(vec!["identifier"])?
                .into_iter()
                .map(|spec| {
                    let loc = ().at_loc(&spec.path);
                    spec.at_loc(&loc)
                })
                .collect::<Vec<_>>();

            let span_end = traits.last().map(|t| t.span).unwrap_or(r#impl.loc().span);

            if !accept_impl {
                return Err(Diagnostic::error(
                    ().between(self.file_id(), &r#impl, &span_end),
                    "`impl Trait` syntax cannot be used in this context",
                )
                .primary_label("`impl Trait` type cannot be used in this context")
                .note("`impl Trait` can only be used inside unit parameters"));
            }

            Ok(TypeSpec::Impl(traits).between(self.file_id(), &r#impl, &span_end))
        } else if let Some(tuple) = self.tuple_spec()? {
            Ok(tuple)
        } else if let Some(array) = self.array_spec()? {
            Ok(array)
        } else {
            if !self.peek_cond(TokenKind::is_identifier, "Identifier")? {
                return Err(Diagnostic::from(UnexpectedToken {
                    got: self.peek()?,
                    expected: vec!["type"],
                }));
            }
            // Single type, maybe with generics
            let (path, span) = self.path()?.separate();

            if path.to_named_strs().as_slice() == [Some("_")] {
                return Ok(TypeSpec::Wildcard.at(self.file_id(), &span));
            }

            // Check if this type has generic params
            let generics = if self.peek_kind(&TokenKind::Lt)? {
                let generic_start = self.eat_unconditional()?;
                let type_exprs = self
                    .comma_separated(|s| s.type_expression(), &TokenKind::Gt)
                    .extra_expected(vec!["type expression"])?;
                let generic_end = self.eat(&TokenKind::Gt)?;
                Some(type_exprs.between(self.file_id(), &generic_start.span, &generic_end.span))
            } else {
                None
            };

            let span_end = generics.as_ref().map(|g| g.span).unwrap_or(span);
            Ok(TypeSpec::Named(path, generics).between(self.file_id(), &span, &span_end))
        }
    }

    #[trace_parser]
    pub fn tuple_spec(&mut self) -> Result<Option<Loc<TypeSpec>>> {
        let start = peek_for!(self, &TokenKind::OpenParen);
        if self.peek_and_eat(&TokenKind::Comma)?.is_some() {
            let closer = self.eat(&TokenKind::CloseParen)?;
            return Ok(Some(TypeSpec::Tuple(vec![]).between(
                self.file_id(),
                &start,
                &closer,
            )));
        }

        let inner = self
            .comma_separated(|s| s.type_expression(), &TokenKind::CloseParen)
            .no_context()?;
        let end = self.eat(&TokenKind::CloseParen)?;

        let span = lspan(start.span).merge(lspan(end.span));

        Ok(Some(TypeSpec::Tuple(inner).at(self.file_id(), &span)))
    }

    #[trace_parser]
    pub fn array_spec(&mut self) -> Result<Option<Loc<TypeSpec>>> {
        let start = peek_for!(self, &TokenKind::OpenBracket);

        let inner = self.type_expression()?;

        if let Some(end) = self.peek_and_eat(&TokenKind::CloseBracket)? {
            return Err(Diagnostic::error(
                ().between_locs(&start.loc(), &end.loc()),
                "missing array size",
            )
            .primary_label("missing size for this array type")
            .note("array types need a specified size")
            .span_suggest_insert_before("insert a size here", end, "; /* N */"));
        }

        self.eat(&TokenKind::Semi)?;

        let size = self.type_expression()?;

        let end = self.eat(&TokenKind::CloseBracket)?;

        Ok(Some(
            TypeSpec::Array {
                inner: Box::new(inner),
                size: Box::new(size),
            }
            .between(self.file_id(), &start, &end),
        ))
    }

    /// A name with an associated type, as used in argument definitions as well
    /// as struct definitions
    ///
    /// name: Type
    #[trace_parser]
    pub fn name_and_type(&mut self, accept_impl: bool) -> Result<(Loc<Identifier>, Loc<TypeSpec>)> {
        let name = self.identifier()?;
        self.eat(&TokenKind::Colon)?;
        let t = self.type_spec(accept_impl)?;
        Ok((name, t))
    }

    #[trace_parser]
    pub fn pattern(&mut self) -> Result<Loc<Pattern>> {
        let result = self.first_successful(vec![
            &|s| {
                let start = peek_for!(s, &TokenKind::OpenParen);
                let inner = s
                    .comma_separated(Self::pattern, &TokenKind::CloseParen)
                    .no_context()?;
                let end = s.eat(&TokenKind::CloseParen)?;

                Ok(Some(Pattern::Tuple(inner).between(
                    s.file_id(),
                    &start.span,
                    &end.span,
                )))
            },
            &|s| {
                let start = peek_for!(s, &TokenKind::OpenBracket);
                let inner = s
                    .comma_separated(Self::pattern, &TokenKind::CloseBracket)
                    .no_context()?;
                let end = s.eat(&TokenKind::CloseBracket)?;
                Ok(Some(Pattern::Array(inner).between(
                    s.file_id(),
                    &start.span,
                    &end.span,
                )))
            },
            &|s| {
                Ok(s.int_literal()?
                    // Map option, then map Loc
                    .map(|val| val.map(Pattern::Integer)))
            },
            &|s| {
                Ok(s.bool_literal()?
                    // Map option, then map Loc
                    .map(|val| val.map(Pattern::Bool)))
            },
            &|s| Ok(s.ascii_char_literal()?.map(|val| val.map(Pattern::Integer))),
            &|s| {
                let wire = peek_for!(s, &TokenKind::Wire);

                let path = s.path()?;
                Ok(Some(
                    Pattern::Path {
                        wire: Some(().at(s.file_id(), &wire.span)),
                        path: path.clone(),
                    }
                    .at(s.file_id(), &path),
                ))
            },
            &|s| {
                let path = s.path()?;
                let path_span = path.span;

                if path.0.len() == 1 && s.peek_kind(&TokenKind::At)? {
                    s.eat_unconditional()?;

                    let name = *path.tail().unwrap_named();
                    let inner = s.pattern()?;
                    let inner_span = inner.span;

                    Ok(Some(Pattern::Bound(name, Box::new(inner)).between(
                        s.file_id(),
                        &path_span,
                        &inner_span,
                    )))
                } else if let Some(start_paren) = s.peek_and_eat(&TokenKind::OpenParen)? {
                    let inner = s
                        .comma_separated(Self::pattern, &TokenKind::CloseParen)
                        .no_context()?;
                    let end_paren = s.eat(&TokenKind::CloseParen)?;

                    Ok(Some(
                        Pattern::Type(
                            path,
                            ArgumentPattern::Positional(inner).between(
                                s.file_id(),
                                &start_paren.span,
                                &end_paren.span,
                            ),
                        )
                        .between(s.file_id(), &path_span, &end_paren.span),
                    ))
                } else if let Some(start_dollar) = s.peek_and_eat(&TokenKind::Dollar)? {
                    s.eat(&TokenKind::OpenParen)?;
                    let inner_parser = |s: &mut Self| {
                        let lhs = s.identifier()?;
                        let rhs = if s.peek_and_eat(&TokenKind::Colon)?.is_some() {
                            Some(s.pattern()?)
                        } else {
                            None
                        };

                        Ok((lhs, rhs))
                    };
                    let inner = s
                        .comma_separated(inner_parser, &TokenKind::CloseParen)
                        .extra_expected(vec![":"])?;
                    let end_brace = s.eat(&TokenKind::CloseParen)?;

                    s.diags.errors.push(
                        Diagnostic::warning(
                            start_dollar.loc(),
                            "`$` syntax for named arguments is deprecated",
                        )
                        .primary_label("Use of deprecated named argument syntax"),
                    );

                    Ok(Some(
                        Pattern::Type(
                            path,
                            ArgumentPattern::Named(inner).between(
                                s.file_id(),
                                &start_dollar.span,
                                &end_brace.span,
                            ),
                        )
                        .between(s.file_id(), &path_span, &end_brace.span),
                    ))
                } else if let Some(start_brace) = s.peek_and_eat(&TokenKind::OpenBrace)? {
                    let inner_parser = |s: &mut Self| {
                        let lhs = s.identifier()?;
                        let rhs = if s.peek_and_eat(&TokenKind::Colon)?.is_some() {
                            Some(s.pattern()?)
                        } else {
                            None
                        };

                        Ok((lhs, rhs))
                    };
                    let inner = s
                        .comma_separated(inner_parser, &TokenKind::CloseBrace)
                        .extra_expected(vec![":"])?;
                    let end_brace = s.eat(&TokenKind::CloseBrace)?;

                    Ok(Some(
                        Pattern::Type(
                            path,
                            ArgumentPattern::Named(inner).between(
                                s.file_id(),
                                &start_brace.span,
                                &end_brace.span,
                            ),
                        )
                        .between(s.file_id(), &path_span, &end_brace.span),
                    ))
                } else {
                    Ok(Some(
                        Pattern::Path {
                            wire: None,
                            path: path.clone(),
                        }
                        .at(s.file_id(), &path),
                    ))
                }
            },
        ])?;

        if let Some(result) = result {
            Ok(result)
        } else {
            Err(Diagnostic::from(UnexpectedToken {
                got: self.eat_unconditional()?,
                expected: vec!["Pattern"],
            }))
        }
    }

    #[trace_parser]
    pub fn statements(
        &mut self,
        allow_stages: bool,
    ) -> Result<(Vec<Loc<Statement>>, Option<Loc<Expression>>)> {
        let (mut statements, mut final_expr): (_, Option<Loc<Expression>>) = (vec![], None);

        while !self.peek_kind(&TokenKind::CloseBrace)? {
            let (new_statements, new_final) = self.block_statements(allow_stages)?;

            if let Some(old) = &final_expr {
                let loc = old.loc();
                statements
                    .push(Statement::Expression(old.clone(), AttributeList::empty()).at_loc(&loc));
            }

            match (
                final_expr,
                new_final
                    .as_ref()
                    .map(|f| f.loc())
                    .or_else(|| new_statements.last().map(|s| s.loc())),
            ) {
                (Some(old), Some(new)) => {
                    Diagnostic::error(&old, "Expected a `;` after this expression.")
                        .secondary_label(new, "Required because it is followed by this")
                        .help("Only the last expression to be returned can be without a semicolon")
                        .handle_in(&mut self.diags);
                }
                _ => {}
            }
            statements.extend(new_statements);

            final_expr = new_final
        }

        Ok((statements, final_expr))
    }

    pub fn block_statements(
        &mut self,
        allow_stages: bool,
    ) -> Result<(Vec<Loc<Statement>>, Option<Loc<Expression>>)> {
        fn semi_validator(next: Token) -> Result<TokenKind> {
            match next.kind {
                TokenKind::GreekQuestionMark => Err(Diagnostic::error(
                    next.clone(),
                    "Expected `;`, got a greek question mark (;)".to_string(),
                )
                .help("The greek question mark (;) looks similar to the normal `;` character")),
                other => Ok(other),
            }
        }
        let semi_continuation = |inner: Loc<Statement>, parser: &mut Parser| {
            let next = parser.peek()?;
            let span = next.loc();
            match semi_validator(next) {
                Ok(TokenKind::Semi) => {
                    parser.eat_unconditional()?;
                    Ok(inner)
                }
                Ok(other) => {
                    Diagnostic::error(span, format!("Expected `;`, got `{}`", other.as_str()))
                        .primary_label("Expected `;`")
                        .span_suggest_insert_after(
                            "You probably forgot to end this statement with a `;`",
                            &inner,
                            ";",
                        )
                        .handle_in(&mut parser.diags);

                    Ok(inner)
                }
                Err(err) => Err(err),
            }
        };

        let mut final_expr = None;
        let members = self.keyword_peeking_parser_or_else_seq(
            vec![
                Box::new(BindingParser {}.then(semi_continuation)),
                Box::new(MemoryParser {}.then(semi_continuation)),
                Box::new(RegisterParser {}.then(semi_continuation).then(
                    move |statement, _parser| {
                        if let Statement::PipelineRegMarker(_, _) = statement.inner
                            && !allow_stages
                        {
                            return Err(Diagnostic::error(
                                statement.loc(),
                                "stage outside pipeline",
                            )
                            .primary_label("stage is not allowed here")
                            .note("stages are only allowed in the root block of a pipeline"));
                        }
                        Ok(statement)
                    },
                )),
                Box::new(DeclParser {}.then(semi_continuation)),
                Box::new(LabelParser {}),
                Box::new(AssertParser {}.then(semi_continuation)),
                Box::new(SetParser {}.then(semi_continuation)),
                Box::new(EnumParser {}.map(|s| Ok(Statement::Type(s.clone()).at_loc(&s)))),
                Box::new(StructParser {}.map(|s| Ok(Statement::Type(s.clone()).at_loc(&s)))),
                Box::new(TypeAliasParser {}.map(|s| Ok(Statement::Type(s.clone()).at_loc(&s)))),
            ],
            true,
            vec![|tok| tok == &TokenKind::CloseBrace],
            |parser, attrs| {
                let start_token = parser.peek()?;
                if parser.peek_kind(&TokenKind::CloseBrace)? {
                    parser.disallow_attributes(&attrs, &start_token)?;
                    return Ok(None);
                }
                let (expr, loc) = parser
                    .non_comptime_expression(ExprBraces::Allow)?
                    .separate_loc();
                if matches!(semi_validator(parser.peek()?)?, TokenKind::Semi) {
                    parser.eat_unconditional()?;
                    Ok(Some(Statement::Expression(expr, attrs).at_loc(&loc)))
                } else {
                    parser.disallow_attributes(&attrs, &start_token)?;
                    // no semicolon afterwards - set as return value and break out of loop
                    final_expr = Some(expr);
                    Ok(None)
                }
            },
        )?;

        Ok((members, final_expr))
    }

    #[trace_parser]
    pub fn parameter(
        &mut self,
        accept_impl: bool,
    ) -> Result<(
        AttributeList,
        Option<Loc<WireMarker>>,
        Loc<Identifier>,
        Loc<TypeSpec>,
    )> {
        let attrs = self.attributes()?;
        let wire = self
            .peek_and_eat(&TokenKind::Wire)?
            .map(|w| WireMarker {}.at(self.file_id(), &w));
        let (name, ty) = self.name_and_type(accept_impl)?;

        Ok((attrs, wire, name, ty))
    }

    #[trace_parser]
    pub fn parameter_list(&mut self, accept_impl: bool) -> Result<ParameterList> {
        let mut first_attrs = self.attributes()?;
        let mut first_wire = self
            .peek_and_eat(&TokenKind::Wire)?
            .map(|w| WireMarker {}.at(self.file_id(), &w));

        let amp = self.peek_and_eat(&TokenKind::Ampersand)?;

        let self_ = if self.peek_cond(
            |tok| matches!(tok, TokenKind::Identifier(i) if i.as_str() == "self"),
            "Expected argument",
        )? {
            let self_tok = self.eat_unconditional()?;
            self.peek_and_eat(&TokenKind::Comma)?;
            let attrs;
            (first_attrs, attrs) = (AttributeList::empty(), first_attrs);
            let wire;
            (first_wire, wire) = (None, first_wire);
            if let Some(amp_tok) = amp {
                Some((
                    attrs.between(self.file_id(), &amp_tok, &self_tok),
                    wire,
                    Some(amp_tok.loc()),
                ))
            } else {
                Some((attrs.at(self.file_id(), &self_tok), wire, None))
            }
        } else if let Some(amp_tok) = amp {
            return Err(UnexpectedToken {
                got: amp_tok,
                expected: vec!["`self`"],
            }
            .into());
        } else {
            None
        };

        let mut args = self
            .comma_separated(|s| s.parameter(accept_impl), &TokenKind::CloseParen)
            .no_context()?;

        if !first_attrs.is_empty() {
            let Some(first_arg) = args.first_mut() else {
                // At this point this parser will definitely fail, we run it just for its diagnostic
                self.eat_cond(TokenKind::is_identifier, "Identifier")?;
                unreachable!();
            };

            // Patch attributes into the first parameter
            first_arg.0 = first_attrs;
        }
        if let Some(wire) = first_wire {
            let Some(first_arg) = args.first_mut() else {
                // At this point this parser will definitely fail, we run it just for its diagnostic
                self.eat_cond(TokenKind::is_identifier, "Identifier")?;
                unreachable!();
            };
            first_arg.1 = Some(wire);
        }

        Ok(ParameterList { self_, args })
    }

    #[tracing::instrument(skip(self))]
    pub fn type_parameter_list(&mut self) -> Result<ParameterList> {
        Ok(ParameterList::without_self(
            self.comma_separated(|s| s.parameter(false), &TokenKind::CloseBrace)
                .no_context()?,
        ))
    }

    #[trace_parser]
    pub fn type_param(&mut self) -> Result<Loc<TypeParam>> {
        // If this is a type level integer
        if let Some(_hash) = self.peek_and_eat(&TokenKind::Hash)? {
            let meta_type = self.identifier()?;
            let name = self.identifier()?;
            let loc = ().between_locs(&meta_type, &name);

            let default = if self.peek_and_eat(&TokenKind::Assignment)?.is_some() {
                Some(self.type_expression()?)
            } else {
                None
            };

            Ok(TypeParam::TypeWithMeta {
                meta: meta_type,
                name,
                default,
            }
            .at_loc(&loc))
        } else {
            let (id, loc) = self.identifier()?.separate();
            let traits = if self.peek_and_eat(&TokenKind::Colon)?.is_some() {
                self.token_separated(
                    Self::trait_spec,
                    &TokenKind::Plus,
                    vec![TokenKind::Assignment, TokenKind::Comma, TokenKind::Gt],
                )
                .no_context()?
                .into_iter()
                .map(|spec| {
                    let loc = ().at_loc(&spec.path);
                    spec.at_loc(&loc)
                })
                .collect()
            } else {
                vec![]
            };
            let default = if self.peek_and_eat(&TokenKind::Assignment)?.is_some() {
                Some(self.type_expression()?)
            } else {
                None
            };
            Ok(TypeParam::TypeName {
                name: id,
                traits,
                default,
            }
            .at(self.file_id(), &loc))
        }
    }

    #[trace_parser]
    pub fn generics_list(&mut self) -> Result<Option<Loc<Vec<Loc<TypeParam>>>>> {
        if self.peek_kind(&TokenKind::Lt)? {
            let (params, loc) = self.surrounded(
                &TokenKind::Lt,
                |s| {
                    s.comma_separated(Self::type_param, &TokenKind::Gt)
                        .extra_expected(vec!["type parameter"])
                },
                &TokenKind::Gt,
            )?;
            Ok(Some(params.at_loc(&loc)))
        } else {
            Ok(None)
        }
    }

    #[trace_parser]
    pub fn generic_spec_list(&mut self) -> Result<Option<Loc<Vec<Loc<TypeExpression>>>>> {
        if self.peek_kind(&TokenKind::Lt)? {
            let (params, loc) = self.surrounded(
                &TokenKind::Lt,
                |s| {
                    s.comma_separated(|s| s.type_expression(), &TokenKind::Gt)
                        .extra_expected(vec!["type spec"])
                },
                &TokenKind::Gt,
            )?;
            Ok(Some(params.at_loc(&loc)))
        } else {
            Ok(None)
        }
    }

    #[trace_parser]
    pub fn trait_spec(&mut self) -> Result<TraitSpec> {
        let path = self.path()?;
        let mut type_params = self.generic_spec_list()?;
        let mut paren_syntax = false;

        if self.peek_cond(|tok| tok == &TokenKind::OpenParen, "(")? {
            let param_tuple_type = self.tuple_spec()?.unwrap().map(|tuple| {
                let TypeSpec::Tuple(contents) = tuple else {
                    unreachable!();
                };

                TypeExpression::TypeSpec(Box::new(Loc::nowhere(TypeSpec::Tuple(contents))))
            });

            let start = param_tuple_type.loc();
            let (return_type, end) = if self.peek_and_eat(&TokenKind::SlimArrow)?.is_some() {
                let ty = self.type_expression()?;
                let loc = ty.loc();
                (ty, loc)
            } else {
                let dummy = Loc::nowhere(TypeExpression::TypeSpec(Box::new(Loc::nowhere(
                    TypeSpec::Tuple(vec![]),
                ))));
                (dummy, param_tuple_type.loc())
            };

            let mut new_type_params = type_params.unwrap_or(vec![].nowhere()).inner;
            new_type_params.extend_from_slice(&[param_tuple_type, return_type]);
            type_params = Some(new_type_params.between_locs(&start, &end));

            paren_syntax = true;
        };

        Ok(TraitSpec {
            path,
            type_params,
            paren_syntax,
        })
    }

    fn disallow_attributes(&self, attributes: &AttributeList, item_start: &Token) -> Result<()> {
        if attributes.0.is_empty() {
            Ok(())
        } else {
            Err(Diagnostic::error(
                ().between_locs(attributes.0.first().unwrap(), attributes.0.last().unwrap()),
                "invalid attribute location",
            )
            .primary_label("attributes are not allowed here")
            .secondary_label(
                item_start.loc(),
                format!("{} cannot have attributes", item_start.kind.as_str()),
            )
            .note("attributes are allowed on modules, `use` aliases, traits, structs, enums, their variants functions, entities and pipelines"))
        }
    }

    fn disallow_visibility(&self, visibility: &Loc<Visibility>, item_start: &Token) -> Result<()> {
        if visibility.inner == Visibility::Implicit {
            Ok(())
        } else {
            Err(
                Diagnostic::error(visibility, "invalid visibility marker location")
                    .primary_label("visibility markers are not allowed here")
                    .secondary_label(
                        item_start.loc(),
                        format!(
                            "{} cannot have a visibility marker",
                            item_start.kind.as_str()
                        ),
                    ),
            )
        }
    }

    pub fn pipeline_latency(&mut self) -> Result<PipelineLatency> {
        if let Some(din) = self.peek_and_eat(&TokenKind::Dyn)? {
            Ok(PipelineLatency::Dynamic(din.loc()))
        } else {
            Ok(PipelineLatency::Fixed(self.type_expression()?))
        }
    }

    pub fn unit_kind(&mut self, start_token: &Token) -> Result<Option<Loc<UnitKind>>> {
        match start_token.kind {
            TokenKind::Pipeline => {
                self.eat_unconditional()?;
                let (latency, latency_span) = self.surrounded(
                    &TokenKind::OpenParen,
                    |s| match s.pipeline_latency() {
                        Ok(l) => Ok(l),
                        Err(diag) => Err(diag.secondary_label(
                            ().at(s.file_id(), start_token),
                            "Pipelines require `dyn` or a pipeline depth",
                        )),
                    },
                    &TokenKind::CloseParen,
                )?;

                Ok(Some(UnitKind::Pipeline(latency).between(
                    self.file_id(),
                    start_token,
                    &latency_span,
                )))
            }
            TokenKind::Function => {
                self.eat_unconditional()?;
                Ok(Some(UnitKind::Function.at(self.file_id(), start_token)))
            }
            TokenKind::Entity => {
                self.eat_unconditional()?;
                Ok(Some(UnitKind::Entity.at(self.file_id(), start_token)))
            }
            _ => Ok(None),
        }
    }

    #[trace_parser]
    #[tracing::instrument(skip(self))]
    fn visibility(&mut self) -> Result<Loc<Visibility>> {
        if let Some(pub_kw) = self.peek_and_eat(&TokenKind::Pub)? {
            if self.peek_and_eat(&TokenKind::OpenParen)?.is_some() {
                let next_token = self.peek()?;
                let visibility = match next_token.kind {
                    TokenKind::Identifier(ref name) => match name.as_str() {
                        "lib" => Some(Visibility::AtLib),
                        "self" => Some(Visibility::AtSelf),
                        "super" => Some(Visibility::AtSuper),
                        _ => None,
                    },
                    _ => None,
                };

                let Some(visibility) = visibility else {
                    return Err(Diagnostic::error(
                        next_token,
                        "Expected `self`, `super` or `lib`",
                    ));
                };

                self.eat_unconditional()?;

                let Some(close_parens) = self.peek_and_eat(&TokenKind::CloseParen)? else {
                    let next_token = self.peek()?;
                    return Err(Diagnostic::error(next_token, "Expected closing `)`"));
                };

                Ok(visibility.between_locs(&pub_kw.loc(), &close_parens.loc()))
            } else {
                Ok(Visibility::Public.at_loc(&pub_kw.loc()))
            }
        } else {
            Ok(Visibility::Implicit.nowhere())
        }
    }

    #[trace_parser]
    #[tracing::instrument(skip(self))]
    pub fn unit_head(
        &mut self,
        attributes: &AttributeList,
        visibility: &Loc<Visibility>,
    ) -> Result<Option<Loc<UnitHead>>> {
        let unsafe_token = self.peek_and_eat(&TokenKind::Unsafe)?;
        let extern_token = self.peek_and_eat(&TokenKind::Extern)?;
        let start_token = self.peek()?;
        let Some(unit_kind) = self.unit_kind(&start_token)? else {
            if let Some(prev) = unsafe_token.or(extern_token) {
                return Err(Diagnostic::error(
                    start_token,
                    "Expected `fn`, `entity` or `pipeline`",
                )
                .primary_label("Expected `fn`, `entity` or `pipeline`")
                .secondary_label(prev, "Because of this keyword"));
            } else {
                return Ok(None);
            }
        };

        let name = self.identifier()?;

        let type_params = self.generics_list()?;

        // Input types
        let (inputs, inputs_loc) = self.surrounded(
            &TokenKind::OpenParen,
            |s| s.parameter_list(true),
            &TokenKind::CloseParen,
        )?;
        let inputs = inputs.at_loc(&inputs_loc);

        // Return type
        let output_type = if let Some(arrow) = self.peek_and_eat(&TokenKind::SlimArrow)? {
            Some((arrow.loc(), self.type_spec(false)?))
        } else {
            None
        };

        let where_clauses = self.where_clauses()?;

        let end = output_type
            .as_ref()
            .map(|o| o.1.loc())
            .unwrap_or(inputs.loc());

        Ok(Some(
            UnitHead {
                visibility: visibility.clone(),
                unsafe_token: unsafe_token.clone().map(|token| token.loc()),
                extern_token: extern_token.clone().map(|token| token.loc()),
                attributes: attributes.clone(),
                unit_kind,
                name,
                inputs,
                output_type,
                type_params,
                where_clauses,
            }
            .between(
                self.file_id(),
                &unsafe_token.or(extern_token).unwrap_or(start_token),
                &end,
            ),
        ))
    }

    fn where_clauses(&mut self) -> Result<Vec<WhereClause>> {
        if let Some(where_kw) = self.peek_and_eat(&TokenKind::Where)? {
            let clauses = self
                .token_separated(
                    |s| {
                        if s.peek_cond(|t| matches!(t, &TokenKind::Identifier(_)), "identifier")? {
                            let name = s.path()?;
                            if let Some(_colon) = s.peek_and_eat(&TokenKind::Colon)? {
                                // We'll grandfather in the old : {} syntax for now
                                if s.peek_cond(
                                    |tok| tok == &TokenKind::OpenBrace || tok == &TokenKind::Semi,
                                    "{",
                                )? {
                                    let expression = s
                                        .surrounded(
                                            &TokenKind::OpenBrace,
                                            |p| p.expression(ExprBraces::Allow),
                                            &TokenKind::CloseBrace,
                                        )?
                                        .0;

                                    Ok(WhereClause::GenericInt {
                                        target: name,
                                        kind: spade_ast::Inequality::Eq,
                                        expression,
                                        if_unsatisfied: None,
                                    })
                                } else {
                                    let traits = s
                                        .token_separated(
                                            Self::trait_spec,
                                            &TokenKind::Plus,
                                            vec![
                                                TokenKind::Comma,
                                                TokenKind::OpenBrace,
                                                TokenKind::Semi,
                                            ],
                                        )
                                        .extra_expected(vec!["identifier"])?
                                        .into_iter()
                                        .map(|spec| {
                                            let loc = ().at_loc(&spec.path);
                                            spec.at_loc(&loc)
                                        })
                                        .collect();

                                    Ok(WhereClause::TraitBounds {
                                        target: name,
                                        traits,
                                    })
                                }
                            } else {
                                let next = s.eat_unconditional()?;
                                let inequality = match next.kind {
                                    TokenKind::Equals => Inequality::Eq,
                                    TokenKind::NotEquals => Inequality::Neq,
                                    TokenKind::Gt => Inequality::Gt,
                                    TokenKind::Ge => Inequality::Geq,
                                    TokenKind::Lt => Inequality::Lt,
                                    TokenKind::Le => Inequality::Leq,
                                    _ => {
                                        return Err(Diagnostic::from(UnexpectedToken {
                                            got: next,
                                            expected: vec![":", "==", "!=", ">", ">=", "<=", "<"],
                                        }));
                                    }
                                };

                                let expression = s.expression(ExprBraces::Forbid)?;

                                let if_unsatisfied = if s.peek_and_eat(&TokenKind::Else)?.is_some()
                                {
                                    let message = s.eat_unconditional()?;
                                    match message.kind {
                                        TokenKind::String(s) => Some(s),
                                        _ => {
                                            return Err(Diagnostic::from(UnexpectedToken {
                                                got: message,
                                                expected: vec!["\""],
                                            }));
                                        }
                                    }
                                } else {
                                    None
                                };

                                Ok(WhereClause::GenericInt {
                                    target: name,
                                    kind: inequality,
                                    expression,
                                    if_unsatisfied,
                                })
                            }
                        } else {
                            Err(Diagnostic::bug(
                                ().at(s.file_id(), &where_kw),
                                "Comma separated should not show this error",
                            ))
                        }
                    },
                    &TokenKind::Comma,
                    vec![TokenKind::OpenBrace, TokenKind::Semi],
                )
                .extra_expected(vec!["identifier"])?;

            Ok(clauses)
        } else {
            Ok(vec![])
        }
    }

    #[trace_parser]
    pub fn impl_body(&mut self) -> Result<(Vec<Loc<TypeDeclaration>>, Vec<Loc<Unit>>)> {
        let results = self.keyword_peeking_parser_seq(
            vec![
                Box::new(items::TypeAliasParser {}.map(|a| Ok((Some(a), None)))),
                Box::new(items::UnitParser {}.map(|u| Ok((None, Some(u))))),
            ],
            true,
            vec![|tok| tok == &TokenKind::CloseBrace],
        )?;

        let mut assoc_types = vec![];
        let mut units = vec![];

        for result in results {
            match result {
                (Some(a), _) => assoc_types.push(a),
                (_, Some(u)) => units.push(u),
                _ => {}
            }
        }

        Ok((assoc_types, units))
    }

    #[trace_parser]
    #[tracing::instrument(level = "debug", skip(self))]
    pub fn enum_variant(&mut self) -> Result<EnumVariant> {
        let attributes = self.attributes()?;

        let name = self.identifier()?;

        let args = if let Some(start) = self.peek_and_eat(&TokenKind::OpenBrace)? {
            let result = self.type_parameter_list()?;
            let end = self.eat(&TokenKind::CloseBrace)?;
            Some(result.between(self.file_id(), &start, &end))
        } else if self.peek_kind(&TokenKind::Comma)? || self.peek_kind(&TokenKind::CloseBrace)? {
            None
        } else {
            let token = self.peek()?;
            let message = unexpected_token_message(&token.kind, "`{`, `,` or `}`");
            // FIXME: Error::Eof => Diagnostic
            let mut err = Diagnostic::error(token, message);
            self.maybe_suggest_brace_enum_variant(&mut err)?;
            return Err(err);
        };

        Ok(EnumVariant {
            attributes,
            name,
            args,
        })
    }

    fn maybe_suggest_brace_enum_variant(&mut self, err: &mut Diagnostic) -> Result<bool> {
        let open_paren = match self.peek_and_eat(&TokenKind::OpenParen)? {
            Some(open_paren) => open_paren.loc(),
            _ => return Ok(false),
        };
        let mut try_parameter_list = self.clone();
        if try_parameter_list.parameter_list(false).is_err() {
            return Ok(false);
        }
        let close_paren = match try_parameter_list.peek_and_eat(&TokenKind::CloseParen)? {
            Some(close_paren) => close_paren.loc(),
            _ => return Ok(false),
        };
        err.push_subdiagnostic(
            SuggestBraceEnumVariant {
                open_paren,
                close_paren,
            }
            .into(),
        );
        Ok(true)
    }

    // Parses `<identifier>=<subtree>` if `identifier` matches the specified identifier
    #[trace_parser]
    #[tracing::instrument(skip(self, value))]
    pub fn attribute_key_value<T>(
        &mut self,
        key: &str,
        value: impl Fn(&mut Self) -> Result<T>,
    ) -> Result<Option<(Loc<String>, T)>> {
        let next = self.peek()?;
        if matches!(next.kind, TokenKind::Identifier(k) if k.as_str() == key) {
            self.eat_unconditional()?;

            self.eat(&TokenKind::Assignment)?;

            Ok(Some((
                key.to_string().at(self.file_id(), &next),
                value(self)?,
            )))
        } else {
            Ok(None)
        }
    }

    #[trace_parser]
    #[tracing::instrument(skip(self))]
    pub fn attribute_inner(&mut self) -> Result<Attribute> {
        let start = self.identifier()?;

        macro_rules! bool_or_payload {
            ($name:ident bool) => {
                let mut $name = false;
            };
            ($name:ident $rest:tt) => {
                let mut $name = None;
            };
        }
        macro_rules! rhs_or_present {
            ($name:ident, $tok:expr, $s:ident, bool) => {
                $name = true
            };
            ($name:ident, $tok:expr, $s:ident, $subparser:tt) => {{
                if let Some(prev) = &$name {
                    return Err(Diagnostic::error(
                        $tok,
                        format!("{} specified more than once", stringify!($name)),
                    )
                    .primary_label("Specified multiple times")
                    .secondary_label(prev, "Previously specified here")
                    .into());
                }

                $s.peek_and_eat(&TokenKind::Assignment)?;
                $name = Some($subparser?)
            }};
        }

        macro_rules! check_required {
            ($attr_token:expr, $name:ident) => {};
            ($attr_token:expr, $name:ident $required:ident) => {
                let $name = if let Some(inner) = $name {
                    inner
                } else {
                    return Err(Diagnostic::error(
                        $attr_token,
                        format!("Missing argument '{}'", stringify!($name)),
                    )
                    .primary_label(format!("Missing argument '{}'", stringify!($name)))
                    .into());
                };
            };
        }

        macro_rules! attribute_arg_parser {
            ($attr:expr, $self:expr, $s:ident, $result_struct:path{ $($name:ident $([$required:ident])?:  $assignment:tt),* }) => {
                {
                $( bool_or_payload!($name $assignment) );*;

                let params = vec![$(stringify!($name)),*];

                $self.surrounded(
                    &TokenKind::OpenParen, |$s| {
                        loop {
                            let next = $s.peek()?;
                            match &next.kind {
                                $(
                                    TokenKind::Identifier(ident) if ident.as_str() == stringify!($name) => {
                                        $s.eat_unconditional()?;
                                        rhs_or_present!($name, next, $s, $assignment);
                                    }
                                ),*
                                TokenKind::Identifier(_) => {
                                    return Err(Diagnostic::error(next, format!("Invalid parameter for {}", $attr))
                                        .primary_label("Invalid parameter")
                                        .note(if params.is_empty() {
                                            format!(
                                                "{} does not take any parameters",
                                                $attr
                                            )
                                        } else if params.len() == 1 {
                                            format!(
                                                "{} only takes the parameter {}",
                                                $attr,
                                                params[0]
                                            )
                                        } else {
                                            format!(
                                                "{} only takes the parameters {} or {}",
                                                $attr,
                                                params.iter().take(params.len()-1).join(", "),
                                                params[params.len() - 1]
                                            )
                                        })
                                        .into()
                                    )
                                }
                                TokenKind::Comma => {
                                    $s.eat_unconditional()?;
                                }
                                TokenKind::CloseParen => {
                                    break
                                },
                                _ => {
                                    return Err(Diagnostic::from(UnexpectedToken {
                                        got: next,
                                        expected: vec!["identifier", ",", ")"],
                                    }).into())
                                }
                            }
                        }

                        Ok(())
                    },
                    &TokenKind::CloseParen
                )?;

                $(check_required!($attr, $name $($required)?);)*

                $result_struct {
                    $($name),*
                }
            }
            }
        }

        match start.inner.as_str() {
            "spadec_intrinsic" => Ok(Attribute::SpadecIntrinsic),
            "spadec_paren_sugar" => Ok(Attribute::SpadecParenSugar),
            "verilog_attrs" => {
                let (entries, _) = self.surrounded(
                    &TokenKind::OpenParen,
                    |s| {
                        s.comma_separated(|s| s.verilog_attr(), &TokenKind::CloseParen)
                            .no_context()
                    },
                    &TokenKind::CloseParen,
                )?;
                Ok(Attribute::VerilogAttrs { entries })
            }
            "no_mangle" => {
                if self.peek_kind(&TokenKind::OpenParen)? {
                    let (all, _) = self.surrounded(
                        &TokenKind::OpenParen,
                        Self::identifier,
                        &TokenKind::CloseParen,
                    )?;
                    if all.inner.as_str() != "all" {
                        Err(Diagnostic::error(all, "Invalid attribute syntax")
                            .primary_label("Unexpected parameter to `#[no_mangle])")
                            .span_suggest_replace("Did you mean `#[no_mangle(all)]`?", all, "all"))
                    } else {
                        Ok(Attribute::NoMangle { all: true })
                    }
                } else {
                    Ok(Attribute::NoMangle { all: false })
                }
            }
            "fsm" => {
                if self.peek_kind(&TokenKind::OpenParen)? {
                    let (state, _) = self.surrounded(
                        &TokenKind::OpenParen,
                        Self::identifier,
                        &TokenKind::CloseParen,
                    )?;
                    Ok(Attribute::Fsm { state: Some(state) })
                } else {
                    Ok(Attribute::Fsm { state: None })
                }
            }
            "optimize" => {
                let (passes, _) = self.surrounded(
                    &TokenKind::OpenParen,
                    |s| {
                        s.comma_separated(|s| s.identifier(), &TokenKind::CloseParen)
                            .no_context()
                    },
                    &TokenKind::CloseParen,
                )?;

                Ok(Attribute::Optimize {
                    passes: passes
                        .into_iter()
                        .map(|loc| loc.map(|ident| ident.as_str().to_owned()))
                        .collect(),
                })
            }
            "deprecated" => {
                if self.peek_kind(&TokenKind::OpenParen)? {
                    Ok(attribute_arg_parser!(
                        start,
                        self,
                        s,
                        Attribute::Deprecated {
                            since: { s.str_literal().map(Option::unwrap) },
                            note: { s.str_literal().map(Option::unwrap) }
                        }
                    ))
                } else if self.peek_and_eat(&TokenKind::Assignment)?.is_some() {
                    let note = self.str_literal()?;
                    Ok(Attribute::Deprecated { since: None, note })
                } else {
                    Ok(Attribute::Deprecated {
                        since: None,
                        note: None,
                    })
                }
            }
            "surfer_translator" => {
                let (result, _) = self.surrounded(
                    &TokenKind::OpenParen,
                    |s| {
                        let tok = s.peek()?;
                        if let TokenKind::String(name) = tok.kind {
                            s.eat_unconditional()?;
                            Ok(Attribute::SurferTranslator(name))
                        } else {
                            Err(UnexpectedToken {
                                got: tok,
                                expected: vec!["string"],
                            }
                            .into())
                        }
                    },
                    &TokenKind::CloseParen,
                )?;
                Ok(result)
            }
            "inline" => Ok(Attribute::Inline),
            other => Err(
                Diagnostic::error(start, format!("Unknown attribute '{other}'"))
                    .primary_label("Unrecognised attribute"),
            ),
        }
    }

    #[trace_parser]
    fn verilog_attr(&mut self) -> Result<(Loc<Identifier>, Option<Loc<String>>)> {
        let key = self.identifier()?;
        let value = if self.peek_and_eat(&TokenKind::Assignment)?.is_some() {
            let token = self.eat_cond(TokenKind::is_string, "string")?;
            match &token.kind {
                TokenKind::String(val) => Some(val.clone().at_loc(&token.loc())),
                _ => unreachable!(),
            }
        } else {
            None
        };
        Ok((key, value))
    }

    #[trace_parser]
    pub fn attributes(&mut self) -> Result<AttributeList> {
        // peek_for!(self, &TokenKind::Hash)
        let mut result = AttributeList(vec![]);
        loop {
            if let Some(start) = self.peek_and_eat(&TokenKind::Hash)? {
                let (inner, loc) = self.surrounded(
                    &TokenKind::OpenBracket,
                    Self::attribute_inner,
                    &TokenKind::CloseBracket,
                )?;

                result.0.push(inner.between(self.file_id(), &start, &loc));
            } else if self.peek_cond(
                |tk| matches!(tk, TokenKind::OutsideDocumentation(_)),
                "Outside doc-comment",
            )? {
                let token = self.eat_unconditional()?;
                let TokenKind::OutsideDocumentation(doc) = token.kind else {
                    unreachable!("eat_cond should have checked this");
                };
                result
                    .0
                    .push(Attribute::Documentation { content: doc }.at(token.file_id, &token.span));
            } else {
                break;
            }
        }
        Ok(result)
    }

    pub fn macro_pattern(&mut self) -> Result<Loc<MacroPattern>> {
        let token = self.peek()?;

        let parse_enclosed_subpattern = |s: &mut Self, close_kind: TokenKind| {
            let open = s.eat_unconditional()?;
            let open_loc = open.loc();
            let mut parts = vec![];

            while s.peek()?.kind != close_kind {
                parts.push(s.macro_pattern()?);
            }

            let close = s.eat_unconditional()?;
            let close_loc = close.loc();

            Ok(MacroPattern::EnclosedSubpattern {
                parts,
                open_delim: open.kind.at_loc(&open_loc),
                close_delim: close.kind.at_loc(&close_loc),
            }
            .between_locs(&open_loc, &close_loc))
        };

        let error_stray_delimiter = |t: &Token, open: TokenKind| {
            Err(Diagnostic::error(
                t.loc(),
                "Stray closing delimiter found while parsing macro pattern",
            )
            .secondary_label(
                t.loc(),
                format!(
                    "`{}` found with no matching `{}`",
                    t.kind.as_str(),
                    open.as_str()
                ),
            ))
        };

        match token.kind {
            TokenKind::Dollar => {
                let dollar = self.eat_unconditional()?;
                let token = self.peek()?;

                match token.kind {
                    TokenKind::Identifier(_) => {
                        let name = self.identifier()?;
                        self.eat(&TokenKind::Colon)?;
                        let kind = self.identifier()?;

                        Ok(MacroPattern::Fragment { name, kind }.between(
                            self.file_id(),
                            &dollar,
                            &kind,
                        ))
                    }
                    TokenKind::OpenParen => {
                        self.eat_unconditional()?;
                        let mut parts = vec![];

                        while self.peek()?.kind != TokenKind::CloseParen {
                            parts.push(self.macro_pattern()?);
                        }

                        self.eat_unconditional()?;

                        let delim = {
                            let token = self.peek()?;
                            match token.kind {
                                TokenKind::OpenBrace
                                | TokenKind::OpenBracket
                                | TokenKind::OpenParen
                                | TokenKind::CloseBrace
                                | TokenKind::CloseBracket
                                | TokenKind::CloseParen => {
                                    return Err(Diagnostic::error(
                                        token.loc(),
                                        "Unexpected enclosing delimiter found while parsing macro pattern",
                                    )
                                    .secondary_label(
                                        token.loc(),
                                        format!("`{}` is an enclosing delimiter", token.kind.as_str()),
                                    )
                                    .note("Enclosing delimiters cannot be used in this context".to_string()));
                                }
                                // These denote repetitions (with no delimiter)
                                TokenKind::Asterisk | TokenKind::Plus | TokenKind::QuestionMark => {
                                    None
                                }
                                _ => {
                                    let token = self.eat_unconditional()?;
                                    let loc = token.loc();
                                    Some(token.kind.at_loc(&loc))
                                }
                            }
                        };

                        let reps = {
                            let token = self.peek()?;
                            match token.kind {
                                TokenKind::Asterisk => MacroRepetitions::Many0
                                    .at(self.file_id(), &self.eat_unconditional()?),
                                TokenKind::Plus => MacroRepetitions::Many1
                                    .at(self.file_id(), &self.eat_unconditional()?),
                                TokenKind::QuestionMark => MacroRepetitions::Optional
                                    .at(self.file_id(), &self.eat_unconditional()?),
                                _ => {
                                    return Err(Diagnostic::from(UnexpectedToken {
                                        got: token,
                                        expected: vec![
                                            TokenKind::Asterisk.as_str(),
                                            TokenKind::Plus.as_str(),
                                            TokenKind::QuestionMark.as_str(),
                                        ],
                                    }));
                                }
                            }
                        };

                        let end_loc = reps.loc();

                        Ok(
                            MacroPattern::RepeatedSubpattern { parts, delim, reps }.between(
                                self.file_id(),
                                &dollar,
                                &end_loc.span,
                            ),
                        )
                    }
                    _ => Err(Diagnostic::from(UnexpectedToken {
                        got: token,
                        expected: vec!["Identifier", TokenKind::OpenParen.as_str()],
                    })),
                }
            }
            TokenKind::OpenBrace => parse_enclosed_subpattern(self, TokenKind::CloseBrace),
            TokenKind::OpenBracket => parse_enclosed_subpattern(self, TokenKind::CloseBracket),
            TokenKind::OpenParen => parse_enclosed_subpattern(self, TokenKind::CloseParen),
            TokenKind::CloseBrace => error_stray_delimiter(&token, TokenKind::OpenBrace),
            TokenKind::CloseBracket => error_stray_delimiter(&token, TokenKind::OpenBracket),
            TokenKind::CloseParen => error_stray_delimiter(&token, TokenKind::OpenParen),
            _ => {
                let token = self.eat_unconditional()?;
                let loc = token.loc();
                Ok(MacroPattern::Token(token.kind.at_loc(&loc)).at_loc(&loc))
            }
        }
    }

    pub fn macro_template(&mut self) -> Result<Loc<Vec<Loc<TokenKind>>>> {
        self.enclosed_token_stream(&TokenKind::OpenBrace, &TokenKind::CloseBrace)
    }

    pub fn enclosed_token_stream(
        &mut self,
        open_token: &TokenKind,
        close_token: &TokenKind,
    ) -> Result<Loc<Vec<Loc<TokenKind>>>> {
        let (result, loc) = self.surrounded(
            open_token,
            |s| {
                let mut nesting = 0;
                let mut tokens = vec![];

                while &s.peek()?.kind != close_token || nesting > 0 {
                    let token = s.eat_unconditional()?;
                    let loc = token.loc();

                    if &token.kind == open_token {
                        nesting += 1;
                    } else if &token.kind == close_token {
                        nesting -= 1;
                    }

                    tokens.push(token.kind.at_loc(&loc));
                }

                Ok(tokens)
            },
            close_token,
        )?;

        Ok(result.at_loc(&loc))
    }

    #[trace_parser]
    #[tracing::instrument(skip(self))]
    pub fn module_body(&mut self) -> Result<ModuleBody> {
        let mut documentation = vec![];
        while self.peek_cond(
            |tk| matches!(tk, TokenKind::InsideDocumentation(_)),
            "Inside doc-comment",
        )? {
            let token = self.eat_unconditional()?;
            let TokenKind::InsideDocumentation(doc) = token.kind else {
                unreachable!("eat_cond should have checked this");
            };
            documentation.push(doc);
        }

        let members = self.keyword_peeking_parser_seq(
            vec![
                Box::new(items::UnitParser {}.map(|inner| Ok(Item::Unit(inner)))),
                Box::new(items::MacroDefParser {}.map(|inner| Ok(Item::MacroDef(inner)))),
                Box::new(items::TraitDefParser {}.map(|inner| Ok(Item::TraitDef(inner)))),
                Box::new(items::ImplBlockParser {}.map(|inner| Ok(Item::ImplBlock(inner)))),
                Box::new(items::StructParser {}.map(|inner| Ok(Item::Type(inner)))),
                Box::new(items::EnumParser {}.map(|inner| Ok(Item::Type(inner)))),
                Box::new(items::ModuleParser {}),
                Box::new(items::TypeAliasParser {}.map(|inner| Ok(Item::Type(inner)))),
                Box::new(items::UseParser {}.map(|inner| Ok(Item::Use(inner.0, inner.1)))),
            ],
            true,
            vec![],
        )?;
        Ok(ModuleBody {
            members,
            documentation,
        })
    }

    /// A module body which is not part of a `mod`. Errors if there is anything
    /// but an item found after the last item
    #[trace_parser]
    #[tracing::instrument(skip(self))]
    pub fn top_level_module_body(&mut self) -> Result<Loc<ModuleBody>> {
        let start_token = self.peek()?;
        let result = (|| {
            let result = self.module_body()?;
            let end_token = self.peek()?;

            Ok(result.between(self.file_id(), &start_token, &end_token))
        })();

        if !self.peek_kind(&TokenKind::Eof)? {
            let got = self.peek()?;
            Diagnostic::error(
                got.loc(),
                format!("expected item, got `{}`", got.kind.as_str()),
            )
            .primary_label("expected item")
            .handle_in(&mut self.diags);
        }

        match result {
            Ok(result) => Ok(result),
            e @ Err(_) => {
                e.handle_in(&mut self.diags);

                Ok(ModuleBody {
                    members: vec![],
                    documentation: vec![],
                }
                .between(self.file_id(), &start_token, &self.peek()?))
            }
        }
    }
}

// Helper functions for combining parsers
impl<'a> Parser<'a> {
    #[tracing::instrument(skip_all, fields(parsers = parsers.len()))]
    fn first_successful<T>(
        &mut self,
        parsers: Vec<&dyn Fn(&mut Self) -> Result<Option<T>>>,
    ) -> Result<Option<T>> {
        for parser in parsers {
            match parser(self) {
                Ok(Some(val)) => {
                    event!(Level::INFO, "Parser matched");
                    return Ok(Some(val));
                }
                Ok(None) => continue,
                Err(e) => return Err(e),
            }
        }
        event!(Level::INFO, "No parser matched");
        Ok(None)
    }

    /// Attempts to parse an inner structure surrounded by two tokens, like `( x )`.
    ///
    /// If the `start` token is not found, an error is produced.
    ///
    /// If the end token is not found, return a mismatch error
    #[tracing::instrument(level = "debug", skip(self, inner))]
    fn surrounded<T>(
        &mut self,
        start: &TokenKind,
        mut inner: impl FnMut(&mut Self) -> Result<T>,
        end_kind: &TokenKind,
    ) -> Result<(T, Loc<()>)> {
        let opener = self.eat(start)?;
        let result = inner(self)?;
        // FIXME: Better error handling here. We are throwing away potential EOFs
        let end = if let Some(end) = self.peek_and_eat(end_kind)? {
            end
        } else {
            let got = self.eat_unconditional()?;
            return Err(Diagnostic::error(
                got.loc(),
                format!(
                    "expected closing `{}`, got `{}`",
                    end_kind.as_str(),
                    got.kind.as_str()
                ),
            )
            .primary_label(format!("expected `{}`", end_kind.as_str()))
            .secondary_label(
                opener.loc(),
                format!("...to close this `{}`", start.as_str()),
            ));
        };

        Ok((
            result,
            Loc::new(
                (),
                lspan(opener.span).merge(lspan(end.span)),
                self.file_id(),
            ),
        ))
    }

    pub fn comma_separated<T>(
        &mut self,
        inner: impl Fn(&mut Self) -> Result<T>,
        // This end marker is used for allowing trailing commas. It should
        // be whatever ends the collection that is searched. I.e. (a,b,c,) should have
        // `)`, and {} should have `}`
        end_marker: &TokenKind,
    ) -> CommaSeparatedResult<Vec<T>> {
        self.token_separated(inner, &TokenKind::Comma, vec![end_marker.clone()])
    }

    // NOTE: This cannot currently use #[trace_parser] as it returns an error which is not
    // convertible into `Error`. If we end up with more functions like this, that
    // macro should probably be made smarter
    #[tracing::instrument(level = "debug", skip(self, inner))]
    pub fn token_separated<T>(
        &mut self,
        inner: impl Fn(&mut Self) -> Result<T>,
        separator: &TokenKind,
        // This end marker is used for allowing trailing commas. It should
        // be whatever ends the collection that is searched. I.e. (a,b,c,) should have
        // `)`, and {} should have `}`
        end_markers: Vec<TokenKind>,
    ) -> CommaSeparatedResult<Vec<T>> {
        self.parse_stack
            .push(ParseStackEntry::Enter("comma_separated".to_string()));
        let ret = || -> CommaSeparatedResult<Vec<T>> {
            let mut result = vec![];
            loop {
                // The list might be empty
                if end_markers
                    .iter()
                    .map(|m| self.peek_kind(m))
                    .collect::<Result<Vec<_>>>()?
                    .into_iter()
                    .any(|x| x)
                {
                    break;
                }
                result.push(inner(self)?);

                // Now we expect to either find a comma, in which case we resume the
                // search, or an end marker, in which case we abort
                if end_markers
                    .iter()
                    .map(|m| self.peek_kind(m))
                    .collect::<Result<Vec<_>>>()?
                    .into_iter()
                    .any(|x| x)
                {
                    break;
                } else if self.peek_kind(separator)? {
                    self.eat_unconditional()?;
                } else {
                    return Err(TokenSeparatedError::UnexpectedToken {
                        got: self.peek()?,
                        separator: separator.clone(),
                        end_tokens: end_markers,
                    });
                }
            }
            Ok(result)
        }();
        if let Err(e) = &ret {
            self.parse_stack
                .push(ParseStackEntry::ExitWithDiagnostic(e.clone().no_context()));
        } else {
            self.parse_stack.push(ParseStackEntry::Exit);
        }

        ret
    }

    fn keyword_peeking_parser_seq<T>(
        &mut self,
        parsers: Vec<Box<dyn KeywordPeekingParser<T>>>,
        support_attributes: bool,
        additional_continuations: Vec<fn(&TokenKind) -> bool>,
    ) -> Result<Vec<T>> {
        self.keyword_peeking_parser_or_else_seq(
            parsers,
            support_attributes,
            additional_continuations,
            |_, _| Ok(None),
        )
    }

    /// Works like `keyword_peeking_parser_seq` but runs the `other` function if none of the keyword parsers matched.
    ///
    /// If the `other` function returns a value, it is added to the result and the loop continues.
    /// If the `other` function returns `None`, the loop ends.
    fn keyword_peeking_parser_or_else_seq<T, F>(
        &mut self,
        parsers: Vec<Box<dyn KeywordPeekingParser<T>>>,
        support_attributes: bool,
        additional_continuations: Vec<fn(&TokenKind) -> bool>,
        mut other: F,
    ) -> Result<Vec<T>>
    where
        F: FnMut(&mut Self, AttributeList) -> Result<Option<T>>,
    {
        let mut result = vec![];
        let continuations = parsers
            .iter()
            .map(|p| p.is_leading_token())
            .chain(additional_continuations)
            .collect::<Vec<_>>();
        loop {
            let mut attributes = AttributeList::empty();

            let inner = self.with_recovery(
                |s| {
                    if support_attributes {
                        attributes = s.attributes()?;
                    }

                    let visibility = s.visibility()?;

                    let next = s.peek()?;
                    let mut result = None;
                    for parser in &parsers {
                        if parser.is_leading_token()(&next.kind) {
                            result = Some(parser.parse(s, &attributes, &visibility)?)
                        }
                    }
                    Ok(result)
                },
                continuations.clone(),
            );

            match inner {
                RecoveryResult::Ok(Some(stmt)) => result.push(stmt),
                RecoveryResult::Ok(None) => match (other)(self, attributes)? {
                    Some(other_res) => {
                        result.push(other_res);
                    }
                    _ => {
                        break;
                    }
                },
                RecoveryResult::Recovered => continue,
            }
        }
        Ok(result)
    }

    pub fn with_recovery<T>(
        &mut self,
        mut inner: impl FnMut(&mut Self) -> Result<T>,
        continuations: Vec<fn(&TokenKind) -> bool>,
    ) -> RecoveryResult<T> {
        let new_continuations = continuations.len();
        self.recovering_tokens.extend(continuations);
        let result = match inner(self) {
            Ok(result) => RecoveryResult::Ok(result),
            Err(e) => {
                self.diags.errors.push(e);

                // Once we error, consume tokens until we find a token in the
                // current continuation set.
                while let Ok(tok) = self.peek() {
                    if self
                        .recovering_tokens
                        .iter()
                        .rev()
                        .any(|peeker| peeker(&tok.kind))
                    {
                        break;
                    }
                    // Safe unwrap, we already peeked
                    self.eat_unconditional().unwrap();
                }

                RecoveryResult::Recovered
            }
        };
        // Pop the newly added continuations
        let _ = self
            .recovering_tokens
            .split_off(self.recovering_tokens.len() - new_continuations);
        result
    }
}

// Helper functions for advancing the token stream
impl<'a> Parser<'a> {
    fn eat(&mut self, expected: &TokenKind) -> Result<Token> {
        self.parse_stack
            .push(ParseStackEntry::EatingExpected(expected.clone()));
        // Calling keep and eat in order to correctly handle >> as > > if desired
        let next = self.peek()?;
        if &next.kind == expected {
            self.eat_unconditional()?;
            Ok(next)
        } else if expected == &TokenKind::Gt && next.kind == TokenKind::RightShift {
            self.eat_unconditional()?;
            self.peeked = Some(Token {
                kind: TokenKind::Gt,
                span: next.span.end..next.span.end,
                file_id: next.file_id,
            });
            Ok(Token {
                kind: TokenKind::Gt,
                span: next.span.start..next.span.start,
                file_id: next.file_id,
            })
        } else if expected == &TokenKind::Gt && next.kind == TokenKind::ArithmeticRightShift {
            self.eat_unconditional()?;
            self.peeked = Some(Token {
                kind: TokenKind::RightShift,
                span: next.span.start + 1..next.span.end,
                file_id: next.file_id,
            });
            Ok(Token {
                kind: TokenKind::Gt,
                span: next.span.start..next.span.start,
                file_id: next.file_id,
            })
        } else {
            Err(Diagnostic::from(UnexpectedToken {
                got: next,
                expected: vec![expected.as_str()],
            }))
        }
    }

    fn eat_cond(
        &mut self,
        condition: impl Fn(&TokenKind) -> bool,
        expected_description: &'static str,
    ) -> Result<Token> {
        // Check if we already have a peeked token
        let next = self.eat_unconditional()?;

        // Make sure we ate the correct token
        if !condition(&next.kind) {
            Err(Diagnostic::from(UnexpectedToken {
                got: next,
                expected: vec![expected_description],
            }))
        } else {
            Ok(next)
        }
    }

    fn eat_unconditional(&mut self) -> Result<Token> {
        let food = self
            .peeked
            .take()
            .map(Ok)
            .unwrap_or_else(|| self.next_token())?;

        self.parse_stack.push(ParseStackEntry::Ate(food.clone()));
        self.last_token = Some(food.clone());
        Ok(food)
    }

    /// Peeks the next token. If it is the specified kind, returns that token, otherwise
    /// returns None.
    ///
    /// If kind is > and the peeking is also done for >>, which if found, is split
    /// into > which is returned, and > which populates the peek buffer
    fn peek_and_eat(&mut self, kind: &TokenKind) -> Result<Option<Token>> {
        // peek_cond_no_tracing because peek_kind handles >> -> > > transformation
        // which we don't want here
        if self.peek_kind(kind)? {
            Ok(Some(self.eat(kind)?))
        } else {
            Ok(None)
        }
    }

    pub fn peek(&mut self) -> Result<Token> {
        if let Some(peeked) = self.peeked.clone() {
            Ok(peeked)
        } else {
            let result = match self.next_token() {
                Ok(token) => token,
                Err(e) => return Err(e),
            };
            self.peeked = Some(result.clone());

            Ok(result)
        }
    }

    fn peek_kind(&mut self, expected: &TokenKind) -> Result<bool> {
        let mut result = self.peek_cond_no_tracing(|kind| kind == expected)?;
        if expected == &TokenKind::Gt {
            result |= self.peek_cond_no_tracing(|kind| kind == &TokenKind::RightShift)?
                | self.peek_cond_no_tracing(|kind| kind == &TokenKind::ArithmeticRightShift)?
        }
        self.parse_stack
            .push(ParseStackEntry::PeekingFor(expected.clone(), result));
        Ok(result)
    }

    /// Peek the next token, returning true if the result satisfies the condition.
    ///
    /// If we reached EOF and the peek returns None, returns false
    fn peek_cond(&mut self, cond: impl Fn(&TokenKind) -> bool, msg: &str) -> Result<bool> {
        let result = self.peek_cond_no_tracing(cond)?;
        self.parse_stack.push(ParseStackEntry::PeekingWithCondition(
            msg.to_string(),
            result,
        ));
        Ok(result)
    }

    fn peek_cond_no_tracing(&mut self, cond: impl Fn(&TokenKind) -> bool) -> Result<bool> {
        self.peek().map(|token| cond(&token.kind))
    }

    fn next_token(&mut self) -> Result<Token> {
        self.next_token_helper(0)
    }

    fn next_token_helper(&mut self, block_comment_depth: usize) -> Result<Token> {
        let lex_dot_next = {
            let mut break_value: Option<std::result::Result<_, _>> = None;
            while let Some(next) = self.lex.next() {
                if matches!(next, Ok(TokenKind::Comment)) {
                    self.comments.push(Comment::Line(Token {
                        kind: TokenKind::Comment,
                        span: self.lex.span(),
                        file_id: self.file_id(),
                    }));
                } else {
                    break_value = Some(next);
                    break;
                }
            }
            break_value
        };

        let out = match lex_dot_next {
            Some(Ok(k)) => Ok(Token::new(k, self.lex.span(), self.file_id())),
            Some(Err(_)) => Err(Diagnostic::error(
                Loc::new((), lspan(self.lex.span()), self.file_id()),
                "Lexer error, unexpected symbol",
            )),
            None => Ok(match &self.last_token {
                Some(last) => Token {
                    kind: TokenKind::Eof,
                    span: last.span.end..last.span.end,
                    file_id: last.file_id,
                },
                None => Token {
                    kind: TokenKind::Eof,
                    span: logos::Span { start: 0, end: 0 },
                    file_id: self.file_id(),
                },
            }),
        }?;

        match out.kind {
            TokenKind::BlockCommentStart => loop {
                let next = match self.next_token_helper(block_comment_depth + 1) {
                    Ok(next) => next,
                    // We don't actually care about lexer errors inside block comments,
                    // so let's just continue.
                    Err(_) => continue,
                };
                match next.kind {
                    TokenKind::BlockCommentEnd => {
                        if block_comment_depth == 0 {
                            self.comments.push(Comment::Block(out, next));
                        }
                        break self.next_token_helper(block_comment_depth);
                    }
                    TokenKind::Eof => {
                        break Err(Diagnostic::error(next, "Unterminated block comment")
                            .primary_label("Expected */")
                            .secondary_label(out, "to close this block comment"));
                    }
                    _ => {}
                }
            },
            _ => Ok(out),
        }
    }
}

impl<'a> Parser<'a> {
    fn set_item_context(&mut self, context: Loc<UnitKind>) -> Result<()> {
        if let Some(prev) = &self.unit_context {
            Err(Diagnostic::bug(
                context.loc(),
                "overwriting previously uncleared item context",
            )
            .primary_label("new context set because of this")
            .secondary_label(prev.loc(), "previous context set here"))
        } else {
            self.unit_context = Some(context);
            Ok(())
        }
    }

    fn clear_item_context(&mut self) {
        self.unit_context = None
    }

    #[cfg(test)]
    fn set_parsing_entity(&mut self) {
        self.set_item_context(UnitKind::Entity.nowhere()).unwrap()
    }
}

trait KeywordPeekingParser<T> {
    fn is_leading_token(&self) -> fn(&TokenKind) -> bool;
    fn parse(
        &self,
        parser: &mut Parser,
        attributes: &AttributeList,
        visibility: &Loc<Visibility>,
    ) -> Result<T>;
}

trait SizedKeywordPeekingParser<T>: Sized + KeywordPeekingParser<T> {
    fn map<F, O>(self, mapper: F) -> MappingParser<Self, F, T, O>
    where
        F: Fn(T) -> Result<O>,
    {
        MappingParser {
            inner: Box::new(self),
            mapper: Box::new(mapper),
            _phantoms: Default::default(),
        }
    }

    fn then<F>(self, then: F) -> ThenParser<Self, F, T>
    where
        F: Fn(T, &mut Parser) -> Result<T>,
    {
        ThenParser {
            inner: Box::new(self),
            then: Box::new(then),
            _phantoms: Default::default(),
        }
    }
}
impl<TOuter, TInner> SizedKeywordPeekingParser<TInner> for TOuter where
    TOuter: KeywordPeekingParser<TInner> + Sized
{
}

struct MappingParser<Inner, Mapper, I, T>
where
    Inner: SizedKeywordPeekingParser<I>,
    Mapper: Fn(I) -> Result<T>,
{
    inner: Box<Inner>,
    mapper: Box<Mapper>,
    _phantoms: (PhantomData<I>, PhantomData<T>),
}

impl<Inner, Mapper, I, T> KeywordPeekingParser<T> for MappingParser<Inner, Mapper, I, T>
where
    Inner: SizedKeywordPeekingParser<I>,
    Mapper: Fn(I) -> Result<T>,
{
    fn is_leading_token(&self) -> fn(&TokenKind) -> bool {
        self.inner.is_leading_token()
    }

    fn parse(
        &self,
        parser: &mut Parser,
        attributes: &AttributeList,
        visibility: &Loc<Visibility>,
    ) -> Result<T> {
        (self.mapper)(self.inner.parse(parser, attributes, visibility)?)
    }
}

/// Allows running parsing tasks after successfully running an inner parser. Used
/// for example to require `;` after some statements with a helpful error message to
/// point out where the `;` is missing.
/// This cannot be used to change the type of `T`, which is intentional as that could
/// easily change the grammar from LL(1)
struct ThenParser<Inner, After, T>
where
    Inner: SizedKeywordPeekingParser<T>,
    After: Fn(T, &mut Parser) -> Result<T>,
{
    inner: Box<Inner>,
    then: Box<After>,
    _phantoms: PhantomData<T>,
}

impl<Inner, After, T> KeywordPeekingParser<T> for ThenParser<Inner, After, T>
where
    Inner: SizedKeywordPeekingParser<T>,
    After: Fn(T, &mut Parser) -> Result<T>,
{
    fn is_leading_token(&self) -> fn(&TokenKind) -> bool {
        self.inner.is_leading_token()
    }

    fn parse(
        &self,
        parser: &mut Parser,
        attributes: &AttributeList,
        visibility: &Loc<Visibility>,
    ) -> Result<T> {
        let inner = self.inner.parse(parser, attributes, visibility)?;
        (self.then)(inner, parser)
    }
}

#[derive(Debug)]
pub enum RecoveryResult<T> {
    Ok(T),
    Recovered,
}

#[local_impl]
impl<T> OptionExt for Option<T> {
    fn or_error(
        self,
        parser: &mut Parser,
        err: impl Fn(&mut Parser) -> Result<Diagnostic>,
    ) -> Result<T> {
        match self {
            Some(val) => Ok(val),
            None => Err(err(parser)?),
        }
    }
}

#[derive(Clone)]
pub enum ParseStackEntry {
    Enter(String),
    Ate(Token),
    PeekingWithCondition(String, bool),
    PeekingFor(TokenKind, bool),
    EatingExpected(TokenKind),
    Exit,
    ExitWithDiagnostic(Diagnostic),
}
pub fn format_parse_stack(stack: &[ParseStackEntry]) -> String {
    let mut result = String::new();
    let mut indent_amount = 0;

    for entry in stack {
        let mut next_indent_amount = indent_amount;
        let message = match entry {
            ParseStackEntry::Enter(function) => {
                next_indent_amount += 1;
                format!("{} `{}`", "trying".white(), function.blue())
            }
            ParseStackEntry::Ate(token) => format!(
                "{} '{}'",
                "Eating".bright_yellow(),
                token.kind.as_str().bright_purple()
            ),
            ParseStackEntry::PeekingFor(kind, success) => format!(
                "{} {} {}",
                "peeking for".white(),
                kind.as_str().bright_blue(),
                if *success {
                    "✓".green()
                } else {
                    "𐄂".red()
                }
            ),
            ParseStackEntry::PeekingWithCondition(needle, success) => format!(
                "{} {} {}",
                "peeking conditionally for ".white(),
                needle.bright_blue(),
                if *success {
                    "✓".green()
                } else {
                    "𐄂".red()
                }
            ),
            ParseStackEntry::EatingExpected(kind) => {
                format!(
                    "{} {}",
                    "eating expected".purple(),
                    kind.as_str().bright_purple()
                )
            }
            ParseStackEntry::Exit => {
                next_indent_amount -= 1;
                String::new()
            }
            ParseStackEntry::ExitWithDiagnostic(_diag) => {
                next_indent_amount -= 1;
                "Giving up".bright_red().to_string()
            }
        };
        if let ParseStackEntry::Exit = entry {
        } else {
            for _ in 0..indent_amount {
                result += "| ";
            }
            result += &message;
            result += "\n"
        }
        indent_amount = next_indent_amount;
    }
    result
}

#[cfg(test)]
mod tests {
    use spade_ast as ast;
    use spade_ast::testutil::{ast_ident, ast_path};
    use spade_ast::*;
    use spade_common::num_ext::InfallibleToBigInt;

    use crate::*;

    use spade_common::location_info::WithLocation;

    #[macro_export]
    macro_rules! check_parse {
        ($string:expr , $method:ident$(($($arg:expr),*))?, $expected:expr$(, $run_on_parser:expr)?) => {
            let mut parser = Parser::new($string, 0, None);

            $($run_on_parser(&mut parser);)?

            let result = parser.$method($($($arg),*)?);
            // This is needed because type inference fails for some unexpected reason
            let expected: Result<_> = $expected;

            if result != expected {
                println!("Parser state:\n{}", format_parse_stack(&parser.parse_stack));
                panic!(
                    "\n\n     {}: {:?}\n{}: {:?}",
                    "Got".red(),
                    result,
                    "Expected".green(),
                    expected
                );
            };
        };
    }

    #[test]
    fn parsing_identifier_works() {
        check_parse!("abc123_", identifier, Ok(ast_ident("abc123_")));
    }

    #[test]
    fn parsing_paths_works() {
        let expected = Path::from_strs(&["path", "to", "thing"]).nowhere();
        check_parse!("path::to::thing", path, Ok(expected));
    }

    #[test]
    fn literals_are_expressions() {
        check_parse!(
            "123",
            expression(ExprBraces::Allow),
            Ok(Expression::int_literal_signed(123).nowhere())
        );
    }

    #[test]
    fn size_types_work() {
        let expected = TypeSpec::Named(
            ast_path("uint"),
            Some(vec![TypeExpression::Integer(10u32.to_bigint()).nowhere()].nowhere()),
        )
        .nowhere();
        check_parse!("uint<10>", type_spec(false), Ok(expected));
    }

    #[test]
    fn nested_generics_work() {
        let code = "Option<int<5>>";

        let expected = TypeSpec::Named(
            ast_path("Option"),
            Some(
                vec![
                    TypeExpression::TypeSpec(Box::new(
                        TypeSpec::Named(
                            ast_path("int"),
                            Some(
                                vec![TypeExpression::Integer(5u32.to_bigint()).nowhere()].nowhere(),
                            ),
                        )
                        .nowhere(),
                    ))
                    .nowhere(),
                ]
                .nowhere(),
            ),
        )
        .nowhere();

        check_parse!(code, type_spec(false), Ok(expected));
    }

    #[test]
    fn module_body_parsing_works() {
        let code = include_str!("../parser_test_code/multiple_entities.sp");

        let e1 = Unit {
            head: UnitHead {
                visibility: Visibility::Implicit.nowhere(),
                unsafe_token: None,
                extern_token: None,
                attributes: AttributeList::empty(),
                unit_kind: UnitKind::Entity.nowhere(),
                name: ast_ident("e1"),
                inputs: aparams![],
                output_type: None,
                type_params: None,
                where_clauses: vec![],
            },
            after_head_loc: ().nowhere(),
            body: Some(
                Expression::Block(Box::new(Block {
                    statements: vec![],
                    result: Some(Expression::int_literal_signed(0).nowhere()),
                }))
                .nowhere(),
            ),
        }
        .nowhere();

        let e2 = Unit {
            head: UnitHead {
                visibility: Visibility::Implicit.nowhere(),
                unsafe_token: None,
                extern_token: None,
                attributes: AttributeList::empty(),
                unit_kind: UnitKind::Entity.nowhere(),
                name: ast_ident("e2"),
                inputs: aparams![],
                output_type: None,
                type_params: None,
                where_clauses: vec![],
            },
            after_head_loc: ().nowhere(),
            body: Some(
                Expression::Block(Box::new(Block {
                    statements: vec![],
                    result: Some(Expression::int_literal_signed(1).nowhere()),
                }))
                .nowhere(),
            ),
        }
        .nowhere();

        let expected = ModuleBody {
            members: vec![Item::Unit(e1), Item::Unit(e2)],
            documentation: vec![],
        };

        check_parse!(code, module_body, Ok(expected));
    }

    #[test]
    fn dec_int_literals_work() {
        let code = "1";
        let expected = IntLiteral::unsized_(1).nowhere();

        check_parse!(code, int_literal, Ok(Some(expected)));
    }
    #[test]
    fn dec_negative_int_literals_work() {
        let code = "-1";
        let expected = IntLiteral::unsized_(-1).nowhere();

        check_parse!(code, int_literal, Ok(Some(expected)));
    }
    #[test]
    fn hex_int_literals_work() {
        let code = "0xff";
        let expected = IntLiteral::unsized_(255).nowhere();

        check_parse!(code, int_literal, Ok(Some(expected)));
    }
    #[test]
    fn bin_int_literals_work() {
        let code = "0b101";
        let expected = IntLiteral::unsized_(5).nowhere();

        check_parse!(code, int_literal, Ok(Some(expected)));
    }
    #[test]
    fn oct_int_literals_work() {
        let code = "0o755";
        let expected = IntLiteral::unsized_(493).nowhere();

        check_parse!(code, int_literal, Ok(Some(expected)));
    }

    #[test]
    fn type_spec_with_multiple_generics_works() {
        let code = "A<X, Y>";

        let expected = TypeSpec::Named(
            ast_path("A"),
            Some(
                vec![
                    TypeExpression::TypeSpec(Box::new(
                        TypeSpec::Named(ast_path("X"), None).nowhere(),
                    ))
                    .nowhere(),
                    TypeExpression::TypeSpec(Box::new(
                        TypeSpec::Named(ast_path("Y"), None).nowhere(),
                    ))
                    .nowhere(),
                ]
                .nowhere(),
            ),
        )
        .nowhere();

        check_parse!(code, type_spec(false), Ok(expected));
    }

    #[test]
    fn entity_instantiation() {
        let code = "inst some_entity(x, y, z)";

        let expected = Expression::Call {
            kind: CallKind::Entity(().nowhere()),
            callee: ast_path("some_entity"),
            args: ArgumentList::Positional(vec![
                Expression::Identifier(ast_path("x")).nowhere(),
                Expression::Identifier(ast_path("y")).nowhere(),
                Expression::Identifier(ast_path("z")).nowhere(),
            ])
            .nowhere(),
            turbofish: None,
        }
        .nowhere();

        check_parse!(
            code,
            expression(ExprBraces::Allow),
            Ok(expected),
            Parser::set_parsing_entity
        );
    }

    #[test]
    fn named_args_work() {
        let code = "x: a";

        let expected = NamedArgument::Full(
            ast_ident("x"),
            Expression::Identifier(ast_path("a")).nowhere(),
        )
        .nowhere();

        check_parse!(code, named_argument, Ok(expected));
    }

    #[test]
    fn named_capture_shorthand_works() {
        let code = "x";

        let expected = NamedArgument::Short(ast_ident("x")).nowhere();

        check_parse!(code, named_argument, Ok(expected));
    }

    #[test]
    fn tuple_patterns_work() {
        let code = "(x, y)";

        let expected = Pattern::Tuple(vec![Pattern::name("x"), Pattern::name("y")]).nowhere();

        check_parse!(code, pattern, Ok(expected));
    }

    #[test]
    fn integer_patterns_work() {
        let code = "1";

        let expected = Pattern::integer(1).nowhere();

        check_parse!(code, pattern, Ok(expected));
    }

    #[test]
    fn hex_integer_patterns_work() {
        let code = "0xff";

        let expected = Pattern::integer(255).nowhere();

        check_parse!(code, pattern, Ok(expected));
    }

    #[test]
    fn bin_integer_patterns_work() {
        let code = "0b101";

        let expected = Pattern::integer(5).nowhere();

        check_parse!(code, pattern, Ok(expected));
    }

    #[test]
    fn oct_integer_patterns_work() {
        let code = "0o755";

        let expected = Pattern::integer(493).nowhere();

        check_parse!(code, pattern, Ok(expected));
    }

    #[test]
    fn bool_patterns_work() {
        let code = "true";

        let expected = Pattern::Bool(true).nowhere();

        check_parse!(code, pattern, Ok(expected));
    }

    #[test]
    fn positional_type_patterns_work() {
        let code = "SomeType(x, y)";

        let expected = Pattern::Type(
            ast_path("SomeType"),
            ArgumentPattern::Positional(vec![Pattern::name("x"), Pattern::name("y")]).nowhere(),
        )
        .nowhere();

        check_parse!(code, pattern, Ok(expected));
    }

    #[test]
    fn named_type_patterns_work() {
        let code = "SomeType { x: a, y }";

        let expected = Pattern::Type(
            ast_path("SomeType"),
            ArgumentPattern::Named(vec![
                (ast_ident("x"), Some(Pattern::name("a"))),
                (ast_ident("y"), None),
            ])
            .nowhere(),
        )
        .nowhere();

        check_parse!(code, pattern, Ok(expected));
    }

    #[test]
    fn modules_can_be_empty() {
        let code = r#"mod X {}"#;

        let expected = ModuleBody {
            members: vec![Item::Module(
                Module {
                    visibility: Visibility::Implicit.nowhere(),
                    name: ast_ident("X"),
                    body: ModuleBody {
                        members: vec![],
                        documentation: vec![],
                    }
                    .nowhere(),
                    attributes: AttributeList::empty(),
                }
                .nowhere(),
            )],
            documentation: vec![],
        };

        check_parse!(code, module_body, Ok(expected));
    }

    #[test]
    fn modules_containing_items_work() {
        let code = r#"mod X {mod Y {}}"#;

        let expected = ModuleBody {
            members: vec![Item::Module(
                Module {
                    visibility: Visibility::Implicit.nowhere(),
                    name: ast_ident("X"),
                    body: ModuleBody {
                        members: vec![Item::Module(
                            Module {
                                visibility: Visibility::Implicit.nowhere(),
                                name: ast_ident("Y"),
                                body: ModuleBody {
                                    members: vec![],
                                    documentation: vec![],
                                }
                                .nowhere(),
                                attributes: AttributeList::empty(),
                            }
                            .nowhere(),
                        )],
                        documentation: vec![],
                    }
                    .nowhere(),
                    attributes: AttributeList::empty(),
                }
                .nowhere(),
            )],
            documentation: vec![],
        };

        check_parse!(code, module_body, Ok(expected));
    }

    #[test]
    fn macro_pattern_fragment() {
        let code = r#"$name:kind"#;

        let expected = MacroPattern::Fragment {
            name: ast_ident("name"),
            kind: ast_ident("kind"),
        }
        .nowhere();

        check_parse!(code, macro_pattern, Ok(expected));
    }

    #[test]
    fn macro_pattern_token() {
        let code = r#","#;

        let expected = MacroPattern::Token(TokenKind::Comma.nowhere()).nowhere();

        check_parse!(code, macro_pattern, Ok(expected));
    }

    #[test]
    fn macro_pattern_enclosed_empty() {
        let code = r#"()"#;

        let expected = MacroPattern::EnclosedSubpattern {
            parts: vec![],
            open_delim: TokenKind::OpenParen.nowhere(),
            close_delim: TokenKind::CloseParen.nowhere(),
        }
        .nowhere();

        check_parse!(code, macro_pattern, Ok(expected));
    }

    #[test]
    fn macro_pattern_enclosed_many_tokens() {
        let code = r#"[+ - , macro]"#;

        let expected = MacroPattern::EnclosedSubpattern {
            parts: vec![
                MacroPattern::Token(TokenKind::Plus.nowhere()).nowhere(),
                MacroPattern::Token(TokenKind::Minus.nowhere()).nowhere(),
                MacroPattern::Token(TokenKind::Comma.nowhere()).nowhere(),
                MacroPattern::Token(TokenKind::Macro.nowhere()).nowhere(),
            ],
            open_delim: TokenKind::OpenBracket.nowhere(),
            close_delim: TokenKind::CloseBracket.nowhere(),
        }
        .nowhere();

        check_parse!(code, macro_pattern, Ok(expected));
    }

    #[test]
    fn macro_pattern_repeated_empty_no_delimiter() {
        let code = r#"$()*"#;

        let expected = MacroPattern::RepeatedSubpattern {
            delim: None,
            reps: MacroRepetitions::Many0.nowhere(),
            parts: vec![],
        }
        .nowhere();

        check_parse!(code, macro_pattern, Ok(expected));
    }

    #[test]
    fn macro_pattern_repeated_many_tokens_with_delimiter() {
        let code = r#"$(+ - , macro),+"#;

        let expected = MacroPattern::RepeatedSubpattern {
            delim: Some(TokenKind::Comma.nowhere()),
            reps: MacroRepetitions::Many1.nowhere(),
            parts: vec![
                MacroPattern::Token(TokenKind::Plus.nowhere()).nowhere(),
                MacroPattern::Token(TokenKind::Minus.nowhere()).nowhere(),
                MacroPattern::Token(TokenKind::Comma.nowhere()).nowhere(),
                MacroPattern::Token(TokenKind::Macro.nowhere()).nowhere(),
            ],
        }
        .nowhere();

        check_parse!(code, macro_pattern, Ok(expected));
    }

    #[test]
    fn macro_pattern_nested() {
        let code = r#"(a, [b c] $d:ident = $(e $f:g macro);?)"#;

        let expected = MacroPattern::EnclosedSubpattern {
            parts: vec![
                MacroPattern::Token(TokenKind::Identifier(Identifier::intern("a")).nowhere())
                    .nowhere(),
                MacroPattern::Token(TokenKind::Comma.nowhere()).nowhere(),
                MacroPattern::EnclosedSubpattern {
                    parts: vec![
                        MacroPattern::Token(
                            TokenKind::Identifier(Identifier::intern("b")).nowhere(),
                        )
                        .nowhere(),
                        MacroPattern::Token(
                            TokenKind::Identifier(Identifier::intern("c")).nowhere(),
                        )
                        .nowhere(),
                    ],
                    open_delim: TokenKind::OpenBracket.nowhere(),
                    close_delim: TokenKind::CloseBracket.nowhere(),
                }
                .nowhere(),
                MacroPattern::Fragment {
                    name: ast_ident("d"),
                    kind: ast_ident("ident"),
                }
                .nowhere(),
                MacroPattern::Token(TokenKind::Assignment.nowhere()).nowhere(),
                MacroPattern::RepeatedSubpattern {
                    parts: vec![
                        MacroPattern::Token(
                            TokenKind::Identifier(Identifier::intern("e")).nowhere(),
                        )
                        .nowhere(),
                        MacroPattern::Fragment {
                            name: ast_ident("f"),
                            kind: ast_ident("g"),
                        }
                        .nowhere(),
                        MacroPattern::Token(TokenKind::Macro.nowhere()).nowhere(),
                    ],
                    delim: Some(TokenKind::Semi.nowhere()),
                    reps: MacroRepetitions::Optional.nowhere(),
                }
                .nowhere(),
            ],
            open_delim: TokenKind::OpenParen.nowhere(),
            close_delim: TokenKind::CloseParen.nowhere(),
        }
        .nowhere();

        check_parse!(code, macro_pattern, Ok(expected));
    }

    #[test]
    fn macro_template_nested_braces() {
        let code = r#"{+ - {} - +}"#;

        let expected = vec![
            TokenKind::Plus.nowhere(),
            TokenKind::Minus.nowhere(),
            TokenKind::OpenBrace.nowhere(),
            TokenKind::CloseBrace.nowhere(),
            TokenKind::Minus.nowhere(),
            TokenKind::Plus.nowhere(),
        ]
        .nowhere();

        check_parse!(code, macro_template, Ok(expected));
    }
}
