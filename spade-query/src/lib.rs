use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};
use spade_ast::FloatingNodes;
use spade_common::{
    id_tracker::ExprID,
    loc_map::LocMap,
    location_info::{Loc, WithLocation},
    name::{NameID, Path},
    namespace::ModuleNamespace,
};

use spade_hir::{
    ArgumentList, Binding, ConstGeneric, Enum, ExecutableItem, ExprKind, Expression, Generic,
    ItemList, Memory, Pattern, PatternArgument, PatternKind, Register, Statement, Struct,
    TypeAlias, TypeDeclKind, TypeDeclaration, TypeExpression, TypeSpec,
    expression::{IncompleteExpression, NamedArgument},
};

#[derive(Debug, Serialize, Deserialize)]
pub enum QueryThing {
    Pattern(Pattern),
    Expr(Expression),
    Statement(Statement),
    Executable(ExecutableItem),
}

#[derive(Serialize, Deserialize)]
pub struct QueryCache {
    things: LocMap<QueryThing>,
    names: LocMap<NameID>,
    paths: LocMap<Path>,
    namespaces: LocMap<ModuleNamespace>,
    // FIXME: To support patterns, this needs to not be just Loc<Expression> anymore
    ids: BTreeMap<ExprID, Loc<Expression>>,
}

// Public functions
impl QueryCache {
    pub fn empty() -> Self {
        QueryCache {
            things: LocMap::new(),
            names: LocMap::new(),
            paths: LocMap::new(),
            namespaces: LocMap::new(),
            ids: BTreeMap::new(),
        }
    }

    pub fn from_artifacts(items: &ItemList, floating_nodes: &FloatingNodes) -> Self {
        let mut result = QueryCache::empty();

        for item in items.executables.values() {
            result.visit_executable(item.clone());
        }

        for ty in items.types.values() {
            result.visit_type_decl(ty)
        }

        {
            let FloatingNodes { paths, namespaces } = floating_nodes;
            for path in paths {
                result.handle_path(path.clone());
            }
            for namespace in namespaces {
                result.namespaces.insert(namespace.clone());
            }
        }

        result
    }

    pub fn things_around(&self, loc: &Loc<()>) -> Vec<Loc<&QueryThing>> {
        self.things.around(loc)
    }

    pub fn names_around(&self, loc: &Loc<()>) -> Vec<Loc<&NameID>> {
        self.names.around(loc)
    }

    pub fn paths_around(&self, loc: &Loc<()>) -> Vec<Loc<&Path>> {
        self.paths.around(loc)
    }

    pub fn namespace_at(&self, loc: &Loc<()>) -> Option<&Path> {
        // FIXME: We should also add `mod` things here
        // There can only be one file namespace, so .first is fine
        self.namespaces.around(loc).first().map(|ns| &ns.namespace)
    }

    pub fn id_to_expression(&self, id: ExprID) -> Option<&Loc<Expression>> {
        self.ids.get(&id)
    }

    fn handle_nameid(&mut self, name: Loc<NameID>) {
        self.names.insert(name.clone());
    }

    fn handle_path(&mut self, path: Loc<Path>) {
        self.paths.insert(path);
    }
}

// Visitors
impl<'a> QueryCache {
    fn visit_executable(&mut self, item: ExecutableItem) {
        match &item {
            ExecutableItem::EnumInstance {
                base_enum: _,
                variant: _,
            } => {
                // FIXME: Map this loc
            }
            // Structs are stored as types rather than struct instances
            ExecutableItem::StructInstance => {}
            ExecutableItem::Unit(unit) => {
                self.things
                    .insert(unit.loc().map(|_| QueryThing::Executable(item.clone())));

                self.visit_expression(&unit.body)
            }
            ExecutableItem::IntrinsicUnit(_, head) | ExecutableItem::ExternUnit(_, head) => {
                self.things
                    .insert(head.loc().map(|_| QueryThing::Executable(item.clone())));
            }
        }
    }

    fn visit_expr_kind(&mut self, kind: &Loc<&ExprKind>) {
        match &kind.inner {
            crate::ExprKind::Error => {}
            crate::ExprKind::Identifier(ident) => self.handle_nameid(ident.clone().at_loc(kind)),
            crate::ExprKind::IntLiteral(_, _) => {}
            crate::ExprKind::BoolLiteral(_) => {}
            crate::ExprKind::TriLiteral(_) => {}
            // FIXME Visit types
            crate::ExprKind::TypeLevelBool(_) => {}
            crate::ExprKind::TypeLevelInteger(_) => {}
            crate::ExprKind::TupleLiteral(inner) | crate::ExprKind::ArrayLiteral(inner) => {
                for expr in inner {
                    self.visit_expression(expr)
                }
            }
            crate::ExprKind::ArrayShorthandLiteral(expr, _) => self.visit_expression(expr),
            crate::ExprKind::Index(lhs, rhs) => {
                self.visit_expression(lhs);
                self.visit_expression(rhs);
            }
            crate::ExprKind::RangeIndex {
                target,
                start: _,
                end: _,
            } => self.visit_expression(target),
            crate::ExprKind::TupleIndex(target, _) => self.visit_expression(target),
            crate::ExprKind::FieldAccess(target, _) => self.visit_expression(target),
            crate::ExprKind::TypeCast(target, _) => self.visit_expression(target),
            crate::ExprKind::MethodCall {
                target,
                name: _,
                args,
                call_kind: _,
                turbofish: _,
                safety: _,
            } => {
                // FIXME: handle name and turbofish (also op trait?)
                self.visit_expression(target);
                self.visit_arg_list(args)
            }
            crate::ExprKind::InvCtor {
                inv_loc: _,
                callee,
                args,
                turbofish: _,
            }
            | crate::ExprKind::Call {
                kind: _,
                callee,
                args,
                turbofish: _,
                safety: _,
                verilog_attr_groups: _,
            } => {
                self.handle_nameid(callee.clone());
                // FIXME: handle turbofish
                self.visit_arg_list(args)
            }
            crate::ExprKind::AssociatedCall {
                kind: _,
                callee_ty: _,
                callee: _,
                name: _,
                args,
                turbofish: _,
                safety: _,
            } => {
                // FIXME: Handle `name`, `turbofish`, and `callee`
                self.visit_arg_list(args)
            }
            crate::ExprKind::LambdaDef {
                unit_kind: _,
                lambda_type: _,
                type_params: _,
                lambda_unit: _,
                arguments: _,
                outer_generic_params: _,
                body,
                captures: _,
                clock: _,
            } => {
                // FIXME: Handle arguments
                self.visit_expression(body);
            }
            crate::ExprKind::BinaryOperator(lhs, _, rhs) => {
                self.visit_expression(lhs);
                self.visit_expression(rhs);
            }
            crate::ExprKind::UnaryOperator(_, operand) => self.visit_expression(operand),
            crate::ExprKind::Match(cond, branches) => {
                self.visit_expression(cond);

                for (pattern, if_cond, expr) in branches {
                    self.visit_pattern(pattern);
                    if let Some(if_cond) = if_cond {
                        self.visit_expression(if_cond);
                    }
                    self.visit_expression(expr);
                }
            }
            crate::ExprKind::ConstTypeExpr(_) => {}
            crate::ExprKind::Block(b) => {
                for stmt in &b.statements {
                    self.visit_statements(stmt)
                }
                if let Some(result) = &b.result {
                    self.visit_expression(result)
                }
            }
            crate::ExprKind::If {
                cond,
                on_true,
                on_false,
            } => {
                self.visit_expression(cond);
                self.visit_expression(on_true);
                self.visit_expression(on_false);
            }
            crate::ExprKind::TypeLevelIf {
                cond: _,
                on_true,
                on_false,
            } => {
                // FIXME: Visit cond
                self.visit_expression(on_true);
                self.visit_expression(on_false);
            }
            crate::ExprKind::TypeLevelMatch {
                expression: _,
                branches,
            } => {
                for (_ty, expr) in branches {
                    self.visit_expression(expr);
                }
            }
            crate::ExprKind::PipelineRef {
                stage: _,
                name: _,
                declares_name: _,
                depth_typeexpr_id: _,
            } => {}
            crate::ExprKind::StageValid => {}
            crate::ExprKind::StageReady => {}
            crate::ExprKind::StaticUnreachable(_) => {}
            crate::ExprKind::Null => {}
            crate::ExprKind::Incomplete(_diag, inner) => match inner {
                IncompleteExpression::IncompleteDot {
                    base,
                    has_inst: _,
                    has_latency: _,
                } => self.visit_expression(base),
            },
        }
    }

    fn visit_expression(&mut self, expr: &'a Loc<Expression>) {
        self.things
            .insert(expr.loc().map(|_| QueryThing::Expr(expr.inner.clone())));
        self.ids.insert(expr.id, expr.clone());

        self.visit_expr_kind(&Loc::new(&expr.kind, expr.span, expr.file_id));
    }

    fn visit_pattern(&mut self, pat: &'a Loc<Pattern>) {
        self.things
            .insert(pat.loc().map(|_| QueryThing::Pattern(pat.inner.clone())));
        match &pat.inner.kind {
            PatternKind::Integer(_) => {}
            PatternKind::Bool(_) => {}
            PatternKind::Bound {
                name,
                inner,
                pre_declared: _,
                wire: _,
            } => {
                self.handle_nameid(name.clone());
                if let Some(pat) = inner {
                    self.visit_pattern(pat);
                }
            }
            PatternKind::Tuple(inner) => {
                for pat in inner {
                    self.visit_pattern(pat);
                }
            }
            PatternKind::Array(inner) => {
                for pat in inner {
                    self.visit_pattern(pat);
                }
            }
            PatternKind::Type(base, args) => {
                self.handle_nameid(base.clone());
                for PatternArgument {
                    target: _,
                    value,
                    kind: _,
                } in args
                {
                    self.visit_pattern(value);
                }
            }
        }
    }

    fn visit_statements(&mut self, stmt: &'a Loc<Statement>) {
        match &stmt.inner {
            Statement::Error => {}
            Statement::Binding(Binding { pattern, ty, value }) => {
                self.visit_pattern(pattern);
                if let Some(ty) = ty {
                    self.visit_type_spec(ty);
                }
                self.visit_expression(value)
            }
            Statement::Memory(Memory {
                keyword: _,
                ty,
                array_typespec_id: _,
                initial,
                ports: _,
            }) => {
                if let Some(ty) = ty {
                    self.visit_type_spec(ty);
                }
                if let Some(initial) = initial {
                    self.visit_expression(initial)
                }
                // FIXME: handle ports
            }
            Statement::Register(Register {
                keyword: _,
                pattern,
                clock,
                reset,
                initial,
                value,
                value_type: _value_type,
                attributes: _,
            }) => {
                self.visit_pattern(pattern);
                // FIXME: Handle value_type
                if let Some(clock) = clock {
                    self.visit_expression(clock);
                }
                if let Some((trig, val)) = reset {
                    self.visit_expression(trig);
                    self.visit_expression(val);
                }
                if let Some(initial) = initial {
                    self.visit_expression(initial)
                }
                self.visit_expression(value);
            }
            Statement::Expression(e) => {
                self.visit_expression(e);
            }
            Statement::Declaration(names) => {
                for name in names {
                    self.handle_nameid(name.clone());
                }
            }
            Statement::PipelineRegMarker(_) => {}
            Statement::Label(l) => {
                self.handle_nameid(l.clone());
            }
            Statement::Assert(expr) => self.visit_expression(expr),
        }
    }

    fn visit_arg_list(&mut self, args: &'a ArgumentList<Expression>) {
        match args {
            ArgumentList::Named(l) => {
                for arg in l {
                    match arg {
                        NamedArgument::Full(_name, expr) => {
                            // FIXME: Handle name

                            self.visit_expression(expr)
                        }
                        NamedArgument::Short(_, expr) => self.visit_expression(expr),
                    }
                }
            }
            ArgumentList::Positional(args) => {
                for arg in args {
                    self.visit_expression(arg)
                }
            }
        }
    }

    fn visit_type_decl(&mut self, ty: &TypeDeclaration) {
        self.handle_nameid(ty.name.clone());
        match &ty.kind {
            TypeDeclKind::Enum(e) => self.visit_enum_decl(e),
            TypeDeclKind::Primitive(_) => {}
            TypeDeclKind::Struct(s) => self.visit_struct(s),
            TypeDeclKind::Alias(a) => self.visit_type_alias(a),
        }
    }

    fn visit_enum_decl(&mut self, e: &Loc<Enum>) {
        for (_, params) in &e.options {
            for param in &params.0 {
                self.visit_type_spec(&param.ty);
            }
        }
    }

    fn visit_struct(&mut self, s: &Loc<Struct>) {
        for member in &s.members.0 {
            self.visit_type_spec(&member.ty);
        }
    }

    fn visit_type_alias(&mut self, a: &Loc<TypeAlias>) {
        self.visit_type_spec(&a.type_spec);
    }

    fn visit_type_spec(&mut self, ts: &Loc<TypeSpec>) {
        match &ts.inner {
            TypeSpec::Declared(n, params) => {
                self.handle_nameid(n.clone());
                for param in params {
                    self.visit_type_expr(param);
                }
            }
            TypeSpec::Generic(Generic::Named(n)) => self.handle_nameid(n.clone()),
            TypeSpec::Generic(Generic::Hidden(_)) => {}
            TypeSpec::Tuple(inner) => {
                for i in inner {
                    self.visit_type_spec(i);
                }
            }
            TypeSpec::Array { inner, size } => {
                self.visit_type_spec(inner);
                self.visit_type_expr(size);
            }
            TypeSpec::Inverted(inner) => self.visit_type_spec(inner),
            TypeSpec::CopyView(inner) => self.visit_type_spec(inner),
            TypeSpec::TraitSelf(_) => {}
            TypeSpec::Wildcard(_) => {}
        }
    }

    fn visit_type_expr(&mut self, te: &Loc<TypeExpression>) {
        match &te.inner {
            TypeExpression::Bool(_) => {}
            TypeExpression::Integer(_) => {}
            TypeExpression::String(_) => {}
            TypeExpression::TypeSpec(ts) => self.visit_type_spec(&ts.clone().at_loc(te)),
            TypeExpression::ConstGeneric(cg) => {
                self.visit_const_generic(cg);
            }
        }
    }

    fn visit_const_generic(&mut self, cg: &Loc<ConstGeneric>) {
        match &cg.inner {
            ConstGeneric::Name(n) => self.handle_nameid(n.clone()),
            ConstGeneric::Bool(_) => {}
            ConstGeneric::Int(_) => {}
            ConstGeneric::Str(_) => {}
            ConstGeneric::Add(lhs, rhs)
            | ConstGeneric::Sub(lhs, rhs)
            | ConstGeneric::Mul(lhs, rhs)
            | ConstGeneric::Div(lhs, rhs)
            | ConstGeneric::Mod(lhs, rhs)
            | ConstGeneric::Eq(lhs, rhs)
            | ConstGeneric::NotEq(lhs, rhs)
            | ConstGeneric::Lt(lhs, rhs)
            | ConstGeneric::Gt(lhs, rhs)
            | ConstGeneric::Le(lhs, rhs)
            | ConstGeneric::Ge(lhs, rhs)
            | ConstGeneric::LogicalAnd(lhs, rhs)
            | ConstGeneric::LogicalOr(lhs, rhs)
            | ConstGeneric::LogicalXor(lhs, rhs)
            | ConstGeneric::LeftShift(lhs, rhs)
            | ConstGeneric::RightShift(lhs, rhs) => {
                self.visit_const_generic(lhs);
                self.visit_const_generic(rhs);
            }
            ConstGeneric::LogicalNot(inner)
            | ConstGeneric::IntBitsFor(inner)
            | ConstGeneric::UintBitsFor(inner) => self.visit_const_generic(inner),
        }
    }
}
