mod aliasing;
mod assertion_codegen;
pub mod codegen;
pub mod diff;
pub mod diff_printing;
mod enum_util;
pub mod eval;
pub mod macros;
pub mod passes;
pub mod renaming;
mod type_list;
pub mod types;
pub mod unit_name;
pub mod verilator_wrapper;
mod verilog;
mod wal;

use derive_where::derive_where;
use itertools::Itertools;
use num::{BigInt, BigUint};
use renaming::VerilogNameSource;
use serde::{Deserialize, Serialize};
use spade_common::id_tracker::ExprID;
use types::Type;

use spade_common::location_info::Loc;
use spade_common::name::NameID;
use spade_common::num_ext::InfallibleToBigInt;

pub use unit_name::UnitName;

#[derive(Clone, PartialEq, Debug, Eq, Hash)]
pub enum ConstantValue {
    Int(BigInt),
    Bool(bool),
    String(String),
    Undef(BigUint),
    HighImp,
}

impl ConstantValue {
    pub fn int(val: i32) -> Self {
        Self::Int(val.to_bigint())
    }
}

impl std::fmt::Display for ConstantValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ConstantValue::Int(val) => write!(f, "{val}"),
            ConstantValue::Bool(val) => write!(f, "{val}"),
            ConstantValue::String(val) => write!(f, "{val:?}"),
            ConstantValue::Undef(w) => write!(f, "UNDEF<{w}>"),
            ConstantValue::HighImp => write!(f, "HIGHIMP"),
        }
    }
}

#[derive(Clone, PartialEq, Debug, Hash, Eq, serde::Serialize, serde::Deserialize)]
pub enum ValueNameSource {
    Name(NameID),
    Expr(ExprID),
}

impl From<NameID> for ValueNameSource {
    fn from(value: NameID) -> Self {
        (&value).into()
    }
}

impl From<&NameID> for ValueNameSource {
    fn from(value: &NameID) -> Self {
        Self::Name(value.clone())
    }
}

impl From<&ValueName> for ValueNameSource {
    fn from(value: &ValueName) -> Self {
        match value {
            ValueName::Named(_, _, source) => source.clone(),
            ValueName::Expr(id) => Self::Expr(*id),
        }
    }
}

/// A name of a value. Can either come from the NameID of the underlying
/// variable, or the id of the underlying expression
#[derive(Clone, Debug, Serialize, Deserialize)]
#[derive_where(Hash, Eq, PartialEq, PartialOrd, Ord)]
pub enum ValueName {
    /// A named value in the code with with an index to make that name locally unique
    Named(
        // ID of the name in the generated verilog
        u64,
        // Human readable name in the generated verilog. If this is not unique
        // to the current module, the id will be appended
        String,
        // The original name ID from which this name originates
        // NOTE: Not checked by MIR diff because it is only a metadata field
        #[derive_where(skip)] ValueNameSource,
    ),
    // FIXME: Consider renaming this since it's now used for both patterns and expressions
    /// An un-named expression. In the resulting verilog, this is called _e_$id
    Expr(ExprID),
}

impl ValueName {
    pub fn verilog_name_source_fwd(&self) -> VerilogNameSource {
        match self {
            ValueName::Named(_, _, ValueNameSource::Name(name_id)) => {
                VerilogNameSource::ForwardName(name_id.clone())
            }
            ValueName::Named(_, _, ValueNameSource::Expr(id)) | ValueName::Expr(id) => {
                VerilogNameSource::ForwardExpr(*id)
            }
        }
    }

    pub fn verilog_name_source_back(&self) -> VerilogNameSource {
        match self {
            ValueName::Named(_, _, ValueNameSource::Name(name_id)) => {
                VerilogNameSource::BackwardName(name_id.clone())
            }
            ValueName::Named(_, _, ValueNameSource::Expr(id)) | ValueName::Expr(id) => {
                VerilogNameSource::BackwardExpr(*id)
            }
        }
    }

    pub fn _test_named(id: u64, name: String) -> Self {
        use spade_common::name::Path;

        Self::Named(
            id,
            name.clone(),
            NameID(id, Path::from_strs(&[name.as_str()])).into(),
        )
    }
}

impl std::fmt::Display for ValueName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ValueName::Named(id, s, _) => {
                // The first identifier of each name has the exact same name as the underlying
                // spade variable.
                // However, Vivado has a bug where it treats an escaped `new` as the `new` keyword
                // from `SystemVerilog`, so we need to special case new here
                if *id == 0 && s != "new" {
                    write!(f, "{s}")
                } else {
                    write!(f, "{s}_n{id}")
                }
            }
            ValueName::Expr(id) => write!(f, "e{}", id.0),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ParamName {
    pub name: String,
    pub no_mangle: Option<Loc<()>>,
}

#[derive_where(PartialEq, Eq, Hash)]
#[derive(Clone, Debug)]
pub enum Operator {
    // Binary arithmetic operators
    Add,
    UnsignedAdd,
    Sub,
    UnsignedSub,
    Mul,
    UnsignedMul,
    Div,
    UnsignedDiv,
    Mod,
    UnsignedMod,
    Eq,
    NotEq,
    Gt,
    UnsignedGt,
    Lt,
    UnsignedLt,
    Ge,
    UnsignedGe,
    Le,
    UnsignedLe,
    LeftShift,
    UnsignedLeftShift,
    RightShift,
    UnsignedRightShift,
    LogicalAnd,
    LogicalOr,
    LogicalXor,
    LogicalNot,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
    ReduceAnd,
    ReduceOr,
    ReduceXor,
    USub,
    Not,
    ReadWriteItemsInOut(BigUint),
    BitwiseNot,
    // Divide op[0] by 2**op[1] rounding towards 0
    DivPow2,
    /// Sign extend the first operand with the provided amount of extra bits
    SignExtend,
    ZeroExtend,
    /// Truncate the first operand to fit the size of the target operand.
    /// Should not be used on operands which are smaller than the target
    Truncate,
    /// Concatenate the bits of all input operands
    Concat,
    /// Select [1] if [0] else [2]
    Select,
    /// Corresponds to a match statement.
    ///
    /// `[0]` contains the value to match on. The subsequent values are a triple of branches, i.e. for every branch `i`
    ///
    /// - `[1 + i]`: Local copy of `[0]` which is used for inv signals.
    /// - `[1 + i+1]`: The condition for this branch to be selected
    /// - `[1 + i+2]`: The value to select when the branch is selected. If it contains inv
    ///   wires, those are connected to the local copy
    ///
    /// The backward wires of `[0]` are connected to the first local copy of the branch that was selected
    ///
    /// Branches are prioritized in order, so if more than one branch matches, the earlier one wins.
    // NOTE: We may want to add a MatchUnique for cases where we can guarantee uniqueness,
    // typically match statements with no wildcards
    Match,
    /// Construct an array from the operand expressions
    ConstructArray,
    /// Create a mutable array which is modified on the rising edge of the first argument.
    /// the second argument is an array of (write enable, write address, write data) tuples
    /// which update the array.
    DeclClockedMemory {
        /// Initial values for the memory. Must be const evaluatable
        initial: Option<Vec<Vec<Loc<Statement>>>>,
    },
    IndexArray,
    IndexMemory,
    /// Inspect a copy viewed `inv` wire. If the underlying type has both forward and backward
    /// components, flip the bit layout accordingly during codegen (copy views expose both forward
    /// and backward wires of the underlying value as readable forward wires, with the forward part
    /// occupying the lower bits and the backward part occupying the upper bits. Inspection removes
    /// an `inv` layer, so it needs to flip their positions).
    /// For more info, see the `Inspect` branch on `forward_expression_code`.
    Inspect,
    /// Indexes an array to extract a range of elements
    RangeIndexArray {
        start: BigUint,
        end_exclusive: BigUint,
    },
    /// Compiles to verilog [end_exclusive:start]. Supports single bit indexing, (when
    /// end_exclusive == start + 1, in which case it compiles to [start]
    RangeIndexBits {
        start: BigUint,
        end_exclusive: BigUint,
    },
    /// Construct a tuple from all the operand expressions
    ConstructTuple,
    /// Construct the nth enum variant with the operand expressions as the payload
    ConstructEnum {
        variant: usize,
    },
    ConstructCopyView,
    /// 1 if the input is the specified enum variant
    IsEnumVariant {
        variant: usize,
    },
    /// Get the `member_index`th member of the `variant`th variant.
    EnumMember {
        variant: usize,
        member_index: usize,
    },
    /// Get the `.0`th element of a tuple or a type of the same representation as a tuple, for
    /// example a Struct.
    IndexTuple(u64),

    /// Inverts the direction of all bits of a port. I.e. the forward ports
    /// become backward ports. This is only valid when converting from T to ~T
    FlipPort,

    /// Instantiation of another module with the specified name. The operands are passed
    /// by name to the entity. The operand name mapping is decided by the `argument_names` field of
    /// this variant. The first operand gets mapped to the first argument name, and so on.
    /// The target module can only have a single output which must be the last argument.
    /// The location of the instantiation is optional but can be passed to improve
    /// critical path report readability
    Instance {
        name: UnitName,
        params: Vec<(String, ConstantValue)>,
        /// The names of the arguments in the same order as the operands.
        /// For instance, if the `i`th argument name is "foo" and the `i`th [`Binding`] is
        /// `my_port`, the verilog module will be instantiated with `.foo(my_port)`.
        argument_names: Vec<ParamName>,
        #[derive_where(skip)]
        loc: Option<Loc<()>>,
        verilog_attr_groups: Vec<Vec<(String, Option<String>)>>,
    },
    /// Alias another named value
    Alias,
    /// Like `Alias`, but don't attempt to replace the aliased name with another
    BlackBoxAlias,
    /// Define a variable for the value but don't do anything with it. Useful for creating ports
    Nop,
}

impl Operator {
    pub fn simple_instance(name: UnitName, argument_names: Vec<&str>) -> Self {
        Self::Instance {
            name,
            params: Vec::default(),
            argument_names: argument_names
                .iter()
                .map(|p| ParamName {
                    name: p.to_string(),
                    no_mangle: None,
                })
                .collect(),
            loc: None,
            verilog_attr_groups: vec![],
        }
    }
}

impl std::fmt::Display for Operator {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Operator::Add => write!(f, "Add"),
            Operator::UnsignedAdd => write!(f, "UnsignedAdd"),
            Operator::Sub => write!(f, "Sub"),
            Operator::UnsignedSub => write!(f, "UnsignedSub"),
            Operator::Mul => write!(f, "Mul"),
            Operator::UnsignedMul => write!(f, "UnsignedMul"),
            Operator::Div => write!(f, "Div"),
            Operator::UnsignedDiv => write!(f, "UnsignedDiv"),
            Operator::Mod => write!(f, "Mod"),
            Operator::UnsignedMod => write!(f, "UnsignedMod"),
            Operator::Eq => write!(f, "Eq"),
            Operator::NotEq => write!(f, "NotEq"),
            Operator::Gt => write!(f, "Gt"),
            Operator::UnsignedGt => write!(f, "UnsignedGt"),
            Operator::Lt => write!(f, "Lt"),
            Operator::UnsignedLt => write!(f, "UnsignedLt"),
            Operator::Ge => write!(f, "Ge"),
            Operator::UnsignedGe => write!(f, "UnsignedGe"),
            Operator::Le => write!(f, "Le"),
            Operator::UnsignedLe => write!(f, "UnsignedLe"),
            Operator::LeftShift => write!(f, "LeftShift"),
            Operator::UnsignedLeftShift => write!(f, "UnsignedLeftShift"),
            Operator::RightShift => write!(f, "RightShift"),
            Operator::UnsignedRightShift => write!(f, "UnsignedRightShift"),
            Operator::LogicalAnd => write!(f, "LogicalAnd"),
            Operator::LogicalOr => write!(f, "LogicalOr"),
            Operator::LogicalXor => write!(f, "LogicalXor"),
            Operator::LogicalNot => write!(f, "LogicalNot"),
            Operator::BitwiseAnd => write!(f, "BitwiseAnd"),
            Operator::BitwiseOr => write!(f, "BitwiseOr"),
            Operator::BitwiseNot => write!(f, "BitwiseNot"),
            Operator::BitwiseXor => write!(f, "BitwiseXor"),
            Operator::ReduceAnd => write!(f, "ReduceAnd"),
            Operator::ReduceOr => write!(f, "ReduceOr"),
            Operator::ReduceXor => write!(f, "ReduceXor"),
            Operator::USub => write!(f, "USub"),
            Operator::Not => write!(f, "Not"),
            Operator::Select => write!(f, "Select"),
            Operator::Match => write!(f, "Match"),
            Operator::DivPow2 => write!(f, "DivPow2"),
            Operator::SignExtend => write!(f, "SignExtend"),
            Operator::ZeroExtend => write!(f, "ZeroExtend"),
            Operator::Truncate => write!(f, "Truncate"),
            Operator::Concat => write!(f, "Concat"),
            Operator::ConstructEnum { variant } => write!(f, "ConstructEnum({})", variant),
            Operator::IsEnumVariant { variant } => write!(f, "IsEnumVariant({})", variant),
            Operator::EnumMember {
                variant,
                member_index,
            } => write!(f, "EnumMember({} {})", variant, member_index),
            Operator::ConstructTuple => write!(f, "ConstructTuple"),
            Operator::ConstructArray => write!(f, "ConstructArray"),
            Operator::ConstructCopyView => write!(f, "ConstructCopyView"),
            Operator::DeclClockedMemory { initial } => write!(
                f,
                "DeclClockedMemory({})",
                if let Some(values) = initial {
                    format!(
                        "[{}]",
                        values
                            .iter()
                            .map(|v| format!("[{}]", v.iter().map(|v| format!("{v}")).join(", ")))
                            .join(", ")
                    )
                } else {
                    "None".to_owned()
                }
            ),
            Operator::IndexArray => write!(f, "IndexArray"),
            Operator::IndexTuple(idx) => write!(f, "IndexTuple({})", idx),
            Operator::Inspect => write!(f, "Inspect"),
            Operator::RangeIndexArray {
                start,
                end_exclusive: end,
            } => write!(f, "RangeIndexArray({start}, {end})"),
            Operator::RangeIndexBits {
                start,
                end_exclusive: end,
            } => write!(f, "RangeIndexBits({start}, {end})"),
            Operator::IndexMemory => write!(f, "IndexMemory"),
            Operator::Instance { name, .. } => write!(f, "Instance({})", name.as_verilog()),
            Operator::Alias => write!(f, "Alias"),
            Operator::BlackBoxAlias => write!(f, "BlackBoxAlias"),
            Operator::FlipPort => write!(f, "FlipPort"),
            Operator::Nop => write!(f, "Nop"),
            Operator::ReadWriteItemsInOut(n) => write!(f, "ReadWriteInOut({})", n),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Binding {
    pub name: Loc<ValueName>,
    pub operator: Operator,
    pub operands: Vec<Loc<ValueName>>,
    pub ty: Type,
    pub loc: Option<Loc<()>>,
}

impl std::fmt::Display for Binding {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Binding {
            name,
            operator,
            operands,
            ty,
            loc: _,
        } = self;
        write!(
            f,
            "let {name}: {ty} = {operator}({})",
            operands.iter().map(|op| format!("{op}")).join(", ")
        )
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Register {
    pub name: Loc<ValueName>,
    pub ty: Type,
    pub clock: Loc<ValueName>,
    pub reset: Option<(Loc<ValueName>, Loc<ValueName>)>,
    pub initial: Option<Vec<Loc<Statement>>>,
    pub value: Loc<ValueName>,
    pub loc: Option<Loc<()>>,
}

impl std::fmt::Display for Register {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Register {
            name,
            ty,
            clock,
            reset,
            initial,
            value,
            loc: _,
        } = self;

        let reset = reset
            .as_ref()
            .map(|(trig, val)| format!("({trig}, {val})"))
            .unwrap_or_else(String::new);

        let initial = initial
            .as_ref()
            .map(|i| format!("initial({})", i.iter().map(|s| format!("{s}")).join("; ")))
            .unwrap_or_else(String::new);

        write!(f, "reg({clock}) {name}: {ty}{reset}{initial} = {value}")
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum MemoryPortKind {
    Ro(BigUint),
    Wo(BigUint),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct MemoryPort {
    pub clock: Option<Loc<ValueName>>,
    pub name: Loc<ValueName>,
    pub ty: Type,
    pub kind: MemoryPortKind,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Statement {
    Binding(Binding),
    Register(Register),
    Memory {
        storage: Loc<ValueName>,
        // The type of the backing array
        ty: Type,
        initial: Option<Vec<Vec<Loc<Statement>>>>,
        ports: Vec<MemoryPort>,
    },
    /// A constant expression with the specified ID and value
    Constant(Loc<ValueName>, Type, ConstantValue),
    Assert(Loc<ValueName>),
    Set {
        target: Loc<ValueName>,
        value: Loc<ValueName>,
    },
    /// Fill all padding inv wires with `'X`
    Seal {
        name: Loc<ValueName>,
        ty: Type,
        variant: usize,
    },
    Error,
}

impl std::fmt::Display for Statement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Statement::Binding(b) => write!(f, "{b}"),
            Statement::Register(r) => write!(f, "{r}"),
            Statement::Constant(id, ty, val) => write!(f, "const {id}: {ty} = {val}"),
            Statement::Assert(val) => write!(f, "assert {val}"),
            Statement::Memory {
                storage: _,
                ty,
                initial,
                ports,
            } => {
                let ports = ports
                    .iter()
                    .map(
                        |MemoryPort {
                             clock,
                             name: value,
                             ty,
                             kind: _,
                         }| {
                            let clock = clock
                                .as_ref()
                                .map(|c| format!("({c})"))
                                .unwrap_or(String::new());

                            format!("{}{clock}: {}", value, ty)
                        },
                    )
                    .join("\n");

                // Initial contents omitted because they are likely very large
                let initial = match initial {
                    Some(_) => " initial (...)",
                    None => "",
                };

                write!(f, "memory: {ty}{initial} [{ports}]")
            }
            Statement::Set { target, value } => write!(f, "set {target} = {value}"),
            Statement::Seal { name, ty, variant } => {
                write!(f, "seal {name}: {ty} (variant {variant})")
            }
            Statement::Error => write!(f, "Error"),
        }
    }
}

#[derive(Clone, PartialEq, Debug)]
pub struct MirInput {
    pub name: String,
    pub val_name: Loc<ValueName>,
    pub ty: Type,
    pub no_mangle: Option<Loc<()>>,
}
#[derive(Clone, PartialEq, Debug)]
pub struct Entity {
    /// The name of the module
    pub name: UnitName,
    /// A module input which is called `.1` externally and `.2` internally in the module
    pub inputs: Vec<MirInput>,
    pub output: Loc<ValueName>,
    pub output_type: Type,
    pub verilog_attr_groups: Vec<Vec<(String, Option<String>)>>,
    pub statements: Vec<Loc<Statement>>,
    pub inline: bool,
}

impl std::fmt::Display for Entity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Entity {
            name,
            inputs,
            output,
            output_type,
            statements,
            verilog_attr_groups,
            inline,
        } = self;

        let inputs = inputs
            .iter()
            .map(
                |MirInput {
                     name,
                     val_name,
                     ty,
                     no_mangle,
                 }| {
                    format!(
                        "({}{name}, {val_name}, {ty})",
                        no_mangle.map(|_| "#[no_mangle]").unwrap_or("")
                    )
                },
            )
            .join(", ");

        let statements = statements.iter().map(|s| format!("\t{s}\n")).join("");

        for attrs in verilog_attr_groups {
            let contents = attrs
                .iter()
                .map(|(key, value)| match value {
                    Some(v) => format!("{key} = {v:?}"),
                    None => key.clone(),
                })
                .join(",");

            writeln!(f, "#[verilog_attrs({contents})]")?;
        }

        writeln!(
            f,
            "{inline}entity {name}({inputs}) -> {output_type} {{",
            name = name.as_verilog(),
            inline = if *inline { "inline " } else { "" }
        )?;
        write!(f, "{statements}")?;
        write!(f, "}} => {output}")
    }
}
