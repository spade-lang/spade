use spade_common::{
    location_info::WithLocation,
    name::{Identifier, Path},
};

use crate::{build_items, build_items_with_stdlib, code_compiles, snapshot_error, snapshot_mir};

snapshot_error! {
    visibility_markers_work,
    "
    mod a {
        pub struct Cat {}
        pub(self) enum Dog {}
        pub(super) trait Happy {}
        pub(lib) use Cat as Pet;
    }

    mod b {
        use super::a::Cat as C;
        use super::a::Dog as D; // this will fail
        use super::a::Happy as H;
        use super::a::Pet as P;
    }
    "
}

snapshot_error! {
    implicit_visibility_works,
    "
    mod a {
        mod secret {}
    }

    mod b {
        use super::a::secret; // this will fail
    }
    "
}

snapshot_error! {
    invisible_struct_is_invisible,
    "
    mod a {
        struct Secret {}
    }

    fn test() -> a::Secret {
        a::Secret()
    }
    "
}

snapshot_error! {
    impl_method_generic_args_length_does_not_match_trait_method_generic_args_length,
    "
    trait X {
        fn foo<T2>(self) -> T2;
    }
    struct A {}
    impl X for A {
        fn foo<U1, U2>(self) -> U2 {
            A()
        }
    }
    "
}

snapshot_error! {
    impl_method_generic_args_length_does_not_match_trait_method_generic_args_length_of_0,
    "
    trait X {
        fn foo(self) -> bool;
    }
    struct A {}
    impl X for A {
        fn foo<U1, U2>(self) -> bool {
            false
        }
    }
    "
}

snapshot_error! {
    fn_like_trait_vs_regular_trait_syntax,
    "
    trait Impostor<Args, Output> {}
    fn one<F>(f: F) where F: Fn<(bool, int<8>), bool> {}
    pipeline(2) two<P>(p: P) where P: Pipeline<2>(bool) -> int<8> {}
    fn three<T>(x: T) where T: Impostor(bool, int<8>) -> bool {}
    "
}

snapshot_error! {
    impl_method_generic_args_length_of_0_does_not_match_trait_method_generic_args_length,
    "
    trait X {
        fn foo<U1, U2>(self) -> bool;
    }
    struct A {}
    impl X for A {
        fn foo(self) -> bool {
            false
        }
    }
    "
}

snapshot_error! {
    wrong_number_of_generic_arguments_triggers_error,
    "
    struct S<T> {}
    entity x<T, U>() {
        let a: S<T, U> = S();
    }
    "
}

snapshot_error! {
    duplicate_definition_of_decl_triggers_errors,
    "
    entity X() -> int<8> {
        decl x;
        let x = 0;
        let x = 1;
        x
    }
    "
}

snapshot_error! {
    declaration_without_definition_triggers_error,
    "
    entity X() -> int<8> {
        decl x;
        x
    }
    "
}

snapshot_error! {
    declaration_after_let_requires_new_definition,
    "
    entity X() -> int<8> {
        let x: int<8> = 0;
        decl x;
        x
    }
    "
}

snapshot_error! {
    negative_stage_index,
    "
    pipeline(3) main(clk: clock, x: int<8>) -> int<8> {
            let a = stage(-1).x;
        reg;
        reg;
        reg;
            0
    }
    "
}

snapshot_error! {
    negative_stage_index_later,
    "
    pipeline(3) main(clk: clock, x: int<8>) -> int<8> {
        reg;
        reg;
            let a = stage(-5).x;
        reg;
            0
    }
    "
}

snapshot_error! {
    stage_index_overflow,
    "
    pipeline(3) main(clk: clock, x: int<8>) -> int<8> {
        reg;
        reg;
        reg;
            stage(+1).x
    }
    ",
    false
}

snapshot_error! {
    undefined_label_error,
    "
    pipeline(3) main(clk: clock) -> int<8> {
        reg;
            'a
            let x = 0u8;
        reg;
        reg;
            stage(b).x
    }"
}

code_compiles! {
    multiple_labels_for_same_stage,
    "
    pipeline(3) main(clk: clock) -> int<8> {
        reg;
            'a
            'b
        reg;
        reg;
            0
    }"
}

snapshot_error! {
    single_identifier_enum_lookups_pass_compiler,
    "
    enum X {
        A{x: int<5>},
        B
    }

    use X::A;
    use X::B;

    fn test(x: X) -> X {
        match x {
            A(_) => A(4),
            // If this test works, B, being in scope should not be a variable but remain
            // referring to X::B. In the incorrect behaviour, the single identifier path B
            // binds to X and B() is calling a variable as a function
            B => B(),
        }
    }
    "
}

snapshot_error! {
    simple_self_referential_use_lookup_breaks,
    "
    use x::x;
    "
}

code_compiles! {
    use_tree_compiles,
    "
    mod a {
        pub mod aa {
            pub mod aaa {}
            pub mod aab {}
        }
        pub mod ab {
            pub mod aba {}
        }
    }
    use a::{
        aa::{
            aaa,
            aab,
        },
        ab::aba as alias,
    };
    "
}

snapshot_error! {
    use_tree_cannot_have_alias,
    "
    mod a {
        mod aa {}
        mod ab {}
    }
    use a::{aa, ab} as nope;
    "
}

snapshot_error! {
    extended_self_referential_use_lookup_breaks,
    "
    use x::y;
    use y::x;
    "
}

code_compiles! {
    super_can_be_chained,
    "
    struct Meow {}
    mod a {
        mod b {
            use super::super::Meow;
        }
    }
    "
}

snapshot_error! {
    super_cannot_leave_root_namespace,
    "
    mod a {
        mod b {
            use super::super::super::Meow;
        }
    }
    "
}

code_compiles! {
    self_parameter_vs_self_module,
    "
    struct Meow {}

    impl Meow {
        fn method(self) {
            let x = self::Meow();
            let y = self;
        }
    }
    "
}

code_compiles! {
    alias_cycle_avoidance_mechanism_allows_revisiting_aliases,
    "
    mod x {
        pub use super::a::z as b;
        pub mod z {
            pub enum Meow {}
        }
    }

    use x as a;
    use a::b::Meow;
    "
}

code_compiles! {
    multiple_aliases_can_be_traversed,
    "
    mod x {
        pub struct Meow {}
    }

    use x as a;
    use a as b;
    use b::Meow;
    "
}

snapshot_error! {
    match_expressions_open_new_scopes,
    "
    fn test(x: int<32>) -> int<32> {
        let _: int<32> = match x {
            a => 0
        };

        a
    }
    "
}

code_compiles! {
    if_let_works,
    "
    fn test() {
        let _ = if let (true, 8) = (true, 0u10) {
            true
        } else {
            false
        };
    }
    "
}

code_compiles! {
    if_let_names_are_visible_inside_on_true_block,
    "
    fn test() {
        let _ = if let (b, 8) = (true, 0u10) {
            b
        } else {
            false
        };
    }
    "
}

code_compiles! {
    if_let_is_chainable,
    "
    fn test() {
        let _ = if let (b, 8) = (true, 0u10) {
            0u2
        } else if let [0, 1] = [0u8, 2] {
            1u2
        } else {
            2u2
        };
    }
    "
}

snapshot_error! {
    if_requires_else,
    "
    fn test() {
        let _ = if true {
            0u2
        };
    }
    "
}

snapshot_error! {
    if_let_requires_else,
    "
    fn test() {
        let _ = if let x = true {
            0u2
        };
    }
    "
}

code_compiles! {
    gen_if_does_not_require_else_on_true,
    "
    fn test() {
        gen if true {
            let _ = 0u2;
        }
    }
    "
}

code_compiles! {
    gen_if_does_not_require_else_on_false,
    "
    fn test() {
        gen if false {
            let _ = 0u2;
        }
    }
    "
}

code_compiles! {
    gen_if_without_else_typechecks_correctly_positive_on_true,
    "
    fn test() {
        gen if true {
            let _ = 0u2;
        }
    }
    "
}

code_compiles! {
    gen_if_without_else_typechecks_correctly_positive_on_false,
    "
    fn test() {
        gen if false {
            let _ = 0u2;
        }
    }
    "
}

snapshot_error! {
    gen_if_without_else_typechecks_correctly_negative_on_true,
    "
    fn test() -> uint<2> {
        gen if true {
            0u2
        }
    }
    "
}

snapshot_error! {
    gen_if_without_else_typechecks_correctly_negative_on_false,
    "
    fn test() -> uint<2> {
        gen if false {
            0u2
        }
    }
    "
}

code_compiles! {
    match_expression_names_are_visible_inside_if_conditions,
    "
    fn test(x: int<32>, y: int<32>) -> int<32> {
        match (x, y) {
            (a, b) if a == b => 0,
            (a, b) => a ^ b,
        }
    }
    "
}

snapshot_error! {
    unused_attribute_errors_on_extern_entity,
    "
        #[uwu]
        unsafe extern entity a() -> bool;
    "
}

snapshot_error! {
    unused_attribute_errors_on_entity,
    "
        #[uwu]
        entity a() -> bool {true}
    "
}

snapshot_error! {
    unused_attribute_errors_on_pipeline,
    "
        #[uwu]
        pipeline(1) a(clk: clock) -> bool {reg; true}
    "
}

#[test]
fn enum_variant_with_0_arguments_works() {
    let code = r#"
            enum Opt<T> {
                Never,
                Gonna,
                Give { Ephippidae: T },
                You,
                Up,
            }

            use Opt as o;
            use o::Never;

            entity main() -> Opt<int<8>> {
                Never
            }
        "#;

    build_items(code);
}

#[test]
fn none_without_parens_works() {
    let code = r#"
        entity main() -> Option<int<8>> {
            None
        }
    "#;

    build_items_with_stdlib(code);
}

#[test]
fn nested_use_compiles_correctly() {
    let code = r#"
        mod A {
            pub struct X {x: bool}
        }

        mod B {
            use lib::A::X;

            fn a() -> X {
                X(true)
            }
        }
    "#;

    build_items(code);
}

#[test]
fn complicated_namespace_use_works() {
    let code = r#"
        mod proj {
            mod m1 {
                use proj::m2::a; // compared to complicated_namespace_direct_fails, this adds `proj::`
            }

            mod m2 {
                pub use b::a;
                mod b {
                    pub fn a() {}
                }
            }
        }
    "#;

    build_items(code);
}

snapshot_error! {
    complicated_namespace_direct_fails,
    "
    mod proj {
        mod m1 {
            use m2::a; // compared to `complicated_namespace_use_works`, this lacks `proj::`
        }

        mod m2 {
            use b::a;
            mod b {
                fn a() {}
            }
        }
    }
    ",
    false
}

#[test]
fn type_inference_works_for_declared_variables() {
    let code = r#"
    fn test() -> bool {
        let x: Option<(int<8>, int<8>)> = Option::Some((0, 0));

        let _ = match x {
            Option::Some(x) => true,
            _ => false
        };

        match x {
            Option::Some((a, b)) => true,
            _ => false
        }
    }
    "#;

    build_items(code);
}

#[test]
fn use_of_namespace_works() {
    let code = r#"
        mod a {
            pub mod b {
                pub struct X {x: bool}
            }
        }

        use a::b;

        fn x() -> b::X {
            b::X(true)
        }
    "#;

    build_items(code);
}

snapshot_error! {
    use_of_nothing_is_error,
    "
        use a::b;
    "
}

code_compiles! {
    struct_self_pattern_works,
    "
        struct Foo<T, U, #uint N> {
            t: T,
            u: [U; N],
        }

        impl<T> Foo<T, bool, 2> {
            fn foo(self) -> (T, [bool; 2]) {
                match self {
                    Self { t, u } => (t, u),
                }
            }
        }
    "
}

snapshot_error! {
    struct_self_pattern_replaced_types_work,
    "
        struct Foo<T, U, #uint N> {
            t: T,
            u: [U; N],
        }

        impl<T> Foo<T, bool, 2> {
            fn foo(self) -> (T, [bool; 2]) {
                match self {
                    Self { t, u: [(), ()] } => (t, false),
                }
            }
        }
    "
}

code_compiles! {
    struct_self_constructor_works,
    "
        struct Foo<T, U, #uint N> {
            t: T,
            u: [U; N],
        }

        impl<T> Foo<T, bool, 2> {
            fn foo(self, t: T) -> Self {
                Self { t, u: [true, false] }
            }
        }
    "
}

snapshot_error! {
    struct_self_constructor_replaced_types_work,
    "
        struct Foo<T, U, #uint N> {
            t: T,
            u: [U; N],
        }

        impl<T> Foo<T, bool, 2> {
            fn foo(self, t: T) -> Self {
                Self { t, u: [(), ()] }
            }
        }
    "
}

code_compiles! {
    enum_self_pattern_works,
    "
        enum Maybe<L, R, #uint N> {
            Left { val: [L; N] },
            Right { val : [R; N] },
        }

        impl<T> Maybe<T, bool, 2> {
            fn foo(self, t: T) -> ([T; 2], [bool; 2]) {
                match self {
                    Self::Left { val } => (val, [true, false]),
                    Self::Right { val } => ([t, t], val),
                }
            }
        }
    "
}

snapshot_error! {
    enum_self_pattern_replaced_types_work,
    "
        enum Maybe<L, R, #uint N> {
            Left { val: [L; N] },
            Right { val : [R; N] },
        }

        impl<T> Maybe<T, bool, 2> {
            fn foo(self, t: T) -> ([T; 2], [(); 2]) {
                match self {
                    Self::Left { val } => (val, [(), ()]),
                    Self::Right { val } => ([t, t], val),
                }
            }
        }
    "
}

code_compiles! {
    enum_self_constructor_works,
    "
        enum Maybe<L, R, #uint N> {
            Left { val: [L; N] },
            Right { val : [R; N] },
        }

        impl<T> Maybe<T, bool, 2> {
            fn foo(self, t: T, u: bool) -> [Self; 2] {
                [Self::Left([t, t]), Self::Right([u, u])]
            }
        }
    "
}

snapshot_error! {
    enum_self_constructor_replaced_types_work,
    "
        enum Maybe<L, R, #uint N> {
            Left { val: [L; N] },
            Right { val : [R; N] },
        }

        impl<T> Maybe<T, bool, 2> {
            fn foo(self, t: T, u: ()) -> [Self; 2] {
                [Self::Left([t, t]), Self::Right([u, u])]
            }
        }
    "
}

#[test]
fn global_use_statements_work_across_modules() {
    let code = r#"
        mod std {
            pub enum Opt<T> {
                Some{val: T},
                None
            }
        }


        mod submod {
            use std::Opt;

            fn x() -> Opt<bool> {
                Opt::None()
            }
        }
        "#;

    build_items(code);
}

#[test]
fn use_statements_are_visible_before_appearing_in_source_code() {
    let code = r#"
        mod std {
            pub mod Opt {
                pub enum Opt<T> {
                    Some{val: T},
                    None
                }
            }
        }

        mod mcp3002 {
            mod adc {
                struct SpiOut {
                    received_data: Opt<int<16>>
                }
            }
        }

        use std::Opt::Opt;
        "#;

    build_items(code);
}

snapshot_error! {
    duplicate_item_names,
    "
        fn a() -> bool {
            true
        }
        fn a() -> bool {
            false
        }
    "
}

snapshot_error! {
    duplicate_item_names2,
    "
        fn a() -> bool {
            true
        }
        pipeline(0) a(clk: clock) -> bool {
            false
        }
    "
}

snapshot_error! {
    duplicate_item_names3,
    "
        fn a() -> bool {
            true
        }
        struct a{}
    "
}

snapshot_error! {
    duplicate_item_names4,
    "
        fn a() -> bool {
            true
        }
        enum a{}
    "
}

snapshot_error! {
    duplicate_item_names6,
    "
        fn a() -> bool {
            true
        }
        mod x {fn b() -> bool {true}}
        use x::b as a;
    "
}

snapshot_error! {
    duplicate_item_names7,
    "
        fn b() -> bool {
            true
        }
        mod x {fn b() -> bool {true}}
        use x::b;
    "
}

code_compiles! {
    const_generics_in_impl_block,
    "
        impl<#uint N> uint<N> {
            fn twice(self) -> uint<{N + 1}> {
                self + self
            }

            fn times<#uint M>(self, other: uint<M>) -> uint<{N + M}> {
                self * other
            }
        }

        fn test() {
            let x = 5u8.twice();
            let y = 5u8.times(2u10);
        }
    "
}

snapshot_error! {
    const_generics_in_impl_block_typecheck_correctly,
    "
        impl<#uint N> uint<N> {
            fn twice(self) -> uint<{N + 2}> {
                self + self
            }

            fn times<#uint M>(self, other: uint<M>) -> uint<{N + M + 1}> {
                self * other
            }
        }

        fn test() {
            let x = 5u8.twice();
            let y = 5u8.times(2u10);
        }
    "
}

snapshot_error! {
    inst_function_used,
    "
        mod a {
            pub fn foo() -> bool { true }
        }

        use a::foo;

        entity test() -> bool {
            inst foo()
        }
    "
}

snapshot_error! {
    good_error_message_on_empty_match_statement,
    "
        fn match_bool(x: bool) -> bool {
            match x {

            }
        }"
}

snapshot_error! {
    names_do_not_leak_across_match_branches,
    "
        fn test() -> int<10> {
            match Some(true) {
                Some(count) => 0,
                None => count
            }
        }
        "
}

snapshot_error! {
    ports_can_not_contain_values,
    "struct A {
        x: int<32>,
    }"
}

snapshot_error! {
    non_ports_can_not_contain_ports,
    "struct A {
        x: int<32>
    }"
}

snapshot_error! {
    non_ports_can_not_contain_tuple_ports,
    "struct A {
        x: (int<32>, bool)
    }"
}

snapshot_error! {
    non_ports_can_not_contain_mut_wires,
    "struct A {
        x: inv int<32>
    }"
}

snapshot_error! {
    non_ports_can_not_contain_transitive_ports,
    "
    struct P {
        x: int<32>
    }
    struct A {
        x: P
    }"
}

snapshot_error! {
    tuple_type_specs_can_not_contain_ports_and_values,
    "
    unsafe extern entity x(a: (int<32>, int<32>)) -> bool;"
}

snapshot_error! {
    generics_in_ports_can_not_be_bare,
    "
    struct P<T> {
        x: T
    }
    "
}

snapshot_error! {
    enums_can_not_have_ports,
    "enum X {
        A{x: int<32>}
    }"
}

snapshot_error! {
    enums_can_not_have_transitive_ports,
    "
    struct A {}
    enum X {
        A{x: A}
    }"
}

snapshot_error! {
    wires_of_ports_are_disallowed,
    "
    struct A {}


    unsafe extern entity x(a: A) -> bool;
    "
}

snapshot_error! {
    mut_wires_of_ports_are_disallowed,
    "
    struct A {}


    unsafe extern entity x(a: inv A) -> bool;
    "
}

snapshot_error! {
    duplicate_enum_variants,
    "
    enum E {
        A,
        B,
        A,
    }
    "
}

snapshot_error! {
    generics_given_for_generic_type,
    "
    enum Test<T, U> {
        B { value: T<U> },
    }
    "
}

snapshot_error! {
    multiple_arguments_same_name,
    "unsafe extern fn multiple(foo: bool, bar: bool, foo: bool);"
}

snapshot_error! {
    pipeline_depth_mismatch,
    "
    pipeline(3) p(clk: clock, b: bool) -> bool {
        reg;
        reg;
        reg;
            b
    }

    entity top(clk: clock) -> bool {
        inst(2) p(clk, true)
    }
    "
}

snapshot_error! {
    duplicate_declarations,
    "
    fn main() -> bool {
        decl x, x;
        let x = false;
        true
    }
    "
}

snapshot_error! {
    undefined_identifiers,
    "
    fn main() -> bool {
        let a = test;
        true
    }
    "
}

// NOTE: This test should be removed once/if we introduce higher order functions
snapshot_error! {
    functions_are_not_returnable_values,
    "
        fn f() -> bool { true }
        fn main() -> bool {
            let x = f;
            true
        }
    "
}

snapshot_error! {
    types_are_not_returnable_values,
    "
        struct test {}
        fn main() -> bool {
            let x = test;
            true
        }
    "
}

snapshot_error! {
    pipeline_without_arguments,
    "
        pipeline(1) pipe() -> bool {
            reg;
                true
        }
    "
}

snapshot_error! {
    pattern_list_length_mismatch_struct,
    "
        struct X {
            a: bool,
            B: bool
        }

        fn main(x: X) -> X {
            let X(a, b, c) = x;
            x
        }

    "
}

snapshot_error! {
    pattern_list_length_mismatch_enum_variant,
    "
    enum X {
        A { one: bool, two: bool }
    }

    fn main(x: X) -> X {
        match x {
            X::A(one, two, three) => x
        }
    }
    "
}

snapshot_error! {
    self_in_free_standing_function,
    "fn a(self) -> bool {true}"
}

snapshot_error! {
    extern_fn_methods_produce_error,
    "
        struct X {}
        impl X {
            unsafe extern fn x(self, x: bool) -> bool;
        }
    "
}

snapshot_error! {
    named_struct_patterns_errors_if_missing_bindings,
    "
    struct A {x: bool}

    fn test(a: A) -> bool {
        let A {} = a;
        true
    }
    "
}

snapshot_error! {
    named_struct_patterns_errors_if_binding_to_undefined_name,
    "
    struct A {x: bool}

    fn test(a: A) -> bool {
        let A { y } = a;
        true
    }
    "
}

snapshot_error! {
    named_struct_patterns_errors_if_multiple_bindings_to_same_name,
    "
    struct A {x: bool}

    fn test(a: A) -> bool {
        let A { x, x } = a;
        true
    }
    "
}

snapshot_error! {
    single_use_multiple_definition,
    "
    struct A {}
    use A;
    "
}

snapshot_error! {
    single_use_unknown_definition,
    "
    use X;
    fn x(x: X) -> bool { false }
    "
}

snapshot_error! {
    partial_undeclared_name,
    "
    mod mod1 {
        mod mod2 {
            fn yes() -> bool { true }
        }
    }

    fn top() -> bool {
        mod1::yes()
    }
    ",
    false
}

snapshot_error! {
    partial_undeclared_name_2,
    "
    mod a {
        mod c {}
    }
    use a::b::c;
    ",
    false
}

snapshot_error! {
    partial_undeclared_name_3,
    "
    mod wrap {
        mod mod1 {
            mod mod2 {
                fn yes() -> bool { true }
            }
        }

        fn top() -> bool {
            mod1::yes()
        }
    }
    ",
    false
}

snapshot_error! {
    enum_value_creation_error_over_alias_resolves_correctly,
    "
    use Option::Some as Same;

    entity main() -> Option<int<8>> {
        Same
    }
    "
}

snapshot_error! {
    unused_broken_alias_still_errors,
    "
    use this_is_unknown::a;
    ",
    false
}

snapshot_error! {
    undeclared_errors_in_alias_not_usecase,
    "
    use aaaaaaa::thing;

    entity t(clk: clock) -> bool {
        thing()
    }
    ",
    false
}

snapshot_error! {
    expect_function_got_entity_error_works,
    "entity x() -> bool {true}

    entity test() -> bool {
        x()
    }"
}

snapshot_error! {
    expect_function_got_entity_error_works_stmt,
    "entity x() -> bool {true}

    entity test() -> bool {
        x();
        false
    }"
}

snapshot_error! {
    expect_function_got_pipeline_error_works,
    "pipeline(0) x(clk: clock) -> bool {true}

    entity test(clk: clock) -> bool {
        x(clk)
    }"
}

snapshot_error! {
    expect_pipeline_got_function_error_works,
    "fn x() -> bool {true}

    entity test() -> bool {
        inst(0) x()
    }"
}

snapshot_error! {
    expect_pipeline_got_entity_error_works,
    "entity x(clk: clock) -> bool {true}

    entity test(clk: clock) -> bool {
        inst(0) x(clk)
    }"
}

snapshot_error! {
    expect_entity_got_function_error_works,
    "fn x() -> bool {true}

    entity test() -> bool {
        inst x()
    }"
}

snapshot_error! {
    expect_entity_got_pipeline_error_works,
    "pipeline(0) x(clk: clock) -> bool {true}

    entity test(clk: clock) -> bool {
        inst x(clk)
    }"
}

snapshot_error! {
    enum_variant_pattern_without_arguments_one,
    "
        enum E {
            Variant { b: bool },
        }

        fn f(e: E) -> bool {
            let E::Variant = e;
            false
        }
    "
}

snapshot_error! {
    enum_variant_pattern_without_arguments_three,
    "
        enum E {
            Variant { b1: bool, b2: bool, b3: bool },
        }

        fn f(e: E) -> bool {
            let E::Variant = e;
            false
        }
    "
}

snapshot_error! {
    negative_pipeline_depth_is_disallowed,
    "pipeline(-1) x(clk: clock) -> bool {
        true
    }"
}

snapshot_error! {
    negative_pipeline_inst_is_disallowed,
    "
    pipeline(0) y(clk: clock) -> bool {
        true
    }
    pipeline(0) x(clk: clock) -> bool {
        inst(-1) y(clk)
    }"
}

snapshot_error! {
    negative_reg_counts_are_disallowed,
    "
        pipeline(0) x(clk: clock) -> bool {
            reg*-10;
                true
        }
    ",
    false
}

snapshot_error! {
    inverting_non_port_type,
    "unsafe extern entity x(t: inv int<8>) -> int<8>;"
}

snapshot_error! {
    unused_attribute_on_parameter_is_an_error,
    "fn test(#[owo] a: bool) -> bool {true}"
}

snapshot_error! {
    unused_attribute_on_self_is_an_error,
    "struct Foo {}
    impl Foo {
        fn test(#[fsm] self) -> bool {true}
    }"
}

snapshot_error! {
    registers_can_not_be_no_mangle,
    "entity x(clk: clock) -> bool {
        #[no_mangle]
        reg(clk) x = false;
        x
    }"
}

snapshot_error! {
    structs_can_not_be_no_mangle,
    "#[no_mangle]
    struct X {
    }"
}

code_compiles! {
    self_can_be_no_mangle,
    "struct Foo {}
    impl Foo {
        fn test(#[no_mangle] self) -> bool {true}
    }"
}

snapshot_error! {
    no_mangle_can_only_take_all,
    "#[no_mangle(notall)]
    entity foo() {}"
}

snapshot_error! {
    no_mangle_all_compiles_with_no_ports,
    "#[no_mangle(all)]
    entity foo() {}"
}

snapshot_error! {
    no_mangle_all_compiles_with_ports,
    "#[no_mangle(all)]
    entity foo(foo: int<8>) {}"
}

snapshot_error! {
    no_mangle_all_errors_on_output_type,
    "#[no_mangle(all)]
    entity foo() -> int<8> { 0 }"
}

snapshot_error! {
    no_mangle_all_errors_on_output_type_with_valid_suggestion,
    "#[no_mangle(all)]
    entity foo(out: int<8>) -> int<8> {
        let a = out;
        let b = trunc(out + 1);
        b
    }"
}

snapshot_error! {
    no_mangle_all_error_correctly_formats_suggested_inverted_type_for_wire,
    "#[no_mangle(all)]
    entity foo() -> int<8> {
        let (a, a_inv) = port();
        a
    }"
}

snapshot_error! {
    no_mangle_all_errors_on_output_type_with_valid_suggestion_multiline,
    "#[no_mangle(all)]
    entity foo(
        a: int<8>,
        out: int<8>,
    ) -> int<8> {
        let b = trunc(a + out);
        b
    }"
}

snapshot_error! {
    structs_can_not_be_fsm,
    "#[fsm]
    struct X {
    }"
}

snapshot_error! {
    condition_on_multiplied_stage_is_disallowed,
    "
        pipeline(3) x(clk: clock) -> bool {
            reg[false]*3;
                false
        }
    "
}

snapshot_error! {
    condition_on_multiplied_stage_is_disallowed_single_extra_stage,
    "
        pipeline(2) x(clk: clock) -> bool {
            reg[false]*2;
                false
        }
    "
}

#[test]
fn no_mangle_compiles_on_extern() {
    let code = r#"
        #[no_mangle]
        unsafe extern entity drum_v(a: int<16>, b: int<16>) -> int<32>;
    "#;

    build_items(code);
}

snapshot_error! {
    enum_variant_suggestion,
    "
        enum A {
            V1{arg1: bool, arg2: bool},
            V2
        }

        fn a() -> A {
            A::V1
        }
    "
}

#[test]
fn zero_argument_enum_variants_dont_need_args() {
    let code = "
        enum A {
            V1{arg1: bool, arg2: bool},
            V2
        }

        fn a() -> A {
            A::V2
        }
    ";
    build_items(code);
}

snapshot_error! {
    using_generic_as_type_level_integer,
    "
        fn test<T>() -> int<8> {
            T
        }
    "
}

snapshot_error! {
    using_a_type_as_a_type_level_integer,
    "
        struct T {}
        fn test() -> int<8> {
            T
        }
    "
}

#[test]
fn access_pipeline_reg_from_block() {
    let code = r#"
        pipeline(3) main(clk: clock) -> int<8> {
                let a = { stage(+1).b };
            reg;
                let b = 0;
            reg;
            reg;
                a
        }
    "#;

    build_items(code);
}

#[test]
fn access_pipeline_reg_twice() {
    let code = r#"
        pipeline(3) main(clk: clock) -> int<8> {
                let a = stage(+1).b;
                let c = stage(+2).b;
            reg;
                let b = 0;
            reg;
            reg;
                a
        }
    "#;

    build_items(code);
}

snapshot_error! {
    access_undefined_pipeline_reg,
    "
    pipeline(3) main(clk: clock) -> int<8> {
            let a = stage(+2).d;
        reg;
        reg;
            let c = 0;
        reg;
            c
    }
    "
}

snapshot_error! {
    stage_laundering,
    "
    pipeline(3) main(clk: clock) -> int<8> {
            let a = stage(+2).c;
            let b = c; // <-- This should be an error
        reg;
        reg;
            let c = 0;
        reg;
            c
    }
    "
}

#[test]
fn trait_impls_inside_modules_works() {
    let code = r#"
        struct A {}
        trait X {
            fn foo(self) -> bool;
        }

        mod M {
            impl X for A {
                fn foo(self) -> bool {
                    true
                }
            }
        }
    "#;

    build_items(code);
}

snapshot_error! {
    generic_trait_used_without_param_spec,
    "
        trait X<T> {}
        struct S {}
        impl X for S {}
    "
}

snapshot_error! {
    non_generic_trait_used_with_param_spec,
    "
        trait X {}
        struct S {}
        impl<T> X<T> for S {}
    "
}

snapshot_error! {
    generic_trait_used_with_wrong_number_of_params,
    "
        trait X<T, U> {}
        struct S {}
        impl<T> X<T> for S {}
    "
}

code_compiles! {
    impls_on_arrays_work,
    "
        impl [bool; 8] {
            fn func(self) {}
        }

        fn test() {
            [true; 8].func()
        }
    "
}

snapshot_error! {
    trait_spec_match_check_is_structural,
    "
        struct X {}

        trait T {
            fn generic<T1, T2>(self, x: (T1, T2));
        }

        impl T for X {
            fn generic<T2, T1>(self, x: (T1, T2)) {}
        }
    "
}

snapshot_error! {
    tuple_members_must_be_types,
    "
        fn test(x: (bool, 2)) {}
    "
}

snapshot_error! {
    wire_targets_must_be_types,
    "
        fn test(x: inv 2) {}
    "
}

snapshot_error! {
    inv_targets_must_be_types,
    "
        fn test(x: inv 2) {}
    "
}

code_compiles! {
    type_aliases_work,
    "
        type Pair<A, B> = (A, B);
        type Left<A> = Pair<A, ()>;

        fn test() {
            let p: Pair<bool, bool> = (true, false);
            let q: Left<bool> = (true, ());
        }
    "
}

code_compiles! {
    type_aliases_alias_struct_constructors,
    "
        struct Base<T, U> { t: T, u: U }
        type Mid<M> = Base<M, uint<8>>;
        type Top = Mid<bool>;

        fn test() {
            let _: Base<bool, uint<8>> = Mid { t: true, u: 8u8 };
            let _: Base<bool, uint<8>> = Top { t: true, u: 8u8 };
            let _: Mid<bool> = Base { t: true, u: 8u8 };
            let _: Top = Top { t: true, u: 8u8 };
        }
    "
}

code_compiles! {
    type_aliases_alias_enum_variants,
    "
        enum Base<T, U> { Variant { t: T, u: U } }
        type Mid<M> = Base<M, uint<8>>;
        type Top = Mid<bool>;

        fn test() {
            let _: Base<bool, uint<8>> = Mid::Variant { t: true, u: 8u8 };
            let _: Base<bool, uint<8>> = Top::Variant { t: true, u: 8u8 };
            let _: Mid<bool> = Base::Variant { t: true, u: 8u8 };
            let _: Top = Top::Variant { t: true, u: 8u8 };
        }
    "
}

snapshot_error! {
    type_aliases_cannot_alias_ports,
    "
    type A = bool;
    "
}

snapshot_error! {
    type_aliases_cannot_alias_inout,
    "
    type A = inout<bool>;
    "
}

snapshot_error! {
    type_declaration_cycle_is_rejected,
    "
    type A = (B, bool);
    struct B { x: [C; 3] }
    enum C { Variant { val: Option<A> } }
    "
}

snapshot_error! {
    type_declaration_cycle_with_itself_is_rejected,
    "
    type A = A;
    "
}

snapshot_error! {
    lambda_variables_are_not_visible_externally,
    "
        fn test() {
            let l = fn || {
                let x = 0u8;
            };
            let y = x;
        }
    "
}

snapshot_mir! {
    lambda_captures_work,
    "
        fn test() {
            let x = 0u8;
            let l = fn|| {
                let y = x;
            }.call((,));
        }
    ",
    all
}

code_compiles! {
    lambdas_do_not_clear_the_current_unit_context,
    "
        fn test() {
            let l2 = fn|| {
            };
            let l = fn|| {
            };
        }
    "
}

snapshot_mir! {
    nested_lambdas_can_capture,
    "
        fn test() {
            let x = 0u8;
            let l2 = fn|| {
                let z = 0u8;
                let l: () = fn|| {
                    let y = (x, z);
                }.call((,));
            }.call((,));
        }
    ",
    all
}

snapshot_error! {
    supertrait_cycle_is_rejected,
    "
    trait A: B + C {}
    trait B: D {}
    trait C: D {}
    trait D: A {}
    "
}

snapshot_error! {
    supertrait_cycle_with_itself_is_rejected,
    "
    trait A: A {}
    "
}

snapshot_error! {
    supertraits_are_enforced,
    "
    trait A: B {}
    trait B {}

    impl A for bool {}

    struct S<T: A> { t: T }

    fn test() {
        let _ = S(false);
    }
    "
}

code_compiles! {
    supertraits_methods_are_accessible,
    "
    trait A: B {}
    trait B {
        fn method_from_b(self);
    }

    impl A for bool {}

    impl B for bool {
        fn method_from_b(self) {}
    }

    fn foo<T: A>(a: T) {
        a.method_from_b();
    }

    fn test() {
        foo(true);
    }
    "
}

snapshot_error! {
    method_provided_by_different_traits_conflict,
    "
    trait A {
        fn foo(self);
    }

    trait B {
        fn foo(self);
    }

    impl A for bool {
        fn foo(self) {}
    }

    impl B for bool {
        fn foo(self) {}
    }

    fn test() {
        true.foo();
    }
    "
}

code_compiles! {
    method_provided_by_different_traits_allowed_if_anonymous_impl_shadows_it,
    "
    trait A {
        fn foo(self);
    }

    trait B {
        fn foo(self);
    }

    impl A for bool {
        fn foo(self) {}
    }

    impl B for bool {
        fn foo(self) {}
    }

    impl bool {
        fn foo(self) {}
    }

    fn test() {
        true.foo();
    }
    "
}

code_compiles! {
    type_param_defaults_work,
    "
    struct S<T = bool> {}

    fn test() {
        let _ = S();
    }
    "
}

code_compiles! {
    type_param_defaults_can_be_skipped_by_position,
    "
    struct S<T, U = bool> { t: T, u: U }

    fn test() {
        let _ = S::<()> { t: (), u: false };
    }
    "
}

code_compiles! {
    type_param_defaults_can_be_skipped_by_name,
    "
    struct S<T, U = bool> { t: T, u: U }

    fn test() {
        let _ = S::$<T: ()> { t: (), u: false };
    }
    "
}

code_compiles! {
    type_param_defaults_can_be_overridden_by_position,
    "
    struct S<T, U = bool> { t: T, u: U }

    fn test() {
        let _ = S::<(), ()> { t: (), u: () };
    }
    "
}

code_compiles! {
    type_param_defaults_can_be_overridden_by_name,
    "
    struct S<T, U = bool> { t: T, u: U }

    fn test() {
        let _ = S::$<T: (), U: ()> { t: (), u: () };
    }
    "
}

snapshot_error! {
    type_param_defaults_must_be_overridden_explicitly,
    "
    struct S<T = bool> { val: T }

    fn test() {
        let _ = S { val: () };
    }
    "
}

snapshot_error! {
    type_param_defaults_missing_params_report,
    "
    struct S<T, U, V = bool> { t: T, u: U, v: V }

    fn test() {
        let _ = S::<()> { t: (), u: (), v: () };
    }
    "
}

snapshot_error! {
    type_param_defaults_must_be_packed_at_the_end,
    "
    struct S<T = bool, U, V = ()> {}

    fn test() {
        let _ = S();
    }
    "
}

code_compiles! {
    trait_param_defaults_work,
    "
    trait Trout<T = bool> {}
    impl Trout for bool {}
    "
}

code_compiles! {
    trait_param_defaults_can_be_skipped,
    "
    trait Trout<T, U = bool> {}
    impl Trout<()> for bool {}
    "
}

code_compiles! {
    trait_param_defaults_can_be_overridden,
    "
    trait Trout<T, U = bool> {}
    impl Trout<(), bool> for bool {}
    "
}

snapshot_error! {
    trait_param_defaults_missing_params_report,
    "
    trait Trout<T, U, V = bool> {}
    impl Trout<bool> for bool {}
    "
}

snapshot_error! {
    trait_param_defaults_must_be_packed_at_the_end,
    "
    trait Trout<T = bool, U, V = ()> {}
    "
}

code_compiles! {
    trait_param_defaults_are_passed_down_to_impls,
    "
    trait Trout<T = bool> {
        fn f(self, x: T);
    }

    impl Trout for bool {
        fn f(self, x: bool) {}
    }
    "
}

code_compiles! {
    unit_param_defaults_work,
    "
    unsafe extern fn f<#uint N = 1>();
    fn test() {
        unsafe { f(); }
    }
    "
}

code_compiles! {
    unit_param_defaults_missing_params_report,
    "
    unsafe extern fn f<#uint N, #int M = -1>();
    fn test() {
        unsafe { f::<2>(); }
    }
    "
}

code_compiles! {
    unit_param_defaults_can_be_overridden,
    "
    unsafe extern fn f<#uint N, #int M = -1>();
    fn test() {
        unsafe { f::<2, 3>(); }
    }
    "
}

snapshot_error! {
    unit_param_defaults_can_be_skipped,
    "
    unsafe extern fn f<#uint N, #int M, #uint O = -1>();
    fn test() {
        unsafe { f::<2>(); }
    }
    "
}

snapshot_error! {
    unit_param_defaults_must_be_packed_at_the_end,
    "
    unsafe extern fn f<#uint N = 1, #uint M, #uint O = 2>() -> (T, U, V);
    "
}

snapshot_mir! {
    array_labels_work,
    "
        fn test() -> [uint<8>; 4]{
            [
                'a 0,
                @a.index,
                @b.index,
                'b 10
            ]
        }
    "
}

snapshot_mir! {
    array_labels_work2,
    "
        mod test {
            fn test() {
                let _: [uint<8>; _] = [
                    'first
                    @first.index,
                ];
            }
        }
    "
}

code_compiles! {
    associated_types_work,
    "
        trait Trout {
            type Inner;
            fn swim(self, x: Self::Inner) -> Self;
        }

        impl Trout for bool {
            type Inner = Self;
            fn swim(self, x: Self::Inner) -> Self { x }
        }
    "
}

snapshot_error! {
    missing_associated_types_are_rejected,
    "
        trait Trout {
            type Inner;
        }

        impl Trout for bool {}
    "
}

snapshot_error! {
    extra_associated_types_are_rejected,
    "
        trait Trout {
        }

        impl Trout for bool {
            type Inner = ();
        }
    "
}

snapshot_error! {
    associated_types_name_conflicts_are_reported,
    "
        trait Trout {
            type Inner;
        }

        enum E { Inner }

        impl Trout for E {
            type Inner = uint<8>;
        }
    "
}

// NOTE: This error is awful, but i'm keeping it here for completion and to make sure
// things at least error. We should fix it, but at the moment pipeline stage references
// are just generic types with no label to indicate what they are
snapshot_error! {
    pipeline_label_field_access_gives_good_error,
    "
        pipeline(0) test(clk: clock) {
            'label
            let x = {@label.thing};
        }
    "
}

snapshot_error! {
    mod_recommendations_are_correct,
    "
        pub mod submod {
            struct A {}
        }
        mod submod2 {
            use lib::submod::A;
        }
    ",
    false
}

snapshot_error! {
    mod_recommendations_are_correct2,
    "
        pub mod submod {
            mod x {struct A {}}
        }
        mod submod2 {
            use lib::submod::x::A;
        }
    ",
    false
}

snapshot_error! {
    mod_recommendations_are_correct_with_enums,
    "
        pub mod submod {
            mod x {enum A {}}
        }
        mod submod2 {
            use lib::submod::x::A;
        }
    ",
    false
}

snapshot_error! {
    pub_suggestion_on_use_statements_is_placed_correctly,
    "
        pub mod submod {
            enum A {}
            use A as b;
        }
        mod submod2 {
            use lib::submod::b;
        }
    ",
    false
}

snapshot_error! {
    pub_suggestion_on_extern_is_placed_correctly,
    "
        pub mod child {
            unsafe extern fn inner();
        }

        fn test() {
            child::inner()
        }
    ",
    false
}

snapshot_error! {
    bare_mod_recommends_correct_pub,
    {
        {
            Path::from_strs(&["test", "submod"]),
            Path::from_strs(&["test"]),
            "src/submod.spade",
            "
                struct Thing {}
            "
        },
        {
            Path::from_strs(&["test", "submod2"]),
            Path::from_strs(&["test"]),
            "src/submod2.spade",
            "
                use lib::submod::Thing;
                struct Thing2 {
                    field: Thing
                }
            "
        },
        {
            Path::from_idents(&[&Identifier::intern("test").nowhere()]),
            Path::from_idents(&[&Identifier::intern("test").nowhere()]),
            "src/main.spade",
            "
                mod submod;
                mod submod2;
            "
        },
    },
    false
}

snapshot_error! {
    pub_suggestions_are_not_printed_if_the_use_and_usee_are_in_different_base_namespaces,
    {
        {
            Path::from_strs(&["other"]),
            Path::from_strs(&["other"]),
            "src/main.spade",
            "
                struct Thing {}
            "
        },
        {
            Path::from_idents(&[&Identifier::intern("test").nowhere()]),
            Path::from_idents(&[&Identifier::intern("test").nowhere()]),
            "src/main.spade",
            "
                use other::Thing;
            "
        },
    },
    false
}

code_compiles! {
    impl_trait_types_work,
    "
        trait T {
            fn a(self) -> bool;
            fn b(self) -> bool;
        }

        impl T for uint<8> {
            fn a(self) -> bool { true }
            fn b(self) -> bool { false }
        }

        fn f(t: impl T) -> bool {
            t.a() && t.b()
        }

        fn test() {
            let _ = f(8u8);
        }
    "
}

snapshot_error! {
    impl_trait_types_typecheck_correctly,
    "
        trait T {
            fn a(self) -> bool;
            fn b(self) -> bool;
        }

        impl T for uint<8> {
            fn a(self) -> bool { true }
            fn b(self) -> bool { false }
        }

        fn f(t: impl T) -> bool {
            t.a() && t.b()
        }

        fn test() {
            let _ = f(());
        }
    "
}

code_compiles! {
    impl_trait_types_work_inside_impl_blocks,
    "
        trait T {
            fn a(self) -> bool;
            fn b(self) -> bool;
        }

        impl T for uint<8> {
            fn a(self) -> bool { true }
            fn b(self) -> bool { false }
        }

        impl bool {
            fn f(self, t: impl T) -> bool {
                t.a() && t.b()
            }
        }

        fn test() {
            let _ = true.f(8u8);
        }
    "
}

snapshot_error! {
    impl_trait_types_typecheck_correctly_inside_impl_blocks,
    "
        trait T {
            fn a(self) -> bool;
            fn b(self) -> bool;
        }

        impl T for uint<8> {
            fn a(self) -> bool { true }
            fn b(self) -> bool { false }
        }

        impl bool {
            fn f(self, t: impl T) -> bool {
                t.a() && t.b()
            }
        }

        fn test() {
            let _ = true.f(());
        }
    "
}

snapshot_error! {
    impl_trait_type_cannot_be_used_as_return_types,
    "
        trait T {}
        fn f(self) -> impl T {}
    "
}

snapshot_error! {
    impl_trait_type_cannot_be_used_as_struct_members,
    "
        trait T {}
        struct S {
            x: impl T,
        }
    "
}

snapshot_error! {
    impl_trait_type_cannot_be_used_as_enum_variant_members,
    "
        trait T {}
        enum E {
            V { x: impl T },
        }
    "
}

snapshot_error! {
    impl_trait_type_cannot_be_used_as_type_declarations,
    "
        trait T {}
        fn f() {
            let x: impl T = ();
        }
    "
}

snapshot_error! {
    impl_trait_type_cannot_be_passed_as_generic_arguments,
    "
        trait T {}
        struct X<P> {}
        impl X<impl T> {}
    "
}

code_compiles! {
    inline_attribute_compiles,
    "
        #[inline]
        fn test() {}
    "
}

code_compiles! {
    overloadable_operators_work_even_if_lhs_is_unknown,
    "
    fn test() -> bool {
        0 == 0u8
    }
    "
}

snapshot_error! {
    macros_without_rules_are_forbidden,
    r#"
    macro empty {}
    "#
}

snapshot_error! {
    user_defined_macros_are_not_supported_yet,
    r#"
    macro mac_n_cheese() {}

    fn test() {
        mac_n_cheese!();
    }
    "#
}

snapshot_error! {
    include_macro_without_tokens,
    r#"
    fn test() -> bool {
        include!()
    }
    "#
}

snapshot_error! {
    include_macro_with_many_tokens,
    r#"
    fn test() -> bool {
        include!("hello" "world", + - -)
    }
    "#
}

snapshot_error! {
    include_macro_with_non_string_token,
    r#"
    fn test() -> bool {
        include!(3)
    }
    "#
}

snapshot_error! {
    include_bytes_macro_without_tokens,
    r#"
    fn test() -> bool {
        include_bytes!()
    }
    "#
}

snapshot_error! {
    include_bytes_macro_with_many_tokens,
    r#"
    fn test() -> bool {
        include_bytes!("hello" "world", + - -)
    }
    "#
}

snapshot_error! {
    include_bytes_macro_with_non_string_token,
    r#"
    fn test() -> bool {
        include_bytes!(3)
    }
    "#
}

snapshot_error! {
    type_level_match_cannot_match_types,
    r#"
    fn test<T>() {
        gen match T {
            uint<_> => {},
            bool => {},
        }
    }
    "#
}

snapshot_error! {
    unit_parameter_cannot_be_ignored,
    r#"
    fn test(_: bool) {}
    "#
}

snapshot_error! {
    struct_declaration_field_cannot_be_ignored,
    r#"
    struct Foo {
        _: bool,
    }
    "#
}

snapshot_error! {
    enum_declaration_field_cannot_be_ignored,
    r#"
    enum Foo {
        Variant { _: bool },
    }
    "#
}

snapshot_error! {
    memory_port_cannot_be_ignored,
    r#"
    entity test(clk: clock) {
        memory {
            _ (clk): core::mem::Ro<bool, 128, 0>,
        };
    }
    "#
}

snapshot_error! {
    extern_requires_unsafe,
    r#"
    extern fn foo();
    "#
}

code_compiles! {
    intrinsic_attribute_works,
    r#"
    #[spadec_intrinsic]
    fn foo();
    "#
}

code_compiles! {
    inv_ctor_works,
    "
        struct S {
            inner: inv bool,
        }

        fn test() -> inv S {
            inv S(false)
        }
    "
}

snapshot_error! {
    inv_ctor_rejects_enum,
    "
        enum E {
            X { inner: inv bool },
        }

        fn test() -> inv E {
            inv E::X(false)
        }
    "
}

snapshot_error! {
    inv_ctor_rejects_unit,
    "
        fn example() {}

        fn test() {
            inv example(false);
        }
    "
}

snapshot_error! {
    inv_ctor_rejects_extern_unit,
    "
        unsafe extern fn example();

        fn test() {
            inv example(false);
        }
    "
}

snapshot_error! {
    registers_shadowing_emits_warning,
    "
        entity test(clk: clock) {
            let data = 0u8;
            reg(clk) data: uint<8> = data;
        }
    "
}
