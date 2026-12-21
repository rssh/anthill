//! WI-20261205-ZJNDG — a body typed again comes back as it was. The typer gives an application of a
//! function value its TUPLED FORM (kernel-language §4.4): `f(1, 2)` over `(a: Int64, b: Int64) ->
//! R` is stored as `f((_1: 1, _2: 2))`, and `t()` over `() -> R` as `t(())`. Typed a second time,
//! the stored call is spread back into its components (`spread_one_tuple_argument` spreads every
//! one tuple of a function value at a tuple type) and gathered again (`gather_args_into_tuple`):
//! the same call, as a NEW tree whose provenance wraps the old one's. So a body grew at every
//! typing, and `ANTHILL_TYPER_ORACLE=1`, which types each sealed body again and holds it to the
//! stored node, failed nearly every load of anthill-core, on the three library bodies that apply
//! a function value (`Delay.delayForce`, `List.foldLeft`, `List.foldRight`). Gather now hands the
//! tupled call it came from back when it would build that same call.
//!
//! A body is typed again wherever nothing seals it: here a program's load, and then a later call
//! into the same knowledge base, which types every body no seal holds (rustland/CLAUDE.md, "A
//! sealed load's bodies are typed once"). Both calls are made by name (`load_in_a_later_call`),
//! so every recipe gives this row the same loads.
//!
//! BACK-OUT, MEASURED (2026-12-20, `gather_args_into_tuple` building every call anew): the row
//! fails at its first identity assertion, `force`'s body a new node, past the control; and under
//! `ANTHILL_TYPER_ORACLE=1` the three library bodies are REWRITTEN again.

use std::rc::Rc;

use anthill_core::kb::load::LoadOptions;
use anthill_core::kb::typing::bodies_typed_by_this_thread;

const PROGRAM: &str = "namespace wizjndg.again
  import anthill.prelude.{Int64}
  operation force(t: () -> Int64) -> Int64 = t()
  operation app2(f: (a: Int64, b: Int64) -> Int64) -> Int64 = f(1, 2)
  operation runForce() -> Int64 = force(lambda () -> 7)
  operation runApp2() -> Int64 = app2(lambda (a, b) -> a - b)
end
";

const LATER: &str = "namespace wizjndg.later
  import anthill.prelude.{Int64}
  operation one() -> Int64 = 1
end
";

const APPLYING: [&str; 2] = ["wizjndg.again.force", "wizjndg.again.app2"];

/// A BODY THAT APPLIES A FUNCTION VALUE, TYPED AGAIN, IS THE NODE IT WAS — for no argument
/// (`t()`, the tuple of none) and for two (`f(1, 2)`). CONTROL: the later call typed the program's
/// bodies again (the count of bodies typed on this thread moves by at least the program's), or
/// this row would hold the nodes to themselves having typed nothing. And the program still runs
/// through them.
#[test]
fn a_body_applying_a_function_value_typed_again_is_the_node_it_was() {
    let mut kb = crate::common::load_stdlib_kb();
    crate::common::expect_loaded(crate::common::load_in_a_later_call(
        &mut kb,
        PROGRAM,
        LoadOptions::default(),
    ));
    let body = |kb: &anthill_core::kb::KnowledgeBase, qn: &str| {
        let op = kb.try_resolve_symbol(qn).unwrap_or_else(|| panic!("{qn}"));
        Rc::clone(
            kb.op_body_node(op)
                .unwrap_or_else(|| panic!("{qn} has a body")),
        )
    };
    let stored: Vec<_> = APPLYING.iter().map(|qn| body(&kb, qn)).collect();
    let (typed_before, _) = bodies_typed_by_this_thread();
    crate::common::expect_loaded(crate::common::load_in_a_later_call(
        &mut kb,
        LATER,
        LoadOptions::default(),
    ));
    let (typed_after, _) = bodies_typed_by_this_thread();
    assert!(
        typed_after - typed_before >= 4,
        "the later call typed {} operation bodies: the program's four were not typed again, so \
         this row compares nothing",
        typed_after - typed_before
    );
    for (qn, was) in APPLYING.iter().zip(&stored) {
        assert!(
            Rc::ptr_eq(&body(&kb, qn), was),
            "`{qn}`'s body, typed again, is a new tree"
        );
    }
    let mut interp = anthill_core::eval::Interpreter::new(kb);
    anthill_core::eval::builtins::register_standard_builtins(&mut interp);
    for (entry, expected) in [("wizjndg.again.runForce", 7), ("wizjndg.again.runApp2", -1)] {
        let ran = interp
            .call(entry, &anthill_core::eval::HostValue::all(&[]))
            .map(|h| h.value);
        assert!(
            matches!(ran, Ok(anthill_core::eval::Value::Int(v)) if v == expected),
            "`{entry}`: {ran:?}"
        );
    }
}
