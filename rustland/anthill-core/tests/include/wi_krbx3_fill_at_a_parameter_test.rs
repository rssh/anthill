//! WI-20261221-KRBX3 (proposal 077.1 §4, proposal 060 §7) — A `fill` GOAL AT A TYPE PARAMETER. For
//! each of its type parameters `E` a rule has the requirement `SortDomainFill[E]`, which the program
//! does not write, and each goal that calls the rule passes that of the type it fixes. So a rule may
//! write `SortDomainFill[E].fill(?x)`, and the goal at a type built of `E`. A `check` at such a type
//! is read so too, and its rule writes the requirement `SortDomain[E]`.
//!
//! BACKED OUT, each part of `block_members::lower_parameter_domain_goal` alone: the programs that
//! answer are then refused at load, "a sort's type bracket on `anthill.reflect.SortDomainFill.fill` in
//! a rule body is not read".
//!
//! * for a `fill`: `a_fill_at_the_sorts_parameter`, `a_fill_at_the_rules_parameter` and
//!   `a_fill_at_a_type_built_of_a_parameter` fail;
//! * for a type built of a parameter: `a_fill_at_a_type_built_of_a_parameter` and
//!   `a_check_at_a_type_built_of_a_parameter` fail.
//!
//! `the_requirement_may_be_written` passes either way, by design: it is the control.

use crate::common::{load_errors_of, load_kb_with, shown_rows};

fn program(rules: &str) -> String {
    format!(
        "namespace krbx3p\n  import anthill.prelude.{{Bool, Int64, List, Option}}\n  \
         import anthill.prelude.Option.{{some}}\n  \
         import anthill.reflect.{{SortDomain, SortDomainFill}}\n  \
         sort Colour\n    entity red\n    entity green\n  end\n  \
         sort Two[A, B]\n    entity two(a: A, b: B)\n  end\n{rules}\nend\n"
    )
}

/// The query `q(?x)` over `rules` gives the unconditional answers `answers`, in their order.
#[track_caller]
fn answers(rules: &str, answers: &[&str]) {
    let mut kb = load_kb_with(&program(rules));
    let expected: Vec<(String, bool)> = answers.iter().map(|a| (a.to_string(), true)).collect();
    assert_eq!(shown_rows(&mut kb, "krbx3p.q"), expected, "{rules}");
}

/// The parameter of the rule's sort: in no head column too, for the goal's bracket fixes it.
#[test]
fn a_fill_at_the_sorts_parameter() {
    answers(
        "  sort S[T]\n    rule one(?l: List[T]) :- SortDomainFill[T].fill(?b), ?l <=> [?b]\n  end\n  \
         rule q(?l: List[Colour]) :- S[Colour].one(?l)",
        &["[red]", "[green]"],
    );
    answers(
        "  sort S[T]\n    rule isOne(?n: Int64) :- SortDomainFill[T].fill(?b), ?n <=> 1\n  end\n  \
         rule q(?n: Int64) :- S[Colour].isOne(?n)",
        &["1"],
    );
}

/// The rule's own parameter, and two goals at one parameter. `outer` passes on what it was passed.
#[test]
fn a_fill_at_the_rules_parameter() {
    let two = "  rule after[A](?a: A, ?l: List[A]) :- SortDomainFill[A].fill(?b), SortDomainFill[A].fill(?c), \
               ?l <=> [?a, ?b, ?c]\n  rule outer[B](?b: B, ?l: List[B]) :- after[B](?b, ?l)\n";
    let lists = ["[true, true, true]", "[true, true, false]", "[true, false, true]", "[true, false, false]"];
    answers(&format!("{two}  rule q(?l: List[Bool]) :- after(true, ?l)"), &lists);
    answers(&format!("{two}  rule q(?l: List[Bool]) :- outer(true, ?l)"), &lists);
}

/// The control: the requirement written, which reads the goal too.
#[test]
fn the_requirement_may_be_written() {
    answers(
        "  rule one[A](?l: List[A]) :- SortDomainFill[A], SortDomainFill[A].fill(?b), ?l <=> [?b]\n  \
         rule q(?l: List[Colour]) :- one[Colour](?l)",
        &["[red]", "[green]"],
    );
}

/// The translated example of proposal 060 §7, `dup`, and a `fill` at a type built of a parameter.
#[test]
fn a_fill_at_a_type_built_of_a_parameter() {
    answers(
        "  rule dup[E](?l: List[E]) :- ?l <=> [?x, ?x], SortDomainFill[E].fill(?x)\n  \
         rule dupTwos[F](?l: List[Two[F, Bool]]) :- dup[Two[F, Bool]](?l)\n  \
         rule q(?l: List[Two[Colour, Bool]]) :- dupTwos[Colour](?l)",
        &[
            "[two(a: red, b: true), two(a: red, b: true)]",
            "[two(a: red, b: false), two(a: red, b: false)]",
            "[two(a: green, b: true), two(a: green, b: true)]",
            "[two(a: green, b: false), two(a: green, b: false)]",
        ],
    );
    answers(
        "  rule pair[F](?t: Two[F, Bool]) :- SortDomainFill[Two[F, Bool]].fill(?u), ?t <=> ?u\n  \
         rule q(?t: Two[Colour, Bool]) :- pair[Colour](?t)",
        &["two(a: red, b: true)", "two(a: red, b: false)", "two(a: green, b: true)", "two(a: green, b: false)"],
    );
}

/// A `check` at a type built of a parameter tests the value there, and its rule writes `SortDomain`.
#[test]
fn a_check_at_a_type_built_of_a_parameter() {
    let rules = |requirement: &str| {
        format!(
            "  fact held(1, some(red))\n  fact held(2, some(true))\n  \
             rule fits[A](?a: A, ?o) :- {requirement}SortDomain[Option[A]].check(?o, [], ?)\n  \
             rule q(?n) :- held(?n, ?o), fits(red, ?o)"
        )
    };
    answers(&rules("SortDomain[A], "), &["1"]);
    let errors = load_errors_of(&program(&rules("")));
    assert!(
        errors.len() == 1 && errors[0].contains("expected the requirement `SortDomain[A]`"),
        "{errors:#?}"
    );
}
