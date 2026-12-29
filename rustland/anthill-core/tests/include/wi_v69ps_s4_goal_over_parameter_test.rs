//! WI-20261127-V69PS, proposal 077 stage S4, step 5, part 1 — A `SortDomain` GOAL AT A TYPE THAT
//! HOLDS A TYPE PARAMETER (decided with the user 2026-12-24, question 9 of
//! `docs/design/077-s4-plan.md`: "A `SortDomain` goal may be written at any type whose type
//! variables are all known" — a type variable is KNOWN in a clause when the clause can request
//! its `SortDomain`).
//!
//! ```anthill
//! sort WOuter[E]
//!   entity wouter(inner: MPair[E])
//!   provides SortDomainFill[WOuter[E]] :- SortDomainFill[E] where
//!     rule fill(wouter(?i)) :- SortDomainFill[MPair[E]].fill(?i)
//!   end
//! end
//! ```
//!
//! In the `where` block of a provision, `E` is known by the provision's condition
//! `SortDomain[E]`. The goal `SortDomainFill[MPair[E]].fill(?i)` gives `?i` the values of `MPair[E]`:
//! the provider of `MPair[E]` is put together in the clause from the provider the condition gives
//! for `E` (`typing::block_members`, `Lowered::Over` and `provider_over_conditions`). It is the
//! part that the compiler makes for a sort that writes no domain (`MOuter` here), so the two sorts
//! answer alike. A `check` goal is read the same way, written or derived from `fill`.
//!
//! BEFORE THE STEP the load refused the goal (MEASURED 2026-12-24 on the build of that day,
//! `docs/measurements/077-s4/step5-problem-written.anthill`): "a sort's type bracket on
//! `anthill.reflect.SortDomainFill.fill` in a rule body is not read". The typer read a `fill` or a
//! `check` goal at the parameter itself and at a type with no variable, and at no other type.
//!
//! WHAT STAYS REFUSED, each naming what is missing: a `check` goal where the provision states no
//! condition at a parameter the type holds (a `fill` goal's condition is added, proposal 077.1 §7:
//! `wi_c0gk0_every_type_has_a_fill_test`); a type that holds a variable that is no type
//! parameter (`List[?t]`; the user's answer of 2026-12-10 stands); and — NOT BUILT, and no rule of
//! the language — the same goal in a rule outside a `where` block
//! ([`outside_a_where_block_the_goal_is_refused_by_name`]).
//!
//! FOUND ON THE WAY, and repaired here: a `fill` rule of a block whose head writes a type with the
//! parameter (`rule fill(?x: Typed[E]) :- …`) lost its derived `check`, with the goal at the bare
//! parameter too ([`a_fill_rule_with_a_typed_head_keeps_its_derived_check`]).
//!
//! BACK-OUTS, measured 2026-12-24, each a temporary mutation of one file in one build, over this
//! file's twelve rows, which all pass with no mutation. Each row names the axes that fail it; a
//! row passes under every axis it does not name.
//!
//! | axis | the mutation | rows it fails |
//! |---|---|---|
//! | [O] | `typing/block_members.rs` `lowered_goal`: the goal at a type that holds a parameter is not read | the eight rows that load [`PROGRAM`]: its load is refused |
//! | [G] | `typing/block_members.rs` `provider_over_conditions`: a part with no variable has no provider built | the same eight: `Swap`'s `Two[E, Colour]` is refused |
//! | [K] | `typing/block_members.rs` `provider_over_conditions`: every variable is given the provision's FIRST `SortDomain` condition | three: `each_parameter_reads_its_own_condition`, and two refusals, whose goal is then read |
//! | [S] | `typing/block_members.rs` `lower_node`: the condition's slot is counted from the provider's first part, not after the sort's own requirements | `a_condition_behind_the_sorts_own_requirement_is_read_at_its_slot` |
//! | [C] | `fill_derive.rs` `copy_clause`: a slot that holds a type parameter's variable gets a fresh one in the copy | the eight rows that load [`PROGRAM`]: `Typed`'s and `TypedBare`'s derived `check` is refused |
//! | [H] | `typing/rule_goal_routes.rs` `sort_domain_bracket_variables`: answers `None`, so the refusal names no variable | the four rows of a refusal |

use crate::common::{
    assert_refused_naming, first_pattern_unary, load_errors_of, load_kb_with, show_value, shown_pattern_rows,
};
use anthill_core::kb::KnowledgeBase;

const PROGRAM: &str = r#"
namespace s5g
  import anthill.prelude.{Bool, Int64, List, Option, PartialEq}
  import anthill.prelude.Option.{some, none}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
  end

  sort MPair[E]
    entity mpair(first: E, second: Colour)
  end

  sort Two[A, B]
    entity two(a: A, b: B)
  end

  sort WPair[E]
    entity wpair(first: E, second: Colour)
    provides SortDomainFill[WPair[E]] :- SortDomainFill[E] where
      rule fill(wpair(?x, ?y)) :- SortDomainFill[E].fill(?x), SortDomainFill[Colour].fill(?y)
    end
  end

  sort MOuter[E]
    entity mouter(inner: MPair[E])
  end

  sort WOuter[E]
    entity wouter(inner: MPair[E])
    provides SortDomainFill[WOuter[E]] :- SortDomainFill[E] where
      rule fill(wouter(?i)) :- SortDomainFill[MPair[E]].fill(?i)
    end
  end

  sort Deep[E]
    entity deep(items: List[MPair[E]], maybe: Option[E], inner: WPair[E])
    provides SortDomainFill[Deep[E]] :- SortDomainFill[E] where
      rule fill(deep(?l, ?o, ?w)) :-
        SortDomainFill[Option[E]].fill(?o), SortDomainFill[WPair[E]].fill(?w), SortDomainFill[List[MPair[E]]].fill(?l)
    end
  end

  sort Swap[E, F]
    entity swap(x: Two[F, E], y: Two[E, Colour])
    provides SortDomainFill[Swap[E, F]] :- SortDomainFill[F], SortDomainFill[E] where
      rule fill(swap(?x, ?y)) :- SortDomainFill[Two[F, E]].fill(?x), SortDomainFill[Two[E, Colour]].fill(?y)
    end
  end

  sort Behind[E]
    requires PartialEq[E]
    entity behind(inner: MPair[E])
    provides SortDomainFill[Behind[E]] :- SortDomainFill[E] where
      rule fill(behind(?i)) :- SortDomainFill[MPair[E]].fill(?i)
    end
  end

  sort MChain[E]
    entity mstop
    entity mlink(head: E, rest: MChain[E])
  end

  sort WChain[E]
    entity stop
    entity link(head: E, rest: WChain[E])
    provides SortDomainFill[WChain[E]] :- SortDomainFill[E] where
      rule fill(stop) :- true
      rule fill(link(?h, ?r)) :- SortDomainFill[WChain[E]].fill(?r), SortDomainFill[E].fill(?h)
    end
  end

  sort Narrow[E]
    entity narrow(inner: MPair[E])
    provides SortDomainFill[Narrow[E]] :- SortDomainFill[E] where
      rule fill(narrow(?i)) :- SortDomainFill[MPair[E]].fill(?i)
      end
    provides SortDomain[Narrow[E]] :- SortDomain[E] where
      rule check(narrow(?i)) :- SortDomain[MPair[E]].check(?i), ?i <=> mpair(?f, red)
    end
  end

  sort Typed[E]
    entity typed(inner: MPair[E])
    provides SortDomainFill[Typed[E]] :- SortDomainFill[E] where
      rule fill(?x: Typed[E]) :- ?x <=> typed(?i), SortDomainFill[MPair[E]].fill(?i)
    end
  end

  sort TypedBare[E]
    entity typedBare(inner: E)
    provides SortDomainFill[TypedBare[E]] :- SortDomainFill[E] where
      rule fill(?x: TypedBare[E]) :- ?x <=> typedBare(?i), SortDomainFill[E].fill(?i)
    end
  end

  rule anyMO(?p: MOuter[Bool]) :- true
  rule anyWO(?p: WOuter[Bool]) :- true
  rule anyWOc(?p: WOuter[Colour]) :- true
  rule anyDeep(?p: Deep[Bool]) :- true
  rule anySwap(?p: Swap[Bool, Colour]) :- true
  rule anyBehind(?p: Behind[Bool]) :- true
  rule anyMC(?p: MChain[Bool]) :- true
  rule anyWC(?p: WChain[Bool]) :- true
  rule anyNarrow(?p: Narrow[Bool]) :- true
  rule anyTyped(?p: Typed[Bool]) :- true
  rule anyTypedBare(?p: TypedBare[Bool]) :- true

  fact cand(1, wouter(mpair(true, red)))
  fact cand(2, wouter(mpair(red, red)))
  fact cand(3, mouter(mpair(true, red)))
  fact cand(4, narrow(mpair(true, red)))
  fact cand(5, narrow(mpair(true, green)))
  fact cand(6, narrow(mpair(red, red)))
  fact cand(7, typed(mpair(false, green)))
  fact cand(8, typed(mpair(green, green)))
  fact cand(9, typedBare(true))
  fact cand(10, typedBare(red))
  fact cand(11, deep([mpair(true, red)], none, wpair(false, green)))
  fact cand(12, deep([mpair(red, red)], none, wpair(red, green)))
  fact cand(13, deep([], some(red), wpair(red, green)))
  fact cand(14, deep([], none, wpair(green, green)))
  fact cand(15, deep([], some(true), wpair(true, red)))

  rule isWO(?n) :- cand(?n, ?v), SortDomain[WOuter[Bool]].check(?v)
  rule isNarrow(?n) :- cand(?n, ?v), SortDomain[Narrow[Bool]].check(?v)
  rule isTyped(?n) :- cand(?n, ?v), SortDomain[Typed[Bool]].check(?v)
  rule isTypedBare(?n) :- cand(?n, ?v), SortDomain[TypedBare[Bool]].check(?v)
  rule isDeep(?n) :- cand(?n, ?v), SortDomain[Deep[Bool]].check(?v)
end
"#;

/// Every answer of the goal `pattern`, shown, each definite. Used by `wi_v69ps_s4_one_table_test`
/// too.
pub(super) fn all(kb: &mut KnowledgeBase, pattern: &str) -> Vec<String> {
    shown_pattern_rows(kb, pattern)
        .into_iter()
        .map(|(shown, definite)| {
            assert!(definite, "{pattern}: `{shown}` is a definite answer");
            shown
        })
        .collect()
}

/// The first `k` answers of the goal `pattern`, shown, each definite: for a type with no last
/// value. Used by `wi_v69ps_s4_one_table_test` too.
pub(super) fn first(kb: &mut KnowledgeBase, pattern: &str, k: usize) -> Vec<String> {
    first_pattern_unary(kb, pattern, k)
        .iter()
        .map(|(v, definite)| {
            let shown = show_value(kb, v);
            assert!(*definite, "{pattern}: `{shown}` is a definite answer");
            shown
        })
        .collect()
}

/// THE GOAL GIVES THE VALUES OF THE TYPE IN ITS BRACKET. `WOuter[Bool]` has the four pairs of a
/// boolean and a colour, in the order in which `MOuter[Bool]`, which writes no domain, has them;
/// and at `WOuter[Colour]` the pairs are of two colours, so the provider is the one the condition
/// gives at the call, and no fixed one. FAILS under [O], [G] and [C] (the load is refused).
#[test]
fn a_fill_goal_at_a_type_that_holds_the_parameter_gives_its_values() {
    let mut kb = load_kb_with(PROGRAM);
    let written = all(&mut kb, "s5g.anyWO(?p)");
    assert_eq!(
        written,
        [
            "wouter(inner: mpair(first: true, second: red))",
            "wouter(inner: mpair(first: true, second: green))",
            "wouter(inner: mpair(first: false, second: red))",
            "wouter(inner: mpair(first: false, second: green))",
        ]
    );
    let made: Vec<String> = all(&mut kb, "s5g.anyMO(?p)")
        .iter()
        .map(|shown| shown.replace("mouter", "wouter"))
        .collect();
    assert_eq!(written, made, "the written part answers as the part the compiler makes");
    assert_eq!(
        all(&mut kb, "s5g.anyWOc(?p)"),
        [
            "wouter(inner: mpair(first: red, second: red))",
            "wouter(inner: mpair(first: red, second: green))",
            "wouter(inner: mpair(first: green, second: red))",
            "wouter(inner: mpair(first: green, second: green))",
        ]
    );
}

/// THE `check` DERIVED FROM THAT `fill` TESTS A VALUE AT THE SAME TYPE: of the three candidates,
/// `wouter(mpair(true, red))` is a `WOuter[Bool]`; `wouter(mpair(red, red))` is not, its pair
/// being of two colours; and a value of another sort is not. FAILS under [O], [G] and [C].
#[test]
fn the_derived_check_tests_a_value_at_the_same_type() {
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(all(&mut kb, "s5g.isWO(?n)"), ["1"]);
}

/// A DEEPER TYPE IS PUT TOGETHER PART BY PART: a list of pairs over the parameter, an option of
/// it, and a sort that writes its own domain over it. The first six values of `Deep[Bool]`, and
/// the two candidates its `check` holds of: a pair of two colours in the list, a colour in the
/// option and a colour in the written pair are each refused. FAILS under [O], [G] and [C].
#[test]
fn a_deeper_type_is_put_together_part_by_part() {
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(
        first(&mut kb, "s5g.anyDeep(?p)", 6),
        [
            "deep(items: nil, maybe: none, inner: wpair(first: true, second: red))",
            "deep(items: nil, maybe: none, inner: wpair(first: true, second: green))",
            "deep(items: nil, maybe: none, inner: wpair(first: false, second: red))",
            "deep(items: nil, maybe: none, inner: wpair(first: false, second: green))",
            "deep(items: nil, maybe: some(value: true), inner: wpair(first: true, second: red))",
            "deep(items: nil, maybe: some(value: true), inner: wpair(first: true, second: green))",
        ]
    );
    assert_eq!(all(&mut kb, "s5g.isDeep(?n)"), ["11", "15"]);
}

/// EACH PARAMETER READS ITS OWN CONDITION, whatever the order the provision writes them in:
/// `Swap[E, F]` writes `:- SortDomain[F], SortDomain[E]`, and at `Swap[Bool, Colour]` its field
/// `x: Two[F, E]` holds a colour and then a boolean, and `y: Two[E, Colour]` a boolean and then a
/// colour — the last part of which has no variable, and is built at load. Sixteen values. FAILS
/// under [K] — the first value is `swap(x: two(a: red, b: red), y: two(a: red, b: red))`, a colour
/// where `E` is `Bool` — and under [O], [G] and [C].
#[test]
fn each_parameter_reads_its_own_condition() {
    let mut kb = load_kb_with(PROGRAM);
    let values = all(&mut kb, "s5g.anySwap(?p)");
    assert_eq!(values.len(), 16);
    assert_eq!(values[0], "swap(x: two(a: red, b: true), y: two(a: true, b: red))");
    assert_eq!(values[15], "swap(x: two(a: green, b: false), y: two(a: false, b: green))");
}

/// A CONDITION BEHIND THE SORT'S OWN REQUIREMENT IS READ AT ITS SLOT: `Behind[E]` requires
/// `PartialEq[E]`, which stands in its provider in front of the provision's conditions. FAILS
/// under [S] — the goal reads the slot in front of the condition's, and the first answer is a
/// value of no `Behind[Bool]`, with a part left open: `behind(inner: mpair(first: behind(inner:
/// mpair(first: ?_, second: red)), second: red))` — and under [O], [G] and [C].
#[test]
fn a_condition_behind_the_sorts_own_requirement_is_read_at_its_slot() {
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(
        all(&mut kb, "s5g.anyBehind(?p)"),
        [
            "behind(inner: mpair(first: true, second: red))",
            "behind(inner: mpair(first: true, second: green))",
            "behind(inner: mpair(first: false, second: red))",
            "behind(inner: mpair(first: false, second: green))",
        ]
    );
}

/// THE SORT'S OWN TYPE MAY STAND IN THE BRACKET: `WChain` writes its recursion as
/// `SortDomainFill[WChain[E]].fill(?r)`. Its first twelve values are those of `MChain`, which writes
/// no domain, in the same order. FAILS under [O], [G] and [C].
#[test]
fn the_sorts_own_type_in_the_bracket_recurs() {
    let mut kb = load_kb_with(PROGRAM);
    let written = first(&mut kb, "s5g.anyWC(?p)", 12);
    assert_eq!(written[0], "stop");
    assert_eq!(written[3], "link(head: true, rest: link(head: true, rest: stop))");
    let made: Vec<String> = first(&mut kb, "s5g.anyMC(?p)", 12)
        .iter()
        .map(|shown| shown.replace("mstop", "stop").replace("mlink", "link"))
        .collect();
    assert_eq!(written, made);
}

/// A `check` THAT THE BLOCK WRITES IS READ AT SUCH A TYPE TOO. `Narrow` writes one that holds of
/// a pair whose second part is `red` alone, so of the three candidates it holds of
/// `narrow(mpair(true, red))` only: `narrow(mpair(true, green))`, which a `check` derived from
/// `fill` would hold of, is refused by the written one, and `narrow(mpair(red, red))` by the goal
/// at `MPair[E]`. FAILS under [O], [G] and [C].
#[test]
fn a_written_check_at_such_a_type_is_read() {
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(all(&mut kb, "s5g.isNarrow(?n)"), ["4"]);
    assert_eq!(all(&mut kb, "s5g.anyNarrow(?p)").len(), 4);
}

/// A `fill` RULE WITH A TYPED HEAD KEEPS ITS DERIVED `check`. The head `?x: Typed[E]` puts the
/// parameter in the clause's frame, and a bracket in the body names that slot. The copy that
/// makes the `check` gave the slot a fresh variable, so the copy's goal named no parameter and
/// was refused at load — MEASURED 2026-12-24 on the build of that day, for `TypedBare`, whose goal
/// is at the bare parameter: "a sort's type bracket on `…SortDomain.check` in a rule body is not
/// read". FAILS under [C] (the load is refused), and under [O] and [G].
#[test]
fn a_fill_rule_with_a_typed_head_keeps_its_derived_check() {
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(all(&mut kb, "s5g.anyTypedBare(?p)"), ["typedBare(inner: true)", "typedBare(inner: false)"]);
    assert_eq!(all(&mut kb, "s5g.isTypedBare(?n)"), ["9"]);
    assert_eq!(all(&mut kb, "s5g.anyTyped(?p)").len(), 4);
    assert_eq!(all(&mut kb, "s5g.isTyped(?n)"), ["7"]);
}

const SORTS: &str = r#"
  import anthill.prelude.{Bool, List}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
  end

  sort MPair[E]
    entity mpair(first: E, second: Colour)
  end

  sort Two[A, B]
    entity two(a: A, b: B)
  end
"#;

/// WITHOUT THE CONDITION A `check` GOAL IS REFUSED, and the refusal names the parameter and the line
/// to write: the clause cannot request the `SortDomain` of `E`. The `fill` beside it needs none
/// written (proposal 077.1 §7), so there is one refusal. FAILS under [H] (the refusal says
/// to write a typed rule at `Colour`).
#[test]
fn without_the_condition_the_goal_is_refused_naming_it() {
    let errs = load_errors_of(&format!(
        "namespace s5r1\n{SORTS}
  sort WOuter[E]
    entity wouter(inner: MPair[E])
    provides SortDomainFill[WOuter[E]] where
      rule fill(wouter(?i)) :- SortDomainFill[MPair[E]].fill(?i)
    end
    provides SortDomain[WOuter[E]] where
      rule check(wouter(?i)) :- SortDomain[MPair[E]].check(?i)
    end
  end
end
"
    ));
    assert_refused_naming(
        &errs,
        &[
            "the bracket's type holds the type parameter `E`",
            "write `:- SortDomain[T = E]` on the provision",
        ],
        "a goal at `MPair[E]` with no condition at `E`",
    );
    assert_eq!(errs.len(), 1, "one refusal, the `check` rule's: {errs:?}");
}

/// A CONDITION AT ONE OF TWO PARAMETERS IS NOT ENOUGH: the type `Two[E, F]` holds both, and the
/// refusal names both. FAILS under [H], and under [K]: `F` is given the condition at `E`, and the
/// file loads.
#[test]
fn a_parameter_with_no_condition_among_two_is_refused() {
    let errs = load_errors_of(&format!(
        "namespace s5r2\n{SORTS}
  sort W2[E, F]
    entity w2(inner: Two[E, F])
    provides SortDomainFill[W2[E, F]] where
      rule fill(w2(?i)) :- SortDomainFill[Two[E, F]].fill(?i)
    end
    provides SortDomain[W2[E, F]] :- SortDomain[E] where
      rule check(w2(?i)) :- SortDomain[Two[E, F]].check(?i)
    end
  end
end
"
    ));
    assert_refused_naming(
        &errs,
        &[
            "the bracket's type holds the type parameters `E`, `F`",
            "write `:- SortDomain[T = E], SortDomain[T = F]` on the provision",
        ],
        "a goal at `Two[E, F]` with a condition at `E` alone",
    );
}

/// A VARIABLE THAT IS NO TYPE PARAMETER IS REFUSED (the user, 2026-12-10, of
/// `List[T = ?t]`): no `SortDomain` can be requested for `?t`, in a block's rule and in a rule of
/// a namespace alike. FAILS under [H], and under [K]: in the block `?t` is given the condition at
/// `E`, and the file loads.
#[test]
fn a_variable_that_is_no_type_parameter_is_refused() {
    let in_a_block = load_errors_of(&format!(
        "namespace s5r3\n{SORTS}
  sort W3[E]
    entity w3(inner: List[E])
    provides SortDomainFill[W3[E]] :- SortDomainFill[E] where
      rule fill(w3(?i)) :- SortDomainFill[List[?t]].fill(?i)
    end
  end
end
"
    ));
    assert_refused_naming(
        &in_a_block,
        &["the bracket's type holds `?t`, which is no type parameter"],
        "a goal at `List[?t]` in a block",
    );
    let in_a_namespace = load_errors_of(&format!(
        "namespace s5r4\n{SORTS}
  rule sameElems(?a, ?b) :- SortDomain[List[?t]].check(?a), SortDomain[List[?t]].check(?b)
end
"
    ));
    assert_refused_naming(
        &in_a_namespace,
        &["the bracket's type holds `?t`, which is no type parameter"],
        "a goal at `List[?t]` in a rule of a namespace",
    );
}

/// NOT BUILT — OUTSIDE A `where` BLOCK THE GOAL IS REFUSED, BY NAME. The rule agreed on
/// 2026-12-24 is of every clause that has the `SortDomain` of the variables its bracket holds, and
/// this step builds it for the `where` block of a provision, which is what the part that the
/// compiler makes for a sort needs. In a rule of the sort itself the goal is refused as before
/// the step, and the refusal now says where such a goal is read. No rule of the language asks for
/// this refusal; the row holds the build to saying it, and fails when the case is built. FAILS
/// under [H].
#[test]
fn outside_a_where_block_the_goal_is_refused_by_name() {
    let errs = load_errors_of(&format!(
        "namespace s5r5\n{SORTS}
  sort W4[E]
    entity w4(inner: MPair[E])
    rule chk(?x) :- SortDomain[MPair[E]].check(?x)
    rule fil(?x) :- SortDomainFill[MPair[E]].fill(?x)
  end
end
"
    ));
    assert_eq!(errs.len(), 2, "the `check` goal and the `fill` goal: {errs:?}");
    for (goal, write) in [
        (".check` in a rule body", "`provides SortDomain[T = …] :- SortDomain[T = E] where …`"),
        (".fill` in a rule body", "`provides SortDomainFill[T = …] :- SortDomainFill[T = E] where …`"),
    ] {
        let err = errs.iter().find(|e| e.contains(goal)).unwrap_or_else(|| panic!("no refusal of `{goal}`: {errs:#?}"));
        assert_refused_naming(
            std::slice::from_ref(err),
            &[
                "the bracket's type holds the type parameter `E`",
                "such a goal is read in a provision's `where` block",
                write,
            ],
            "a goal at `MPair[E]` in a rule of the sort",
        );
    }
}
