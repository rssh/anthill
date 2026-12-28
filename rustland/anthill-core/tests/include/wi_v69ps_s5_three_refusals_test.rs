//! WI-20261127-V69PS, proposal 077 — THREE PROGRAMS THAT LOADED WITH NO MESSAGE AND GAVE A WRONG
//! ANSWER, OR NO VALUE, ARE REFUSED AT LOAD (decided with the user 2026-12-26: "Shall I make cases
//! 1, 2 and 3 refusals at load inside this ticket, before it is delivered?", "yes";
//! `docs/design/077-s4-plan.md`, section 17). Each refusal says what is not built. Nothing that
//! answered right before is made to answer differently; two forms that answered right are refused
//! with the third (below).
//!
//! 1. TWO SPECS WHOSE NAMES END THE SAME, EACH WITH A `where` BLOCK IN ONE SORT. A block's rules
//!    are kept under the last name of its spec as written (`pick#Pick`), so the rules of the two
//!    blocks were one relation's. BEFORE (MEASURED 2026-12-26 on c9d6c59c0 with the repair of the
//!    plan's 16.4): [`TWO_PICKS`] loaded, and a goal through either spec gave `red` and `green`;
//!    [`LIBRARY_AND_OWN`] loaded, and `Box`'s domain had both boxes, as the program's own spec at
//!    `Box` had. The refusal: `Loader::admit_block_rule`, by the carrier and the last name.
//!
//! 2. A `SortDomain` THAT A SORT WRITES AND THE LOAD DOES NOT READ. A sort that is given no
//!    domain before the pass over the domains reads what it wrote kept its typed columns' test
//!    alone, and what it wrote was read by nothing. BEFORE: [`holder`] with [`HOLDER_BLOCK`] or
//!    [`HOLDER_LINE`] loaded, and a typed column at `Holder` gave one answer with no value, as it
//!    does where the sort writes no domain; [`HANDLE_BLOCK`] loaded too. The refusal:
//!    `load::refuse_written_domains_not_read`. Two kinds of sort reach it: one with a field whose
//!    type holds a value, and one with no constructors that has no domain (values of its own, a
//!    spec, a type constructor).
//!
//! 3. A REQUIREMENT OF `SortDomain` WRITTEN WITH A NAME, IN A SORT THAT WRITES ITS OWN DOMAIN. A
//!    rule of the written domain that reads the `SortDomain` of the requirement's type was handed
//!    the slot of the name, which a type that does not write the name leaves unfilled. BEFORE:
//!    [`lbox`] with `requires D: SortDomain[E]` and [`CALLS_THE_TYPED_RULE`] loaded, and the column
//!    `anyLB(?x: LBox[Colour])` gave one answer with no value in the field, `lbox(v: ?_)`; the
//!    same with the unnamed requirement beside the named one, and with the condition written on
//!    the provision. The refusal: `load::derive_sort_domains`, where the sort's written domain is
//!    found. IT IS ASKED OF THE DECLARATION, not of what the block's rules read, so two forms
//!    that answered right before are refused too: the block whose rule reads no domain
//!    (`rule fill(tag) :- true`), and the block that writes the condition and the goal
//!    `SortDomainFill[E].fill(?v)`. The message says what to write: the requirement with no name,
//!    which answers ([`the_requirement_with_no_name_gives_both_values`]).
//!
//! BACK-OUTS, MEASURED 2026-12-26 (`docs/measurements/077-s4/open-cases/backouts.py`, and what it
//! printed, `backouts.txt`). Each axis is one mutation of `kb/load.rs`, applied, measured and
//! taken out by the script, over the 636 tests of this ticket and of the domains (those named
//! `wi_v69ps_`, `wi743`, `wi_5tk6b`, `wi_dapcn_s35d`, `wi_yr3n7`, `wi_yfd7f`, `wi_rah0z`,
//! `wi_shed7`, `wi_09e6m`, `wi_80zv8`, `wi_hwd8a`, `wi_4zrtg`, `wi_szkv7`). With no mutation all
//! 636 pass. Under each axis the tests named here fail, and no other test does:
//!
//! | axis | the mutation | tests that fail |
//! |---|---|---|
//! | [N] | no block is refused for the last name of its spec | 2: the two of case 1 |
//! | [R] | no written domain is refused as not read | 3: the three of case 2 |
//! | [K] | a sort with no constructors that has no domain counts as read | 1: [`a_block_in_a_sort_with_no_constructors_and_values_of_its_own_is_refused`] |
//! | [Q] | no named requirement is refused | 3: the three of case 3 |
//! | [H] | case 2 is asked of a sort that has a domain too | 2, neither of this file: `wi_4zrtg_sealed_library_test::an_unsealed_kb_may_be_presented_its_files_again` and `wi_v69ps_s4_step6_no_table_test::a_later_clause_that_moves_the_layout_is_refused` |
//!
//! [H] is the other direction: it measures that the refusal of case 2 does not reach a sort that
//! has a domain — files presented to an unsealed KB again, and a later load's clause for a sort
//! of an earlier load —, which those two tests hold.
//!
//! PASS UNDER EVERY AXIS, BY DESIGN — each a program beside a refused one that the refusal must
//! not reach: [`two_blocks_of_specs_with_two_last_names_answer_apart`],
//! [`a_sort_with_such_a_field_that_writes_no_domain_loads_as_before`],
//! [`a_sort_with_values_of_its_own_that_writes_no_domain_loads_as_before`],
//! [`the_requirement_with_no_name_gives_both_values`] and
//! [`a_named_requirement_with_no_written_domain_answers_as_before`].

use super::wi_v69ps_s4_goal_over_parameter_test::all;
use crate::common::{load_errors_of, load_kb_with, shown_pattern_rows};

/// The one error of a refused load.
fn the_refusal(source: &str) -> String {
    let errors = load_errors_of(source);
    assert_eq!(errors.len(), 1, "one refusal, and nothing after it: {errors:#?}");
    errors.into_iter().next().expect("one error")
}

// ── 1. two specs whose names end the same ────────────────────────────────────────────────────

/// `left.Pick` and `right.Pick`, each with a `where` block in `Colour`.
const TWO_PICKS: &str = "namespace s5n.left
  sort Pick
    sort T = ?
    rule pick(?x)
  end
end

namespace s5n.right
  sort Pick
    sort T = ?
    rule pick(?x)
  end
end

namespace s5n
  sort Colour
    entity red
    entity green
    provides s5n.left.Pick[Colour] where
      rule pick(red) :- true
    end
    provides s5n.right.Pick[Colour] where
      rule pick(green) :- true
    end
  end

  rule viaLeft(?x) :- s5n.left.Pick[Colour].pick(?x)
  rule viaRight(?x) :- s5n.right.Pick[Colour].pick(?x)
end
";

/// The library's `SortDomain` and the program's own spec of that name, each with a `where` block
/// in `Box`.
const LIBRARY_AND_OWN: &str = "namespace s5o
  sort Colour
    entity red
    entity green
  end

  sort SortDomainFill
    sort T = ?
    rule fill(?x)
  end

  sort Box
    entity box(v: Colour)
    provides anthill.reflect.SortDomainFill[Box] where
      rule fill(box(red)) :- true
    end
    provides SortDomainFill[Box] where
      rule fill(box(green)) :- true
    end
  end

  rule anyBox(?b: Box) :- true
end
";

/// TWO BLOCKS OF TWO SPECS THAT END IN ONE NAME: the second is refused, and both specs are named.
/// FAILS under [N]: the program loads.
#[test]
fn two_blocks_of_specs_that_end_in_one_name_are_refused() {
    let refusal = the_refusal(TWO_PICKS);
    assert!(
        refusal.contains("`s5n.Colour` has a `where` block of `s5n.left.Pick` already, and `s5n.right.Pick` ends in the same name")
            && refusal.contains("are not built yet"),
        "{refusal}"
    );
}

/// THE LIBRARY'S `SortDomain` BESIDE THE PROGRAM'S OWN: the same case, and the same refusal.
/// FAILS under [N]: the program loads, and `anyBox(?b)` gives both boxes.
#[test]
fn the_librarys_sortdomain_beside_a_programs_own_is_refused() {
    let refusal = the_refusal(LIBRARY_AND_OWN);
    assert!(
        refusal.contains("`s5o.Box` has a `where` block of `anthill.reflect.SortDomainFill` already, and `s5o.SortDomainFill` ends in the same name"),
        "{refusal}"
    );
}

/// CONTROL — TWO SPECS WITH TWO LAST NAMES, each with a block in one sort: a goal through each
/// gives its own block's value. PASSES UNDER EVERY AXIS, by design.
#[test]
fn two_blocks_of_specs_with_two_last_names_answer_apart() {
    let source = "namespace s5m.left
  sort Pick
    sort T = ?
    rule pick(?x)
  end
end

namespace s5m.right
  sort Choose
    sort T = ?
    rule choose(?x)
  end
end

namespace s5m
  sort Colour
    entity red
    entity green
    provides s5m.left.Pick[Colour] where
      rule pick(red) :- true
    end
    provides s5m.right.Choose[Colour] where
      rule choose(green) :- true
    end
  end

  rule viaLeft(?x) :- s5m.left.Pick[Colour].pick(?x)
  rule viaRight(?x) :- s5m.right.Choose[Colour].choose(?x)
end
";
    let mut kb = load_kb_with(source);
    assert_eq!(all(&mut kb, "s5m.viaLeft(?x)"), ["red"]);
    assert_eq!(all(&mut kb, "s5m.viaRight(?x)"), ["green"]);
}

// ── 2. a `SortDomain` that a sort writes and the load does not read ──────────────────────────

/// `Holder`, with a field whose type holds a value, `Foo[T = Colour, N = 3]`, and `domain` in
/// its body; the column `anyHolder`.
fn holder(domain: &str) -> String {
    format!(
        "namespace s5h
  import anthill.prelude.{{Int64}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}

  sort Colour
    entity red
    entity green
  end

  sort Foo
    sort T = ?
    sort N = ?
    entity foo(v: T)
  end

  sort Holder
    entity holder(f: Foo[T = Colour, N = 3], c: Colour)
{domain}  end

  rule anyHolder(?h: Holder) :- true
end
"
    )
}

/// The domain in a `where` block.
const HOLDER_BLOCK: &str = "    provides SortDomainFill[Holder] where
      rule fill(holder(foo(red), red)) :- true
    end
";
/// The domain as the sort's own rule, and a `provides` line.
const HOLDER_LINE: &str = "    rule fill(holder(foo(red), red)) :- true
    provides SortDomainFill[Holder]
";

/// `Handle`, a sort with no constructors and operations of its own, and `domain` in its body.
fn handle(domain: &str) -> String {
    format!(
        "namespace s5a
  import anthill.prelude.{{Int64}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}

  sort Handle
    operation make(n: Int64) -> Handle
    operation size(h: Handle) -> Int64
{domain}  end
end
"
    )
}

const HANDLE_BLOCK: &str = "    provides SortDomainFill[Handle] where
      rule fill(?x) :- true
    end
";

/// A BLOCK IN A SORT WITH A FIELD WHOSE TYPE HOLDS A VALUE: refused, with why the sort has no
/// domain. FAILS under [R]: the program loads.
#[test]
fn a_block_in_a_sort_with_a_field_whose_type_holds_a_value_is_refused() {
    let refusal = the_refusal(&holder(HOLDER_BLOCK));
    assert!(
        refusal.contains("`s5h.Holder` writes its own `SortDomainFill`")
            && refusal.contains("`s5h.Holder` has no domain: field `f`")
            && refusal.contains("has a type that holds a value")
            && refusal.contains("is not read yet (not built)"),
        "{refusal}"
    );
}

/// THE SAME DOMAIN AS THE SORT'S OWN RULE AND A `provides` LINE: refused alike. FAILS under [R]:
/// the program loads.
#[test]
fn a_line_in_a_sort_with_a_field_whose_type_holds_a_value_is_refused() {
    let refusal = the_refusal(&holder(HOLDER_LINE));
    assert!(
        refusal.contains("`s5h.Holder` writes its own `SortDomainFill`") && refusal.contains("is not read yet (not built)"),
        "{refusal}"
    );
}

/// CONTROL — THE SAME SORT WRITING NO DOMAIN loads, and its typed column gives one answer that
/// is not definite, as before. PASSES UNDER EVERY AXIS, by design: the refusal is of what a sort
/// writes, and this sort writes nothing.
#[test]
fn a_sort_with_such_a_field_that_writes_no_domain_loads_as_before() {
    let mut kb = load_kb_with(&holder(""));
    let rows = shown_pattern_rows(&mut kb, "s5h.anyHolder(?h)");
    assert_eq!(rows.len(), 1, "{rows:?}");
    assert!(!rows[0].1, "the column's value is not decided: {rows:?}");
}

/// A BLOCK IN A SORT WITH NO CONSTRUCTORS THAT HAS NO DOMAIN — here one with operations of its
/// own —: refused, with why. FAILS under [R], and under [K] alone of this file's rows: the
/// program loads.
#[test]
fn a_block_in_a_sort_with_no_constructors_and_values_of_its_own_is_refused() {
    let refusal = the_refusal(&handle(HANDLE_BLOCK));
    assert!(
        refusal.contains("`s5a.Handle` writes its own `SortDomainFill`")
            && refusal.contains("a sort with no constructors has no domain when its values are its own")
            && refusal.contains("is not read yet (not built)"),
        "{refusal}"
    );
}

/// CONTROL — THE SAME SORT WRITING NO DOMAIN loads. PASSES UNDER EVERY AXIS, by design.
#[test]
fn a_sort_with_values_of_its_own_that_writes_no_domain_loads_as_before() {
    assert_eq!(load_errors_of(&handle("")), Vec::<String>::new());
}

// ── 3. a requirement of `SortDomain` written with a name ─────────────────────────────────────

/// `Colour`; `LBox[E]` with `requirements`, its typed rule `anyE` and `domain`; the column
/// `anyLB`.
fn lbox(requirements: &str, domain: &str) -> String {
    format!(
        "namespace s5r
  import anthill.reflect.{{SortDomain, SortDomainFill}}

  sort Colour
    entity red
    entity green
  end

  sort LBox[E]
{requirements}    entity lbox(v: E)
    rule anyE(?x: E) :- true
{domain}  end

  rule anyLB(?x: LBox[Colour]) :- true
end
"
    )
}

const NAMED: &str = "    requires D: SortDomain[E]
";
const UNNAMED: &str = "    requires SortDomain[E]
";
const BOTH: &str = "    requires SortDomain[E]
    requires D: SortDomain[E]
";
/// A block whose rule calls the sort's typed rule, with no condition on the provision.
const CALLS_THE_TYPED_RULE: &str = "    provides SortDomainFill[LBox[E]] where
      rule fill(lbox(?v)) :- anyE(?v)
    end
";
/// The same, with the condition written on the provision.
const WITH_THE_CONDITION: &str = "    provides SortDomainFill[LBox[E]] :- SortDomain[E] where
      rule fill(lbox(?v)) :- anyE(?v)
    end
";

const TWO_BOXES: [&str; 2] = ["lbox(v: red)", "lbox(v: green)"];

fn names_the_requirement(refusal: &str) {
    assert!(
        refusal.contains("`s5r.LBox`'s `SortDomainFill` block: `s5r.LBox` writes a requirement of `SortDomain` with a name, `requires D: SortDomain[…]`")
            && refusal.contains("(not built)")
            && refusal.contains("Write the requirement with no name"),
        "{refusal}"
    );
}

/// THE REQUIREMENT WITH A NAME, BESIDE A WRITTEN BLOCK: refused, naming the requirement. FAILS
/// under [Q]: the program loads, and `anyLB(?x)` gives one answer, `lbox(v: ?_)`, not definite.
#[test]
fn a_named_sortdomain_requirement_beside_a_written_block_is_refused() {
    names_the_requirement(&the_refusal(&lbox(NAMED, CALLS_THE_TYPED_RULE)));
}

/// THE UNNAMED REQUIREMENT BESIDE THE NAMED ONE: refused alike. FAILS under [Q]: the program
/// loads, with the same one answer.
#[test]
fn the_named_requirement_beside_the_unnamed_one_is_refused_too() {
    names_the_requirement(&the_refusal(&lbox(BOTH, CALLS_THE_TYPED_RULE)));
}

/// THE CONDITION WRITTEN ON THE PROVISION TOO: refused alike. FAILS under [Q]: the program loads,
/// with the same one answer.
#[test]
fn the_named_requirement_with_the_condition_written_is_refused_too() {
    names_the_requirement(&the_refusal(&lbox(NAMED, WITH_THE_CONDITION)));
}

/// CONTROL — THE PROGRAM THAT THE MESSAGE TELLS TO WRITE, the requirement with no name, gives
/// both boxes. PASSES UNDER EVERY AXIS, by design.
#[test]
fn the_requirement_with_no_name_gives_both_values() {
    let mut kb = load_kb_with(&lbox(UNNAMED, CALLS_THE_TYPED_RULE));
    assert_eq!(all(&mut kb, "s5r.anyLB(?x)"), TWO_BOXES);
}

/// CONTROL — THE NAMED REQUIREMENT IN A SORT THAT WRITES NO DOMAIN: the rules that the load makes
/// read their own conditions, and the column gives both boxes, as before. PASSES UNDER EVERY
/// AXIS, by design: the refusal is asked where a sort writes its domain.
#[test]
fn a_named_requirement_with_no_written_domain_answers_as_before() {
    let mut kb = load_kb_with(&lbox(NAMED, ""));
    assert_eq!(all(&mut kb, "s5r.anyLB(?x)"), TWO_BOXES);
}
