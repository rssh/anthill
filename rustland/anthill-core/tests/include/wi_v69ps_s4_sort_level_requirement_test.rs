//! WI-20261127-V69PS, proposal 077 — A SORT-LEVEL `requires SortDomain[T = P]` IS THE CONDITION OF
//! THE SORT'S OWN `SortDomain` PROVISION (kernel-language §8.7: "A sort-level `requires
//! SortDomain[T = T]` serves as that condition."):
//!
//! ```text
//! sort LBox[E]
//!   requires SortDomain[E]
//!   entity lbox(v: E)
//!   rule anyE(?x: E) :- true
//!   provides SortDomainFill[LBox[E]] where
//!     rule fill(lbox(?v)) :- anyE(?v)
//!   end
//! end
//! rule anyLB(?x: LBox[Colour]) :- true      -- lbox(v: red), lbox(v: green)
//! ```
//!
//! BEFORE (MEASURED 2026-12-26 on c9d6c59c0): the program loaded, and `anyLB(?x)` gave one answer
//! with no value, `lbox(v: ?_)`, with the run-time warning "apply_domain: the dictionary handed to
//! `LBox.fill#SortDomain` has no sub-dictionary 0, where its provision's `SortDomain` condition is
//! laid out". A bound value was refused at such a column: `typed(?n, ?v)` over `lbox(red)`
//! answered nothing. The same with the condition written on the provision too. A goal at the
//! type, `SortDomainFill[LBox[Colour]].fill(?x)`, gave the two boxes. A block whose rule writes the
//! goal `SortDomainFill[E].fill(?v)` was refused at load: "a parameter's `SortDomain` is read in its
//! sort's `SortDomain` block, through a condition of the provision".
//!
//! THE CAUSE: a provider of `SortDomain` is built two ways. The dispatch at a goal fills every
//! slot of the sort's sort-level `requires`. The builders of a provider from a type, which a typed
//! column uses (`typing::sort_domain_route`, `domain_dictionary_over`,
//! `KnowledgeBase::domain_evidence_of_type`), hold padding there: they fill the provision's
//! conditions alone. The read of `E`'s `SortDomain` by the block's rule was handed the sort-level
//! slot (`typing::block_members`'s `sort_domain_conditions`), so the padding.
//!
//! THE CHANGE, two parts:
//!
//!  * [P] the load files the condition `SortDomain[T = P]` on the sort's own `SortDomain`
//!    provision, for each sort-level `requires SortDomain[T = P]` at a parameter that the
//!    provision writes no condition at
//!    (`typing::condition_domain_provisions_on_sort_level_requirements`). The provision is then
//!    the one that writes the condition, in every place that reads one;
//!  * [L] a read by a rule of a `SortDomain` provision is handed no sort-level slot but a named
//!    requirement's (`sort_domain_conditions`): it is handed the provision's condition.
//!
//! BACK-OUTS, MEASURED 2026-12-26. [P] and [L] with a temporary switch for each part, removed
//! after; [B] with the three product files reverted and this file kept. Over the 281 tests named
//! `wi_v69ps`, with the 14 rows that this file had then: under each, the rows named here fail and
//! no other test does. Measured again over this file's 15 rows, after the review added
//! [`a_block_that_reads_no_domain_holds_where_the_requirement_does`]: the counts below.
//!
//! | axis | the mutation | rows that fail |
//! |---|---|---|
//! | [P] | the load files no condition | 12: every row but the two controls and [`a_written_block_that_writes_the_condition_fills_the_column`] |
//! | [L] | the padded slot is listed for a read, as before | 7: [`a_written_block_with_no_condition_fills_the_column`], [`a_written_block_that_writes_the_condition_fills_the_column`], [`a_line_that_takes_the_sorts_own_fill_fills_the_column`], [`a_bound_value_is_tested_at_the_column`], [`a_provider_built_from_a_type_holds_the_parameters_provider`], [`two_parameters_each_from_its_own_place`], [`a_later_load_leaves_the_provision_as_it_is`] |
//! | [B] | both: the product change reverted | 11: the seven of [L], and [`a_goal_at_the_parameter_in_the_block_reads_the_requirement`], [`the_type_is_read_back_off_the_provider`], [`a_column_at_a_type_with_no_domain_is_not_filled`], [`a_block_that_reads_no_domain_holds_where_the_requirement_does`] |
//!
//! PASS UNDER EVERY AXIS, BY DESIGN: the block of another spec
//! ([`a_block_of_another_spec_reads_the_requirement_as_before`]) and the block that the load makes
//! ([`the_block_that_the_load_makes_answers_as_before`]). Two more pass with and without the whole
//! change, [B], and fail under [P] alone: [`a_goal_at_the_type_answers_as_before`] and
//! [`a_parameter_with_neither_is_refused_as_before`].
//!
//! [P] ALONE IS A REFUSAL AT LOAD of the form with no condition written: "expected a condition
//! `SortDomain[T = E]` on `LBox`'s provision of `SortDomain` … write `:- SortDomain[T = E]` on the
//! provision". That is the build that refuses where this one answers.
//!
//! AN ANSWER THAT MOVED, found by the review and held by
//! [`a_block_that_reads_no_domain_holds_where_the_requirement_does`]: a written block none of whose
//! rules reads the parameter's `SortDomain` gave its value at a type whose argument has no domain
//! (`Tag[Set[Int64]]`), and gives none now, as the block that the load makes gives none there.
//!
//! NOT BUILT, and held by no row: the line form where the sort does not declare its `fill`
//! (`rule fill(lbox(?v)) :- anyE(?v)` and `provides SortDomain[LBox[E]]`, with no `rule fill(?x)`
//! before them). It is refused at load before and after, at the rule's head: the sort's
//! `requires` shows `SortDomain`'s `fill` there, and the head is taken to join it. The refusal
//! says to declare `fill` in the sort, which is the form of [`LINE`].

use super::wi_v69ps_s4_goal_over_parameter_test::{all, first};
use crate::common::{expect_loaded, load_errors_of, load_in_a_later_call, load_kb_with, shown_pattern_rows};
use anthill_core::kb::load::LoadOptions;

/// `Colour`; `LBox[E]`, which writes `requires SortDomain[E]` on the sort and `block` after its
/// typed rule `anyE`; the column `anyLB`; then `rest`.
fn boxes(block: &str, rest: &str) -> String {
    format!(
        "namespace slr
  import anthill.prelude.{{Int64, List, Set, String}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}

  sort Colour
    entity red
    entity green
  end

  sort LBox[E]
    requires SortDomain[E]
    entity lbox(v: E)
    rule anyE(?x: E) :- true
{block}  end

  rule anyLB(?x: LBox[Colour]) :- true
{rest}end
"
    )
}

/// No `SortDomain` written: the load makes the block.
const MADE: &str = "";
/// The block, with no condition on the provision.
const BARE: &str = "    provides SortDomainFill[LBox[E]] where
      rule fill(lbox(?v)) :- anyE(?v)
    end
";
/// The block, with the condition written on the provision too.
const COND: &str = "    provides SortDomainFill[LBox[E]] :- SortDomain[E] where
      rule fill(lbox(?v)) :- anyE(?v)
    end
";
/// The block whose rule writes the goal at the parameter, with no condition on the provision.
const GOAL: &str = "    provides SortDomainFill[LBox[E]] where
      rule fill(lbox(?v)) :- SortDomainFill[E].fill(?v)
    end
";
/// A `provides` line, with no condition, which takes the sort's own `fill`. The sort declares
/// the name: its `requires` shows `SortDomain`'s `fill` there, and a rule head that names no
/// rule of the sort is refused at load (`LoadError::UnguardedNonEnclosingPredicateJoin`).
const LINE: &str = "    rule fill(?x)
    rule fill(lbox(?v)) :- anyE(?v)
    provides SortDomainFill[LBox[E]]
";

/// Three values at the column's place: a box of a colour, a box of a number, and a colour.
const CANDIDATES: &str = "  fact cand(1, lbox(red))
  fact cand(2, lbox(7))
  fact cand(3, red)
  rule typed(?n, ?v: LBox[Colour]) :- cand(?n, ?v)
";

const TWO_BOXES: [&str; 2] = ["lbox(v: red)", "lbox(v: green)"];

/// Every answer of the goal `pattern` over `source`, shown; each is definite.
fn answers(source: &str, pattern: &str) -> Vec<String> {
    let mut kb = load_kb_with(source);
    all(&mut kb, pattern)
}

/// CONTROL — A BLOCK OF ANOTHER SPEC reads the sort-level requirement where it read it: its
/// provider is built by the dispatch, which fills the slot. PASSES UNDER EVERY AXIS, by design.
#[test]
fn a_block_of_another_spec_reads_the_requirement_as_before() {
    let source = "namespace slr.other
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
  end
  sort Pick[T]
    rule pick(?x)
  end
  sort LBox[E]
    requires SortDomain[E]
    entity lbox(v: E)
    rule anyE(?x: E) :- true
    provides Pick[LBox[E]] where
      rule pick(lbox(?v: E)) :- anyE(?v)
    end
  end
  rule viaPick(?x) :- Pick[LBox[Colour]].pick(?x)
end
";
    assert_eq!(answers(source, "slr.other.viaPick(?x)"), TWO_BOXES);
}

/// CONTROL — THE BLOCK THAT THE LOAD MAKES, for a sort that writes the requirement and no
/// `SortDomain`: the column's values, and the test of a bound value. Its rules read their
/// conditions themselves, and no read of theirs is routed. PASSES UNDER EVERY AXIS, by design.
#[test]
fn the_block_that_the_load_makes_answers_as_before() {
    let source = boxes(MADE, CANDIDATES);
    assert_eq!(answers(&source, "slr.anyLB(?x)"), TWO_BOXES);
    assert_eq!(answers(&source, "slr.typed(?n, ?v)"), ["1"]);
}

/// THE WRITTEN BLOCK WITH NO CONDITION FILLS THE COLUMN: the sort-level requirement is its
/// condition. FAILS under [P] (refused at load, "write `:- SortDomain[T = E]` on the provision"),
/// and under [L] and [B] (one answer, `lbox(v: ?_)`, not definite).
#[test]
fn a_written_block_with_no_condition_fills_the_column() {
    assert_eq!(answers(&boxes(BARE, ""), "slr.anyLB(?x)"), TWO_BOXES);
}

/// THE WRITTEN BLOCK THAT WRITES THE CONDITION TOO FILLS THE COLUMN: its rule's read is handed
/// the condition, and no more the sort-level slot. FAILS under [L] and [B] (one answer,
/// `lbox(v: ?_)`, not definite). It passes under [P]: the condition is written, and nothing is
/// filed.
#[test]
fn a_written_block_that_writes_the_condition_fills_the_column() {
    assert_eq!(answers(&boxes(COND, ""), "slr.anyLB(?x)"), TWO_BOXES);
}

/// A LINE THAT TAKES THE SORT'S OWN `fill` FILLS THE COLUMN: the sort-level requirement is the
/// line's condition. FAILS under [P] (refused at load, "write `:- SortDomain[T = E]` on the
/// provision"), and under [L] and [B] (one answer, `lbox(v: ?_)`, not definite).
#[test]
fn a_line_that_takes_the_sorts_own_fill_fills_the_column() {
    assert_eq!(answers(&boxes(LINE, ""), "slr.anyLB(?x)"), TWO_BOXES);
}

/// A GOAL AT THE PARAMETER IN THE BLOCK reads the sort-level requirement as the provision's
/// condition. FAILS under [P] and [B]: refused at load, "a parameter's `SortDomain` is read in
/// its sort's `SortDomain` block, through a condition of the provision". It passes under [L]: a
/// block's goal at its condition is no routed read.
#[test]
fn a_goal_at_the_parameter_in_the_block_reads_the_requirement() {
    assert_eq!(answers(&boxes(GOAL, ""), "slr.anyLB(?x)"), TWO_BOXES);
}

/// A BOUND VALUE IS TESTED AT THE COLUMN: the box of a colour is taken, the box of a number and
/// the colour are refused, for the block with no condition, for the one that writes it, and for
/// the line. FAILS under [L] and [B] (no answer: the box of a colour is refused too) and under
/// [P] (the first form is refused at load).
#[test]
fn a_bound_value_is_tested_at_the_column() {
    for (form, block) in [("no condition", BARE), ("the condition written", COND), ("the line", LINE)] {
        assert_eq!(answers(&boxes(block, CANDIDATES), "slr.typed(?n, ?v)"), ["1"], "{form}");
    }
}

/// EACH PLACE THAT BUILDS THE PROVIDER FROM A TYPE holds the parameter's provider: a generic
/// rule called at `Colour`, the box of a box, a list of boxes, a field of another sort at the
/// sort's parameter, and a query's typed variable. FAILS under [P] (refused at load), and under
/// [L] and [B] (an answer with no value, `lbox(v: ?_)`).
#[test]
fn a_provider_built_from_a_type_holds_the_parameters_provider() {
    let rest = "  rule anyBoxOf[A](?x: LBox[A]) :- SortDomain[A], true
  rule viaGeneric(?x: LBox[Colour]) :- anyBoxOf[Colour](?x)
  rule nested(?x: LBox[LBox[Colour]]) :- true
  rule listed(?l: List[LBox[Colour]]) :- true
  rule free(?x) :- true
  sort Crate[T]
    entity crate(b: LBox[T])
  end
  rule anyCrate(?c: Crate[Colour]) :- true
";
    let mut kb = load_kb_with(&boxes(BARE, rest));
    assert_eq!(all(&mut kb, "slr.viaGeneric(?x)"), TWO_BOXES);
    assert_eq!(
        all(&mut kb, "slr.nested(?x)"),
        ["lbox(v: lbox(v: red))", "lbox(v: lbox(v: green))"]
    );
    assert_eq!(
        first(&mut kb, "slr.listed(?l)", 4),
        ["nil", "[lbox(v: red)]", "[lbox(v: green)]", "[lbox(v: red), lbox(v: red)]"]
    );
    assert_eq!(
        all(&mut kb, "slr.anyCrate(?c)"),
        ["crate(b: lbox(v: red))", "crate(b: lbox(v: green))"]
    );
    assert_eq!(all(&mut kb, "slr.free(?x: slr.LBox[slr.Colour])"), TWO_BOXES);
}

/// THE TYPE IS READ BACK OFF THE PROVIDER, which a goal that selects facts by a type does: `at` is
/// cited at `LBox[Colour]`, and answers the fact that holds a function over it, `unbox`, and not
/// `other`. (Until proposal 077.1 stage 3 the row was the test of a function value.) FAILS under [P] (refused at
/// load) and under [B]: the answer is not definite, "the provider holds no provider at `LBox`'s
/// parameter `E`". It passes under [L]: the test reads the condition's slot, and no routed read.
#[test]
fn the_type_is_read_back_off_the_provider() {
    let rest = "  operation unbox(b: LBox[Colour]) -> Colour = red
  operation other(c: Colour) -> Colour = c
  sort FH[E]
    entity fh(n: String, h: E)
  end
  fact fh(n: \"unbox\", h: unbox)
  fact fh(n: \"other\", h: other)
  sort Sel[A]
    rule at(?n: String) :- SortDomain[A], FH[E = (A) -> Colour].fh(n: ?n)
  end
  rule fnCol(?n: anthill.prelude.String) :- Sel[LBox[Colour]].at(?n)
";
    assert_eq!(answers(&boxes(BARE, rest), "slr.fnCol(?n)"), ["\"unbox\""]);
}

/// A GOAL AT THE TYPE answers what it answered: the dispatch builds its provider, and held the
/// parameter's provider before the change too. It passes under [L] and [B]. FAILS under [P]
/// alone: the block is refused at load.
#[test]
fn a_goal_at_the_type_answers_as_before() {
    let rest = "  rule viaGoal(?x) :- SortDomainFill[LBox[Colour]].fill(?x)\n";
    assert_eq!(answers(&boxes(BARE, rest), "slr.viaGoal(?x)"), TWO_BOXES);
}

/// A COLUMN AT A TYPE WHOSE ARGUMENT HAS NO DOMAIN is refused at load, for the written block as for
/// the block that the load makes, naming the requirement of the sort: `Set[Int64]` provides no
/// `SortDomain`, which `LBox` requires of its parameter (proposal 077.1 §6, stage 4 of
/// WI-20261225-C0GK0; its back-out is [H] of `wi_c0gk0_requirement_on_a_sort_test`). Until then
/// the rule loaded, and the column was not filled: one answer with no value.
#[test]
fn a_column_at_a_type_with_no_domain_is_not_filled() {
    let rest = "  rule atSet(?x: LBox[Set[Int64]]) :- true\n";
    for (form, block) in [("the block that the load makes", MADE), ("no condition", BARE)] {
        let errors = load_errors_of(&boxes(block, rest));
        assert!(
            matches!(errors.as_slice(), [one] if one.contains("which the sort `LBox` requires at the type `LBox[E = Set[T = Int64]]`")),
            "{form}: {errors:?}"
        );
    }
}

/// A BLOCK THAT READS NO DOMAIN IS CONDITIONED TOO: the requirement is the provision's condition
/// whether a rule of the block reads the parameter's `SortDomain` or not, as the block that the
/// load makes is conditioned on every parameter. So at a type whose argument has a domain the
/// column gives `tag`, and at `Set[Int64]`, which has none, the rule is refused at load (proposal
/// 077.1 §6, stage 4 of WI-20261225-C0GK0; its back-out is [H] of
/// `wi_c0gk0_requirement_on_a_sort_test`). Until then the rule loaded, and the column was not
/// filled: one answer with no value. FOUND BY THE REVIEW (2026-12-26): under [P] and [B], then, the
/// written block answered `tag` at `Tag[Set[Int64]]`.
#[test]
fn a_block_that_reads_no_domain_holds_where_the_requirement_does() {
    for (form, block) in [
        ("the block that the load makes", ""),
        (
            "the written block",
            "    provides SortDomainFill[Tag[E]] where\n      rule fill(tag) :- true\n    end\n",
        ),
    ] {
        let source = format!(
            "namespace slr.tag
  import anthill.prelude.{{Int64, Set}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}
  sort Tag[E]
    requires SortDomain[E]
    entity tag
{block}  end
  rule atInt(?x: Tag[Int64]) :- true
end
"
        );
        let mut kb = load_kb_with(&source);
        assert_eq!(all(&mut kb, "slr.tag.atInt(?x)"), ["tag"], "{form}");
        let at_set = source.replace("  rule atInt(?x: Tag[Int64])", "  rule atSet(?x: Tag[Set[Int64]])");
        let errors = load_errors_of(&at_set);
        assert!(
            matches!(errors.as_slice(), [one] if one.contains("which the sort `Tag` requires at the type `Tag[E = Set[T = Int64]]`")),
            "{form}: {errors:?}"
        );
    }
}

/// `Two[A, B]`, whose block fills each part through a typed rule of the sort: the `requires`
/// written before its constructor, the head of its `SortDomain` provision, and the `requires`
/// written after its block.
fn two(requires_before: &str, provision: &str, requires_after: &str) -> String {
    format!(
        "namespace slr.pairs
  import anthill.reflect.{{SortDomain, SortDomainFill}}
  sort Colour
    entity red
    entity green
  end
  sort Size
    entity small
    entity big
  end
  sort Two[A, B]
{requires_before}    entity two(a: A, b: B)
    rule anyA(?x: A) :- true
    rule anyB(?x: B) :- true
    {provision} where
      rule fill(two(?a, ?b)) :- anyA(?a), anyB(?b)
    end
{requires_after}  end
  rule anyTwo(?x: Two[Colour, Size]) :- true
  fact cand(1, two(red, big))
  fact cand(2, two(big, red))
  rule typed(?n, ?v: Two[Colour, Size]) :- cand(?n, ?v)
end
"
    )
}

const FOUR_PAIRS: [&str; 4] = [
    "two(a: red, b: small)",
    "two(a: red, b: big)",
    "two(a: green, b: small)",
    "two(a: green, b: big)",
];

/// TWO PARAMETERS, EACH FROM ITS OWN PLACE: one from the sort-level requirement and the other
/// from the provision's condition, in both orders; and both from requirements written after the
/// block. Each parameter's values come from its own type, and a pair with its parts exchanged is
/// refused. FAILS under [P] (refused at load: no condition at the requirement's parameter), and
/// under [L] and [B] (answers with no value at that parameter, `two(a: red, b: ?_)`).
#[test]
fn two_parameters_each_from_its_own_place() {
    for (form, source) in [
        (
            "the requirement at B, the condition at A",
            two("    requires SortDomain[B]\n", "provides SortDomainFill[Two[A, B]] :- SortDomain[A]", ""),
        ),
        (
            "the requirement at A, the condition at B",
            two("    requires SortDomain[A]\n", "provides SortDomainFill[Two[A, B]] :- SortDomain[B]", ""),
        ),
        (
            "both requirements, after the block",
            two(
                "",
                "provides SortDomainFill[Two[A, B]]",
                "    requires SortDomain[B]\n    requires SortDomain[A]\n",
            ),
        ),
    ] {
        assert_eq!(answers(&source, "slr.pairs.anyTwo(?x)"), FOUR_PAIRS, "{form}");
        assert_eq!(answers(&source, "slr.pairs.typed(?n, ?v)"), ["1"], "{form}");
    }
}

/// A PARAMETER WITH NEITHER A REQUIREMENT NOR A CONDITION is refused at load as before, naming
/// the line to write, and the parameter with the requirement is not: one refusal, at `B`. It
/// passes under [L] and [B]. FAILS under [P] alone: a second refusal, at `A`.
///
/// The `fill` requires both domains. THE CONTROL: with no such requirement it needs the
/// `SortDomainFill` of each parameter alone, whose condition the compiler writes
/// (kernel-language §5.3), and the block loads and gives the four pairs.
#[test]
fn a_parameter_with_neither_is_refused_as_before() {
    let source = two("    requires SortDomain[A]\n", "provides SortDomainFill[Two[A, B]]", "");
    assert_eq!(answers(&source, "slr.pairs.anyTwo(?x)"), FOUR_PAIRS);
    let source = source.replace(":- anyA(?a)", ":- SortDomain[A], SortDomain[B], anyA(?a)");
    let errors = load_errors_of(&source);
    assert!(
        errors.len() == 1 && errors[0].contains("write `:- SortDomain[T = B]` on the provision"),
        "one refusal naming the condition at `B`, got {errors:#?}"
    );
}

/// A LATER LOAD LEAVES THE PROVISION AS IT IS: the pass reads the earlier load's provision again,
/// and files nothing more on it. The later file's column at the type gives the two boxes, for
/// each form of the block. FAILS under [P] (the first load is refused), and under [L] and [B] (an
/// answer with no value). No axis is known that fails this row alone.
#[test]
fn a_later_load_leaves_the_provision_as_it_is() {
    let later = "namespace slr.later
  import slr.{LBox, Colour}
  rule again(?x: LBox[Colour]) :- true
end
";
    for (form, block) in [
        ("the block that the load makes", MADE),
        ("no condition", BARE),
        ("the condition written", COND),
        ("the goal at the parameter", GOAL),
        ("the line", LINE),
    ] {
        let mut kb = load_kb_with(&boxes(block, ""));
        expect_loaded(load_in_a_later_call(&mut kb, later, LoadOptions::default()));
        assert_eq!(all(&mut kb, "slr.later.again(?x)"), TWO_BOXES, "{form}");
        assert_eq!(all(&mut kb, "slr.anyLB(?x)"), TWO_BOXES, "{form}");
    }
}
