//! WI-20261127-V69PS, proposal 077 stage S4, step 5 — ONE TABLE OF RULE MEMBERS
//! (`docs/design/077-s4-plan.md`, section 4, "Step 5", and section 11 for the step as built;
//! 2026-12-24). Part 1 of the step, a `SortDomain` goal at a type that holds a type parameter, has
//! its own file, `wi_v69ps_s4_goal_over_parameter_test`. This file has the three parts after it.
//!
//! **A GOAL AT `fill` OR `check` OF `SortDomain` IS ANSWERED AS A GOAL AT ANY OTHER SPEC'S RULE
//! IS.** The rules of a domain are filed where the rules of every other spec are
//! (`KnowledgeBase::file_domain_members`); what each of their clauses reads is laid out at load
//! (`typing::route_member_reads`); and the search hands each read what the load laid out for it
//! (`resolve`'s `routed_member_goal`, one function for both). BEFORE, a clause of a written domain
//! was handed the provider of its own sort at every read, where a read of a typed rule that it
//! calls needs the provider of the sort's PARAMETER. MEASURED 2026-12-24 on the build before the
//! step (`docs/measurements/077-s4/step5-typed-rule-in-block.anthill`): the program [`TYPED_RULE`]
//! loaded and `writtenInner(?i)` and `isWO(?n)` had no answer. A domain written on a line, and a
//! `check` that a block writes, answered "not decided" for the same cause.
//!
//! **THE RULES THAT THE COMPILER MAKES FOR A SORT THAT WRITES NO `SortDomain` ARE MADE AS A
//! `where` BLOCK WOULD WRITE THEM** (`fill_derive`'s `emit_fill_clauses`), and are then read by
//! the code that reads a written block (`typing::block_members`). So a field whose type has no
//! type parameter is handed a provider that is built once, at load. BEFORE, the compiler had a
//! builder of its own, which handed the field's TYPE, and the provider was built from it at every
//! call: 179 of the 194 field goals of the standard library (section 9.3 of the plan).
//!
//! **THE `check` OF SUCH A SORT IS A COPY OF ITS `fill` RULES**, as the `check` of a written
//! domain is (`fill_derive`'s `derive_written_check`; decided with the user 2026-12-24, of the two
//! ways a `check` was made: "We need to remove one"). BEFORE, the compiler made the cases of
//! `check` beside the clauses of `fill`, from the constructors a second time.
//!
//! No answer of a sort that writes no domain moves by the last two parts: the rows over [`MADE`]
//! pass on the build before the step too, all but the row that reads the stored rules.
//!
//! TWO THINGS A PROGRAM MAY WRITE NOW, both of them goals that the compiler's rule holds:
//! a `SortDomain` goal at a type that leaves a parameter unwritten
//! ([`a_field_type_that_leaves_a_parameter_unwritten_is_read`]) — refused before as "a sort's type
//! bracket … is not read", a limit of the build and no decision. NOT the second: the goal over a
//! function with an effect, which the compiler's rule holds and a program's rule is still refused
//! ([`a_field_that_holds_a_function_with_an_effect_keeps_its_domain`]).
//!
//! BACK-OUTS, measured 2026-12-25, each a temporary mutation of one file in one build, over the
//! rows of the three files of stage S4 (`wi_v69ps_s4_`) — 37, and 39 for [N] and for [U] measured
//! again, with the two rows added after the review —, which all pass with no mutation. Each row
//! of this file names the axes that fail it, and passes under every axis it does not name. No row
//! of the other two files fails under an axis but [X] and [Y].
//!
//! | axis | the mutation | rows it fails |
//! |---|---|---|
//! | [W] | `resolve.rs` `routed_member_goal`: a read of a provision's condition is handed the whole provider, as the removed arm did | four: the three rows over a typed rule that a block or a line calls and the row over a `check` that the block writes; each goal has no answer |
//! | [J] | `typing/block_members.rs` `route_member_reads`: the waiting clause of `check` and the copies of `fill` are judged too | `with_no_condition_to_read_the_rule_is_refused_once_naming_it`: three refusals of the one fault |
//! | [P] | `typing/block_members.rs` `lower_concrete_member_goal`: a `SortDomain` goal is handed the type in its bracket, not the provider built from it | `no_rule_that_the_compiler_makes_hands_a_type`, which lists them (`apply_domain(Int64, ?#3)` …); every answer stays |
//! | [U] | `typing/block_members.rs` `concrete_member_goal`: a type that leaves a parameter unwritten is not read | two: `a_field_type_that_leaves_a_parameter_unwritten_is_read`, the load refused three times, at the compiler's rule for `Holder` and at the program's two goals; and `a_goal_at_a_sort_with_no_type_argument_leaves_every_parameter_unwritten`, the load refused |
//! | [E] | `typing/rule_dispatch.rs`: the compiler's rule is asked whether it hands a function with an effect | `a_field_that_holds_a_function_with_an_effect_keeps_its_domain`: the load is refused, at the compiler's `fill` and at its `check` |
//! | [D] | `fill_derive.rs` `run`: a sort with a field is not declined where `SortDomain` is not declared | `where_sort_domain_is_not_declared_a_sort_with_a_field_has_no_domain`: the load panics where the rule is made, "a sort with a field is declined where `SortDomain` is not declared" |
//! | [X] | `fill_derive.rs` `run`: the `check` of a sort that writes no domain is not copied from its `fill` | 36 of the 37: every row that loads the standard library, whose load stops at the first sort that has `fill` rules and no case of `check` (`MappedStream`) |
//! | [Y] | `fill_derive.rs` `derive_written_check`: the `check` of a sort that writes no domain lacks the copy of its second `fill` rule | six of the 37. Three here: `the_compilers_check_tests_what_its_fill_gives` (`isChain` loses its chain of two links), and the two rows over [`TYPED_RULE`], which lose the values that hold `green`. Three in the other two files, each a test of a value of a sort that writes no domain (a list, a pair) |
//! | [N] | `resolve.rs` `lower_apply_domain`: a domain's relation that no typer run has laid out is not asked whether its clauses hold an unread goal | `in_a_load_without_the_typer_a_made_rule_is_said_to_be_unread`: both queries answer `[]` with no error |

use super::wi_v69ps_s4_goal_over_parameter_test::{all, first};
use crate::common::{
    assert_refused_naming, load_errors_of, load_kb_bare, load_kb_with, pattern_answer_counts, shown_pattern_rows,
};
use anthill_core::kb::KnowledgeBase;
use anthill_core::persistence::print::TermPrinter;

/// The program of section 10.3 of the plan. `MOuter`, `WOuter` and `POuter` hold the same value, a
/// pair over the sort's parameter and a list of colours. `MOuter` writes no domain. `WOuter`
/// writes its domain in a `where` block, and the field `inner` through `anyInner`, a typed rule of
/// the sort. `POuter` writes the same rule in the block of another spec, `Pick`.
const TYPED_RULE: &str = r#"
namespace s5t
  import anthill.prelude.{Bool, Int64, List}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
  end

  sort Pick[T]
    rule pick(?x)
  end

  sort MPair[E]
    entity mpair(first: E, second: Colour)
  end

  sort MOuter[E]
    entity mouter(inner: MPair[E], many: List[Colour])
  end

  sort WOuter[E]
    entity wouter(inner: MPair[E], many: List[Colour])
    rule anyInner(?x: MPair[E]) :- true
    provides SortDomainFill[WOuter[E]] :- SortDomain[E] where
      rule fill(wouter(?i, ?m)) :- anyInner(?i), SortDomainFill[List[Colour]].fill(?m)
    end
  end

  sort POuter[E]
    entity pouter(inner: MPair[E], many: List[Colour])
    rule anyInner(?x: MPair[E]) :- true
    provides Pick[POuter[E]] :- SortDomain[E] where
      rule pick(pouter(?i, ?m)) :- anyInner(?i), SortDomainFill[List[Colour]].fill(?m)
    end
  end

  rule anyMO(?x: MOuter[Bool]) :- true
  rule anyWO(?x: WOuter[Bool]) :- true
  rule pickB(?x) :- Pick[POuter[Bool]].pick(?x)

  rule madeInner(?i) :- anyMO(mouter(?i, []))
  rule writtenInner(?i) :- anyWO(wouter(?i, []))
  rule pickedInner(?i: MPair[Bool]) :- pickB(pouter(?i, []))

  fact cand(1, wouter(mpair(true, red), []))
  fact cand(2, wouter(mpair(red, red), []))
  fact cand(3, wouter(mpair(false, green), [red, green]))
  fact cand(4, mouter(mpair(true, red), []))
  rule isWO(?n) :- cand(?n, ?v), SortDomain[WOuter[Bool]].check(?v)
end
"#;

/// `LBox[E]` writes its domain ON A LINE: the sort's own rule `fill`, which calls the sort's typed
/// rule `anyE`, and the line `provides SortDomainFill[LBox[E]]` with `condition` after it.
fn on_a_line(namespace: &str, condition: &str) -> String {
    format!(
        r#"
namespace {namespace}
  import anthill.prelude.{{Bool, Int64}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}

  sort Colour
    entity red
    entity green
  end

  sort LBox[E]
    entity lbox(v: E)
    rule anyE(?x: E) :- true
    rule fill(lbox(?v)) :- anyE(?v)
    provides SortDomainFill[LBox[E]]{condition}
  end

  rule anyLB(?x: LBox[Colour]) :- true
  fact cand(1, lbox(red))
  fact cand(2, lbox(7))
  rule isLB(?n) :- cand(?n, ?v), SortDomain[LBox[Colour]].check(?v)
end
"#
    )
}

/// `WBox[E]` writes its domain IN A `where` BLOCK, with `condition` on the provision and `check`
/// (a `SortDomain` block of its own, or nothing) after it. The `fill` calls the sort's typed rule
/// `anyE`.
fn in_a_block(namespace: &str, condition: &str, check: &str) -> String {
    format!(
        r#"
namespace {namespace}
  import anthill.prelude.{{Bool, Int64}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}

  sort Colour
    entity red
    entity green
  end

  sort WBox[E]
    entity wbox(v: E)
    rule anyE(?x: E) :- true
    provides SortDomainFill[WBox[E]]{condition} where
      rule fill(wbox(?v)) :- anyE(?v)
    end
{check}  end

  rule anyWB(?x: WBox[Colour]) :- true
  fact cand(1, wbox(red))
  fact cand(2, wbox(green))
  fact cand(3, wbox(7))
  rule isWB(?n) :- cand(?n, ?v), SortDomain[WBox[Colour]].check(?v)
end
"#
    )
}

/// Five sorts that write no `SortDomain`: the compiler makes the rules of each.
const MADE: &str = r#"
namespace s5m
  import anthill.prelude.{Bool, Int64, List}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
  end

  sort Box
    entity box(value: Int64)
  end

  sort Pair[E]
    entity pair(first: E, second: Colour)
  end

  sort Chain
    entity stop
    entity link(c: Colour, rest: Chain)
  end

  sort MChain[E]
    entity mstop
    entity mlink(head: E, rest: MChain[E])
  end

  sort Outer[E]
    entity outer(inner: Pair[E], many: List[Colour])
  end

  fact cand(1, link(red, link(green, stop)))
  fact cand(2, stop)
  fact cand(3, pair(true, red))
  fact cand(4, pair(red, red))
  fact cand(5, outer(pair(false, green), [red]))
  fact cand(6, outer(pair(green, green), [red]))
  fact cand(7, mlink(true, mlink(false, mstop)))
  fact cand(8, mlink(red, mlink(green, mstop)))
  fact cand(9, box(3))

  rule isChain(?n) :- cand(?n, ?v), SortDomain[Chain].check(?v)
  rule isPair(?n) :- cand(?n, ?v), SortDomain[Pair[Bool]].check(?v)
  rule isOuter(?n) :- cand(?n, ?v), SortDomain[Outer[Bool]].check(?v)
  rule isMChain(?n) :- cand(?n, ?v), SortDomain[MChain[Bool]].check(?v)
  rule isBox(?n) :- cand(?n, ?v), SortDomain[Box].check(?v)

  rule anyPair(?p: Pair[Bool]) :- true
  rule anyChain(?c: Chain) :- true
end
"#;

/// `Holder` has a field whose type leaves `Duo`'s second parameter unwritten. `viaGoal` and
/// `isDuo` write the goal at that type themselves.
const UNWRITTEN: &str = r#"
namespace s5u
  import anthill.prelude.{Bool, Int64}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Duo
    sort A = ?
    sort B = ?
    entity duo(first: A, second: B)
  end

  sort Holder
    entity holder(d: Duo[A = Bool])
  end

  rule anyHolder(?h: Holder) :- true
  rule holderHolds(1) :- anyHolder(holder(duo(true, 3)))
  rule viaGoal(?d) :- SortDomainFill[Duo[A = Bool]].fill(?d)

  fact cand(1, duo(true, 3))
  fact cand(2, duo(3, 3))
  fact cand(3, 7)
  rule isDuo(?n) :- cand(?n, ?v), SortDomain[Duo[A = Bool]].check(?v)
end
"#;

/// `MBox` has a field that holds a function with an effect; `rules` is put after `anyMBox`.
fn with_an_effect(namespace: &str, rules: &str) -> String {
    format!(
        r#"
namespace {namespace}
  import anthill.prelude.{{String}}
  import anthill.prelude.Time.{{now, Clock}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}

  sort MBox
    entity mbox(f: () -> String @ {{Clock}})
  end

  rule anyMBox(?b: MBox) :- true
{rules}end
"#
    )
}

/// A program for a load with no standard library: `SortDomain` is not declared there.
const BARE: &str = r#"
namespace s5n
  sort Colour
    entity red
    entity green
  end

  sort Two
    entity two(a: Colour, b: Colour)
  end

  rule anyT(?x: Two) :- true
  rule twoHolds(1) :- anyT(two(red, green))
end
"#;

const FOUR_PAIRS: [&str; 4] = [
    "mpair(first: true, second: red)",
    "mpair(first: true, second: green)",
    "mpair(first: false, second: red)",
    "mpair(first: false, second: green)",
];

/// A TYPED RULE THAT A `where` BLOCK CALLS IS HANDED THE PROVIDER OF THE PARAMETER. `WOuter`'s
/// `fill` calls `anyInner(?i)`, whose column is `MPair[E]`; the call reads the provider that the
/// provision's condition gives for `E`. The four pairs, as the sort that writes no domain gives
/// them, and as the same rule gives them from the block of another spec — which answered so
/// before the step too, and is the control. FAILS under [W]: `writtenInner(?i)` has no answer.
/// And under [Y]: the first goal, where the row stops, gives the two pairs that hold `red`.
#[test]
fn a_typed_rule_called_from_a_where_block_is_handed_the_parameters_provider() {
    let mut kb = load_kb_with(TYPED_RULE);
    assert_eq!(all(&mut kb, "s5t.pickedInner(?i)"), FOUR_PAIRS, "the control: another spec's block");
    assert_eq!(all(&mut kb, "s5t.madeInner(?i)"), FOUR_PAIRS, "the control: the sort that writes no domain");
    assert_eq!(all(&mut kb, "s5t.writtenInner(?i)"), FOUR_PAIRS);
}

/// THE `check` COPIED FROM THAT `fill` IS HANDED IT TOO. Of the four candidates, the first and
/// the third are a `WOuter[Bool]`; the second holds a pair of two colours; the fourth is of
/// another sort. FAILS under [W]: no answer. And under [Y]: the first alone, the third holds
/// `green`.
#[test]
fn the_check_copied_from_that_fill_is_handed_it_too() {
    let mut kb = load_kb_with(TYPED_RULE);
    assert_eq!(all(&mut kb, "s5t.isWO(?n)"), ["1", "3"]);
}

/// A DOMAIN WRITTEN ON A LINE READS THE CONDITION OF ITS LINE: `provides SortDomainFill[LBox[E]] :-
/// SortDomain[E]`, and the sort's own `fill` calls `anyE(?v)`, whose column is `E`. Before the
/// step each answer here was "not decided" (MEASURED 2026-12-24: one answer with a goal left
/// over, for `anyLB(?x)` and for `isLB(?n)` twice). FAILS under [W]: `anyLB(?x)` has no answer.
#[test]
fn a_domain_written_on_a_line_reads_its_condition() {
    let mut kb = load_kb_with(&on_a_line("s5l1", " :- SortDomain[E]"));
    assert_eq!(all(&mut kb, "s5l1.anyLB(?x)"), ["lbox(v: red)", "lbox(v: green)"]);
    assert_eq!(all(&mut kb, "s5l1.isLB(?n)"), ["1"]);
}

/// A `check` THAT THE BLOCK WRITES READS THE CONDITION TOO: it holds of `wbox(red)` alone, by its
/// own goal `?v <=> red()`; `fill` gives both colours. Before the step `anyWB(?x)` had no answer
/// (MEASURED 2026-12-24). FAILS under [W]: `anyWB(?x)` has no answer.
#[test]
fn a_check_that_the_block_writes_reads_the_condition() {
    let check = "    provides SortDomain[WBox[E]] :- SortDomain[E] where
      rule check(wbox(?v)) :- anyE(?v), ?v <=> red()
    end
";
    let mut kb = load_kb_with(&in_a_block("s5b3", " :- SortDomain[E]", check));
    assert_eq!(all(&mut kb, "s5b3.anyWB(?x)"), ["wbox(v: red)", "wbox(v: green)"]);
    assert_eq!(all(&mut kb, "s5b3.isWB(?n)"), ["1"]);
}

/// WHERE THE PROVISION STATES NO CONDITION, THE RULE IS REFUSED AT LOAD, ONCE, NAMING THE
/// CONDITION TO WRITE — on a line and in a block. The same rule of another spec's block was
/// refused so before the step; a domain's loaded, and every answer was "not decided" (MEASURED
/// 2026-12-24). ONE line: the `check` copied from the `fill`, and the clause in front of the
/// cases, hold the same goal and are not judged again. FAILS under [J]: three lines.
#[test]
fn with_no_condition_to_read_the_rule_is_refused_once_naming_it() {
    for (source, sort) in [(on_a_line("s5l2", ""), "LBox"), (in_a_block("s5b2", "", ""), "WBox")] {
        let errs = load_errors_of(&source);
        assert_eq!(errs.len(), 1, "{sort}: one fault, one refusal: {errs:#?}");
        assert_refused_naming(
            &errs,
            &[
                "fill.head",
                &format!("a condition `SortDomain[T = E]` on `{sort}`'s provision of `SortDomainFill`"),
                "write `:- SortDomain[T = E]` on the provision",
            ],
            "the refusal names the condition that is missing",
        );
    }
}

/// What a field goal of a rule that the compiler makes is handed, read off the stored clause.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
enum Handed {
    /// A provider that the load built.
    BuiltAtLoad,
    /// A part of the provider that the clause itself was handed.
    APart,
    /// The provider that the clause itself was handed, at the sort's own type.
    Own,
    /// The field's type: the provider is built from it when the goal runs.
    TheType,
}

/// The first argument of the printed goal `goal`.
fn first_argument(goal: &str) -> &str {
    let open = goal.find('(').expect("an application");
    let rest = &goal[open + 1..];
    let mut depth = 0usize;
    for (i, c) in rest.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' if depth == 0 => return &rest[..i],
            ')' | ']' => depth -= 1,
            ',' if depth == 0 => return &rest[..i],
            _ => {}
        }
    }
    rest
}

/// Every field goal of the `fill` clauses and the `check` cases that the compiler made in `kb` —
/// the standard library's too — with the printed head of its clause and what it is handed.
fn field_goals_of_the_compilers_rules(kb: &KnowledgeBase) -> Vec<(String, String, Handed)> {
    let printer = TermPrinter::new(kb);
    let mut out = Vec::new();
    for rid in kb.live_rule_ids() {
        let head = printer.print_value(kb.rule_head_value(rid));
        if !(head.starts_with("__fill(") || head.starts_with("checkCase(")) {
            continue;
        }
        for goal in kb.rule_body_nodes(rid) {
            let text = printer.print_occurrence(goal);
            if !(text.starts_with("apply_domain(") || text.starts_with("apply_check(")) {
                continue;
            }
            let argument = first_argument(&text);
            let handed = if argument.starts_with("Dictionary(") {
                Handed::BuiltAtLoad
            } else if argument.starts_with("__domain_sub(") {
                Handed::APart
            } else if argument.starts_with('?') {
                Handed::Own
            } else {
                Handed::TheType
            };
            out.push((head.clone(), text, handed));
        }
    }
    out
}

/// NO RULE THAT THE COMPILER MAKES HANDS A TYPE: each field goal is handed a provider built at
/// load, a part of the provider the clause was handed, or that provider itself. Over the standard
/// library and [`MADE`] together. The three kinds each occur, so the row reads the clauses it
/// means to; and `Box`'s one goal is named, a provider of `Int64`. FAILS under [P].
/// Before the step 179 of the standard library's 194 field goals of `fill` handed a type.
#[test]
fn no_rule_that_the_compiler_makes_hands_a_type() {
    let kb = load_kb_with(MADE);
    let goals = field_goals_of_the_compilers_rules(&kb);
    let types: Vec<&(String, String, Handed)> = goals.iter().filter(|(_, _, h)| *h == Handed::TheType).collect();
    assert!(types.is_empty(), "a field goal is handed a type: {types:#?}");
    for kind in [Handed::BuiltAtLoad, Handed::APart, Handed::Own] {
        let n = goals.iter().filter(|(_, _, h)| *h == kind).count();
        assert!(n > 0, "the control: a goal handed {kind:?} is among the {} read", goals.len());
    }
    let of_box: Vec<&str> = goals
        .iter()
        .filter(|(head, _, _)| head == "__fill(box(value: ?#0))")
        .map(|(_, goal, _)| goal.as_str())
        .collect();
    assert_eq!(of_box, ["apply_domain(Dictionary(impl: Int64), ?#0)"]);
}

/// THE COMPILER'S `check` TESTS WHAT ITS `fill` GIVES — a copy of the `fill` rules now. A sort
/// with no parameter, one that recurs, one with a parameter, one that recurs over its parameter
/// (the copy's call of the sort's own rule is a call of `check`), and one whose field is a pair
/// over its parameter. Each holds of the candidates of its type and of no other. The first six
/// values of `Chain` are in the order of their size, and `Pair[Bool]` has its four values. Every
/// answer is the answer of the build before the step (MEASURED 2026-12-24). FAILS under [X],
/// as every row that loads the standard library does, and under [Y]: `isChain(?n)` answers `2`
/// alone.
#[test]
fn the_compilers_check_tests_what_its_fill_gives() {
    let mut kb = load_kb_with(MADE);
    assert_eq!(all(&mut kb, "s5m.isChain(?n)"), ["1", "2"]);
    assert_eq!(all(&mut kb, "s5m.isPair(?n)"), ["3"]);
    assert_eq!(all(&mut kb, "s5m.isOuter(?n)"), ["5"]);
    assert_eq!(all(&mut kb, "s5m.isMChain(?n)"), ["7"]);
    assert_eq!(all(&mut kb, "s5m.isBox(?n)"), ["9"]);
    assert_eq!(
        all(&mut kb, "s5m.anyPair(?p)"),
        [
            "pair(first: true, second: red)",
            "pair(first: true, second: green)",
            "pair(first: false, second: red)",
            "pair(first: false, second: green)",
        ]
    );
    assert_eq!(
        first(&mut kb, "s5m.anyChain(?c)", 6),
        [
            "stop",
            "link(c: red, rest: stop)",
            "link(c: green, rest: stop)",
            "link(c: red, rest: link(c: red, rest: stop))",
            "link(c: green, rest: link(c: red, rest: stop))",
            "link(c: red, rest: link(c: green, rest: stop))",
        ]
    );
}

/// A FIELD TYPE THAT LEAVES A PARAMETER UNWRITTEN IS READ: `holder(d: Duo[A = Bool])`. The
/// compiler's rule for `Holder` holds the goal `SortDomainFill[Duo[A = Bool]].fill(?d)`; its provider
/// is built at load, and holds a mark at the parameter that is not written. A value given there
/// holds at any type (`holderHolds`), and a part with no value stays open: each of the two answers
/// of `anyHolder(?h)` is one that is not decided, as before the step (MEASURED 2026-12-24).
///
/// A PROGRAM MAY WRITE THE SAME GOAL NOW, in `fill` and in `check`: `viaGoal(?d)` has the same two
/// answers, and `isDuo(?n)` holds of `duo(true, 3)` alone. Before the step the load refused both
/// goals, "a sort's type bracket … is not read". FAILS under [U]: the load is refused.
#[test]
fn a_field_type_that_leaves_a_parameter_unwritten_is_read() {
    let mut kb = load_kb_with(UNWRITTEN);
    assert_eq!(all(&mut kb, "s5u.holderHolds(?n)"), ["1"]);
    for (pattern, shown) in [("s5u.anyHolder(?h)", "holder(d: duo(first: "), ("s5u.viaGoal(?d)", "duo(first: ")] {
        let rows = shown_pattern_rows(&mut kb, pattern);
        assert_eq!(rows.len(), 2, "{pattern}: one answer for each boolean: {rows:?}");
        for (bool_value, (row, definite)) in ["true", "false"].iter().zip(&rows) {
            assert!(row.starts_with(&format!("{shown}{bool_value}, second: ")), "{pattern}: {row}");
            assert!(!definite, "{pattern}: `{row}` leaves its second part open, and is not decided");
        }
    }
    assert_eq!(all(&mut kb, "s5u.isDuo(?n)"), ["1"]);
}

/// A FIELD THAT HOLDS A FUNCTION WITH AN EFFECT KEEPS ITS DOMAIN: `mbox(f: () -> String @
/// {Clock})` loads, and `anyMBox(?b)` has its one answer, not decided, as before the step. The
/// compiler's rule for `MBox` hands `?f` to the domain of the function's type, and is not asked
/// whether it hands a function with an effect to a rule. FAILS under [E]: the load is refused.
///
/// THE CONTROL, which passes either way, and is NOT DECIDED: a program that writes the same goal
/// in a rule of its own is refused, on the build before the step too (MEASURED 2026-12-24). So a
/// program cannot write the rule that the compiler makes for this sort.
#[test]
fn a_field_that_holds_a_function_with_an_effect_keeps_its_domain() {
    let source = with_an_effect("s5e", "");
    assert_eq!(load_errors_of(&source), Vec::<String>::new());
    let mut kb = load_kb_with(&source);
    assert_eq!(pattern_answer_counts(&mut kb, "s5e.anyMBox(?b)"), (0, 1));

    let by_hand = "  rule byHand(mbox(?f)) :- SortDomainFill[() -> String @ {Clock}].fill(?f)\n";
    assert_refused_naming(
        &load_errors_of(&with_an_effect("s5e2", by_hand)),
        &["byHand.body", "a function handed to `anthill.reflect.SortDomainFill.fill`", "Clock"],
        "the same goal in a program's own rule is refused",
    );
}

/// WHERE `SortDomain` IS NOT DECLARED, A SORT WITH A FIELD HAS NO DOMAIN: the compiler's rule for
/// it is a goal of `SortDomain`, which cannot be written there. The load with no standard library
/// goes through, and a typed column holds a value given to it, as before the step (MEASURED
/// 2026-12-24: such a column never reached the compiler's rules there). FAILS under [D]:
/// the load panics.
#[test]
fn where_sort_domain_is_not_declared_a_sort_with_a_field_has_no_domain() {
    let mut kb = load_kb_bare(&[BARE]);
    assert_eq!(pattern_answer_counts(&mut kb, "s5n.twoHolds(?n)"), (1, 1));
}

/// A sort with a field, a sort with none, and a rule that leaves its argument open.
const NO_TYPER: &str = r#"
namespace s5w
  import anthill.prelude.{Bool}

  sort Colour
    entity red
    entity green
  end

  sort Box
    entity box(c: Colour, n: Bool)
  end

  rule open(?x) :- true
  fact cand(1, box(red, true))
end
"#;

/// The answers of the query `pattern`, as shown, and the errors the search recorded.
fn answers_and_errors(kb: &mut KnowledgeBase, pattern: &str) -> (Vec<(String, bool)>, Vec<String>) {
    let goal = crate::common::query_pattern_term(kb, pattern);
    let (_, stats) = kb.resolve_typed_with_stats(&goal, &anthill_core::kb::resolve::ResolveConfig::default());
    let errors = stats.errors.iter().map(|e| e.message.clone()).collect();
    (shown_pattern_rows(kb, pattern), errors)
}

/// IN A LOAD MADE WITHOUT THE TYPER, A RULE THAT THE COMPILER MADE FOR A SORT WITH A FIELD IS
/// NOT READ, AND THE SEARCH SAYS SO. The compiler writes each field as a goal
/// `SortDomainFill[T = F].fill(?v)`, which runs once the typer has read it. Unread, it is a goal of
/// `SortDomain`'s own `fill`, which has no clause: MEASURED 2026-12-25 before the search said so,
/// `open(?b: Box)` answered `[]`, definite, and `cand(?n, ?v: Box)` the same — a sort with no
/// value, in silence (found by `/code-review`). Now neither is a definite "no": the search
/// records an error that names the sort.
///
/// NOT THE RECIPE, BY NAME: the subject is a load with `run_typer: false`.
///
/// FAILS under [N]. THE CONTROLS, which pass either way by design: the typed load gives the four
/// boxes, and a sort with no field answers in the load without the typer, its rules being facts.
#[test]
fn in_a_load_without_the_typer_a_made_rule_is_said_to_be_unread() {
    let mut typed = load_kb_with(NO_TYPER);
    assert_eq!(all(&mut typed, "s5w.open(?b: s5w.Box)").len(), 4);
    assert_eq!(all(&mut typed, "s5w.cand(?n, ?v: s5w.Box)"), ["box(c: red, n: true)"]);

    let mut kb = crate::common::try_load_kb_untyped_with(NO_TYPER).expect("the load without the typer goes through");
    assert_eq!(all(&mut kb, "s5w.open(?b: s5w.Colour)"), ["red", "green"]);
    for pattern in ["s5w.open(?b: s5w.Box)", "s5w.cand(?n, ?v: s5w.Box)"] {
        let (rows, errors) = answers_and_errors(&mut kb, pattern);
        assert!(rows.iter().all(|(_, definite)| !definite), "{pattern}: no definite answer: {rows:?}");
        assert!(
            errors.iter().any(|e| e.contains("s5w.Box") && e.contains("no typer run has read")),
            "{pattern}: the search says the rules of `Box` are unread: {errors:?} (answers {rows:?})"
        );
    }
}

/// A list of colours, a list of integers and a colour, and an optional list.
const NO_ARGUMENT: &str = r#"
namespace s5a
  import anthill.prelude.{Int64, List, Option}
  import anthill.prelude.Option.{some}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
  end

  fact cand(1, [red, green])
  fact cand(2, [1, 2])
  fact cand(3, red)
  fact cand(4, some([red]))
  rule isList(?n) :- cand(?n, ?v), SortDomain[List].check(?v)
  rule isOptionalList(?n) :- cand(?n, ?v), SortDomain[Option[List]].check(?v)
  rule anyList(?l) :- SortDomainFill[List].fill(?l)
end
"#;

/// A `SortDomain` GOAL AT A SORT WRITTEN WITH NO TYPE ARGUMENT IS READ AS ONE THAT LEAVES EVERY
/// PARAMETER UNWRITTEN: `SortDomain[List].check(?v)` holds of a list of any elements, and
/// `SortDomainFill[List].fill(?l)` gives the empty list and then lists whose elements are not decided
/// (kernel-language §5.3: "A condition at a type nothing fixes holds for a bound value, at some
/// type, and binds nothing"). It is the reading of `Duo[A = Bool]`
/// ([`a_field_type_that_leaves_a_parameter_unwritten_is_read`]) with no parameter written.
/// Before the step the load refused each of the three goals, "a sort's type bracket … is not
/// read"; the step admitted them with the goal at `Duo[A = Bool]`, and this row is what holds
/// their answers (found by `/code-review`). NOT DECIDED: a FIELD of such a type still gives its
/// sort no domain (WI-743), so the compiler writes no such goal. FAILS under [U]: the load is
/// refused.
#[test]
fn a_goal_at_a_sort_with_no_type_argument_leaves_every_parameter_unwritten() {
    let mut kb = load_kb_with(NO_ARGUMENT);
    assert_eq!(all(&mut kb, "s5a.isList(?n)"), ["1", "2"]);
    assert_eq!(all(&mut kb, "s5a.isOptionalList(?n)"), ["4"]);
    let rows = crate::common::first_pattern_unary(&mut kb, "s5a.anyList(?l)", 3);
    assert_eq!(rows.len(), 3, "{rows:?}");
}
