//! WI-20261127-V69PS, proposal 077 stage S4, step 6, parts 1 and 2 — THE SEARCH TREATS EVERY
//! `fill` ALIKE (`docs/design/077-s4-plan.md`, question 10, answered 2026-12-25: way 1; section
//! 12.2 for the plan and section 13 for the step as built).
//!
//! **A SORT'S `fill` GIVES ITS VALUES IN THE ORDER OF SIZE, WHOEVER WROTE ITS RULES**: the rules
//! that the compiler adds for a sort that writes no `SortDomain`, the rules that a program writes
//! in a `where` block, and the sort's own rule that a `provides` line takes. The size of a value
//! is how many constructors with fields its `fill` built. What counts is read off a rule's HEAD,
//! as proposal 076 decides (open question 12, 2026-11-28): "A clause of a fair relation spends one
//! unit when its head binds an unbound variable of the goal to a constructor of a sort that has at
//! least one field."
//!
//! BEFORE (MEASURED 2026-12-25 on the build before the step, the program [`EVERY_FILL`], which is
//! `docs/measurements/077-s4/step6/every-fill-alike.anthill`): only the rules that the compiler
//! adds counted. `WTree` writes the very rules that the compiler adds for `MTree`, and its fourth
//! value was `wnode(wleaf, wnode(wleaf, wnode(wleaf, wleaf)))`, where `MTree`'s is
//! `mnode(mnode(mleaf, mleaf), mleaf)`: the left field of a `WTree` never left `wleaf`.
//!
//! The search asked "is this a `fill` that the compiler made" in four places, and each asks "is
//! this the `fill` of a sort" now (`KnowledgeBase::is_fill_relation`):
//!
//!  1. which rules count for the size (`resolve`'s `is_fielded_fill_case_uncached`);
//!  2. the order in which the rules are tried, which is the order written — an ordinary relation
//!     has its facts tried first (`KnowledgeBase::query_view_keyed`);
//!  3. a block's read of its own provider, which runs as no goal once the provider is handed
//!     (`resolve`'s `domain_case_read_position`);
//!  4. whether a `fill` goal opens rounds, which is read off the rules now and was read off the
//!     table of domains (`resolve`'s `SearchStream::fill_opens_rounds`).
//!
//! WHAT IT COSTS, MEASURED 2026-12-25 (the steps of the search): the first 40 trees take 836 steps
//! in the order of size, for `MTree` and for `WTree`; `WTree`'s took 282 before, in the order of
//! its rules. A round asks the `fill` again from the start (plan, question 10, "What it costs").
//!
//! BACK-OUTS, measured 2026-12-25, each a temporary mutation of one file in one build, over the
//! tests of the domains (`wi_v69ps_`, `wi743`, `wi_5tk6b`, `wi_dapcn_s35d`, `wi_yr3n7`,
//! `wi_yfd7f`, `wi_rah0z`, `wi_shed7`, `wi_09e6m`, `wi_80zv8`, `wi_hwd8a`): the 519 that stood
//! that day, and [A] over the 522 after the step's first repairs. All pass with no mutation. Each
//! row names the axes that fail it, and passes under every axis it does not name. A row stops at
//! its first difference, so a figure here is the first that the run shows.
//!
//! | axis | the mutation | what it moves |
//! |---|---|---|
//! | [F] | place 1 counts only for a `fill` that the compiler made (`is_made_domain_case_relation` beside `is_fill_relation`) | 5 rows. `WTree`'s and `LTree`'s fourth value is the tree of three nodes on the right; `WTwo` gives `wtwo(wdot(red), wdot(red))` first; the built `WBox` takes 19 steps for `MBox`'s 23; the tree that a rule reached from `fill` gives is out of order; and in `wi_v69ps_provision_rule_members_test` a block's list gives three lists of `red` before the first with `green` |
//! | [O] | place 2 keeps the order written only for the rules of a `fill` that the compiler made | 1 row. `WTwo`'s second value is `wtwo(wnone, wdot(red))` for `MTwo`'s `mtwo(mdot(red), mnone)`: the fact `fill(wnone)` is tried before the rule written above it |
//! | [R] | place 3 asks `is_made_domain_case_relation`: only the compiler's block runs its own read as no goal | 1 row. One step more for a `WBox` that is built: 24 for 23 |
//! | [A] | place 4 opens rounds for every `fill`, one of facts alone too | 1 row. `anyColour(?c)` takes 15 steps for 12 |
//! | [B] | place 4 opens rounds for every `fill` that a program writes, as the table of domains said before the step | 1 row. `anyWColour(?c)` takes 15 steps for `anyColour(?c)`'s 12 |
//! | [C] | place 1 counts a head that is any term with arguments, where it counts a constructor's | none: no row tells the two apart, and every row passes either way |
//! | [T] | part 1: the copy of a rule that `fill` reaches is not recorded as code of the sort's `check` (`KnowledgeBase::record_domain_check_twin`) | 1 row. The copy's typed column is filled as any typed column is: `isK(?n)` of [`REACHED`] takes 122 steps for 84; no answer moves |
//! | [K] | part 1: filing a rule member does not write the way back from its relation to it (`KnowledgeBase::record_rule_member`) | 22 rows, four of them here (the order of size, the order inside a size, the value given in a body, the rule reached from `fill`): no relation is known as the `fill` of a sort. The cost row passes, both sides moving alike |

use super::wi_v69ps_s4_goal_over_parameter_test::{all, first};
use crate::common::{load_kb_with, query_pattern_term};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::KnowledgeBase;

/// Each sort whose name starts with `W` writes, in a `where` block, the rules that the compiler
/// adds for the sort beside it whose name starts with `M`, which writes no `SortDomain`. `LTree`
/// writes them as the sort's own rule `fill`, with a `provides` line. `BTree` gives its value in
/// the body of its rules.
const EVERY_FILL: &str = r#"
namespace s6e
  import anthill.prelude.{Bool, Int64, List}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
  end

  -- the same two values, written as the rules of a SortDomain
  sort WColour
    entity wred
    entity wgreen
    provides SortDomainFill[WColour] where
      rule fill(wred) :- true
      rule fill(wgreen) :- true
    end
  end

  -- MTree writes no SortDomain: the compiler adds the rules
  sort MTree
    entity mleaf
    entity mnode(left: MTree, right: MTree)
  end

  -- WTree writes the rules that the compiler adds for MTree
  sort WTree
    entity wleaf
    entity wnode(left: WTree, right: WTree)
    provides SortDomainFill[WTree] where
      rule fill(wleaf) :- true
      rule fill(wnode(?x, ?y)) :- SortDomainFill[WTree].fill(?x), SortDomainFill[WTree].fill(?y)
    end
  end

  -- LTree writes the same rules as the sort's own rule `fill`, with a `provides` line
  sort LTree
    entity lleaf
    entity lnode(left: LTree, right: LTree)
    rule fill(lleaf) :- true
    rule fill(lnode(?x, ?y)) :- SortDomainFill[LTree].fill(?x), SortDomainFill[LTree].fill(?y)
    provides SortDomainFill[LTree]
  end

  -- BTree gives the value in the BODY of its rules
  sort BTree
    entity bleaf
    entity bnode(left: BTree, right: BTree)
    provides SortDomainFill[BTree] where
      rule fill(?t) :- ?t <=> bleaf
      rule fill(?t) :- ?t <=> bnode(?x, ?y), SortDomainFill[BTree].fill(?x), SortDomainFill[BTree].fill(?y)
    end
  end

  -- a constructor with a field is declared BEFORE one with none
  sort MShape
    entity mdot(c: Colour)
    entity mnone
  end
  sort MTwo
    entity mtwo(a: MShape, b: MShape)
  end
  sort WShape
    entity wdot(c: Colour)
    entity wnone
    provides SortDomainFill[WShape] where
      rule fill(wdot(?c)) :- SortDomainFill[Colour].fill(?c)
      rule fill(wnone) :- true
    end
  end
  sort WTwo
    entity wtwo(a: WShape, b: WShape)
    provides SortDomainFill[WTwo] where
      rule fill(wtwo(?a, ?b)) :- SortDomainFill[WShape].fill(?a), SortDomainFill[WShape].fill(?b)
    end
  end

  -- a sort with a type parameter
  sort MBox[E]
    entity mbox(v: E)
  end
  sort WBox[E]
    entity wbox(v: E)
    provides SortDomainFill[WBox[E]] :- SortDomainFill[E] where
      rule fill(wbox(?v)) :- SortDomainFill[E].fill(?v)
    end
  end

  rule anyColour(?c: Colour) :- true
  rule anyWColour(?c: WColour) :- true
  rule anyMTree(?t: MTree) :- true
  rule anyWTree(?t: WTree) :- true
  rule anyLTree(?t: LTree) :- true
  rule anyBTree(?t: BTree) :- true
  rule anyMTwo(?t: MTwo) :- true
  rule anyWTwo(?t: WTwo) :- true
  rule anyMBox(?b: MBox[Colour]) :- true
  rule anyWBox(?b: WBox[Colour]) :- true
  rule anyMBoxes(?l: List[MBox[Colour]]) :- true
  rule anyWBoxes(?l: List[WBox[Colour]]) :- true
end
"#;

/// The values `shown`, with each name of `renamed` replaced by the name beside it.
fn renamed(shown: Vec<String>, names: &[(&str, &str)]) -> Vec<String> {
    shown
        .into_iter()
        .map(|v| names.iter().fold(v, |v, (from, to)| v.replace(from, to)))
        .collect()
}

/// How many steps the search of `pattern` takes for its first `max_solutions` answers (0: all of
/// them), each of them definite.
fn steps(kb: &mut KnowledgeBase, pattern: &str, max_solutions: usize) -> u64 {
    let goal = query_pattern_term(kb, pattern);
    let config = ResolveConfig {
        max_solutions,
        ..ResolveConfig::default()
    };
    let (solutions, stats) = kb.resolve_typed_with_stats(&goal, &config);
    assert!(!stats.truncated, "`{pattern}` was truncated: {stats:?}");
    assert!(!solutions.is_empty(), "`{pattern}` has an answer");
    assert!(solutions.iter().all(|s| s.is_definite()), "`{pattern}`: every answer is definite");
    stats.steps
}

/// The first six trees in the order of size, as `MTree` names them.
const TREES_BY_SIZE: [&str; 6] = [
    "mleaf",
    "mnode(left: mleaf, right: mleaf)",
    "mnode(left: mleaf, right: mnode(left: mleaf, right: mleaf))",
    "mnode(left: mnode(left: mleaf, right: mleaf), right: mleaf)",
    "mnode(left: mleaf, right: mnode(left: mleaf, right: mnode(left: mleaf, right: mleaf)))",
    "mnode(left: mleaf, right: mnode(left: mnode(left: mleaf, right: mleaf), right: mleaf))",
];

/// A PROGRAM'S `fill` GIVES ITS VALUES IN THE ORDER OF SIZE. `WTree` writes its rules in a
/// `where` block and `LTree` as the sort's own rule; each gives the trees that `MTree`, which
/// writes no `SortDomain`, gives, in the same order. The sort's own rule gives them in that order
/// when a goal calls it by its own name too: its two fields are generated in one round.
///
/// The assertion on `MTree` is THE CONTROL: it holds under every axis, and on the build before the
/// step. The other three FAIL under [F], where the fourth tree has its three nodes on the right.
#[test]
fn a_programs_fill_gives_its_values_in_the_order_of_size() {
    let mut kb = load_kb_with(EVERY_FILL);
    assert_eq!(first(&mut kb, "s6e.anyMTree(?t)", 6), TREES_BY_SIZE, "the compiler's rules");
    assert_eq!(
        renamed(first(&mut kb, "s6e.anyWTree(?t)", 6), &[("wleaf", "mleaf"), ("wnode", "mnode")]),
        TREES_BY_SIZE,
        "the same rules, written in a `where` block",
    );
    assert_eq!(
        renamed(first(&mut kb, "s6e.anyLTree(?t)", 6), &[("lleaf", "mleaf"), ("lnode", "mnode")]),
        TREES_BY_SIZE,
        "the same rules, written as the sort's own rule",
    );
    assert_eq!(
        renamed(first(&mut kb, "s6e.LTree.fill(?t)", 6), &[("lleaf", "mleaf"), ("lnode", "mnode")]),
        TREES_BY_SIZE,
        "the sort's own rule, called by its name",
    );
}

/// INSIDE ONE SIZE THE RULES ARE TRIED IN THE ORDER WRITTEN, for a program's rules as for the
/// compiler's. `MShape` declares its constructor with a field before the one with none, so the
/// compiler's rule for `mdot` stands before the fact for `mnone`, and `WShape` writes its rules
/// in that order. A pair of two shapes shows the order: both pairs of size two with one `dot`
/// have the `dot` on the left first.
///
/// The assertion on `MTwo` is THE CONTROL: it holds under every axis. The assertion on `WTwo`
/// FAILS under [O], where the fact `fill(wnone)` is tried first and the second pair is
/// `wtwo(wnone, wdot(red))`, and under [F], where no rule of `WTwo` or `WShape` counts and the
/// first pair is `wtwo(wdot(red), wdot(red))`.
#[test]
fn inside_one_size_a_programs_rules_are_tried_in_the_order_written() {
    let mut kb = load_kb_with(EVERY_FILL);
    let pairs = [
        "mtwo(a: mnone, b: mnone)",
        "mtwo(a: mdot(c: red), b: mnone)",
        "mtwo(a: mdot(c: green), b: mnone)",
        "mtwo(a: mnone, b: mdot(c: red))",
        "mtwo(a: mnone, b: mdot(c: green))",
        "mtwo(a: mdot(c: red), b: mdot(c: red))",
        "mtwo(a: mdot(c: red), b: mdot(c: green))",
        "mtwo(a: mdot(c: green), b: mdot(c: red))",
        "mtwo(a: mdot(c: green), b: mdot(c: green))",
    ];
    assert_eq!(all(&mut kb, "s6e.anyMTwo(?t)"), pairs, "the compiler's rules");
    assert_eq!(
        renamed(all(&mut kb, "s6e.anyWTwo(?t)"), &[("wtwo", "mtwo"), ("wdot", "mdot"), ("wnone", "mnone")]),
        pairs,
        "the same rules, written in a `where` block",
    );
}

/// A RULE THAT GIVES ITS VALUE IN ITS BODY COUNTS NOTHING, and its values come in the order of
/// its rules: `BTree`'s fourth tree has its three nodes on the right. It is the limit that
/// proposal 076 writes (open question 12): "That is the author's to write otherwise …; it is
/// documented, not detected."
///
/// Passes under every axis of part 2, and on the build before the step, BY DESIGN: the step does
/// not move it. It is here so that a change of what counts is seen. (It FAILS under [K], as every
/// row that asks a written `fill` does: no relation is then known as a sort's `fill`.)
#[test]
fn a_rule_that_gives_its_value_in_its_body_counts_nothing() {
    let mut kb = load_kb_with(EVERY_FILL);
    assert_eq!(
        first(&mut kb, "s6e.anyBTree(?t)", 4),
        [
            "bleaf",
            "bnode(left: bleaf, right: bleaf)",
            "bnode(left: bleaf, right: bnode(left: bleaf, right: bleaf))",
            "bnode(left: bleaf, right: bnode(left: bleaf, right: bnode(left: bleaf, right: bleaf)))",
        ],
    );
}

/// A PROGRAM'S RULES COST THE STEPS THAT THE COMPILER'S RULES COST, value for value: the two
/// colours; a box over the sort's parameter, built and checked, and a list of one, two and four
/// of them; the nine pairs of shapes; the first 10 and the first 40 trees.
///
/// FAILS under [B] at the colours (15 steps for 12), under [R] at the built box (24 for 23, one
/// step more for the box), and under [F] at the built box (19 for 23): there the program's rules
/// are cheaper, because they are not asked by size. The loop stops at its first difference.
#[test]
fn a_programs_rules_cost_the_steps_that_the_compilers_rules_cost() {
    let mut kb = load_kb_with(EVERY_FILL);
    let red = "s6e.Colour.red";
    let green = "s6e.Colour.green";
    let boxes = |ctor: &str, n: usize| -> String {
        let colours = [red, green];
        let items: Vec<String> = (0..n).map(|i| format!("{ctor}({})", colours[i % 2])).collect();
        format!("[{}]", items.join(", "))
    };
    let mut rows: Vec<(String, String, usize)> = vec![
        ("s6e.anyColour(?c)".into(), "s6e.anyWColour(?c)".into(), 0),
        ("s6e.anyMBox(?b)".into(), "s6e.anyWBox(?b)".into(), 0),
        (format!("s6e.anyMBox(s6e.MBox.mbox({red}))"), format!("s6e.anyWBox(s6e.WBox.wbox({red}))"), 0),
        ("s6e.anyMTwo(?t)".into(), "s6e.anyWTwo(?t)".into(), 0),
        ("s6e.anyMTree(?t)".into(), "s6e.anyWTree(?t)".into(), 10),
        ("s6e.anyMTree(?t)".into(), "s6e.anyWTree(?t)".into(), 40),
        ("s6e.anyMTree(?t)".into(), "s6e.anyLTree(?t)".into(), 40),
    ];
    for n in [1, 2, 4] {
        rows.push((
            format!("s6e.anyMBoxes({})", boxes("s6e.MBox.mbox", n)),
            format!("s6e.anyWBoxes({})", boxes("s6e.WBox.wbox", n)),
            0,
        ));
    }
    for (made, written, k) in rows {
        let (m, w) = (steps(&mut kb, &made, k), steps(&mut kb, &written, k));
        assert_eq!(w, m, "`{written}` takes {w} steps and `{made}` takes {m} (the first {k} answers; 0: all)");
    }
    // A `fill` of facts alone opens no round, the compiler's and the program's alike. The rows
    // above compare the two with each other, so they pass where BOTH open one: this is the
    // absolute figure: 9 since a typed column has no goal in front of the body (proposal 060; 12
    // before, and 15 under [A] then).
    assert_eq!(steps(&mut kb, "s6e.anyColour(?c)", 0), 9, "a `fill` of two facts opens no round");
}

/// `KTree` writes its `fill` as the sort's own rule, through `sub`, a typed rule of the sort that
/// calls `fill` back.
const REACHED: &str = r#"
namespace s6k
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort KTree
    entity kleaf
    entity knode(left: KTree, right: KTree)
    provides SortDomainFill[KTree]
    rule fill(kleaf) :- true
    rule fill(knode(?x, ?y)) :- sub(?x), sub(?y)
    rule sub(?t: KTree) :- fill(?t)
  end

  rule anyKTree(?t: KTree) :- true
  fact cand(1, knode(kleaf, kleaf))
  fact cand(2, 7)
  fact cand(3, knode(kleaf, knode(kleaf, kleaf)))
  rule isK(?n) :- cand(?n, ?v), SortDomain[KTree].check(?v, [], ?)
end
"#;

/// A RULE THAT `fill` CALLS, AND THAT CALLS `fill` BACK, IS COPIED INTO THE SORT'S `check`, AND THE
/// COPY IS THE DOMAIN'S OWN CODE (part 1: the copy's relation is found from the table of rule
/// members, where a second table held it). `KTree`'s `check` is derived from its `fill`, and
/// `sub`'s copy calls `check` where `sub` calls `fill`: the two trees pass and `7` does not. The
/// values come in the order of size through `sub` too (FAILS under [F]: the fourth is the tree of
/// three nodes on the right).
///
/// The copy keeps `sub`'s typed column, and that column is not filled a second time, the copy
/// being a part of the domain: 56 steps for the three candidates (MEASURED 2027-01-01, with proposal
/// 060's rewrite and no kernel test of `sub`'s column; 60 before the rewrite, and 84 before `check` had three parameters, where 122 was the
/// number with the column filled, [T]).
#[test]
fn a_rule_that_fill_calls_and_that_calls_fill_back_is_copied_into_check() {
    let mut kb = load_kb_with(REACHED);
    assert_eq!(all(&mut kb, "s6k.isK(?n)"), ["1", "3"]);
    assert_eq!(
        renamed(first(&mut kb, "s6k.anyKTree(?t)", 6), &[("kleaf", "mleaf"), ("knode", "mnode")]),
        TREES_BY_SIZE,
    );
    assert_eq!(
        steps(&mut kb, "s6k.isK(?n)", 0),
        56,
        "the copy of `sub` is the domain's own code: its typed column is not filled again",
    );
}
