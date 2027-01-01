//! WI-20261127-V69PS, proposal 077 stage S4, step 6, parts 3 to 5 — THE TABLE OF DOMAINS IS
//! DELETED (`docs/design/077-s4-plan.md`, section 12 for the plan and section 13 for the step as
//! built; question 2, answered 2026-12-25: way 1).
//!
//! Until this step the loader kept, for every sort with a domain, one entry of a table: who
//! answers its `SortDomain`, the relations of its `fill` and `check`, and a copy of the layout of
//! its provider. Each is read where it is written now:
//!
//!  * the relations, off the rule members of `SortDomain` — a sort's `fill`, its `check`, and the
//!    cases behind that `check`, which are filed under one name that no program can write;
//!  * who answers, off the same members where rules answer, and off one record of the provision
//!    that the compiler made where the sort writes none (`KnowledgeBase::made_domains`);
//!  * the layout, off the sort's declaration and its provision (`fill_derive::domain_layout`),
//!    computed where it is asked.
//!
//! NO ANSWER OF A PROGRAM MOVES, with TWO EXCEPTIONS, each an older bug:
//!
//!  * a sort whose one type parameter a named requirement introduces took the load down where a
//!    typed column read it ([`a_sort_whose_parameter_a_named_requirement_introduces_has_a_typed_column`];
//!    MEASURED 2026-12-25 at 0b3f8a076 too, "index out of bounds: the len is 0 but the index is
//!    0");
//!  * a `where` block was read as its sort's written domain by the name of its rule alone: the
//!    block of a program's own spec that is named `SortDomain`
//!    ([`a_block_of_a_programs_own_spec_named_sort_domain_is_no_domain_of_the_sort`]), and, in the
//!    KB that a refused load leaves, the block of the clause that was refused
//!    ([`the_block_of_a_refused_clause_is_no_domain_of_the_sort`]).
//!
//! The 524 tests of the domains (`wi_v69ps_`, `wi743`, `wi_5tk6b`, `wi_dapcn_s35d`, `wi_yr3n7`,
//! `wi_yfd7f`, `wi_rah0z`, `wi_shed7`, `wi_09e6m`, `wi_80zv8`, `wi_hwd8a`) are the tests that
//! nothing else moved, with the 44 programs of `docs/measurements/077-s4/step6/probes/`, which no
//! row held: 0b3f8a076 and this tree each answer them, and the answers are compared there. The
//! rows here drive what the step could have moved and what it found. FIVE CRASHES OF THE STEP AS
//! FIRST BUILT were found by those programs, and each is a row here: [M], [P] with [Q], [D] and
//! [G] below put them back. ONE WRONG ANSWER of the step was found by `/code-review` and is a
//! row too: [E] puts it back.
//!
//! BACK-OUTS, measured 2026-12-25, each a temporary mutation in one build, over the tests of the
//! domains as they stood: [L], [X], [Y], [W] and [S] over 519, before the step's own crashes
//! were repaired; [M], [N], [P], [Q] and [P+Q] over 522, after the first three; [D] and [G] over
//! the 523 and the 17 of `wi_4zrtg`; [E] and [I] over the 524 and those 17. Each row names the
//! axes that fail it, and passes under every axis it does not name.
//!
//! | axis | the mutation | what it moves |
//! |---|---|---|
//! | [L] | `fill_derive::domain_layout` says 0 for where the conditions start, where rules answer the sort and its provision has no condition — what the table's copy said | 1 row: the load of [`NAMED_REQUIREMENT`] panics, as before the step |
//! | [N] | `fill_derive::run` declines no sort where `SortDomain` declares no rule | 3 rows: the loads of [`NO_LIBRARY`], of [`home_made`]'s two programs and of `wi_v69ps_s4_one_table_test`'s panic: there is no rule of `SortDomain` to file a sort's rules under |
//! | [M] | `fill_derive::run` does not decline there a sort that WRITES its domain | 1 row: the loads of [`home_made`]'s two programs panic |
//! | [X] | the name the cases of a `check` are filed under is spelled `SortDomain.__checkCase`, which a program can write | 1 row: [`A_GOAL_AT_THE_CASES`] loads, with a goal that can never match |
//! | [Y] | `fill_derive::check_domain_layouts` reports nothing | 1 row: the two later loads of [`a_later_clause_that_moves_the_layout_is_refused`] are accepted |
//! | [W] | `load::written_domain_conditions` reads the conditions off the provision's rows, and not off the clause that was admitted | 1 row: the later load of [`the_layout_check_counts_the_conditions_of_the_admitted_clause`] is refused, with a count that no rule reads |
//! | [P] | `load::derive_sort_domains` reads a block as the sort's written domain by the name of its rule alone | 2 rows: `anyBox` of [`A_SPEC_OF_THE_SAME_NAME`] gives the one box, and `Box` of [`A_DOMAIN_FOR_ONE_TYPE`] has no provision of `SortDomain` |
//! | [Q] | `typing::domain_made_at_the_call` asks whether the sort has a domain, where it asks the record of the provisions that the compiler made | none by itself, BY DESIGN: without [P] no sort has a domain and no such record. It is the other half of the step's first build |
//! | [P+Q] | both: the step's first build | 2 rows: the one box, and a panic where `Box`'s provision is asked |
//! | [D] | `fill_derive::run` holds a job's own parameters to be all that the sort's declaration has | 1 row: the loads of [`DECLARED_TWICE`] and [`AN_ENTRY_WRITES_A_PARAMETER`] panic |
//! | [G] | `fill_derive::declared_params` looks a parameter's name up, where it interns it | 1 row: the load of [`AN_ENTRY_WRITES_A_PARAMETER_WITH_ONE`] panics |
//! | [S] | `KnowledgeBase::domain_answer` forgets the domains that no rule answers | 514 of the 519: the load of the standard library stops, so every row that loads it fails. No row of this file tells it apart from that |
//! | [E] | `load::derive_sort_domains` takes out every rule of the name of a block that it does not read as the sort's domain, wherever the rule is written — the step before `/code-review` | 1 row: `ownBox` of [`NO_DOMAIN_AND_A_BLOCK_OF_THE_SAME_NAME`] has no answer after the later load |
//! | [I] | it takes out none | 1 row: the rule of the refused block of [`A_DOMAIN_FOR_ONE_TYPE`] is still in the KB |

use super::wi_v69ps_s4_goal_over_parameter_test::all;
use crate::common::{
    load_errors_of, load_in_a_later_call, load_kb_bare, load_kb_with, load_outcome, rendered_load_errors,
};
use anthill_core::kb::load::LoadOptions;
use anthill_core::kb::KnowledgeBase;

/// `Keyed` declares no type parameter in its header; its one parameter, `O`, is the name of its
/// requirement. `ByName` is a provider for it.
const NAMED_REQUIREMENT: &str = r#"
namespace s6n
  import anthill.prelude.{Int64, WeakOrd}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
  end

  sort ByName
    provides WeakOrd[Colour]
    operation compare(a: Colour, b: Colour) -> Int64 = 0
  end

  sort Keyed
    requires O: WeakOrd[Colour]
    entity keyed(v: Colour)
  end

  rule anyKeyed(?k: Keyed) :- true
  rule keyedBy(?k: Keyed[O = ByName]) :- true
  rule keyedGoal(?k) :- SortDomainFill[Keyed[O = ByName]].fill(?k)
  fact cand(1, keyed(red))
  fact cand(2, 7)
  rule isKeyed(?n) :- cand(?n, ?v), SortDomain[Keyed[O = ByName]].check(?v, [], ?)
end
"#;

/// A SORT WHOSE ONE PARAMETER A NAMED REQUIREMENT INTRODUCES HAS A TYPED COLUMN, a `fill` goal
/// and a `check` goal, as any sort has. Its provision has no condition — `keyed` holds a
/// `Colour`, whatever `O` is — and its provider has one place all the same: the requirement's.
/// The layout said that the conditions start at 0 there, a builder of the provider then made no
/// place at all, and wrote the requirement's provider to the first.
///
/// FAILS under [L]: the load panics.
#[test]
fn a_sort_whose_parameter_a_named_requirement_introduces_has_a_typed_column() {
    let mut kb = load_kb_with(NAMED_REQUIREMENT);
    let both = ["keyed(v: red)", "keyed(v: green)"];
    assert_eq!(all(&mut kb, "s6n.anyKeyed(?k)"), both);
    assert_eq!(all(&mut kb, "s6n.keyedBy(?k)"), both);
    assert_eq!(all(&mut kb, "s6n.keyedGoal(?k)"), both);
    assert_eq!(all(&mut kb, "s6n.isKeyed(?n)"), ["1"]);
}

/// A program loaded with no standard library: `SortDomain` is not declared.
const NO_LIBRARY: &str = r#"
namespace s6b
  sort C
    entity red
    entity green
  end
  fact held(red)
  rule heldC(?x: C) :- held(?x)
end
"#;

/// WHERE `SortDomain` IS NOT DECLARED, NO SORT HAS RULES OF IT, AND THE LOAD SAYS WHY. The rules
/// of a sort's domain are the sort's rules for `SortDomain`'s `fill` and `check`; a KB that never
/// loaded `anthill.reflect.SortDomain` has neither rule to file them under. Until this step such
/// a sort had its rules written all the same, in the table alone, where no goal reached them
/// (MEASURED 2026-12-25 with `--no-stdlib`: four facts and one rule fewer are loaded for `C`, and
/// every query answers as before).
///
/// FAILS under [N]: the load panics. The answer of `heldC` is the control: it is the same with
/// the rules written and without.
#[test]
fn a_kb_with_no_standard_library_makes_no_domain_rules() {
    let mut kb = load_kb_bare(&[NO_LIBRARY]);
    let c = kb.try_resolve_symbol("s6b.C").expect("`s6b.C` is declared");
    let why = kb.sort_domain_decline_reason(c).unwrap_or_else(|| panic!("`C` has no domain here, and the load says why"));
    assert!(why.contains(NO_RULES_SAID), "{why}");
    assert_eq!(all(&mut kb, "s6b.heldC(?x)"), ["red"]);
}

/// What the load says of a sort that has no domain because `SortDomain` declares no rule.
const NO_RULES_SAID: &str = "this KB declares no `anthill.reflect.SortDomain` with those two rules";

/// A program loaded with no standard library that declares a sort `anthill.reflect.SortDomain` of
/// its own, with no rule. `C` writes a domain for it, in `written`; `D` writes none.
fn home_made(written: &str) -> String {
    format!(
        r#"
namespace anthill.reflect
  sort SortDomainFill
    sort T = ?
  end
  sort SortDomain
    sort T = ?
  end
end

namespace s6m
  import anthill.reflect.{{SortDomain, SortDomainFill}}
  sort C
    entity red
    entity green
{written}
  end
  sort D
    entity d1
    entity d2
  end
  fact held(red)
  fact heldD(d2)
  rule heldC(?x: C) :- held(?x)
  rule heldDs(?x: D) :- heldD(?x)
end
"#
    )
}

/// A DOMAIN WRITTEN WHERE `SortDomain` DECLARES NO RULE IS DECLINED, AS ONE THE LOAD WOULD MAKE:
/// the sort has no domain there, and the load says why. Written as the sort's own rule with a
/// `provides` line, and as a block. The step's first build crashed at both (it filed the written
/// rules under rules that are not declared); the committed build (0b3f8a076) loads both and
/// answers the two queries the same (MEASURED 2026-12-25).
///
/// FAILS under [M] and under [N]: the load panics. The answers of `heldC` and `heldDs` are the
/// control: they are the same on the committed build, where both sorts had a row in the table.
#[test]
fn a_domain_written_where_sort_domain_declares_no_rule_is_declined() {
    let forms = [
        ("the sort's own rule", "    rule fill(red) :- true\n    provides SortDomainFill[C]"),
        ("a block", "    provides SortDomainFill[C]\n    where\n      rule fill(red) :- true\n    end"),
    ];
    for (form, written) in forms {
        let program = home_made(written);
        let mut kb = load_kb_bare(&[program.as_str()]);
        for sort in ["s6m.C", "s6m.D"] {
            let s = kb.try_resolve_symbol(sort).unwrap_or_else(|| panic!("{form}: `{sort}` is declared"));
            let why = kb
                .sort_domain_decline_reason(s)
                .unwrap_or_else(|| panic!("{form}: `{sort}` has no domain here, and the load says why"));
            assert!(why.contains(NO_RULES_SAID), "{form}: {why}");
        }
        assert_eq!(all(&mut kb, "s6m.heldC(?x)"), ["red"], "{form}");
        assert_eq!(all(&mut kb, "s6m.heldDs(?x)"), ["d2"], "{form}");
    }
}

/// The program's own spec is named `SortDomain`, in the program's namespace, and `Box` has a block
/// for it. `Box` writes no domain: the library's `SortDomain` is not named here.
const A_SPEC_OF_THE_SAME_NAME: &str = r#"
namespace s6o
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
    provides SortDomainFill[Box] where
      rule fill(box(red)) :- true
    end
  end

  rule anyBox(?b: Box) :- true
  rule viaOwn[A](?x: A) :- SortDomainFill[A], SortDomainFill.fill(?x)
  rule ownBox(?b: Box) :- viaOwn(?b)
end
"#;

/// A BLOCK OF A PROGRAM'S OWN SPEC THAT IS NAMED `SortDomain` IS THAT SPEC'S, AND NO DOMAIN OF THE
/// SORT'S. A block's rules are named after the last name of its spec, as written, so this block's
/// `fill` has the name that a block of the library's `SortDomain` gives its `fill`. `Box`'s
/// domain is the one the compiler makes from its constructor, both boxes; the block answers the
/// program's own spec, the one box.
///
/// AN ANSWER THIS STEP MOVES, an older bug: at 0b3f8a076 `anyBox` gave the one box (MEASURED
/// 2026-12-25) — the block was read as `Box`'s written domain, by its name alone. The step's
/// first build crashed here, asked whether `Box` provides the library's `SortDomain`.
///
/// `anyBox` FAILS under [P] and under [P+Q], with the one box under both. `ownBox` is the
/// control: the one box under every axis, and at 0b3f8a076.
#[test]
fn a_block_of_a_programs_own_spec_named_sort_domain_is_no_domain_of_the_sort() {
    let mut kb = load_kb_with(A_SPEC_OF_THE_SAME_NAME);
    assert_eq!(all(&mut kb, "s6o.ownBox(?b)"), ["box(v: red)"]);
    assert_eq!(all(&mut kb, "s6o.anyBox(?b)"), ["box(v: red)", "box(v: green)"]);
}

/// `Box` writes a `SortDomain` for one type of it only, which is refused.
const A_DOMAIN_FOR_ONE_TYPE: &str = r#"
namespace s6r
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
  end

  sort Box
    sort T = ?
    entity box(v: T)
    provides SortDomainFill[Box[Colour]] where
      rule fill(box(red)) :- true
    end
  end
end
"#;

/// A later load: a typed column at the sort whose clause was refused.
const A_COLUMN_AT_THAT_SORT: &str = r#"
namespace s6rq
  rule anyBox(?b: s6r.Box[s6r.Colour]) :- true
end
"#;

/// THE BLOCK OF A REFUSED CLAUSE IS NO DOMAIN OF THE SORT. A `SortDomain` clause written for one
/// type of its sort is refused, and nothing of it is recorded; its block's rules were read before
/// the clause was, and are taken out. In the KB that the refused load leaves, `Box` has the
/// provision the compiler makes, and a later load's typed column at it gives both boxes.
///
/// At 0b3f8a076 the refused block's rule answered there, the one box (MEASURED 2026-12-25). The
/// step's first build crashed, asked whether `Box` provides `SortDomain`: the block's rules were
/// filed for it, and no provision stood.
///
/// FAILS under [P] (`Box` then has no provision of `SortDomain`) and under [P+Q] (a panic where
/// that provision is asked), and under [I] (the refused block's rule is still in the KB). The one
/// error of the first load is the control: it is the same under all three.
#[test]
fn the_block_of_a_refused_clause_is_no_domain_of_the_sort() {
    let (mut kb, errs) = load_outcome(A_DOMAIN_FOR_ONE_TYPE).kb_and_errors();
    let errs = rendered_load_errors(errs);
    assert_eq!(errs.len(), 1, "{errs:#?}");
    assert!(errs[0].contains("a sort has one domain, for every type of it"), "{errs:#?}");

    // A refused block loads nothing: its rule has no clause left.
    let block_fill = kb
        .try_resolve_symbol("s6r.Box.fill#SortDomainFill")
        .expect("the block's rule was named before its clause was refused");
    assert!(kb.rules_by_functor(block_fill).is_empty(), "the refused block's `fill` is taken out");

    let sort = kb.try_resolve_symbol("s6r.Box").expect("`s6r.Box` is declared");
    let spec = kb.try_resolve_symbol("anthill.reflect.SortDomain").expect("the library is loaded");
    assert!(kb.sort_provides(sort, spec), "`Box` has the provision that the compiler makes");
    let later = load_in_a_later_call(&mut kb, A_COLUMN_AT_THAT_SORT, LoadOptions::default())
        .map(|_| Vec::new())
        .unwrap_or_else(rendered_load_errors);
    assert!(later.is_empty(), "{later:#?}");
    assert_eq!(all(&mut kb, "s6rq.anyBox(?b)"), ["box(v: red)", "box(v: green)"]);
}

/// `Box` has NO domain: its field is at `Wrap`, written with no type argument. It has a block for
/// the program's own spec that is named `SortDomain`, which `ownBox` asks.
const NO_DOMAIN_AND_A_BLOCK_OF_THE_SAME_NAME: &str = r#"
namespace s6k
  sort Colour
    entity red
    entity green
  end

  sort SortDomainFill
    sort T = ?
    rule fill(?x)
  end

  sort Wrap
    sort T = ?
    entity wrap(v: T)
  end

  sort Box
    entity box(w: Wrap)
    provides SortDomainFill[Box] where
      rule fill(box(wrap(red))) :- true
    end
  end

  rule ownBox(?b) :- SortDomainFill[Box].fill(?b)
end
"#;

/// A later load declares `Box` again.
const THE_SORT_AGAIN: &str = r#"
namespace s6k
  sort Box
    entity other
  end
end
"#;

/// A LATER LOAD TAKES OUT NO RULE THAT AN EARLIER LOAD ADMITTED. Where the block of a refused
/// clause is taken out (the row above), only the rules written inside the declaration that is
/// being read are. A rule of the same name that stands elsewhere is an earlier load's, and that
/// load judged it: its record of the blocks it admitted is gone with it, so by that record alone
/// the rule reads as a refused block's.
///
/// Found by `/code-review` of the step (2026-12-25), and then MEASURED on the step as it stood:
/// `ownBox` gave the one box after the first load and NOTHING after the later one, which loads
/// clean. 0b3f8a076 gives the one box both times (there `Box` has a domain, by the older bug of
/// the row before the last, so the later load reads no block of it). A later load that declares
/// an earlier load's sort again is admitted where the earlier load is not sealed; that is older
/// than the step, and is not judged here.
///
/// FAILS under [E] (no answer after the later load). The answer after the first load is the
/// control: the one box under [E] too.
#[test]
fn a_later_load_takes_out_no_rule_of_an_earlier_loads_block() {
    let mut kb = load_kb_with(NO_DOMAIN_AND_A_BLOCK_OF_THE_SAME_NAME);
    let sort = kb.try_resolve_symbol("s6k.Box").expect("`s6k.Box` is declared");
    assert!(!kb.has_sort_domain(sort), "`Box` has no domain: the later load reads its declaration again");
    assert_eq!(all(&mut kb, "s6k.ownBox(?b)"), ["box(w: wrap(v: red))"]);

    let later = load_in_a_later_call(&mut kb, THE_SORT_AGAIN, LoadOptions::default())
        .map(|_| Vec::new())
        .unwrap_or_else(rendered_load_errors);
    assert!(later.is_empty(), "{later:#?}");
    assert_eq!(all(&mut kb, "s6k.ownBox(?b)"), ["box(w: wrap(v: red))"]);
}

/// `Pair` is declared twice, and only its second declaration writes a type parameter.
const DECLARED_TWICE: &str = r#"
namespace s6p1
  sort Colour
    entity red
    entity green
  end

  sort Pair
    entity unit2
  end

  sort Pair
    sort A = ?
    entity pair(a: A)
  end

  rule anyPair(?p: Pair[Colour]) :- true
end
"#;

/// A second entry to `Pair`, after its declaration, writes a type parameter.
const AN_ENTRY_WRITES_A_PARAMETER: &str = r#"
namespace s6p2
  sort Colour
    entity red
    entity green
  end

  sort Pair
    sort A = ?
    entity pair(a: A)
  end

  rule anyPair(?p: Pair[Colour]) :- true
end

namespace s6p2.Pair
  sort B = ?
end
"#;

/// A second entry to `Pair` writes a type parameter that takes a parameter of its own.
const AN_ENTRY_WRITES_A_PARAMETER_WITH_ONE: &str = r#"
namespace s6p3
  sort Colour
    entity red
    entity green
  end

  sort Pair
    sort A = ?
    entity pair(a: A)
  end

  rule anyPair(?p: Pair[Colour]) :- true
end

namespace s6p3.Pair
  sort [G] {
    sort [T]
  }
end
"#;

/// A TYPE PARAMETER WRITTEN OUTSIDE ITS SORT'S DECLARATION IS REFUSED, AND THE LOAD REPORTS THAT.
/// A sort's type parameters are written once, in its declaration; a second declaration and a
/// second entry that writes one are each refused, and the load goes on to its other
/// diagnostics. There the sort's declaration has a parameter that the text its domain's rules
/// are made from does not write. The rules are written over the parameters of the declaration,
/// the one list that the layout of the sort's provider is read off too.
///
/// The step's first build kept two lists and asserted them equal: the first two programs took a
/// build with debug assertions down ("job lists other parameters than its declaration gives",
/// MEASURED 2026-12-25), where 0b3f8a076 reports the one error. The third took the repair's first
/// form down: it looked up the name of the parameter that the refused entry had registered, and
/// no one had interned that name.
///
/// NOT A RULE OF THE LANGUAGE what a refused load leaves: the answers are the ones 0b3f8a076
/// gives (MEASURED 2026-12-25), and stand here as the control that the rules left agree with the
/// layout that reads them.
///
/// The first two programs FAIL under [D] (a panic), the third under [G] (a panic).
#[test]
fn a_parameter_written_outside_the_declaration_is_refused_and_the_load_goes_on() {
    let both: &[&str] = &["pair(a: red)", "pair(a: green)"];
    for (src, refusal, query, answers) in [
        (DECLARED_TWICE, "type 'Pair' is declared more than once", "s6p1.anyPair(?p)", &["unit2"][..]),
        (
            AN_ENTRY_WRITES_A_PARAMETER,
            "`sort` 'B' is not allowed in a secondary entry of sort 's6p2.Pair'",
            "s6p2.anyPair(?p)",
            both,
        ),
        (
            AN_ENTRY_WRITES_A_PARAMETER_WITH_ONE,
            "`sort` 'G' is not allowed in a secondary entry of sort 's6p3.Pair'",
            "s6p3.anyPair(?p)",
            both,
        ),
    ] {
        let (mut kb, errs) = load_outcome(src).kb_and_errors();
        let errs = rendered_load_errors(errs);
        assert_eq!(errs.len(), 1, "{errs:#?}");
        assert!(errs[0].contains(refusal), "{errs:#?}");
        assert_eq!(all(&mut kb, query), answers, "{query}");
    }
}

/// `MBox` writes no `SortDomain`; `WBox` writes one. A `check` at a value that is bound runs the
/// cases behind the sort's `check`.
const CASES: &str = r#"
namespace s6c
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
  end

  sort MBox
    entity mbox(v: Colour)
  end

  sort WBox
    entity wbox(v: Colour)
    provides SortDomainFill[WBox]
    where
      rule fill(wbox(?x)) :- SortDomainFill[Colour].fill(?x)
    end
  end

  fact cand(1, mbox(red))
  fact cand(2, wbox(green))
  fact cand(3, 7)
  rule isM(?n) :- cand(?n, ?v), SortDomain[MBox].check(?v, [], ?)
  rule isW(?n) :- cand(?n, ?v), SortDomain[WBox].check(?v, [], ?)
end
"#;

/// The goal names the place where the cases of a `check` were filed while that place had a name
/// that a program can write.
const A_GOAL_AT_THE_CASES: &str = r#"
namespace s6k
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
  end
  rule probe(?x) :- anthill.reflect.SortDomain.__checkCase(?x)
end
"#;

/// THE CASES OF A `check` ARE FOUND FOR EVERY SORT, AND NO PROGRAM CAN NAME WHERE THEY ARE
/// FILED. They are filed beside `fill` and `check` among `SortDomain`'s rule members, under one
/// name whose last part holds a `#` (`typing::SORT_DOMAIN_CASES_KEY`), which no identifier has.
///
/// The refusal FAILS under [X] (the program loads). The two answers pass under it by design: the
/// name is a key, and the cases are found under either spelling.
#[test]
fn the_cases_of_a_check_are_filed_where_no_program_can_name() {
    let mut kb = load_kb_with(CASES);
    assert_eq!(all(&mut kb, "s6c.isM(?n)"), ["1"]);
    assert_eq!(all(&mut kb, "s6c.isW(?n)"), ["2"]);

    let errs = load_errors_of(A_GOAL_AT_THE_CASES);
    assert!(
        errs.iter()
            .any(|e| e.contains("rule-body goal `anthill.reflect.SortDomain.__checkCase` names nothing")),
        "{errs:#?}"
    );
}

const LATER_HEAD: &str = r#"
namespace s6l
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
  end
"#;

/// `Box` writes its `SortDomain` with one condition: its rule reads the provider of `T`.
const BOX_WITH_A_CONDITION: &str = r#"
  sort Box
    sort T = ?
    entity box(v: T)
    provides SortDomainFill[Box[T]] :- SortDomainFill[T]
    where
      rule fill(box(?x)) :- SortDomainFill[T].fill(?x)
    end
  end
"#;

/// `Box` writes its `SortDomain` with no condition: its rule reads no provider.
const BOX_WITH_NO_CONDITION: &str = r#"
  sort Box
    sort T = ?
    entity box(v: T)
    provides SortDomainFill[Box[T]]
    where
      rule fill(box(red)) :- true
    end
  end
"#;

/// `Box` writes no `SortDomain`: the rules that the compiler adds read the provider of `T`.
const BOX_THAT_WRITES_NONE: &str = r#"
  sort Box
    sort T = ?
    entity box(v: T)
  end
"#;

/// A later load: a second clause of `SortDomain` for `Box`, with no condition.
const LATER_CLAUSE_WITH_NO_CONDITION: &str = r#"
namespace s6l.Box
  import anthill.reflect.{SortDomain, SortDomainFill}
  provides SortDomain[s6l.Box[T]]
end
"#;

/// A later load: a second clause of `SortDomain` for `Box`, with one condition.
const LATER_CLAUSE_WITH_A_CONDITION: &str = r#"
namespace s6l.Box
  import anthill.reflect.{SortDomain, SortDomainFill}
  provides SortDomain[s6l.Box[T]] :- SortDomain[T]
end
"#;

/// `first`, loaded, then `later` in a load of its own: the KB, and the later load's errors.
fn loaded_then(first: &str, later: &str) -> (KnowledgeBase, Vec<String>) {
    let mut kb = load_kb_with(&format!("{LATER_HEAD}{first}\n  rule anyBox(?b: Box[Colour]) :- true\nend\n"));
    let errs = load_in_a_later_call(&mut kb, later, LoadOptions::default())
        .map(|_| Vec::new())
        .unwrap_or_else(rendered_load_errors);
    (kb, errs)
}

const LAYOUTS_DISAGREE: &str = "`s6l.Box`'s `SortDomain` dictionary is laid out with Some(1) subs by the typer, \
                                where its `check` reads 2";

/// A LATER CLAUSE THAT MOVES THE LAYOUT OF A DOMAIN'S PROVIDER IS REFUSED. The rules of `Box`
/// read the provider of `T` at one place of `Box`'s provider. Two clauses of `SortDomain` with
/// different conditions are alternatives to the typer, which then lays out no place for a
/// condition: the rules would read a place that no provider has. The check reads no copy of the
/// layout now, and refuses what it refused: MEASURED 2026-12-25, both loads are refused at
/// 0b3f8a076 with the same count.
///
/// FAILS under [Y]: both later loads are accepted.
#[test]
fn a_later_clause_that_moves_the_layout_is_refused() {
    for first in [BOX_WITH_A_CONDITION, BOX_THAT_WRITES_NONE] {
        let (_, errs) = loaded_then(first, LATER_CLAUSE_WITH_NO_CONDITION);
        assert_eq!(errs.len(), 1, "{errs:#?}");
        assert!(errs[0].contains(LAYOUTS_DISAGREE), "{errs:#?}");
    }
}

/// THE CHECK COUNTS THE CONDITIONS OF THE CLAUSE THAT WAS ADMITTED, which is what the sort's
/// rules read. `Box`'s own clause has no condition, and its rule reads no provider; a later
/// clause with a condition moves nothing that a rule reads, and the check says nothing — as at
/// 0b3f8a076, MEASURED 2026-12-25. `Box`'s `fill` gives what it gave.
///
/// NOT A RULE OF THE LANGUAGE that such a later load is accepted: whether a later load may write
/// a sort a second clause of `SortDomain` at all is not decided here. The row holds that the
/// layout check reports no count that no rule reads.
///
/// FAILS under [W]: the later load is refused, "its `fill` reads 1".
#[test]
fn the_layout_check_counts_the_conditions_of_the_admitted_clause() {
    let (mut kb, errs) = loaded_then(BOX_WITH_NO_CONDITION, LATER_CLAUSE_WITH_A_CONDITION);
    assert!(!errs.iter().any(|e| e.contains("the two layouts disagree")), "{errs:#?}");
    assert_eq!(all(&mut kb, "s6l.anyBox(?b)"), ["box(v: red)"]);
}
