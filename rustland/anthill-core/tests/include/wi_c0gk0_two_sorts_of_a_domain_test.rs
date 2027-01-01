//! WI-20261225-C0GK0 stage 1, proposal 077.1: A TYPE'S DOMAIN IS TWO SORTS. `SortDomainFill`
//! declares `fill`, which gives the values; `SortDomain` declares `check`, which tests one, and
//! requires `SortDomainFill`. A sort that writes its `fill` rules writes them in a `provides
//! SortDomainFill[…] where` block, and the load makes its `check` from them. What stage 1 does not
//! change is which types have the two: that is stages 2 and 3.

use anthill_core::eval::{HostValue, Interpreter};

use crate::common::{load_errors_of, load_kb_with, show_value, shown_pattern_rows};

fn rows(kb: &mut anthill_core::kb::KnowledgeBase, goal: &str) -> Vec<(String, bool)> {
    shown_pattern_rows(kb, goal)
}

/// What the operation `op`, which takes nothing, gives.
fn called(interp: &mut Interpreter, op: &str) -> String {
    let value = interp.call(op, &HostValue::all(&[])).unwrap_or_else(|e| panic!("`{op}`: {e:?}")).value;
    show_value(interp.kb(), &value)
}

fn definite(values: &[&str]) -> Vec<(String, bool)> {
    values.iter().map(|v| (v.to_string(), true)).collect()
}

/// Rules that name the two sorts, over a sort that writes nothing, `Bool`, and a sort that writes
/// its `fill` rules: the pairs of two different colours.
const PROGRAM: &str = r#"
namespace c0gk0.two
  import anthill.prelude.{Bool}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
  end
  sort Pair
    entity pair(a: Colour, b: Colour)
    provides SortDomainFill[Pair] where
      rule fill(pair(?a, ?b)) :-
        SortDomainFill[Colour].fill(?a), SortDomainFill[Colour].fill(?b), ?a !== ?b
    end
  end
  rule fillColour(?x) :- SortDomainFill[Colour].fill(?x)
  rule checkColour(?x) :- SortDomain[Colour].check(?x, [], ?)
  rule fillBool(?x) :- SortDomainFill[Bool].fill(?x)
  rule checkBool(?x) :- SortDomain[Bool].check(?x, [], ?)
  rule anyPair(?p: Pair) :- true
  rule checkPair(?x) :- SortDomain[Pair].check(?x, [], ?)
  rule samePair(?x) :- ?x <=> 1, SortDomain[Pair].check(pair(red, red), [], ?)
  rule otherPair(?x) :- ?x <=> 1, SortDomain[Pair].check(pair(red, green), [], ?)
  rule redIs(?x) :- ?x <=> 1, SortDomain[Colour].check(red, [], ?)
end
"#;

/// `SortDomainFill[Colour].fill(?x)` gives the values, and `SortDomain[Colour].check(…)` tests one
/// and gives none: over a variable with no value it is one conditional answer. `Bool`, which writes
/// both blocks, is the control: it answers alike.
#[test]
fn fill_gives_the_values_and_check_gives_none() {
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(rows(&mut kb, "c0gk0.two.fillColour(?x)"), definite(&["red", "green"]));
    assert_eq!(rows(&mut kb, "c0gk0.two.fillBool(?x)"), definite(&["true", "false"]));
    assert_eq!(rows(&mut kb, "c0gk0.two.redIs(?x)"), definite(&["1"]));
    for goal in ["c0gk0.two.checkColour(?x)", "c0gk0.two.checkBool(?x)"] {
        let got = rows(&mut kb, goal);
        assert_eq!(got.len(), 1, "`{goal}` waits, and lists nothing: {got:?}");
        assert!(!got[0].1, "`{goal}` is conditional: {got:?}");
    }
}

/// THE LOAD MAKES `check` FROM THE WRITTEN `fill` RULES: `Pair` writes only its `SortDomainFill`
/// block, and `SortDomain[Pair].check` refuses the pair that the block leaves out, which the
/// constructor of `Pair` builds. THE CONTROL is the pair that the block gives: its check holds.
#[test]
fn a_written_fill_gives_the_sort_its_check() {
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(rows(&mut kb, "c0gk0.two.anyPair(?p)").len(), 2, "red/green and green/red");
    assert_eq!(rows(&mut kb, "c0gk0.two.samePair(?x)"), Vec::new());
    assert_eq!(rows(&mut kb, "c0gk0.two.otherPair(?x)"), definite(&["1"]));
}

/// THE OLD SPELLING IS REFUSED, each program with one error: a goal `SortDomain[Colour].fill(?x)`,
/// and `fill` rules in a `provides SortDomain[…] where` block.
#[test]
fn the_old_spelling_is_refused() {
    let goal = "namespace c0gk0.og\n  import anthill.reflect.{SortDomain}\n  sort Colour\n    entity red\n  end\n  \
                rule f(?x) :- SortDomain[Colour].fill(?x)\nend\n";
    let errs = load_errors_of(goal);
    assert_eq!(errs.len(), 1, "{errs:#?}");
    assert!(errs[0].contains("`SortDomain.fill` names nothing"), "{errs:#?}");

    let errs = load_errors_of(&domain("    provides SortDomain[Colour] where\n      rule fill(red) :- true\n    end\n"));
    assert_eq!(errs.len(), 1, "{errs:#?}");
    assert!(errs[0].contains("`fill` is a rule of `SortDomainFill`"), "{errs:#?}");
}

/// `Colour` with `written` in its body.
fn domain(written: &str) -> String {
    format!(
        "namespace c0gk0.part\n  import anthill.reflect.{{SortDomain, SortDomainFill}}\n  sort Colour\n    \
         entity red\n    entity green\n{written}  end\n  rule any(?c: Colour) :- true\nend\n"
    )
}

/// A DOMAIN WRITTEN IN PART IS REFUSED WITH ONE ERROR: a `check` block and no `fill`; the sort's own
/// `fill` rules under a `provides SortDomain` line; `fill` rules in their block beside a `provides
/// SortDomain` line that has no `check`; `fill` rules in the sort's body beside a `check` block
/// (told until 2026-12-28 that it writes no `fill`). FAILS with the sort's refusal not recorded: the first and
/// the second program are told of the missing `SortDomainFill` too, which the first error says.
/// THE CONTROL: the two blocks together load, and the written `check` is the one that answers.
#[test]
fn a_domain_written_in_part_is_refused_once() {
    let fill = "    provides SortDomainFill[Colour] where\n      rule fill(red) :- true\n    end\n";
    let check = "    provides SortDomain[Colour] where\n      rule check(red, ?rest, ?rest) :- true\n    end\n";
    for (written, token) in [
        (check.to_string(), "writes its `check` in a `SortDomain` block, and no `fill`"),
        ("    rule fill(red) :- true\n    provides SortDomain[Colour]\n".to_string(), "provides SortDomainFill["),
        (format!("{fill}    provides SortDomain[Colour]\n"), "`fill` rules and a `provides SortDomain` line"),
        (
            format!("    rule fill(red) :- true\n    provides SortDomainFill[Colour]\n{check}"),
            "writes its `check` in a `SortDomain` block, and its `fill` in its own body",
        ),
    ] {
        let errs = load_errors_of(&domain(&written));
        assert_eq!(errs.len(), 1, "{written}: {errs:#?}");
        assert!(errs[0].contains(token), "{written}: expected `{token}` in {errs:#?}");
    }
    let mut kb = load_kb_with(&domain(&format!("{fill}{check}")));
    assert_eq!(rows(&mut kb, "c0gk0.part.any(?c)"), definite(&["red"]));
}

/// THE `fill` THAT THE LOAD MAKES ASKS WHAT ITS FIELDS NEED. `Crate[T]` writes no domain, and its
/// field is at `LBox[T]`, whose requirement is `SortDomain[E]` or `SortDomainFill[E]`, written on
/// the sort, with a written `fill` block or with none. Each program gives the two crates. FAILS with
/// the made `fill` asking `SortDomainFill[T]` alone: the programs where `LBox` requires
/// `SortDomain[E]` are refused at load.
#[test]
fn a_made_fill_asks_the_check_that_a_field_needs() {
    for needs in ["SortDomain", "SortDomainFill"] {
        for block in ["", "    provides SortDomainFill[LBox[E]] where\n      rule fill(lbox(?v)) :- SortDomainFill[E].fill(?v)\n    end\n"] {
            for own in ["", "    requires SortDomain[T]\n"] {
                let src = format!(
                    "namespace c0gk0.crate\n  import anthill.reflect.{{SortDomain, SortDomainFill}}\n  sort Colour\n    \
                     entity red\n    entity green\n  end\n  sort LBox[E]\n    requires {needs}[E]\n    \
                     entity lbox(v: E)\n{block}  end\n  sort Crate[T]\n{own}    entity crate(b: LBox[T])\n  end\n  \
                     rule anyCrate(?c: Crate[Colour]) :- true\nend\n"
                );
                let mut kb = load_kb_with(&src);
                assert_eq!(
                    rows(&mut kb, "c0gk0.crate.anyCrate(?c)"),
                    definite(&["crate(b: lbox(v: red))", "crate(b: lbox(v: green))"]),
                    "{src}"
                );
            }
        }
    }
}

/// A rule that needs `need[A]`, called by an operation that writes `requires {writes}` alone.
fn held_requirement(specs: &str, colour: &str, need: &str, goal: &str, writes: &str) -> String {
    format!(
        "namespace c0gk0.held\n  import anthill.prelude.{{Int64, Error, List}}\n  \
         import anthill.reflect.{{SortDomain, SortDomainFill}}\n{specs}  sort Colour\n    entity red\n    \
         entity green\n{colour}  end\n  rule at[A](?x: A) :- {need}[A], {goal}(?x)\n  sort Driver\n    \
         operation listed[X]() -> List[T = (x: X)] effects {{Error}} requires {writes} =\n      \
         at[A = X]().takeN(10).collect()\n    \
         operation colours() -> List[T = (x: Colour)] effects {{Error}} = listed[X = Colour]()\n  end\nend\n"
    )
}

const LOW_AND_HIGH: &str = "  sort Low\n    sort T = ?\n    rule low(?x)\n  end\n  sort High\n    \
                            sort T = ?\n    requires Low[T]\n    rule high(?x)\n  end\n";
const COLOUR_HAS_BOTH: &str = "    provides Low[Colour] where\n      rule low(red) :- true\n    end\n    \
                               provides High[Colour] where\n      rule high(green) :- true\n    end\n";

/// A REQUIREMENT BRINGS WHAT IT REQUIRES to a rule that an operation calls: `requires
/// SortDomain[X]` alone gives the rule its `SortDomainFill[X]`, and `requires High[X]` its
/// `Low[X]`, for two specs of the program (its `SortDomain[X]` is for the typed variable of the
/// rule head). FAILS, both, with the search inside a held requirement
/// taken out of `relation::resolve_at_caller`: "the citation leaves the type it is at open".
#[test]
fn a_requirement_brings_what_it_requires_to_a_called_rule() {
    let mut interp = crate::common::interp_for(&held_requirement(
        "",
        "",
        "SortDomainFill",
        "SortDomainFill.fill",
        "SortDomain[X]",
    ));
    assert_eq!(called(&mut interp, "c0gk0.held.Driver.colours"), "[(x: red), (x: green)]");

    let mut interp = crate::common::interp_for(&held_requirement(
        LOW_AND_HIGH,
        COLOUR_HAS_BOTH,
        "Low",
        "Low.low",
        "High[X], SortDomain[X]",
    ));
    assert_eq!(called(&mut interp, "c0gk0.held.Driver.colours"), "[(x: red)]");
}

/// TWO REQUIREMENTS THAT EACH HOLD ONE: `requires P: High[X], Q: High[X]` holds two `Low[X]`, and
/// nothing at the call says which. Refused, as where the two are at `Low` itself. FAILS with the
/// tie not asked in `relation::resolve_at_caller`: the program loads, and reads the first.
#[test]
fn two_requirements_that_each_hold_one_are_refused() {
    let program = held_requirement(
        LOW_AND_HIGH,
        COLOUR_HAS_BOTH,
        "Low",
        "Low.low",
        "P: High[X], Q: High[X], SortDomain[X]",
    );
    // Without the call of `listed`, which would have to name what it gives for `P` and `Q`.
    let call = program.find("    operation colours").expect("the call");
    let errs = load_errors_of(&format!("{}  end\nend\n", &program[..call]));
    assert_eq!(errs.len(), 1, "{errs:#?}");
    assert!(errs[0].contains("`P`") && errs[0].contains("`Q`"), "{errs:#?}");
}

/// What a rule's own requirement holds, passed to another rule and read by a goal of the rule
/// itself (`own`), one step down the chain and two (`Top` requires `High` requires `Low`), over
/// the two sorts of a domain, two specs of the program and the library's `Eq` and `Ord`.
const RULES: &str = r#"
namespace c0gk0.rules
  import anthill.prelude.{Bool, Eq, Ord, PartialEq}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Low
    sort T = ?
    rule low(?x)
  end
  sort High
    sort T = ?
    requires Low[T]
    rule high(?x)
  end
  sort Top
    sort T = ?
    requires High[T]
    rule top(?x)
  end
  sort Second
    sort A = ?
    sort B = ?
    requires Low[B]
    operation tag(x: A) -> Bool
  end
  sort Rich
    sort T = ?
    requires SortDomain[T]
    operation rich(x: T) -> Bool
  end
  sort Colour
    entity red
    entity green
    provides Rich[Colour]
    operation rich(x: Colour) -> Bool = true
    provides Low[Colour] where
      rule low(red) :- true
    end
    provides High[Colour] where
      rule high(green) :- true
    end
    provides Top[Colour] where
      rule top(green) :- true
    end
    provides Second[A = Colour, B = Colour]
    operation tag(x: Colour) -> Bool = true
  end
  rule lowAt[A](?x: A) :- Low[A], Low.low(?x)
  rule viaTop[B](?x: B) :- Top[B], lowAt(?x)
  rule ownTop[B](?x: B) :- Top[B], Low.low(?x)
  rule ownOfTwo[B](?x: B) :- Second[A = B, B = B], High[B], Low.low(?x)
  rule passedOfTwo[B](?x: B) :- Second[A = B, B = B], High[B], lowAt(?x)
  rule notLow[B](?x: B) :- High[B], not(lowAt(?x))
  rule either[B](?x: B) :- High[B], (lowAt(?x) | High.high(?x))
  rule viaSecond[X, Y](?x: X, ?y: Y) :- Second[X, Y], lowAt(?y)
  rule ownSecond[X, Y](?x: X, ?y: Y) :- Second[X, Y], Low.low(?y)
  rule passed(?x: Colour) :- viaTop(?x)
  rule own(?x: Colour) :- ownTop(?x)
  rule ownTwo(?x: Colour) :- ownOfTwo(?x)
  rule passedTwo(?x: Colour) :- passedOfTwo(?x)
  rule greenIsNotLow(?n) :- ?n <=> 1, notLow(green)
  rule redIsNotLow(?n) :- ?n <=> 1, notLow(red)
  rule oneOf(?x: Colour) :- either(?x)
  rule second(?y: Colour) :- viaSecond(green, ?y)
  rule secondOwn(?y: Colour) :- ownSecond(green, ?y)

  rule fillAt[A](?x: A) :- SortDomainFill[A], SortDomainFill.fill(?x)
  rule viaDomain[B](?x: B) :- SortDomain[B], fillAt(?x)
  rule ownDomain[B](?x: B) :- SortDomain[B], SortDomainFill.fill(?x)
  rule again[C](?x: C) :- SortDomain[C], viaDomain(?x)
  rule colours(?x: Colour) :- again[C = Colour](?x)
  rule pairs(?x: (a: Colour, b: Bool)) :- viaDomain[B = (a: Colour, b: Bool)](?x)
  rule ownPairs(?x: (a: Colour, b: Bool)) :- ownDomain[B = (a: Colour, b: Bool)](?x)

  fact mixed(green)
  fact mixed(1)
  rule same[B](?x: B, ?y: B) :- true
  rule checked[B](?x: B, ?y: B) :- mixed(?m), Rich[B], SortDomain.narrowAndFill(?m, ?x), same(?x, ?y)
  rule colourOf(?x: Colour) :- checked(?x, red)

  rule eqAt[A](?x: A, ?y: A) :- PartialEq[A], PartialEq.eq(?x, ?y)
  rule viaOrd[B](?x: B, ?y: B) :- Ord[B], eqAt(?x, ?y)
  rule viaEq[B](?x: B, ?y: B) :- Eq[B], eqAt(?x, ?y)
  rule equal(?n) :- ?n <=> 1, viaOrd(3, 3), viaEq("a", "a")
  rule unequal(?n) :- ?n <=> 1, viaEq(3, 4)
end
"#;

/// A RULE'S REQUIREMENT BRINGS WHAT IT REQUIRES (kernel-language §5.3, "A requirement the clause
/// declares holds its spec's `requires` chain, as an operation's does"): to a rule that its goal
/// calls, under `not` and in a branch of `|` too, and to a goal of a rule that the held spec
/// declares. For a tuple the `SortDomainFill` is the tuple's, not its first component's. FAILS
/// with each of these off: the search at a goal's routing (`taken_from_guards` in `route_goal`,
/// `viaTop` refused at load), the search at a goal of the held spec's rule (`member_goal_parts`,
/// `ownTop` refused at load), and the reading of the part when the goal runs
/// (`resolve::taken_requirement`, the answers conditional). Of two requirements that each hold it
/// at one type, either is the goal's: `ownOfTwo` is refused where the goal of the held spec's rule
/// asks each of them on its own, and `passedOfTwo`, which passes it, is the control. A bare
/// `SortDomain.check(?x, [], ?)` proves `?x` at the type of a requirement that holds `SortDomain`, as it
/// does under a written one: `checked` is refused, "nothing the clause writes proves `?x` has type
/// `B`", with the held one not read in `clause_domain_guard`.
#[test]
fn a_rules_requirement_brings_what_it_requires() {
    let mut kb = load_kb_with(RULES);
    let mut of = |rule: &str| rows(&mut kb, &format!("c0gk0.rules.{rule}"));
    assert_eq!(of("passed(?x)"), definite(&["red"]));
    assert_eq!(of("own(?x)"), definite(&["red"]));
    assert_eq!(of("ownTwo(?x)"), definite(&["red"]));
    assert_eq!(of("passedTwo(?x)"), definite(&["red"]));
    assert_eq!(of("colourOf(?x)"), definite(&["green"]));
    assert_eq!(of("greenIsNotLow(?n)"), definite(&["1"]));
    assert_eq!(of("redIsNotLow(?n)"), definite(&[]));
    assert_eq!(of("oneOf(?x)"), definite(&["red", "green"]));
    assert_eq!(of("second(?y)"), definite(&["red"]));
    assert_eq!(of("secondOwn(?y)"), definite(&["red"]));

    assert_eq!(of("colours(?x)"), definite(&["red", "green"]));
    let pairs = ["(a: red, b: true)", "(a: red, b: false)", "(a: green, b: true)", "(a: green, b: false)"];
    for rule in ["pairs(?x)", "ownPairs(?x)"] {
        let mut got: Vec<String> = of(rule).into_iter().map(|(v, sure)| { assert!(sure, "{rule}"); v }).collect();
        got.sort();
        let mut expected = pairs.to_vec();
        expected.sort();
        assert_eq!(got, expected, "{rule}");
    }

    assert_eq!(of("equal(?n)"), definite(&["1"]));
    assert_eq!(of("unequal(?n)"), definite(&[]));
}

/// THE SAME OUT OF AN OPERATION, AT A TUPLE: `requires SortDomain[X]` gives the called rule the
/// tuple's `SortDomainFill`, the first part of its `SortDomain`. FAILS, giving no value, with a
/// tuple's `SortDomain` laid out as its components alone: the first part is then `Colour`'s.
#[test]
fn a_requirement_brings_a_tuples_fill_to_a_called_rule() {
    let program = held_requirement("", "", "SortDomainFill", "SortDomainFill.fill", "SortDomain[X]").replace(
        "    operation colours()",
        "    operation tuples() -> List[T = (x: (a: Colour, b: Colour))] effects {Error} = \
         listed[X = (a: Colour, b: Colour)]()\n    operation colours()",
    );
    let mut interp = crate::common::interp_for(&program);
    let tuples = called(&mut interp, "c0gk0.held.Driver.tuples");
    for (a, b) in [("red", "red"), ("red", "green"), ("green", "red"), ("green", "green")] {
        assert!(tuples.contains(&format!("(x: (a: {a}, b: {b}))")), "{tuples}");
    }
}

/// WHAT A RULE'S REQUIREMENT DOES NOT BRING, each refused with one error: `Low` at another type
/// parameter than the requirement's; one of two that two names hold, to a rule and to a goal of
/// the held spec's rule; and one of the two held at two types, by one requirement or by two, where
/// the goal says no type. The first PASSES WITH THE SEARCH OFF too: it is the control that the
/// requirement at `B` gives nothing at `A`. The second FAILS with the names not asked in
/// `taken_from_guards`: it loads.
#[test]
fn a_rules_requirement_brings_nothing_else() {
    let both = "  sort Both\n    sort A = ?\n    sort B = ?\n    requires Low[A]\n    requires Low[B]\n    \
                rule both(?x)\n  end\n";
    for (rule, says) in [
        ("rule other[A, B](?x: A, ?y: B) :- High[B], lowAt(?x)", &["`Low`", "the clause declares none"]),
        ("rule tied[B](?x: B) :- require p: High[B], require q: High[B], lowAt(?x)", &["`p`", "`q`"]),
        ("rule tied[B](?x: B) :- require p: High[B], require q: High[B], Low.low(?x)", &["`p`", "`q`"]),
        ("rule two[X, Y](?x: X, ?y: Y) :- Both[X, Y], Low.low(?y)", &["hold `Low` at 2 types", "`Low`"]),
        ("rule two[X, Y](?x: X, ?y: Y) :- High[X], High[Y], Low.low(?y)", &["hold `Low` at 2 types", "`Low`"]),
    ] {
        let errs = load_errors_of(&format!(
            "namespace c0gk0.refused\n{LOW_AND_HIGH}{both}  rule lowAt[A](?x: A) :- Low[A], Low.low(?x)\n  {rule}\nend\n"
        ));
        assert_eq!(errs.len(), 1, "{rule}: {errs:#?}");
        assert!(says.iter().all(|s| errs[0].contains(s)), "{rule}: {errs:#?}");
    }
}

/// Two providers of `Tagged` and `Big` for one sort, and a rule of a sort that requires `Tagged`.
const CHOSEN: &str = r#"
namespace c0gk0.chosen
  import anthill.prelude.{Int64}
  sort Tagged
    sort T = ?
    operation tag(x: T) -> Int64
  end
  sort Big
    sort T = ?
    requires Tagged[T]
    operation big(x: T) -> Int64
  end
  sort Colour
    entity red
    provides Tagged[Colour]
    provides Big[Colour]
    operation tag(x: Colour) -> Int64 = 7
    operation big(x: Colour) -> Int64 = 8
  end
  sort Loud
    provides Tagged[Colour]
    provides Big[Colour]
    operation tag(x: Colour) -> Int64 = 9
    operation big(x: Colour) -> Int64 = 10
  end
  sort Pred
    sort T = ?
    requires Tagged[T]
    rule good(?x: T, ?n: Int64) :- Tagged.tag(?x, ?n)
  end
  rule direct[B](?x: B, ?n: Int64) :- Tagged[B], Pred.good(?x, ?n)
  rule viaGood[B](?x: B, ?n: Int64) :- Big[B], Pred.good(?x, ?n)
  rule d(?n: Int64) :- direct[Tagged = Loud](red, ?n)
  rule g(?n: Int64) :- viaGood[Big = Loud](red, ?n)
  rule h(?n: Int64) :- viaGood[Big = Colour](red, ?n)
end
"#;

/// THE PROVIDER THE CALLER CHOSE IS THE ONE PASSED: `viaGood` writes `Big[B]`, whose chain holds
/// the `Tagged[B]` that `Pred.good` reads for its call, and a citation at `Big = Loud` gives
/// `Loud`'s tag. THE CONTROLS: `direct`, which writes `Tagged[B]` itself, and the citation at
/// `Big = Colour`. FAILS with the search off in `callers_own_guard`.
#[test]
fn a_held_requirement_is_the_chosen_providers() {
    let mut kb = load_kb_with(CHOSEN);
    for (rule, tag) in [("d", "9"), ("g", "9"), ("h", "7")] {
        assert_eq!(rows(&mut kb, &format!("c0gk0.chosen.{rule}(?n)")), definite(&[tag]), "{rule}");
    }
}

/// TWO NAMES THAT EACH HOLD IT ARE REFUSED where the callee's sort requires it for a call:
/// `Pred.good` reads `Tagged[B]`, and `p` and `q` each hold one, or are one. FAILS with the tie not
/// reported in `callers_own_guard`: each program loads and answers 7, `Colour`'s tag, with `p` at
/// `Loud`. THE CONTROL is one name, read as `Loud`'s.
#[test]
fn two_names_that_hold_a_calls_requirement_are_refused() {
    let body = CHOSEN.trim_end().strip_suffix("end").expect("the namespace's end");
    for spec in ["Big", "Tagged"] {
        let errs = load_errors_of(&format!(
            "{body}  rule tied[B](?x: B, ?n: Int64) :- require p: {spec}[B], require w: {spec}[B], Pred.good(?x, ?n)\n  \
             rule t(?n: Int64) :- tied[p = Loud, w = Colour](red, ?n)\nend\n"
        ));
        assert_eq!(errs.len(), 1, "{spec}: {errs:#?}");
        assert!(errs[0].contains("`p`") && errs[0].contains("`w`"), "{spec}: {errs:#?}");
    }
    let mut kb = load_kb_with(&format!(
        "{body}  rule one[B](?x: B, ?n: Int64) :- require p: Big[B], Pred.good(?x, ?n)\n  \
         rule t(?n: Int64) :- one[p = Loud](red, ?n)\nend\n"
    ));
    assert_eq!(rows(&mut kb, "c0gk0.chosen.t(?n)"), definite(&["9"]));
}

/// A BARE CHECK UNDER A REQUIREMENT THAT HOLDS `SortDomain[Y]` IS AT `Y`, as under a written
/// `SortDomain[Y]`, the control: at a value typed `X` each is refused, "expected Y, got X". FAILS
/// for `Rich` with the held one not read in `clause_domain_guard`: it loads.
#[test]
fn a_held_check_is_at_the_requirements_type() {
    for spec in ["SortDomain", "Rich"] {
        let errs = load_errors_of(&format!(
            "namespace c0gk0.at\n  import anthill.prelude.{{Bool}}\n  import anthill.reflect.{{SortDomain}}\n  \
             sort Rich\n    sort T = ?\n    requires SortDomain[T]\n    operation rich(x: T) -> Bool\n  end\n  \
             rule other[X, Y](?x: X, ?y: Y) :- {spec}[Y], SortDomain.check(?x, [], ?)\nend\n"
        ));
        assert_eq!(errs.len(), 1, "{spec}: {errs:#?}");
        assert!(errs[0].contains("expected Y, got X"), "{spec}: {errs:#?}");
    }
}

/// `inner` in `depth` applications of `wrap`, written with the brackets `open` and `close`.
fn in_boxes(depth: usize, wrap: &str, (open, close): (char, char), inner: &str) -> String {
    (0..depth).fold(inner.to_string(), |t, _| format!("{wrap}{open}{t}{close}"))
}

const NESTED: [usize; 2] = [3, 40];

/// A TYPE NESTED DEEPLY, OVER A SORT THAT REQUIRES `SortDomain` OF ITS PARAMETER, takes one step a
/// level: at a closed type (`anyBox`, `isBox`) and over a type parameter (`both`). `SortDomain`
/// requires `SortDomainFill`, so the provider of a type nested n deep holds the one of n - 1 twice.
/// FAILS by not ending, or out of memory, 40 deep, with a part of a provider handled at each place that holds it: in
/// the typer's resolution (`synth::GoalStack`), or in the search, where a finished provider stood
/// as a loose value (`Dictionary::into_stored`) and a substitution rebuilt a shared part at each
/// place (`RebuiltParts`). 3 deep is the control: it passes either way.
#[test]
fn a_deeply_nested_type_has_its_domain() {
    for depth in NESTED {
        let ty = |at: &str| in_boxes(depth, "LBox", ('[', ']'), at);
        let value = |at: &str| in_boxes(depth, "lbox", ('(', ')'), at);
        let mut kb = load_kb_with(&format!(
            "namespace c0gk0.deep\n  import anthill.reflect.{{SortDomain, SortDomainFill}}\n  sort Colour\n    \
             entity red\n    entity green\n    provides SortDomainFill[Colour] where\n      rule fill(red) :- true\n    \
             end\n  end\n  sort LBox[E]\n    requires SortDomain[E]\n    entity lbox(v: E)\n    \
             provides SortDomainFill[LBox[E]] where\n      rule fill(lbox(?v)) :- SortDomainFill[E].fill(?v)\n    \
             end\n  end\n  rule anyBox(?x: {}) :- true\n  rule open[A](?x: {}, ?a: A) :- SortDomain[A], true\n  \
             rule both(?n) :- open(?x, red), ?n <=> 1\n  \
             rule isBox(?n) :- SortDomain[{}].check({}, [], ?), ?n <=> 1\n  \
             rule isNoBox(?n) :- SortDomain[{}].check({}, [], ?), ?n <=> 1\nend\n",
            ty("Colour"),
            ty("A"),
            ty("Colour"),
            value("red"),
            ty("Colour"),
            value("green"),
        ));
        let one = in_boxes(depth, "lbox", ('(', ')'), "red").replace("lbox(", "lbox(v: ");
        assert_eq!(rows(&mut kb, "c0gk0.deep.anyBox(?x)"), definite(&[&one]), "{depth} deep");
        assert_eq!(rows(&mut kb, "c0gk0.deep.both(?n)"), definite(&["1"]), "{depth} deep");
        assert_eq!(rows(&mut kb, "c0gk0.deep.isBox(?n)"), definite(&["1"]), "{depth} deep");
        assert_eq!(rows(&mut kb, "c0gk0.deep.isNoBox(?n)"), definite(&[]), "{depth} deep");
    }
}

/// THE SAME OF ANY TWO SPECS WHERE ONE REQUIRES THE OTHER, and one sort provides both on one
/// condition: `High requires Low`, `Box` with `Low[Box[E]] :- High[E]` and `High[Box[E]] :- High[E]`,
/// for a rule of the specs (`deepRule`, `ground`) and an operation of them, at a closed type
/// (`deepRed`) and over the calling operation's type parameter (`deepOver`). FAILS as the test
/// above does, by not ending 40 deep; the operations, with the provider a call is stamped with
/// evaluated at each place that holds a part of it (`Dictionary::of_stored`). `green`, at which the rule of `Colour` does not hold, is the
/// control that the answer comes from the innermost value.
#[test]
fn a_deeply_nested_type_has_the_providers_of_two_specs() {
    for depth in NESTED {
        let ty = in_boxes(depth, "Box", ('[', ']'), "Colour");
        let value = |at: &str| in_boxes(depth, "box", ('(', ')'), at);
        let (red, green, over) = (value("red"), value("green"), value("x"));
        let mut kb = load_kb_with(&format!(
            "namespace c0gk0.deeper\n  import anthill.prelude.{{Int64}}\n  \
             sort Low\n    sort T = ?\n    rule low(?x)\n    operation lowest(x: T) -> Int64\n  end\n  \
             sort High\n    sort T = ?\n    requires Low[T]\n    rule high(?x)\n    \
             operation highest(x: T) -> Int64\n  end\n  \
             sort Colour\n    entity red\n    entity green\n    \
             provides Low[Colour] where\n      rule low(red) :- true\n    end\n    \
             provides High[Colour] where\n      rule high(red) :- true\n    end\n    \
             operation lowest(x: Colour) -> Int64 = match x\n      case red -> 5\n      case green -> 6\n    \
             operation highest(x: Colour) -> Int64 = Low.lowest(x)\n  end\n  \
             sort Box[E]\n    entity box(v: E)\n    \
             provides Low[Box[E]] :- High[E] where\n      rule low(box(?v)) :- High[E].high(?v)\n      \
             operation lowest(x: Box[E]) -> Int64 = match x\n        case box(v) -> High.highest(v)\n    end\n    \
             provides High[Box[E]] :- High[E] where\n      rule high(box(?v)) :- High[E].high(?v)\n      \
             operation highest(x: Box[E]) -> Int64 = match x\n        case box(v) -> High.highest(v)\n    end\n    \
             end\n  \
             rule viaHigh[A](?x: A) :- High[A], High.high(?x)\n  \
             operation useHigh[A](x: A) -> Int64 requires High[A] = High.highest(x)\n  \
             rule deepRule(?n) :- viaHigh({red}), ?n <=> 1\n  \
             rule noRule(?n) :- viaHigh({green}), ?n <=> 1\n  \
             rule ground(?n) :- High[{ty}].high({red}), ?n <=> 1\n  \
             operation deepRed() -> Int64 = useHigh({red})\n  \
             operation deepGreen() -> Int64 = useHigh({green})\n  \
             operation over[A](x: A) -> Int64 requires High[A] = useHigh({over})\n  \
             operation deepOver() -> Int64 = over(green)\nend\n",
        ));
        assert_eq!(rows(&mut kb, "c0gk0.deeper.deepRule(?n)"), definite(&["1"]), "{depth} deep");
        assert_eq!(rows(&mut kb, "c0gk0.deeper.noRule(?n)"), definite(&[]), "{depth} deep");
        assert_eq!(rows(&mut kb, "c0gk0.deeper.ground(?n)"), definite(&["1"]), "{depth} deep");
        let mut interp = Interpreter::new(kb);
        anthill_core::eval::builtins::register_standard_builtins(&mut interp);
        assert_eq!(called(&mut interp, "c0gk0.deeper.deepRed"), "5", "{depth} deep");
        assert_eq!(called(&mut interp, "c0gk0.deeper.deepGreen"), "6", "{depth} deep");
        assert_eq!(called(&mut interp, "c0gk0.deeper.deepOver"), "6", "{depth} deep");
    }
}

/// A TYPE COMPARED WITH ITSELF, nested deeply under a parameter with no declared variance, takes
/// one step a level: such a parameter is compared both ways. FAILS by not ending 40 deep with an
/// equal type on two carriers not answered at once (`types_compatible`). No provider is held twice
/// here, `MBox` requiring nothing.
#[test]
fn a_deeply_nested_type_is_compared_once_a_level() {
    for depth in NESTED {
        let ty = in_boxes(depth, "MBox", ('[', ']'), "A");
        let at_colour = in_boxes(depth, "MBox", ('[', ']'), "Colour");
        let mut kb = load_kb_with(&format!(
            "namespace c0gk0.same\n  sort Colour\n    entity red\n  end\n  sort MBox[E]\n    entity mbox(v: E)\n  end\n  \
             rule open[A](?x: {ty}, ?a: A) :- true\n  rule use(?x: {at_colour}) :- open(?x, red)\nend\n"
        ));
        let one = in_boxes(depth, "mbox", ('(', ')'), "red").replace("mbox(", "mbox(v: ");
        assert_eq!(rows(&mut kb, "c0gk0.same.use(?x)"), definite(&[&one]), "{depth} deep");
    }
}
