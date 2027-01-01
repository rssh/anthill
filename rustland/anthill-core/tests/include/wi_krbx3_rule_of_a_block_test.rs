//! WI-20261221-KRBX3 stage S4 — THE RULES THAT A SORT WRITES FOR A SPEC, in a `where` block or in its own
//! body: what such a rule requires, and the parts of the values it builds.
//!
//! BACKED OUT 2027-01-01, each part alone (the results are at the tests):
//!
//! * [require] a requirement in a rule of a block is read as nothing (`lower_own_parameter_spec_goals`
//!   leaves such a rule out);
//! * [added] the `fill` goal that the load adds to a rule of a block has no read
//!   (`lower_parameter_domain_goal`);
//! * [whole] a rule whose body is `true` gets no `fill` goal for a part (`type_rule_bodies`, the facts);
//! * [parts] the `check` is copied from the `fill` rule as the program writes it, without the goals of
//!   the parts that no goal gives a value (`fill_derive`'s `Parts`);
//! * [given] a `fill` rule's own value is not read (`given_by_fill_rule` gives no variable);
//! * [sort] the value of `rule fill(?x) :- …` has no type (`value_of_fill_rule` gives none);
//! * [goal] the argument of a `fill` goal is not compared with the goal's type
//!   (`constrain_check_test` holds no `fill`);
//! * [fact] the load reads no typed field in a head at a column with no type (`read_whole_fields`).

use crate::common::{load_kb_with, run_time_goal, show_value, try_load_kb_with};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term_view::TermView;

/// `Hue` has three constructors, and its `fill` leaves `hb` out.
const SORTS: &str = "
  sort Hue
    entity hr
    entity hg
    entity hb
    provides SortDomainFill[Hue] where
      rule fill(hr) :- true
      rule fill(hg) :- true
    end
  end
  sort Pick[T]
    rule pick(?x: T)
  end
  sort Loose[T]
    rule loose(?x)
  end
  sort Rank[T]
    rule rank(?x: T)
  end
  sort Colour
    entity red
    entity green
    provides Rank[Colour]
    rule rank(red) :- true
  end
";

fn program(body: &str) -> String {
    format!(
        "namespace krbx3b\n  import anthill.prelude.{{List, Bool, Int64}}\n  \
         import anthill.reflect.{{SortDomain, SortDomainFill}}\n{SORTS}\n{body}\nend\n"
    )
}

/// The answers of `krbx3b.{goal}(?x)`, each with whether it is unconditional.
#[track_caller]
fn answers(body: &str, goal: &str) -> Vec<(String, bool)> {
    let mut kb = load_kb_with(&program(body));
    let typed = run_time_goal(&mut kb, &format!("krbx3b.{goal}(?x)"));
    let x = typed.pos_arg(&kb, 0).expect("the query has an argument").to_value();
    let config = ResolveConfig { max_solutions: 20, max_steps: 20_000, ..ResolveConfig::default() };
    let (found, stats) = kb.resolve_with_stats(&[typed], &config).expect("the query is accepted");
    assert!(stats.errors.is_empty() && !stats.truncated, "`{goal}`: {:?}", stats.errors);
    found
        .iter()
        .map(|a| {
            let v = kb.reify_value(&x, &a.subst);
            (show_value(&kb, &v), a.is_definite())
        })
        .collect()
}

#[track_caller]
fn all_unconditional(body: &str, goal: &str, expected: &[&str]) {
    let expected: Vec<(String, bool)> = expected.iter().map(|a| (a.to_string(), true)).collect();
    assert_eq!(answers(body, goal), expected, "{body}\n  the query {goal}(?x)");
}

/// The one refusal of the program, which holds each of `texts`.
#[track_caller]
fn refused(body: &str, texts: &[&str]) {
    let errors = try_load_kb_with(&program(body)).err().unwrap_or_else(|| panic!("the program loads:\n{body}"));
    assert_eq!(errors.len(), 1, "one fault, one refusal: {errors:?}");
    for text in texts {
        assert!(errors[0].contains(text), "`{text}` is not in: {}", errors[0]);
    }
}

fn lbox(rest: &str) -> String {
    format!("  sort LBox[E]\n    entity lbox(v: E)\n{rest}\n  end\n  rule any(?x: LBox[Colour]) :- true")
}

/// A requirement at the sort's parameter in a `fill` rule holds by the condition of the provision, in
/// a block as beside a `provides` line. Without the condition the load refuses it, naming the
/// condition to write. Fails with [require]: the block's rule gave no value, with the condition and
/// without it. The two programs beside a `provides` line pass either way.
#[test]
fn a_requirement_in_a_rule_of_a_block_is_the_condition_of_the_provision() {
    let rule = "rule fill(lbox(?v)) :- SortDomain[E], SortDomainFill[E].fill(?v)";
    let both = ["lbox(v: red)", "lbox(v: green)"];
    all_unconditional(&lbox(&format!("    provides SortDomainFill[LBox[E]] :- SortDomain[E] where\n      {rule}\n    end")), "any", &both);
    all_unconditional(&lbox(&format!("    provides SortDomainFill[LBox[E]] :- SortDomain[E]\n    {rule}")), "any", &both);
    let named = ["a condition `SortDomain[T = E]` on `LBox`'s provision of `SortDomainFill`"];
    refused(&lbox(&format!("    provides SortDomainFill[LBox[E]] where\n      {rule}\n    end")), &named);
    refused(&lbox(&format!("    provides SortDomainFill[LBox[E]]\n    {rule}")), &named);
}

/// The same for the requirement of another sort. Fails with [require].
#[test]
fn a_requirement_of_another_sort_is_the_condition_too() {
    let of = |condition: &str| {
        lbox(&format!(
            "    provides Loose[LBox[E]]{condition} where\n      rule loose(lbox(?v)) :- Rank[E], true\n    end"
        )) + "\n  rule one(1) :- Loose[LBox[Colour]].loose(lbox(red))"
    };
    all_unconditional(&of(" :- Rank[E]"), "one", &["1"]);
    refused(&of(""), &["the provision of `Loose` states none: write `:- Rank[T = E]` on the provision"]);
}

/// `Pick` writes its column's type, so a part of the value that `pick` builds gets a value at the type
/// of its field, and the provision states the condition for it. Fails with [added] and [whole]: the rule of the
/// block loaded with the condition `Rank[E]` alone, and gave no answer.
#[test]
fn a_part_of_a_built_value_needs_the_condition_at_its_type() {
    let of = |condition: &str, body: &str| {
        lbox(&format!(
            "    provides Pick[LBox[E]]{condition} where\n      rule pick(lbox(?v)) :- {body}\n    end"
        )) + "\n  rule one(?x: LBox[Colour]) :- Pick[LBox[Colour]].pick(?x)"
    };
    let named = ["a condition `SortDomainFill[T = E]` on `LBox`'s provision of `Pick`"];
    for body in ["true", "?v <=> ?w", "Rank[E].rank(?v)"] {
        refused(&of(" :- Rank[E]", body), &named);
    }
    let both = " :- Rank[E], SortDomainFill[E]";
    all_unconditional(&of(both, "true"), "one", &["lbox(v: red)", "lbox(v: green)"]);
    all_unconditional(&of(both, "?v <=> ?w"), "one", &["lbox(v: red)", "lbox(v: green)"]);
    all_unconditional(&of(both, "Rank[E].rank(?v)"), "one", &["lbox(v: red)"]);
}

const BX: &str = "  sort Bx\n    entity bx(v: Hue)\n    --\n  end\n";

/// A rule with the body `true` builds the values that the same rule with a goal builds. Fails with
/// [whole]: `bx(v: ?)`, with no condition.
#[test]
fn a_rule_with_the_body_true_gives_each_part_a_value() {
    let both = ["bx(v: hr)", "bx(v: hg)"];
    for body in ["true", "?v <=> ?w"] {
        let pick = format!("provides Pick[Bx] where\n      rule pick(bx(?v)) :- {body}\n    end");
        let of_pick = BX.replace("--", &pick) + "  rule one(?x: Bx) :- Pick[Bx].pick(?x)";
        all_unconditional(&of_pick, "one", &both);
        let fill = format!("provides SortDomainFill[Bx] where\n      rule fill(bx(?v)) :- {body}\n    end");
        all_unconditional(&(BX.replace("--", &fill) + "  rule one(?x: Bx) :- true"), "one", &both);
    }
}

/// The four ways to write one `fill` rule have one `check`: it holds of `bx(v: hr)`, fails of `bx(v:
/// hb)`, waits for a part with no value, and lists none. `narrowAndFill` then gives the part its
/// values. Fails with [parts]. The junk is a part that a fact gives with no type.
#[test]
fn the_check_made_of_a_fill_rule_tests_each_part() {
    for rule in [
        "rule fill(bx(v: ?v)) :- true",
        "rule fill(bx(v: ?v)) :- SortDomainFill[Hue].fill(?v)",
        "rule fill(?b) :- ?b <=> bx(v: ?v)",
        "rule fill(?b) :- ?b <=> bx(v: ?v), SortDomainFill[Hue].fill(?v)",
    ] {
        let fill = format!("provides SortDomainFill[Bx] where\n      {rule}\n    end");
        let body = BX.replace("--", &fill)
            + "  fact good(bx(v: hr))
  fact open(bx(v: ?))
  fact junk(hb)
  fact part(bx(v: ?v), ?v)
  rule holds(?x) :- good(?x), SortDomain[Bx].check(?x, [], ?)
  rule waits(?x) :- open(?x), SortDomain[Bx].check(?x, [], ?)
  rule fails(1) :- open(?x), SortDomain[Bx].check(?x, [], ?), part(?x, ?v), junk(?v)
  rule lists(?y: Bx) :- open(?x), SortDomain[Bx].narrowAndFill(?x, ?y)";
        all_unconditional(&body, "holds", &["bx(v: hr)"]);
        let waits = answers(&body, "waits");
        assert_eq!(waits.len(), 1, "{rule}: {waits:?}");
        assert!(!waits[0].1, "{rule}: the check waits for the part: {waits:?}");
        all_unconditional(&body, "fails", &[]);
        all_unconditional(&body, "lists", &["bx(v: hr)", "bx(v: hg)"]);
    }
}

/// Proposal 060 §8: the field of an entity is a typed position, also inside a fact of a relation with
/// no types, and the `check` runs there. Fails with [fact]. A value at the fact's own column has no
/// type and loads; so does a part with no value.
#[test]
fn a_left_out_value_in_a_fact_is_refused_at_its_field() {
    let bx = BX.replace("--", "");
    let of = |item: &str| format!("{bx}  {item}");
    let named = ["expected a value of `Hue`, got `hb`, which the `fill` rules of `Hue` leave out"];
    for item in ["fact p(bx(v: hb))", "fact p([bx(v: hb)])", "rule p(bx(v: hb)) :- true"] {
        refused(&of(item), &named);
    }
    all_unconditional(&of("fact p(bx(v: hg))"), "p", &["bx(v: hg)"]);
    all_unconditional(&of("fact p(hb)"), "p", &["hb"]);
}

/// A `fill` RULE GIVES VALUES OF ITS SORT (user, 2027-01-01): one that takes its value from a goal
/// with no type is refused, as the whole value and as a part in the head. `any(?x)` answered `7`,
/// and `box(v: 7)`. Nothing can narrow the whole value, for the sort's `check` is made of the rule.
/// Fails with [given] (`given_by_fill_rule` gives no variable): the first three load.
///
/// CONTROLS: a typed source, a constructor in the head, a part that is narrowed, and a part whose
/// type the head writes give the values of the sort.
#[test]
fn a_fill_rule_takes_no_value_from_an_untyped_goal() {
    let program = |sort: &str| {
        format!(
            "namespace krbx3g
  import anthill.reflect.{{SortDomain, SortDomainFill}}
  sort Colour
    entity red
    entity green
  end
  fact src(7)
  fact src(red)
  fact src(hg)
  {sort}
  rule any(?x: S) :- true
end
"
        )
    };
    let hue = |rule: &str| {
        program(&format!(
            "sort S\n    entity hr\n    entity hg\n    provides SortDomainFill[S] where\n      {rule}\n    end\n  end\n  \
             entity Source(h: S)\n  fact Source(hg)"
        ))
    };
    let boxed = |rule: &str| {
        let sort = format!(
            "sort S\n    entity box(v: Colour)\n    provides SortDomainFill[S] where\n      {rule}\n    end\n  end\n  entity hg"
        );
        program(&sort)
    };
    let constructor = "write a constructor of `S` in the head";
    for (text, says) in [
        (hue("rule fill(?x) :- src(?x)"), constructor),
        (hue("rule fill(?x) :- src(?y), ?x <=> ?y"), constructor),
        (boxed("rule fill(box(?v)) :- src(?v)"), "narrow it: `SortDomain[Colour].narrowAndFill(?v, ?y)`"),
        (boxed("rule fill(?x) :- ?x <=> box(?v), src(?v)"), "narrow it: `SortDomain[Colour].narrowAndFill(?v, ?y)`"),
    ] {
        let errors = crate::common::load_errors_of(&text);
        assert!(errors.len() == 1 && errors[0].contains(says), "{text}: {says}, got {errors:#?}");
    }
    for (text, values) in [
        (hue("rule fill(?x) :- Source(?x)"), "hg"),
        (hue("rule fill(hg) :- src(hg)"), "hg"),
        (boxed("rule fill(box(?w)) :- src(?v), SortDomain[Colour].narrowAndFill(?v, ?w)"), "box(v: red)"),
        (boxed("rule fill(box(?v: Colour)) :- src(?v)"), "box(v: red)"),
    ] {
        let mut kb = load_kb_with(&text);
        let answers = crate::common::query_unary(&mut kb, "krbx3g.any");
        let shown: Vec<_> = answers.iter().map(|(v, sure)| (crate::common::show_value(&kb, v), *sure)).collect();
        assert_eq!(shown, [(values.to_string(), true)], "{text}");
    }
}

/// A `fill` RULE GIVES NO VALUE OF ANOTHER SORT: `any(?x)` at `S` answered `red`, a `Colour`. The
/// rule's variable has the type of its sort. Fails with [sort]: the first two load.
///
/// CONTROLS: a value that the body builds, and one of the sort's own parameter.
#[test]
fn a_fill_rule_gives_values_of_its_own_sort() {
    let sort = |rule: &str| {
        format!(
            "sort S[E]\n    entity sb(v: E)\n    provides SortDomainFill[S[E]] where\n      {rule}\n    end\n  end\n  \
             entity Source(h: Colour)\n  fact Source(red)\n  rule any(?x: S[Colour]) :- true"
        )
    };
    for (rule, says) in [
        ("rule fill(?x) :- ?x <=> red", "got Colour"),
        ("rule fill(?x) :- Source(?x)", "got Colour"),
        ("rule fill(?x) :- ?x <=> sb(3)", "expected E, got Int64"),
    ] {
        let errors = crate::common::load_errors_of(&program(&sort(rule)));
        assert!(errors.len() == 1 && errors[0].contains(says), "{rule}: {says}, got {errors:#?}");
    }
    all_unconditional(&sort("rule fill(?x) :- ?x <=> sb(?v), SortDomainFill[E].fill(?v)"), "any", &["sb(v: red)", "sb(v: green)"]);
}

/// A `fill` GOAL GIVES VALUES OF ITS TYPE, so one at another type than its argument's is refused:
/// `other(?x)` over `rule other(?x: Colour) :- SortDomainFill[Hue].fill(?x)` answered `hr`. In a
/// side of `|` too, and at a type parameter. Fails with [goal]: all four load.
///
/// CONTROLS: the same goals at the type of the argument, a type argument that the goal leaves out,
/// and a variable with no type, which a goal before the `fill` gives a value of any type.
#[test]
fn a_fill_goal_gives_no_value_of_another_type() {
    for (rule, says) in [
        ("rule other(?x: Colour) :- SortDomainFill[Hue].fill(?x)", "expected Hue, got Colour"),
        ("rule other(?x: Colour) :- SortDomainFill[Hue].fill(?y), ?x <=> ?y", "expected Hue, got Colour"),
        ("rule other(?x: Colour) :- (SortDomainFill[Hue].fill(?x) | rank(?x))", "expected Hue, got Colour"),
        ("rule other[A, B](?x: List[A], ?y: B) :- SortDomainFill[List[B]].fill(?x)", "expected List[T = B], got List[T = A]"),
    ] {
        let rule = rule.replace("rank(", "isColour(");
        let text = format!("{rule}\n  rule isColour(?x: Colour) :- true");
        let errors = crate::common::load_errors_of(&program(&text));
        assert!(errors.len() == 1 && errors[0].contains(says), "{rule}: {says}, got {errors:#?}");
    }
    let both = ["red", "green"];
    all_unconditional("rule own(?x: Colour) :- SortDomainFill[Colour].fill(?x)", "own", &both);
    all_unconditional("rule side(?x: Colour) :- (SortDomainFill[Colour].fill(?x) | ?x <=> red)", "side", &both);
    all_unconditional(
        "entity box(l: List[Colour])\n  fact held(box([red]))\n  \
         rule left(?x: List[Colour]) :- held(box(?x)), SortDomainFill[List].fill(?x)",
        "left",
        &["[red]"],
    );
    all_unconditional("fact raw(7)\n  fact raw(red)\n  rule untyped(?x) :- raw(?x), SortDomainFill[Hue].fill(?x)", "untyped", &["7", "red"]);
}
