//! WI-20261221-KRBX3 — A RULE OF A SORT CALLS A RULE THAT A SORT ONLY DECLARES. `rule pick(?x: T)` of
//! `sort Pick[T]` has no body: each type that provides `Pick` writes its own. A rule of `Pick`
//! with a body calls it, as an operation of `Pick` calls an operation that `Pick` only declares, and
//! so does a rule of `sort W[A] requires Pick[A]`. The caller's goal, `Pick[Colour].both(?x, ?y)`,
//! says which provider answers. Before, the load refused every such goal, and the library wrote
//! `narrowAndFill` with no body for it.
//!
//! BACKED OUT, each part alone (the results are at the tests):
//!
//! * [call] no goal at a parameter of the rule's sort reads the sort's requirement;
//! * [type] a goal that writes no type is given none before the rule is typed;
//! * [first] a goal with no type is at the sort's parameter where the rule writes a requirement;
//! * [name] the requirement that a sort states keeps the parameter's full name, so it is another
//!   one than the `Pick[E]` that a rule writes.

use crate::common::{load_errors_of, load_kb_with, run_time_goal, show_value};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term_view::TermView;

/// The whole program: `in_pick` is written in `sort Pick`, `rules` beside it.
fn program(in_pick: &str, rules: &str) -> String {
    format!(
        "namespace krbx3p
  import anthill.prelude.{{List, Bool, Int64, String}}
  sort Pick[T]
    rule pick(?x: T)
{in_pick}
  end
  sort Colour
    entity red
    entity green
    provides Pick[Colour] where
      rule pick(red) :- true
    end
  end
  sort Size
    entity small
    entity large
    provides Pick[Size] where
      rule pick(small) :- true
    end
  end
  sort Bare
    entity bare
  end
{rules}
end
"
    )
}

/// The answers of the query `u(?x)` over the program, in their order; each is unconditional.
#[track_caller]
fn answers(in_pick: &str, rules: &str) -> Vec<String> {
    let mut kb = load_kb_with(&program(in_pick, rules));
    let goal = run_time_goal(&mut kb, "krbx3p.u(?x)");
    let x = goal.pos_arg(&kb, 0).expect("the query has an argument").to_value();
    let config = ResolveConfig { max_solutions: 50, ..ResolveConfig::default() };
    let (found, stats) = kb.resolve_with_stats(&[goal], &config).expect("the query is typed");
    assert!(stats.errors.is_empty(), "faults: {:?}", stats.errors);
    assert!(found.iter().all(|a| a.is_definite()), "an answer is conditional");
    found
        .iter()
        .map(|a| {
            let v = kb.reify_value(&x, &a.subst);
            show_value(&kb, &v)
        })
        .collect()
}

#[track_caller]
fn refused(in_pick: &str, rules: &str, expected: &str) {
    let errors = load_errors_of(&program(in_pick, rules));
    assert!(
        errors.iter().any(|e| e.contains(expected)),
        "{in_pick}\n{rules}\n  expected {expected}\n  got {errors:#?}"
    );
}

/// In the sort itself, in each spelling of the goal. [call] fails it, at load, and [type] fails the
/// two spellings with no type.
#[test]
fn a_rule_of_the_sort_calls_the_rule_that_it_declares() {
    for goal in ["Pick[T].pick", "Pick.pick", "pick"] {
        let both = format!("    rule both(?x: T, ?y: T) :- {goal}(?x), {goal}(?y)");
        // The provider is that of the type the caller writes, and another type has its own.
        assert_eq!(answers(&both, "  rule u(?x: Colour) :- Pick[Colour].both(?x, red)"), ["red"], "{goal}");
        assert_eq!(answers(&both, "  rule u(?x: Size) :- Pick[Size].both(?x, small)"), ["small"], "{goal}");
        assert!(answers(&both, "  rule u(?x: Size) :- Pick[Size].both(?x, large)").is_empty(), "{goal}");
    }
    // Under `not`, in one of two alternatives, for the parts of a list, and through a second rule of
    // the sort.
    for (in_pick, call, expected) in [
        ("    rule other(?x: T) :- not(pick(?x))", "?x <=> green, Pick[Colour].other(?x)", "green"),
        ("    rule other(?x: T) :- (pick(?x) | false)", "Pick[Colour].other(?x)", "red"),
        ("    rule one(?x: T) :- pick(?x)\n    rule other(?x: T) :- one(?x)", "Pick[Colour].other(?x)", "red"),
        ("    rule all(?l: List[T]) :- ?l <=> [?a, ?b], pick(?a), pick(?b)", "Pick[Colour].all([?x, red])", "red"),
    ] {
        assert_eq!(answers(in_pick, &format!("  rule u(?x: Colour) :- {call}")), [expected], "{in_pick}");
    }
}

/// In a sort that writes the requirement, and in one whose requirement holds it. [call] fails it, at
/// load, and [type] fails the goals with no type.
#[test]
fn a_rule_of_a_sort_with_the_requirement_calls_it() {
    for goal in ["Pick[A].pick", "Pick.pick"] {
        for requires in ["requires Pick[A]", "requires P: Pick[A]", "requires High[A]"] {
            let rules = format!(
                "  sort High[T]\n    requires Pick[T]\n    operation h(x: T) -> Bool = true\n  end\n  \
                 sort HighSize\n    provides High[Size]\n  end\n  \
                 sort W[A]\n    {requires}\n    entity w(a: A)\n    rule has(?x: A) :- {goal}(?x)\n  end\n  \
                 rule u(?x: Size) :- W[Size].has(?x)"
            );
            assert_eq!(answers("", &rules), ["small"], "{requires}, {goal}");
        }
    }
    // Two parameters: each goal at the one that it writes.
    assert_eq!(
        answers(
            "",
            "  sort W[A, B]\n    requires Pick[A]\n    requires Pick[B]\n    entity w(a: A, b: B)\n    \
             rule has(?x: A, ?y: B) :- Pick[A].pick(?x), Pick[B].pick(?y)\n  end\n  \
             rule u(?x: Colour) :- W[Colour, Size].has(?x, small)",
        ),
        ["red"],
    );
}

/// A rule that writes the requirement passes it to such a rule. [name] fails it, at load, and so do
/// [call] and [type], which refuse `one`.
#[test]
fn a_rule_that_writes_the_requirement_passes_it() {
    let one = "    rule one(?x: T) :- pick(?x)";
    let w = "  sort W[A]\n    requires Pick[A]\n    entity w(a: A)\n    rule has(?x: A) :- Pick[A].pick(?x)\n  end\n";
    for call in ["Pick[E].one(?x)", "Pick.one(?x)", "W[E].has(?x)", "W.has(?x)"] {
        let rules = format!("{w}  rule r[E](?x: E) :- Pick[E], {call}\n  rule u(?x: Size) :- r(?x)");
        assert_eq!(answers(one, &rules), ["small"], "{call}");
    }
    // One that writes none is refused, as before.
    refused(one, "  rule r[E](?x: E) :- Pick[E].one(?x)", "the clause declares none");
}

/// A rule of the sort that writes a requirement at a type parameter of its own reads that one where
/// the goal writes no type, and the sort's where it writes `Pick[T]`. [first] fails it, at load, and
/// [call] does.
#[test]
fn a_requirement_that_the_rule_writes_comes_first() {
    assert_eq!(
        answers(
            "    rule has[A](?x: A, ?y: T) :- Pick[A], Pick.pick(?x), Pick[T].pick(?y)",
            "  rule u(?x: Colour) :- Pick[Size].has(?x, small)",
        ),
        ["red"],
    );
}

/// What the load refuses. The first four hold a goal's value to the type it is at, in the two
/// spellings: with [type] and with [call] one that writes no type is refused for another reason or
/// loads, and with [first] the fourth is. The refusal under two names is [call]'s too. The others
/// have a refusal of their own with each part backed out, by design.
#[test]
fn the_load_refuses_the_other_calls() {
    let w = |requires: &str, body: &str| {
        format!("  sort W[A, B]\n{requires}    entity w(a: A, b: B)\n    rule has(?x: A, ?z: Bare) :- {body}\n  end")
    };
    refused("    rule q(?z: Bare) :- pick(?z)", "", "expected T, got Bare");
    refused("    rule q(?z: Bare) :- Pick[T].pick(?z)", "", "expected T, got Bare");
    refused("", &w("    requires Pick[A]\n", "Pick.pick(?z)"), "expected A, got Bare");
    refused("", "  rule q[E](?x: E, ?z: Bare) :- Pick[E], Pick.pick(?z)", "expected E, got Bare");
    // A type with no provider, at the caller.
    refused("    rule one(?x: T) :- pick(?x)", "  rule u(?x: Bare) :- Pick[Bare].one(?x)", "no provider answers `krbx3p.Pick[T = krbx3p.Bare]`");
    // No requirement, two that the goal does not choose between, and two names at one type.
    refused("", &w("", "Pick[A].pick(?x)"), "or its sort (`requires Pick[T = A]`)");
    refused("", &w("    requires Pick[A]\n    requires Pick[B]\n", "Pick.pick(?x)"), "at 2 types, and the goal says none of them");
    refused("", &w("    requires P: Pick[A]\n    requires Q: Pick[A]\n", "Pick[A].pick(?x)"), "under two names, `P` and `Q`");
}
