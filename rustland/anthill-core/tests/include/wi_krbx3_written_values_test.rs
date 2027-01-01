//! WI-20261221-KRBX3 stage S4 (proposal 060 §8, proposal 077.1 §7) — THE LOAD RUNS THE `check` ON
//! EACH VALUE THAT THE PROGRAM WRITES AT A TYPED POSITION. A sort that writes its `fill` rules by
//! hand leaves out values that its constructors build: `Pair` below holds the pairs of two different
//! colours. At a type that provides no `SortDomain` the load runs the goals of the `fill` rule that
//! are no `fill` goals.
//!
//! BACKED OUT, each part alone: the parts are named at the tests.

use crate::common::{load_errors_of, load_kb_with, run_time_goal, show_value};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term_view::TermView;
use anthill_core::kb::KnowledgeBase;

const SORTS: &str = "
  sort Colour
    entity red
    entity green
    entity blue
  end
  sort Pair
    entity pair(a: Colour, b: Colour)
    provides SortDomainFill[Pair] where
      rule fill(pair(?a, ?b)) :- SortDomainFill[Colour].fill(?a), SortDomainFill[Colour].fill(?b), ?a !== ?b
    end
  end
  sort Two[E]
    entity two(lo: E, hi: E)
    provides SortDomainFill[Two[E]] where
      rule fill(two(?x, ?y)) :- SortDomainFill[E].fill(?x), SortDomainFill[E].fill(?y), ?x !== ?y
    end
  end
  -- holds a function, so it provides no `SortDomain`
  sort Nest
    entity leaf(f: (Int64) -> Int64)
    entity node(l: Nest, n: Int64)
    provides SortDomainFill[Nest] where
      rule fill(leaf(?f)) :- SortDomainFill[(Int64) -> Int64].fill(?f)
      rule fill(node(?l, ?n)) :- SortDomainFill[Nest].fill(?l), SortDomainFill[Int64].fill(?n), ?n !== 0
    end
  end
  sort Mk[T]
    rule mk(?x: T)
  end
  entity holder(p: Pair)
  operation inc(n: Int64) -> Int64 = n + 1
  operation dec(n: Int64) -> Int64 = n - 1
  rule isPair(?p: Pair) :- true
  rule arePairs(?l: List[Pair]) :- true
  rule isTwo(?t: Two[(Int64) -> Int64]) :- true
";

fn program(body: &str) -> String {
    format!(
        "namespace krbx3w\n  import anthill.prelude.{{List, Int64}}\n  \
         import anthill.reflect.{{SortDomain, SortDomainFill}}\n{SORTS}\n  {body}\nend\n"
    )
}

/// Each program of `loads` loads, and each of `refused` is refused with one error, which has the
/// words beside it.
#[track_caller]
fn judged(loads: &[&str], refused: &[(&str, &str)]) {
    let mut wrong = Vec::new();
    for body in loads {
        let errors = load_errors_of(&program(body));
        if !errors.is_empty() {
            wrong.push(format!("{body}\n  is refused: {errors:?}"));
        }
    }
    for (body, words) in refused {
        let errors = load_errors_of(&program(body));
        if errors.len() != 1 || !errors[0].contains(words) {
            wrong.push(format!("{body}\n  expected one error with `{words}`, got {errors:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The answers of `krbx3w.{relation}(?x)`, each with whether it is unconditional.
fn answers(kb: &mut KnowledgeBase, relation: &str) -> Vec<(String, bool)> {
    let goal = run_time_goal(kb, &format!("krbx3w.{relation}(?x)"));
    let x = goal.pos_arg(kb, 0).expect("the query has an argument").to_value();
    let (answers, stats) = kb
        .resolve_with_stats(&[goal], &ResolveConfig::default())
        .unwrap_or_else(|refused| panic!("`{relation}` is refused: {refused}"));
    assert!(stats.errors.is_empty(), "`{relation}` faults: {:?}", stats.errors);
    answers
        .iter()
        .map(|a| {
            let v = kb.reify_value(&x, &a.subst);
            (show_value(kb, &v), a.is_definite())
        })
        .collect()
}

const LEAVES_OUT: &str = "leave out";
const CANNOT_TELL: &str = "of which the load cannot tell whether it is a";

/// The table of proposal 060 §8, at each place that a program writes a value: a goal, `<=>`, a list,
/// a fact, an operation's body, a constant.
#[test]
fn a_written_value_is_checked_when_the_program_is_loaded() {
    judged(
        &[
            "rule good(?n: Int64) :- isPair(pair(a: red, b: green)), ?n <=> 1",
            "rule good(?n: Int64) :- ?x <=> pair(a: red, b: green), isPair(?x), ?n <=> 1",
            "rule good(?n: Int64) :- arePairs([pair(a: red, b: green), pair(a: green, b: blue)]), ?n <=> 1",
            "fact holder(p: pair(a: red, b: green))",
            "operation mk() -> Pair = pair(a: red, b: green)",
            "const p0: Pair = pair(a: red, b: green)",
        ],
        &[
            ("rule bad(?n: Int64) :- isPair(pair(a: red, b: red)), ?n <=> 1", LEAVES_OUT),
            ("rule bad(?c: Colour) :- isPair(pair(a: red, b: ?c))", CANNOT_TELL),
            ("rule bad(?n: Int64) :- ?x <=> pair(a: red, b: red), isPair(?x), ?n <=> 1", LEAVES_OUT),
            ("rule bad(?c: Colour) :- ?x <=> pair(a: red, b: ?c), isPair(?x)", CANNOT_TELL),
            ("rule bad(?n: Int64) :- arePairs([pair(a: red, b: green), pair(a: red, b: red)]), ?n <=> 1", LEAVES_OUT),
            ("fact holder(p: pair(a: red, b: red))", LEAVES_OUT),
            ("operation mk() -> Pair = pair(a: red, b: red)", LEAVES_OUT),
            ("operation mk(c: Colour) -> Pair = pair(a: red, b: c)", CANNOT_TELL),
            ("const p0: Pair = pair(a: red, b: red)", LEAVES_OUT),
        ],
    );
}

/// Where the load cannot tell, the clause narrows the value: by `narrowAndFill`, or by a typed
/// variable of its head.
#[test]
fn a_value_that_waits_is_narrowed() {
    let mut kb = load_kb_with(&program(
        "rule withRed(?c: Colour) :- SortDomain[Pair].narrowAndFill(pair(a: red, b: ?c), ?p), isPair(?p)\n  \
         rule redPair(?p: Pair) :- ?p <=> pair(a: red, b: ?c)",
    ));
    let sure = |values: &[&str]| values.iter().map(|v| (v.to_string(), true)).collect::<Vec<_>>();
    assert_eq!(answers(&mut kb, "withRed"), sure(&["green", "blue"]));
    assert_eq!(answers(&mut kb, "redPair"), sure(&["pair(a: red, b: green)", "pair(a: red, b: blue)"]));
}

/// A pattern with a variable in the head of a provider's rule, at a column that the spec's
/// declaration types, gives values of that type alone. [pattern] not tested: `mk` answers a pair
/// whose second colour is open, unconditionally. CONTROL: the value is passed, and the pattern
/// meets it.
#[test]
fn a_pattern_of_a_providers_rule_gives_values_of_its_type() {
    let pairs = SORTS.replace(
        "?a !== ?b\n    end\n  end",
        "?a !== ?b\n    end\n    provides Mk[Pair] where\n      rule mk(pair(red, ?b)) :- true\n    end\n  end",
    );
    let mut kb = load_kb_with(&program(
        "rule via(?p: Pair) :- Mk[Pair].mk(?p)\n  rule passed(?n: Int64) :- Mk[Pair].mk(pair(a: red, b: blue)), ?n <=> 1",
    ).replace(SORTS, &pairs));
    let sure = |values: &[&str]| values.iter().map(|v| (v.to_string(), true)).collect::<Vec<_>>();
    assert_eq!(answers(&mut kb, "via"), sure(&["pair(a: red, b: green)", "pair(a: red, b: blue)"]));
    assert_eq!(answers(&mut kb, "passed"), sure(&["1"]));
}

/// Proposal 077.1 §7 — "The load does this at every type, also at one that provides no
/// `SortDomain`": the goals of the `fill` rule that are no `fill` goals, here `?x !== ?y` and `?n !==
/// 0`, at each construction in the value. [goals] not run: each value at such a type is refused, the
/// load having no test that tells.
#[test]
fn at_a_type_with_no_test_the_goals_of_the_fill_rule_decide() {
    judged(
        &[
            "operation ok() -> Two[Int64] = two(lo: 1, hi: 2)",
            "operation fns2() -> Two[(Int64) -> Int64] = two(lo: inc, hi: dec)",
            "rule good(?n: Int64) :- isTwo(two(lo: inc, hi: dec)), ?n <=> 1",
            "operation n() -> Nest = node(l: node(l: leaf(f: inc), n: 2), n: 1)",
            "operation n() -> List[Nest] = [leaf(f: inc), node(l: leaf(f: dec), n: 3)]",
        ],
        &[
            ("operation same() -> Two[Int64] = two(lo: 1, hi: 1)", LEAVES_OUT),
            ("operation fns() -> Two[(Int64) -> Int64] = two(lo: inc, hi: inc)", LEAVES_OUT),
            ("rule bad(?n: Int64) :- isTwo(two(lo: inc, hi: inc)), ?n <=> 1", LEAVES_OUT),
            ("operation n() -> Nest = node(l: leaf(f: inc), n: 0)", LEAVES_OUT),
            ("operation n() -> Nest = node(l: node(l: leaf(f: inc), n: 0), n: 1)", LEAVES_OUT),
            (
                "rule bad(?g: (Int64) -> Int64) :- isTwo(two(lo: inc, hi: ?g))",
                "provides no `SortDomain`, so nothing can test it when the program runs",
            ),
            ("operation par(f: (Int64) -> Int64) -> Two[(Int64) -> Int64] = two(lo: inc, hi: f)", CANNOT_TELL),
        ],
    );
}

/// WHAT A `fill` RULE SAYS OF TWO PARTS, over a sort that provides no `SortDomain`. `Same` holds the
/// values with two equal colours, so nothing proves `same(inc, a, b)`; with the answers of its goals
/// read part by part, each part a variable, it loaded. `Any` holds every value, and says it with the
/// value in the head or in the body: with the `fill` goals of a part that the body builds run, the
/// second spelling was refused. Fails with each of the two out, alone. CONTROL: a value that is written whole is decided.
#[test]
fn a_fill_rule_with_no_sort_domain_is_read_by_what_it_says() {
    let sort = |name: &str, ctor: &str, rule: &str| {
        format!(
            "sort {name}\n    entity {ctor}(f: (Int64) -> Int64, a: Colour, b: Colour)\n    \
             provides SortDomainFill[{name}] where\n      rule {rule}\n    end\n  end\n  "
        )
    };
    let (a, b) = ("SortDomainFill[Colour].fill(?a)", "SortDomainFill[Colour].fill(?b)");
    let same = sort("Same", "same", &format!("fill(same(?f, ?a, ?a)) :- {a}"));
    let joined = sort("Same", "same", &format!("fill(same(?f, ?a, ?b)) :- {a}, ?a <=> ?b"));
    let in_head = sort("Any", "any", &format!("fill(any(?f, ?a, ?b)) :- {a}, {b}"));
    let in_body = sort("Any", "any", &format!("fill(?x) :- ?x <=> any(?f, ?a, ?b), {a}, {b}"));
    let of_same = "operation mk(a: Colour, b: Colour) -> Same = same(inc, a, b)";
    let of_any = "operation mk(a: Colour, b: Colour) -> Any = any(inc, a, b)";
    let whole = "operation mk() -> Same = same(inc, red, red)";
    let other = "operation mk() -> Same = same(inc, red, green)";
    judged(
        &[
            &format!("{in_head}{of_any}"),
            &format!("{in_body}{of_any}"),
            &format!("{same}{whole}"),
            &format!("{joined}{whole}"),
        ],
        &[
            (&format!("{same}{of_same}"), CANNOT_TELL),
            (&format!("{joined}{of_same}"), CANNOT_TELL),
            (&format!("{same}{other}"), LEAVES_OUT),
            (&format!("{joined}{other}"), LEAVES_OUT),
        ],
    );
}
