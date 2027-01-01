//! WI-20261124-YFD7F, stages S1–S3 — a typed column is not checked again at a call whose
//! argument the caller has established at the column's type.
//!
//! THE CASE. `rule memT(?x: Int64, ?l: List[T = Int64]) :- (?l <=> cons(head: ?x, tail: ?)) |
//! (?l <=> cons(head: ?, tail: ?t), memT(?x, ?t))` checked and filled `?l` at EVERY call, its
//! own recursion on the tail included: the fill walks a ground list whole, so a membership of
//! the last element of `[1, …, n]` walked every tail once per level, and each level's fill was
//! still pending when the next opened. MEASURED (release CLI, the fewest `--max-steps` that
//! answer, n = 25 / 50 / 100): 2097 / 7322 / 27147, where `memX`, the same rule with `?l`
//! unannotated — its inferred type concrete, so unchecked — took 396 / 796 / 1596; and `memU`,
//! with neither column written — `?l` inferred `List[T = ?e]`, checked — 1997 / 7122 / 26747.
//! At n = 400 `memT` was 18.55 s / 7.67 GB.
//!
//! THE CHANGE. A goal passed its callee the mark that the argument was established, and the callee
//! then ran no test for that column. Since WI-20261221-KRBX3 (proposal 060, "The rule") no call
//! runs a test for a column at all: the load proves each argument, and the caller gives a variable
//! its values. So the mark is gone, and what this file states of the steps holds for every call.
//!
//! BACK-OUT: the steps of `memT`, `memU` and `memX` were quadratic where each call walked its list,
//! as the ticket measured them. What else the file states held before that ticket and holds now,
//! BY DESIGN: a query's argument is typechecked, and the values of a list come from the caller.

use crate::common::{assert_refused_naming, load_errors_of, load_kb_with, query_pattern_term};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::KnowledgeBase;

const PROGRAM: &str = r#"
namespace yfd7ft
  import anthill.prelude.{List, Int64, Bool, String, Float, Option, PartialEq}
  import anthill.prelude.List.{cons, nil}
  import anthill.prelude.Numeric.{add}

  rule memT(?x: Int64, ?l: List[T = Int64]) :- (?l <=> cons(head: ?x, tail: ?)) | (?l <=> cons(head: ?, tail: ?t), memT(?x, ?t))
  rule memX(?x: Int64, ?l) :- (?l <=> cons(head: ?x, tail: ?)) | (?l <=> cons(head: ?, tail: ?t), memX(?x, ?t))
  rule memU(?x, ?l) :- (?l <=> cons(head: ?x, tail: ?)) | (?l <=> cons(head: ?, tail: ?t), memU(?x, ?t))

  rule ints(?m: List[T = Int64]) :- true

  rule pair(?m: List[T = Bool]) :- ?m <=> [?, ?]
  rule outerPair(?l: List[T = Bool]) :- pair(?l)
  rule firstPair(?l: List[T = Bool]) :- pair(?l), !

  sort Pair[A]
    entity pr(a: A)
  end
  fact flt(2.5)
  rule inc(?x: Int64, ?y: Int64) :- add(?x, 1, ?y)
  rule viaBranch(?p: Pair[A = Int64], ?y: Int64) :- (?p <=> pr(a: ?v), flt(?v), anthill.reflect.SortDomain[Int64].narrowAndFill(?v, ?w), inc(?w, ?y)) | ?y <=> 0
  rule anyBranch(?y: Int64) :- viaBranch(?, ?y)
  rule noBranch(?z) :- not(anyBranch(3.5)), ?z <=> 1

  sort Colour
    entity red
    entity green
  end
  sort Duo[A, B]
    entity duo(x: A, y: B)
  end
  sort Box[T = Colour]
    entity box(v: T)
  end
  sort Hue = Colour
  sort Hues = List[T = Hue]
  rule duos(?x: Duo[Colour, Colour]) :- true
  rule hues(?x: Option[Hue]) :- true
  rule hueList(?x: Hues) :- ?x <=> [?]
  rule tuples(?x: (Colour, Option[T = Colour])) :- true
  rule boxes(?x: Box[T = Colour]) :- true

  rule len1(?m: List[T = Bool]) :- ?m <=> [?]
  rule other(?l: List[T = Bool], ?n) :- (?l <=> cons(head: ?, tail: ?t), ?n <=> 2) | (len1(?t), ?t <=> cons(head: ?b, tail: ?), ?n <=> (if ?b then 1 else 0))
end
"#;

fn config() -> ResolveConfig {
    ResolveConfig {
        max_depth: 100_000,
        max_steps: 100_000_000,
        ..ResolveConfig::default()
    }
}

/// The answers of `pattern` and the steps the whole search took.
fn run(kb: &mut KnowledgeBase, pattern: &str) -> (usize, u64) {
    let goal = query_pattern_term(kb, pattern);
    let (solutions, stats) = kb.resolve_typed_with_stats(&goal, &config());
    assert!(!stats.truncated, "`{pattern}` ran to its end: {stats:?}");
    (solutions.len(), stats.steps)
}

/// The membership of `n`, the last element of `[1, …, n]`: one answer, and its steps.
fn last_member_steps(kb: &mut KnowledgeBase, rel: &str, n: usize) -> u64 {
    let list: Vec<String> = (1..=n).map(|i| i.to_string()).collect();
    let (answers, steps) = run(kb, &format!("yfd7ft.{rel}({n}, [{}])", list.join(", ")));
    assert_eq!(answers, 1, "`{n}` is a member of `[1, …, {n}]` once");
    steps
}

/// Do the steps of `rel` grow linearly from n = 50 to 100 to 200 — each doubling at most
/// doubling them, give or take a few steps of the query's own?
fn assert_linear(kb: &mut KnowledgeBase, rel: &str) -> [u64; 3] {
    let s = [50, 100, 200].map(|n| last_member_steps(kb, rel, n));
    let slack = 40;
    assert!(
        s[1] <= 2 * s[0] + slack && s[2] <= 2 * s[1] + slack,
        "`{rel}` walks its list once: steps at n = 50 / 100 / 200 are {s:?}",
    );
    s
}

/// THE TICKET'S ROW — the typed `memT` walks its list ONCE: the steps double with the list, and stay
/// within a small factor of `memX`'s, whose `?l` writes no type. Quadratic where each call tests its
/// column: 7 322 / 27 147 at n = 50 / 100 before the ticket.
#[test]
fn a_typed_recursion_on_its_own_tail_is_linear() {
    let mut kb = load_kb_with(PROGRAM);
    let typed = assert_linear(&mut kb, "memT");
    let unchecked = assert_linear(&mut kb, "memX");
    assert!(
        typed[2] <= 2 * unchecked[2],
        "the typed walk is within twice the unchecked one: {typed:?} against {unchecked:?}",
    );
}

/// `memU`, which writes no type, is linear too.
#[test]
fn an_inferred_column_with_a_variable_is_linear() {
    let mut kb = load_kb_with(PROGRAM);
    assert_linear(&mut kb, "memU");
}

/// And so is `memX`, which types its first column alone.
#[test]
fn a_list_column_the_clause_does_not_type_is_linear() {
    let mut kb = load_kb_with(PROGRAM);
    assert_linear(&mut kb, "memX");
}

/// A BODY THAT FIXES THE TYPE PARAMETER OF ITS RULE IS REFUSED. `strs[E](?l: List[T = E]) :-
/// PartialEq[T = E], ints(?l)` passes `?l`, a list of any `E`, where `ints` writes `List[T = Int64]`:
/// "expected E, got Int64" (077 S3.4).
#[test]
fn the_type_the_check_established_is_the_evidence() {
    let strs = "  rule strs[E](?l: List[T = E]) :- PartialEq[T = E], ints(?l)\n";
    let src = PROGRAM.replacen("  rule ints(?m: List[T = Int64]) :- true\n", &format!("  rule ints(?m: List[T = Int64]) :- true\n{strs}"), 1);
    assert_ne!(src, PROGRAM, "the clause is written into the program");
    assert_refused_naming(
        &load_errors_of(&src),
        &["type mismatch in strs.E (rule-type-parameter): expected E, got Int64"],
        "a body that fixes its guarded `E`",
    );
}

/// CONTROL — THE CALLER GIVES THE VALUES. `outerPair(?l)` has the four lists that `pair` alone has:
/// `pair`'s body leaves two cells open, and the `fill` goal of the query gives them values.
#[test]
fn a_call_leaves_the_values_to_the_caller() {
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(run(&mut kb, "yfd7ft.pair(?l)").0, 4, "two cells of `Bool`");
    assert_eq!(run(&mut kb, "yfd7ft.outerPair(?l)").0, 4, "the caller's fill fills them");
}

/// A CUT commits to the answers of the goals before it. `firstPair`'s `!` follows `pair(?l)`, and the
/// values of `?l` come before the cut (proposal 060 §3): it commits to the first list, `[true, true]`.
#[test]
fn a_cut_keeps_the_callee_fill_before_it() {
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(run(&mut kb, "yfd7ft.firstPair(?l)").0, 1, "the cut commits to the first list");
}

/// A PART OF ANOTHER BRANCH (WI-20261124-C6VN0: a branch types on its own). `?t` is the tail of `?l` in
/// the left branch only; in the right one it is another variable, whose cell `if` reads: `2` from the
/// left branch, `1` and `0` from the right, each unconditional.
#[test]
fn a_part_of_another_branch_has_its_values() {
    let mut kb = load_kb_with(PROGRAM);
    let goal = query_pattern_term(&mut kb, "yfd7ft.other([true], ?n)");
    let (solutions, _) = kb.resolve_typed_with_stats(&goal, &config());
    assert_eq!(solutions.len(), 3, "`2` from the left branch, `1` and `0` from the right");
    assert!(solutions.iter().all(|s| s.is_definite()), "each definite");
}

/// CONTROL — A VALUE FROM OUTSIDE: a list whose tail is no list is refused where the query is read, as
/// in a rule at load (077 S3.5c item 6).
#[test]
fn a_query_argument_is_checked_where_it_enters() {
    let mut kb = load_kb_with(PROGRAM);
    for (pattern, why) in [
        (r#"yfd7ft.memT(5, anthill.prelude.List.cons(head: 5, tail: "junk"))"#, "the tail is no list"),
        (
            r#"yfd7ft.memT(7, anthill.prelude.List.cons(head: 5, tail: anthill.prelude.List.cons(head: 7, tail: "junk")))"#,
            "the junk below the member",
        ),
    ] {
        crate::common::assert_refused_naming(
            &crate::common::query_pattern_refusals(&mut kb, pattern),
            &["cons.tail (entity-field): expected List[T = Int64], got String"],
            why,
        );
    }
    let end = PROGRAM.rfind("end").expect("the namespace's `end`");
    let twin = format!(
        "{}  rule viaRule() :- memT(5, cons(head: 5, tail: \"junk\"))\n{}",
        &PROGRAM[..end],
        &PROGRAM[end..]
    );
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&twin),
        &["cons.tail (entity-field): expected List[T = Int64], got String"],
        "its clause twin",
    );
    assert_eq!(run(&mut kb, "yfd7ft.memT(7, [5, 7])").0, 1, "a list of `Int64` is a member");
    assert_eq!(
        run(&mut kb, "yfd7ft.memT(7, anthill.prelude.List.cons(head: 5, tail: [7]))").0,
        1,
        "and so is one written with its constructor",
    );
}

/// CONTROL — `[[]]` against `List[T = Int64]` is refused, where the query is read, as in a clause
/// (077 S3.5c item 6, decided with the user 2026-12-07).
#[test]
fn a_nested_empty_list_is_refused_at_a_list_of_int() {
    let mut kb = load_kb_with(PROGRAM);
    let words = "cons.head (entity-field): expected Int64, got List[T = ?_]";
    for pattern in ["yfd7ft.ints([[]])", "yfd7ft.memT(1, [[]])"] {
        crate::common::assert_refused_naming(
            &crate::common::query_pattern_refusals(&mut kb, pattern),
            &[words],
            pattern,
        );
    }
}

/// CONTROL — A PART THAT A BRANCH GETS FROM AN UNTYPED FACT IS NARROWED BEFORE IT IS PASSED. `flt(?v)`
/// puts a `Float` into `?v`, and `narrowAndFill(?v, ?w)` takes no `Float` at `Int64`: `add(2.5, 1, ?y)`
/// never runs, and `not(anyBranch(3.5))` holds unconditionally.
#[test]
fn a_part_of_another_type_is_refused_by_narrow() {
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(crate::common::one_definite_int(&mut kb, "yfd7ft.noBranch"), Some(1), "refuted, not faulted");
}

/// CONTROL — a typed column gives each value of its type in every spelling of it: parameters written
/// by position, an alias inside, an alias of a list, a tuple, a defaulted parameter — and a query's
/// typed variable at the defaulted sort, written bare.
#[test]
fn a_ground_bound_builds_its_dictionary_in_every_spelling() {
    let mut kb = load_kb_with(PROGRAM);
    for (pattern, count) in [
        ("yfd7ft.duos(?x)", 4),
        ("yfd7ft.hues(?x)", 3),
        ("yfd7ft.hueList(?x)", 2),
        ("yfd7ft.tuples(?x)", 6),
        ("yfd7ft.boxes(?x)", 2),
        ("yfd7ft.boxes(?x: yfd7ft.Box)", 2),
    ] {
        assert_eq!(run(&mut kb, pattern).0, count, "`{pattern}`");
    }
}
