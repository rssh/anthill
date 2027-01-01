//! 077 S3b.6c (WI-20261127-V69PS), kernel-language §4.4 — A FACT THAT HOLDS A FUNCTION VALUE IS
//! FOUND BY A GOAL AT ITS FUNCTION TYPE (the user, 2026-12-12, "Add to step 6c"). A goal over a
//! parametrized relation of facts selects them by a type key; a fact is filed under the key of its
//! type. The two keys spell a function type alike now (`typing::key_type_unnamed`), as the column
//! test relates two function types:
//!  * the names of a function's parameters are no part of its type, so `inc(x: Int64)` is found at
//!    `(Int64) -> Int64`; a name the type's own parts read (`Modify[k]`) is read as the parameter's
//!    place, its arrow's depth and its position;
//!  * a parameter list meets another by label or by position: a positional list (`_1.._n`) meets
//!    any labels, a list of labels the same labels in the same order;
//!  * `Function[A, B, E]`, which a `SortDomain` dictionary names when the goal runs, is the arrow it
//!    stands for.
//!
//! On the way (MEASURED, kept): a goal's key read when the goal runs took a tuple's dictionary for
//! "any type", and a clause that types no column there checked nothing after the key: over the
//! tuple facts below, `goR[A = (Int64, Int64)](?t)` answered all four. The key reads a tuple's
//! components now, as the clause's own reading of the dictionary does.
//!
//! The programs are those of `docs/measurements/077-s3b/6c/` (`fn-*`, `tuple-runtime`), whose
//! `before.txt` and `after.txt` hold what the build before the step and the build after it answer.
//!
//! WHICH TESTS FAIL WHEN THE CHANGE IS BACKED OUT — MEASURED 2026-12-20 with temporary switches,
//! one at a time, over this file; each test names the switches that fail it:
//!  * [N] a fact is filed under its type as it stands, its arrows' binders and labels included
//!    (`typing::stored_head_types` does not spell it);
//!  * [P] a positional parameter list keeps its labels `_1.._n` (`positional_labels_wildcarded`);
//!  * [F] a `Function[A, B, E]` is spelled as it stands, not as the arrow it is
//!    (`key_function_type` reads an arrow alone);
//!  * [T] a goal's key reads a tuple's dictionary as the wildcard (`dictionary_named_type`);
//!  * [D] a key names a parameter by its position alone, at every depth (`key_place`);
//!  * [W] a goal's key read when the goal runs is spelled at each dictionary alone, not whole
//!    (`resolve::within_fact_type`);
//!  * [R] a key keeps a row's effects in the order they are written (`key_row_in_order`).

use crate::common::{load_kb_with, query_unary, show_value};

/// Every answer of the unary relation `qn`, as printed, each of which must be definite.
fn definite(src: &str, qn: &str) -> Vec<String> {
    let mut kb = load_kb_with(src);
    let all: Vec<(String, bool)> = query_unary(&mut kb, qn)
        .into_iter()
        .map(|(v, definite)| (show_value(&kb, &v), definite))
        .collect();
    assert!(
        all.iter().all(|(_, definite)| *definite),
        "`{qn}`: every answer must be definite, got {all:?}"
    );
    all.into_iter().map(|(v, _)| v).collect()
}

/// `body` in a namespace with `FH[E]`'s facts: `inc(x)`, `dbl(y)`, `boom(x)` (it raises), `add(a,
/// b)`, `plus(c, d)`, `pairSum(p: (Int64, Int64))` and `7`.
fn program(body: &str) -> String {
    format!(
        "namespace s3b6c.keys
  import anthill.prelude.{{Int64, String, Error}}
  import anthill.reflect.{{SortDomain, SortDomainFill}}
  sort FH[E]
    entity fholder(h: E)
  end
  operation inc(x: Int64) -> Int64 = x + 1
  operation dbl(y: Int64) -> Int64 = y * 2
  operation boom(x: Int64) -> Int64 effects {{Error}} = x
  operation add(a: Int64, b: Int64) -> Int64 = a + b
  operation plus(c: Int64, d: Int64) -> Int64 = c + d
  operation pairSum(p: (Int64, Int64)) -> Int64 = 0
  fact fholder(h: inc)
  fact fholder(h: dbl)
  fact fholder(h: boom)
  fact fholder(h: add)
  fact fholder(h: plus)
  fact fholder(h: pairSum)
  fact fholder(h: 7)
{body}
end
"
    )
}

/// `qn`'s answers, each a function the program declares, by its short name.
fn found(src: &str, qn: &str) -> Vec<String> {
    definite(src, qn)
        .into_iter()
        .map(|v| v.rsplit('.').next().expect("a name").to_owned())
        .collect()
}

/// THE FUNCTION TYPE WRITTEN IN THE GOAL. `inc(x: Int64)` and `dbl(y: Int64)` are found at
/// `(Int64) -> Int64` and at `(x: Int64) -> Int64`: their parameters' names are no part of their
/// type. The row is: `boom` is found at `(Int64) -> Int64 @ {Error}` alone. Control, the same
/// before and after: `7` at `Int64`, and nothing at `(String) -> String`. FAILS under [N]: no
/// function is found. Passes [P], [F], [T], [D], [W].
#[test]
fn a_function_fact_is_found_at_its_function_type() {
    let src = program(
        "  rule atFn(?t: (Int64) -> Int64) :- FH[E = (Int64) -> Int64].fholder(h: ?t)
  rule atNamed(?t: (x: Int64) -> Int64) :- FH[E = (x: Int64) -> Int64].fholder(h: ?t)
  rule atError(?t: (Int64) -> Int64 @ {Error}) :- FH[E = (Int64) -> Int64 @ {Error}].fholder(h: ?t)
  rule atStr(?t: (String) -> String) :- FH[E = (String) -> String].fholder(h: ?t)
  rule atInt(?t: Int64) :- FH[E = Int64].fholder(h: ?t)",
    );
    assert_eq!(found(&src, "s3b6c.keys.atFn"), ["inc", "dbl"]);
    assert_eq!(found(&src, "s3b6c.keys.atNamed"), ["inc", "dbl"]);
    assert_eq!(found(&src, "s3b6c.keys.atError"), ["boom"]);
    assert!(found(&src, "s3b6c.keys.atStr").is_empty());
    assert_eq!(definite(&src, "s3b6c.keys.atInt"), ["7"]);
}

/// A PARAMETER LIST MEETS ANOTHER BY LABEL OR BY POSITION (§4.4, "A function value at another
/// function type"). `add(a, b)` is found at `(Int64, Int64) -> Int64` and at `(a: Int64, b:
/// Int64) -> Int64`, not at `(p: Int64, q: Int64) -> Int64`. `pairSum`'s one parameter is the
/// positional tuple `(Int64, Int64)`, so its list is that tuple and it is found at all three.
/// FAILS under [N] (no function is found) and [P] (`(Int64, Int64) -> Int64` finds `pairSum`
/// alone). Passes [F], [T], [D], [W].
#[test]
fn a_parameter_list_meets_another_by_label_or_by_position() {
    let src = program(
        "  rule atTwo(?t: (Int64, Int64) -> Int64) :- FH[E = (Int64, Int64) -> Int64].fholder(h: ?t)
  rule atAB(?t: (a: Int64, b: Int64) -> Int64) :- FH[E = (a: Int64, b: Int64) -> Int64].fholder(h: ?t)
  rule atPQ(?t: (p: Int64, q: Int64) -> Int64) :- FH[E = (p: Int64, q: Int64) -> Int64].fholder(h: ?t)",
    );
    assert_eq!(found(&src, "s3b6c.keys.atTwo"), ["add", "plus", "pairSum"]);
    assert_eq!(found(&src, "s3b6c.keys.atAB"), ["add", "pairSum"]);
    assert_eq!(found(&src, "s3b6c.keys.atPQ"), ["pairSum"]);
}

/// THE FUNCTION TYPE A TYPE PARAMETER NAMES WHEN THE GOAL RUNS. The key is read off the
/// `SortDomain` dictionary the citation passes, which names `Function[A, B, E]` and its parameter
/// list's components. Through a column at the parameter (`go(?t: A)`), an arrow the clause writes
/// around it (`goArrow`), and a rule's own parameter with its written condition (`goR`; a function
/// type provides no `SortDomain` since proposal 077.1 stage 3, so the condition is
/// `SortDomainFill[A]`), each citation answers what the same goal written with the type does. Control: `7` at `Int64`. FAILS under
/// [N] and [F] (`Fwd[A = (Int64) -> Int64].go(?t)` finds nothing), [P] (`pairSum` is not found at
/// `(a: Int64, b: Int64) -> Int64`), [T] (`goR` answers `inc` and `dbl` at `(Int64, Int64) ->
/// Int64` too) and [W] (`goArrow` finds `pairSum` alone at `A = (Int64, Int64)`). Passes [D].
#[test]
fn a_type_parameter_names_the_function_type_when_the_goal_runs() {
    let src = program(
        "  sort Fwd[A]
    rule go(?t: A) :- FH[E = A].fholder(h: ?t)
    rule goArrow(?t: (A) -> Int64) :- FH[E = (A) -> Int64].fholder(h: ?t)
  end
  rule goR[A](?t: A) :- SortDomainFill[T = A], FH[E = A].fholder(h: ?t)
  rule atColumnPure(?t: (Int64) -> Int64) :- Fwd[A = (Int64) -> Int64].go(?t)
  rule atColumnAB(?t: (a: Int64, b: Int64) -> Int64) :- Fwd[A = (a: Int64, b: Int64) -> Int64].go(?t)
  rule atArrowTwo(?t: ((Int64, Int64)) -> Int64) :- Fwd[A = (Int64, Int64)].goArrow(?t)
  rule atGuardPure(?t: (Int64) -> Int64) :- goR[A = (Int64) -> Int64](?t)
  rule atGuardError(?t: (Int64) -> Int64 @ {Error}) :- goR[A = (Int64) -> Int64 @ {Error}](?t)
  rule atGuardTwo(?t: (Int64, Int64) -> Int64) :- goR[A = (Int64, Int64) -> Int64](?t)
  rule atGuardPQ(?t: (p: Int64, q: Int64) -> Int64) :- goR[A = (p: Int64, q: Int64) -> Int64](?t)
  rule atGuardInt(?t: Int64) :- goR[A = Int64](?t)",
    );
    assert_eq!(found(&src, "s3b6c.keys.atColumnPure"), ["inc", "dbl"]);
    assert_eq!(found(&src, "s3b6c.keys.atColumnAB"), ["add", "pairSum"]);
    assert_eq!(found(&src, "s3b6c.keys.atArrowTwo"), ["add", "plus", "pairSum"]);
    assert_eq!(found(&src, "s3b6c.keys.atGuardPure"), ["inc", "dbl"]);
    assert_eq!(found(&src, "s3b6c.keys.atGuardError"), ["boom"]);
    assert_eq!(found(&src, "s3b6c.keys.atGuardTwo"), ["add", "plus", "pairSum"]);
    assert_eq!(found(&src, "s3b6c.keys.atGuardPQ"), ["pairSum"]);
    assert_eq!(definite(&src, "s3b6c.keys.atGuardInt"), ["7"]);
}

/// AN INNER ARROW'S PARAMETER IS NOT AN OUTER ONE'S. `mkW` answers a function that writes the cell
/// `mkW` was given, `mkU` one that writes the cell it is given itself; each is found at its own
/// type alone, as the column test tells them apart. In a list of several, the labels count
/// (`setK(k, j)` is not found at `(x: …, y: …)`), and so does the row (`… @ {Modify[j]}`), in any
/// order it is written (`two`'s `{Error, Modify[k]}` is found at `{Modify[c], Error}`).
/// FAILS under [N] (no function is found), [D] (`atW` answers `mkW` and `mkU`) and [R] (`atME`
/// finds nothing). Passes [P], [F], [T], [W].
#[test]
fn an_inner_arrow_does_not_name_an_outer_parameter() {
    let src = "namespace s3b6c.keys
  import anthill.prelude.{Int64, Cell, Unit, Modify, Error}
  sort FH[E]
    entity fholder(h: E)
  end
  operation two(k: Cell[V = Int64]) -> Unit effects {Error, Modify[k]} = Cell.set(k, 5)
  fact fholder(h: two)
  rule atEM(?t: (c: Cell[V = Int64]) -> Unit @ {Error, Modify[c]}) :- FH[E = (c: Cell[V = Int64]) -> Unit @ {Error, Modify[c]}].fholder(h: ?t)
  rule atME(?t: (c: Cell[V = Int64]) -> Unit @ {Modify[c], Error}) :- FH[E = (c: Cell[V = Int64]) -> Unit @ {Modify[c], Error}].fholder(h: ?t)
  operation mkW(k: Cell[V = Int64]) -> (u: Cell[V = Int64]) -> Unit @ {Modify[k]} = lambda (u: Cell[V = Int64]) -> Cell.set(k, 5)
  operation mkU(k: Cell[V = Int64]) -> (u: Cell[V = Int64]) -> Unit @ {Modify[u]} = lambda (u: Cell[V = Int64]) -> Cell.set(u, 5)
  operation setK(k: Cell[V = Int64], j: Cell[V = Int64]) -> Unit effects {Modify[k]} = Cell.set(k, 5)
  fact fholder(h: mkW)
  fact fholder(h: mkU)
  fact fholder(h: setK)
  rule atW(?t: (k: Cell[V = Int64]) -> (u: Cell[V = Int64]) -> Unit @ {Modify[k]}) :- FH[E = (k: Cell[V = Int64]) -> (u: Cell[V = Int64]) -> Unit @ {Modify[k]}].fholder(h: ?t)
  rule atU(?t: (k: Cell[V = Int64]) -> (u: Cell[V = Int64]) -> Unit @ {Modify[u]}) :- FH[E = (k: Cell[V = Int64]) -> (u: Cell[V = Int64]) -> Unit @ {Modify[u]}].fholder(h: ?t)
  rule atKJ(?t: (k: Cell[V = Int64], j: Cell[V = Int64]) -> Unit @ {Modify[k]}) :- FH[E = (k: Cell[V = Int64], j: Cell[V = Int64]) -> Unit @ {Modify[k]}].fholder(h: ?t)
  rule atXY(?t: (x: Cell[V = Int64], y: Cell[V = Int64]) -> Unit @ {Modify[x]}) :- FH[E = (x: Cell[V = Int64], y: Cell[V = Int64]) -> Unit @ {Modify[x]}].fholder(h: ?t)
  rule atKJj(?t: (k: Cell[V = Int64], j: Cell[V = Int64]) -> Unit @ {Modify[j]}) :- FH[E = (k: Cell[V = Int64], j: Cell[V = Int64]) -> Unit @ {Modify[j]}].fholder(h: ?t)
end
";
    assert_eq!(found(src, "s3b6c.keys.atW"), ["mkW"]);
    assert_eq!(found(src, "s3b6c.keys.atU"), ["mkU"]);
    assert_eq!(found(src, "s3b6c.keys.atKJ"), ["setK"]);
    assert!(found(src, "s3b6c.keys.atXY").is_empty());
    assert!(found(src, "s3b6c.keys.atKJj").is_empty());
    assert_eq!(found(src, "s3b6c.keys.atEM"), ["two"]);
    assert_eq!(found(src, "s3b6c.keys.atME"), ["two"]);
}

/// A TUPLE A TYPE PARAMETER NAMES selects the facts at that tuple type when the goal runs, as the
/// same goal written with the tuple does. FAILS under [T]: `goR[A = (Int64, Int64)](?t)` answers
/// all four facts, `5` among them. Passes [N], [P], [F], [D], [W].
#[test]
fn a_tuple_a_type_parameter_names_selects_its_own_facts() {
    let src = "namespace s3b6c.keys
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{SortDomain}
  sort P[T]
    entity pholder(h: T)
  end
  fact pholder(h: (1, 2))
  fact pholder(h: (1, \"x\"))
  fact pholder(h: (a: 1, b: 2))
  fact pholder(h: 5)
  rule goR[A](?t: A) :- SortDomain[T = A], P[T = A].pholder(h: ?t)
  rule atGuardPair(?t: (Int64, Int64)) :- goR[A = (Int64, Int64)](?t)
  rule atGuardAB(?t: (a: Int64, b: Int64)) :- goR[A = (a: Int64, b: Int64)](?t)
  rule atPair(?t: (Int64, Int64)) :- P[T = (Int64, Int64)].pholder(h: ?t)
  rule atAB(?t: (a: Int64, b: Int64)) :- P[T = (a: Int64, b: Int64)].pholder(h: ?t)
end
";
    let pair = definite(src, "s3b6c.keys.atPair");
    let ab = definite(src, "s3b6c.keys.atAB");
    assert_eq!(pair.len(), 1, "{pair:?}");
    assert_eq!(ab.len(), 1, "{ab:?}");
    assert_eq!(definite(src, "s3b6c.keys.atGuardPair"), pair);
    assert_eq!(definite(src, "s3b6c.keys.atGuardAB"), ab);
}
