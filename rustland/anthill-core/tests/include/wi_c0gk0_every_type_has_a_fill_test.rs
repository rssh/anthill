//! WI-20261225-C0GK0 stage 2, proposal 077.1 §1, §3, §4, §7: EVERY TYPE THAT A TYPED VARIABLE MAY
//! HAVE PROVIDES `SortDomainFill`. Where the values cannot be listed — a function type, an interface
//! type such as `Set`, an opaque sort, a sort with no constructors — the `fill` gives no value: the
//! variable stays without one and the answer is conditional. So each sort with constructors has a
//! `fill`, which gives the parts that can be listed, and a rule's type parameter `E` brings
//! `SortDomainFill[E]` that nobody writes. Which types have a test (`SortDomain`) does not change:
//! that is stage 3.
//!
//! BACK-OUTS, measured 2026-12-29 (each a temporary switch, since removed), over the nine rows
//! that stood here then; the last three name theirs at their site or were not among them:
//! [N] a type whose values cannot be listed gets no provision: seven of those nine rows
//!     fail, and eleven rows of the files that stage 2 moved in all.
//! [U] the `fill` of a column with no test is not added: the same rows here.
//! [I] a `fill` block's conditions are not added: `a_fill_block_writes_no_condition` alone.
//! Two rules of the stage are held by older files. A sort-level `requires SortDomain[E]` is a
//! condition of the made `fill`: `wi_v69ps_s4_sort_level_requirement_test`, two rows. A field typed
//! with a variable that is no parameter of its sort leaves the sort without `fill` rules:
//! `wi_80zv8_written_wildcard_test`, three rows, and `wi_hqh9k_one_opening_of_a_field_path_test`,
//! two. `an_operation_passes_the_requirement_on` and `a_block_that_tests_writes_its_condition` pass
//! under each, BY DESIGN: they hold what the stage does not move.

use anthill_core::eval::{EvalError, HostValue};

use crate::common::{
    assert_refused_naming, interp_for, load_errors_of, load_kb_with, run_int64, show_value,
    shown_pattern_rows,
};

const SORTS: &str = r#"
  import anthill.prelude.{Bool, Int64, List, Option, Relation, Set}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
  end
  sort Handle = ?
  sort Base end
  sort Slot
    entity slot(c: Colour, h: Handle)
  end
  sort Pair[A, B]
    entity pair(first: A, second: B)
  end
"#;

fn program(rest: &str) -> String {
    format!("namespace c0gk0.every{SORTS}{rest}\nend\n")
}

/// The answers of `goal` over `rest`: each value, and is it definite?
fn rows(rest: &str, goal: &str) -> Vec<(String, bool)> {
    let mut kb = load_kb_with(&program(rest));
    shown_pattern_rows(&mut kb, &format!("c0gk0.every.{goal}"))
}

fn conditional(values: &[&str]) -> Vec<(String, bool)> {
    values.iter().map(|v| (v.to_string(), false)).collect()
}

fn definite(values: &[&str]) -> Vec<(String, bool)> {
    values.iter().map(|v| (v.to_string(), true)).collect()
}

/// One answer, conditional, whose value is a variable with no value.
#[track_caller]
fn assert_no_value(rows: &[(String, bool)], what: &str) {
    assert!(
        matches!(rows, [(shown, false)] if shown.starts_with('?')),
        "{what}: one conditional answer and no value, got {rows:?}"
    );
}

/// A TYPE WHOSE VALUES CANNOT BE LISTED: one conditional answer, with no value, for the typed
/// variable and for the `fill` written as a goal. THE CONTROL is `Colour`: two definite answers.
#[test]
fn a_fill_that_gives_no_value() {
    for (what, ty) in [
        ("an opaque sort", "Handle"),
        ("a sort with no constructors", "Base"),
        ("a function type", "(Int64) -> Int64"),
    ] {
        let rest = format!(
            "  rule typed(?x: {ty}) :- true\n  rule filled(?x) :- SortDomainFill[{ty}].fill(?x)\n"
        );
        assert_no_value(&rows(&rest, "typed(?x)"), what);
        assert_no_value(&rows(&rest, "filled(?x)"), what);
    }
    // An interface type: a query passes no provider of `Set` itself, so a rule asks.
    let rest = "  rule typed(?x: Set[Bool]) :- true\n  rule opened(?n) :- ?n <=> 1, typed(?x)
  rule filled(?n) :- ?n <=> 1, SortDomainFill[Set[Bool]].fill(?x)\n";
    assert_eq!(rows(rest, "opened(?n)"), conditional(&["1"]));
    assert_eq!(rows(rest, "filled(?n)"), conditional(&["1"]));
    let rest =
        "  rule typed(?x: Colour) :- true\n  rule filled(?x) :- SortDomainFill[Colour].fill(?x)\n";
    assert_eq!(rows(rest, "typed(?x)"), definite(&["red", "green"]));
    assert_eq!(rows(rest, "filled(?x)"), definite(&["red", "green"]));
}

/// A FIELD OF SUCH A TYPE STAYS WITHOUT A VALUE, and the other fields get theirs: a sort's own
/// field, a type argument, and a sort inside another.
#[test]
fn a_sort_gives_the_parts_that_can_be_listed() {
    let rest = "  rule anySlot(?s: Slot) :- true
  rule colourHandle(?p: Pair[Colour, Handle]) :- true
  rule slotOpt(?o: Option[Slot]) :- true
  rule colours(?p: Pair[Colour, Colour]) :- true\n";
    assert_eq!(
        rows(rest, "anySlot(?s)"),
        conditional(&["slot(c: red, h: ?_)", "slot(c: green, h: ?_)"])
    );
    assert_eq!(
        rows(rest, "colourHandle(?p)"),
        conditional(&[
            "pair(first: red, second: ?_)",
            "pair(first: green, second: ?_)"
        ])
    );
    let opt = rows(rest, "slotOpt(?o)");
    assert_eq!(opt.len(), 3, "`none` and one `some` per colour: {opt:?}");
    // THE CONTROL: every part can be listed.
    assert_eq!(
        rows(rest, "colours(?p)").iter().filter(|(_, d)| *d).count(),
        4
    );
}

/// ONE TYPE HAS ONE ANSWER, however the rule comes to it: `Pair[Colour, Handle]` written on a
/// variable, and got from the type parameters of a rule that is called at it. Before, the first
/// gave one answer with no value and the second gave the two pairs.
#[test]
fn a_type_answers_alike_written_and_passed() {
    let rest = "  rule anyPair[A, B](?p: Pair[A, B]) :- true
  rule written(?p: Pair[Colour, Handle]) :- true
  rule passed(?p: Pair[Colour, Handle]) :- anyPair(?p)\n";
    let pairs = conditional(&[
        "pair(first: red, second: ?_)",
        "pair(first: green, second: ?_)",
    ]);
    assert_eq!(rows(rest, "written(?p)"), pairs);
    assert_eq!(rows(rest, "passed(?p)"), pairs);
}

/// A RULE'S TYPE PARAMETER BRINGS ITS `SortDomainFill`, which the program does not write: `halves`
/// gives the first halves of the type that it is called at, `Colour`'s two, and none at `Handle`.
#[test]
fn a_type_parameter_brings_its_fill() {
    let rest = "  rule halves[A](?p: Pair[A, Handle]) :- true
  rule atColour(?p: Pair[Colour, Handle]) :- halves[Colour](?p)
  rule atHandle(?p: Pair[Handle, Handle]) :- halves[Handle](?p)\n";
    assert_eq!(
        rows(rest, "atColour(?p)"),
        conditional(&[
            "pair(first: red, second: ?_)",
            "pair(first: green, second: ?_)"
        ])
    );
    assert_eq!(
        rows(rest, "atHandle(?p)"),
        conditional(&["pair(first: ?_, second: ?_)"])
    );
}

/// AN OPERATION WRITES ITS REQUIREMENTS ITSELF (kernel-language §8.7): one that calls `halves` at
/// its own type parameter and writes none is refused, and the message says to write `requires
/// SortDomainFill`, which is all that `halves` reads. With that written it loads and runs at
/// `Handle`, which has no test; `requires SortDomain`, which brings the `fill`, loads too.
#[test]
fn an_operation_writes_the_requirement() {
    let with = |requires: &str| {
        program(&format!(
            "  rule halves[A](?p: Pair[A, Handle]) :- true
  const h: Handle
  operation count[X](w: Pair[X, Handle]) -> Int64 effects {{Error}}{requires} = halves(w).takeN(5).length()
  operation atHandle(w: Pair[Handle, Handle]) -> Int64 effects {{Error}} = count(w)\n"
        ))
    };
    let errs = load_errors_of(&with(""));
    assert_refused_naming(
        &errs,
        &[
            "holds no `SortDomainFill` there",
            "write `requires SortDomainFill[T = X]` on `count`",
        ],
        "nothing written",
    );
    assert_eq!(
        load_errors_of(&with(" requires SortDomainFill[X]")),
        Vec::<String>::new()
    );
    // `SortDomain[Handle]` is what the call then asks, and there is none.
    assert_refused_naming(
        &load_errors_of(&with(" requires SortDomain[X]")),
        &["requirement `anthill.reflect.SortDomain[T = c0gk0.every.Handle]` cannot be supplied"],
        "a test asked at `Handle`",
    );
}

/// THE OPERATION RUNS: over a value whose type has a test, a rule at its type parameter holds
/// once, with nothing left to wait for, and the test is asked of `X` as before.
#[test]
fn an_operation_passes_the_requirement_on() {
    let src = program(
        "  sort Wrap[A]
    entity wrap(v: A, f: (Int64) -> Int64)
  end
  operation inc(n: Int64) -> Int64 = n + 1
  rule anyWrap[A](?w: Wrap[A]) :- true
  operation count[X](w: Wrap[X]) -> Int64 effects {Error} requires SortDomain[X] =
    anyWrap(w).takeN(5).length()
  operation go() -> Int64 effects {Error} = count(wrap(v: red, f: inc))\n",
    );
    assert_eq!(run_int64(&src, "c0gk0.every.go"), Ok(1));
}

/// AN OPERATION THAT HOLDS `SortDomainFill` ALONE PASSES IT ON: `count` at `Colour` counts pairs
/// whose first half is a colour, so what the count cannot decide is the `fill` of the second half; at
/// `Handle` the `fill` of the first half waits.
#[test]
fn an_operation_passes_the_fill_alone() {
    let raised = |at: &str| {
        let src = program(&format!(
            "  sort Half[A]
    rule el(?p: Pair[A, Handle]) :- true
  end
  operation count[X]() -> Int64 effects {{Error}} requires SortDomainFill[X] = Half[X].el.takeN(5).length()
  operation go() -> Int64 effects {{Error}} = count[{at}]()\n"
        ));
        let mut interp = interp_for(&src);
        match interp
            .call("c0gk0.every.go", &HostValue::all(&[]))
            .map(|h| h.value)
        {
            Err(EvalError::Raised { payload, .. }) => show_value(interp.kb(), &payload),
            other => panic!("a pair with an opaque half is conditional, got {other:?}"),
        }
    };
    let (colour, handle) = (raised("Colour"), raised("Handle"));
    assert!(
        colour.starts_with("relation_floundered") && colour.contains("impl: Colour") && colour.contains(", 1), ?"),
        "{colour}"
    );
    assert!(
        handle.starts_with("relation_floundered") && handle.contains(", 0), ?"),
        "{handle}"
    );
}

/// A VALUE THAT THE TYPE PUTS THERE IS NOT LISTED OVER: a goal that passes a `slot` with a colour
/// and no handle gets that colour alone.
#[test]
fn a_fill_keeps_the_value_that_is_there() {
    let rest = "  rule anySlot(?s: Slot) :- true
  rule redSlot(?h: Handle) :- anySlot(slot(c: red, h: ?h))\n";
    assert_no_value(&rows(rest, "redSlot(?h)"), "the handle of a red slot");
}

/// `Two[E]`, whose `fill` gives two different values, with `condition` on its block.
fn two(condition: &str) -> String {
    format!(
        "  sort Two[E]
    entity two(lo: E, hi: E)
    provides SortDomainFill[Two[E]]{condition} where
      rule fill(two(?x, ?y)) :- SortDomainFill[E].fill(?x), SortDomainFill[E].fill(?y), ?x !== ?y
    end
  end
  rule anyTwo(?t: Two[Colour]) :- true
  rule atHandle(?t: Two[Handle]) :- true
  rule same(?n) :- ?n <=> 1, SortDomain[Two[Colour]].check(two(red, red), [], ?)
  rule other(?n) :- ?n <=> 1, SortDomain[Two[Colour]].check(two(red, green), [], ?)\n"
    )
}

/// A BLOCK OF `SortDomainFill` WRITES NO CONDITION for the type parameters of its sort (§7: a rule
/// of a block is a rule). It gives what the block with the condition gives, and so does the
/// `check` that the load makes from it.
#[test]
fn a_fill_block_writes_no_condition() {
    for condition in ["", " :- SortDomainFill[E]"] {
        let rest = two(condition);
        assert_eq!(
            rows(&rest, "anyTwo(?t)"),
            definite(&["two(lo: red, hi: green)", "two(lo: green, hi: red)"]),
            "`{condition}`"
        );
        assert_eq!(
            rows(&rest, "atHandle(?t)"),
            conditional(&["two(lo: ?_, hi: ?_)"]),
            "`{condition}`"
        );
        assert_eq!(rows(&rest, "same(?n)"), definite(&[]), "`{condition}`");
        assert_eq!(rows(&rest, "other(?n)"), definite(&["1"]), "`{condition}`");
    }
}

/// A BLOCK THAT TESTS A VALUE AT `E` WRITES `SortDomain[E]`: with nothing written, a `check` goal
/// at `E` in a `fill` rule is refused at load. THE CONTROL writes it, and loads.
#[test]
fn a_block_that_tests_writes_its_condition() {
    let with = |condition: &str| {
        program(&format!(
            "  sort One[E]
    entity one(v: E)
    provides SortDomainFill[One[E]]{condition} where
      rule fill(one(?x)) :- SortDomainFill[E].fill(?x), SortDomain[E].check(?x, [], ?)
    end
  end
  rule anyOne(?t: One[Colour]) :- true\n"
        ))
    };
    assert_refused_naming(
        &load_errors_of(&with("")),
        &["SortDomain"],
        "no `SortDomain[E]` written",
    );
    let mut kb = load_kb_with(&with(" :- SortDomain[E]"));
    assert_eq!(
        shown_pattern_rows(&mut kb, "c0gk0.every.anyOne(?t)"),
        definite(&["one(v: red)", "one(v: green)"])
    );
}

/// A sort whose written `fill` asks `SortDomain` of its type argument, for the two rows below.
const LBOX: &str = "  sort LBox[E]
    entity lbox(v: E)
    provides SortDomainFill[LBox[E]] :- SortDomain[E] where
      rule fill(lbox(?x)) :- SortDomainFill[E].fill(?x)
    end
  end\n";

/// A FIELD WHOSE `fill` ASKS A TEST IS FILLED WHERE THE TYPE HAS ONE, though the sort tested stands
/// in the same load: `LBox[Colour]` has a `fill`, since `Colour` has a `check`, and `LBox[Handle]`
/// has none. FAILS where the sorts with a `fill` are decided before those with a `check`: `Shelf`
/// gave one answer with no value.
#[test]
fn a_field_that_asks_a_test_is_filled() {
    let rest = format!(
        "{LBOX}  sort Shelf
    entity shelf(b: LBox[Colour])
  end
  sort Dark
    entity dark(b: LBox[Handle])
  end
  rule anyShelf(?s: Shelf) :- true
  rule anyDark(?s: Dark) :- true\n"
    );
    assert_eq!(
        rows(&rest, "anyShelf(?s)"),
        definite(&["shelf(b: lbox(v: red))", "shelf(b: lbox(v: green))"])
    );
    assert_no_value(&rows(&rest, "anyDark(?s)"), "a sort left without a `fill`");
}

/// A SORT LEFT WITHOUT A `fill` ASKS NOTHING OF THE OTHERS, in whatever order the sorts stand. `D`
/// is left without one for its field at `Inner[Handle]`, so `C`, whose field is a `D[T]`, asks no
/// `SortDomain[T]`, and `Outer`, whose field is a `D[Handle]`, is not left out with `D`. FAILS,
/// where the conditions are not drawn again after `D`, in the order `D C Inner`: `C[Handle]` gave
/// one answer with no value. Where every sort that fails is left out at once, `Outer` does.
#[test]
fn a_sort_left_out_leaves_out_no_other() {
    let inner = "  sort Inner[T]\n    entity inner(l: LBox[T])\n  end\n";
    let d = "  sort D[T]\n    entity d(l: LBox[T], k: Inner[Handle])\n  end\n";
    let c = "  sort C[T]\n    entity c(d: D[T], n: Colour)\n  end\n";
    let outer = "  sort Outer\n    entity outer(d: D[Handle], n: Colour)\n  end\n";
    for sorts in [
        [inner, d, c, outer],
        [d, c, inner, outer],
        [outer, c, d, inner],
        [c, outer, inner, d],
    ] {
        let rest = format!(
            "{LBOX}{}  rule atHandle(?c: C[Handle]) :- true\n  rule anyOuter(?o: Outer) :- true\n",
            sorts.concat()
        );
        assert_eq!(
            rows(&rest, "atHandle(?c)"),
            conditional(&["c(d: ?_, n: red)", "c(d: ?_, n: green)"]),
            "{rest}"
        );
        assert_eq!(
            rows(&rest, "anyOuter(?o)"),
            conditional(&["outer(d: ?_, n: red)", "outer(d: ?_, n: green)"]),
            "{rest}"
        );
    }
}
