//! 077 S3b step 6b++ (proposal 077 §9; WI-20261127-V69PS) — EVERY `SortDomain` PROVIDER IS BUILT
//! FROM ITS PARAMETERS' PROVIDERS, WITH NO `TypeValue`. Decided with the user (2026-12-13):
//! "Marker provider should require its dependencies", "we can provide SortDomain[Marker[A]] :-
//! SortDomain[A]", "WE CAN CHAIN IMPLICITS WITHOUT TYPEVALUE".
//!
//! The kernel derives `Function provides SortDomain[T = Function[A = A, B = B, E = E]]` on the
//! `SortDomain` of `A`, `B` and `E`, where 6b derived it `:- TypeValue[…]`; it derived a marker's
//! so too, until the typer-only rule of the same step left a marker's with no condition. Every derived
//! provider holds one at each parameter, one no field fills included: `SortDomain`'s at a type,
//! the row's at an effect row, the constructor's own at a constructor parameter (`F`), the
//! one-value provider at a value written in a bracket (`N = 3`), and at a parameter a named
//! requirement introduces (`SortedSet`'s `O`) the provider it names. The whole-type test reads the
//! type off the provider it is given, each parameter off the provider held there
//! (`resolve::provider_type`). Two more parts of the step: a spec goal at a sort's own parameter
//! holds by the requirement the sort states, `SortDomain` there by the domain the rule takes with
//! no line written, and is refused where the sort states nothing; and a goal on the `.domain` of a
//! sort with no domain is refused, with the reason.
//!
//! BACK-OUTS, measured at these rows (2026-12-13; one build, a switch per part, removed after:
//! `docs/measurements/077-s3b/s3b6pp-backouts.py`, run by `s3b6pp-backouts.sh`;
//! `docs/design/077-s3b-check-member.md`, "S3b.6b++ — back-outs", has the runs). Each row names
//! the switches that fail it; it passes the others by design. [C] a derived sort's conditions
//! only the parameters some field fills, as before; [K] a constructor parameter (`F` of
//! `Tag[F[T]]`) left out of a sort with constructors; [O] a parameter a named requirement
//! introduces asked for its `SortDomain`; [1] no one-value provider; [E] no effect provider;
//! [R] a row that is one row variable read as open; [X] an effect that leaves its payload open
//! given a provider; [G] a spec goal at a sort's own parameter not lowered; [H] `__has_domain`
//! holding whatever the evidence; [D] a `.domain` goal of a sort with no domain not refused;
//! [P] the whole-type test reading the provider's sort alone; [W] a read at `Marker[T = A]`
//! taken whole, which fails no row since the rows moved to function types (below). [P] and [E]
//! fail rows of the earlier steps too, which their files name. [O] fails
//! `wi_dapcn_s35d_refused_at_load_test::a_requirement_of_another_spec_leaves_a_parameters_slot_to_it`
//! too (measured 2026-12-15, the first run that selected that file).
//!
//! THE ROWS TELL TYPES APART THROUGH A FUNCTION TYPE. They were written over a marker (`sort
//! Marker[T]`, its values those of the sorts that require it), and the same step made a marker
//! checked only at load ("No, typer only", 2026-12-14): its provider tests nothing at run time, so a test
//! there cannot tell two types apart. A function value's type is read at run time (step 6a), and
//! `Function`'s provider is built from its parameters' as a marker's was: the rows put the type
//! they tell apart in an operation's parameter, `operation fI(x: Ph[T = Int64]) -> Int64`, and test
//! the operation's reference at the arrow. Each row was measured at the marker before (the runs in
//! the design doc), and again at the arrow (2026-12-15, "S3b.6b++ — the rows rewritten").

use crate::common::{assert_refused_naming, load_errors_of, load_kb_with, shown_rows, try_query_unary};

/// A rule written once for every type, `el`. Each row loads this base with its own
/// part ([`program`]), so a back-out that refuses one part fails the row that loads it, and no
/// other.
const BASE: &str = r#"
namespace s3b6pp
  import anthill.prelude.{Int64, String, Float, Bool, List, Option, Error, Delay, WeakOrd, SortedSet}
  import anthill.prelude.Option.{some}
  import anthill.prelude.Delay.{delayed}
  import anthill.reflect.{SortDomain, Term, TypeValue}
  sort Wrap
    sort T = ?
    entity w
    rule el(?x: T) :- true
  end
PART
end
"#;

/// [`BASE`] with `part` inside its namespace.
fn program(part: &str) -> String {
    BASE.replace("PART\n", part)
}

/// The answers of the unary relation `s3b6pp.<name>`, each asserted definite, as printed.
fn answers_in(kb: &mut anthill_core::kb::KnowledgeBase, name: &str) -> Vec<String> {
    let rows = shown_rows(kb, &format!("s3b6pp.{name}"));
    rows.iter()
        .map(|(answer, definite)| {
            assert!(*definite, "{name}: a definite answer, got {rows:?}");
            answer.clone()
        })
        .collect()
}

/// A PARAMETER NO FIELD FILLS TELLS TWO TYPES APART. `Ph[T]`'s one constructor `ph` has no field,
/// so its `fill` reads nothing at `T`; its provider holds `T`'s all the same, and the test at
/// `(Ph[T = Int64]) -> Int64` reads `Ph[T = Int64]` off it. `fI` takes a `Ph[T = Int64]`, `fS` a
/// `Ph[T = String]`: each test answers its own, and so does a column at the arrow and `el` cited
/// there. At a type with no domain, `Ph[T = Term]`, there is no provider to hold, and the test is
/// refused at load, as `Box[T = Term]`'s is.
///
/// Measured at the marker: FAILS under [C] (no condition at `T`: `atInt` answered `pi` and `ps`,
/// neither definite) and [P]. At the arrow (2026-12-15): the same two.
#[test]
fn a_parameter_no_field_fills_tells_two_types_apart() {
    let part = r#"
  sort Ph[T]
    entity ph
  end
  operation fI(x: Ph[T = Int64]) -> Int64 = 1
  operation fS(x: Ph[T = String]) -> Int64 = 2
  fact m("fI", fI)
  fact m("fS", fS)
  rule atInt(?t) :- m(?t, ?f), SortDomain[T = (Ph[T = Int64]) -> Int64].check(?f)
  rule atStr(?t) :- m(?t, ?f), SortDomain[T = (Ph[T = String]) -> Int64].check(?f)
  rule colInt(?f: (Ph[T = Int64]) -> Int64) :- true
  rule viaCol(?t) :- m(?t, ?f), colInt(?f)
  rule elInt(?t) :- m(?t, ?f), Wrap[T = (Ph[T = Int64]) -> Int64].el(?f)
"#;
    let mut kb = load_kb_with(&program(part));
    assert_eq!(answers_in(&mut kb, "atInt"), ["\"fI\""]);
    assert_eq!(answers_in(&mut kb, "atStr"), ["\"fS\""]);
    assert_eq!(answers_in(&mut kb, "viaCol"), ["\"fI\""]);
    assert_eq!(answers_in(&mut kb, "elInt"), ["\"fI\""]);
    let errs = load_errors_of(&program(
        "  sort Ph[T]\n    entity ph\n  end\n  rule atTerm(?x) :- ?x <=> Ph.ph, SortDomain[T = Ph[T = Term]].check(?x)\n",
    ));
    assert_refused_naming(
        &errs,
        &["no provider answers `anthill.reflect.SortDomain[T = anthill.reflect.Term]`"],
        "a parameter at a type with no domain",
    );
}

/// A CONSTRUCTOR PARAMETER TELLS TWO TYPES APART. `Tag[F[T]]` has a constructor, and its
/// provider holds the constructor's own at `F`, `List`'s or `Option`'s with its `T` unwritten:
/// `(Tag[F = List]) -> Int64` and `(Tag[F = Option]) -> Int64` are two types. `fL` takes the first
/// argument, `fO` the second, and each test answers its own.
///
/// Measured at the marker: FAILS under [K] (nothing held at `F`: `atList` answered `tl` and
/// `to`), [C] (the same, neither definite) and [P]. At the arrow (2026-12-15): the same three.
#[test]
fn a_constructor_parameter_tells_two_types_apart() {
    let part = r#"
  sort Tag[F[T]]
    entity tag(n: Int64)
  end
  operation fL(x: Tag[F = List]) -> Int64 = 1
  operation fO(x: Tag[F = Option]) -> Int64 = 2
  fact m("fL", fL)
  fact m("fO", fO)
  rule atList(?t) :- m(?t, ?f), SortDomain[T = (Tag[F = List]) -> Int64].check(?f)
  rule atOpt(?t) :- m(?t, ?f), SortDomain[T = (Tag[F = Option]) -> Int64].check(?f)
  rule own(?x) :- ?x <=> tag(n: 1), SortDomain[T = Tag[F = List]].check(?x)
"#;
    let mut kb = load_kb_with(&program(part));
    assert_eq!(answers_in(&mut kb, "atList"), ["\"fL\""]);
    assert_eq!(answers_in(&mut kb, "atOpt"), ["\"fO\""]);
    assert_eq!(answers_in(&mut kb, "own"), ["tag(n: 1)"]);
}

/// A NAMED REQUIREMENT'S PARAMETER IS READ OFF ITS OWN SLOT. `SortedSet[T, O]` states `requires
/// O: WeakOrd[T]`: its provider holds, in that requirement's slot, the provider `O` names, and no
/// `SortDomain` at `O` (decided with the user 2026-12-13, "Hold O's provider"). The type read off
/// it names `O` by it: `SortedSet[T = String, O = ByLength]` and `SortedSet[T = String, O =
/// String]` are two types, each the argument of an arrow here.
///
/// Measured at the marker: FAILS under [O] (refused at load: no provider answers `SortDomain[T =
/// ByLength]`) and [P]. At the arrow (2026-12-15): the same two.
#[test]
fn a_named_requirements_parameter_is_read_off_its_own_slot() {
    let part = r#"
  sort ByLength
    import anthill.prelude.String.{length}
    import anthill.prelude.Numeric.{sub}
    provides WeakOrd[T = String]
    operation compare(a: String, b: String) -> Int64 = sub(length(a), length(b))
  end
  operation fB(x: SortedSet[T = String, O = ByLength]) -> Int64 = 1
  operation fD(x: SortedSet[T = String, O = String]) -> Int64 = 2
  fact m("fB", fB)
  fact m("fD", fD)
  rule atBL(?t) :- m(?t, ?f), SortDomain[T = (SortedSet[T = String, O = ByLength]) -> Int64].check(?f)
  rule atDF(?t) :- m(?t, ?f), SortDomain[T = (SortedSet[T = String, O = String]) -> Int64].check(?f)
"#;
    let mut kb = load_kb_with(&program(part));
    assert_eq!(answers_in(&mut kb, "atBL"), ["\"fB\""]);
    assert_eq!(answers_in(&mut kb, "atDF"), ["\"fD\""]);
}

/// A VALUE WRITTEN IN A BRACKET IS ITS OWN PROVIDER, the one-value provider (decided with the user
/// 2026-12-13, "One-value provider"), and the type read off it is the value: `Vec[T = Int64, N =
/// 3]` and `Vec[T = Int64, N = 4]` are two types, and so are `N = 0.0` and `N = "c"`. Two values
/// the typer holds equal are one type: `0.0` and `-0.0`, which a file may write as one type too.
/// Before, each program was refused at load, "no provider answers `TypeValue[T = 3]`".
///
/// Each is an arrow's argument here (`operation f3(x: Vec[T = Int64, N = 3]) -> Int64`).
///
/// Measured at the marker: FAILS under [1] (refused at load: no provider answers `SortDomain[T =
/// 3]`), [C] (nothing held at `N`: `at3` answered all five values, none definite) and [P]. At the
/// arrow (2026-12-15): the same three.
#[test]
fn a_value_in_a_bracket_tells_two_types_apart() {
    let part = r#"
  sort Vec[T, N]
    entity vec(items: List[T = T])
  end
  operation f3(x: Vec[T = Int64, N = 3]) -> Int64 = 3
  operation f4(x: Vec[T = Int64, N = 4]) -> Int64 = 4
  operation fz(x: Vec[T = Int64, N = 0.0]) -> Int64 = 0
  operation fnz(x: Vec[T = Int64, N = -0.0]) -> Int64 = 0
  operation fs(x: Vec[T = Int64, N = "c"]) -> Int64 = 5
  fact m("f3", f3)
  fact m("f4", f4)
  fact m("fz", fz)
  fact m("fnz", fnz)
  fact m("fs", fs)
  rule own(?x) :- ?x <=> vec(items: [1]), SortDomain[T = Vec[T = Int64, N = 3]].check(?x)
  rule at3(?t) :- m(?t, ?f), SortDomain[T = (Vec[T = Int64, N = 3]) -> Int64].check(?f)
  rule at4(?t) :- m(?t, ?f), SortDomain[T = (Vec[T = Int64, N = 4]) -> Int64].check(?f)
  rule atZ(?t) :- m(?t, ?f), SortDomain[T = (Vec[T = Int64, N = 0.0]) -> Int64].check(?f)
  rule atS(?t) :- m(?t, ?f), SortDomain[T = (Vec[T = Int64, N = "c"]) -> Int64].check(?f)
"#;
    let mut kb = load_kb_with(&program(part));
    assert_eq!(answers_in(&mut kb, "own"), ["vec(items: [1])"]);
    assert_eq!(answers_in(&mut kb, "at3"), ["\"f3\""]);
    assert_eq!(answers_in(&mut kb, "at4"), ["\"f4\""]);
    assert_eq!(answers_in(&mut kb, "atZ"), ["\"fz\"", "\"fnz\""]);
    assert_eq!(answers_in(&mut kb, "atS"), ["\"fs\""]);
}

/// A RECURSION AT A LARGER TYPE OVER A FUNCTION TYPE LOADS, and answers at each depth. `polyN`'s
/// goal is at `(A) -> Int64`, whose provider is built from `A`'s, so the rule takes its domain at
/// `A`, and the recursion at `Option[T = A]` builds its own from it, as one over `Option[T = A]`
/// does. Before, the read was taken whole and grew with each turn: refused at load, "a larger type
/// than its own". A type with no domain is still taken whole, and still grows
/// (`wi_v69ps_s3b6p_implicit_domain_test`'s `HashSet[T = A]`).
///
/// Measured at `Marker[T = A]`, before the typer-only rule moved the row: FAILS under [W] (refused
/// at load, "a larger type than its own") and [P]. At `(A) -> Int64` (2026-12-15): FAILS under [P]
/// alone. It passes [W]: that switch took a read whole at a sort whose test is the whole type, a
/// marker, and an arrow's read does not reach it.
#[test]
fn a_recursion_at_a_larger_type_over_a_function_type_loads() {
    let part = r#"
  sort Nat
    entity zero
    entity succ(p: Nat)
  end
  operation fI(x: Int64) -> Int64 = 1
  operation fO(x: Option[T = Int64]) -> Int64 = 2
  fact named("fI", fI)
  fact named("fO", fO)
  sort Fwd
    sort A = ?
    entity fw
    rule polyN(?t, ?d) :- ?d <=> Nat.zero, named(?t, ?f), Wrap[T = (A) -> Int64].el(?f)
    rule polyN(?t, ?d) :- ?d <=> Nat.succ(p: ?n), Fwd[A = Option[T = A]].polyN(?t, ?n)
  end
  rule depth0(?t) :- Fwd[A = Int64].polyN(?t, Nat.zero)
  rule depth1(?t) :- Fwd[A = Int64].polyN(?t, Nat.succ(p: Nat.zero))
  rule depth2(?t) :- Fwd[A = Int64].polyN(?t, Nat.succ(p: Nat.succ(p: Nat.zero)))
"#;
    let mut kb = load_kb_with(&program(part));
    assert_eq!(answers_in(&mut kb, "depth0"), ["\"fI\""], "at `(Int64) -> Int64`");
    assert_eq!(answers_in(&mut kb, "depth1"), ["\"fO\""], "at `(Option[T = Int64]) -> Int64`");
    assert_eq!(answers_in(&mut kb, "depth2"), Vec::<String>::new(), "one level deeper");
}

/// A FUNCTION FIELD OVER A SORT'S PARAMETERS HAS A DOMAIN. `Delay[T, E]`'s one field is `thunk: ()
/// -> T @ E`, a function type over both parameters, its row the one variable `E`: its provider is
/// built from `T`'s and `E`'s, and `check` at `Delay[T = Int64, E = {}]` tests the thunk's type.
/// Before, `Delay` had no domain, and the test was refused at load, "no provider answers".
///
/// FAILS under [R] (refused at load, as before) and [P].
#[test]
fn a_function_field_over_a_sorts_parameters_has_a_domain() {
    let part = r#"
  operation mkI() -> Delay[T = Int64, E = {}] = delayed(lambda () -> 5)
  operation mkS() -> Delay[T = String, E = {}] = delayed(lambda () -> "a")
  rule vals(?t, ?v) :- ?t <=> "i", ?v <=> mkI()
  rule vals(?t, ?v) :- ?t <=> "s", ?v <=> mkS()
  rule atInt(?t) :- vals(?t, ?v), SortDomain[T = Delay[T = Int64, E = {}]].check(?v)
  rule atStr(?t) :- vals(?t, ?v), SortDomain[T = Delay[T = String, E = {}]].check(?v)
"#;
    let mut kb = load_kb_with(&program(part));
    assert_eq!(answers_in(&mut kb, "atInt"), ["\"i\""]);
    assert_eq!(answers_in(&mut kb, "atStr"), ["\"s\""]);
}

/// AN EFFECT ROW HAS A PROVIDER WHERE EACH OF ITS EFFECTS HAS ONE, built from the effect's
/// parameters' (`Error[T = String]`'s from `String`'s). `EHS`'s field is at `(Int64) -> Int64 @
/// {Error[T = String]}`: `EHS` has a domain, and its check tests the field at that type, passing
/// `inc`, `boom` and `boomS` and refusing `boomI`, which raises `Error[T = Int64]`. A row whose
/// effect leaves its payload open, `{Error}`, has none (decided with the user 2026-12-13): `EH`,
/// whose field is at `(Int64) -> Int64 @ {Error}`, has no domain, so its check is refused at load,
/// and a column there keeps its guard alone, which passes every function of that type.
///
/// FAILS under [E] (`EHS` has no domain: refused at load) and [X] (`EH` has one). Passes [P] by
/// design: the field's type is closed, and the test is at the type itself.
#[test]
fn an_effect_row_has_a_provider_where_each_effect_has_one() {
    let part = r#"
  operation inc(x: Int64) -> Int64 = x + 1
  operation boom(x: Int64) -> Int64 effects {Error} = x
  operation boomS(x: Int64) -> Int64 effects {Error[T = String]} = x
  operation boomI(x: Int64) -> Int64 effects {Error[T = Int64]} = x
  fact named("inc", inc)
  fact named("boom", boom)
  fact named("boomS", boomS)
  fact named("boomI", boomI)
  sort EHS
    entity ehs(f: (Int64) -> Int64 @ {Error[T = String]})
  end
  sort EH
    entity eh(f: (Int64) -> Int64 @ {Error})
  end
  rule atStr(?t) :- named(?t, ?f), SortDomain[T = EHS].check(ehs(f: ?f))
  rule anyErr(?f: (Int64) -> Int64 @ {Error}) :- true
  rule atAny(?t) :- named(?t, ?f), anyErr(?f)
"#;
    let mut kb = load_kb_with(&program(part));
    assert_eq!(answers_in(&mut kb, "atStr"), ["\"inc\"", "\"boom\"", "\"boomS\""]);
    assert_eq!(answers_in(&mut kb, "atAny"), ["\"inc\"", "\"boom\"", "\"boomS\"", "\"boomI\""]);
    let eh = kb.try_resolve_symbol("s3b6pp.EH").expect("`EH` is declared");
    assert!(!kb.has_sort_domain(eh), "`EH` has no domain");
    let errs = load_errors_of(&program(&format!(
        "{part}  rule atOpen(?t) :- named(?t, ?f), SortDomain[T = EH].check(eh(f: ?f))\n"
    )));
    assert_refused_naming(
        &errs,
        &["no provider answers `anthill.reflect.SortDomain[T = s3b6pp.EH]`"],
        "a check at a sort whose field's row leaves a payload open",
    );
}

/// A SPEC GOAL AT A SORT'S OWN PARAMETER HOLDS BY THE REQUIREMENT THE SORT STATES. `States[T]`
/// states `requires WeakOrd[T = T]`, and its rule `has` writes the goal `WeakOrd[T = T]`: the goal
/// is the sort's requirement, which each citation supplies at its type. `SortDomain[T = T]` in
/// `Silent[T]`, which states nothing, holds by the domain the rule takes with no line written, and
/// `SortDomain[T = Option[T = T]]` by one built from it. Before, each answered nothing: a sort's
/// parameter is no type at run time, and the goal searched for one. A rule's own type parameter
/// holds its guard as before (`own`).
///
/// FAILS under [G] (`s1` answers nothing, as before) and [H] (`d4`, at `Spec1`, which has no
/// domain, answers).
#[test]
fn a_spec_goal_at_a_sorts_own_parameter_holds_by_its_requirement() {
    let part = r#"
  sort Opaque
  end
  sort Spec1[T]
    operation f(x: T) -> Int64
  end
  rule own[B](?x: B, ?d) :- WeakOrd[T = B], ?d <=> 1
  sort States[T]
    requires WeakOrd[T = T]
    rule has(?d) :- WeakOrd[T = T], ?d <=> 1
    rule inner(?d) :- has(?d)
    rule innerB(?d) :- States[T = T].has(?d)
  end
  sort Silent[T]
    rule dom(?d) :- SortDomain[T = T], ?d <=> 1
    rule domOpt(?d) :- SortDomain[T = Option[T = T]], ?d <=> 2
  end
  sort Req[A]
    requires TypeValue[T = A]
    rule tv(?d) :- TypeValue[T = A], ?d <=> 3
  end
  rule owned(?d) :- own(5, ?d)
  rule s1(?d) :- States[T = Int64].has(?d)
  rule s2(?d) :- States[T = Int64].inner(?d)
  rule s3(?d) :- States[T = Int64].innerB(?d)
  rule d1(?d) :- Silent[T = Int64].dom(?d)
  rule d2(?d) :- Silent[T = Int64].domOpt(?d)
  rule d3(?d) :- Silent[T = Opaque].dom(?d)
  rule d4(?d) :- Silent[T = Spec1[T = Int64]].dom(?d)
  rule r1(?d) :- Req[A = Int64].tv(?d)
"#;
    let mut kb = load_kb_with(&program(part));
    for (name, want) in [
        ("owned", "1"),
        ("s1", "1"),
        ("s2", "1"),
        ("s3", "1"),
        ("d1", "1"),
        ("d2", "2"),
        ("d3", "1"),
        ("r1", "3"),
    ] {
        assert_eq!(answers_in(&mut kb, name), [want], "{name}");
    }
    // A spec has no domain: `SortDomain[T = Spec1[T = Int64]]` holds nowhere, written whole as
    // through the rule.
    assert_eq!(answers_in(&mut kb, "d4"), Vec::<String>::new(), "at a spec");
}

/// A SPEC GOAL AT A SORT'S OWN PARAMETER THAT THE SORT DOES NOT STATE IS REFUSED AT LOAD, naming
/// the two ways to write it (decided with the user 2026-12-13, "Refuse it"): the requirement on
/// the sort, or a type parameter of the rule's own and the guard at it. Before, the clause loaded
/// and answered nothing.
///
/// FAILS under [G] (`has` loads).
#[test]
fn a_spec_goal_the_sort_does_not_state_is_refused() {
    for (rule, goal) in [("has", "WeakOrd[T = T]"), ("tv", "TypeValue[T = T]")] {
        let part = format!("  sort Silent[T]\n    rule {rule}(?d) :- {goal}, ?d <=> 1\n  end\n");
        let errs = load_errors_of(&program(&part));
        assert_eq!(errs.len(), 1, "`{rule}`: one refusal, got {errs:?}");
        assert_refused_naming(
            &errs,
            &[
                "`Silent` states none",
                &format!("write `requires {goal}` on the sort"),
                "give the rule a type parameter of its own and the guard at it",
            ],
            rule,
        );
    }
}

/// A GOAL ON THE `.domain` OF A SORT WITH NO DOMAIN IS REFUSED, WITH THE REASON, in a rule body,
/// under a `not`, and in a query. `Hs[T]`'s field holds a `Map`, which has no domain. Before, the
/// goal loaded and answered nothing, and under a `not` it held. In a bare `or` branch it is not
/// refused, as a goal that names nothing is not.
///
/// FAILS under [D], at each of the three (the query answers nothing, with no word); the bare `or`
/// branch passes it by design.
#[test]
fn a_domain_goal_of_a_sort_with_no_domain_is_refused() {
    let sort = "  import anthill.prelude.{Map, Unit}\n  sort Hs[T]\n    entity hs(m: Map[K = T, V = Unit])\n  end\n";
    let reason = "sort `s3b6pp.Hs` has no derived domain, so no `.domain` to cite: field `m` of constructor \
                  `s3b6pp.Hs.hs` has a type with no `SortDomain`";
    for (label, rule) in [
        ("a rule body", "  rule r(?x) :- Hs.domain(?x)\n"),
        ("a `not`", "  rule r(?x: Int64) :- ?x <=> 5, not(Hs.domain(?x))\n"),
    ] {
        let errs = load_errors_of(&program(&format!("{sort}{rule}")));
        assert_eq!(errs.len(), 1, "{label}: one refusal, got {errs:?}");
        assert_refused_naming(&errs, &[reason], label);
    }
    let mut kb = load_kb_with(&program(&format!(
        "{sort}  rule alt(?x: Int64) :- ?x <=> 5, (Hs.domain(?x) | ?x <=> 5)\n"
    )));
    assert_eq!(answers_in(&mut kb, "alt"), ["5"], "a bare `or` branch");
    let refused = try_query_unary(&mut kb, "s3b6pp.Hs.domain")
        .map(|rows| rows.len())
        .expect_err("the query is refused");
    assert!(refused.to_string().contains(reason), "{refused}");
}
