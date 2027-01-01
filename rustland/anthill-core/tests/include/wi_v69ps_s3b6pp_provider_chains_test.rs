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
//! requirement introduces (`SortedSet`'s `O`) the provider it names. A goal over facts reads the
//! type it selects them by off the provider it is given, each parameter off the provider held there
//! (`fact_goals::sort_domain_dictionary_type`). Two more parts of the step: a spec goal at a sort's own parameter
//! holds by the requirement the sort states, `SortDomain` there by the domain the rule takes with
//! no line written, and is refused where the sort states nothing; and a goal on the `.domain` of a
//! sort with no domain was refused, with the reason (077 S3b removed the `.domain` name: such a
//! goal names nothing, `wi_v69ps_s3b_old_domain_spellings_test`).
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
//! holding whatever the evidence; [D] a `.domain` goal of a sort with no domain not refused (its
//! row went with the `.domain` name);
//! [P] the whole-type test reading the provider's sort alone; [W] a read at `Marker[T = A]`
//! taken whole, which fails no row since the rows moved to function types (below). [P] and [E]
//! fail rows of the earlier steps too, which their files name. [O] fails
//! `wi_dapcn_s35d_refused_at_load_test::a_requirement_of_another_spec_leaves_a_parameters_slot_to_it`
//! too (measured 2026-12-15, the first run that selected that file).
//!
//! THE ROWS TELL TYPES APART THROUGH THE FACTS A GOAL SELECTS. `Sel[A]`'s rule `at` reads the facts
//! of `FH` whose operation takes an `A`, and the type it selects them by is read off the provider
//! the citation passes for `A`: `Sel[Ph[Int64]].at(?t)` answers the operation over `Ph[Int64]` and
//! not the one over `Ph[String]`. The rows were written over a marker first, then over a `check` at
//! the arrow; a function type provides no `SortDomain` since proposal 077.1 stage 3, and a `check`
//! there is refused at load (`wi_c0gk0_no_test_without_sort_domain_test`). The back-outs named at
//! the rows were measured in those older forms.

use crate::common::{assert_refused_naming, load_errors_of, load_kb_with, shown_rows};

/// A rule written once for every type, `at`. Each row loads this base with its own
/// part ([`program`]), so a back-out that refuses one part fails the row that loads it, and no
/// other.
const BASE: &str = r#"
namespace s3b6pp
  import anthill.prelude.{Int64, String, Float, Bool, List, Option, Error, Delay, WeakOrd, SortedSet}
  import anthill.prelude.Option.{some}
  import anthill.prelude.Delay.{delayed}
  import anthill.reflect.{SortDomain, SortDomainFill, Term, TypeValue}
  sort FH[E]
    entity fh(t: String, h: E)
  end
  sort Sel[A]
    rule at(?t: String) :- SortDomainFill[A], FH[E = (A) -> Int64].fh(t: ?t)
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
/// so its `fill` reads nothing at `T`; its provider holds `T`'s all the same, and
/// `Ph[T = Int64]` is read off it. `fI` takes a `Ph[T = Int64]`, `fS` a `Ph[T = String]`: each
/// citation answers its own. At a type with no domain, `Ph[T = Term]`, there is no provider to hold, and a `check` is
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
  fact fh(t: "fI", h: fI)
  fact fh(t: "fS", h: fS)
  rule atInt(?t: String) :- Sel[A = Ph[T = Int64]].at(?t)
  rule atStr(?t: String) :- Sel[A = Ph[T = String]].at(?t)
"#;
    let mut kb = load_kb_with(&program(part));
    assert_eq!(answers_in(&mut kb, "atInt"), ["\"fI\""]);
    assert_eq!(answers_in(&mut kb, "atStr"), ["\"fS\""]);
    let errs = load_errors_of(&program(
        "  sort Ph[T]\n    entity ph\n  end\n  rule atTerm(?x) :- ?x <=> Ph.ph, SortDomain[T = Ph[T = Term]].check(?x, [], ?)\n",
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
/// argument, `fO` the second, and each citation answers its own.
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
  fact fh(t: "fL", h: fL)
  fact fh(t: "fO", h: fO)
  rule atList(?t: String) :- Sel[A = Tag[F = List]].at(?t)
  rule atOpt(?t: String) :- Sel[A = Tag[F = Option]].at(?t)
  rule own(?x) :- ?x <=> tag(n: 1), SortDomain[T = Tag[F = List]].check(?x, [], ?)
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
  fact fh(t: "fB", h: fB)
  fact fh(t: "fD", h: fD)
  rule atBL(?t: String) :- Sel[A = SortedSet[T = String, O = ByLength]].at(?t)
  rule atDF(?t: String) :- Sel[A = SortedSet[T = String, O = String]].at(?t)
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
  fact fh(t: "f3", h: f3)
  fact fh(t: "f4", h: f4)
  fact fh(t: "fz", h: fz)
  fact fh(t: "fnz", h: fnz)
  fact fh(t: "fs", h: fs)
  rule own(?x) :- ?x <=> vec(items: [1]), SortDomain[T = Vec[T = Int64, N = 3]].check(?x, [], ?)
  rule at3(?t: String) :- Sel[A = Vec[T = Int64, N = 3]].at(?t)
  rule at4(?t: String) :- Sel[A = Vec[T = Int64, N = 4]].at(?t)
  rule atZ(?t: String) :- Sel[A = Vec[T = Int64, N = 0.0]].at(?t)
  rule atS(?t: String) :- Sel[A = Vec[T = Int64, N = "c"]].at(?t)
"#;
    let mut kb = load_kb_with(&program(part));
    assert_eq!(answers_in(&mut kb, "own"), ["vec(items: [1])"]);
    assert_eq!(answers_in(&mut kb, "at3"), ["\"f3\""]);
    assert_eq!(answers_in(&mut kb, "at4"), ["\"f4\""]);
    assert_eq!(answers_in(&mut kb, "atZ"), ["\"fz\"", "\"fnz\""]);
    assert_eq!(answers_in(&mut kb, "atS"), ["\"fs\""]);
}

/// A RECURSION AT A LARGER TYPE OVER A FUNCTION TYPE LOADS, and answers at each depth. `polyN`'s
/// goal selects the facts at `(A) -> Int64`, a type read off `A`'s provider, and the recursion at
/// `Option[T = A]` builds the provider it passes from `A`'s. A type with no domain is taken whole, and grows
/// (`wi_v69ps_s3b6p_implicit_domain_test`'s `HashSet[T = A]`).
///
/// Before stage 3 of proposal 077.1 the goal was `el` at `(A) -> Int64`, over a value of an untyped
/// table: `el`'s column takes a value of its type alone now, and nothing tests one there.
#[test]
fn a_recursion_at_a_larger_type_over_a_function_type_loads() {
    let part = r#"
  sort Nat
    entity zero
    entity succ(p: Nat)
  end
  operation fI(x: Int64) -> Int64 = 1
  operation fO(x: Option[T = Int64]) -> Int64 = 2
  fact fh(t: "fI", h: fI)
  fact fh(t: "fO", h: fO)
  sort Fwd[A]
    rule polyN(?t: String, ?d: Nat) :- SortDomainFill[A], ?d <=> Nat.zero, FH[E = (A) -> Int64].fh(t: ?t)
    rule polyN(?t: String, ?d: Nat) :- SortDomainFill[A], ?d <=> Nat.succ(p: ?n), Fwd[A = Option[T = A]].polyN(?t, ?n)
  end
  rule depth0(?t: String) :- Fwd[A = Int64].polyN(?t, Nat.zero)
  rule depth1(?t: String) :- Fwd[A = Int64].polyN(?t, Nat.succ(p: Nat.zero))
  rule depth2(?t: String) :- Fwd[A = Int64].polyN(?t, Nat.succ(p: Nat.succ(p: Nat.zero)))
"#;
    let mut kb = load_kb_with(&program(part));
    assert_eq!(answers_in(&mut kb, "depth0"), ["\"fI\""], "at `(Int64) -> Int64`");
    assert_eq!(answers_in(&mut kb, "depth1"), ["\"fO\""], "at `(Option[T = Int64]) -> Int64`");
    assert_eq!(answers_in(&mut kb, "depth2"), Vec::<String>::new(), "one level deeper");
}

/// A SORT WITH A FUNCTION FIELD OVER ITS PARAMETERS HAS A PROVIDER OF `SortDomainFill` ALONE.
/// `Delay[T, E]`'s one field is `thunk: () -> T @ E`, a function type over both parameters. Two
/// types over it are told apart by what the citation passes: the operation over `Delay[T = Int64,
/// E = {}]` is answered, and the one over `Delay[T = String, E = {}]` is not. A `check` at `Delay`
/// is refused at load: a function cannot be tested, so neither can a value that holds one
/// (proposal 077.1 stage 3; before it the check tested the thunk's type).
///
/// The two answers passed before the stage's repair of a goal over facts, which read the facts at
/// both (measured 2026-12-29); the refusal FAILS under [C] of
/// `wi_c0gk0_no_test_without_sort_domain_test`.
#[test]
fn a_function_field_over_a_sorts_parameters_has_a_fill_alone() {
    let part = r#"
  operation hI(x: Delay[T = Int64, E = {}]) -> Int64 = 1
  operation hS(x: Delay[T = String, E = {}]) -> Int64 = 2
  fact fh(t: "hI", h: hI)
  fact fh(t: "hS", h: hS)
  rule atInt(?t: String) :- Sel[A = Delay[T = Int64, E = {}]].at(?t)
  rule atStr(?t: String) :- Sel[A = Delay[T = String, E = {}]].at(?t)
"#;
    let mut kb = load_kb_with(&program(part));
    assert_eq!(answers_in(&mut kb, "atInt"), ["\"hI\""]);
    assert_eq!(answers_in(&mut kb, "atStr"), ["\"hS\""]);
    let errs = load_errors_of(&program(
        "  operation mkI() -> Delay[T = Int64, E = {}] = delayed(lambda () -> 5)\n  \
         rule at(?v) :- ?v <=> mkI(), SortDomain[T = Delay[T = Int64, E = {}]].check(?v, [], ?)\n",
    ));
    assert_refused_naming(&errs, &["no provider answers `anthill.reflect.SortDomain[T = "], "a check at `Delay`");
}

/// AN EFFECT ROW IS PART OF THE TYPE A GOAL SELECTS FACTS BY, built from the effect's parameters'
/// (`Error[T = String]`'s from `String`'s). `kI` takes a function with no effect, `kE` one that may
/// raise `Error[T = String]`, `kO` one whose effect leaves its payload open: `at` cited at the
/// first two answers each its own, by its row.
///
/// A SORT WITH A FUNCTION FIELD PROVIDES NO `SortDomain`, whatever its row: `EHS`, whose field is at
/// `(Int64) -> Int64 @ {Error[T = String]}`, had one before stage 3 of proposal 077.1, and `EH`,
/// whose row leaves its payload open, had none. A check at each is refused at load. A column at
/// the open row takes every function of that type, judged at load.
#[test]
fn an_effect_row_tells_two_types_apart() {
    let part = r#"
  operation inc(x: Int64) -> Int64 = x + 1
  operation boom(x: Int64) -> Int64 effects {Error} = x
  operation boomS(x: Int64) -> Int64 effects {Error[T = String]} = x
  operation kI(f: (Int64) -> Int64) -> Int64 = 1
  operation kE(f: (Int64) -> Int64 @ {Error[T = String]}) -> Int64 = 2
  fact fh(t: "kI", h: kI)
  fact fh(t: "kE", h: kE)
  rule atPure(?t: String) :- Sel[A = (Int64) -> Int64].at(?t)
  rule atStr(?t: String) :- Sel[A = (Int64) -> Int64 @ {Error[T = String]}].at(?t)
  sort EHS
    entity ehs(f: (Int64) -> Int64 @ {Error[T = String]})
  end
  sort EH
    entity eh(f: (Int64) -> Int64 @ {Error})
  end
  rule anyErr(?f: (Int64) -> Int64 @ {Error}) :- true
  rule atAny(?t) :- anyErr(inc), anyErr(boom), anyErr(boomS), ?t <=> 1
"#;
    let mut kb = load_kb_with(&program(part));
    assert_eq!(answers_in(&mut kb, "atPure"), ["\"kI\""]);
    assert_eq!(answers_in(&mut kb, "atStr"), ["\"kE\""]);
    assert_eq!(answers_in(&mut kb, "atAny"), ["1"]);
    for (sort, value) in [("EHS", "ehs(f: inc)"), ("EH", "eh(f: inc)")] {
        let sym = kb.try_resolve_symbol(&format!("s3b6pp.{sort}")).expect("the sort is declared");
        assert!(!kb.has_sort_domain(sym), "`{sort}` has no domain");
        let errs = load_errors_of(&program(&format!(
            "{part}  rule atField(?n) :- SortDomain[T = {sort}].check({value}, [], ?), ?n <=> 1\n"
        )));
        assert_refused_naming(
            &errs,
            &[&format!("no provider answers `anthill.reflect.SortDomain[T = s3b6pp.{sort}]`")],
            sort,
        );
    }
}

/// A SPEC GOAL AT A SORT'S OWN PARAMETER HOLDS BY THE REQUIREMENT THE SORT STATES. `States[T]`
/// states `requires WeakOrd[T = T]`, and its rule `has` writes the goal `WeakOrd[T = T]`: the goal
/// is the sort's requirement, which each citation supplies at its type. `SortDomain[T = T]` in
/// `Silent[T]`, which states nothing, holds by the domain the rule takes with no line written, and
/// `SortDomain[T = Option[T = T]]` by one built from it. Before, each answered nothing: a sort's
/// parameter is no type at run time, and the goal searched for one. A rule's own type parameter
/// holds its guard as before (`own`).
///
/// FAILS under [G] (`s1` answers nothing, as before).
#[test]
fn a_spec_goal_at_a_sorts_own_parameter_holds_by_its_requirement() {
    let part = r#"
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
        ("r1", "3"),
    ] {
        assert_eq!(answers_in(&mut kb, name), [want], "{name}");
    }
    // A sort with no constructors provides no `SortDomain`, a spec or not, so `dom` cannot be cited
    // there: refused at load. Before proposal 077.1 stage 3 the goal held at `Opaque` and answered
    // nothing at `Spec1`.
    for (decl, at) in [
        ("sort Opaque end", "Opaque"),
        ("sort Spec1[T]\n    operation f(x: T) -> Int64\n  end", "Spec1[T = Int64]"),
    ] {
        let errs = load_errors_of(&program(&format!(
            "  {decl}\n  sort Silent[T]\n    rule dom(?d) :- SortDomain[T = T], ?d <=> 1\n  end\n  \
             rule at(?d) :- Silent[T = {at}].dom(?d)\n"
        )));
        assert_refused_naming(&errs, &[&format!("requirement `SortDomain[{at}]` of `s3b6pp.Silent.dom`")], at);
    }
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

