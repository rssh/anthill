//! Proposal 077 S3.5e (WI-20261127-DAPCN with WI-20261127-V69PS; 060.1 §9) — NO TYPE IS READ OFF A
//! VALUE. A typed column's fill, a type test, a law a proof uses and a `@[simp]` equation's typed
//! variable are each at the type a citation passed or the typer gave, never at one read off the
//! value they meet. Record: `docs/design/077-s3-domains-by-head-and-typed-facts.md`, "S3.5e —
//! built". Rows that moved, each rewritten where it is and saying what it asserted before: 582's
//! and 8dxvk's rewriter rows (a raw term is not rewritten), shed7's unwritten argument (question 8
//! (a)), s2's guard element (question 9 (a)).
//!
//! BACK-OUTS, MEASURED 2026-12-09 over wi_tests, one temporary switch per mechanism (kept in
//! `docs/measurements/060.1-section9/s35e-backouts.py`, run by `s35e-backouts.sh`): each row here
//! names the switches that fail it. The design doc's "S3.5e — built" has the table, with the rows
//! of other files each switch fails, and the two that fail none (R2, R6), with why.

use crate::common::{load_errors_of, load_kb_with, resolve_with_messages, shown_rows};

/// `extra` written before the closing `end` of `src`, a program of one namespace.
fn with(src: &str, extra: &str) -> String {
    let at = src.rfind("end").expect("the namespace's `end`");
    format!("{}{extra}\n{}", &src[..at], &src[at..])
}

/// The operations of `errs` that owe `Boom` undeclared, each by its local name.
fn owing_boom(errs: &[String], ns: &str) -> Vec<String> {
    let mut owing: Vec<String> = errs
        .iter()
        .filter(|e| e.contains("undeclared effect: Boom"))
        .filter_map(|e| {
            let at = e.find(&format!("{ns}."))? + ns.len() + 1;
            let rest = &e[at..];
            Some(rest[..rest.find(".effects")?].to_string())
        })
        .collect();
    owing.sort();
    owing
}

// ── Question 9 (a): a guard's element is what the carrier's provision says ─────────────────────

const OUTS: &str = r#"
namespace s35e.outs
  import anthill.prelude.{List, Int64, String}
  sort Tagger
    sort C = ?
    sort Out = ?
    operation tag(x: C) -> Out
  end
  sort IT
    entity it(n: Int64)
    provides Tagger[C = IT, Out = Int64]
    operation tag(x: IT) -> Int64 = 1
  end
  rule outs[A](?x: A, ?o: List[T = ?e]) :- Tagger[C = A, Out = ?e], ?o <=> []
  rule viaRule(?o) :- outs(it(n: 1), ?o)
  rule viaLate(?o) :- outs(?x, ?o), ?x <=> it(n: 1)
  rule mk(?x: IT) :- ?x <=> it(n: 1)
  rule viaLate2(?o) :- outs(?x, ?o), mk(?x)
  rule viaFive(?o) :- outs(it(n: 1), ?o), ?o <=> [5]
end
"#;

/// A GUARD'S ELEMENT IS WHAT THE CARRIER'S PROVISION SAYS (question 9 (a), user 2026-12-09: "Fixed
/// by provision"). `outs`'s guard `Tagger[C = A, Out = ?e]` binds nothing at `?e`; where a citation
/// fixes `A` at `IT`, `IT`'s provision says `Out = Int64`, so `?o` is a `List[T = Int64]` there, and
/// the citation passes that type's domain. `viaRule`, `viaLate` (the carrier fixed after the goal,
/// by a bind) and `viaLate2` (by a later goal's column) answer `[]`, as does the query; `viaFive`
/// loads, and answers nothing. A column the goal puts at another type is refused, once: `["a"]` in
/// a rule and in a query, and `viaP`'s `B`. Before S3.5e the fill read `List[T = ?e]` with `?e`
/// open and held `[]` at every `?e`; with that read gone, `viaRule` faulted ("the type `List[T =
/// ?e]` … is open"), and `["a"]` loaded.
/// FAILS with the guard's elements not met (MG, `meet_guard_elements`): the query of `viaRule` is
/// refused, its column's type `List[T = ?e]` left open. FAILS with the meet after the walk taken
/// out (ML): the query of `viaLate2` is refused so (MEASURED 2026-12-09); `viaLate`'s bind is read
/// in the walk.
#[test]
fn a_guards_element_is_what_the_carriers_provision_says() {
    let mut kb = load_kb_with(OUTS);
    for qn in ["s35e.outs.viaRule", "s35e.outs.viaLate", "s35e.outs.viaLate2"] {
        assert_eq!(shown_rows(&mut kb, qn), [("nil".to_string(), true)], "{qn}: `[]` at `List[T = Int64]`");
    }
    assert_eq!(shown_rows(&mut kb, "s35e.outs.viaFive"), [], "`[]` is no `[5]`");
    let (sols, faults) = resolve_with_messages(OUTS, "s35e.outs.outs(s35e.outs.IT.it(n: 1), ?o)");
    assert_eq!(
        (sols.iter().filter(|s| s.is_definite()).count(), sols.len(), faults),
        (1, 1, Vec::<String>::new()),
        "the query answers `[]`, definite",
    );
    let refused = crate::common::query_pattern_refusals(&mut kb, "s35e.outs.outs(s35e.outs.IT.it(n: 1), [\"a\"])");
    assert_eq!(refused.len(), 1, "the query is refused once: {refused:?}");
    assert!(
        refused[0].contains("type mismatch in outs._2 (rule-column): expected List[T = Int64], got List[T = String]"),
        "{refused:?}",
    );
    for (rule, said) in [
        ("  rule viaRule2(?o) :- outs(it(n: 1), ?o), ?o <=> [\"a\"]", "got List[T = String]"),
        ("  rule viaP[B](?o: List[T = B]) :- outs(it(n: 1), ?o)", "got List[T = B]"),
    ] {
        let errs = load_errors_of(&with(OUTS, rule));
        assert_eq!(errs.len(), 1, "{rule}: one refusal: {errs:?}");
        assert!(
            errs[0].contains("type mismatch in outs._2 (rule-column): expected List[T = Int64]") && errs[0].contains(said),
            "{rule}: {errs:?}",
        );
    }
}

// ── R0: a fill passed nothing at an open type faults ──────────────────────────────────────────

/// A FILL PASSED NOTHING READS ITS BOUND AS THE CLAUSE FIXED IT, and faults where it is still open
/// (R0). A written `apply_domain(?d, 5, ?t, ?b)` is passed no dictionary and fixes no `?t`: the
/// goal is undecided, on the fault (which prints no bare variable as the type). Before S3.5e it
/// read `Int64` off `5` and held. At a type the goal writes, the fill decides: `5` is an `Int64`,
/// `"s"` is not.
/// FAILS with the fill reading the type off the value again (R0): the goal holds (MEASURED
/// 2026-12-09). The two controls pass either way, by design.
#[test]
fn a_fill_passed_nothing_at_an_open_type_faults() {
    let src = "namespace s35e.fill\n  import anthill.prelude.Int64\nend\n";
    let (sols, faults) = resolve_with_messages(src, "anthill.kernel.apply_domain(?d, 5, ?t, ?b)");
    assert_eq!(
        (sols.iter().filter(|s| s.is_definite()).count(), sols.len()),
        (0, 1),
        "undecided: the goal comes back as its own residual",
    );
    assert!(
        faults.iter().any(|m| m.contains("of a typed column is open where its value `5` is filled")),
        "the fault names the open type: {faults:?}",
    );
    let (sols, faults) = resolve_with_messages(src, "anthill.kernel.apply_domain(?d, 5, anthill.prelude.Int64, ?b)");
    assert_eq!((sols.iter().filter(|s| s.is_definite()).count(), faults), (1, Vec::<String>::new()), "`5` is an `Int64`");
    let (sols, _) = resolve_with_messages(src, "anthill.kernel.apply_domain(?d, \"s\", anthill.prelude.Int64, ?b)");
    assert!(sols.is_empty(), "`\"s\"` is no `Int64`");
}

/// A FILL AT A TYPE WITH AN OPEN VARIABLE FAULTS, NAMING THE TYPE (R0). The typed-head
/// `apply_domain(?d, [1, 2], List[T = ?t], ?b)` is passed no dictionary, and nothing fixes `?t`:
/// the goal is undecided, on the fault naming `List[T = ?t]`. Before S3.5e the fill read `Int64` off
/// `[1, 2]`, and the goal held.
/// FAILS with the fill reading the type off the value again (R0): the goal holds (MEASURED
/// 2026-12-09). Passes with the check binding the bound's variables into σ again (R2), as every row
/// does: the query's `?t` is a placeholder (S3.5c), which no pin binds.
#[test]
fn a_fill_at_a_type_with_an_open_variable_names_it() {
    let src = "namespace s35e.check\n  import anthill.prelude.{Int64, List}\nend\n";
    let (sols, faults) =
        resolve_with_messages(src, "anthill.kernel.apply_domain(?d, [1, 2], anthill.prelude.List[T = ?t], ?b)");
    assert_eq!(
        (sols.iter().filter(|s| s.is_definite()).count(), sols.len()),
        (0, 1),
        "undecided: the goal comes back as its own residual",
    );
    assert!(
        faults
            .iter()
            .any(|m| m.contains("the type `List[T = ") && m.contains("of a typed column is open where its value `[1, 2]` is filled")),
        "the fault names the open type: {faults:?}",
    );
}

// ── R1: a written `domain` goal binds no type ─────────────────────────────────────────────────

const DOMAINS: &str = r#"
namespace s35e.domains
  import anthill.prelude.{List, Int64, String}
  import anthill.kernel.{domain}
  rule twoTypes(?r) :- domain([1, 2], List[T = ?t]), domain(["a"], List[T = ?t]), ?r <=> 1
  rule atString(?r) :- domain([1, 2], List[T = String]), ?r <=> 1
end
"#;

/// A WRITTEN `domain` GOAL CHECKED ITS VALUE AT SOME INSTANCE OF ITS TYPE, AND BOUND NONE OF ITS
/// VARIABLES (R1, taken by default 10): `domain([1, 2], List[T = ?t])` held and left `?t` as it
/// was, so `domain(["a"], List[T = ?t])` held after it too, and `twoTypes` answered.
///
/// 077 S3b step 2 (user, 2026-12-10, "Refused, no repair"): the kernel's `domain` is not written in
/// a program. A goal at a type that holds a variable names no `check`: `twoTypes`'s two goals are
/// refused at their places, saying their type holds a variable. `atString`'s names its `check`,
/// which refutes `[1, 2]` as the written goal did: `atString` answers nothing (the control). The
/// builtin still decides a typed head's guard at some instance and binds nothing (S3.5e (B)).
/// FAILS with the refusal backed out (`refuse_written_type_test`): the program loads.
#[test]
fn a_domain_goal_at_a_type_with_a_variable_is_refused() {
    let errors = crate::common::load_errors_of(DOMAINS);
    let at = |line_col: &str, says: &str| {
        errors.iter().any(|e| e.starts_with(line_col) && e.contains(says))
    };
    let no_repair = "got `anthill.kernel.domain`, the kernel's own test, which a program does not \
                     write, at `List[T = ?t]`, which holds a variable";
    assert!(
        errors.len() == 3
            && at("5:24: ", no_repair)
            && at("5:54: ", no_repair)
            && at("6:24: ", "`SortDomain[T = List[T = String]].check([1, 2])`"),
        "two refusals with no repair, one naming its `check`: {errors:#?}"
    );
    let checked = DOMAINS
        .replace("  import anthill.kernel.{domain}\n", "  import anthill.reflect.{SortDomain}\n")
        .replace(
            "  rule twoTypes(?r) :- domain([1, 2], List[T = ?t]), domain([\"a\"], List[T = ?t]), ?r <=> 1\n",
            "",
        )
        .replace("domain([1, 2], List[T = String])", "SortDomain[T = List[T = String]].check([1, 2])");
    let mut kb = load_kb_with(&checked);
    assert_eq!(shown_rows(&mut kb, "s35e.domains.atString"), []);
}

// ── R6: a law a proof uses is at the types the typer gave ─────────────────────────────────────

const LAW_HEAD: &str = r#"
namespace s35e.law
  import anthill.prelude.{Int64, Bool, PartialEq, Effect, EuclideanDomain, Additive}
  import anthill.prelude.PartialEq.{eq, neq}
  import anthill.prelude.Additive.{zero}
  import anthill.prelude.Multiplicative.{mul}
  import anthill.prelude.Divisible.{div}
  sort Boom
    entity Bang
    provides Effect[T = Boom]
  end
"#;

/// `body` in `s35e.law`, after its imports and `Boom`.
fn law_program(body: &str) -> String {
    format!("{LAW_HEAD}{body}\nend\n")
}

const MUL_DIV: &str =
    "  rule mul_div: div[A](mul(?a, ?b: A), ?b) = ?a :- EuclideanDomain[T = A], Additive[T = A], neq(?b, zero)\n";
const RISKY: &str = "  operation risky(a: Int64, b: Int64) -> Int64 effects { Boom :- neq((a * b) / b, a) } = a\n";

/// A LAW A PROOF USES IS INSTANTIATED AT THE TYPE THE TYPER GAVE WHAT ITS TYPED VARIABLE MATCHES
/// (kernel-language §5.3). `risky`'s guard is refuted by `mul_div`, `(a * b) / b = a` where `b`
/// is not zero. At `risky(x, 2)` the law's `A` is `Int64`, the type of the argument `2`; at
/// `risky(x, y)` it is `Int64` too, the type of the parameter `y` (MEASURED before S3.5e: read off
/// the value, the name `y` was an `Expr`, and the law was dropped). Under the branch `if neq(y, 0)`
/// the law's guard `neq(?b, zero)` is `neq(y, 0)` at `Int64`, which the branch assumes, and its
/// typed column `?b: A` holds of `y`, an `Int64` for every value it stands for: `atParam` owes
/// nothing. Without the branch it owes `Boom` (`bare`), as it does where the branch knows another
/// fact (`otherFact`) and where the divisor is `0` (`atZero`).
/// FAILS with the guard met as written alone (GC, `gamma_candidates_at_values`), and with a type
/// test that holds by its parameter's type left undecided (TD, `domain_holds_by_the_operands_type`):
/// `atParam` owes `Boom` (MEASURED 2026-12-09). The controls owe it either way, by design. Passes
/// with the argument's type not carried onto the goal (AS): `risky`'s own parameter types give the
/// goal's places `Int64` (CD); the generic callee below is AS's row.
#[test]
fn a_law_a_proof_uses_is_at_the_typers_types() {
    let callers = "  operation atLiteral(x: Int64) -> Int64 = risky(x, 2)\n  \
                   operation atParam(x: Int64, y: Int64) -> Int64 = if neq(y, 0) then risky(x, y) else 0\n  \
                   operation bare(x: Int64, y: Int64) -> Int64 = risky(x, y)\n  \
                   operation otherFact(x: Int64, y: Int64) -> Int64 = if neq(y, 1) then risky(x, y) else 0\n  \
                   operation atZero(x: Int64, y: Int64) -> Int64 = if neq(y, 0) then risky(x, 0) else 0\n";
    let errs = load_errors_of(&law_program(&format!("{MUL_DIV}{RISKY}{callers}")));
    assert_eq!(owing_boom(&errs, "s35e.law"), ["atZero", "bare", "otherFact"], "{errs:?}");
    assert_eq!(errs.len(), 3, "{errs:?}");
}

/// A LAW'S GUARD THAT CITES A TYPED RELATION PASSES IT THE LAW'S TYPE (LP): `nz[A](?b: A)`'s column
/// is filled at the domain the law's own column was instantiated at — the dictionary a citation of
/// the law would pass it, here the proof's. At `risky(x, 2)` and under `if neq(y, 0)` at
/// `risky(x, y)`, `nz` holds and the law is used. Before S3.5e the fill read `Int64` off the value;
/// with that read gone and nothing passed, it faulted ("… of a typed column is open …"), and both
/// owed `Boom` (MEASURED 2026-12-09, 8j8ng's `a_laws_goal_is_passed_the_laws_instances`).
/// FAILS with the law's own `SortDomain` read passed nothing (LP, `law_type_instantiation`'s domain
/// reads): `atLiteral` and `atParam` owe `Boom`. FAILS with GC, and with TD: `atParam` owes it
/// (MEASURED 2026-12-09). `bare` owes it either way, by design.
#[test]
fn a_laws_guard_passes_its_typed_relation_the_laws_type() {
    let body = "  rule nz[A](?b: A) :- PartialEq[T = A], Additive[T = A], neq(?b, zero)\n  \
                rule mul_div: div[A](mul(?a, ?b: A), ?b) = ?a :- EuclideanDomain[T = A], Additive[T = A], \
                PartialEq[T = A], nz(?b)\n";
    let callers = "  operation atLiteral(x: Int64) -> Int64 = risky(x, 2)\n  \
                   operation atParam(x: Int64, y: Int64) -> Int64 = if neq(y, 0) then risky(x, y) else 0\n  \
                   operation bare(x: Int64, y: Int64) -> Int64 = risky(x, y)\n";
    let errs = load_errors_of(&law_program(&format!("{body}{RISKY}{callers}")));
    assert_eq!(owing_boom(&errs, "s35e.law"), ["bare"], "{errs:?}");
    assert_eq!(errs.len(), 1, "{errs:?}");
}

/// A LITERAL THE CONTRACT WRITES IS AT THE TYPE THE SIGNATURE TYPED IT AT (OT, CD): in `neq((a * 2) /
/// 2, a)` the `2` is an `Int64`, and the law is used at `byTwo(x)`; at `byZero(x)`, over `(a * 0) /
/// 0`, its guard `neq(0, zero)` fails, and `Boom` is owed. Before S3.5e the type was read off the
/// literal. The signature types the contract's comparison on a copy, and the stored conjunct keeps
/// the copy's fixed types (`type_conjunct_comparisons`).
/// FAILS with the copy's types not kept on the conjunct (OT, `carry_determined_types` in
/// `type_conjunct_comparisons`), and with the goal not taking the conjunct's types (CD, the same in
/// `clause_goal`): `byTwo` owes `Boom` (MEASURED 2026-12-09). `byZero` owes it either way, by design.
#[test]
fn a_literal_the_contract_writes_is_at_its_typed_type() {
    let body = "  operation twice(a: Int64) -> Int64 effects { Boom :- neq((a * 2) / 2, a) } = a\n  \
                operation nought(a: Int64) -> Int64 effects { Boom :- neq((a * 0) / 0, a) } = a\n  \
                operation byTwo(x: Int64) -> Int64 = twice(x)\n  \
                operation byZero(x: Int64) -> Int64 = nought(x)\n";
    let errs = load_errors_of(&law_program(&format!("{MUL_DIV}{body}")));
    assert_eq!(owing_boom(&errs, "s35e.law"), ["byZero"], "{errs:?}");
    assert_eq!(errs.len(), 1, "{errs:?}");
}

/// A GENERIC CALLEE'S LAW IS AT THE CALLER'S TYPES (AS). `riskyG[T](a: T, b: T)`'s contract
/// `neq((a * b) / b, a)` is typed at `T`, which says nothing of a call. At `riskyG(x, 2)`, and under
/// `if neq(y, 0)` at `riskyG(x, y)`, each argument's place in the proof's goal takes the type the
/// call gave the argument, `Int64`, and `mul_div` is used there. `bareG` owes `Boom`.
/// FAILS with the argument's type not carried onto the goal (AS, `carry_argument_stamps`):
/// `atLiteralG` and `atParamG` owe `Boom`. `bareG` owes it either way, by design.
#[test]
fn a_generic_callees_law_is_at_the_callers_types() {
    let body = "  operation riskyG[T](a: T, b: T) -> T requires EuclideanDomain[T = T], PartialEq[T = T] \
                effects { Boom :- neq((a * b) / b, a) } = a\n  \
                operation atLiteralG(x: Int64) -> Int64 = riskyG(x, 2)\n  \
                operation atParamG(x: Int64, y: Int64) -> Int64 = if neq(y, 0) then riskyG(x, y) else 0\n  \
                operation bareG(x: Int64, y: Int64) -> Int64 = riskyG(x, y)\n";
    let errs = load_errors_of(&law_program(&format!("{MUL_DIV}{body}")));
    assert_eq!(owing_boom(&errs, "s35e.law"), ["bareG"], "{errs:?}");
    assert_eq!(errs.len(), 1, "{errs:?}");
}
