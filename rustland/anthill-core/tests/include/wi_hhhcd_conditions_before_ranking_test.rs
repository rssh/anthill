//! WI-20261204-HHHCD (proposal 078 S0) — A PROVISION IS A CANDIDATE WHERE ITS CONDITIONS
//! HOLD. A dispatch asks the conditions of the provisions whose heads match — their `:-`
//! goals and their providers' own `requires` — before it ranks them, by specificity tier,
//! the most specific first (078 §2; 058 §3.6 and §3.8). A condition HOLDS, is NOT AVAILABLE
//! (no provider answers it: the provision is no candidate), or is UNDECIDED (a tie, a
//! cycle, two requirements of the enclosing scope told apart by their names alone): an
//! undecided condition is the call's error, never a dropped candidate and never a held one.
//!
//! BEFORE (MEASURED at 991ffdd42, the `anthill` CLI, these fixtures): the resolver ranked
//! the provisions whose heads matched, committed to one, and asked only ITS conditions
//! (WI-869). Every row below that drives two head-matching provisions was refused as
//! "ambiguous dispatch of `…Desc.describe`: 2 instances provide `…Desc` (…ViaRed,
//! …ViaBlue)", whatever their conditions said; and the specific provision whose condition
//! has no provider was chosen over the generic one and refused, "unresolved:
//! `Red[T = Int64]`".
//!
//! FAILS WHEN THE CHANGE IS BACKED OUT (conditions asked after the ranking again):
//! [`the_provision_whose_condition_holds_answers`], [`neither_condition_holding_names_both`],
//! [`a_tied_condition_is_the_error_and_not_the_next_provision`],
//! [`a_cycle_among_one_tier_is_the_error_and_not_the_next_provision`],
//! [`a_scope_tie_inside_a_condition_is_undecided`] (each refused as the outer tie, or naming
//! neither condition) and [`a_specific_provision_whose_condition_is_not_available_hands_the_call_on`]
//! (refused, `Red` unresolved). MEASURED at 991ffdd42: those six fail, as does
//! `wi_9bkz4_sealed_bodies_test::a_provision_that_makes_a_sealed_condition_hold_is_refused`.
//!
//! FAILS WHEN AN UNDECIDED CONDITION IS READ AS NOT AVAILABLE (a fall-through on a tie):
//! [`an_undecided_specific_condition_is_the_error`] — the generic provision answers 1. It
//! passes at 991ffdd42, where the specific provision was chosen and its tie refused the call.
//!
//! FAILS WHEN THE CONDITIONS ARE ASKED OF EVERY HEAD-MATCHING PROVISION rather than by tier
//! (both pass at 991ffdd42, which asked only the chosen provision's):
//! [`an_undecided_condition_of_a_dominated_provision_does_not_refuse`], and
//! `wi_9wvt7_review5_test::a_refinements_condition_takes_the_refinements_provision` (a cycle
//! through `AnimalDesc` reported at `Desc[T = Dog]`).
//!
//! FAILS WHEN A TIE OF THE SCOPE (`scope_requirement_tie`) IS READ AS NOT AVAILABLE again:
//! [`a_scope_tie_inside_a_condition_is_undecided`] — `BoxT` answers in silence.
//!
//! FAILS WHEN EVERY FAILED CONDITION IS READ AS NOT AVAILABLE: the tie, cycle, scope-tie and
//! undecided-specific rows, and `wi_ck7pp_interface_call_test::result_only_call_in_a_const_
//! value_is_refused` (`HashSet` answers `Set.empty()` where `SortedSet` cannot be asked).
//!
//! FAILS WITH WI-857's LOCALITY ASKED OVER HEAD-MATCHING PROVISIONS, before their conditions:
//! [`a_providers_own_provision_whose_condition_is_not_available_hands_its_slot_on`] and
//! [`a_more_specific_rival_whose_condition_is_not_available_does_not_block_the_own_provision`].
//!
//! Each back-out above MEASURED (2026-12-05) by making it alone and running this file with
//! the rows named.
//!
//! PASSES EITHER WAY, BY DESIGN: [`one_provision_whose_condition_is_unmet_names_it`] (the
//! refusal a single provision always made), [`a_cycle_with_no_independent_answer_is_refused`]
//! (a cycle stays the error), and the control halves of each row.

use crate::common::{assert_refused_naming, load_errors_of, run_int64};

/// The vocabulary every fixture shares: a spec `Desc` asked at a `Box`, and two specs a
/// provision of it may be conditioned on.
const BASE: &str = "
  import anthill.prelude.{Int64}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Red
    sort T = ?
    operation red(x: T) -> Int64
  end
  sort Blue
    sort T = ?
    operation blue(x: T) -> Int64
  end
  sort Box
    sort V = ?
    entity box(v: V)
  end
  operation go() -> Int64 = Desc.describe(box(v: 1))
";

const VIA_RED: &str = "
  sort ViaRed
    sort E = ?
    provides Desc[T = Box[V = E]] :- Red[T = E]
    operation describe(x: Box[V = E]) -> Int64 = 10
  end
";

const VIA_BLUE: &str = "
  sort ViaBlue
    sort E = ?
    provides Desc[T = Box[V = E]] :- Blue[T = E]
    operation describe(x: Box[V = E]) -> Int64 = 20
  end
";

const INT_RED: &str = "
  sort IntRed
    provides Red[T = Int64]
    operation red(x: Int64) -> Int64 = 1
  end
";

const INT_BLUE: &str = "
  sort IntBlue
    provides Blue[T = Int64]
    operation blue(x: Int64) -> Int64 = 3
  end
";

/// Two providers of `Red[T = Int64]` and nothing that chooses between them.
const RED_TIE: &str = "
  sort RedA
    provides Red[T = Int64]
    operation red(x: Int64) -> Int64 = 1
  end
  sort RedB
    provides Red[T = Int64]
    operation red(x: Int64) -> Int64 = 2
  end
";

fn program(ns: &str, parts: &[&str]) -> String {
    format!("namespace {ns}\n{BASE}{}\nend\n", parts.concat())
}

fn go(ns: &str) -> String {
    format!("{ns}.go")
}

// ── A. a candidate is a provision whose conditions hold ─────────────────────────────────

/// 078 §2's own probe. `ViaRed` and `ViaBlue` provide `Desc` at one head, each under its own
/// condition, and `Int64` provides `Red` only: `ViaBlue` is no candidate, and `ViaRed` answers.
/// Each alone is the control: `ViaRed` answers 10, and `ViaBlue` is refused naming
/// `Blue[T = Int64]`.
#[test]
fn the_provision_whose_condition_holds_answers() {
    let ns = "hhhcd.holds";
    assert_eq!(run_int64(&program(ns, &[VIA_RED, VIA_BLUE, INT_RED]), &go(ns)), Ok(10));
    let ns = "hhhcd.holds.blue";
    assert_eq!(run_int64(&program(ns, &[VIA_RED, VIA_BLUE, INT_BLUE]), &go(ns)), Ok(20));
    let ns = "hhhcd.holds.red.alone";
    assert_eq!(run_int64(&program(ns, &[VIA_RED, INT_RED]), &go(ns)), Ok(10));
}

/// The refusal a single provision always made: its unmet condition, named.
#[test]
fn one_provision_whose_condition_is_unmet_names_it() {
    let ns = "hhhcd.one.unmet";
    assert_refused_naming(
        &load_errors_of(&program(ns, &[VIA_BLUE, INT_RED])),
        &[&format!("{ns}.Blue[T = anthill.prelude.Int64]")],
        "`ViaBlue` alone, `Blue` not provided",
    );
}

/// With neither condition met there is no candidate, and the refusal names each head-matching
/// provision with its unmet condition — not "ambiguous", and not the first one's alone.
#[test]
fn neither_condition_holding_names_both() {
    let ns = "hhhcd.neither";
    let errs = load_errors_of(&program(ns, &[VIA_RED, VIA_BLUE]));
    assert_refused_naming(
        &errs,
        &[
            &format!("`{ns}.ViaRed`"),
            &format!("{ns}.Red[T = anthill.prelude.Int64]"),
            &format!("`{ns}.ViaBlue`"),
            &format!("{ns}.Blue[T = anthill.prelude.Int64]"),
        ],
        "neither `Red` nor `Blue` at `Int64`",
    );
    assert!(
        !errs.join(" ").contains("ambiguous"),
        "no candidate is left to be ambiguous among: {errs:?}"
    );
}

// ── B. an undecided condition is the error ───────────────────────────────────────────────

/// `ViaRed`'s condition ties between `RedA` and `RedB`; `ViaBlue`'s holds. The tie is the
/// call's error, reported as the tie beneath it always was (the providers of `Red`, and the
/// sub-goal it is in) — `ViaBlue` does not answer in silence, and the call is not the tie
/// between `ViaRed` and `ViaBlue` either. Control: the tie broken (one `Red`), `ViaRed` and
/// `ViaBlue` both hold and the call is the ordinary ambiguity between them.
#[test]
fn a_tied_condition_is_the_error_and_not_the_next_provision() {
    let ns = "hhhcd.tie";
    let errs = load_errors_of(&program(ns, &[VIA_RED, VIA_BLUE, RED_TIE, INT_BLUE]));
    assert_refused_naming(
        &errs,
        &[
            &format!("instances provide `{ns}.Red` ({ns}.RedA, {ns}.RedB)"),
            "SUB-GOAL",
        ],
        "`Red[T = Int64]` tied under `ViaRed`, `Blue` held under `ViaBlue`",
    );
    let ns = "hhhcd.tie.control";
    assert_refused_naming(
        &load_errors_of(&program(ns, &[VIA_RED, VIA_BLUE, INT_RED, INT_BLUE])),
        &["ambiguous dispatch", &format!("{ns}.ViaRed"), &format!("{ns}.ViaBlue")],
        "both conditions hold: the two provisions tie",
    );
}

/// `ViaSelf`'s condition is its own goal again, beside `ViaBlue`, which holds, at the same
/// head: a cycle among one tier, refused as the cycle — not dropped for `ViaBlue` to answer.
#[test]
fn a_cycle_among_one_tier_is_the_error_and_not_the_next_provision() {
    let ns = "hhhcd.cycle";
    let via_self = "
  sort ViaSelf
    sort E = ?
    provides Desc[T = Box[V = E]] :- Desc[T = Box[V = E]]
    operation describe(x: Box[V = E]) -> Int64 = 30
  end
";
    assert_refused_naming(
        &load_errors_of(&program(ns, &[via_self, VIA_BLUE, INT_BLUE])),
        &[
            "construction is cyclic",
            &format!("{ns}.Desc[T = {ns}.Box[V = anthill.prelude.Int64]] -> {ns}.Desc"),
        ],
        "`ViaSelf`'s condition re-enters its goal, `ViaBlue` holds",
    );
}

/// A cycle with no independent answer stays the error, as `Cyclic` always was: `AnimalDesc`
/// conditioned on `Desc[T = Dog]` where `Dog` provides no `Desc` of its own (with it, the
/// cycle is never asked — `wi_9wvt7_review5_test::a_refinements_condition_takes_the_
/// refinements_provision`).
#[test]
fn a_cycle_with_no_independent_answer_is_refused() {
    let src = "
namespace hhhcd.animal
  import anthill.prelude.{Int64}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Animal
  end
  -- A provider of `Animal`: a `requires` searches for one (077 S3b.6b++, one search).
  sort AnimalProvider
    provides Animal
  end
  sort AnimalDesc
    provides Desc[T = Animal] :- Desc[T = Dog]
    operation describe(x: Animal) -> Int64 = 1
  end
  sort Dog
    requires Animal
    entity dog
  end
  sort Reader
    sort HT = ?
    operation probe(x: HT) -> Int64 requires Desc[T = HT] = Desc.describe(x)
  end
  operation viaDog() -> Int64 = Reader.probe(dog)
end
";
    assert_refused_naming(
        &load_errors_of(src),
        &["construction is cyclic", "hhhcd.animal.Desc[T = hhhcd.animal.Dog]"],
        "`AnimalDesc` without `Dog`'s own provision",
    );
}

/// TWO REQUIREMENTS OF THE ENCLOSING SCOPE ANSWER A CONDITION, told apart by their names
/// alone (WI-20261013-50ZMN): undecided, so the call is refused naming them — `BoxT`, whose
/// condition the scope supplies once, does not answer in its place. Control: one `Mon`
/// requirement, and `BoxM` and `BoxT` both hold and tie.
#[test]
fn a_scope_tie_inside_a_condition_is_undecided() {
    let fixture = |ns: &str, mons: &str| {
        format!(
            "
namespace {ns}
  import anthill.prelude.{{Int64}}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Mon
    sort T = ?
    operation combine(a: T, b: T) -> T
  end
  sort Tag
    sort T = ?
    operation tag(x: T) -> Int64
  end
  sort Box2
    sort B = ?
    entity box2(inner: B)
  end
  sort BoxM
    sort E = ?
    provides Desc[T = Box2[B = E]] :- Mon[T = E]
    operation describe(x: Box2[B = E]) -> Int64 = 10
  end
  sort BoxT
    sort E = ?
    provides Desc[T = Box2[B = E]] :- Tag[T = E]
    operation describe(x: Box2[B = E]) -> Int64 = 20
  end
  sort Semi
    sort T = ?
{mons}    requires Tag[T]
    operation both(a: T) -> Int64 = Desc.describe(Box2.box2(inner: a))
  end
end
"
        )
    };
    let ns = "hhhcd.scope.tie";
    let errs = load_errors_of(&fixture(ns, "    requires Plus: Mon[T]\n    requires Times: Mon[T]\n"));
    assert_refused_naming(
        &errs,
        &[
            "the enclosing declaration states two requirements that answer",
            "`Plus` and `Times`",
        ],
        "`BoxM`'s `Mon[T]` under two named requirements, `BoxT`'s `Tag[T]` held",
    );
    let ns = "hhhcd.scope.one";
    assert_refused_naming(
        &load_errors_of(&fixture(ns, "    requires Plus: Mon[T]\n")),
        &["ambiguous dispatch", &format!("{ns}.BoxM"), &format!("{ns}.BoxT")],
        "one `Mon` requirement: both conditions hold, and the two tie",
    );
}

/// A PROVISION IS JUDGED BY ALL ITS CONDITIONS, in whatever order they are written: `ViaRedGreen
/// :- Red[T = E], Green[T = E]`, with `Red` tied and no `Green`, is not available — `Green` is
/// answered by nothing — and `ViaBlue` answers (20), written `:- Red, Green` or `:- Green, Red`.
///
/// FAILS with the provision judged by its first failed condition: written `:- Red, Green`
/// the tie refuses the call, written `:- Green, Red` it is taken out (found by /code-review).
#[test]
fn a_condition_not_available_decides_whatever_its_place() {
    for (tag, conditions) in [("rg", "Red[T = E], Green[T = E]"), ("gr", "Green[T = E], Red[T = E]")] {
        let ns = format!("hhhcd.order.{tag}");
        let via = format!(
            "
  sort Green
    sort T = ?
    operation green(x: T) -> Int64
  end
  sort ViaRedGreen
    sort E = ?
    provides Desc[T = Box[V = E]] :- {conditions}
    operation describe(x: Box[V = E]) -> Int64 = 10
  end
"
        );
        assert_eq!(
            run_int64(&program(&ns, &[&via, VIA_BLUE, RED_TIE, INT_BLUE]), &go(&ns)),
            Ok(20),
            "`:- {conditions}`"
        );
    }
}

// ── C. by specificity tier ───────────────────────────────────────────────────────────────

const GENERIC: &str = "
  sort Generic
    sort E = ?
    provides Desc[T = Box[V = E]]
    operation describe(x: Box[V = E]) -> Int64 = 1
  end
";

const SPECIFIC_ON_RED: &str = "
  sort Specific
    provides Desc[T = Box[V = Int64]] :- Red[T = Int64]
    operation describe(x: Box[V = Int64]) -> Int64 = 2
  end
";

/// A MORE SPECIFIC PROVISION WHOSE CONDITION IS NOT AVAILABLE HANDS THE CALL TO A LESS
/// SPECIFIC ONE (078 §2, "What it changes"): `Specific` at `Box[V = Int64]` under `Red`,
/// which nothing provides, and the unconditioned `Generic` answers. Control: with `Red`
/// provided, `Specific` holds and answers, as specificity has it.
#[test]
fn a_specific_provision_whose_condition_is_not_available_hands_the_call_on() {
    let ns = "hhhcd.fall";
    assert_eq!(run_int64(&program(ns, &[GENERIC, SPECIFIC_ON_RED]), &go(ns)), Ok(1));
    let ns = "hhhcd.fall.control";
    assert_eq!(run_int64(&program(ns, &[GENERIC, SPECIFIC_ON_RED, INT_RED]), &go(ns)), Ok(2));
}

/// …and only then: an UNDECIDED condition at the more specific provision is the error, never
/// a fall-through to the generic one.
#[test]
fn an_undecided_specific_condition_is_the_error() {
    let ns = "hhhcd.fall.undecided";
    let src = program(ns, &[GENERIC, SPECIFIC_ON_RED, RED_TIE]);
    assert_refused_naming(
        &load_errors_of(&src),
        &[&format!("{ns}.RedA"), &format!("{ns}.RedB")],
        "`Specific`'s `Red[T = Int64]` tied",
    );
}

/// The tier's other half: a provision a more specific CANDIDATE dominates is never asked, so
/// its undecided condition does not refuse the call. `Specific` holds; `ViaRed`'s `Red` ties,
/// and `Specific` answers.
#[test]
fn an_undecided_condition_of_a_dominated_provision_does_not_refuse() {
    let ns = "hhhcd.dominated";
    let specific_on_blue = "
  sort Specific
    provides Desc[T = Box[V = Int64]] :- Blue[T = Int64]
    operation describe(x: Box[V = Int64]) -> Int64 = 2
  end
";
    assert_eq!(
        run_int64(&program(ns, &[VIA_RED, specific_on_blue, RED_TIE, INT_BLUE]), &go(ns)),
        Ok(2)
    );
}

// ── D. a provider's own provision, by its conditions (WI-857's locality) ─────────────────

/// `TOrd`'s contract asks `POrd` at the provider's own type, and a body of `TOrd` reads it.
fn tord(ns: &str, providers: &str) -> String {
    format!(
        "
namespace {ns}
  import anthill.prelude.{{Int64}}
  sort POrd
    sort T = ?
    operation p(x: T) -> Int64
  end
  sort TOrd
    sort T = ?
    requires POrd[T = T]
    operation viaP(x: T) -> Int64 = POrd.p(x)
  end
  sort Red
    sort T = ?
    operation red(x: T) -> Int64
  end
  sort Box
    sort V = ?
    entity box(v: V)
  end
{providers}
  operation go() -> Int64 = TOrd.viaP(box(v: 1))
end
"
    )
}

/// INSIDE A PROVIDER'S DICTIONARY ITS OWN PROVISION IS A CANDIDATE BY ITS CONDITIONS, as any
/// other is. `W` provides `TOrd` at `Box[V = Int64]`, and `POrd` there only under `Red`, which
/// nothing provides; `OtherP` provides `POrd` there outright. The contract's `POrd` is
/// `OtherP`'s (2). Control: with `Red` provided, `W`'s own answers (1) — locality, not a tie
/// with `OtherP`.
///
/// FAILS with the locality filter asked over head-matching provisions, before their
/// conditions: `W`'s own row alone is kept, and refused on `Red`.
#[test]
fn a_providers_own_provision_whose_condition_is_not_available_hands_its_slot_on() {
    let providers = "
  sort W
    provides TOrd[T = Box[V = Int64]]
    provides POrd[T = Box[V = Int64]] :- Red[T = Int64]
    operation p(x: Box[V = Int64]) -> Int64 = 1
  end
  sort OtherP
    provides POrd[T = Box[V = Int64]]
    operation p(x: Box[V = Int64]) -> Int64 = 2
  end
";
    let ns = "hhhcd.local.unmet";
    assert_eq!(run_int64(&tord(ns, providers), &go(ns)), Ok(2));
    let ns = "hhhcd.local.held";
    let with_red = format!(
        "{providers}  sort IntRed\n    provides Red[T = Int64]\n    operation red(x: Int64) -> Int64 = 0\n  end\n"
    );
    assert_eq!(run_int64(&tord(ns, &with_red), &go(ns)), Ok(1));
}

/// …AND A MORE SPECIFIC RIVAL WHOSE CONDITION IS NOT AVAILABLE BEATS NOTHING. `W` provides
/// `POrd` at every `Box[V = E]`, as `Q` does; `R` at `Box[V = Int64]` only under `Red`, which
/// nothing provides. Inside `W`'s dictionary at `Box[V = Int64]`, `W`'s own answers (1).
///
/// FAILS with the locality filter asked before the conditions: `R`, more specific than `W`'s
/// own row, kept locality from choosing it, and with `R` taken out `W` and `Q` tied.
#[test]
fn a_more_specific_rival_whose_condition_is_not_available_does_not_block_the_own_provision() {
    let providers = "
  sort W
    sort E = ?
    provides TOrd[T = Box[V = E]]
    provides POrd[T = Box[V = E]]
    operation p(x: Box[V = E]) -> Int64 = 1
  end
  sort Q
    sort E = ?
    provides POrd[T = Box[V = E]]
    operation p(x: Box[V = E]) -> Int64 = 4
  end
  sort R
    provides POrd[T = Box[V = Int64]] :- Red[T = Int64]
    operation p(x: Box[V = Int64]) -> Int64 = 3
  end
";
    let ns = "hhhcd.local.rival";
    assert_eq!(run_int64(&tord(ns, providers), &go(ns)), Ok(1));
}
