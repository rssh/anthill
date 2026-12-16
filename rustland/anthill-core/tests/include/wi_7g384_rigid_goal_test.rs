//! WI-20261215-7G384 — A SPEC-OPERATION CALL WHOSE GOAL HOLDS A RIGID NO PROVISION ANSWERS IS
//! REFUSED AT LOAD.
//!
//! A call of a spec's operation is decided where it is typed, by the provision answering at the
//! call's types, or refused there (proposal 073 §1; kernel-language §8.7, *Which one a call
//! gets*). The refusal asked that every binding of the goal be GROUND, so a goal holding a RIGID
//! — one type the call cannot choose — was read as one that leaves a slot open, and passed on to
//! a run time that has nothing to choose with: the call loaded and died "operation has no body".
//! A projection (`b.W`, a slot the signature leaves unwritten) counted as ground and was refused;
//! a rigid of the two other kinds was not:
//!
//!  1. A TYPE PARAMETER OF THE CALLER's (part 1): `g[X](b: Car[V = Int64, W = X]) =
//!     Holder.peek(b)` beside `provides Holder[C = Car[V = Int64, W = Int64]]` alone. A `requires`
//!     of the caller's is the only thing that could answer it, and the refusal names the one to
//!     declare, as the same requirement reaching the call through a callee's clause already did
//!     (`caller_unknown_at_spec_call`, typing/dict.rs).
//!  2. AN EXISTENTIAL RESULT OPENED AT THE CALL (part 2): `mk() -> Car` is a `Car` whose `V` and
//!     `W` the operation picks (§8.1), so `Holder.peek(mk())` is at a `Car` the call cannot
//!     choose, and a provision at `Car[V = Int64, W = V]` does not answer it — whatever value
//!     `mk` returns (decided with the user 2026-12-16; the ticket asked for the run time to read
//!     the value, which no typed call does since 073 §1). Through a callee's `requires` too
//!     (`h(mk())`), where the slot stayed empty and the callee died "requirement param not bound
//!     in caller frame" (`dep_fixed_whole`, typing/dict.rs).
//!
//! The rule at both sites: a rigid is DETERMINED (`type_is_determined`), as a projection is. At
//! the spec call it is asked of a rigid INSIDE a binding (`Car[V = Int64, W = X]`); a binding that
//! IS one (`Spec2[B = P]`) is the abstract parameter `check_apply_call` reads further on, whose
//! accounts are sharper — asked of it here too, the census moved three rows of
//! `wi_89j6k`/`wi_snjpr`/`wi_ycpaj` from "`A` as `requires Spec2[B = P]` leaves it" to the
//! generic "declare `requires …`", and nothing else in `anthill-core`.
//!
//! BACKED OUT, MEASURED (each alone):
//!  * the nested rigid read as open at the spec call (`type_is_ground` alone) — the caller's-`X`
//!    row and both opened-result rows fail, loading clean;
//!  * the caller's-unknown account (`caller_unknown_at_spec_call` answering `None`) — the `X` row
//!    and the unwritten-slot row fail on their message (the provision's account instead);
//!  * `dep_fixed_whole` at `type_is_ground` — both opened-result rows fail on the requirement
//!    route, which loads;
//!  * the carrier's account on that route — the same two rows fail on its message ("no impl
//!    provides `Holder`", false of a `Car` that provides it).
//!
//! The twins — the `requires` each refusal names, a result writing the slot the provision fixes, a
//! provision at `Self` — pass either way by design.

use crate::common::{assert_refused_naming, load_errors_of, run_int64};

/// `Holder { peek(c: C) }`, `Car[V, W]` providing it at `BINDING` with the member `MEMBER`, and
/// `REST` beside them.
fn car_program(binding: &str, member: &str, rest: &str) -> String {
    format!(
        r#"
namespace wi7g384.holder
  import anthill.prelude.{{Int64, String}}
  sort Holder
    sort C = ?
    operation peek(c: C) -> Int64
  end
  sort Car
    sort V = ?
    sort W = ?
    entity car(v: V, w: W)
    provides Holder[C = {binding}]
    {member}
  end
  {rest}
end
"#
    )
}

/// The ticket's provision: `Car` provides `Holder` at `Car[V = Int64, W = Int64]` alone.
fn at_ints(rest: &str) -> String {
    car_program(
        "Car[V = Int64, W = Int64]",
        "operation peek(c: Car[V = Int64, W = Int64]) -> Int64 = match c case car(v, w) -> v + w",
        rest,
    )
}

const ENTRY: &str = "wi7g384.holder";

// ── part 1: a type parameter of the caller's ────────────────────────────────────────────────

/// THE TICKET'S PROGRAM: `X` is the caller's, so the goal `Holder[C = Car[V = Int64, W = X]]` is
/// one type at each call of `g`, and no row answers it; the refusal names the `requires` that
/// would. FAILS backed out: it loaded, and `g(car(v: 3, w: 4))` died "operation has no body:
/// Holder.peek" — at a covered `X` too, the call in `g`'s body having been passed on unselected.
#[test]
fn a_call_at_a_type_parameter_of_the_caller_is_refused_naming_the_requires() {
    assert_refused_naming(
        &load_errors_of(&at_ints(
            "operation g[X](b: Car[V = Int64, W = X]) -> Int64 = Holder.peek(b)\n  \
             operation go() -> Int64 = g(car(v: 3, w: 4))",
        )),
        &[
            "holds `X`, a type parameter of the CALLING operation `wi7g384.holder.g`",
            "Declare `requires wi7g384.holder.Holder[C = wi7g384.holder.Car[V = anthill.prelude.Int64, W = X]]` on `wi7g384.holder.g`",
        ],
        "a caller's type parameter",
    );
}

/// … AND THE `requires` IT NAMES: the call loads and answers 7 at a covered caller, and the
/// caller at a `W` no row answers is refused at its own call (WI-20260929-05ZQE's requirement
/// route). Passes either way by design.
#[test]
fn under_the_requires_it_names_the_call_runs_and_an_uncovered_caller_is_refused() {
    let g = "operation g[X](b: Car[V = Int64, W = X]) -> Int64 \
             requires Holder[C = Car[V = Int64, W = X]] = Holder.peek(b)";
    assert_eq!(
        run_int64(&at_ints(&format!("{g}\n  operation go() -> Int64 = g(car(v: 3, w: 4))")), &format!("{ENTRY}.go")),
        Ok(7)
    );
    assert_refused_naming(
        &load_errors_of(&at_ints(&format!("{g}\n  operation go() -> Int64 = g(car(v: 3, w: \"s\"))"))),
        &["cannot be supplied for call to `wi7g384.holder.g`"],
        "an uncovered caller",
    );
}

/// A SLOT THE CALLER'S SIGNATURE LEAVES UNWRITTEN (`b: Car[V = Int64]`, whose `W` is `b.W`) is
/// the caller's unknown as its type parameter is, and the refusal names the `requires` over its
/// path. Refused either way — a projection counted as ground — but backed out the refusal named
/// no `requires` ("`Car` needs a row at this instantiation"), and this row fails. The `requires`
/// it names answers 7 (passes either way).
#[test]
fn a_call_at_a_slot_the_callers_signature_leaves_unwritten_names_the_requires_over_its_path() {
    assert_refused_naming(
        &load_errors_of(&at_ints("operation g(b: Car[V = Int64]) -> Int64 = Holder.peek(b)")),
        &[
            "holds `b.W`, a slot the signature of the CALLING operation `wi7g384.holder.g` leaves unwritten",
            "Declare `requires wi7g384.holder.Holder[C = wi7g384.holder.Car[V = anthill.prelude.Int64, W = b.W]]`",
        ],
        "an unwritten slot",
    );
    assert_eq!(
        run_int64(
            &at_ints(
                "operation g(b: Car[V = Int64]) -> Int64 \
                 requires Holder[C = Car[V = Int64, W = b.W]] = Holder.peek(b)\n  \
                 operation go() -> Int64 = g(car(v: 3, w: 4))"
            ),
            &format!("{ENTRY}.go")
        ),
        Ok(7)
    );
}

// ── part 2: an existential result opened at the call ────────────────────────────────────────

/// `mk() -> MK_TYPE` returns `car(v: 3, w: "s")`; `viaSpec` calls the spec at it, `viaReq` passes
/// it to `h`, which requires `Holder` at its argument.
fn opened_program(binding: &str, member: &str, mk_type: &str, route: Route) -> String {
    let call = match route {
        Route::Spec => "operation go() -> Int64 = Holder.peek(mk())".to_string(),
        Route::Requirement => "operation h[X](g: X) -> Int64 requires Holder[C = X] = Holder.peek(g)\n  \
             operation go() -> Int64 = h(mk())"
            .to_string(),
    };
    car_program(
        binding,
        member,
        &format!("operation mk() -> {mk_type} = car(v: 3, w: \"s\")\n  {call}"),
    )
}

#[derive(Clone, Copy, Debug)]
enum Route {
    Spec,
    Requirement,
}

const ROUTES: [Route; 2] = [Route::Spec, Route::Requirement];

/// A BARE `Car` RESULT is a `Car` whose `V` and `W` `mk` picks (§8.1), and a provision at `Car[V =
/// Int64, W = V]` — every `Car` whose `V` is `Int64` — or at the diagonal `Car[V = V, W = V]` does
/// not answer a call at it, by either route, though the value `mk` returns is a `Car[V = Int64, W
/// = String]`. FAILS backed out, every row: the spec route loaded and died "operation has no
/// body: Holder.peek", the requirement route "requirement param `__req_holder` not bound in
/// caller frame" (MEASURED).
#[test]
fn a_call_at_an_opened_result_no_provision_answers_is_refused_by_both_routes() {
    for (binding, member) in [
        ("Car[V = Int64, W = V]", "operation peek(c: Car[V = Int64, W = V]) -> Int64 = 5"),
        ("Car[V = V, W = V]", "operation peek(c: Car[V = V, W = V]) -> Int64 = 5"),
    ] {
        for route in ROUTES {
            assert_refused_naming(
                &load_errors_of(&opened_program(binding, member, "Car", route)),
                &[
                    "`wi7g384.holder.Car` does provide `wi7g384.holder.Holder`, but no row of it answers at these bindings",
                ],
                &format!("{binding}, {route:?}"),
            );
        }
    }
}

/// … AND ITS TWINS: a result that writes the slot the provision fixes (`mk() -> Car[V = Int64]`)
/// is covered at every `W` it leaves to `mk`, and a provision at `Self` covers every `Car`; both
/// answer 5 by both routes. Pass either way by design.
#[test]
fn a_call_at_an_opened_result_a_provision_covers_runs_by_both_routes() {
    for (binding, member, mk_type) in [
        ("Car[V = Int64, W = V]", "operation peek(c: Car[V = Int64, W = V]) -> Int64 = 5", "Car[V = Int64]"),
        ("Self", "operation peek(c: Self) -> Int64 = 5", "Car"),
    ] {
        for route in ROUTES {
            assert_eq!(
                run_int64(&opened_program(binding, member, mk_type, route), &format!("{ENTRY}.go")),
                Ok(5),
                "{binding} at `-> {mk_type}`, {route:?}"
            );
        }
    }
}

/// The ticket's two other spellings of an opened result no provision answers: every box of a
/// list (`C = Box[B = List[T = B]]`) at `mk() -> Box`, and a binding across its own parameters
/// (`C = Graph[N = List[T = E], E = Pair[A = N, B = N]]`) at `mk() -> Graph`. FAIL backed out,
/// loading and dying as above (MEASURED).
#[test]
fn an_opened_result_at_a_binding_across_its_own_parameters_is_refused_too() {
    let box_sort = "sort Box
    sort B = ?
    entity box(inner: B)
    provides Holder[C = Box[B = List[T = B]]]
    operation peek(c: Box[B = List[T = B]]) -> Int64 = 5
  end
  operation mk() -> Box = box(inner: 5)";
    let graph_sort = "sort Graph
    sort N = ?
    sort E = ?
    entity graph(nodes: N, edges: E)
    provides Holder[C = Graph[N = List[T = E], E = Pair[A = N, B = N]]]
    operation peek(c: Graph[N = List[T = E], E = Pair[A = N, B = N]]) -> Int64 = 5
  end
  operation mk() -> Graph = graph(nodes: 1, edges: 2)";
    for (carrier, sort) in [("Box", box_sort), ("Graph", graph_sort)] {
        for route in ROUTES {
            let call = match route {
                Route::Spec => "operation go() -> Int64 = Holder.peek(mk())",
                Route::Requirement => {
                    "operation h[X](g: X) -> Int64 requires Holder[C = X] = Holder.peek(g)\n  \
                     operation go() -> Int64 = h(mk())"
                }
            };
            let src = format!(
                r#"
namespace wi7g384.opened
  import anthill.prelude.{{Int64, List, Pair}}
  sort Holder
    sort C = ?
    operation peek(c: C) -> Int64
  end
  {sort}
  {call}
end
"#
            );
            assert_refused_naming(
                &load_errors_of(&src),
                &[&format!(
                    "`wi7g384.opened.{carrier}` does provide `wi7g384.opened.Holder`, but no row of it answers"
                )],
                &format!("{carrier}, {route:?}"),
            );
        }
    }
}
