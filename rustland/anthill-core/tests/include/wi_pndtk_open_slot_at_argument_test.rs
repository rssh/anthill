//! WI-20261130-PNDTK — A PROVISION-BOUND MEMBER IS READ AT A CONSTRUCTED ARGUMENT WHOSE TYPE LEAVES
//! THE PARAMETER UNFIXED.
//!
//! Over `sort Stk { sort T = ?  entity nil  entity cons(h: T, t: Stk[T = T])  provides Store[C =
//! Stk, Val = T] … }` and `push[P](c: P, v: P.Val) -> Int64 requires Store[C = P] = Store.put(c,
//! v)`, `push(nil, 5)` binds `P` to `Stk[T = ?t]`, `?t` a variable of the call (kernel-language
//! §8.1: "a construction leaves its sort's parameter free, for whatever consumes the value to fix —
//! … a generic slot a sibling argument fixes"), so `P.Val` is `?t` and `5` fixes it: the call runs
//! to 7, as the spec's own call `Store.put(nil, 5)` does. MEASURED on the parent (564f47d45, with
//! the CLI): `push(nil, 5)` was refused "`P.Val` does not read at this call, where `P` is `Stk`",
//! and `push(wrap(v: []), [1])` — the empty list's element a placeholder — "where `P` is `Wrap[T =
//! List[T = ??T]]`". The call bound `P` to the type as written, and the grounding walk that reads a
//! projection mints nothing (`binding_at_receiver_arguments`).
//!
//! What it took, all in the call (`CallOpening`, typing/apply.rs; `open_argument_slots`,
//! typing/sort_alias.rs):
//!
//! - **A constructed argument opens where the call reads it**: at a type parameter `P` a parameter
//!   reads a projection off (`v: P.Val`), written whole at a parameter (`c: P`) and nowhere else but
//!   whole, each argument there a construction — of constructors and literals alone — that leaves a
//!   slot free. Its top-level slots left unwritten (not a named requirement slot, not a
//!   higher-kinded one) and its placeholders (not in a higher-kinded slot) are variables of the
//!   call; and a construction at a parameter that reads the projection opens too.
//! - **Read by every binder**: the joins, the requirement clauses (a member a clause binds may be
//!   a variable of the call), the arguments' unification and the deferred pass of a
//!   projection-bearing parameter. The validation, a value path's projection, the hint and the
//!   dictionaries read each argument as typed.
//! - **What the call leaves unfixed closes back**, before the projections are read again and the
//!   return is read: a slot holding a placeholder the construction wrote, to it; one of unwritten
//!   slots alone, to `?_` — unless a variable of the callee's reaches it, which is left to the
//!   binders after the arguments. A member that then reads a placeholder does not read at the call.
//! - **Nothing opens** beside a callable, a lambda written anywhere in an argument, or a variable
//!   still to be inferred; in a rule body; at an operation of a spec with providers.
//!
//! Three versions. /code-review (max) found the first unsound in ten shapes — it opened every
//! argument's type at any depth and handed it to every reader — and the second in eleven more: its
//! closing bound the callee's own parameters, its deferred pass and requirement clauses read the
//! arguments as typed, a member read off a closed slot was not read again, a lambda in a field
//! passed its guard, it opened where no projection read the parameter, beside a typed argument of
//! the same parameter, at a spec's operation, in a rule body and at a higher-kinded slot. Each is
//! a row here.
//!
//! ## Back-outs, one at a time
//!
//! MEASURED on the final tree over this file's 19 rows, the suites the change reads through
//! (`wi_g36kk`, `wi_g5fk3`, `wi_jgw88`, `wi_qgvb1`, `wi_dnx0e`, `wi_95s43`), the four with callables
//! at a projection (`wi_204t6`, `wi_2ksaa`, `wi_dndzf`, `wi_p0qgf`) and `wi858`'s parameterized
//! witnesses: 231 rows. Each fails the rows named, and none of those suites' but `wi_g36kk`'s
//! `what_an_argument_leaves_unfixed_is_one_type_of_the_call` where said:
//!
//! 1. **Nothing opened** (`CallOpening` off), and **the joins at the arguments as typed** (a join
//!    bound `P` to the bare `Stk` before the unification could open it): 11 — every row whose call
//!    opens — and `wi_g36kk`'s.
//! 2. **A placeholder left as written** (`open_argument_slots` without its placeholder half): 5 —
//!    [`a_placeholder_reads_as_a_variable_of_the_call`], [`a_higher_kinded_slot_keeps_its_constructor`],
//!    [`a_member_the_call_leaves_unfixed_does_not_read`], [`a_slot_the_callee_reaches_is_left_to_it`],
//!    [`every_binder_reads_the_opened_type`] — and `wi_g36kk`'s.
//! 3. **An unwritten slot left unwritten** (without its top-level half): 9 — every row opening a
//!    `nil` or a `SortedSet.tip` — and `wi_g36kk`'s.
//! 4. **Nothing closed back** (`close_unfixed` off): [`what_the_call_leaves_unfixed_closes_back`],
//!    [`a_member_the_call_leaves_unfixed_does_not_read`], [`a_slot_the_callee_reaches_is_left_to_it`].
//! 5. **A parameter not read again after the closing**: [`what_the_call_leaves_unfixed_closes_back`],
//!    [`a_slot_the_callee_reaches_is_left_to_it`]; **the return not read again**:
//!    [`a_member_the_call_leaves_unfixed_does_not_read`].
//! 6. **Any argument opened, construction or not** (`is_construction` true): [`only_a_construction_opens`].
//! 7. **A lambda found by the argument's type alone**: [`nothing_opens_beside_a_callable_or_an_inferred_variable`]
//!    (the field's lambda loads).
//! 8. **A rule body opened**: [`a_rule_body_reads_the_call_as_written`].
//! 9. **Opened where no projection reads the parameter**: [`a_type_parameter_opens_only_where_each_argument_written_as_it_opens`]
//!    (`idx(nil, nil, 5)`'s `X` a `Stk[T = ?_]`); **where a parameter writes it below the top**: that
//!    row and [`only_a_construction_opens`]; **beside an argument there that leaves nothing free**:
//!    that row (`same(nil, wrap(v: 1), 5)` an argument mismatch).
//! 10. **The deferred pass at the argument as typed**: [`every_binder_reads_the_opened_type`];
//!     **the requirement clauses at the arguments as typed**, and **a clause that takes no variable
//!     of the call**: that row and [`a_slot_the_callee_reaches_is_left_to_it`].
//! 11. **A slot the callee reaches closed** and **a class closed to its first variable**:
//!     [`a_slot_the_callee_reaches_is_left_to_it`].
//! 12. **A higher-kinded slot opened**, unwritten or a placeholder: [`a_higher_kinded_slot_keeps_its_constructor`].
//! 13. **A provider slot opened** (`open_top_level_slots`): [`a_provider_slot_the_construction_leaves_is_not_opened`]
//!     — still refused, but at a `SortedSet[O = ??_, …]` that "leaves" the slot.
//! 14. **The unread refusal's carrier shown as the call's own variables**:
//!     [`a_member_the_call_leaves_unfixed_does_not_read`] (`Two[A = ?A, B = ?B]`).
//!
//! Pass under every back-out, by design: [`what_the_caller_holds_is_not_opened`],
//! [`an_unfixed_open_row_is_unread`] and [`a_value_path_reads_the_argument_as_typed`] — nothing in
//! them opens — and the halves of rows that are the parent's verdict (the direct calls, a written
//! element's refusals, the rule body's `through`). Pass under each one alone, by design:
//! [`a_spec_operation_reads_its_carrier_as_typed`], kept out by the gate (a value path's projection
//! is no read) and by the exclusion of a spec's operation — backed out together, it fails; and the
//! guards against a callable by its type and a variable still to be inferred, whose shapes the gate
//! turns away first (the callable is no construction, a caller's binder at `P` neither) — backed
//! out with the lambda's, [`nothing_opens_beside_a_callable_or_an_inferred_variable`] fails. Two
//! restrictions guard readers that other rules guard too, and pass under every back-out: **the
//! gate** and **binders only** keep the opened types from the validation, a value path's
//! projection, the hint's record and the dictionaries, which the first version handed them to.
//!
//! `wi_g36kk`'s back-outs 5 and 10 (the placeholder filters of the walk and of the requirement's
//! goal) fail [`a_member_the_call_leaves_unfixed_does_not_read`], [`a_slot_the_callee_reaches_is_left_to_it`]
//! and [`what_the_call_leaves_unfixed_closes_back`] here: a slot the call left unfixed closes back to
//! a placeholder, which those filters read as unread.

use crate::common::{
    assert_refused_naming, load_errors_of, load_kb_with, query_unary, run_int64,
};

/// `Store` — a spec with a carrier `C` and a member `Val` — and three providers binding `Val` to
/// a parameter of their own: `Stk` (`nil` stores no `T`), `Wrap` (`wrap(v: T)`) and `Box` (`box(v:
/// E)` stores no `F`, its `Val`); beside `mkn()` at a bare `Stk`, a call's result, and `decls`.
fn program(ns: &str, decls: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{Int64, String, Bool, List, Option, Cell, SortedSet, FiniteCollection}}
  import anthill.prelude.Option.{{some, none}}
  sort Store
    sort C = ?
    sort Val = ?
    operation put(s: C, v: Val) -> Int64
  end
  sort Stk
    sort T = ?
    entity nil
    entity cons(h: T, t: Stk[T = T])
    provides Store[C = Self, Val = T]
    operation put(s: Self, v: T) -> Int64 = 7
  end
  sort Wrap
    sort T = ?
    entity wrap(v: T)
    provides Store[C = Self, Val = T]
    operation put(s: Self, v: T) -> Int64 = 9
  end
  sort Box
    sort E = ?
    sort F = ?
    entity box(v: E)
    provides Store[C = Self, Val = F]
    operation put(s: Self, v: F) -> Int64 = 11
  end
  operation mkn() -> Stk = nil
{decls}
end
"#
    )
}

/// `name(params) tail = body` under `requires Store[C = P]` — written on the operation `name[P]`
/// itself and on a sort `Sp` whose parameter `P` the clause bounds; each with the name a call
/// writes.
fn both_clause_kinds(
    ns: &str,
    name: &str,
    params: &str,
    tail: &str,
    body: &str,
) -> [(String, String, String); 2] {
    [
        (
            format!("{ns}.op"),
            format!("  operation {name}[P]({params}) {tail} requires Store[C = P] = {body}"),
            name.to_owned(),
        ),
        (
            format!("{ns}.sort"),
            format!(
                "  sort Sp\n    sort P = ?\n    requires Store[C = P]\n    \
                 operation {name}({params}) {tail} = {body}\n  end"
            ),
            format!("Sp.{name}"),
        ),
    ]
}

/// `push` in both clause kinds.
fn push_kinds(ns: &str) -> [(String, String, String); 2] {
    both_clause_kinds(ns, "push", "c: P, v: P.Val", "-> Int64", "Store.put(c, v)")
}

/// `main` running to `want` over `decls`.
#[track_caller]
fn assert_runs(ns: &str, decls: &str, main: &str, want: i64) {
    let src = program(ns, &format!("{decls}\n  operation main() -> Int64 = {main}"));
    assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(want), "{ns}: {main}");
}

/// `decls` refused once, naming each of `expected`.
#[track_caller]
fn assert_refused_once(ns: &str, decls: &str, expected: &[&str]) {
    let errs = load_errors_of(&program(ns, decls));
    assert_eq!(errs.len(), 1, "{ns}: one refusal: {errs:#?}");
    assert_refused_naming(&errs, expected, ns);
}

/// The ticket's call: `nil` is a bare `Stk`, and `push(nil, 5)` runs to 7 — `P` bound to `Stk[T =
/// ?t]` and `P.Val` the `?t` that `5` fixes — as the spec's own call `Store.put(nil, 5)` does (the
/// control, which runs either way). The parent refused it, "`P.Val` does not read at this call,
/// where `P` is `Stk`". `nil` is a stack of any element, so `push(nil, "a")` runs too.
#[test]
fn a_constructor_leaving_the_parameter_open_reads_as_a_variable_of_the_call() {
    for (ns, decl, call) in push_kinds("wi_pndtk.bare") {
        assert_runs(&ns, &decl, &format!("{call}(nil, 5)"), 7);
        assert_runs(&ns, &decl, &format!("{call}(nil, \"a\")"), 7);
        assert_runs(&ns, &decl, "Store.put(nil, 5)", 7);
    }
}

/// Each call opens its own variable: `push(nil, 5) + push(nil, "a")` in one body runs to 14.
#[test]
fn each_call_opens_its_own_variable() {
    for (ns, decl, call) in push_kinds("wi_pndtk.each") {
        assert_runs(&ns, &decl, &format!("{call}(nil, 5) + {call}(nil, \"a\")"), 14);
    }
}

/// A placeholder reads as an unwritten slot does: the empty list's element in `wrap(v: [])` is a
/// variable of the call, which `[1]` fixes — `push(wrap(v: []), [1])` runs to 9, as
/// `Store.put(wrap(v: []), [1])` does (the control). The parent refused it, "where `P` is `Wrap[T =
/// List[T = ??T]]`". And `box(v: "a")` leaves `Box`'s `F` a placeholder: `kr(box(v: "a"), "s")`
/// reads `P.Val` as the `String` its `s` fixes — taken by a `String`, and refused where a `Bool`
/// is asked, "got String". WI-20261104-G36KK refused both as unread, sound where the reading of
/// the placeholder as a type was not (it is compatible with anything).
#[test]
fn a_placeholder_reads_as_a_variable_of_the_call() {
    for (ns, decl, call) in push_kinds("wi_pndtk.placeholder") {
        assert_runs(&ns, &decl, &format!("{call}(wrap(v: []), [1])"), 9);
        assert_runs(&ns, &decl, "Store.put(wrap(v: []), [1])", 9);
    }
    for (ns, decl, call) in
        both_clause_kinds("wi_pndtk.placeholder.kr", "kr", "x: P, s: P.Val", "-> P.Val", "s")
    {
        let refused = format!(
            "{decl}\n  operation main() -> Int64 =\n    let y: Bool = {call}(box(v: \"a\"), \"s\")\n    \
             if y then 1 else 2"
        );
        assert_refused_once(&ns, &refused, &["y.annotation", "expected Bool, got String"]);
        let taken = format!(
            "{decl}\n  operation main() -> Int64 =\n    let y: String = {call}(box(v: \"a\"), \"s\")\n    3"
        );
        let src = program(&ns, &taken);
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(3), "{ns}: a String");
    }
}

/// The variable is fixed by every argument that binds it, in either order: over `push2[P](a: P, b:
/// P, v: P.Val)`, `push2(nil, cons(h: 1, t: nil), 5)` runs, and a `"a"` there is refused whether
/// `nil` comes first or second; two `nil`s are one variable, which `"a"` fixes.
#[test]
fn the_variable_is_fixed_by_every_argument_that_binds_it() {
    for (ns, decl, call) in
        both_clause_kinds("wi_pndtk.join", "push2", "a: P, b: P, v: P.Val", "-> Int64", "Store.put(a, v)")
    {
        assert_runs(&ns, &decl, &format!("{call}(nil, cons(h: 1, t: nil), 5)"), 7);
        assert_runs(&ns, &decl, &format!("{call}(nil, nil, \"a\")"), 7);
        for args in ["(nil, cons(h: 1, t: nil), \"a\")", "(cons(h: 1, t: nil), nil, \"a\")"] {
            let refused = format!("{decl}\n  operation main() -> Int64 = {call}{args}");
            assert_refused_once(&ns, &refused, &["v (op-arg)", "expected Int64, got String"]);
        }
    }
}

/// What the call binds `P` to is what it returns: over `idp[P](c: P, v: P.Val) -> P`, `idp(nil, 5)`
/// is a `Stk[T = Int64]` — taken there, and refused where a `Stk[T = String]` is asked.
#[test]
fn the_call_returns_the_parameter_at_what_fixed_it() {
    for (ns, decl, call) in
        both_clause_kinds("wi_pndtk.ret", "idp", "c: P, v: P.Val", "-> P", "c")
    {
        let taken = format!(
            "{decl}\n  operation main() -> Int64 =\n    let s: Stk[T = Int64] = {call}(nil, 5)\n    1"
        );
        let src = program(&ns, &taken);
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(1), "{ns}: Stk[T = Int64]");
        let refused = format!(
            "{decl}\n  operation main() -> Int64 =\n    let s: Stk[T = String] = {call}(nil, 5)\n    1"
        );
        assert_refused_once(
            &ns,
            &refused,
            &["s.annotation", "expected Stk[T = String], got Stk[T = Int64]"],
        );
    }
}

/// What the call leaves UNFIXED closes back to the construction's own placeholder before anything
/// leaves the call, and a member read off it does not read at the call (kernel-language §8.7):
/// `let s = idq(nil, none)` is refused at the call, as the parent refused it. Found by review of a
/// first version, which let the variable escape — `let s = idq(nil, none)` took an `Int64` and a
/// `String` — and of a second, which closed it and let the call stand, its `P.Val` unread. The
/// rest are the first version's regressions, which read now as the parent read them and pass
/// either way by design, nothing in them opening: `let c = Cell.new(List.reverse([]))` (it took a
/// list of `Int64` and was read as a list of `String` at run time; refused at the `set`), `if false
/// then List.reverse([]) else ["a"]` (refused; runs) and `pairUp([], none)` ('expected a type for
/// X, got unconstrained'; runs).
#[test]
fn what_the_call_leaves_unfixed_closes_back() {
    let ns = "wi_pndtk.closed";
    let cell = "  operation main() -> Int64 =\n    let c = Cell.new(List.reverse([]))\n    \
                let _ = Cell.set(c, [1])\n    String.length(List.head(Cell.get(c)))";
    let errs = load_errors_of(&program(ns, cell));
    assert_refused_naming(&errs, &["set.value (op-arg)", "expected List[T = ?T], got List[T = Int64]"], ns);
    let joined = "  operation takes_strs(xs: List[T = String]) -> Int64 = List.length(xs)\n  \
                  operation pairUp[X](xs: List[T = X], y: Option[T = xs.T]) -> Int64 = 1";
    assert_runs(ns, joined, "takes_strs(if false then List.reverse([]) else [\"a\"])", 1);
    assert_runs(ns, joined, "pairUp([], none)", 1);
    let lets = "  operation idq[P](c: P, v: Option[T = P.Val]) -> P requires Store[C = P] = c\n  \
                operation push[P](c: P, v: P.Val) -> Int64 requires Store[C = P] = Store.put(c, v)\n  \
                operation main() -> Int64 =\n    let s = idq(nil, none)\n    push(s, 5) + push(s, \"a\")";
    assert_refused_once(&format!("{ns}.let"), lets, &["idq.return", "`P.Val` does not read at this call"]);
}

/// ONLY A CONSTRUCTION OPENS: a bare slot that holds a value keeps it, and the member is unread,
/// as the parent read it. Found by review of a first version, which opened every argument's type
/// and let a sibling argument choose the slot: a function value's result (`f(7)` over `let f: (u:
/// Int64) -> Stk`, whose application returns the arrow's bare `Stk` though it holds an `Int64`), a
/// type-parameter join (`first(cons(h: 1, t: nil), cons(h: nil, t: nil))` is a bare `Stk` holding
/// `1`), and a slot open below the top of a construction (`wrap(v: nil)`: a field's join can leave
/// one holding a value) — each loaded and failed at run time.
#[test]
fn only_a_construction_opens() {
    let ns = "wi_pndtk.constructed";
    let gt = "  operation gt[P](c: P, d: P.Val) -> P.Val requires Store[C = P] = d\n  \
              operation first[X](h: X, t: Stk[T = X]) -> X = h\n  \
              operation pb[P](b: Wrap[T = P], v: P.Val) -> Int64 requires Store[C = P] = 3";
    for (what, main) in [
        (
            "value",
            "  operation main() -> Int64 =\n    let f: (u: Int64) -> Stk = lambda (u) -> cons(h: u, t: nil)\n    \
             let y: String = gt(f(7), \"a\")\n    1",
        ),
        ("join", "  operation main() -> Int64 =\n    let y: Bool = gt(first(cons(h: 1, t: nil), cons(h: nil, t: nil)), true)\n    1"),
        ("nested", "  operation main() -> Int64 = pb(wrap(v: nil), 5)"),
    ] {
        let ns = format!("{ns}.{what}");
        assert_refused_once(&ns, &format!("{gt}\n{main}"), &["does not read at this call"]);
    }
}

/// A projection off a VALUE PATH reads the argument as typed — the parent's reading — so the
/// readers the call shares with the hint, a held call's second typing and the requirement
/// dictionaries meet one type. Found by review of a first version, which read it opened: `get1(nil,
/// 5)` over `get1(s: Stk, v: s.T)` ran (here refused "expected nil.T", as the parent and a function
/// value's application `f(nil, 5)` refuse it); `pick(nil)` over `pick(x: Stk) requires Desc[T =
/// x.T]` with two providers loaded and failed at run time, the S8CBV refusal bypassed (here refused
/// at the call); and `run(hold(s: nil), lambda x -> 2)` and a held `put3(Box3.mk(hold(s: nil),
/// none()), 5)` panicked in a debug build, a holder recorded at one type and read at another (here
/// they run). Passes either way by design, under every back-out: no parameter here is written as a
/// type parameter (`s: Stk`, `x: Stk`, `h: Hold`), so nothing opens; it holds the first version's
/// regressions, which the gate and the binders-only reading each keep out.
#[test]
fn a_value_path_reads_the_argument_as_typed() {
    let ns = "wi_pndtk.path";
    let get1 = "  operation get1(s: Stk, v: s.T) -> Int64 = 1\n  operation main() -> Int64 = get1(nil, 5)";
    assert_refused_once(&format!("{ns}.get1"), get1, &["get1.v (op-arg)", "expected nil.T, got Int64"]);
    let pick = "  sort Desc\n    sort T = ?\n    operation tag() -> Int64\n  end\n  \
                sort Red\n    entity red\n    provides Desc[T = Red]\n    operation tag() -> Int64 = 7\n  end\n  \
                sort Blue\n    entity blue\n    provides Desc[T = Blue]\n    operation tag() -> Int64 = 9\n  end\n  \
                operation pick(x: Stk) -> Int64 requires Desc[T = x.T] = Desc.tag[T = x.T]()\n  \
                operation main() -> Int64 = pick(nil)";
    assert_refused_once(&format!("{ns}.pick"), pick, &["pick.requires", "a projection this call does not ground"]);
    let held = "  sort Sh\n    sort T = ?\n    operation sh(x: T) -> Int64\n  end\n  \
                sort IntSh\n    provides Sh[T = Int64]\n    operation sh(x: Int64) -> Int64 = 42\n  end\n  \
                sort Hold\n    sort U = ?\n    entity hold(s: Stk)\n  end\n  \
                sort Box3\n    sort A = ?\n    requires Sh[T = A]\n    entity box3\n    \
                operation mk(h: Hold, o: Option[T = h.s.T]) -> Self = box3\n  end\n  \
                operation put3[A](b: Box3[A = A], x: A) -> Int64 = 1\n  \
                operation run(h: Hold, f: (x: h.s.T) -> Int64) -> Int64 = 1";
    assert_runs(&format!("{ns}.hint"), held, "run(hold(s: nil), lambda x -> 2)", 1);
    assert_runs(&format!("{ns}.held"), held, "put3(Box3.mk(hold(s: nil), none()), 5)", 1);
}

/// A VALUE PATH OFF A PARAMETER WRITTEN `P` OPENS AS THE WRITTEN PROJECTION DOES: `push2[P](c: P, v:
/// c.Val)` is `push` spelled the other way — kernel-language §8.7 reads `x.Key` off `x: P` as
/// `P.Key`, "the two spellings are one type". Found by WI-20261127-DAPCN's review of this ticket:
/// the gate counted the written projection alone, and `push2(nil, 5)` was refused "`P.Val` does not
/// read at this call, where `P` is `Stk`" where `push(nil, 5)` ran, as was `push2(wrap(v: []),
/// [1])`. Unlike [`a_value_path_reads_the_argument_as_typed`], whose paths are off parameters of
/// concrete sorts. FAILS with the gate counting the written spelling alone (`reads_projection_off`'s
/// value-path arm backed out): measured.
#[test]
fn a_value_path_projection_opens_as_the_written_one_does() {
    let kinds = both_clause_kinds("wi_pndtk.vpath", "push2", "c: P, v: c.Val", "-> Int64", "Store.put(c, v)");
    for (ns, decl, call) in kinds {
        assert_runs(&ns, &decl, &format!("{call}(nil, 5)"), 7);
        assert_runs(&ns, &decl, &format!("{call}(nil, 5) + {call}(nil, \"a\")"), 14);
        assert_runs(&ns, &decl, &format!("{call}(wrap(v: []), [1])"), 9);
        let bad = format!("{decl}\n  operation main() -> Int64 = {call}(cons(h: 1, t: nil), \"a\")");
        assert_refused_once(&ns, &bad, &["push2.v (op-arg)", "expected Int64, got String"]);
    }
}

/// NOTHING OPENS BESIDE A CALLABLE OR A VARIABLE STILL TO BE INFERRED. Found by review of a first
/// version: the hint typed a lambda's binder at the `P.Val` it could not read, a wildcard nothing
/// checked once the call read it, and `run(nil, 6, lambda x -> String.length(x))` loaded and failed
/// at run time; a function value's member was read at the `nil` its sibling took (`app2(push, nil,
/// 5)`), and a binder the call solves (`lambda (x) -> firstOf(gnil, x, 5)`) carried the call's
/// variable out of it. And a lambda written anywhere in an argument, a construction's field
/// included: its type hides the arrow (`fb(f: lambda x -> …)` is an `Fb[T = …]`), and asked of the
/// types alone, the guard let `runb(nil, 6, fb(f: lambda x -> String.length(x)))` load and fail at
/// run time (MEASURED, review of a second version). Each is refused here, as the parent refused it.
#[test]
fn nothing_opens_beside_a_callable_or_an_inferred_variable() {
    let ns = "wi_pndtk.callable";
    let lambda = "  operation run[P](c: P, v: P.Val, f: (x: P.Val) -> Int64) -> Int64 requires Store[C = P] = f(v)\n  \
                  operation main() -> Int64 = run(nil, 6, lambda x -> String.length(x))";
    assert_refused_once(&format!("{ns}.lambda"), lambda, &["does not read at this call"]);
    let field = "  sort Fb\n    sort T = ?\n    entity fb(f: (x: T) -> Int64)\n  end\n  \
                 operation runb[P](c: P, v: P.Val, b: Fb[T = P.Val]) -> Int64 requires Store[C = P] =\n    \
                 match b\n      case fb(f) -> f(v)\n  \
                 operation main() -> Int64 = runb(nil, 6, fb(f: lambda x -> String.length(x)))";
    assert_refused_once(&format!("{ns}.field"), field, &["runb.return", "does not read at this call"]);
    let value = "  operation push[P](c: P, v: P.Val) -> Int64 requires Store[C = P] = Store.put(c, v)\n  \
                 operation app2[A, B, R](f: (x: A, y: B) -> R, a: A, b: B) -> R = f(a, b)\n  \
                 operation main() -> Int64 = app2(push, nil, 5)";
    assert_refused_once(&format!("{ns}.value"), value, &["app2.f (op-arg)", "Store[C = Stk].Val"]);
    let inferred = "  sort Get\n    sort C = ?\n    sort Val = ?\n    operation get(s: C, d: Val) -> Val\n  end\n  \
                    sort GStk\n    sort T = ?\n    entity gnil\n    entity gcons(h: T, t: GStk[T = T])\n    \
                    provides Get[C = Self, Val = T]\n    operation get(s: Self, d: T) -> T =\n      match s\n        \
                    case gcons(h, t) -> h\n        case gnil -> d\n  end\n  \
                    operation firstOf[P](a: P, b: P, d: P.Val) -> P.Val requires Get[C = P] = Get.get(b, d)\n  \
                    operation main() -> Int64 =\n    let g = lambda (x) -> firstOf(gnil, x, 5)\n    \
                    g(gcons(h: \"a\", t: gnil)) + 1";
    assert_refused_once(&format!("{ns}.inferred"), inferred, &["firstOf.return", "does not read at this call"]);
}

/// A NAMED REQUIREMENT SLOT the construction leaves unwritten stays unwritten — its value names a
/// provider, which no variable of the call stands for — and the requirement's own refusal names it:
/// `pk(SortedSet.tip, some(1))`'s `O` was chosen at the construction, and no dictionary travels with
/// the value. Found by review of a first version, which expanded a written selection (`O = ByFst`)
/// into a witness with open parameters, refused against the goal.
#[test]
fn a_provider_slot_the_construction_leaves_is_not_opened() {
    let ns = "wi_pndtk.provider";
    let pk = "  operation pk[S](a: S, k: Option[T = S.Element]) -> Int64 requires FiniteCollection[C = S, E = {}] = 1\n  \
              operation main() -> Int64 = pk(SortedSet.tip, some(1))";
    assert_refused_once(ns, pk, &["pk.requires", "does not write named slot `O`"]);
}

/// A RULE BODY READS THE CALL AS WRITTEN: nothing opens there. Its variables are typed by the
/// clause walk, which reads the call at its arguments as typed, so a variable bound to the call's
/// result never learned what the opening fixed: `?s <=> addp(nil, 5), ?b <=> wantS(?s)` over
/// `addp[P](c: P, v: P.Val) -> P` loaded, `?s`'s element fixed at `String` by the later goal, and
/// failed at run time (MEASURED, review of a second version, which opened in a rule body too). So
/// `?n <=> push(nil, 5)` is refused there, as the parent refused it, while the operation body's
/// twin runs. Bound to a variable first (`?s <=> nil`), the argument is no construction, and the
/// call loads as the parent loaded it — answering 7 either way by design (the older gap, a bare
/// variable at a projection-reading call in a rule body, is not this ticket's).
#[test]
fn a_rule_body_reads_the_call_as_written() {
    for (ns, decl, call) in push_kinds("wi_pndtk.rule") {
        let direct = format!("{decl}\n  rule direct(?n) :- ?n <=> {call}(nil, 5)");
        assert_refused_once(&ns, &direct, &["does not read at this call"]);
        assert_runs(&ns, &decl, &format!("{call}(nil, 5)"), 7);
        let through = format!("{decl}\n  rule through(?n) :- ?s <=> nil, ?n <=> {call}(?s, 5)");
        let mut kb = load_kb_with(&program(&ns, &through));
        let answers: Vec<String> = query_unary(&mut kb, &format!("{ns}.through"))
            .into_iter()
            .map(|(v, _)| format!("{v:?}"))
            .collect();
        assert_eq!(answers, ["Int(7)"], "{ns}: through");
    }
    let ns = "wi_pndtk.rule.result";
    let decls = "  operation addp[P](c: P, v: P.Val) -> P requires Store[C = P] = c\n  \
                 operation wantS(x: Stk[T = String]) -> Int64 = 1\n  \
                 rule bound(?b) :- ?s <=> addp(nil, 5), ?b <=> wantS(?s)";
    assert_refused_once(ns, decls, &["addp.return", "does not read at this call"]);
}

/// A higher-kinded slot's argument is a constructor and stays one where the rest of the type opens:
/// `wrap2(v: some(1))` is a `Wrap2[G = Option]` that leaves `U` a placeholder, and over `Val = G[T =
/// Int64]` `h(wrap2(v: some(1)), some(2))` reads `Option[T = Int64]`, refusing a `"s"`; over `Val =
/// U` the placeholder `U` is a variable of the call, which `"s"` fixes. The spec declares no
/// operation, as WI-20261104-G36KK's higher-kinded row's does: a member typed by an applied
/// higher-kinded parameter does not fit one (a check of its own).
#[test]
fn a_higher_kinded_slot_keeps_its_constructor() {
    for (tag, val) in [("applied", "G[T = Int64]"), ("open", "U")] {
        let ns = format!("wi_pndtk.higher_kinded.{tag}");
        let decls = |main: &str| {
            format!(
                "  sort Slot
    sort C = ?
    sort Val = ?
  end
  sort Wrap2[G[T], U]
    entity wrap2(v: G[T = Int64])
    provides Slot[C = Self, Val = {val}]
  end
  operation h[P](x: P, s: P.Val) -> Int64 requires Slot[C = P] = 13
{main}"
            )
        };
        let (runs, refused) = match tag {
            "applied" => ("h(wrap2(v: some(1)), some(2))", "h(wrap2(v: some(1)), \"s\")"),
            _ => ("h(wrap2(v: some(1)), \"s\")", ""),
        };
        let src = program(&ns, &decls(&format!("  operation main() -> Int64 = {runs}")));
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(13), "{ns}");
        if !refused.is_empty() {
            assert_refused_once(
                &ns,
                &decls(&format!("  operation main() -> Int64 = {refused}")),
                &["h.s (op-arg)", "expected Option[T = Int64], got String"],
            );
        }
    }
    // A higher-kinded slot the construction leaves UNWRITTEN, or writes as a placeholder, is never
    // a variable of the call: a constructor goes there. Opened, `hk3`'s `G` took the `Int64` a
    // sibling gave `P.Val = G`, and `h(hk3, 5)` ran (MEASURED, review of a second version); so did
    // `h(w5(u: 1), 5)`, `w5(u: 1)` being a `W5[G = ?_, U = Int64]`. Each is refused as the parent
    // refused it.
    for (tag, sort, arg) in [
        ("unwritten", "sort Hk3[G[T]]\n    entity hk3\n    provides Slot[C = Self, Val = G]", "hk3"),
        ("placeholder", "sort W5[G[T], U]\n    entity w5(u: U)\n    provides Slot[C = Self, Val = G]", "w5(u: 1)"),
    ] {
        let ns = format!("wi_pndtk.higher_kinded.{tag}");
        let decls = format!(
            "  sort Slot\n    sort C = ?\n    sort Val = ?\n  end\n  {sort}\n  end\n  \
             operation h[P](x: P, s: P.Val) -> Int64 requires Slot[C = P] = 13\n  \
             operation main() -> Int64 = h({arg}, 5)"
        );
        assert_refused_once(&ns, &decls, &["h.return", "does not read at this call"]);
    }
}

/// A member read only where no parameter reads it opens nothing — no argument could fix it: over
/// `g[P](x: P) -> Int64 effects {P.E} requires Strm[C = P]`, the effect row `wrap(v: 3)` leaves
/// unwritten is refused "`P.E` does not read at this call", as the parent refused it — never
/// dropped. A CONTROL, passing either way by design: nothing in it opens. (A second version opened
/// it, and closed it back to a placeholder, which this refusal then read.)
#[test]
fn an_unfixed_open_row_is_unread() {
    let ns = "wi_pndtk.row";
    let src = |main: &str| {
        format!(
            r#"
namespace {ns}
  import anthill.prelude.{{Int64, Error}}
  sort Strm
    sort C = ?
    effects E = ?
    operation step(s: C) -> Int64 effects {{E}}
  end
  sort Wrap
    sort T = ?
    effects R = ?
    entity wrap(v: Int64)
    provides Strm[C = Self, E = R]
    operation step(s: Self) -> Int64 effects {{R}} = s.v
  end
  operation g[P](x: P) -> Int64 effects {{P.E}} requires Strm[C = P] = Strm.step(x)
{main}
end
"#
        )
    };
    for effects in ["", " effects {Error}"] {
        let errs = load_errors_of(&src(&format!("  operation main() -> Int64{effects} = g(wrap(v: 3))")));
        assert_eq!(errs.len(), 1, "{ns}{effects}: one refusal: {errs:#?}");
        assert_refused_naming(&errs, &["`P.E` does not read at this call"], ns);
    }
}

/// EVERY BINDER READS THE OPENED TYPE: the deferred pass of a projection-bearing parameter and the
/// requirement clauses, beside the joins and the arguments' unification. Found by review of a second
/// version, whose deferred pass and clauses read the arguments as typed, so each bound the call's
/// variable apart from the rest:
///
/// - the deferred pass: a `nil` there fixed `?t` at the bare `Stk`, which every instance conforms
///   to, and `kr3(nil, nil, cons(h: 1, t: nil))` returned it, taken as a `Stk[T = String]` and
///   failing at run time; a `[]` first left the next parameter unread, so `two(nil, [], ["a"])` was
///   refused where `two(nil, ["a"], [])` ran. Read opened, the call returns the `Stk[T = Int64]` it
///   holds in either order, and both orders run;
/// - the clauses: `Store[C = P, Val = V]` held `V` at `box(v: 1)`'s placeholder `F` while `5` fixed
///   the opened `F`, and `pv(box(v: 1), "a", 5)` loaded and failed at run time. Read opened, the
///   clause binds `V` to the call's `F`, so the `"a"` and the `5` meet: refused at `w`. And
///   `addp(nil, 5, [])` under `Store[C = P, Val = E]` holds `E` at `nil`'s `T`, which `5` fixes,
///   so it returns a `Stk[T = Int64]` — it returned a stack of every element, the slot closed to
///   `[]`'s placeholder.
#[test]
fn every_binder_reads_the_opened_type() {
    let ns = "wi_pndtk.binders";
    let kr3 = "  operation kr3[P](x: P, s: P.Val, t: P.Val) -> P.Val requires Store[C = P] = t";
    for args in ["(nil, nil, cons(h: 1, t: nil))", "(nil, cons(h: 1, t: nil), nil)"] {
        let refused = format!("{kr3}\n  operation main() -> Int64 =\n    let s: Stk[T = String] = kr3{args}\n    1");
        assert_refused_once(
            &format!("{ns}.deferred"),
            &refused,
            &["s.annotation", "expected Stk[T = String], got Stk[T = Int64]"],
        );
    }
    let two = "  operation two[P](c: P, e: P.Val, g: P.Val) -> Int64 requires Store[C = P] = Store.put(c, e)";
    for args in ["(nil, [], [\"a\"])", "(nil, [\"a\"], [])"] {
        assert_runs(&format!("{ns}.order"), two, &format!("two{args}"), 7);
    }
    let pv = "  operation pv[P, V](c: P, v: V, w: P.Val) -> V requires Store[C = P, Val = V] = v";
    assert_runs(&format!("{ns}.clause"), pv, "pv(box(v: 1), 3, 5)", 3);
    let refused = format!("{pv}\n  operation main() -> Int64 =\n    let y: Int64 = pv(box(v: 1), \"a\", 5)\n    y + 1");
    assert_refused_once(&format!("{ns}.clause"), &refused, &["pv.w (op-arg)", "expected String, got Int64"]);
    let addp = "  operation addp[P, E](c: P, e: E, rest: List[T = P.Val]) -> P requires Store[C = P, Val = E] = c";
    for (ty, args) in [("Int64", "(nil, 5, [])"), ("Int64", "(nil, 5, [1])")] {
        let taken = format!("{addp}\n  operation main() -> Int64 =\n    let s: Stk[T = {ty}] = addp{args}\n    1");
        let src = program(&format!("{ns}.member"), &taken);
        assert_eq!(run_int64(&src, &format!("{ns}.member.main")), Ok(1), "{ns}: addp{args}");
    }
    let refused = format!("{addp}\n  operation main() -> Int64 =\n    let s: Stk[T = String] = addp(nil, 5, [])\n    1");
    assert_refused_once(
        &format!("{ns}.member"),
        &refused,
        &["s.annotation", "expected Stk[T = String], got Stk[T = Int64]"],
    );
}

/// A SLOT THE CALLEE'S OWN PARAMETER REACHES IS LEFT TO IT where nothing the construction wrote is
/// in it: the parent bound nothing there (`nil`'s bare `Stk`), and the binders after the arguments
/// — the expected type, a default, a sibling's placement — fix it, or WI-270 refuses it as
/// unconstrained. Over `pv3[P, V](c: P, w: Option[T = P.Val]) -> Option[T = V] requires Store[C =
/// P, Val = V]`, the clause binds `V` to `nil`'s opened `T`, which `none` meets and nothing fixes:
/// `useI(pv3(nil, none))` takes it at `useI`'s `Int64`, and `[pv3(nil, none)]` is refused, "expected
/// a type for 'V'". Found by review of a second version, which closed the slot at the callee's
/// parameter: read as fixed at a placeholder, a requirement on it was refused "no impl provides",
/// and a crash (`DeferToRequirement`) and an unsound load went past WI-270.
///
/// Where the slot holds a placeholder the construction WROTE, it closes to it whatever else meets
/// it, as the parent bound there what met the placeholder: over `f5[P, X](c: P, w: List[T =
/// P.Val]) -> List[T = X] requires Store[C = P, Val = X]`, `f5(nil, [])` reads `X` at `[]`'s
/// element, and the member does not read at the call; `f5(nil, [1])` runs. Closed to whichever
/// variable was minted first, the slot took `nil`'s `?_` or `[]`'s `?T` by the order of the
/// arguments, and the verdict with it (MEASURED, review of a second version).
#[test]
fn a_slot_the_callee_reaches_is_left_to_it() {
    let ns = "wi_pndtk.callee";
    let pv3 = "  operation pv3[P, V](c: P, w: Option[T = P.Val]) -> Option[T = V] requires Store[C = P, Val = V] = none\n  \
               operation useI(o: Option[T = Int64]) -> Int64 = 3";
    assert_runs(ns, pv3, "useI(pv3(nil, none))", 3);
    let refused = format!("{pv3}\n  operation main() -> Int64 = List.length([pv3(nil, none)])");
    assert_refused_once(ns, &refused, &["pv3.type_arg", "expected a type for 'V', got unconstrained"]);
    let f5 = "  operation f5[P, X](c: P, w: List[T = P.Val]) -> List[T = X] requires Store[C = P, Val = X] = []";
    assert_runs(&format!("{ns}.written"), f5, "List.length(f5(nil, [1]))", 0);
    let refused = format!("{f5}\n  operation main() -> Int64 = List.length(f5(nil, []))");
    assert_refused_once(
        &format!("{ns}.written"),
        &refused,
        &["f5.return", "`P.Val` does not read at this call", "writes it as `X`, which this call does not fix"],
    );
}

/// A MEMBER THE CALL LEAVES UNFIXED DOES NOT READ AT THE CALL (kernel-language §8.7), in a parameter
/// and in the return alike: each is read again once the slot closes. Read while its variable was
/// still open, a member counted as read. Found by review of a second version: `tri(nil, [])` in
/// `tri`'s own sort returned the callee's `P.Val`, which there is the body's own, and the program
/// loaded and failed at run time; a return member no parameter reads (`kk2(two0, 5)`'s `P.Key`)
/// left the call as the callee's. The refusal names the carrier as the call holds it.
#[test]
fn a_member_the_call_leaves_unfixed_does_not_read() {
    let ns = "wi_pndtk.unread";
    let sq = "  sort Sq\n    sort P = ?\n    requires Store[C = P]\n    \
              operation tri(c: P, e: P.Val) -> P.Val = e\n    \
              operation other(c: P, e: P.Val) -> P.Val = tri(nil, [])\n  end";
    assert_refused_once(&format!("{ns}.own"), sq, &["tri.return", "`P.Val` does not read at this call"]);
    let kv = "  sort Kv\n    sort C = ?\n    sort Val = ?\n    sort Key = ?\n  end\n  \
              sort Two\n    sort A = ?\n    sort B = ?\n    entity two0\n    provides Kv[C = Self, Val = A, Key = B]\n  end\n  \
              operation kk2[P](c: P, v: P.Val) -> Option[T = P.Key] requires Kv[C = P] = none";
    let refused = format!("{kv}\n  operation main() -> Int64 = List.length([kk2(two0, 5)])");
    assert_refused_once(
        &format!("{ns}.return"),
        &refused,
        &["kk2.return", "`P.Key` does not read at this call", "where `P` is `Two[A = Int64, B = ??_]`"],
    );
    assert_runs(&format!("{ns}.return"), kv, "List.length([kk2[P = Two[A = Int64, B = String]](two0, 5)])", 1);
}

/// A TYPE PARAMETER OPENS ONLY WHERE THE CALL READS IT AND EVERY ARGUMENT WRITTEN AS IT OPENS: a
/// parameter reads a projection off it, every parameter that writes it is written as it whole, and
/// each argument there is a construction leaving a slot free. Found by review of a second version,
/// which opened at any parameter naming a type parameter:
///
/// - read by no projection, an opened argument dropped out of the join that fixes the parameter —
///   `two2(nil, c, cons(h: 1, t: nil), 5)` with `c: cons[T = Int64]` was refused where it runs —
///   and a parameter nothing reads off is the argument as typed: `idx(nil, nil, 5)`'s `X` is the
///   bare `Stk` (opened, the call returned a `Stk[T = ?_]`);
/// - beside an argument that leaves nothing free (`wrap(v: 1)`), the join reads both as typed:
///   `same(nil, wrap(v: 1), 5)` is refused "no common type for `P`", not as an argument mismatch;
/// - written below the top of a parameter's type (`b: Pr[A = P, B = P.Val]`), `P` meets an argument
///   whose bare sort may hold a value: `gt4(nil, pr(a: first(…), b: 5))` read a `Stk` holding a
///   `String` as the `Stk[T = Int64]` `5` fixed, and failed at run time.
#[test]
fn a_type_parameter_opens_only_where_each_argument_written_as_it_opens() {
    let ns = "wi_pndtk.gate";
    let two2 = "  operation two2[X, P](a: X, b: X, p: P, q: P.Val) -> Int64 requires Store[C = P] = 2\n  \
                operation main() -> Int64 =\n    let c: cons[T = Int64] = cons(h: 1, t: nil)\n    \
                two2(nil, c, cons(h: 1, t: nil), 5)";
    let src = program(&format!("{ns}.join"), two2);
    assert_eq!(run_int64(&src, &format!("{ns}.join.main")), Ok(2), "{ns}: two2");
    let idx = "  operation idx[X, P](a: X, c: P, v: P.Val) -> X requires Store[C = P] = a\n  \
               operation main() -> Int64 =\n    let b: Bool = idx(nil, nil, 5)\n    1";
    let errs = load_errors_of(&program(&format!("{ns}.unread"), idx));
    assert_eq!(errs.len(), 1, "{ns}.unread: one refusal: {errs:#?}");
    assert_refused_naming(&errs, &["b.annotation", "expected Bool, got Stk"], ns);
    assert!(!errs[0].contains("got Stk["), "{ns}.unread: `X` is the bare `Stk`: {errs:#?}");
    let same = "  operation same[P](a: P, b: P, v: P.Val) -> Int64 requires Store[C = P] = 1\n  \
                operation main() -> Int64 = same(nil, wrap(v: 1), 5)";
    assert_refused_once(&format!("{ns}.mixed"), same, &["same.type_args", "expected one type for `P`"]);
    let gt4 = "  sort Pr\n    sort A = ?\n    sort B = ?\n    entity pr(a: A, b: B)\n  end\n  \
               operation gt4[P](a: P, b: Pr[A = P, B = P.Val]) -> Int64 requires Store[C = P] = 4\n  \
               operation first[X](h: X, t: Stk[T = X]) -> X = h\n  \
               operation main() -> Int64 = gt4(nil, pr(a: first(cons(h: \"s\", t: nil), cons(h: nil, t: nil)), b: 5))";
    assert_refused_once(&format!("{ns}.below"), gt4, &["gt4.return", "does not read at this call"]);
}

/// A SPEC'S OPERATION READS ITS CARRIER AS TYPED: nothing opens there. Its carrier binders read the
/// receiver as typed, so an opened one was never tied to the member the provision reads: found by
/// review of a second version, `Coll7.first(Coll7.addAll(nil9, 5, []))` returned a `Stk9[T = ?_]`
/// over a stack holding `5` — read as a `String` it loaded and failed at run time, and `… + 1` failed
/// at run time where it runs. The spec's own call reads an unwritten slot through its provision
/// binding, which opens a variable of the call where it needs one (`Store.put(nil, 5)`).
///
/// Kept out by one guard: an operation of a spec with providers opens nothing. The gate no longer
/// keeps it out a second time — it reads `rest: List[T = c.Elem]` off `c: C` as `C.Elem`, the two
/// spellings being one type (kernel-language §8.7; WI-20261127-DAPCN's review of this ticket found
/// `push2[P](c: P, v: c.Val)` refused at `push2(nil, 5)` where `push(nil, 5)` ran,
/// `a_value_path_projection_opens_as_the_written_one_does`). So this row fails with that guard
/// backed out (measured).
#[test]
fn a_spec_operation_reads_its_carrier_as_typed() {
    let ns = "wi_pndtk.spec";
    let coll = "  sort Coll7\n    sort C = ?\n    sort Elem = ?\n    \
                operation addAll(c: C, e: Elem, rest: List[T = c.Elem]) -> C\n    \
                operation first(c: C) -> Elem\n  end\n  \
                sort Stk9\n    sort T = ?\n    entity nil9\n    entity cons9(h: T, t: Stk9[T = T])\n    \
                provides Coll7[C = Self, Elem = T]\n    \
                operation addAll(c: Self, e: T, rest: List[T = T]) -> Self = cons9(h: e, t: c)\n    \
                operation first(c: Self) -> T =\n      match c\n        case cons9(h, t) -> h\n  end";
    assert_runs(ns, coll, "Coll7.first(Coll7.addAll(nil9, 5, [])) + 1", 6);
    let refused = format!(
        "{coll}\n  operation main() -> Int64 =\n    let x = Coll7.first(Coll7.addAll(nil9, 5, []))\n    \
         let s: String = x\n    String.length(s)"
    );
    assert_refused_once(ns, &refused, &["s.annotation", "expected String, got ?_"]);
}

/// CONTROLS, passing either way by design: what a caller holds arrives with its open slot rigid,
/// and stays so — a parameter `x: Stk`, a `let` of `nil`, and a call's result `mkn()` (the callee's
/// existential) are each refused a `5`, as the parent refused them, so the opening never lets a
/// `push` store an `Int64` into a stack of another element. And a written element is read as
/// written.
#[test]
fn what_the_caller_holds_is_not_opened() {
    for (ns, decl, call) in push_kinds("wi_pndtk.held") {
        for (what, decls, want) in [
            ("parameter", format!("  operation f(x: Stk) -> Int64 = {call}(x, 5)"), "expected x.T, got Int64"),
            (
                "let",
                format!("  operation f() -> Int64 =\n    let x = nil\n    {call}(x, 5)"),
                "expected x.T, got Int64",
            ),
            ("result", format!("  operation f() -> Int64 = {call}(mkn(), 5)"), "expected ?T, got Int64"),
        ] {
            assert_refused_once(&format!("{ns}.{what}"), &format!("{decl}\n{decls}"), &[want]);
        }
        assert_runs(&ns, &decl, &format!("{call}(cons(h: 1, t: nil), 5)"), 7);
        let refused = format!("{decl}\n  operation main() -> Int64 = {call}(cons(h: 1, t: nil), \"a\")");
        assert_refused_once(&ns, &refused, &["expected Int64, got String"]);
    }
}
