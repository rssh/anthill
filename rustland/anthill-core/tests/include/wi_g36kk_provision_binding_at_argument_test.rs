//! WI-20261104-G36KK — A PROVISION BINDING A MEMBER TO THE PROVIDER'S OWN PARAMETER IS READ AT
//! THE ARGUMENT'S TYPE.
//!
//! `sort Wrap { sort T = ?  entity wrap(v: T)  provides Storage[C = Wrap, Val = T] … }`: over
//! `g[P](x: P) -> P.Val requires Storage[C = P] = Storage.get(x)`, the call `g(mkw())` with `mkw()
//! -> Wrap[T = Int64]` binds `P` to `Wrap[T = Int64]`, and `P.Val` is `Int64` — the provision's
//! `T` read as the argument's type argument for it, as the spec's own call `Storage.get(mkw())`
//! reads it (WI-593). MEASURED on the parent (9e975a7f5, with the CLI): `main() -> Int64 =
//! g(mkw())` refused "expected Int64, got P.Val", and its row twin (`provides Strm[C = Wrap, E =
//! R]`, `mkw() -> Wrap[T = Int64, R = {Error}]`, `g` declaring `effects {P.E}`) "undeclared effect:
//! P.E" under `effects {Error}`; `k[P](x: P, s: P.Val) requires Storage[C = P]` took `k(mkw(),
//! "a")` and ran it, the parameter left the neutral; and `app(g, mkw())` refused "got Storage[C =
//! Wrap[T = Int64]].Val". Every reader of a projection off a parameter asked for a BARE sort
//! (`extract_sort_ref_sym`), and an applied one was no carrier to it.
//!
//! What it took, each read where the projection is read:
//!
//! - **The carrier, bare or applied** (`sort_functor_of_view`): an operation's parameter
//!   (`ground_rigid_projection_if_concrete`), a sort's (`ground_sort_param_projection`), a
//!   function value's instance member (`instance_member_carrier`), and the call's refusal of a
//!   member it cannot read (`UnreadProjection::find`).
//! - **The carrier's own provision that answers the argument** (`own_provision_member_at`), first
//!   in each of the three readers: one whose carrier binding the argument's type meets — bare,
//!   `Self`, or at that application — where no witness answers there too.
//! - **Its binding at the argument's type arguments** (`binding_at_receiver_arguments`): whatever
//!   the argument writes — a type, the caller's `Q`, a projection off it, the unknown a bare
//!   `Wrap`'s type opened — and a higher-kinded parameter's constructor (`G[T = Int64]` at `Wrap[G =
//!   Option]`). Not a placeholder (`?_`), a variable the provision wrote, or a parameter the argument
//!   writes nothing for: the member is unread there.
//! - **Otherwise the provisions answering the instance** (`member_through_lending_requirement`, as
//!   before), where a placeholder is no type (`goal_member`).
//!
//! An argument whose type leaves `T` open reads as the unknown its type opened, as the spec's own
//! call reads it — decided with the user 2026-11-30, where the ticket predicted an
//! `UnreadProjection` refusal: `g(x)` reads as `Storage.get(x)` there.
//!
//! /code-review (max) found the first version's reading unsound in several shapes, each now a row
//! here: an own provision read at an application it was not written for; one read where a witness
//! answers the call; a provision's own variable, a placeholder, a namesake sort and an applied
//! higher-kinded parameter (which overflowed the typer's stack) read as the member; and a
//! projection, a variable or a recursion's own `P.Val` in the argument taken for no type.
//!
//! ## Back-outs, one at a time
//!
//! Measured on the final tree over this file's 19 rows and the four suites the change reads
//! through (`wi_g5fk3`, `wi_jgw88`, `wi_qgvb1`, `wi_dnx0e`, `wi_95s43`; 86 rows). Each fails the
//! rows of this file named, and none of those suites'. Items 1, 5, 10 and 13 name the unfixed row,
//! whose verdicts WI-20261130-PNDTK moved: the counts are measured again on that ticket's tree, and
//! what this ticket's tree measured is said beside them.
//!
//! 1. **An operation's parameter read at a bare sort alone** (`ground_rigid_projection_if_concrete`
//!    back to `extract_sort_ref_sym`): 14 — every row through `g[P]` but the unread, witness and
//!    provision-variable rows and the control, refused "does not read at this call" or "got P.Val"
//!    where they run (13 on this ticket's tree, the unfixed row refused either way).
//! 2. **An own provision read at every application** (no meeting of its carrier binding):
//!    [`a_provision_is_read_only_at_the_application_it_answers`] — the lone provision at `Wrap[T =
//!    Int64]` read at `Wrap[T = String]`, refused only by the requirement's check.
//! 3. **An own provision read beside a witness**: [`a_witness_beside_the_own_provision_leaves_the_member_unread`].
//! 4. **The binding read as written** (no substitution at the argument): 9, and the higher-kinded
//!    row OVERFLOWS THE STACK (the test binary aborts; measured with that row skipped) —
//!    `g(mks())` loads under `-> Int64`, the provider's declaration-wide `T` unifying with `Int64`.
//! 5. **A placeholder argument read**: none of this file's rows since WI-20261130-PNDTK, whose call
//!    opens a constructed argument's placeholder before the walk reads it; that ticket's
//!    `a_member_the_call_leaves_unfixed_does_not_read`, `a_slot_the_callee_reaches_is_left_to_it`
//!    and `what_the_call_leaves_unfixed_closes_back` fail instead (a slot its call leaves unfixed
//!    closes back to a placeholder, which this filter reads as unread). On this ticket's tree, the
//!    unfixed row.
//! 6. **A provision's own variables read**: [`a_provisions_own_variable_is_no_type_at_the_call`].
//! 7. **A higher-kinded parameter left as written**: [`a_higher_kinded_parameter_is_the_arguments_constructor`]
//!    overflows the stack; with it skipped, nothing else fails.
//! 8. **A sort's parameter read at a bare sort alone** (`ground_sort_param_projection`): 10 — the
//!    rows through `Sp`.
//! 9. **The sort's own provision not read first**: 5 — through `Sp`, the caller's own parameter and
//!    row, a projection argument and both open rows: the provisions answering the instance read
//!    only a type with no parameter in it.
//! 10. **A placeholder read through the requirement** (`goal_member`): as item 5 — since
//!     WI-20261130-PNDTK its three rows there; on this ticket's tree, the unfixed row.
//! 11. **A function value's carrier read at a bare sort alone** (`instance_member_carrier`): both
//!     function-value rows.
//! 12. **A function value's own provision not read first**:
//!     [`a_function_value_reads_the_member_at_the_argument`] at `wrap(v: y)`, `y: Q.Val`.
//! 13. **The unread check at a bare sort alone** (`UnreadProjection::find`): 4 — the unread,
//!     application, provision-variable and witness rows, each then refused only later, by the
//!     requirement's check, or not at all (5 on this ticket's tree, the unfixed row too).
//! 14. **A read counted as unread** (no grounding in `find`): the recursion in
//!     [`a_projection_off_the_callers_parameter_is_read_as_the_argument_writes_it`].
//! 15. **A namesake taken for the parameter** (`typaram_ref_vid`):
//!     [`a_sort_named_like_the_carriers_parameter_is_that_sort`].
//! 16. **A variable matched by name** (`typaram_ref_vid`): the `?T` half of
//!     [`a_provisions_own_variable_is_no_type_at_the_call`].
//! 17. **No "nothing provides"** (`why_unread`): [`a_member_no_one_provision_names_at_the_argument_is_refused`].
//!
//! Pass under every back-out, by design: [`a_carrier_with_no_parameter_and_the_direct_call_read_as_before`],
//! and the halves of rows that are the parent's verdict — the direct calls (`Storage.get(mkb())`
//! refused, `Store.put(nil, 5)` running), the unused open result, the refusals at `Mem`.
//!
//! NOT HERE, measured: an argument whose type writes nothing for the parameter (`nil`, a bare
//! `Stk`) or writes a placeholder (`wrap(v: [])`) left the member unread, where the parent took
//! the provider's declaration-wide variable or the neutral: `push(nil, 5)` was refused while
//! `Store.put(nil, 5)` ran — the spec's call opens a variable of the call there, which the walk
//! that reads a projection cannot mint. WI-20261130-PNDTK opens it where the call reads its
//! arguments, and both run (`wi_pndtk_open_slot_at_argument_test`). An explicit selection beside an
//! own provision that names the member otherwise is refused, not read off the selected provision.

use crate::common::{assert_refused_naming, load_errors_of, run_int64};

/// `Storage` — a spec with a carrier `C` and a member `Val` — and `Wrap`, a sort with a parameter
/// `T` and an `entity wrap(v: T)`, then `wrap_body`; beside `mkw()` at `Wrap[T = Int64]`, `mks()`
/// at `Wrap[T = String]`, `mkb()` at a bare `Wrap`, and `decls`.
fn wrap_program(ns: &str, wrap_body: &str, decls: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{Int64, String}}
  sort Storage
    sort C = ?
    sort Val = ?
    operation get(s: C) -> Val
  end
  sort Wrap
    sort T = ?
    entity wrap(v: T)
    {wrap_body}
  end
  operation mkw() -> Wrap[T = Int64] = wrap(v: 1)
  operation mks() -> Wrap[T = String] = wrap(v: "a")
  operation mkb() -> Wrap = wrap(v: 1)
{decls}
end
"#
    )
}

/// [`wrap_program`] with `Wrap` providing `Storage` by `provides` (`Val` bound to `T`), its `get`
/// the value it holds.
fn storage_program(ns: &str, provides: &str, decls: &str) -> String {
    wrap_program(ns, &format!("{provides}\n    operation get(s: Self) -> T = s.v"), decls)
}

/// `decls` alone in `ns`, for a row that declares its own sorts.
fn own_program(ns: &str, decls: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{Int64, String, Bool, Error, Option}}
  import anthill.prelude.Option.{{some, none}}
{decls}
end
"#
    )
}

/// The provision as the ticket writes it: the carrier's bare name, any `Wrap`.
const AT_ANY_WRAP: &str = "provides Storage[C = Wrap, Val = T]";
/// The provision at this instance (`Self` is `Wrap[T = T]`).
const AT_SELF: &str = "provides Storage[C = Self, Val = T]";

/// `Strm` — a spec with a carrier `C` and a row `E` its operation raises — and `Wrap`, a sort with
/// a parameter `T` and a row `R` that provides it with `E` bound to `R`; beside `mke()` at `Wrap[T
/// = Int64, R = {Error}]`, `mkp()` at `R = {}`, `mkb()` at a bare `Wrap`, and `decls`.
fn strm_program(ns: &str, decls: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{Int64, String, Error}}
  sort Strm
    sort C = ?
    effects E = ?
    operation step(s: C) -> Int64 effects {{E}}
  end
  sort Wrap
    sort T = ?
    effects R = ?
    entity wrap(v: Int64)
    provides Strm[C = Wrap, E = R]
    operation step(s: Self) -> Int64 effects {{R}} = s.v
  end
  operation mke() -> Wrap[T = Int64, R = {{Error}}] = wrap(v: 7)
  operation mkp() -> Wrap[T = Int64, R = {{}}] = wrap(v: 5)
  operation mkb() -> Wrap = wrap(v: 3)
{decls}
end
"#
    )
}

/// `g(params) tail = body` under `requires spec[C = P]` — written on the operation `g[P]` itself
/// and on a sort `Sp` whose parameter `P` the clause bounds; each with the name a call writes.
fn both_clause_kinds(
    ns: &str,
    spec: &str,
    params: &str,
    tail: &str,
    body: &str,
) -> [(String, String, &'static str); 2] {
    [
        (
            format!("{ns}.op"),
            format!("  operation g[P]({params}) {tail} requires {spec}[C = P] = {body}"),
            "g",
        ),
        (
            format!("{ns}.sort"),
            format!(
                "  sort Sp\n    sort P = ?\n    requires {spec}[C = P]\n    \
                 operation g({params}) {tail} = {body}\n  end"
            ),
            "Sp.g",
        ),
    ]
}

/// `src` is refused once, naming each of `expected`.
#[track_caller]
fn assert_refused_once(src: &str, expected: &[&str], why: &str) {
    let errs = load_errors_of(src);
    assert_eq!(errs.len(), 1, "{why}: one refusal: {errs:#?}");
    assert_refused_naming(&errs, expected, why);
}

/// `P.Val` at `Wrap[T = Int64]` is `Int64`: `g(mkw())` runs to 1 under `-> Int64` — the
/// requirement on the operation and on a sort, the provision at any `Wrap` and at `Self`, and the
/// result written `P.Val` and `x.Val` (WI-20261103-G5FK3: one type). The parent refused each,
/// "type mismatch in main.return (op-return): expected Int64, got P.Val".
#[test]
fn a_member_bound_to_the_providers_parameter_is_the_arguments_type_argument() {
    for (spelling, provides) in [("any", AT_ANY_WRAP), ("self", AT_SELF)] {
        for ret in ["P.Val", "x.Val"] {
            let tag = if ret == "P.Val" { "p" } else { "x" };
            let ns = format!("wi_g36kk.reads.{spelling}.{tag}");
            for (ns, decl, call) in
                both_clause_kinds(&ns, "Storage", "x: P", &format!("-> {ret}"), "Storage.get(x)")
            {
                let main = format!("  operation main() -> Int64 = {call}(mkw())");
                let src = storage_program(&ns, provides, &format!("{decl}\n{main}"));
                assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(1), "{ns}");
            }
        }
    }
}

/// The member is the type argument of THE argument, not of the declaration: at `mks()` it is
/// `String` — refused under `-> Int64` naming `String`, and taken by a `String` annotation.
#[test]
fn the_member_is_read_at_each_argument() {
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.each", "Storage", "x: P", "-> P.Val", "Storage.get(x)")
    {
        let refused = format!("  operation main() -> Int64 = {call}(mks())");
        assert_refused_once(
            &storage_program(&ns, AT_ANY_WRAP, &format!("{decl}\n{refused}")),
            &["main.return", "expected Int64, got String"],
            &ns,
        );
        let annotated =
            format!("  operation main() -> Int64 =\n    let s: String = {call}(mks())\n    7");
        let src = storage_program(&ns, AT_ANY_WRAP, &format!("{decl}\n{annotated}"));
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(7), "{ns}: a String");
    }
}

/// A parameter typed by the member takes the argument's type there: `g(mkw(), 41)` runs to 41,
/// and `g(mkw(), "a")` is refused at `s`. The parent LOADED the second and ran it — the parameter
/// was left the neutral `P.Val`, which took the `String` (MEASURED).
#[test]
fn a_parameter_typed_by_the_member_takes_the_arguments_type() {
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.param", "Storage", "x: P, s: P.Val", "-> P.Val", "s")
    {
        let main = format!("  operation main() -> Int64 = {call}(mkw(), 41)");
        let src = storage_program(&ns, AT_ANY_WRAP, &format!("{decl}\n{main}"));
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(41), "{ns}");
        let refused = format!("  operation main() -> Int64 = {call}(mkw(), \"a\")");
        assert_refused_once(
            &storage_program(&ns, AT_ANY_WRAP, &format!("{decl}\n{refused}")),
            &["g.s (op-arg)", "expected Int64, got String"],
            &ns,
        );
    }
}

/// A caller passing an argument typed at its OWN parameter reads the member as that parameter:
/// `h[Q](w: Wrap[T = Q]) -> Q = g(w)` loads, and `h(mkw())` runs to 1 — as `Storage.get(w)` does
/// there. Through the sort's requirement the parent refused it "expected ?Q, got P.Val", the read
/// taking the caller's rigid `Q` for no type.
#[test]
fn a_caller_passing_its_own_parameter_reads_it() {
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.caller", "Storage", "x: P", "-> P.Val", "Storage.get(x)")
    {
        let decls = format!(
            "{decl}\n  operation h[Q](w: Wrap[T = Q]) -> Q = {call}(w)\n  \
             operation main() -> Int64 = h(mkw())"
        );
        let src = storage_program(&ns, AT_ANY_WRAP, &decls);
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(1), "{ns}");
    }
}

/// An argument typed at a projection off the caller's own parameter (`wrap(v: y)` with `y: Q.Val`,
/// so `Wrap[T = Q.Val]`) reads `P.Val` as that projection, as `Storage.get` reads it there: `h` runs
/// to 3, and so does polymorphic recursion, whose argument writes the callee's own `P.Val` back
/// (`g2(n + 1, wrap(v: y), y)` in `g2`). Found by review: a projection was taken for no type there,
/// and the call refused "`P.Val` does not read at this call … write it in the requirement"; the
/// recursion's own `P.Val`, read back, was taken for an unread one.
#[test]
fn a_projection_off_the_callers_parameter_is_read_as_the_argument_writes_it() {
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.projarg", "Storage", "x: P, s: P.Val", "-> Int64", "3")
    {
        let decls = format!(
            "{decl}\n  operation h[Q](x: Q, y: Q.Val) -> Int64 requires Storage[C = Q] = \
             {call}(wrap(v: y), y)\n  operation main() -> Int64 = h(mkw(), 6)"
        );
        let src = storage_program(&ns, AT_ANY_WRAP, &decls);
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(3), "{ns}");
    }
    let ns = "wi_g36kk.projarg.recursion";
    let decls = "  operation g2[P](n: Int64, x: P, y: P.Val) -> Int64 requires Storage[C = P] =
    if n > 2 then n else g2(n + 1, wrap(v: y), y)
  operation main() -> Int64 = g2(0, mkw(), 5)";
    let src = storage_program(ns, AT_ANY_WRAP, decls);
    assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(3), "{ns}");
}

/// `g` as a function value is read at the argument too: `app(g, mkw())` runs to 1, the instance
/// member `Storage[C = ?p].Val` read at `?p := Wrap[T = Int64]`. The parent refused it, "expected
/// Int64, got Storage[C = Wrap[T = Int64]].Val". At an argument typed by a projection off the
/// caller's parameter (`wrap(v: y)`, `y: Q.Val`) the value's member is that projection, read off
/// `Wrap`'s own provision as a call reads it, where the provisions answering the instance read
/// only a type with no parameter in it.
#[test]
fn a_function_value_reads_the_member_at_the_argument() {
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.value", "Storage", "x: P", "-> P.Val", "Storage.get(x)")
    {
        let decls = format!(
            "{decl}\n  operation app[A, B](f: (x: A) -> B, a: A) -> B = f(a)\n  \
             operation main() -> Int64 = app({call}, mkw())\n  \
             operation h[Q](x: Q, y: Q.Val) -> Q.Val requires Storage[C = Q] = \
             app({call}, wrap(v: y))\n  operation mainProj() -> Int64 = h(mkw(), 6)"
        );
        let src = storage_program(&ns, AT_ANY_WRAP, &decls);
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(1), "{ns}");
        assert_eq!(run_int64(&src, &format!("{ns}.mainProj")), Ok(6), "{ns}: at Q.Val");
    }
}

/// An argument whose type leaves `T` open — a bare `Wrap` — has the unknown its type opened for
/// `T` (kernel-language §8.1: a call's result opens a slot it leaves open), and `P.Val` is that
/// unknown, as `Storage.get(mkb())` reads it there: refused where `Int64` is asked, "got ?T", and
/// accepted where nothing asks for it (decided with the user 2026-11-30, over the ticket's
/// predicted `UnreadProjection` refusal). Two halves pass either way by design: the direct call's
/// refusal, the parent's too; and the unused result, which the parent accepted as the neutral —
/// it pins that the unknown is accepted where nothing asks, against the predicted refusal.
#[test]
fn an_argument_leaving_the_parameter_open_reads_as_the_unknown_it_opened() {
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.open", "Storage", "x: P", "-> P.Val", "Storage.get(x)")
    {
        for (what, callee) in [("the projection", call), ("the direct call", "Storage.get")] {
            let refused = format!("  operation main() -> Int64 = {callee}(mkb())");
            assert_refused_once(
                &storage_program(&ns, AT_ANY_WRAP, &format!("{decl}\n{refused}")),
                &["main.return", "expected Int64, got ?T"],
                &format!("{ns}: {what}"),
            );
        }
        let unused = format!("  operation main() -> Int64 =\n    let y = {call}(mkb())\n    0");
        let src = storage_program(&ns, AT_ANY_WRAP, &format!("{decl}\n{unused}"));
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(0), "{ns}: unused");
    }
}

/// `Wrap`'s own provision written at `Wrap[T = Int64]` answers that application and no other:
/// `P.Val` at `Wrap[T = String]` is what answers THERE — a second own provision, or a witness —
/// `String`, as `Storage.get(mks())` reads it. Found by review: the carrier's merged own view was
/// read at every application, so `main() -> Int64 = g(mks())` LOADED and failed at run time, and
/// the correct `let s: String = g(mks())` was refused.
#[test]
fn a_provision_is_read_only_at_the_application_it_answers() {
    let two = "provides Storage[C = Wrap[T = Int64], Val = Int64, get = Wrap.geti]
    provides Storage[C = Wrap[T = String], Val = String, get = Wrap.gets]
    operation geti(s: Wrap[T = Int64]) -> Int64 = s.v
    operation gets(s: Wrap[T = String]) -> String = s.v";
    let own_at_int = "provides Storage[C = Wrap[T = Int64], Val = Int64]
    operation get(s: Wrap[T = Int64]) -> Int64 = s.v";
    let witness_at_string = "  sort WS
    provides Storage[C = Wrap[T = String], Val = String]
    operation get(s: Wrap[T = String]) -> String = s.v
  end";
    for (spelling, wrap_body, witness) in
        [("two", two, ""), ("witness", own_at_int, witness_at_string)]
    {
        for (ns, decl, call) in both_clause_kinds(
            &format!("wi_g36kk.application.{spelling}"),
            "Storage",
            "x: P",
            "-> P.Val",
            "Storage.get(x)",
        ) {
            let mains = format!(
                "{witness}\n{decl}\n  operation main() -> Int64 = {call}(mkw())\n  \
                 operation mainS() -> Int64 =\n    let s: String = {call}(mks())\n    7"
            );
            let src = wrap_program(&ns, wrap_body, &mains);
            assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(1), "{ns}: at Int64");
            assert_eq!(run_int64(&src, &format!("{ns}.mainS")), Ok(7), "{ns}: at String");
            let refused = format!("{witness}\n{decl}\n  operation main() -> Int64 = {call}(mks())");
            assert_refused_once(
                &wrap_program(&ns, wrap_body, &refused),
                &["main.return", "expected Int64, got String"],
                &ns,
            );
        }
    }
    // Alone, the provision at `Wrap[T = Int64]` answers nothing at `Wrap[T = String]`: the member
    // does not read there, and the call is refused naming it — read at every application, the
    // provision's `Int64` was taken there, and only the requirement's check refused the call.
    for (ns, decl, call) in both_clause_kinds(
        "wi_g36kk.application.alone",
        "Storage",
        "x: P, s: P.Val",
        "-> Int64",
        "3",
    ) {
        let main = format!("{decl}\n  operation main() -> Int64 = {call}(mks(), 5)");
        assert_refused_once(
            &wrap_program(&ns, own_at_int, &main),
            &["`P.Val` does not read at this call", "where `P` is `Wrap[T = String]`"],
            &ns,
        );
    }
    // The row twin: a pure caller is held to the row of the provision that answers, and an
    // `Error` no longer escapes it at run time.
    let ns = "wi_g36kk.application.row";
    let decls = "  sort Strm
    sort C = ?
    effects E = ?
    operation step(s: C) -> Int64 effects {E}
  end
  sort Wrap
    sort T = ?
    entity wrap(v: Int64)
    provides Strm[C = Wrap[T = Int64], E = {}]
    operation step(s: Wrap[T = Int64]) -> Int64 = s.v
  end
  sort WE
    provides Strm[C = Wrap[T = String], E = {Error}]
    operation step(s: Wrap[T = String]) -> Int64 effects {Error} = 3
  end
  operation mkws() -> Wrap[T = String] = wrap(v: 3)
  operation g[P](x: P) -> Int64 effects {P.E} requires Strm[C = P] = Strm.step(x)";
    let src = own_program(ns, &format!("{decls}\n  operation main() -> Int64 effects {{Error}} = g(mkws())"));
    assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(3), "{ns}");
    assert_refused_once(
        &own_program(ns, &format!("{decls}\n  operation main() -> Int64 = g(mkws())")),
        &["main.effects", "undeclared effect: Error"],
        ns,
    );
}

/// Where a witness answers the argument's type beside the carrier's own provision, which of them
/// the call's dictionary comes from is the call's to say — a selection, or a requirement of the
/// caller's — and where they name the member apart it is read off neither: `k(mkw(), 5)` and
/// `k[Storage = W2](mkw(), "s")` are refused naming the projection. Found by review: the own
/// provision was read whatever the call selected, so `g[Storage = W2](mkw()) + 1` loaded and failed
/// at run time (and at a bare carrier before this change too).
#[test]
fn a_witness_beside_the_own_provision_leaves_the_member_unread() {
    let w2 = "  sort W2
    provides Storage[C = Wrap[T = Int64], Val = String]
    operation get(s: Wrap[T = Int64]) -> String = \"oops\"
  end";
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.witness", "Storage", "x: P, s: P.Val", "-> Int64", "3")
    {
        for (tag, args) in [("plain", "(mkw(), 5)"), ("selected", "[Storage = W2](mkw(), \"s\")")] {
            if tag == "selected" && call == "Sp.g" {
                continue;
            }
            let main = format!("{w2}\n{decl}\n  operation main() -> Int64 = {call}{args}");
            assert_refused_once(
                &storage_program(&ns, AT_ANY_WRAP, &main),
                &["`P.Val` does not read at this call"],
                &format!("{ns}: {tag}"),
            );
        }
    }
}

/// What an argument's type leaves UNFIXED is never read as a type that fixes nothing — sound where
/// the parent's reading was not:
///
/// - a placeholder (`box(v: "a")` leaves `Box`'s `F` as `?_`, compatible with anything): read as a
///   type, `let y: Bool = kr(box(v: "a"), "s")` loaded and failed at run time (found by review);
/// - a parameter the argument's type does not write at all (`nil`, a bare `Stk`): the parent read
///   the provider's declaration-wide `T` there, which unified with whatever the call met it with.
///
/// This ticket refused both as unread. Since WI-20261130-PNDTK the call opens each as a variable of
/// the call (kernel-language §8.1), one type which the arguments fix: `kr(box(v: "a"), "s")` is a
/// `String`, refused where the `Bool` is asked, and `push(nil, 5)` runs, as the spec's own
/// `Store.put(nil, 5)` does — the control. Its rows are `wi_pndtk_open_slot_at_argument_test`'s.
#[test]
fn what_an_argument_leaves_unfixed_is_one_type_of_the_call() {
    let ns = "wi_g36kk.unfixed.placeholder";
    let decls = "  sort Store
    sort C = ?
    sort Val = ?
    operation put(s: C, v: Val) -> Int64 = 3
  end
  sort Box
    sort E = ?
    sort F = ?
    entity box(v: E)
    provides Store[C = Box, Val = F]
  end
  operation kr[P](x: P, s: P.Val) -> P.Val requires Store[C = P] = s
  operation main() -> Int64 =
    let y: Bool = kr(box(v: \"a\"), \"s\")
    if y then 1 else 2";
    assert_refused_once(&own_program(ns, decls), &["y.annotation", "expected Bool, got String"], ns);
    let ns = "wi_g36kk.unfixed.bare";
    let decls = "  sort Store
    sort C = ?
    sort Val = ?
    operation put(s: C, v: Val) -> Int64
  end
  sort Stk
    sort T = ?
    entity nil
    entity cons(h: T, t: Stk[T = T])
    provides Store[C = Stk, Val = T]
    operation put(s: Self, v: T) -> Int64 = 7
  end
  operation push[P](c: P, v: P.Val) -> Int64 requires Store[C = P] = Store.put(c, v)";
    for (what, main) in [("direct", "Store.put(nil, 5)"), ("projection", "push(nil, 5)")] {
        let src = own_program(ns, &format!("{decls}\n  operation main() -> Int64 = {main}"));
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(7), "{ns}: {what}");
    }
}

/// A variable a provision writes is the provision's — one for every call — and never the receiver's
/// argument: `Storage[C = Wrap[T = Box[V = ?e]], Val = ?e]` names no one type at a call, and `k(mks(),
/// 5)` is refused naming the projection; a `?T` named like `Wrap`'s parameter is no more `T`. Found
/// by review: read as written, `?e` unified with anything (`g(mks()) + 1` loaded and failed at run
/// time), and `?T` was taken for the receiver's `T` by its name.
#[test]
fn a_provisions_own_variable_is_no_type_at_the_call() {
    for var in ["e", "T"] {
        let ns = format!("wi_g36kk.provvar.{var}");
        let decls = format!(
            "  sort Storage
    sort C = ?
    sort Val = ?
    operation get(s: C) -> Val
  end
  sort Box
    sort V = ?
    entity box(v: V)
  end
  sort Wrap
    sort T = ?
    entity wrap(v: T)
    provides Storage[C = Wrap[T = Box[V = ?{var}]], Val = ?{var}, get = Wrap.gete]
    operation gete[E](s: Wrap[T = Box[V = E]]) -> E = s.v.v
  end
  operation mks() -> Wrap[T = Box[V = String]] = wrap(v: box(v: \"s\"))
  operation k[P](x: P, s: P.Val) -> Int64 requires Storage[C = P] = 3
  operation main() -> Int64 = k(mks(), 5)"
        );
        assert_refused_once(&own_program(&ns, &decls), &["`P.Val` does not read at this call"], &ns);
    }
}

/// A sort that only shares a parameter's short name is that sort: `Wrap`'s own `Key` beside a
/// namespace's `sort Key`, `Val = ns.Key` is the sort at every argument. Found by review: taken for
/// `Wrap`'s parameter, `let a: Int64 = g(mkw())` over `mkw() -> Wrap[Key = Int64]` loaded and failed
/// at run time, and the correct `let a: ns.Key = g(mkw())` was refused.
#[test]
fn a_sort_named_like_the_carriers_parameter_is_that_sort() {
    let ns = "wi_g36kk.namesake";
    let decls = |main: &str| {
        format!(
            "  sort Key
    entity kk
  end
  sort Storage
    sort C = ?
    sort Val = ?
    operation get(s: C) -> Val
  end
  sort Wrap
    sort Key = ?
    entity wrap(v: Key)
    provides Storage[C = Wrap, Val = {ns}.Key]
    operation get(s: Self) -> {ns}.Key = kk
  end
  operation mkw() -> Wrap[Key = Int64] = wrap(v: 1)
  operation g[P](x: P) -> P.Val requires Storage[C = P] = Storage.get(x)
{main}"
        )
    };
    let runs = decls(&format!("  operation main() -> Int64 =\n    let a: {ns}.Key = g(mkw())\n    7"));
    assert_eq!(run_int64(&own_program(ns, &runs), &format!("{ns}.main")), Ok(7), "{ns}");
    assert_refused_once(
        &own_program(ns, &decls("  operation main() -> Int64 =\n    let a: Int64 = g(mkw())\n    a + 1")),
        &["a.annotation", "expected Int64, got Key"],
        ns,
    );
}

/// A higher-kinded parameter of the carrier applied in the binding (`Val = G[T = Int64]`) is the
/// argument's constructor for it at those arguments: `Option[T = Int64]` at `Wrap[G = Option]`, so
/// `h(mkw(), some(1))` reads as an `Option[T = Int64]`, and a `"s"` there is refused. Found by review:
/// kept as written it was the declaration's `G`, and checked inside the sort declaring `G` the typer
/// recursed until its stack overflowed. The spec declares no operation: a member typed by an
/// applied higher-kinded parameter does not fit one (a check of its own).
#[test]
fn a_higher_kinded_parameter_is_the_arguments_constructor() {
    let ns = "wi_g36kk.higher_kinded";
    let decls = |main: &str| {
        format!(
            "  sort Storage
    sort C = ?
    sort Val = ?
  end
  operation k[P](x: P, s: P.Val) -> Int64 requires Storage[C = P] = 3
  operation h[P](x: P, s: P.Val) -> P.Val requires Storage[C = P] = s
  sort Wrap[G[T]]
    entity wrap(v: G[T = Int64])
    provides Storage[C = Wrap, Val = G[T = Int64]]
    operation inside(s: Self) -> Int64 = k(mkw(), some(1))
  end
  operation mkw() -> Wrap[G = Option] = wrap(v: some(1))
{main}"
        )
    };
    let runs = decls(
        "  operation main() -> Int64 =\n    let y: Option[T = Int64] = h(mkw(), some(1))\n    \
         Wrap.inside(mkw()) + 4",
    );
    assert_eq!(run_int64(&own_program(ns, &runs), &format!("{ns}.main")), Ok(7), "{ns}");
    assert_refused_once(
        &own_program(ns, &decls("  operation main() -> Int64 = k(mkw(), \"s\")")),
        &["k.s (op-arg)", "expected Option[T = Int64], got String"],
        ns,
    );
}

/// Where no one provision names the member at the argument's type — two witnesses provide
/// `Storage` at `Wrap[T = Int64]`, one at `Val = Int64` and one at `Val = String` — the call is
/// refused naming the projection, at an applied carrier as at a sort with no parameter (`Mem`,
/// the control: the parent's refusal). Where nothing provides `Storage` there at all, the refusal
/// says so rather than send the reader to write the member into the requirement (found by review;
/// it now also names an applied carrier by its type, `Wrap[T = Int64]`).
#[test]
fn a_member_no_one_provision_names_at_the_argument_is_refused() {
    let witnesses = r#"
  sort Mem
    entity mem
  end
  sort W1
    provides Storage[C = Wrap[T = Int64], Val = Int64]
    operation get(s: Wrap[T = Int64]) -> Int64 = 1
  end
  sort W2
    provides Storage[C = Wrap[T = Int64], Val = String]
    operation get(s: Wrap[T = Int64]) -> String = "a"
  end
  sort M1
    provides Storage[C = Mem, Val = Int64]
    operation get(s: Mem) -> Int64 = 1
  end
  sort M2
    provides Storage[C = Mem, Val = String]
    operation get(s: Mem) -> String = "a"
  end"#;
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.unread", "Storage", "x: P, s: P.Val", "-> Int64", "3")
    {
        for arg in ["mkw()", "mem"] {
            let main = format!("  operation main() -> Int64 = {call}({arg}, 5)");
            assert_refused_once(
                &storage_program(&ns, "", &format!("{witnesses}\n{decl}\n{main}")),
                &["`P.Val` does not read at this call", "leaves `Val` unwritten"],
                &format!("{ns}: at {arg}"),
            );
        }
        let none = format!(
            "  sort Foo\n    sort T = ?\n    entity foo(v: T)\n  end\n{decl}\n  \
             operation main() -> Int64 = {call}(foo(v: 1), 5)"
        );
        assert_refused_once(
            &storage_program(&ns, "", &none),
            &["`P.Val` does not read at this call", "nothing provides"],
            &format!("{ns}: nothing provides"),
        );
    }
}

/// THE ROW TWIN. `effects {P.E}` at `Wrap[R = {Error}]` is `{Error}`: `g(mke())` runs under
/// `effects {Error}`, and is refused under no row naming `Error`; at `R = {}` it runs under none.
/// The parent refused the first, "undeclared effect: P.E".
#[test]
fn a_row_bound_to_the_providers_parameter_is_the_arguments_row() {
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.row", "Strm", "x: P", "-> Int64 effects {P.E}", "Strm.step(x)")
    {
        let mains = format!(
            "  operation main() -> Int64 effects {{Error}} = {call}(mke()) * 6\n  \
             operation mainPure() -> Int64 = {call}(mkp())"
        );
        let src = strm_program(&ns, &format!("{decl}\n{mains}"));
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(42), "{ns}: at {{Error}}");
        assert_eq!(run_int64(&src, &format!("{ns}.mainPure")), Ok(5), "{ns}: at {{}}");
        let refused = format!("  operation main() -> Int64 = {call}(mke())");
        assert_refused_once(
            &strm_program(&ns, &format!("{decl}\n{refused}")),
            &["main.effects", "expected declared: [], got undeclared effect: Error"],
            &ns,
        );
    }
}

/// A bare `Wrap`'s row is the unknown its type opened for `R`, and `{P.E}` is that row: no
/// declared row covers it, so `g(mkb())` under `effects {Error}` is refused naming it.
#[test]
fn a_row_left_open_by_the_argument_is_the_unknown_it_opened() {
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.rowopen", "Strm", "x: P", "-> Int64 effects {P.E}", "Strm.step(x)")
    {
        let main = format!("  operation main() -> Int64 effects {{Error}} = {call}(mkb())");
        assert_refused_once(
            &strm_program(&ns, &format!("{decl}\n{main}")),
            &["main.effects", "undeclared effect: ?R"],
            &ns,
        );
    }
}

/// A caller passing a row of its own reads `P.E` as that row: `h[Q](w: Wrap[R = Q]) -> Int64
/// effects {Q} = g(w)` loads and `h(mke())` runs under `effects {Error}`; `h` declaring no row is
/// refused naming `Q`.
#[test]
fn a_caller_passing_its_own_row_reads_it() {
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.rowcaller", "Strm", "x: P", "-> Int64 effects {P.E}", "Strm.step(x)")
    {
        let decls = format!(
            "{decl}\n  operation h[Q](w: Wrap[R = Q]) -> Int64 effects {{Q}} = {call}(w)\n  \
             operation main() -> Int64 effects {{Error}} = h(mke())"
        );
        let src = strm_program(&ns, &decls);
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(7), "{ns}");
        let undeclared = format!(
            "{decl}\n  operation h[Q](w: Wrap[R = Q]) -> Int64 = {call}(w)\n  \
             operation main() -> Int64 effects {{Error}} = h(mke())"
        );
        assert_refused_once(
            &strm_program(&ns, &undeclared),
            &["h.effects", "expected declared: [], got undeclared effect: ?Q"],
            &ns,
        );
    }
}

/// `g` as a function value carries the row read at the argument: `app(g, mke())`, `app`'s
/// callback raising `Error`, runs; and a slot admitting no row (`app0`) takes `g` at `mkp()`'s
/// `{}` and refuses it at `mke()`'s `{Error}` — the control that the row is read, not dropped,
/// which the `@ {Error}` slot alone could not tell (it admits a pure callback too).
#[test]
fn a_function_values_row_is_read_at_the_argument() {
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.rowvalue", "Strm", "x: P", "-> Int64 effects {P.E}", "Strm.step(x)")
    {
        let decls = format!(
            "{decl}\n  operation app[A, B](f: (x: A) -> B @ {{Error}}, a: A) -> B effects {{Error}} \
             = f(a)\n  operation app0[A, B](f: (x: A) -> B, a: A) -> B = f(a)\n  \
             operation main() -> Int64 effects {{Error}} = app({call}, mke())\n  \
             operation mainPure() -> Int64 = app0({call}, mkp())"
        );
        let src = strm_program(&ns, &decls);
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(7), "{ns}");
        assert_eq!(run_int64(&src, &format!("{ns}.mainPure")), Ok(5), "{ns}: pure");
        let refused = format!(
            "{decl}\n  operation app0[A, B](f: (x: A) -> B, a: A) -> B = f(a)\n  \
             operation main() -> Int64 effects {{Error}} = app0({call}, mke())"
        );
        assert_refused_once(&strm_program(&ns, &refused), &["app0.f", "Error"], &ns);
    }
}

/// CONTROL — what the parent read, read as it did: a carrier with no parameter (`Mem`, `Val =
/// Int64`) through the projection, and the spec's own call at `Wrap[T = Int64]`.
#[test]
fn a_carrier_with_no_parameter_and_the_direct_call_read_as_before() {
    for (ns, decl, call) in
        both_clause_kinds("wi_g36kk.control", "Storage", "x: P", "-> P.Val", "Storage.get(x)")
    {
        let decls = format!(
            "  sort Mem\n    entity mem\n    provides Storage[C = Mem, Val = Int64]\n    \
             operation get(s: Mem) -> Int64 = 7\n  end\n{decl}\n  \
             operation main() -> Int64 = {call}(mem)\n  \
             operation direct() -> Int64 = Storage.get(mkw())"
        );
        let src = storage_program(&ns, AT_ANY_WRAP, &decls);
        assert_eq!(run_int64(&src, &format!("{ns}.main")), Ok(7), "{ns}: at Mem");
        assert_eq!(run_int64(&src, &format!("{ns}.direct")), Ok(1), "{ns}: the direct call");
    }
}
