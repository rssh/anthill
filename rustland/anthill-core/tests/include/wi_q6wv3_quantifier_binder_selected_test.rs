//! WI-20261202-Q6WV3 — a quantified constraint whose condition is written and has no occurrence
//! of its binder is refused at load.
//!
//! The condition selects the binder's bindings (kernel-language §6.2). The guard knows the
//! variable only as the goals write it — the `LogicalQuery`'s `var` slot carries its NAME — so in
//! `forall ?x: item(n: ?n) -: owner(n: ?x)` nothing selected `?x`, the body owned it, and "for
//! every x" was read as "for some x": the constraint loaded over the one owner for 5 (measured
//! with the CLI on c4dc6de11). Refused for all five quantifiers, decided with the user
//! 2026-12-02: the counting guards count over every goal variable and never read the binder,
//! so `some ?x: item(n: ?n) -: owner(n: ?x)` read as "some item, and some owner".
//!
//! ## Back-out
//!
//! MEASURED with the call to `unselected_quantifier_binder` in `load_constraint_inner` disabled:
//! the seven refusal rows fail (the eighth, the inner binder, is the parser's). The ticket's forms, run through the CLI on that build: the
//! `forall`, `some`, `one` and `lone` of `every_quantifier_is_refused_alike` load clean (the
//! ticket's reading — nothing selects `?x`, the body owns it); its `no`, the binder written
//! nowhere and the anonymous binder are reported VIOLATED, a verdict about a constraint the
//! source did not write. The `*_loads_as_before` / `*_is_still_*` rows pass either way, by
//! design: they pin that a condition which writes its binder (in any goal, in a field, typed,
//! as `?_`) and a bare binder with no condition are not caught by the refusal.
//!
//! MEASURED with the binder compared by NAME in the converted condition instead of by its
//! variable: `a_binder_named_after_a_field_the_condition_leaves_out_is_refused` fails (the
//! fill of `o` reads as `?o`), and so does `an_anonymous_binder_with_a_condition_is_refused`
//! (the anonymous `?` is named `_`, and reads as `?_`).
//!
//! MEASURED with the constraint's binder not opened over its condition and body
//! (`convert_quantified`): only `a_quantifier_inside_the_condition_cannot_bind_the_binder_again`
//! fails. With the condition quoted as its node's text, lines joined: only
//! `the_condition_is_quoted_as_written` fails (its comment inside a goal is quoted).
//!
//! `a_binder_written_only_as_a_type_is_refused` is what places the check on the CONVERTED
//! condition rather than the parse terms: a walk into the types a goal writes reads `?t` in
//! `val(?n: ?t)` as written, where the guard, which reads `val(?n)`, would own it in the body.

const OWNERS: &str = r#"
namespace q6wv3.owners
  import anthill.prelude.{Int64}

  sort P
    entity item(n: Int64)
    entity owner(n: Int64, o: Int64)
    entity pair(of: P)
  end
  fact item(n: 1)
  fact owner(n: 5, o: 7)
  fact pair(of: item(n: 5))
  rule val(?n: Int64) :- item(n: ?n)
  CONSTRAINT
end
"#;

fn with(constraint: &str) -> String {
    OWNERS.replace("CONSTRAINT", constraint)
}

fn refused(constraint: &str) -> String {
    let joined = crate::common::load_errors_of(&with(constraint)).join("\n");
    assert!(
        joined.contains("selects no binding for it"),
        "`{constraint}` must be refused for a condition that does not write its binder; \
         got:\n{joined}"
    );
    joined
}

#[test]
fn the_ticket_forall_is_refused_naming_its_binder() {
    // The ticket's fixture: the only owner is for 5, nothing selects `?x`.
    let msg = refused("constraint c: forall ?x: item(n: ?n) -: owner(n: ?x)");
    assert!(
        msg.contains("constraint 'c'")
            && msg.contains("`forall ?x` has no occurrence of `?x`")
            && msg.contains("`item(n: ?n)`"),
        "the refusal names the constraint, the binder and the condition; got:\n{msg}"
    );
}

#[test]
fn every_quantifier_is_refused_alike() {
    for q in ["forall", "some", "one", "lone", "no"] {
        let msg = refused(&format!("constraint c: {q} ?x: item(n: ?n) -: owner(n: ?x)"));
        assert!(msg.contains(&format!("`{q} ?x`")), "got:\n{msg}");
    }
}

#[test]
fn a_binder_written_nowhere_is_refused() {
    // `?x` is in neither the condition nor the body: the constraint reads as one over `?n`, which
    // is not what it says.
    refused("constraint c: forall ?x: item(n: ?n) -: owner(n: ?n)");
}

#[test]
fn an_anonymous_binder_with_a_condition_is_refused() {
    let msg = refused("constraint c: some ?: item(n: ?n) -: owner(n: ?n)");
    assert!(msg.contains("`some ?` is anonymous"), "got:\n{msg}");
    // `?_` is NOT anonymous: the parser shares it across the clause, as any named variable. An
    // anonymous `?` in the condition is a variable of its own, and does not write it.
    let msg = refused("constraint c: some ?_: item(n: ?) -: owner(n: ?_)");
    assert!(msg.contains("has no occurrence of `?_`"), "got:\n{msg}");
}

#[test]
fn a_binder_named_after_a_field_the_condition_leaves_out_is_refused() {
    // `owner(n: ?n)` leaves `o` out, and the loader fills it with a variable NAMED `o` — not the
    // binder. Compared by name, the fill read as writing `?o`, and the constraint loaded: read
    // as written it is violated (there is no item 7).
    let msg = refused("constraint c: forall ?o: owner(n: ?n) -: item(n: ?o)");
    assert!(msg.contains("has no occurrence of `?o`"), "got:\n{msg}");
}

#[test]
fn a_binder_written_only_as_a_type_is_refused() {
    // The guard reads a typed variable without its type (§6.2): `val(?n: ?t)` is `val(?n)` to it,
    // and nothing it reads selects `?t`.
    let msg = refused("constraint c: forall ?t: val(?n: ?t) -: owner(n: ?n)");
    assert!(
        msg.contains("`forall ?t` has no occurrence of `?t` that the guard reads")
            && msg.contains("`val(?n: ?t)`"),
        "got:\n{msg}"
    );
}

#[test]
fn the_condition_is_quoted_as_written() {
    // A prefix operator's goal is spanned at its operand; the quote is each goal's own text.
    let msg = refused("constraint c: forall ?x: item(n: ?n), !owner(n: ?n) -: owner(n: ?x)");
    assert!(msg.contains("`item(n: ?n), !owner(n: ?n)`"), "got:\n{msg}");
    // Over lines, with a comment between the goals: one line, the comment dropped — and the
    // refusal is located at the condition, not at the `constraint` keyword.
    let msg = refused(
        "constraint c:\n    forall ?x:\n      item(n: ?n), -- owners only\n      !owner(n: ?n)\n    -: owner(n: ?x)",
    );
    assert!(msg.contains("`item(n: ?n), !owner(n: ?n)`"), "got:\n{msg}");
    // A comment inside a goal is dropped too, not quoted as if it were source.
    let inner = refused(
        "constraint c: forall ?x: owner(n: ?n, -- the key\n      o: ?o) -: item(n: ?x)",
    );
    assert!(inner.contains("`owner(n: ?n, o: ?o)`"), "got:\n{inner}");
    assert!(msg.starts_with("16:7:"), "located at the condition (line 16, column 7); got:\n{msg}");
}

#[test]
fn a_quantifier_inside_the_condition_cannot_bind_the_binder_again() {
    // It would share the binder's variable, and its own `?x` would read as the condition
    // writing it. Refused as a nested quantifier's reuse is (WI-20261115-JY1XE).
    let src = with(
        "constraint c: forall ?x: item(n: ?n), (forall ?x in [1, 2]: ?x > 0) -: owner(n: ?n)",
    );
    let errs = match anthill_core::parse::parse(&src) {
        Ok(_) => panic!("the inner binder `?x` must be refused"),
        Err(errs) => errs.iter().map(|e| e.message.clone()).collect::<Vec<_>>().join("\n"),
    };
    assert!(
        errs.contains("`?x` is already the binder of the enclosing quantifier"),
        "got:\n{errs}"
    );
}

#[test]
fn a_condition_that_writes_its_binder_loads_as_before() {
    // The control: the binder written in any condition goal, or nested in a field, is a
    // selection, and the guard decides as before — item 1 has no owner, so the forall is
    // violated; the pair's item 5 has one, so the some holds.
    let errs = crate::common::load_errors_of(&with(
        "constraint c: forall ?x: owner(n: ?m), item(n: ?x) -: owner(n: ?x)",
    ))
    .join("\n");
    assert!(
        errs.contains("integrity constraint 'c' is violated"),
        "the binder is written in the second goal; the guard decides; got:\n{errs}"
    );
    crate::common::load_kb_with(&with(
        "constraint c: some ?x: pair(of: item(n: ?x)) -: owner(n: ?x)",
    ));
    // `?_` is a named variable: written in the condition, it selects (item 1 has no owner).
    let errs = crate::common::load_errors_of(&with(
        "constraint c: forall ?_: item(n: ?_) -: owner(n: ?_)",
    ))
    .join("\n");
    assert!(
        errs.contains("integrity constraint 'c' is violated"),
        "`?_` selects; got:\n{errs}"
    );
    // A typed binder is written: the guard reads `val(?x)`, and decides.
    let errs = crate::common::load_errors_of(&with(
        "constraint c: forall ?x: val(?x: Int64) -: owner(n: ?x)",
    ))
    .join("\n");
    assert!(
        errs.contains("integrity constraint 'c' is violated"),
        "a typed binder selects; got:\n{errs}"
    );
}

#[test]
fn a_bare_binder_is_still_undecided_not_refused() {
    // No condition: nothing selects, the binder ranges over every value, and the guard reads it
    // so (WI-20261202-KDHQQ) — the refusal is for a WRITTEN condition only.
    let joined = crate::common::load_errors_of(&with("constraint c: forall ?x -: owner(n: ?x)"))
        .join("\n");
    assert!(
        joined.contains("no condition to select bindings")
            && !joined.contains("selects no binding"),
        "got:\n{joined}"
    );
    crate::common::load_kb_with(&with("constraint c: some ?x -: owner(n: ?x)"));
}
