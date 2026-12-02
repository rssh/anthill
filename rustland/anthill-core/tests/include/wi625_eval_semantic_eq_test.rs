//! WI-625 (proposal 051 Phase 2, the eval→SLD dual) — the INTERPRETER's
//! semantic `eq`/`neq` must dispatch through a carrier's `Eq` instance, the
//! same way the resolver does (WI-616), instead of answering structurally.
//!
//! `Set`/`Map` equality is membership-based (`insert`/`put` are commutative +
//! idempotent), so two structurally-distinct spellings denote one value. WI-616
//! made the RESOLVER honor that; before WI-625 an operation body evaluated by
//! the interpreter still compared them structurally (`builtin_eq` =
//! `views_structurally_equal`), so the same program answered differently by
//! backend (kernel-language.md documented the caveat).
//!
//! The `Set` rows compare in a typed op body, over set literals — `HashSet`s since
//! WI-20260926-QCJ0B, `Set` being a spec `HashSet` implements. They fed the interpreter's
//! `eq`/`neq` the symbolic `insert`/`empty` terms WI-616 built at the resolver, directly; a
//! provider's value has no such route — a host says no `T` of a `HashSet`, which its map
//! holds, and a value at `Set` is a pair only typed code makes (proposal 073 §2).
//!
//! Two eval entry points are exercised:
//!   * `PartialEq.eq`/`neq` — the registered builtin (`builtin_eq`/`neq` →
//!     `semantic_equal`): the abstract-spec-op path (gap 5).
//!   * `Set.sameElements` directly — `Set`'s comparison, dispatched on its first argument to
//!     its provider's member (it was `Set.eq`, a body-less predicate its rules backed through
//!     the eval→SLD bridge, gaps 4/6).

use anthill_core::eval::{Interpreter, Value};
use anthill_core::kb::term::{Literal, Term, TermId};
use anthill_core::kb::term_view::TermView;
use smallvec::SmallVec;

/// The stdlib, and the comparisons the `Set` rows make, each written in an operation body
/// over set literals — `HashSet`s since WI-20260926-QCJ0B — and read back by [`compared`].
fn interp() -> Interpreter {
    crate::common::interp_for(
        "namespace test.wi625\n  import anthill.prelude.{Set, HashSet, Int64, Bool, Option, PartialEq}\n  \
         operation eqOrder() -> Bool = PartialEq.eq({1, 2}, {2, 1})\n  \
         operation eqDup() -> Bool = PartialEq.eq({1}, {1, 1})\n  \
         operation eqMembers() -> Bool = PartialEq.eq({1, 2}, {1, 3})\n  \
         operation neqOrder() -> Bool = PartialEq.neq({1, 2}, {2, 1})\n  \
         operation neqMembers() -> Bool = PartialEq.neq({1, 2}, {1, 3})\n  \
         operation sameOrder() -> Bool = Set.sameElements({1, 2}, {2, 1})\n  \
         operation sameMembers() -> Bool = Set.sameElements({1, 2}, {1, 3})\n  \
         operation someOrder() -> Bool = PartialEq.eq(Option.some({1, 2}), Option.some({2, 1}))\n  \
         operation someSame() -> Bool = PartialEq.eq(Option.some({1, 2}), Option.some({1, 2}))\nend\n",
    )
}

fn int_term(i: &mut Interpreter, n: i64) -> TermId {
    i.kb_mut().alloc(Term::Const(Literal::Int(n)))
}

fn fn_term(i: &mut Interpreter, qualified: &str, args: &[TermId]) -> TermId {
    let sym = i
        .kb()
        .try_resolve_symbol(qualified)
        .unwrap_or_else(|| panic!("symbol {qualified} not in KB"));
    i.kb_mut().alloc(Term::Fn {
        functor: sym,
        pos_args: SmallVec::from_slice(args),
        named_args: SmallVec::new(),
    })
}

/// What the comparison `test.wi625.{op}` (declared by [`interp`]) answers.
fn compared(i: &mut Interpreter, op: &str) -> bool {
    let v = i
        .call(&format!("test.wi625.{op}"), &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value)
        .unwrap_or_else(|e| panic!("{op}(): {e:?}"));
    v.literal_bool(i.kb()).unwrap_or_else(|| panic!("{op}(): not a Bool: {v:?}"))
}

/// `put(put(… empty(), k1, v1 …), kn, vn)` over `anthill.prelude.Map`, as a Value.
fn map_val(i: &mut Interpreter, entries: &[(i64, i64)]) -> Value {
    let mut m = fn_term(i, "anthill.prelude.Map.empty", &[]);
    for &(k, v) in entries {
        let kt = int_term(i, k);
        let vt = int_term(i, v);
        m = fn_term(i, "anthill.prelude.Map.put", &[m, kt, vt]);
    }
    Value::term(m)
}

fn call2(i: &mut Interpreter, op: &str, a: Value, b: Value) -> bool {
    i.call(op, &anthill_core::eval::HostValue::all(&[a, b])).map(|h| h.value)
        .unwrap_or_else(|e| panic!("call {op}: {e:?}"))
        .literal_bool(i.kb())
        .unwrap_or_else(|| panic!("call {op}: not a Bool"))
}


const EQ: &str = "anthill.prelude.PartialEq.eq";
const NEQ: &str = "anthill.prelude.PartialEq.neq";

// ── Site A: the `PartialEq.eq`/`neq` builtin dispatches semantically ──────

// ── Site A over `Set`: by membership, through `HashSet` (WI-20260926-QCJ0B) ──────────
//
// These rows answered by membership through `Set.eq`'s relational rules over unevaluated
// `insert` terms until WI-20260926-K4JGC made those terms UNREDUCED and every row undecided.
// Since WI-20260926-QCJ0B `Set` is a spec `HashSet` implements and a literal is a `HashSet`:
// each row compares two of them, and answers by membership again.

#[test]
fn eval_eq_set_ignores_insertion_order() {
    let mut i = interp();
    assert!(compared(&mut i, "eqOrder"), "{{1,2}} = {{2,1}}");
}

#[test]
fn eval_eq_set_ignores_duplicates() {
    let mut i = interp();
    assert!(compared(&mut i, "eqDup"), "{{1}} = {{1,1}}");
}

#[test]
fn eval_eq_set_distinguishes_members() {
    let mut i = interp();
    assert!(!compared(&mut i, "eqMembers"), "{{1,2}} = {{1,3}}");
}

#[test]
fn eval_neq_set() {
    let mut i = interp();
    assert!(!compared(&mut i, "neqOrder"), "{{1,2}} != {{2,1}}");
    assert!(compared(&mut i, "neqMembers"), "{{1,2}} != {{1,3}}");
}

/// A set of sets is no literal yet: `HashSet` provides no `Hash` — it holds a running map,
/// which the map arena keys by nothing — so the ladder has no provider for its elements and the
/// literal is refused at load, naming it. (Its rows compared `Set[T = Set[T = Int64]]` values by
/// membership at every level; K4JGC left them undecided.)
#[test]
fn eval_eq_nested_set_dispatches_elementwise() {
    let errs = crate::common::load_errors_of(
        "namespace test.wi625.nest\n  import anthill.prelude.{Set, Int64, Bool}\n  \
         operation n() -> Bool = {{1, 2}, {3}} = {{3}, {2, 1}}\nend\n",
    );
    assert!(
        errs.iter().any(|e| e.contains("no provider of `Set` to build it")),
        "a set of sets refused, naming the ladder; got {errs:?}",
    );
}

// ── ground structural uses keep their pre-WI-625 answers ─────────────────

#[test]
fn eval_eq_ints_unchanged() {
    let mut i = interp();
    let (a, b) = (Value::Int(7), Value::Int(7));
    assert!(call2(&mut i, EQ, a, b), "eq(7,7)");
    let (a, b) = (Value::Int(7), Value::Int(8));
    assert!(!call2(&mut i, EQ, a, b), "eq(7,8)");
    let (a, b) = (Value::Int(7), Value::Int(8));
    assert!(call2(&mut i, NEQ, a, b), "neq(7,8)");
    let (a, b) = (Value::Int(7), Value::Int(7));
    assert!(!call2(&mut i, NEQ, a, b), "neq(7,7)");
}

// ── Site B: `Set.sameElements`, `Set`'s comparison, dispatched to `HashSet`'s ─────────

#[test]
fn eval_rule_backed_set_eq_runs_via_bridge() {
    // `Set.sameElements` directly (`Set.eq` until WI-20260926-QCJ0B, a body-less predicate its
    // rules backed through the bridge): dispatched on its first argument to `HashSet`'s member.
    let mut i = interp();
    assert!(compared(&mut i, "sameOrder"), "sameElements({{1,2}}, {{2,1}})");
    assert!(!compared(&mut i, "sameMembers"), "sameElements({{1,2}}, {{1,3}})");
}

// ── an override inside a composite: the composite's derived `eq` reaches it ──

#[test]
fn eval_eq_reaches_an_override_inside_a_composite() {
    // `some({1,2})` vs `some({2,1})`: `Option`'s derived `eq` compares the element by the
    // element type's `eq` — `HashSet`'s, by membership (WI-20260926-QCJ0B; undecided while
    // `Set`'s rules met unreduced calls). Before the derived members (WI-20261109-FEM1J) eval
    // answered the structural `false`, which a membership-equal pair of sets made wrong.
    let mut i = interp();
    assert!(compared(&mut i, "someOrder"), "some({{1,2}}) == some({{2,1}})");
    assert!(compared(&mut i, "someSame"), "some({{1,2}}) == some({{1,2}})");
}

// ── WI-625 gap 2 — retroactive instance-fact dispatch at eval ─────────────────
//
// The eval mirror of `instance_fact_eq_dispatches_at_resolution` (bridge test).
// `taggedEq` (bound by `fact PartialEq[T = Tagged, eq = taggedEq]`) compares only
// `key`, so `tagged(1,9)` and `tagged(1,8)` are semantically EQUAL but structurally
// distinct. Feeding the two entity VALUES straight to the `PartialEq.eq` builtin
// exercises `semantic_equal`'s step 4 for an instance-fact carrier — pre-gap-2 it
// answered structurally (the index keyed only a carrier's OWN eq); now the index
// carries the instance-fact carrier and dispatch runs the bodied `taggedEq`.
const TAGGED_SRC: &str = r#"namespace gap2.instfact.eval
  import anthill.prelude.{Int64, Bool, Eq, PartialEq}
  import anthill.prelude.PartialEq.{eq}
  sort Tagged
    entity tagged(key: Int64, note: Int64)
  end
  operation taggedEq(x: Tagged, y: Tagged) -> Bool =
    match x
      case tagged(k1, n1) ->
        match y
          case tagged(k2, n2) -> eq(k1, k2)
  namespace Tagged
    provides PartialEq[T = Tagged, eq = taggedEq]
    provides Eq[T = Tagged, eq = taggedEq]
  end
end
"#;

/// `gap2.instfact.eval.Tagged.tagged(key: k, note: n)` as a Value.
fn tagged_val(i: &mut Interpreter, k: i64, n: i64) -> Value {
    let sym = i
        .kb()
        .try_resolve_symbol("gap2.instfact.eval.Tagged.tagged")
        .expect("Tagged.tagged");
    let key = i.kb_mut().intern("key");
    let note = i.kb_mut().intern("note");
    let kt = int_term(i, k);
    let nt = int_term(i, n);
    Value::term(i.kb_mut().alloc(Term::Fn {
        functor: sym,
        pos_args: SmallVec::new(),
        named_args: SmallVec::from_slice(&[(key, kt), (note, nt)]),
    }))
}

#[test]
fn eval_instance_fact_eq_dispatches() {
    let mut i = crate::common::interp_for(TAGGED_SRC);
    // keys equal, notes differ ⇒ taggedEq true (dispatch, NOT structural).
    let (a, b) = (tagged_val(&mut i, 1, 9), tagged_val(&mut i, 1, 8));
    assert!(
        call2(&mut i, EQ, a, b),
        "eq(tagged(1,9), tagged(1,8)) must dispatch to taggedEq ⇒ equal by key"
    );
    // keys differ ⇒ taggedEq false (the op genuinely ran).
    let (c, d) = (tagged_val(&mut i, 1, 9), tagged_val(&mut i, 2, 9));
    assert!(
        !call2(&mut i, EQ, c, d),
        "eq(tagged(1,9), tagged(2,9)): keys differ ⇒ not equal"
    );
}

#[test]
fn eval_instance_fact_neq_dispatches() {
    let mut i = crate::common::interp_for(TAGGED_SRC);
    let (a, b) = (tagged_val(&mut i, 1, 9), tagged_val(&mut i, 1, 8));
    assert!(
        !call2(&mut i, NEQ, a, b),
        "neq(tagged(1,9), tagged(1,8)): keys equal ⇒ neq false"
    );
    let (c, d) = (tagged_val(&mut i, 1, 9), tagged_val(&mut i, 2, 9));
    assert!(
        call2(&mut i, NEQ, c, d),
        "neq(tagged(1,9), tagged(2,9)): keys differ ⇒ neq true"
    );
}

/// Finding 1 (correctness review): an APPLICABLE instance-fact override that
/// cannot be DECIDED must never masquerade as a structural `false` (which would
/// report equal values unequal, or swallow a callee error). A circular `eq`
/// exhausts the bridge re-entry cap ⇒ UNDECIDED; top-level eval must surface it
/// LOUDLY, not return `Ok(false)`.
///
/// The circle crosses the bridge at every turn, so this row is the canary of the bridge's native
/// stack budget (`BRIDGE_REENTRY_CAP`, whose doc has the figures): `Loop`'s `eq` is `ceq`,
/// written as clauses, and its clause evaluates `again`, which calls `eq` at `Loop` again —
/// resolver, bridge, interpreter, resolver. Until WI-20261109-JEE0E it was `loopEq(x, y) =
/// neq(x, y)`, which reached the bridge only through `neq`'s lookup from the value; with `neq`
/// a body pinned at `Loop` that circle loops inside one interpreter, as a circular member does
/// (`wi_tsys6…::a_circular_binding_runs_to_the_step_budget`).
#[test]
fn eval_undecidable_instance_fact_eq_is_loud_not_false() {
    let src = r#"namespace gap2.loopeq
  import anthill.prelude.{Int64, Bool, PartialEq}
  import anthill.prelude.PartialEq.{eq}
  sort Loop
    entity lp(v: Int64)
    operation ceq(a: Loop, b: Loop) -> Bool
    rule ceq(?a, ?b) :- again(?a, ?b)
    provides PartialEq[T = Loop, eq = ceq]
  end
  operation again(x: Loop, y: Loop) -> Bool = eq(x, y)
end
"#;
    let mut i = crate::common::interp_for(src);
    // lp(1) vs lp(2): structurally UNEQUAL ⇒ dispatch (not the reflexivity shortcut).
    let mk = |i: &mut Interpreter, n: i64| -> Value {
        let sym = i
            .kb()
            .try_resolve_symbol("gap2.loopeq.Loop.lp")
            .expect("Loop.lp");
        let v = i.kb_mut().intern("v");
        let nt = int_term(i, n);
        Value::term(i.kb_mut().alloc(Term::Fn {
            functor: sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(v, nt)]),
        }))
    };
    let (a, b) = (mk(&mut i, 1), mk(&mut i, 2));
    let r = i.call(EQ, &anthill_core::eval::HostValue::all(&[a, b])).map(|h| h.value);
    assert!(
        r.is_err(),
        "an undecidable instance-fact eq (re-entry cap exhausted) must be a loud \
         error, never a silent structural `false`; got {r:?}",
    );
}
