//! WI-20260820-8RJK8 — a GUARDED equation fires.
//!
//! `lhs <=> rhs :- guard` was accepted, indexed when tagged, and read by no firing
//! site: every one of them gated on `KnowledgeBase::is_equation`, whose first clause
//! is `body_nodes.is_empty()`. A guard is now what proposal 043 §4.6 and
//! `docs/design/constrained-term-substrate.md` always said it was — the THIRD tier of
//! firing, evaluated POST-MATCH, after the discrimination tree has narrowed on the LHS
//! and the type-side guards have had their say.
//!
//! FIVE DECISIONS ARE PINNED HERE, each with the row that measures it.
//!
//! 1. `@[simp]` IS STILL THE ENABLEMENT (WI-881/884/888). A guard does not enable a
//!    rewrite; the tag does. `guard_decides_a_tagged_equation` runs the full
//!    (connective × tag) matrix and the untagged rows do not fire — the same verdict
//!    an untagged BODYLESS equation gets, so the tag means one thing.
//! 2. EVERY FIRING SITE ANSWERS ALIKE, and there are THREE of them — the resolver
//!    (`fire_simp_equation`), the typer's applicative pass (`simp_rewrite::try_fire`)
//!    and the typer's DOT-rule pass (`typing::try_fire_dot_rule`). All three call ONE
//!    guard evaluator, so a tagged rule means the same at a resolution goal, in an
//!    operation body, and at a method call
//!    (`the_typer_fires_a_guarded_equation_in_an_operation_body`; the dot site has no
//!    row, because no guarded dot rule is written anywhere today — see the note at
//!    its call, which says so rather than letting a green suite imply coverage).
//! 3. AN UNDETERMINED GUARD SUSPENDS, IT DOES NOT DECIDE (WI-067). The guard search
//!    drops residual answers, so a floundered `not(…)` yields nothing and the redex is
//!    left standing (`an_undetermined_guard_suspends_rather_than_naf_deciding`); and a
//!    guard over an OPEN-WORLD operand — a compile-time `var_ref` a scalar builtin
//!    would read as a ground constant — declines before the search runs at all
//!    (`a_guard_over_symbolic_parameters_declines_at_the_typer`).
//! 4. WHAT THE GUARD BINDS IS PART OF THE ANSWER. A variable bound only by the guard
//!    and used in the right-hand side carries the guard's witness into the rewrite
//!    (`a_variable_the_guard_binds_reaches_the_right_hand_side`) — before the fix it
//!    carried an unbound variable, which is a wrong value rather than a missing one.
//!    And it must be the ONLY answer: two witnesses, or one from a search that may have
//!    missed a second, leave the redex standing
//!    (`a_binding_guard_that_may_have_missed_a_witness_does_not_fire`).
//! 5. A BOUND ON A VARIABLE THE GUARD BINDS WAITS FOR THE GUARD (user, 2026-12-05). The
//!    match leaves the variable unfilled, so the resolver reads its bound on the guard's
//!    witness; the typer at load does not decide it, and does not apply the equation
//!    (`a_bound_the_guard_fills_waits_for_the_guard` on a term,
//!    `the_bound_that_waited_rewrites_an_occurrence_goal` on an occurrence). The right side's
//!    `?p: Int64` is `?p` in the rewrite, as it is in the head term
//!    (`a_typed_variable_on_both_sides_is_its_variable_in_the_rewrite`).
//!
//! WHAT FAILS WHEN EACH PIECE IS BACKED OUT — RUN, not predicted. Each row below is the
//! measured result of mutating that one site and re-running this file, over as many tests
//! as it had when that row was taken: the file grew from 9 to 11 rows across the tickets
//! that added rows, WI-906 deleted one, WI-20261202-KDHQQ added one and WI-20261127-V69PS three
//! (14 now). Only the
//! first row was re-run since, and it says so; the others' green counts are those of their
//! own run.
//!
//! | back out | red | green |
//! |---|---|---|
//! | `has_equational_head` → `is_equation` in `is_directional_equation` (re-run for WI-906, 10 tests) | 9: everything but the control | `control_an_unguarded_…` |
//! | the `guard_holds` call in `fire_simp_equation` | 5: `guard_decides_…`, `a_guard_reads_…`, `an_undetermined_…`, `a_value_guard_and_a_requires_guard_compose`, `stdlib_indexed_seq_…` | `control_…`, `the_typer_…`, the tag census, and a since-deleted `@[unfold]` row |
//! | `Residuals::Drop` in `guard_holds` | 1: `an_undetermined_guard_suspends_rather_than_naf_deciding` | the other 8 — including its OWN two control rows, which is the point |
//! | the `@[simp]` tag on `indexed_seq.anthill`'s `nth_oob_lo` | 2: `stdlib_indexed_seq_…` and the tag census | the other 7 |
//! | `guard_verdict`'s `HoldsWith` arm (drop the witness) | 1: `a_variable_the_guard_binds_reaches_the_right_hand_side` | the other 10 |
//! | `guard_verdict`'s open-world test | 1: `a_guard_over_symbolic_parameters_declines_at_the_typer` | the other 10 |
//! | `guard_verdict`'s decline of a binding guard over an incomplete search (WI-20261202-KDHQQ, 11 tests) | 1: `a_binding_guard_that_may_have_missed_a_witness_does_not_fire` | the other 10 |
//! | `fire_simp_equation`'s first read of the bounds under `UnfilledBound::Decline` (WI-20261127-V69PS, all of `wi_tests`) | 2 here, `a_bound_the_guard_fills_waits_for_the_guard` and `the_bound_that_waited_rewrites_an_occurrence_goal`, and 8j8ng's right-side row | the other 12 |
//! | its second read, on the guard's witness, left out (the same run) | 2: `a_bound_the_guard_fills_…` and `the_bound_that_waited_…` (`pick(2)` fires to `wrap("a")`) | the other 12 |
//! | the typer's read under `UnfilledBound::Delay` (the same run) | 2: `a_bound_the_guard_fills_…` (the load applies the equation) and `the_bound_that_waited_…` (the load rewrites `pick(2)` to `wrap("a")`) | the other 12 |
//! | the right side's `?x: T` kept as its mark in the written occurrence (`build_body_atom_occurrence_inner`; the same run) | 2: `the_bound_that_waited_…` (`wrap(v: typed_var(42))`) and `a_typed_variable_on_both_sides_…` (its load refused) | the other 12 |
//!
//! ONE PREDICATE SINCE WI-906. When this ticket landed, `is_directional_equation` (the
//! resolver's) and `simp_rewrite::is_simp_equation` (the typer's) were separate
//! widenings, measured separately: backing out the first left `the_typer_fires_…` green
//! and backing out the second turned it alone red. They differed by `@[unfold]`, which
//! the resolver accepted and the typer did not; with that tag removed the typer's
//! predicate IS the resolver's, so one back-out now reaches both firing sites — the
//! first row, re-measured.
//!
//! `control_an_unguarded_equation_fires_either_way` is in its OWN fixture (no guard
//! anywhere in it) and survives every back-out above: it is the row that says the
//! harness — load, `simplify`, the value assertion — was working all along, and it can
//! therefore credit nothing to this ticket.
//!
//! EACH `Lib` OPERATION HAS A BODY, which no rewrite reads: `kb.simplify` types its term as a
//! file types an operation body (077 S3.5c, question 2 (a)), and a call of a spec's operation
//! that its law does not rewrite is refused there unless something runs it. So a row's
//! guard-FALSE call is a call that stands, and the body is what runs it. `pick`'s body answers
//! `y`, not the law's `?a`, so a call that stands cannot pass for the law firing.
//!
//! A SIXTH AXIS IS OWNED ELSEWHERE, and named here so it is not looked for in this file:
//! the LOADER had to install a guarded equation's written RHS occurrence too (it gated
//! on `body_nodes.is_empty()`, and `parse_equation_rhs` further narrowed to `<=>`), or a
//! guarded `=` law fires off the term-derived RHS and loses the author's spans. The
//! population census `wi_fcz3n_simp_rhs_occurrence_test::
//! every_fireable_source_equation_keeps_its_rhs_occurrence` is the row: backed out, it
//! names the three stdlib laws this ticket tagged, which is how the gap was found rather
//! than reasoned about.

use anthill_core::kb::node_occurrence::Expr;
use anthill_core::kb::term::{Literal, Term, TermId};
use anthill_core::kb::KnowledgeBase;
use smallvec::SmallVec;

// ── helpers ─────────────────────────────────────────────────────────────

fn sym(kb: &KnowledgeBase, qn: &str) -> anthill_core::intern::Symbol {
    kb.try_resolve_symbol(qn)
        .unwrap_or_else(|| panic!("resolve {qn}"))
}

fn int(kb: &mut KnowledgeBase, n: i64) -> TermId {
    kb.alloc(Term::Const(Literal::Int(n)))
}

fn call(kb: &mut KnowledgeBase, qn: &str, args: &[TermId]) -> TermId {
    let f = sym(kb, qn);
    kb.alloc(Term::Fn {
        functor: f,
        pos_args: SmallVec::from_slice(args),
        named_args: SmallVec::new(),
    })
}

/// `qn(a, b, …)` over integer literals — the args are allocated BEFORE the call so the
/// `&mut kb` borrows do not overlap.
fn call_ints(kb: &mut KnowledgeBase, qn: &str, ns: &[i64]) -> TermId {
    let args: Vec<TermId> = ns.iter().map(|&n| int(kb, n)).collect();
    call(kb, qn, &args)
}

/// The outer functor of a term, as a short name — what an assertion about "did it
/// rewrite" needs to read without caring which `TermId` the store handed out.
fn head_name(kb: &KnowledgeBase, t: TermId) -> String {
    match kb.get_term(t) {
        Term::Fn { functor, .. } => kb.qualified_name_of(*functor).to_string(),
        Term::Ref(s) | Term::Ident(s) => kb.qualified_name_of(*s).to_string(),
        other => format!("{other:?}"),
    }
}

// ── 1. the guard decides, and only on a TAGGED equation ─────────────────

fn guarded_src(conn: &str, tag: &str) -> String {
    format!(
        r#"
namespace test.wi8rjk8
  import anthill.prelude.{{Int64}}
  import anthill.prelude.Ord.{{gt}}

  sort Lib
    operation pick(x: Int64, y: Int64) -> Int64 = y
    rule pk: pick(?a, ?b) {conn} ?a :- gt(?a, ?b) {tag}
  end
end
"#
    )
}

/// The ticket's own fixture, driven to a VALUE across the full (connective × tag)
/// matrix and both guard verdicts.
///
/// `gt(?a, ?b)` is decided at the redex by the ordinary builtin, so `pick(9, 2)` has a
/// TRUE guard and `pick(2, 9)` a FALSE one — one rule, two answers, which is what
/// makes this a guard test and not a firing test.
///
/// THE TAG IS THE ENABLEMENT and the untagged rows are how that is measured: the same
/// rule, the same true guard, no `@[simp]` — and the redex stands. Both connectives are
/// run because the two live in different functor buckets (`PartialEq.eq` vs
/// `kernel.unify`) and a selection widened in only one of them would pass half of this.
#[test]
fn guard_decides_a_tagged_equation() {
    for conn in ["<=>", "="] {
        for tag in ["@[simp]", ""] {
            let mut kb = crate::common::load_kb_with(&guarded_src(conn, tag));
            let fires = tag == "@[simp]";

            let t = call_ints(&mut kb, "test.wi8rjk8.Lib.pick", &[9, 2]);
            let out = kb.simplify(t).expect("the term types");
            if fires {
                assert_eq!(
                    kb.get_term(out),
                    &Term::Const(Literal::Int(9)),
                    "`pick(?a, ?b) {conn} ?a :- gt(?a, ?b) @[simp]` with the guard TRUE at \
                     the redex must fire to the VALUE 9; got {:?}",
                    kb.get_term(out),
                );
            } else {
                assert_eq!(
                    out, t,
                    "an UNTAGGED guarded equation is inert — `@[simp]` is the enablement \
                     (WI-881), and a guard does not substitute for it",
                );
            }

            // Guard FALSE: `gt(2, 9)` is refuted, so the SAME rule leaves the redex.
            let t2 = call_ints(&mut kb, "test.wi8rjk8.Lib.pick", &[2, 9]);
            assert_eq!(
                kb.simplify(t2).expect("the term types"),
                t2,
                "the guard is REFUTED at `pick(2, 9)` (conn={conn}, tag={tag:?}), so the \
                 rewrite must not fire — otherwise the `:- guard` is decoration",
            );
        }
    }
}

/// THE CONTROL, in its own fixture with no guard anywhere in it: the same shape of
/// rule, tagged, fires for BOTH argument orders. If this goes red the harness is
/// broken (loading, `simplify`, the value read) and nothing above measures a guard.
#[test]
fn control_an_unguarded_equation_fires_either_way() {
    const SRC: &str = r#"
namespace test.wi8rjk8ctl
  import anthill.prelude.{Int64}

  sort Lib
    operation pick(x: Int64, y: Int64) -> Int64
    rule pk: pick(?a, ?b) <=> ?a @[simp]
  end
end
"#;
    let mut kb = crate::common::load_kb_with(SRC);
    for (a, b) in [(9, 2), (2, 9)] {
        let t = call_ints(&mut kb, "test.wi8rjk8ctl.Lib.pick", &[a, b]);
        let out = kb.simplify(t).expect("the term types");
        assert_eq!(
            kb.get_term(out),
            &Term::Const(Literal::Int(a)),
            "the UNGUARDED control must fire for both orders: pick({a}, {b}) → {a}",
        );
    }
}

/// The guard reads values the head match bound THROUGH STRUCTURE, not just top-level
/// argument slots — `?a` here is under a constructor. This is the row that says the
/// guard is opened against the rule's own frame (`open_equation`'s `fresh`) and
/// σ-applied with the match, rather than proved against the stored pattern.
#[test]
fn a_guard_reads_values_bound_through_the_matched_structure() {
    const SRC: &str = r#"
namespace test.wi8rjk8deep
  import anthill.prelude.{Int64}
  import anthill.prelude.Ord.{gt}

  sort Boxed
    entity box(v: Int64)
  end

  sort Lib
    operation peel(b: Boxed) -> Int64 = 0
    rule pl: peel(box(v: ?a)) <=> ?a :- gt(?a, 3) @[simp]
  end
end
"#;
    let mut kb = crate::common::load_kb_with(SRC);
    for (v, fires) in [(5i64, true), (1i64, false)] {
        let boxed = {
            let f = sym(&kb, "test.wi8rjk8deep.Boxed.box");
            let vt = int(&mut kb, v);
            let key = kb.intern("v");
            kb.alloc(Term::Fn {
                functor: f,
                pos_args: SmallVec::new(),
                named_args: SmallVec::from_slice(&[(key, vt)]),
            })
        };
        let t = call(&mut kb, "test.wi8rjk8deep.Lib.peel", &[boxed]);
        let out = kb.simplify(t).expect("the term types");
        if fires {
            assert_eq!(
                kb.get_term(out),
                &Term::Const(Literal::Int(v)),
                "gt({v}, 3) holds → peel(box(v: {v})) → {v}",
            );
        } else {
            assert_eq!(out, t, "gt({v}, 3) is refuted → the redex stands");
        }
    }
}

// ── 2. the typer fires it too ───────────────────────────────────────────

/// The SECOND firing site. `@[simp]` is one enablement, so a tagged guarded equation
/// must mean the same thing in an operation BODY as at a resolution goal — this is
/// the site where a `@[simp]` equation gives a body-less operation a meaning (§5.3),
/// and leaving it out would have made a guarded law fire for a goal and not for the
/// call that spells it.
///
/// `caller`'s body is `pick(9, 2)`; the typer's simp pass rewrites it to `9` before
/// dispatch, so the stored body's head is a constant rather than a `pick` apply.
/// The guard-FALSE sibling `caller_no` keeps its call.
#[test]
fn the_typer_fires_a_guarded_equation_in_an_operation_body() {
    const SRC: &str = r#"
namespace test.wi8rjk8typer
  import anthill.prelude.{Int64}
  import anthill.prelude.Ord.{gt}

  sort Lib
    operation pick(x: Int64, y: Int64) -> Int64
    rule pk: pick(?a, ?b) <=> ?a :- gt(?a, ?b) @[simp]

    operation caller() -> Int64 = pick(9, 2)
    operation caller_no() -> Int64 = pick(2, 9)
  end
end
"#;
    let kb = crate::common::load_kb_with(SRC);
    let yes = sym(&kb, "test.wi8rjk8typer.Lib.caller");
    let body = kb.op_body_node(yes).expect("caller has a body node");
    assert!(
        matches!(body.as_expr(), Some(Expr::Const(Literal::Int(9)))),
        "the typer must rewrite the guard-TRUE call `pick(9, 2)` in the body to the \
         VALUE 9; the stored body is {:?}",
        body.as_expr(),
    );
    let no = sym(&kb, "test.wi8rjk8typer.Lib.caller_no");
    let body_no = kb.op_body_node(no).expect("caller_no has a body node");
    assert_eq!(
        crate::common::head_short(&kb, &body_no),
        "pick",
        "the guard-FALSE call must keep its `pick` apply — the typer's guard is the \
         same three-valued decision the resolver's is",
    );
}

// ── 3. an UNDETERMINED guard suspends ───────────────────────────────────

/// THE SOUNDNESS ROW (WI-067) — the reason the guard search is `Residuals::Drop`.
///
/// `not(p_flounder(?a))` is the shape that laundered an undecidable goal into a
/// success: `p_flounder`'s body is an undecidable `eq(?b, ?c)`, so the inner search
/// FLOUNDERS, and ordinary negation-as-failure over a floundered goal residualizes —
/// which a caller that reads only `is_empty()` reads as "the guard holds". It must
/// not fire.
///
/// THE TWO CONTROL ROWS SHARE THE FIXTURE DELIBERATELY, because what they control for
/// is that the NEGATION is not what blocks the suspend row:
///   * `ctl(999, 2)` — `p_def(999)` has no fact, so the inner search REFUTES
///     definitely, `not(…)` succeeds definitely, and the rewrite fires.
///   * `ctl(1, 2)` — `p_def(1)` holds, `not(…)` fails, and it does not.
/// So the same negated guard fires, does not fire, and suspends, over one program.
///
/// BACK OUT `Residuals::Drop` in `guard_holds` and the FIRST assertion below goes
/// red while both control rows stay green — that is the whole point of the row.
#[test]
fn an_undetermined_guard_suspends_rather_than_naf_deciding() {
    const SRC: &str = r#"
namespace test.wi8rjk8naf
  import anthill.reflect.{SortDomainFill}
  import anthill.prelude.{Int64}
  import anthill.prelude.PartialEq.{eq}

  sort Thing
    entity thing(id: Int64)
  end
  fact thing(id: 1)

  rule p_def(?x: Int64) :- thing(id: ?x)
  rule p_flounder(?x: Int64) :- SortDomainFill[Int64].fill(?c), eq(?x, ?c)

  sort Lib
    operation susp(x: Int64, y: Int64) -> Int64 = y
    operation ctl(x: Int64, y: Int64) -> Int64 = y
    rule s: susp(?a, ?b) <=> ?a :- not(p_flounder(?a)) @[simp]
    rule c: ctl(?a, ?b) <=> ?a :- not(p_def(?a)) @[simp]
  end
end
"#;
    let mut kb = crate::common::load_kb_with(SRC);

    let t = call_ints(&mut kb, "test.wi8rjk8naf.Lib.susp", &[9, 2]);
    assert_eq!(
        kb.simplify(t).expect("the term types"),
        t,
        "an UNDETERMINED guard must SUSPEND — `not(p_flounder(9))` is undecided, not \
         true, and firing on it is the WI-067 hazard this row exists for",
    );

    let fires = call_ints(&mut kb, "test.wi8rjk8naf.Lib.ctl", &[999, 2]);
    let out = kb.simplify(fires).expect("the term types");
    assert_eq!(
        kb.get_term(out),
        &Term::Const(Literal::Int(999)),
        "control: `not(p_def(999))` is DEFINITELY true (no such fact), so a negated \
         guard is not itself what blocks the suspend row",
    );

    let refuted = call_ints(&mut kb, "test.wi8rjk8naf.Lib.ctl", &[1, 2]);
    assert_eq!(
        kb.simplify(refuted).expect("the term types"),
        refuted,
        "control: `not(p_def(1))` is definitely FALSE, so the rewrite does not fire",
    );
}

// ── 4. a STDLIB guarded law, driven to a value ──────────────────────────

/// `indexed_seq.anthill`'s two guarded laws, `nth_oob_lo: nth(?_, ?i) = none :- lt(?i, 0)` and
/// `nth_oob_hi: nth(?xs, ?i) = none :- gte(?i, length(?xs))` — two of the fifteen guarded
/// equations that were dead in the stdlib — tagged `@[simp]` by this ticket and driven END TO
/// END from a rule body, over a carrier whose own `nth` answers otherwise: `Arr.nth` is always
/// `some(99)`, so a `none` is the law's. `nth(arr(n: 2), -1)` and `nth(arr(n: 2), 5)` are each
/// `none`, and `nth(arr(n: 2), 1)`, in range, is `Arr.nth`'s `some(99)`: neither guard holds.
///
/// "It loads" is not the evidence and neither is "the tag is present": this asserts the VALUE
/// the law computes. `nth_oob_hi`'s guard runs `IndexedSeq.length` at the redex's carrier —
/// WI-567's wall until WI-20260926-K4JGC, a body-less spec op at a ground carrier dispatching
/// wherever it is written (proposal 068 §1). K4JGC's back-out was measured on the row's earlier
/// spelling, `nth(nil, 0)` left unrewritten; on this fixture it is not measured again.
///
/// Typed where it is written, nothing is dispatched from a value, at the load or at a query
/// (WI-20261105-CBRD2, `resolve::value_dispatches_by_this_thread`). The law fires where the
/// typer types the rule body (`simp_rewrite::try_fire`), and its guard is typed at the redex
/// (`typing::guard_goals_typed_at`): `?xs` is an `Arr`, which `nth(arr(n: 2), 5)`'s argument says
/// of `IndexedSeq`'s `C`, so `length(?xs)` is `Arr.length`'s call. FAILS with that reading backed
/// out (the sort's parameters read off an argument the pattern spells, not off one a variable
/// matched): the load, 2 dispatches — `?xs` at an open `C`, its `length` found from the value.
/// The three values and each query's count pass either way: they measure the law, not where
/// its guard's `length` is decided.
/// The row drove the law through `KnowledgeBase::simplify` on a term built by hand,
/// `IndexedSeq.nth(nil, 0)`, which no typer saw, and the guard's `length(nil)` was dispatched to
/// `List.length` from the value; the table's rows above that name this row were measured on that
/// spelling.
///
/// `IndexedSeq` declares no `requires`, so `equation_is_requires_guarded` is false for
/// it and the resolver fires without needing a carrier that provides the spec — unlike
/// `Map`'s law, whose sort-level `requires Eq[T = K]` keeps it to real providers.
#[test]
fn stdlib_indexed_seq_out_of_bounds_law_fires_to_a_value() {
    let src = r#"
namespace test.wi8rjk8.isq
  import anthill.prelude.{Int64, Option, IndexedSeq}
  import anthill.prelude.Option.{some}
  sort Arr
    entity arr(n: Int64)
    provides IndexedSeq[C = Arr, T = Int64]
    operation length(xs: Arr) -> Int64 = match xs case arr(n) -> n
    operation nth(xs: Arr, i: Int64) -> Option[T = Int64] = some(99)
  end
  rule below(?o) :- ?o <=> IndexedSeq.nth(arr(n: 2), -1)
  rule past(?o)  :- ?o <=> IndexedSeq.nth(arr(n: 2), 5)
  rule inside(?o) :- ?o <=> IndexedSeq.nth(arr(n: 2), 1)
end
"#;
    drop(crate::common::load_stdlib_kb());
    let before = anthill_core::kb::resolve::value_dispatches_by_this_thread();
    let mut kb = crate::common::load_kb_with(src);
    assert_eq!(
        anthill_core::kb::resolve::value_dispatches_by_this_thread() - before,
        0,
        "the load: a member found from the value"
    );
    for (rule, want) in [("below", "none"), ("past", "none"), ("inside", "some[value = 99]")] {
        let before = anthill_core::kb::resolve::value_dispatches_by_this_thread();
        // The rule's column is `Option` at a `T` its body leaves open: the query writes it, as a
        // file's must (077 S3.5c).
        let rows = crate::common::pattern_unary(
            &mut kb,
            &format!("test.wi8rjk8.isq.{rule}(?r: anthill.prelude.Option[T = anthill.prelude.Int64])"),
        );
        let shown: Vec<(String, bool)> = rows
            .iter()
            .map(|(v, definite)| (anthill_core::kb::typing::type_display_name_value(&kb, v), *definite))
            .collect();
        assert_eq!(shown, vec![(want.to_string(), true)], "{rule}");
        assert_eq!(
            anthill_core::kb::resolve::value_dispatches_by_this_thread() - before,
            0,
            "{rule}: a member found from the value"
        );
    }
}

/// `map.anthill`'s `get(put(?m, ?k2, ?v), ?k) = get(?m, ?k) :- neq(?k, ?k2)` is the law
/// whose own file named this ticket as the reason it stayed untagged, and it is now
/// `@[simp]`. It composes TWO guards: the value guard this ticket added, and the
/// sort-level `requires Eq[T = K]` that `equation_is_requires_guarded` keys on — so it
/// fires only over a carrier that provides `Map`.
///
/// WHAT IS DRIVEN HERE IS THE COMPOSITION, NOT THE STDLIB RULE, and the distinction is
/// stated rather than blurred. The corpus contains NO `Map` provider (`grep 'provides
/// Map\['` over stdlib, examples and tests: zero), and building one means backing
/// `eq` — which `map.anthill` says outright has no backing but a host bridge (WI-650) —
/// so the real law has no redex to fire on anywhere. `Bag` below is `wi596`'s
/// self-representing container spec with `Map`'s shape: `requires Eq[T]`, a concrete
/// carrier that provides it, and the same `get(put(…))` reducing law under the same
/// `neq` guard. It measures that a value guard and a `requires` guard hold at once.
///
/// `stdlib_map_get_law_is_simp_tagged` pins the tag itself; the end-to-end drive of an
/// actual stdlib guarded law is `stdlib_indexed_seq_out_of_bounds_law_fires_to_a_value`,
/// whose sort declares no `requires` and so needs no provider.
#[test]
fn a_value_guard_and_a_requires_guard_compose() {
    const SRC: &str = r#"
namespace test.wi8rjk8req
  import anthill.prelude.{Int64, Option, Eq}
  import anthill.prelude.Option.{some, none}
  import anthill.prelude.PartialEq.{neq}

  sort Bag
    sort K = ?
    requires Eq[T = K]
    operation {
      put(b: Self, key: K) -> Self
      get(b: Self, key: K) -> Option[K]
    }
    -- ONE law, and guarded: `Map`'s unguarded `hit` sibling is deliberately absent, so
    -- that the guard-FALSE row below has nothing else to fire and measures THIS rule.
    rule miss: get(put(?b, ?k2), ?k) <=> get(?b, ?k) :- neq(?k, ?k2) @[simp]
  end

  sort Plain
    entity plain
  end

  sort IntBag
    entity ibag
    provides Bag[K = Int64]
    operation put(b: IntBag, key: Int64) -> IntBag = b
    operation get(b: IntBag, key: Int64) -> Option[Int64] = none
  end

  -- The redexes, typed in an operation body: the rewriter types `miss`'s guard there.
  operation apart() -> Option[Int64] = Bag.get(Bag.put(IntBag.ibag, 2), 1)
  operation same() -> Option[Int64] = Bag.get(Bag.put(IntBag.ibag, 2), 2)
end
"#;
    let mut kb = crate::common::load_kb_with(SRC);
    // The body's call and the head of its first argument, after the load's rewrites.
    let body = |kb: &KnowledgeBase, op: &str| {
        let node = kb.op_body_node(sym(kb, op)).expect("a body").clone();
        let Some(Expr::Apply { pos_args, .. }) = node.as_expr() else {
            panic!("`{op}` is a call: {:?}", node.as_expr())
        };
        // The first argument is an application (`put(…)`) or a nullary name (`ibag`).
        let first = match pos_args[0].as_expr() {
            Some(Expr::Apply { functor, .. }) => kb.local_name_of(*functor).to_string(),
            Some(Expr::VarRef { name }) => kb.local_name_of(*name).to_string(),
            other => panic!("`{op}`'s first argument: {other:?}"),
        };
        (crate::common::head_short(kb, &node), first)
    };
    // get(put(ibag, 2), 1): the keys differ, so `miss` strips the `put`, leaving
    // `get(ibag, 1)` — a rewrite over the STRIPPED bag, not a no-op.
    assert_eq!(
        body(&kb, "test.wi8rjk8req.apart"),
        ("get".to_string(), "ibag".to_string()),
        "`miss` must fire over a carrier that provides Bag AND with `neq(1, 2)` proved",
    );
    // … and the SAME key does not: `neq(2, 2)` is refuted, so the redex stands even
    // though the `requires` guard holds. Both guards must pass, not either.
    assert_eq!(
        body(&kb, "test.wi8rjk8req.same"),
        ("get".to_string(), "put".to_string()),
        "with the keys EQUAL the value guard is refuted, so `miss` must not strip the `put`",
    );

    // And over a carrier that does NOT provide `Bag`, `equation_is_requires_guarded` keeps
    // the law dormant. No typed program writes that redex — `Bag.put(plain, 2)` is refused
    // at load, nothing providing `Bag` at `Plain` — and `kb.simplify` types the one built
    // here as a file types an operation body (077 S3.5c, question 2 (a)): it is refused as
    // the load refuses it, and nothing is rewritten. BACK-OUT, MEASURED (077 S3.5c item 5):
    // with the term rewritten untyped, `simplify` answers the redex as it stands, and this
    // row fails.
    let two = int(&mut kb, 2);
    let one = int(&mut kb, 1);
    let plain = call(&mut kb, "test.wi8rjk8req.Plain.plain", &[]);
    let put_plain = call(&mut kb, "test.wi8rjk8req.Bag.put", &[plain, two]);
    let g_plain = call(&mut kb, "test.wi8rjk8req.Bag.get", &[put_plain, one]);
    let refused = kb
        .simplify(g_plain)
        .expect_err("`Plain` does not provide `Bag`: the redex is refused where it is typed");
    assert!(
        refused.to_string().contains("put.b") && refused.to_string().contains("got Plain"),
        "the inner `put` is refused at its carrier argument: {refused}",
    );
}

/// THE STDLIB LAWS THIS TICKET WOKE, asked through the firing site's OWN predicate
/// (`is_directional_equation`) rather than through a restatement of its two conjuncts —
/// so this cannot claim a law "will fire" on a rule the rewriter would skip.
///
/// It is the SECOND half of a pair, never the whole claim: `nth_oob_lo` is driven to a
/// value in `stdlib_indexed_seq_out_of_bounds_law_fires_to_a_value`, and `Map.get`'s
/// composition with the `requires` guard in `a_value_guard_and_a_requires_guard_compose`.
/// What this adds is the two the drives cannot reach — `nth_oob_hi`, whose guard needs
/// `length` to run (WI-567), and `Map.get`, which has no provider in the corpus to fire
/// over — plus the NEGATIVE rows, which are the point: the laws that stay untagged are
/// asserted untagged, so "wake everything" would go red here and not merely unmeasured.
#[test]
fn the_stdlib_guarded_laws_this_ticket_woke_are_selected_and_the_rest_are_not() {
    let kb = crate::common::load_stdlib_kb();

    for qn in [
        "anthill.prelude.IndexedSeq.nth_oob_lo",
        "anthill.prelude.IndexedSeq.nth_oob_hi",
    ] {
        let rid = kb
            .rule_id_by_qn(qn)
            .unwrap_or_else(|| panic!("{qn} loaded"));
        assert!(
            kb.is_directional_equation(rid),
            "{qn} is a REDUCING guarded law (its RHS is a constant) and must be selected \
             by the firing site's own predicate",
        );
    }
    // `euclid_div` is the labelled member of the untagged family — a LAW, whose LHS is
    // the larger term. Tagging it would orient a non-reduction.
    let euclid = kb
        .rule_id_by_qn("anthill.prelude.EuclideanDomain.euclid_div")
        .expect("euclid_div loaded");
    assert!(
        !kb.is_directional_equation(euclid),
        "`euclid_div` must stay a law: a guard makes an equation CONDITIONAL, the tag \
         makes it a rewrite, and this one does not reduce",
    );

    // The unlabelled ones, found by their LHS functor: `Map.get`'s guarded law is tagged
    // (WI-596's siblings plus this ticket's), `Field.div`'s is not.
    assert_eq!(
        guarded_equation_verdicts(&kb, "anthill.prelude.Map.get"),
        vec![true],
        "the one GUARDED `Map.get` law must be selected — its own file named this ticket \
         as the reason it was untagged",
    );
    assert_eq!(
        guarded_equation_verdicts(&kb, "anthill.prelude.Divisible.div"),
        vec![false],
        "`Field`'s `div(?a, ?b) = mul(?a, recip(?b)) :- neq(?b, 0)` (the `div` here is \
         `Divisible.div`, the one spec that declares it) must NOT be selected: oriented \
         it rewrites every division in the program into a reciprocal multiply",
    );
}

/// `is_directional_equation` for every GUARDED equation whose LHS functor is `op_qn`, in
/// rule order. The census shape `wi596_container_guard_test::simp_law_present` uses,
/// narrowed to the bodied ones and returning the firing verdict rather than a tag read.
fn guarded_equation_verdicts(kb: &KnowledgeBase, op_qn: &str) -> Vec<bool> {
    let op = sym(kb, op_qn);
    let mut out = Vec::new();
    for rid in kb.live_rule_ids_iter() {
        if !kb.has_equational_head(rid) || kb.rule_body_nodes(rid).is_empty() {
            continue;
        }
        let Some(head) = kb.fact_head_term(rid) else {
            continue;
        };
        let lhs = match kb.get_term(head) {
            Term::Fn { pos_args, .. } if pos_args.len() == 2 => pos_args[0],
            _ => continue,
        };
        let lhs_functor = match kb.get_term(lhs) {
            Term::Fn { functor, .. } => *functor,
            _ => continue,
        };
        if lhs_functor == op {
            out.push(kb.is_directional_equation(rid));
        }
    }
    out
}

// ── 5. what the guard BINDS, and where it must not decide ───────────────
//
// All three rows below come from the `/code-review` pass on this ticket. Each names a
// site the widening reached that the first cut did not guard, and each was DRIVEN both
// ways before the fix went in — none is a code-read.

/// A variable bound ONLY BY THE GUARD and used in the RHS is the standard conditional-
/// rewrite idiom (`stream.anthill` writes six of them), and the first cut of this ticket
/// threw the witness away.
///
/// MEASURED BEFORE THE FIX: this fired to `wrap(v: <unbound Global>)` — a WRONG value,
/// not an absent rewrite, which is the worse half of that pair. `guard_verdict` now
/// returns the proof's bindings for the RHS variables the head match left open, and the
/// fire site builds the RHS with them.
///
/// BACK OUT the `HoldsWith` arm (return `HoldsUnchanged` unconditionally) and this row
/// goes red while every other row in this file stays green: nothing else in the suite
/// writes a guard that BINDS.
#[test]
fn a_variable_the_guard_binds_reaches_the_right_hand_side() {
    const SRC: &str = r#"
namespace test.wi8rjk8bind
  import anthill.prelude.{Int64}

  sort Boxed
    entity wrap(v: Int64)
  end

  fact src(1, 42)

  sort Lib
    operation pick(x: Int64) -> Boxed = wrap(v: 0)
    rule h: pick(?a) <=> wrap(v: ?p) :- src(?a, ?p) @[simp]
  end
end
"#;
    let mut kb = crate::common::load_kb_with(SRC);
    let t = call_ints(&mut kb, "test.wi8rjk8bind.Lib.pick", &[1]);
    let out = kb.simplify(t).expect("the term types");
    assert_eq!(
        head_name(&kb, out),
        "test.wi8rjk8bind.Boxed.wrap",
        "the guard holds at `pick(1)`, so the rewrite must fire",
    );
    let field = match kb.get_term(out) {
        Term::Fn { named_args, .. } => named_args
            .iter()
            .find(|(k, _)| kb.local_name_of(*k) == "v")
            .map(|(_, v)| *v)
            .expect("the `v` field"),
        other => panic!("expected a `wrap` entity, got {other:?}"),
    };
    assert_eq!(
        kb.get_term(field),
        &Term::Const(Literal::Int(42)),
        "`?p` is bound by the GUARD (`src(1, ?p)`), so the RHS must carry 42 — an \
         unbound variable here is a wrong value, not a declined rewrite; got {:?}",
        kb.get_term(field),
    );

    // …and the guard-FALSE direction on the same rule: no `src` row for 2.
    let miss = call_ints(&mut kb, "test.wi8rjk8bind.Lib.pick", &[2]);
    assert_eq!(
        kb.simplify(miss).expect("the term types"),
        miss,
        "no `src(2, ?p)` row, so the guard is refuted and nothing fires",
    );
}

/// WI-20261202-KDHQQ — a guard that BINDS what the rewrite builds with fires only from a
/// search that could not have missed a second witness. `src(1, ?p)` has the definite answer
/// `42` and a second clause that FLOUNDERS (`?q` is bound by nothing), which may hold another:
/// the rewrite would build with whichever the search reached first, so it declines, as it
/// does for two witnesses. A guard over the same relation that only TESTS still fires — one
/// witness is the whole answer there — and a second clause the search REFUTES leaves the
/// binding guard firing: nothing was dropped.
///
/// BACK OUT the decline in `guard_verdict` (`guard_search_incomplete`) and the first
/// assertion goes red (`pick(1)` fires to `wrap(v: 42)`); back out its `truncated` half alone
/// and the third (the cut search) does; the second and the last pass either way, by design.
#[test]
fn a_binding_guard_that_may_have_missed_a_witness_does_not_fire() {
    const SRC: &str = r#"
namespace test.wi8rjk8unseen
  import anthill.reflect.{SortDomainFill}
  import anthill.prelude.{Int64}

  sort Boxed
    entity wrap(v: Int64)
  end

  fact src(1, 42)
  rule src(?a, ?p) :- SortDomainFill[Int64].fill(?q), Int64.lt(1, ?q), Int64.lt(?q, 0)

  sort Lib
    operation pick(x: Int64) -> Boxed = wrap(v: 0)
    rule h: pick(?a) <=> wrap(v: ?p) :- src(?a, ?p) @[simp]
    operation seen(x: Int64) -> Int64 = 0
    rule s: seen(?a) <=> 7 :- src(?a, ?p) @[simp]
  end
end
"#;
    let mut kb = crate::common::load_kb_with(SRC);
    let t = call_ints(&mut kb, "test.wi8rjk8unseen.Lib.pick", &[1]);
    assert_eq!(
        kb.simplify(t).expect("the term types"),
        t,
        "`src(1, ?p)` answered 42 and dropped a floundering branch that may hold another \
         witness: the rewrite is not determined, so nothing fires",
    );
    let seen = call_ints(&mut kb, "test.wi8rjk8unseen.Lib.seen", &[1]);
    let out = kb.simplify(seen).expect("the term types");
    assert_eq!(
        kb.get_term(out),
        &Term::Const(Literal::Int(7)),
        "a guard that only TESTS fires on its one definite witness, whatever was dropped",
    );

    // A second clause CUT at the depth limit, nothing dropped: `deep` nests for ever. The
    // search is truncated, a second witness may lie past the cut, and the rewrite declines as
    // it does for a dropped branch.
    let cut = SRC
        .replace("namespace test.wi8rjk8unseen", "namespace test.wi8rjk8cut")
        .replace(
            "rule src(?a, ?p) :- SortDomainFill[Int64].fill(?q), Int64.lt(1, ?q), Int64.lt(?q, 0)",
            "rule src(?a, ?p) :- deep(?a, ?p)\n  rule deep(?a, ?p) :- deep(?a, ?p)",
        );
    let mut kb = crate::common::load_kb_with(&cut);
    let t = call_ints(&mut kb, "test.wi8rjk8cut.Lib.pick", &[1]);
    assert_eq!(
        kb.simplify(t).expect("the term types"),
        t,
        "`src(1, ?p)` answered 42 and its search was cut at the depth limit: nothing fires",
    );

    let refuted = SRC
        .replace("namespace test.wi8rjk8unseen", "namespace test.wi8rjk8refuted")
        .replace(
            "rule src(?a, ?p) :- SortDomainFill[Int64].fill(?q), Int64.lt(1, ?q), Int64.lt(?q, 0)",
            "fact other(2, 5)\n  rule src(?a, ?p) :- other(?a, ?p)",
        );
    let mut kb = crate::common::load_kb_with(&refuted);
    let t = call_ints(&mut kb, "test.wi8rjk8refuted.Lib.pick", &[1]);
    let out = kb.simplify(t).expect("the term types");
    assert_eq!(
        head_name(&kb, out),
        "test.wi8rjk8refuted.Boxed.wrap",
        "a second clause the search REFUTES drops nothing, so the one witness determines it",
    );
}

/// A BOUND ON A VARIABLE THE GUARD BINDS WAITS FOR THE GUARD (user, 2026-12-05: "Y is unfilled -
/// delay"). `?p` is only on the right side, so the match leaves it unfilled and its bound `Int64`
/// cannot be read there. It is read on the guard's witness: `pick(1)` fires to `wrap(42)`, and
/// `pick(2)`, whose witness `"a"` is no `Int64`, stands. `src` has a rule among its clauses, so a
/// goal on it is matched against every head (S3.4) and the witness reaches the bound: two facts
/// would select `src(2, "a")` out by type before the guard answered. At load the bound is not
/// decided, so the typer does not apply the equation, and an operation body's `pick(1)` is refused:
/// `pick` has no body (user, 2026-12-05: "refuse"). `pick` is no sort's operation: a sort with
/// operations is a spec, and a call of its operation in its own body reaches its provider.
///
/// BACK OUT the delay (`fire_simp_equation`'s first read under `UnfilledBound::Decline`) and
/// `pick(1)` stands. Back out the second read (the bounds that waited not decided on the witness)
/// and `pick(2)` fires to `wrap("a")`. Read the typer's bounds under `UnfilledBound::Delay` and
/// the load applies the equation to `drive`'s call, so nothing is refused. Each MEASURED
/// 2026-12-05 over all of `wi_tests`. Each fails `the_bound_that_waited_rewrites_an_occurrence_goal`
/// too, and the first 8j8ng's `a_variable_only_on_a_laws_right_side_is_its_conditions`.
#[test]
fn a_bound_the_guard_fills_waits_for_the_guard() {
    const SRC: &str = r#"
namespace test.wi8rjk8wait
  import anthill.prelude.{Int64, String}

  sort Boxed
    entity wrap(v: Int64)
  end

  fact src(1, 42)
  rule src(2, ?v) :- ?v <=> "a"

  operation pick(x: Int64) -> Boxed
  rule h: pick(?a) <=> wrap(?p: Int64) :- src(?a, ?p) @[simp]
end
"#;
    let mut kb = crate::common::load_kb_with(SRC);
    let t = call_ints(&mut kb, "test.wi8rjk8wait.pick", &[1]);
    let out = kb.simplify(t).expect("the term types");
    assert_eq!(
        head_name(&kb, out),
        "test.wi8rjk8wait.Boxed.wrap",
        "the witness `42` is an `Int64`, so `pick(1)` fires; got {:?}",
        kb.get_term(out),
    );
    let field = match kb.get_term(out) {
        Term::Fn { pos_args, named_args, .. } => {
            let args: Vec<TermId> = pos_args.iter().copied().chain(named_args.iter().map(|&(_, v)| v)).collect();
            let [field] = args[..] else {
                panic!("`wrap` has one field, got {:?}", kb.get_term(out));
            };
            field
        }
        other => panic!("expected a `wrap` entity, got {other:?}"),
    };
    assert_eq!(kb.get_term(field), &Term::Const(Literal::Int(42)), "the guard's witness");

    let refuted = call_ints(&mut kb, "test.wi8rjk8wait.pick", &[2]);
    assert_eq!(
        kb.simplify(refuted).expect("the term types"),
        refuted,
        "the witness `\"a\"` is no `Int64`: the bound that waited refutes it, and nothing fires",
    );

    let errs = crate::common::load_errors_of(&SRC.replace(
        "  rule h:",
        "  operation drive() -> Boxed = pick(1)\n  rule h:",
    ));
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert!(
        errs[0].contains("has no body, and no `@[simp]` equation of it rewrote this call"),
        "the load does not apply the equation, and the call has nothing to run: {errs:?}"
    );
}

/// `qn`'s one written body goal, its `<=>`, opened and rewritten by the resolver's own rewriter
/// as the occurrence it is — the path a search with `simplify: true` takes (`proof … by
/// derivation` is one) — and lowered to a term. Since 077 S3b step 5 the body holds two goals
/// more, which the clause does not write: its column, which its typing types at the equation's
/// result sort, is a check-only one, with its type's `check` in front and its dictionary read
/// after.
fn rewritten_body_goal(kb: &mut KnowledgeBase, qn: &str) -> TermId {
    use anthill_core::eval::Value;
    use anthill_core::kb::subst::Substitution;
    let rid = kb.rule_id_by_qn(qn).unwrap_or_else(|| panic!("rule {qn}"));
    let (goals, _) = kb.with_fresh_vars(rid, &Substitution::new());
    let unify = kb.resolve_symbol("anthill.kernel.unify");
    let written: Vec<_> = goals
        .iter()
        .filter(|g| matches!(g.as_expr(), Some(Expr::Apply { functor, .. }) if *functor == unify))
        .collect();
    let [goal] = &written[..] else {
        panic!("{qn} has one `<=>` goal, got {} among {} goals", written.len(), goals.len());
    };
    let goal = Value::Node(std::rc::Rc::clone(goal));
    let (out, _) = kb.apply_eq_rules(&goal, 100, &Substitution::new());
    anthill_core::kb::node_occurrence::value_to_term(kb, &out).expect("a goal has a term")
}

/// The value `t`'s `unify(?r, value)` goal unifies with, if it is `wrap(n)`: `n`.
fn unified_wrap_int(kb: &KnowledgeBase, t: TermId) -> Option<i64> {
    let Term::Fn { pos_args, .. } = kb.get_term(t) else {
        return None;
    };
    wrap_int(kb, *pos_args.get(1)?)
}

/// `n`, if `value` is `wrap(n)`, its one field the integer `n` and nothing around it.
fn wrap_int(kb: &KnowledgeBase, value: TermId) -> Option<i64> {
    let Term::Fn {
        functor,
        pos_args,
        named_args,
    } = kb.get_term(value)
    else {
        return None;
    };
    if kb.local_name_of(*functor) != "wrap" {
        return None;
    }
    let args: Vec<TermId> = pos_args.iter().copied().chain(named_args.iter().map(|&(_, v)| v)).collect();
    match args[..] {
        [field] => match kb.get_term(field) {
            Term::Const(Literal::Int(n)) => Some(*n),
            _ => None,
        },
        _ => None,
    }
}

/// THE BOUND THAT WAITED, ON AN OCCURRENCE. A rule body's goal is an occurrence, and the
/// resolver rewrites it from the right side AS WRITTEN (`instantiate_rhs_verbatim`), not from
/// the head term `kb.simplify` reifies. The written `?p: Int64` must be `?p` there, as the head
/// term's is: `?r <=> pick(1)` rewrites to `?r <=> wrap(42)`, and `pick(2)` stands.
///
/// FAILS with the right side's typed variable kept as its mark (the `lowering_equation_rhs` arm
/// of `build_body_atom_occurrence_inner`'s strip): the rewrite is `wrap(v: typed_var(42))`
/// (found by /code-review). FAILS with the delay backed out: `pick(1)` stands. FAILS with the
/// second read left out: `pick(2)` fires to `wrap("a")`. FAILS with the typer delaying the bound
/// too: it reads no bound on the witness, so the load rewrites `q2`'s `pick(2)` to `wrap("a")`
/// and refuses it ("expected Int64, got String"). Each MEASURED 2026-12-05 over all of
/// `wi_tests`. `a_bound_the_guard_fills_waits_for_the_guard` drives the same equation on a term,
/// which is rewritten from the head term and passes with the mark kept.
#[test]
fn the_bound_that_waited_rewrites_an_occurrence_goal() {
    const SRC: &str = r#"
namespace test.wi8rjk8occ
  import anthill.prelude.{Int64, String}

  sort Boxed
    entity wrap(v: Int64)
  end

  fact src(1, 42)
  rule src(2, ?v) :- ?v <=> "a"

  operation pick(x: Int64) -> Boxed
  rule h: pick(?a) <=> wrap(?p: Int64) :- src(?a, ?p) @[simp]

  rule q1(?r) :- ?r <=> pick(1)
  rule q2(?r) :- ?r <=> pick(2)
end
"#;
    let mut kb = crate::common::load_kb_with(SRC);
    let fired = rewritten_body_goal(&mut kb, "test.wi8rjk8occ.q1");
    assert_eq!(
        unified_wrap_int(&kb, fired),
        Some(42),
        "`pick(1)` rewrites to `wrap(42)`, the guard's witness and nothing around it; got {}",
        anthill_core::persistence::print::TermPrinter::new(&kb).print_term(fired),
    );
    let stood = rewritten_body_goal(&mut kb, "test.wi8rjk8occ.q2");
    let unified = match kb.get_term(stood) {
        Term::Fn { pos_args, .. } => pos_args.get(1).copied(),
        _ => None,
    };
    assert_eq!(
        unified.map(|t| head_name(&kb, t)).as_deref(),
        Some("test.wi8rjk8occ.pick"),
        "`pick(2)`'s witness `\"a\"` is no `Int64`, and the call stands; got {}",
        anthill_core::persistence::print::TermPrinter::new(&kb).print_term(stood),
    );
}

/// A TYPED VARIABLE ON BOTH SIDES IS ITS VARIABLE IN THE REWRITE. The match fills `?a`, so its
/// bound is read there, and the equation applies at load too. Its right side as written held
/// the mark, so each call the typer rewrote held it as well: `operation d3() -> Boxed =
/// pk3(5)`, and the rule body `?r <=> pk3(5)`, were refused at load ("type mismatch in
/// typed_var.apply … unknown functor"). Now `d3`'s stored body is `wrap(5)`, and the resolver
/// rewrites the rule body's goal to `?r <=> wrap(5)`.
///
/// FAILS with the right side's typed variable kept as its mark (the same back-out as the row
/// above): the load is refused. Passes under the delay's three back-outs, by design: nothing here
/// waits. MEASURED 2026-12-05 over all of `wi_tests`.
#[test]
fn a_typed_variable_on_both_sides_is_its_variable_in_the_rewrite() {
    const SRC: &str = r#"
namespace test.wi8rjk8both
  import anthill.prelude.{Int64}

  sort Boxed
    entity wrap(v: Int64)
  end

  operation pk3(x: Int64) -> Boxed
  rule h3: pk3(?a) <=> wrap(?a: Int64) @[simp]

  operation d3() -> Boxed = pk3(5)
  rule q3(?r) :- ?r <=> pk3(5)
end
"#;
    let errs = crate::common::load_errors_of(SRC);
    assert!(errs.is_empty(), "the calls are rewritten to `wrap(5)`: {errs:?}");
    let mut kb = crate::common::load_kb_with(SRC);
    let d3 = sym(&kb, "test.wi8rjk8both.d3");
    let body = std::rc::Rc::clone(kb.op_body_node(d3).expect("d3 has a body node"));
    let body = anthill_core::kb::node_occurrence::try_occurrence_to_term(&mut kb, &body)
        .expect("d3's body has a term");
    assert_eq!(
        wrap_int(&kb, body),
        Some(5),
        "d3's body is `wrap(5)`; got {}",
        anthill_core::persistence::print::TermPrinter::new(&kb).print_term(body),
    );
    let goal = rewritten_body_goal(&mut kb, "test.wi8rjk8both.q3");
    assert_eq!(
        unified_wrap_int(&kb, goal),
        Some(5),
        "the rule body's `pk3(5)` rewrites to `wrap(5)`; got {}",
        anthill_core::persistence::print::TermPrinter::new(&kb).print_term(goal),
    );
}

/// A guard over SYMBOLIC OPERATION PARAMETERS must not be decided at compile time.
///
/// At the typer a parameter reaches a guard as a `var_ref` reflect term, and a scalar
/// builtin reads one as an ordinary ground constant — so `neq(var_ref(p), var_ref(q))`
/// succeeds STRUCTURALLY over two parameters that may be equal at run time.
/// `step_init` has this guard (WI-537/WI-067) but only under a Γ overlay, which a guard
/// search does not carry, so `guard_verdict` makes the test itself.
///
/// THE FIXTURE IS HETEROGENEOUS ON PURPOSE, which is what makes it a measurement rather
/// than an observation that nothing happened: the GROUND sibling `pick(1, 2)` folds to
/// `1` in the same program, so "the symbolic one did not fire" cannot be the typer
/// declining to fire `pk` at all.
///
/// MEASURED BOTH WAYS. Back out the open-world test in `guard_verdict` and
/// `caller_sym`'s body becomes `var_ref(p)` — the rewrite applied — while
/// `caller_ground` is `Const(1)` either way.
#[test]
fn a_guard_over_symbolic_parameters_declines_at_the_typer() {
    const SRC: &str = r#"
namespace test.wi8rjk8ow
  import anthill.prelude.{Int64}
  import anthill.prelude.PartialEq.{neq}

  sort Lib
    operation pick(x: Int64, y: Int64) -> Int64
    rule pk: pick(?a, ?b) <=> ?a :- neq(?a, ?b) @[simp]

    operation caller_ground() -> Int64 = pick(1, 2)
    operation caller_sym(p: Int64, q: Int64) -> Int64 = pick(p, q)
  end
end
"#;
    let kb = crate::common::load_kb_with(SRC);

    let ground = kb
        .op_body_node(sym(&kb, "test.wi8rjk8ow.Lib.caller_ground"))
        .expect("caller_ground has a body");
    assert!(
        matches!(ground.as_expr(), Some(Expr::Const(Literal::Int(1)))),
        "the CONTROL: `neq(1, 2)` is decidable from the program text, so the guard \
         holds and the call folds to 1; got {:?}",
        ground.as_expr(),
    );

    let symbolic = kb
        .op_body_node(sym(&kb, "test.wi8rjk8ow.Lib.caller_sym"))
        .expect("caller_sym has a body");
    assert_eq!(
        crate::common::head_short(&kb, &symbolic),
        "pick",
        "`neq(p, q)` over two PARAMETERS is not decidable at compile time — `p` and `q` \
         may be equal at run time — so the call must be left standing. A `var_ref(p)` \
         body here is the structural mis-decision this row exists for; got {:?}",
        symbolic.as_expr(),
    );
}
