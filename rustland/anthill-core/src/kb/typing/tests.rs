//! `#[cfg(test)]` modules extracted from `kb/typing.rs` (WI-20260830-009H2).
//!
//! The typer's own unit tests: 26 modules, 5171 lines of them under a 21-line header.
//! The moved span carries 179 lines of OUTER doc comment belonging to 14 of the modules —
//! lifting a module without its doc comment orphans the comment and the crate stops parsing,
//! so the extraction asserted that a blank line precedes every block it moved.
//!
//! TWO things changed in the moved text and nothing else. First, one extra hop on each
//! `super::` path (`super::super::`), because these modules are now children of
//! `typing::tests` rather than of `typing` directly; nothing had to be made public, since a
//! descendant module may name its ancestors' private items. Second, `cargo fmt` then ran over
//! this file and re-wrapped some of it (visibly in four modules). So diffing this file
//! against the pre-split `typing.rs` will NOT come back clean — expect reflow as well as the
//! hop. Neither touches what the tests assert.
//!
//! WHAT THIS DID NOT DO, so the file's existence is not read as more than it is. `typing.rs`
//! is still ONE module of 67402 lines — the tests were 6.8% of it, so navigability is barely
//! improved. The rest does not come apart: 903 of its 1001 free functions fall in a single
//! call-graph community (3.3% of call edges cross), and the six boundaries WI-009H2 proposed
//! overlap 79-100% in transitive reach, with 273 functions reachable from every one of them.
//! There is no semantic seam here to cut along; a further split would be arbitrary layering.
//!
//! SUPERSEDED IN PART (2026-09-23): at 84096 lines the typer was split into topical files
//! under `typing/` for NAVIGATION — see `typing.rs`'s module doc. The finding above still
//! holds: those files share one namespace (`use super::*`) and are not encapsulation
//! boundaries. These tests still reach the typer through `super::super::`, unchanged.

/// WI-20260829-K0E8T — the witness leg's GATE must not allocate before it refuses.
#[cfg(test)]
mod k0e8t_witness_gate_test {
    //! [`super::super::bare_sort_compatible`] ran `kb.make_sort_ref(a)` UNCONDITIONALLY, ahead
    //! of the gate that answers `false` for 1263 of the 1267 entries a full `stdlib/`
    //! load makes (the census is in [`super::super::witness_provides_admissibly`]'s doc). That
    //! is not primarily a speed defect — 41 ns per compare, 50 µs of a 168 ms load — but
    //! a HYGIENE one: `make_sort_ref` is `TermStore::alloc`, and on a hash-cons HIT
    //! `alloc` still bumps a refcount that nothing on this path decrements, so every
    //! refused compare left the actual sort's term one reference heavier, permanently.
    //!
    //! THE REFCOUNT IS THE OBSERVABLE, NOT `TermStore::len`. `Ref(Int64)` is interned
    //! long before any of these compares run, so the eager mint added no SLOT — which is
    //! exactly why the defect was invisible until it was counted.
    //!
    //! TWO BACK-OUTS, AND THE ROWS SEPARATE THEM — which is why row 3 exists at all:
    //!
    //!   * THE HOIST (`WitnessActual::Term(kb.make_sort_ref(a))` restored at the bare
    //!     arm): rows 1 and 2 fail by exactly +1 per compare (MEASURED, 458 → 459), and
    //!     so does row 3.
    //!   * `find_sort_ref` ONLY (`Self::Bare(s) => kb.make_sort_ref(s)` in
    //!     [`super::super::WitnessActual::value`]): row 3 alone fails, by exactly +10 for its 10
    //!     compares (MEASURED, 8 → 18). Rows 1 and 2 pass — they refuse before the mint
    //!     either way, which is the residual /code-review found in the first cut.
    //!
    //! WHAT PASSES EITHER WAY BY DESIGN: every `types_compatible` verdict the rows assert
    //! — neither change answers a question differently, and a test that only checked the
    //! verdict would measure nothing at all.
    use super::super::{spec_as_its_providers, types_compatible, TermIdView};
    use crate::intern::Symbol;
    use crate::kb::subst::Substitution;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;

    fn sym(kb: &KnowledgeBase, qn: &str) -> Symbol {
        kb.try_resolve_symbol(qn)
            .unwrap_or_else(|| panic!("resolve {qn}"))
    }

    /// `reps` bare↔bare compares of `actual_qn` against `expected_qn`, each asserted to
    /// answer `expect`, with the refcount of the ACTUAL's `Ref` term either side. The
    /// fixture's own `make_sort_ref` is included in `before`, so the pair differs only by
    /// what the compares themselves minted.
    ///
    /// ASKED AS A BOUND (WI-20261005-KSSA4): the witness leg answers a rule variable's
    /// bound and nothing else — at a value position a provider of a spec with a carrier
    /// parameter is not a value of it, and the leg returns before its gate.
    fn refcount_across_compares(
        kb: &mut KnowledgeBase,
        actual_qn: &str,
        expected_qn: &str,
        expect: bool,
        reps: usize,
    ) -> (u32, u32) {
        let (a, e) = (sym(kb, actual_qn), sym(kb, expected_qn));
        let at = kb.make_sort_ref(a);
        let et = kb.make_sort_ref(e);
        let before = kb.terms.refcount(at);
        spec_as_its_providers(kb, |kb| {
            for _ in 0..reps {
                let mut subst = Substitution::new();
                assert_eq!(
                    types_compatible(kb, &mut subst, &TermIdView(at), &TermIdView(et)),
                    expect,
                    "{actual_qn} <: {expected_qn} must answer {expect} for this row to \
                     measure the path it names"
                );
            }
        });
        (before, kb.terms.refcount(at))
    }

    /// ROW 1 — THE COMMON SHAPE: the expected side is a sort nothing provides, so the
    /// `by_spec_base` bucket is empty and the gate refuses off a single lookup, never
    /// entering the decoder. 1263 of the 1267 stdlib-load entries are this row.
    #[test]
    fn a_gate_refusing_on_an_empty_bucket_mints_nothing() {
        let mut kb = load_stdlib(None);
        let (before, after) = refcount_across_compares(
            &mut kb,
            "anthill.prelude.Int64",
            "anthill.prelude.String",
            false,
            1,
        );
        assert_eq!(
            after, before,
            "a refused compare re-minted `Ref(Int64)`: the mint is back ahead of the gate"
        );
    }

    /// ROW 2 — THE GATE DOES REAL WORK AND STILL REFUSES. `FiniteCollection` is the very
    /// spec WI-20260829-N01PY's leg exists for and carries 6 provisions in `stdlib/`,
    /// none of them witnessed on `Int64`. Distinct from row 1 because the hoist has to
    /// clear the WHOLE gate, not merely the bucket lookup: a repair that minted after the
    /// emptiness check but before the provision walk would pass row 1 and fail here.
    #[test]
    fn a_gate_that_walks_provisions_and_refuses_mints_nothing() {
        let mut kb = load_stdlib(None);
        let (before, after) = refcount_across_compares(
            &mut kb,
            "anthill.prelude.Int64",
            "anthill.prelude.FiniteCollection",
            false,
            1,
        );
        assert_eq!(
            after, before,
            "the provision walk found no witness row yet still minted `Ref(Int64)`"
        );
    }

    /// A BARE WITNESSED CARRIER — the WI-20260829-N01PY shape, and the only one that
    /// reaches [`super::super::WitnessActual::value`] at all. `Plain` has no type parameters, so
    /// it compares at `(sort_ref, sort_ref)`; `PlainWitness` files the provision under
    /// ITSELF, which is what makes the carrier-keyed `sort_provides_admissibly` miss and
    /// the witness leg answer.
    const WITNESSED: &str = r#"
namespace k0e8t
  sort Cap
    sort C = ?
    sort Element = ?
    operation get(c: C) -> Element
  end

  sort Plain
    import anthill.prelude.Int64
    entity plain(v: Int64)
  end

  sort PlainWitness
    import anthill.prelude.Int64
    import k0e8t.{Cap, Plain}
    import k0e8t.Plain.plain
    provides Cap[C = Plain, Element = Int64]
    operation get(p: Plain) -> Int64 = match p case plain(x) -> x
  end
end
"#;

    /// ROW 3 — AN ACCEPTED COMPARE, WHICH THE HOIST ALONE DOES NOT COVER. Rows 1 and 2
    /// both refuse, so they are satisfied by a repair that merely moves the mint past the
    /// gate; a compare that gets THROUGH the gate still calls
    /// [`super::super::WitnessActual::value`], and `alloc` increfs on a hash-cons hit. Ten
    /// compares of one pair, so the assertion is about GROWTH rather than a single
    /// reference: with `make_sort_ref` alone the refcount rises by exactly 10.
    ///
    /// Found by /code-review, which named this as the uncovered residual of the first cut.
    #[test]
    fn an_accepted_witness_compare_does_not_grow_the_refcount() {
        let mut kb = load_stdlib(Some(WITNESSED));
        let (before, after) =
            refcount_across_compares(&mut kb, "k0e8t.Plain", "k0e8t.Cap", true, 10);
        assert_eq!(
            after, before,
            "an ACCEPTED witness compare increfs `Ref(Plain)` once per call — \
             `find_sort_ref` is back to `make_sort_ref`"
        );
    }
}

/// WI-20260829-7QVD5 — a `SortGoal` binding answers the same in either spelling of a bare
/// sort, whichever producer built it.
#[cfg(test)]
mod q7vd5_goal_spelling_test {
    //! THE TICKET'S SHAPE, DRIVEN. The witness leg ([`super::super::witness_provides_admissibly`])
    //! puts the RAW actual type into its goal's carrier slot, where declared-field validation
    //! used to canonicalize every bare sort into `Ref(S)` first. The actual here is
    //! `Wrap[S = Direct]` with `Direct` spelled as the nullary `Fn{Direct}` — the spelling
    //! the storage canon keeps for a sort name, and the one the loader gives a concrete
    //! sort in a provision head — so the goal the leg builds is exactly the one the ticket
    //! said would match no candidate.
    //!
    //! WHAT IT FOUND: it does match — the per-call readers were already spelling-neutral
    //! (see [`super::super::spec_resolves_at_bindings`]'s doc for which). A census of every
    //! actual reaching the leg across the `anthill-core` suite found 0 of 42 in a
    //! non-canonical spelling, so no PROGRAM produces this shape today; the rows build the
    //! term directly because that is the only way to reach it.
    //!
    //! WHAT FAILS WHEN BACKED OUT — measured by giving the goal side a RAW-SHAPE reader:
    //! `dispatch_values_match` refusing a bare-sort pair whose two sides are spelled
    //! differently (`Ref` against the nullary `Fn`). Row 1's `Fn{Direct}` half fails, and
    //! nothing else in the stdlib load does — that mutation fired twice, both times in
    //! this row. (Answering by `TermId` identity outright is too blunt to measure this:
    //! the stdlib itself stops loading.) That is the regression this module is for: a new
    //! raw read on the goal side makes the spelling a contract again, and no producer is
    //! asked to honour it any more. Deleting `canonicalize_goal_value` itself moves
    //! nothing here, which is the point — it was compensating for readers that no longer
    //! need it.
    //!
    //! Row 2 passes either way BY DESIGN: it is the control that says the spelling-neutral
    //! read did not become an accept-anything read.
    use super::super::{spec_as_its_providers, types_compatible, TermIdView};
    use crate::intern::Symbol;
    use crate::kb::subst::Substitution;
    use crate::kb::term::{Term, TermId};
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;
    use smallvec::{smallvec, SmallVec};

    const SRC: &str = r#"
namespace q7vd5
  sort Cap
    sort C = ?
    import anthill.prelude.Int64
    operation tag(c: C) -> Int64
  end

  sort Direct
    import anthill.prelude.Int64
    import q7vd5.Cap
    entity direct(v: Int64)
    provides Cap[C = Direct]
    operation tag(d: Direct) -> Int64 = match d case direct(x) -> x
  end

  sort Opaque
    import anthill.prelude.Int64
    entity opaque(v: Int64)
  end

  sort Wrap
    sort S = ?
    entity wrap(inner: S)
  end

  sort WrapWitness
    import anthill.prelude.Int64
    import q7vd5.{Cap, Wrap}
    import q7vd5.Wrap.wrap
    sort S = ?
    requires Cap[C = S]
    provides Cap[C = Wrap[S = S]]
    operation tag(w: Wrap[S = S]) -> Int64 = match w case wrap(i) -> Cap.tag(i)
  end
end
"#;

    fn sym(kb: &KnowledgeBase, qn: &str) -> Symbol {
        kb.try_resolve_symbol(qn)
            .unwrap_or_else(|| panic!("resolve {qn}"))
    }

    /// The bare sort `qn` as a term. It had two spellings, `Ref(S)` and the nullary
    /// `Fn{S}`, which these rows read alike; since WI-20260902-JB6RS the store holds one —
    /// the canon exempts no sort — so the rows drive the witness through that term.
    fn the_carrier(kb: &mut KnowledgeBase, qn: &str) -> TermId {
        let s = sym(kb, qn);
        kb.alloc(Term::Ref(s))
    }

    /// `Wrap[S = inner]`, compared against the bare spec `Cap` — as a rule variable's
    /// bound, the one question the witness leg answers (WI-20261005-KSSA4).
    fn wrap_conforms(kb: &mut KnowledgeBase, inner: TermId) -> bool {
        let wrap = sym(kb, "q7vd5.Wrap");
        let s = sym(kb, "q7vd5.Wrap.S");
        let actual = kb.alloc(Term::Fn {
            functor: wrap,
            pos_args: SmallVec::new(),
            named_args: smallvec![(s, inner)],
        });
        let cap = sym(kb, "q7vd5.Cap");
        let expected = kb.make_sort_ref(cap);
        let mut subst = Substitution::new();
        spec_as_its_providers(kb, |kb| {
            types_compatible(kb, &mut subst, &TermIdView(actual), &TermIdView(expected))
        })
    }

    /// ROW 1 — the witness leg's goal carries `Wrap[S = Direct]`, and it resolves: through
    /// `WrapWitness`'s head, then its `requires Cap[C = S]` at `S := Direct` against
    /// `Direct`'s own provision. (It was driven in both spellings of `Direct`; one term
    /// since WI-20260902-JB6RS.)
    #[test]
    fn a_witness_goal_resolves_through_its_carrier() {
        let mut kb = load_stdlib(Some(SRC));
        let direct = the_carrier(&mut kb, "q7vd5.Direct");
        assert!(
            wrap_conforms(&mut kb, direct),
            "`Wrap[S = Direct]` must conform to `Cap` through the witness"
        );
    }

    /// ROW 2 — CONTROL, passes either way by design: the witness's condition stays
    /// enforced. `Opaque` provides no `Cap`.
    #[test]
    fn an_unmet_witness_condition_is_refused() {
        let mut kb = load_stdlib(Some(SRC));
        let opaque = the_carrier(&mut kb, "q7vd5.Opaque");
        assert!(
            !wrap_conforms(&mut kb, opaque),
            "`Wrap[S = Opaque]` must not conform: `Opaque` provides no `Cap`"
        );
    }
}

#[cfg(test)]
mod wi_1ssxm_surviving_dot_backstop_tests {
    //! WI-20260829-1SSXM — THE BACKSTOP'S ONLY COVERAGE, and it is a unit test because
    //! nothing else can reach it any more.
    //!
    //! [`surviving_dot_apply`] was driven from anthill source by
    //! `wi_n2fhm_find_callback_dot_test::an_unresolvable_dot_never_reaches_the_evaluator`
    //! while `MatchAfterScrutinee` still swallowed its scrutinee's `Err`. Repairing that
    //! swallow took the last producer away: measured on this tree, neutralizing the
    //! error push in `check_operation_bodies` leaves `wi_tests` at 3773/3773, because the
    //! frame now reports the refusal before any stored body is walked. That is the
    //! invariant holding — and it left a live, unexercised guard behind, which
    //! /code-review named.
    //!
    //! So the WALK is driven here directly, over synthetic occurrences, since no PROGRAM
    //! can produce one. These cases pin what the function's doc claims and what its
    //! caller reads: that it finds a surviving dot at depth, that it returns the dot's
    //! RECEIVER (so the refusal can name the sort the member was looked for on, rather
    //! than reporting it unresolved), that it reports the FIRST dot in SOURCE ORDER, and
    //! that it stays silent on a dot-free tree — the last being what makes it a backstop
    //! rather than a refusal of every body.

    use super::super::surviving_dot_apply;
    use crate::kb::node_occurrence::{Expr, NodeOccurrence};
    use crate::kb::KnowledgeBase;
    use crate::span::{SourceId, SourceSpan};
    use std::rc::Rc;

    fn span_at(start: u32) -> SourceSpan {
        SourceSpan::new(SourceId::from_raw(0), start, start + 1)
    }

    /// A leaf to hang dots off: `?recv`.
    fn var_ref(kb: &mut KnowledgeBase, name: &str, at: u32) -> Rc<NodeOccurrence> {
        let name = kb.intern(name);
        NodeOccurrence::new_expr(Expr::VarRef { name }, span_at(at), None)
    }

    /// `<recv>.<member>` — a field-access `DotApply`, the form that survives when dot
    /// dispatch produced `DotDispatchNoMatch` and the refusal was then lost.
    fn dot(kb: &mut KnowledgeBase, recv: &str, member: &str, at: u32) -> Rc<NodeOccurrence> {
        let receiver = var_ref(kb, recv, at);
        let name = kb.intern(member);
        NodeOccurrence::new_expr(
            Expr::DotApply {
                receiver,
                name,
                pos_args: Vec::new(),
                named_args: Vec::new(),
                type_args: Vec::new(),
            },
            span_at(at),
            None,
        )
    }

    fn list(elems: Vec<Rc<NodeOccurrence>>, at: u32) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_expr(Expr::ListLit(elems), span_at(at), None)
    }

    /// DRIVES the backstop: a dot nested under a list literal is found, and the result
    /// carries the member AND the receiver. The receiver is the half the caller needs —
    /// it reads the WI-732 type stamp off it to name the sort; without it the refusal
    /// renders as "the receiver's type is unresolved", which is false whenever the
    /// receiver typed fine and the author simply mistyped the member.
    #[test]
    fn a_surviving_dot_is_found_at_depth_with_its_member_and_receiver() {
        let mut kb = KnowledgeBase::new();
        let body = list(vec![list(vec![dot(&mut kb, "r", "nosuchfield", 10)], 5)], 0);
        let (member, span, receiver) =
            surviving_dot_apply(&body).expect("a surviving DotApply must be found");
        assert_eq!(kb.local_name_of(member), "nosuchfield");
        assert_eq!(
            span.map(|s| s.start),
            Some(10),
            "the dot's own span is reported"
        );
        match receiver.as_expr() {
            Some(Expr::VarRef { name }) => assert_eq!(kb.local_name_of(*name), "r"),
            other => panic!("the dot's own receiver must come back, got {other:?}"),
        }
    }

    /// DRIVES the SOURCE-ORDER claim, which is the reason the walk pushes children in
    /// REVERSE and pops. `and(r.typo1, r.typo2)` must name `typo1`: reporting the LAST
    /// dot would have the author fix it, reload, and only then be told about the first.
    /// RED if the `.rev()` on the child push is dropped — that is the whole content of
    /// this case, and it is invisible to any test with one dot in it.
    #[test]
    fn the_first_dot_in_source_order_is_the_one_reported() {
        let mut kb = KnowledgeBase::new();
        let body = list(
            vec![
                dot(&mut kb, "r", "typo1", 10),
                dot(&mut kb, "r", "typo2", 20),
            ],
            0,
        );
        let (member, _, _) =
            surviving_dot_apply(&body).expect("a surviving DotApply must be found");
        assert_eq!(
            kb.local_name_of(member),
            "typo1",
            "the FIRST dot in source order is reported, not the last",
        );
    }

    /// CONTROL — a tree with no `DotApply` answers `None`. Green with the walk's
    /// `.rev()` removed and with the caller's error push removed; it is what says the
    /// backstop refuses a surviving dot rather than refusing bodies. Every well-typed
    /// body in the corpus takes this path, which is why the guard is silent there.
    #[test]
    fn control_a_dot_free_tree_is_not_refused() {
        let mut kb = KnowledgeBase::new();
        let body = list(vec![list(vec![var_ref(&mut kb, "r", 10)], 5)], 0);
        assert!(
            surviving_dot_apply(&body).is_none(),
            "a body with no DotApply must not be refused",
        );
    }
}

#[cfg(test)]
mod wi323_pattern_type_ann_walker_tests {
    //! WI-323: the two typer pattern-fragment walkers in `typing/rules.rs`
    //! (`check_ho_apply_pattern_occ` and `occurrence_contains_functor`)
    //! early-returned on a Pattern-kind occurrence via `as_expr()`, so an
    //! `ho_apply` smuggled into a `Pattern.Var.type_ann` Expr child evaded the
    //! hereditary-Harrop pattern-fragment rules (1/2/3/3b). WI-319 lifted
    //! Lambda.param / Let.pattern / MatchBranch.pattern to Pattern-kind
    //! occurrences and WI-298 taught six OTHER walkers to descend into pattern
    //! children, but these two were left on the `as_expr()` early-return. The
    //! load path never populates `Pattern.Var.type_ann` today (load.rs
    //! `load_pattern_var` → None), so the defect is latent — these tests build
    //! the occurrence DIRECTLY (the level at which the gap is reproducible) and
    //! assert both walkers now descend into a pattern's type-annotation child.
    use super::super::{
        check_ho_apply_pattern_occ, occurrence_contains_functor, Expr, NodeOccurrence, Pattern,
    };
    use crate::intern::Symbol;
    use crate::kb::term::{Literal, Var};
    use crate::kb::KnowledgeBase;
    use crate::parse::desugar_target as dt;
    use crate::span::{SourceId, SourceSpan};
    use std::rc::Rc;

    fn make_span() -> SourceSpan {
        SourceSpan::new(SourceId::from_raw(0), 0, 10)
    }

    /// `ho_apply(?P, ?x, ?x)` as an Expr-kind occurrence — a rule-3
    /// (duplicate-variable in predicate args) violation, with `ho_apply_sym` as
    /// the functor.
    fn dup_var_ho_apply(ho_apply_sym: Symbol, span: SourceSpan) -> Rc<NodeOccurrence> {
        let pred = NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(0)), span, None);
        let x1 = NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(1)), span, None);
        let x2 = NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(1)), span, None);
        NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: ho_apply_sym,
                pos_args: vec![pred, x1, x2],
                named_args: vec![],
                type_args: vec![],
            },
            span,
            None,
        )
    }

    /// A rule body `let p: <ho_apply(?P,?x,?x)> = 0 in 1` — the ho_apply lives in
    /// the Pattern.Var.type_ann slot. Before WI-323 the walker reached the
    /// pattern child, `as_expr()` returned None, and it early-returned, silently
    /// missing the rule-3 violation. ACCEPTANCE (WI-323).
    #[test]
    fn ho_apply_in_let_pattern_type_ann_triggers_violation() {
        let mut kb = KnowledgeBase::new();
        let ho_apply_sym = kb.intern(dt::qualified(dt::HO_APPLY));
        let rule_sym = kb.intern("test_rule");
        let pat_name = kb.intern("p");
        let span = make_span();

        let ho = dup_var_ho_apply(ho_apply_sym, span);
        let pattern = NodeOccurrence::new_pattern_annotated(
            Pattern::Var { name: pat_name },
            Some(ho),
            span,
            None,
        );
        let value = NodeOccurrence::new_expr(Expr::Const(Literal::Int(0)), span, None);
        let body = NodeOccurrence::new_expr(Expr::Const(Literal::Int(1)), span, None);
        let let_occ = NodeOccurrence::new_expr(
            Expr::Let {
                pattern,
                value,
                body,
            },
            span,
            None,
        );

        let mut errors = Vec::new();
        check_ho_apply_pattern_occ(
            &kb,
            &let_occ,
            ho_apply_sym,
            rule_sym,
            Some(span.span),
            &mut errors,
        );
        assert!(
            !errors.is_empty(),
            "ho_apply in a pattern's type_ann must trigger the rule-fragment violation (WI-323)"
        );
    }

    /// The head-vs-body co-occurrence helper (rules 1/3b) must find a functor
    /// nested in a Pattern's type-annotation Expr child.
    #[test]
    fn occurrence_contains_functor_descends_into_pattern_type_ann() {
        let mut kb = KnowledgeBase::new();
        let ho_apply_sym = kb.intern(dt::qualified(dt::HO_APPLY));
        let pat_name = kb.intern("p");
        let span = make_span();

        let ho = dup_var_ho_apply(ho_apply_sym, span);
        let pattern = NodeOccurrence::new_pattern_annotated(
            Pattern::Var { name: pat_name },
            Some(ho),
            span,
            None,
        );
        assert!(
            occurrence_contains_functor(&pattern, ho_apply_sym),
            "occurrence_contains_functor must find a functor nested in a pattern's type_ann (WI-323)"
        );

        // A pattern with no type_ann must still report false (no spurious match).
        let plain = NodeOccurrence::new_pattern(Pattern::Var { name: pat_name }, span, None);
        assert!(
            !occurrence_contains_functor(&plain, ho_apply_sym),
            "a pattern with no nested functor must not spuriously match"
        );
    }

    /// WITNESS A: root is an EXPR whose pattern carries the annotation — the
    /// PRODUCTION shape (`check_pattern_fragment` runs over a rule body, not
    /// over a bare pattern). The existing test above passes the PATTERN itself
    /// as root, where the popped item and the root coincide.
    #[test]
    fn witness_a_expr_root_finds_functor_in_pattern_annotation() {
        let mut kb = KnowledgeBase::new();
        let ho_apply_sym = kb.intern(dt::qualified(dt::HO_APPLY));
        let pat_name = kb.intern("p");
        let span = make_span();

        let ho = dup_var_ho_apply(ho_apply_sym, span);
        let pattern = NodeOccurrence::new_pattern_annotated(
            Pattern::Var { name: pat_name },
            Some(ho),
            span,
            None,
        );
        let value = NodeOccurrence::new_expr(Expr::Const(Literal::Int(0)), span, None);
        let body = NodeOccurrence::new_expr(Expr::Const(Literal::Int(1)), span, None);
        let let_occ = NodeOccurrence::new_expr(
            Expr::Let {
                pattern,
                value,
                body,
            },
            span,
            None,
        );

        assert!(
            occurrence_contains_functor(&let_occ, ho_apply_sym),
            "an ho_apply inside the let's PATTERN annotation must be found from an Expr root"
        );
    }

    /// WITNESS B: a nested pattern. If the walk pushes the ROOT's children
    /// instead of the popped node's, this never terminates.
    #[test]
    fn witness_b_nested_pattern_terminates() {
        let mut kb = KnowledgeBase::new();
        let ho_apply_sym = kb.intern(dt::qualified(dt::HO_APPLY));
        let c = kb.intern("C");
        let span = make_span();

        let leaf = NodeOccurrence::new_pattern(Pattern::Wildcard, span, None);
        let inner = NodeOccurrence::new_pattern(
            Pattern::Constructor {
                name: c,
                pos_args: vec![leaf],
                named_args: Vec::new(),
            },
            span,
            None,
        );
        let outer = NodeOccurrence::new_pattern(
            Pattern::Constructor {
                name: c,
                pos_args: vec![inner],
                named_args: Vec::new(),
            },
            span,
            None,
        );
        assert!(
            !occurrence_contains_functor(&outer, ho_apply_sym),
            "must terminate and report false"
        );
    }
}

#[cfg(test)]
mod wi417_cycle_tests {
    //! WI-417: the typer's substitution-chain walkers must not overflow the
    //! host stack on a CYCLIC substitution. Normal unification does not mint a
    //! pure value-var cycle (WI-416's cycle closed through a sort-alias hop, now
    //! handled by the `walk_type` guard), so these tests build the cycle
    //! DIRECTLY in the `Substitution` — the level at which the defect is
    //! reproducible — and assert each walker terminates with a representative
    //! rather than recursing to a crash. Before WI-417 these recursed forever
    //! and aborted the test binary (an uncatchable stack overflow), so a
    //! regression here is a loud failure.
    use super::super::{
        walk_pattern_field_type_deep, walk_type, walk_type_value, walk_value_to_resolved,
        PatternSubst,
    };
    use crate::eval::value::Value;
    use crate::kb::subst::Substitution;
    use crate::kb::term::{Term, TermId, Var, VarId};
    use crate::kb::KnowledgeBase;
    use smallvec::SmallVec;

    fn fresh(kb: &mut KnowledgeBase, name: &str) -> VarId {
        let sym = kb.intern(name);
        kb.fresh_var(sym)
    }

    /// Two vars cross-bound through `Value::Term(Var(_))`: `a → b → a`.
    fn term_var_cycle(kb: &mut KnowledgeBase) -> (Substitution, TermId, VarId, VarId) {
        let a = fresh(kb, "A");
        let b = fresh(kb, "B");
        let ta = kb.alloc(Term::Var(Var::Global(a)));
        let tb = kb.alloc(Term::Var(Var::Global(b)));
        let mut subst = Substitution::new();
        subst.bind_value(kb, a, Value::term(tb));
        subst.bind_value(kb, b, Value::term(ta));
        (subst, ta, a, b)
    }

    #[test]
    fn walk_type_terminates_on_term_var_cycle() {
        let mut kb = KnowledgeBase::new();
        let (subst, ta, a, b) = term_var_cycle(&mut kb);
        match kb.get_term(walk_type(&kb, &subst, ta)) {
            Term::Var(Var::Global(v)) => assert!(*v == a || *v == b, "a cycle representative"),
            other => panic!("expected a cycle-representative var, got {other:?}"),
        }
    }

    #[test]
    fn walk_type_value_terminates_on_term_var_cycle() {
        let mut kb = KnowledgeBase::new();
        let (subst, ta, a, b) = term_var_cycle(&mut kb);
        match walk_type_value(&kb, &subst, &Value::term(ta)) {
            Value::Term { id: t, .. } => match kb.get_term(t) {
                Term::Var(Var::Global(v)) => assert!(*v == a || *v == b),
                other => panic!("expected a cycle-representative var, got {other:?}"),
            },
            other => panic!("expected Value::Term(var), got {other:?}"),
        }
    }

    #[test]
    fn walk_pattern_field_type_deep_terminates_on_term_var_cycle() {
        let mut kb = KnowledgeBase::new();
        let (subst, ta, _a, _b) = term_var_cycle(&mut kb);
        // Termination is the property under test (returns instead of crashing).
        let subst = PatternSubst::of(&kb, subst);
        let _ = walk_pattern_field_type_deep(&mut kb, &subst, &Value::term(ta));
    }

    /// `functor(t: child)`.
    fn application(kb: &mut KnowledgeBase, functor: &str, child: TermId) -> TermId {
        let functor = kb.intern(functor);
        let t = kb.intern("t");
        kb.alloc(Term::Fn {
            functor,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_elem((t, child), 1),
        })
    }

    /// `V ↦ F(t: V)` — a receiver's argument holding the very parameter it is bound to, the
    /// `x: Car[V = List[T = V]]` of a sort's own operation, where the argument's `V` is the
    /// ENCLOSING instance's. The parameter is replaced ONCE (WI-20260929-0RP29): walked to a
    /// fixpoint this recursed for ever (MEASURED: the loader's stack overflowed). With the
    /// once-only replacement backed out this test aborts the binary, as this module's others do.
    #[test]
    fn walk_pattern_field_type_deep_replaces_a_parameter_once() {
        let mut kb = KnowledgeBase::new();
        let v = fresh(&mut kb, "V");
        let tv = kb.alloc(Term::Var(Var::Global(v)));
        let arg = application(&mut kb, "F", tv);
        let mut subst = Substitution::new();
        subst.bind_value(&kb, v, Value::term(arg));
        let subst = PatternSubst::of(&kb, subst);
        match walk_pattern_field_type_deep(&mut kb, &subst, &Value::term(tv)) {
            Value::Term { id, .. } => assert_eq!(id, arg, "the argument, its own `V` untouched"),
            other => panic!("expected the argument's term, got {other:?}"),
        }
    }

    /// … AND WHERE NOTHING CYCLES: `A ↦ F(t: B)`, `B ↦ G` reads `A` as `F(t: B)` — the
    /// argument's `B` is the enclosing instance's, not the receiver's `G`. A fixpoint walk
    /// answers `F(t: G)`: with the once-only replacement backed out this test FAILS, and
    /// aborts nothing.
    #[test]
    fn walk_pattern_field_type_deep_keeps_an_arguments_own_parameter() {
        let mut kb = KnowledgeBase::new();
        let a = fresh(&mut kb, "A");
        let b = fresh(&mut kb, "B");
        let ta = kb.alloc(Term::Var(Var::Global(a)));
        let tb = kb.alloc(Term::Var(Var::Global(b)));
        let arg = application(&mut kb, "F", tb);
        let g = kb.intern("G");
        let g = kb.alloc(Term::Ref(g));
        let mut subst = Substitution::new();
        subst.bind_value(&kb, a, Value::term(arg));
        subst.bind_value(&kb, b, Value::term(g));
        let subst = PatternSubst::of(&kb, subst);
        match walk_pattern_field_type_deep(&mut kb, &subst, &Value::term(ta)) {
            Value::Term { id, .. } => assert_eq!(id, arg, "`F(t: B)`, its `B` not the receiver's"),
            other => panic!("expected the argument's term, got {other:?}"),
        }
        // The receiver's own `B` is still its argument.
        match walk_pattern_field_type_deep(&mut kb, &subst, &Value::term(tb)) {
            Value::Term { id, .. } => assert_eq!(id, g),
            other => panic!("expected `G`, got {other:?}"),
        }
    }

    #[test]
    fn walk_value_to_resolved_terminates_on_value_var_cycle() {
        let mut kb = KnowledgeBase::new();
        let a = fresh(&mut kb, "A");
        let b = fresh(&mut kb, "B");
        let mut subst = Substitution::new();
        subst.bind_value(&kb, a, Value::Var(Var::Global(b)));
        subst.bind_value(&kb, b, Value::Var(Var::Global(a)));
        match walk_value_to_resolved(&kb, &subst, Value::Var(Var::Global(a))) {
            Value::Var(Var::Global(v)) => assert!(v == a || v == b, "a cycle representative"),
            other => panic!("expected a cycle-representative var, got {other:?}"),
        }
    }
}

#[cfg(test)]
mod sigma_chain_end_tests {
    //! WI-20260929-020TH: [`super::super::spec_param_binding`] resolves a spec parameter's
    //! binding through σ the same way whichever carrier it rides: read at the END of σ's chain
    //! of variable links (`S ↦ U`, `U ↦ Buf` says `S` is `Buf`), the variables inside what the
    //! chain ends at resolved too, and a chain that comes back on itself ended at one of its
    //! variables. Each σ is built DIRECTLY in the `Substitution`, one row per carrier a link
    //! rides. `wi_020th_two_hop_chain_test`'s programs put a chain of term links, and one
    //! through a value link, into a call's σ; the occurrence link and the cycles are built
    //! here only.
    //!
    //! WHICH ROWS FAIL WHEN A PART IS BACKED OUT, each APPLIED AND RUN:
    //!
    //! * THE WHOLE READ, the parent commit's — one link, a term as σ stored it, any other
    //!   carrier resolved. 3 FAIL: [`a_term_link_is_followed_to_the_binding`] and
    //!   [`an_occurrence_link_is_followed_to_the_binding`] (each reads the variable `U`) and
    //!   [`a_term_binding_is_resolved_inside`].
    //!   [`a_term_reached_through_a_value_link_is_resolved_inside`] passes there, by design: a
    //!   link on the value carrier was resolved in full.
    //! * THE CHAIN FOLLOWED AND A TERM AT ITS END HANDED OVER AS σ STORED IT. 2 FAIL:
    //!   [`a_term_reached_through_a_value_link_is_resolved_inside`] and
    //!   [`a_term_binding_is_resolved_inside`].
    //! * A VARIABLE AT THE CHAIN'S END WALKED LIKE ANY OTHER END, and separately THE CHAIN'S
    //!   OWN GUARD REMOVED: [`a_cycle_of_links_ends_at_one_of_its_variables`] overflows the
    //!   stack under the first and does not return under the second (stopped after 300 s).
    //!   It overflows on the parent commit's read too, at the cycle of value links.
    use super::super::spec_param_binding;
    use crate::eval::value::Value;
    use crate::kb::subst::Substitution;
    use crate::kb::term::{Term, TermId, Var, VarId};
    use crate::kb::KnowledgeBase;
    use crate::span::{SourceId, SourceSpan};
    use smallvec::SmallVec;

    /// `S`, `U` and the sort `Buf`.
    fn vars_and_sort(kb: &mut KnowledgeBase) -> (VarId, VarId, TermId) {
        let s = kb.intern("S");
        let s = kb.fresh_var(s);
        let u = kb.intern("U");
        let u = kb.fresh_var(u);
        let buf = kb.intern("Buf");
        (s, u, kb.alloc(Term::Ref(buf)))
    }

    /// `F(t: child)`.
    fn application(kb: &mut KnowledgeBase, child: TermId) -> TermId {
        let functor = kb.intern("F");
        let t = kb.intern("t");
        kb.alloc(Term::Fn {
            functor,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_elem((t, child), 1),
        })
    }

    /// `F(t: ?X)` with `?X ↦ Buf` bound in `subst`, and the `F(t: Buf)` it resolves to.
    fn open_and_closed(
        kb: &mut KnowledgeBase,
        subst: &mut Substitution,
        buf: TermId,
    ) -> (TermId, TermId) {
        let x = kb.intern("X");
        let x = kb.fresh_var(x);
        let tx = kb.alloc(Term::Var(Var::Global(x)));
        subst.bind_term(kb, x, buf);
        (application(kb, tx), application(kb, buf))
    }

    /// The binding as the TERM it is — which every row but the last resolves to.
    fn binding_term(kb: &mut KnowledgeBase, subst: &Substitution, v: VarId) -> Option<TermId> {
        spec_param_binding(kb, subst, v).map(|bound| match bound {
            Value::Term { id, .. } => id,
            other => panic!("a binding that is a term on every link, read as {other:?}"),
        })
    }

    /// WI-20260829-2NMXA — A TYPE THAT HOLDS A VALUE IS HANDED OVER AS IT RIDES, at the end
    /// of a chain as at its start: `S ↦ U`, `U ↦ Buf[N = 3]` on the occurrence carrier reads
    /// as that occurrence. It was LOWERED to a hash-consed term here while a goal's bindings
    /// were `TermId`s, and this row FAILS with that lowering put back.
    #[test]
    fn a_type_that_holds_a_value_is_read_on_its_carrier() {
        use crate::kb::node_occurrence::{Expr, NodeOccurrence, TypeChild};
        use crate::kb::term::Literal;
        let mut kb = KnowledgeBase::new();
        let (s, u, buf) = vars_and_sort(&mut kb);
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 0);
        let three = NodeOccurrence::new_expr(Expr::Const(Literal::Int(3)), span, None);
        let denoted = kb.make_denoted_occ(three, span, None);
        let n = kb.intern("N");
        let holding = kb.make_parameterized_occ(
            TypeChild::Interned(buf),
            vec![(n, TypeChild::Node(denoted))],
            span,
            None,
        );
        let mut subst = Substitution::new();
        subst.bind_value(&kb, s, Value::Var(Var::Global(u)));
        subst.bind_value(&kb, u, Value::Node(std::rc::Rc::clone(&holding)));
        match spec_param_binding(&mut kb, &subst, s) {
            Some(Value::Node(read)) => assert!(
                std::rc::Rc::ptr_eq(&read, &holding),
                "the occurrence σ bound, not a copy of it"
            ),
            other => panic!("the type on its own carrier, got {other:?}"),
        }
    }

    /// The link a unify of two variables writes: `S ↦ Term(Var(U))`.
    #[test]
    fn a_term_link_is_followed_to_the_binding() {
        let mut kb = KnowledgeBase::new();
        let (s, u, buf) = vars_and_sort(&mut kb);
        let tu = kb.alloc(Term::Var(Var::Global(u)));
        let mut subst = Substitution::new();
        subst.bind_term(&kb, s, tu);
        subst.bind_term(&kb, u, buf);
        assert_eq!(binding_term(&mut kb, &subst, s), Some(buf));
    }

    /// The same link as an occurrence: `S ↦ Node(TypeNode::Var(U))`.
    #[test]
    fn an_occurrence_link_is_followed_to_the_binding() {
        let mut kb = KnowledgeBase::new();
        let (s, u, buf) = vars_and_sort(&mut kb);
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 0);
        let occ = kb.make_type_var_occ(Var::Global(u), span, None);
        let mut subst = Substitution::new();
        subst.bind_value(&kb, s, Value::Node(occ));
        subst.bind_term(&kb, u, buf);
        assert_eq!(binding_term(&mut kb, &subst, s), Some(buf));
    }

    /// The same link on the value carrier, `S ↦ Value::Var(U)`, to a term with a bound
    /// variable inside it: `U ↦ F(t: ?X)`, `?X ↦ Buf`.
    #[test]
    fn a_term_reached_through_a_value_link_is_resolved_inside() {
        let mut kb = KnowledgeBase::new();
        let (s, u, buf) = vars_and_sort(&mut kb);
        let mut subst = Substitution::new();
        let (open, closed) = open_and_closed(&mut kb, &mut subst, buf);
        subst.bind_value(&kb, s, Value::Var(Var::Global(u)));
        subst.bind_term(&kb, u, open);
        assert_eq!(binding_term(&mut kb, &subst, s), Some(closed));
    }

    /// No link at all, the binding a term: `S ↦ F(t: ?X)`, `?X ↦ Buf`.
    #[test]
    fn a_term_binding_is_resolved_inside() {
        let mut kb = KnowledgeBase::new();
        let (s, _, buf) = vars_and_sort(&mut kb);
        let mut subst = Substitution::new();
        let (open, closed) = open_and_closed(&mut kb, &mut subst, buf);
        subst.bind_term(&kb, s, open);
        assert_eq!(binding_term(&mut kb, &subst, s), Some(closed));
    }

    /// `S ↦ U ↦ S` ends at a variable of the cycle, whichever carrier closes it:
    /// term–term, term–value and value–value.
    #[test]
    fn a_cycle_of_links_ends_at_one_of_its_variables() {
        for (first_on_value, second_on_value) in [(false, false), (false, true), (true, true)] {
            let mut kb = KnowledgeBase::new();
            let (s, u, _) = vars_and_sort(&mut kb);
            let ts = kb.alloc(Term::Var(Var::Global(s)));
            let tu = kb.alloc(Term::Var(Var::Global(u)));
            let link = |on_value: bool, to: VarId, term: TermId| {
                if on_value {
                    Value::Var(Var::Global(to))
                } else {
                    Value::term(term)
                }
            };
            let mut subst = Substitution::new();
            subst.bind_value(&kb, s, link(first_on_value, u, tu));
            subst.bind_value(&kb, u, link(second_on_value, s, ts));
            let end = binding_term(&mut kb, &subst, s);
            assert!(
                end == Some(ts) || end == Some(tu),
                "a variable of the cycle, got {end:?} ({first_on_value}, {second_on_value})"
            );
        }
    }
}

#[cfg(test)]
mod wi394_surface_node_binding_tests {
    //! WI-394: a `TermId`-consuming caller (op type-arg write-back at the apply
    //! occurrence, the provider-binding "did it resolve?" probe) that walked a
    //! var resolving to a NON-`Term` carrier — a `Value::Node` denoted / written
    //! effect-row binding — must NOT misread the bare var as unresolved, since
    //! `walk_type` / `walk_type_deep` deliberately STOP at a non-`Term` binding.
    //! `surface_node_binding_to_term` lowers such a binding faithfully to a
    //! `TermId`; a `Term` binding / unbound var / un-lowerable carrier passes
    //! through unchanged (the pre-WI-394 behavior, so all existing term-world
    //! paths are inert).
    use super::super::surface_node_binding_to_term;
    use crate::eval::value::Value;
    use crate::kb::subst::Substitution;
    use crate::kb::term::{Literal, Term, Var};
    use crate::kb::KnowledgeBase;

    fn fresh_var_term(kb: &mut KnowledgeBase, name: &str) -> (Var, Term) {
        let sym = kb.intern(name);
        let vid = kb.fresh_var(sym);
        (Var::Global(vid), Term::Var(Var::Global(vid)))
    }

    #[test]
    fn surfaces_non_term_binding_as_lowered_term() {
        // A var bound to a NON-`Term` value (here `Value::Int`, standing in for
        // any non-`Term` carrier — a `Value::Node`/entity lowers through the
        // same `value_to_term`). The term-only walk would stop at the var; the
        // surface lowers the binding so a TermId consumer sees the real value.
        let mut kb = KnowledgeBase::new();
        let (var, var_t) = fresh_var_term(&mut kb, "V");
        let var_term = kb.alloc(var_t);
        let Var::Global(vid) = var else {
            unreachable!()
        };
        let mut subst = Substitution::new();
        subst.bind_value(&kb, vid, Value::Int(42));
        let out = surface_node_binding_to_term(&mut kb, &subst, var_term);
        assert_ne!(out, var_term, "must not keep the bare var");
        assert!(
            matches!(kb.get_term(out), Term::Const(Literal::Int(42))),
            "expected the lowered Const(Int(42)), got {:?}",
            kb.get_term(out)
        );
    }

    #[test]
    fn passes_through_non_var_term_unchanged() {
        // For a `Value::Term` binding the deep walk already produced a concrete
        // term; the surface sees no var and returns it untouched.
        let mut kb = KnowledgeBase::new();
        let concrete = kb.alloc(Term::Const(Literal::Int(7)));
        let subst = Substitution::new();
        let out = surface_node_binding_to_term(&mut kb, &subst, concrete);
        assert_eq!(out, concrete, "a non-var term passes through");
    }

    #[test]
    fn passes_through_unbound_var_unchanged() {
        let mut kb = KnowledgeBase::new();
        let (_, var_t) = fresh_var_term(&mut kb, "V");
        let var_term = kb.alloc(var_t);
        let subst = Substitution::new();
        let out = surface_node_binding_to_term(&mut kb, &subst, var_term);
        assert_eq!(out, var_term, "an unbound var passes through");
    }

    #[test]
    fn passes_through_term_bound_var_via_walked_input() {
        // A `Value::Term` binding is term-world: even if the surface is handed
        // the raw var, it must NOT treat the `Value::Term` binding as a
        // surface-able non-`Term` carrier (the `matches!(v, Value::Term(_))`
        // guard) — it returns the var, letting the term-world walk handle it.
        let mut kb = KnowledgeBase::new();
        let (var, var_t) = fresh_var_term(&mut kb, "V");
        let var_term = kb.alloc(var_t);
        let Var::Global(vid) = var else {
            unreachable!()
        };
        let concrete = kb.alloc(Term::Const(Literal::Int(7)));
        let mut subst = Substitution::new();
        subst.bind_value(&kb, vid, Value::term(concrete));
        let out = surface_node_binding_to_term(&mut kb, &subst, var_term);
        assert_eq!(out, var_term, "a Term binding is not surfaced here");
    }
}

#[cfg(test)]
mod p3_tests {
    //! WI-342 P3 — carrier-agnostic `unify_types` over `TermView`.
    use super::super::unify_types;
    use crate::eval::value::Value;
    use crate::kb::load::register_prelude;
    use crate::kb::node_occurrence::TypeNode;
    use crate::kb::subst::Substitution;
    use crate::kb::term::{Term, Var};
    use crate::kb::term_view::TermIdView;
    use crate::kb::KnowledgeBase;
    use crate::span::{SourceId, SourceSpan};
    use std::rc::Rc;

    fn kb_with_prelude() -> KnowledgeBase {
        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        kb
    }

    fn span() -> SourceSpan {
        SourceSpan::new(SourceId::from_raw(0), 0, 1)
    }

    fn fresh_vid(kb: &mut KnowledgeBase, name: &str) -> crate::kb::term::VarId {
        let sym = kb.intern(name);
        kb.fresh_var(sym)
    }

    /// A fresh inference var `?T` binds to a `Value`-carried `denoted` and
    /// resolves back to it (identity preserved) — the var↔Value-carried path.
    #[test]
    fn unify_var_with_value_carried_denoted() {
        let mut kb = kb_with_prelude();
        let c = kb.intern("c");
        let denoted_occ = kb.make_denoted_occ_ref(c, span(), None);
        let tname = kb.intern("T");
        let vid = kb.fresh_var(tname);
        let var_t = kb.alloc(Term::Var(Var::Global(vid)));

        let mut subst = Substitution::new();
        assert!(unify_types(
            &mut kb,
            &mut subst,
            &TermIdView(var_t),
            &denoted_occ
        ));

        match subst.resolve_as_value(vid) {
            Some(Value::Node(occ)) => {
                assert!(
                    Rc::ptr_eq(occ, &denoted_occ),
                    "binding preserves occurrence identity"
                );
                assert!(matches!(occ.as_type(), Some(TypeNode::Denoted { .. })));
            }
            other => panic!("expected ?T → Value::Node(denoted), got {other:?}"),
        }
    }

    // WI-366: `cross_carrier_denoted_unify` / `ground_denoted_unchanged` deleted
    // with `make_denoted` — they built a GROUND `denoted` term, a carrier no
    // production path produces (every value-in-type mints a `Value::Node` via
    // `make_denoted_occ`). The live Node-denoted unify is covered by
    // `value_value_parameterized_denoted_unify`; mixed TermId-vs-Node dispatch by
    // `occurs_check_var_in_node_tuple_field`.

    /// `bind_value` contradiction via the carrier-aware `views_structurally_equal`
    /// (WI-486): binding a var twice to structurally-equal (distinct `Rc`)
    /// Value-carried types must NOT contradict; to a different one must.
    #[test]
    fn bind_value_structural_eq_no_false_contradiction() {
        let mut kb = kb_with_prelude();
        let vid = fresh_vid(&mut kb, "T");
        let c = kb.intern("c");
        let d = kb.intern("d");
        let occ_c1 = kb.make_denoted_occ_ref(c, span(), None);
        let occ_c2 = kb.make_denoted_occ_ref(c, span(), None); // equal, distinct Rc
        let occ_d = kb.make_denoted_occ_ref(d, span(), None);

        let mut s = Substitution::new();
        s.bind_value(&kb, vid, Value::Node(occ_c1));
        s.bind_value(&kb, vid, Value::Node(occ_c2));
        assert!(
            !s.is_contradiction(),
            "equal Value-carried types must not contradict"
        );
        s.bind_value(&kb, vid, Value::Node(occ_d));
        assert!(
            s.is_contradiction(),
            "a distinct Value-carried type contradicts"
        );
    }
}

#[cfg(test)]
mod wi361_reader_tests {
    //! WI-361 stage 2: the dispatch-key reader `sort_functor_of` classifies via
    //! `type_head`, so it reads the TERM-BACKED form (`Ref(S)` bare sort,
    //! `Fn{S, named}` parameterized — base sort IS the functor) identically to
    //! the deep `sort_ref`/`parameterized` form. Producers still build the deep
    //! form today, so the test manually constructs the term backing to exercise
    //! the migrated path. (The deep-form path stays covered by the wider suite;
    //! the carrier-agnostic classifier itself by `type_extract_test`.)
    use super::super::{extract_sort_ref_sym, sort_functor_of};
    use crate::intern::Symbol;
    use crate::kb::load::register_prelude;
    use crate::kb::term::{Term, TermId};
    use crate::kb::term_view::TermIdView;
    use crate::kb::KnowledgeBase;
    use smallvec::SmallVec;

    fn kb_with_prelude() -> KnowledgeBase {
        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        kb
    }

    /// Term backing `Fn{base, named:[(param, Ref(arg))]}` — a parameterized type
    /// whose base sort IS the functor (no deep `parameterized` wrapper).
    fn term_backed_param(
        kb: &mut KnowledgeBase,
        base: Symbol,
        param: Symbol,
        arg: Symbol,
    ) -> TermId {
        let arg_ref = kb.alloc(Term::Ref(arg));
        let mut named: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named.push((param, arg_ref));
        kb.alloc(Term::Fn {
            functor: base,
            pos_args: SmallVec::new(),
            named_args: named,
        })
    }

    #[test]
    fn sort_functor_of_reads_term_backed_parameterized() {
        let mut kb = kb_with_prelude();
        let list = kb.intern("List");
        let int = kb.intern("Int64");
        let t = kb.intern("T");

        // Term-backed `List[T = Int]` == `Fn{List, named:[(T, Ref(Int))]}` — the
        // functor IS the base sort; pre-migration this returned None.
        let tb = term_backed_param(&mut kb, list, t, int);
        assert_eq!(
            sort_functor_of(&kb, tb),
            Some(list),
            "term-backed Fn{{List,..}} -> List"
        );

        // The same via the real builder `make_parameterized_type` (also term-backed).
        let int_ref = kb.make_sort_ref(int);
        let base = kb.make_sort_ref(list);
        let built = kb.make_parameterized_type(base, &[(t, int_ref)]);
        assert_eq!(
            sort_functor_of(&kb, built),
            Some(list),
            "make_parameterized_type -> List"
        );

        // Term-backed bare sort `Ref(Int)`.
        let bare = kb.alloc(Term::Ref(int));
        assert_eq!(
            sort_functor_of(&kb, bare),
            Some(int),
            "bare Ref(Int64) -> Int64"
        );

        // A structural variant (arrow) has no sort head.
        let unit = kb.intern("Unit");
        let unit_ref = kb.make_sort_ref(unit);
        let arrow = kb.make_arrow_type(unit_ref, unit_ref, &[]);
        assert_eq!(sort_functor_of(&kb, arrow), None, "arrow has no sort head");
    }

    #[test]
    fn extract_sort_ref_sym_reads_term_backed_bare_ref() {
        let mut kb = kb_with_prelude();
        let int = kb.intern("Int64");
        let list = kb.intern("List");
        let t = kb.intern("T");

        // Term-backed bare sort `Ref(Int)` — pre-migration this returned None.
        let bare = kb.alloc(Term::Ref(int));
        assert_eq!(
            extract_sort_ref_sym(&kb, &TermIdView(bare)),
            Some(int),
            "bare Ref(Int64) -> Int64"
        );

        // The same via the real builder `make_sort_ref` (also `Ref(Int)`).
        let built = kb.make_sort_ref(int);
        assert_eq!(
            extract_sort_ref_sym(&kb, &TermIdView(built)),
            Some(int),
            "make_sort_ref(Int64) -> Int64"
        );

        // A parameterized type is NOT a bare sort ref.
        let tb = term_backed_param(&mut kb, list, t, int);
        assert_eq!(
            extract_sort_ref_sym(&kb, &TermIdView(tb)),
            None,
            "Fn{{List,..}} is not a bare sort ref"
        );
    }

    /// The unify/subtype STRUCTURAL dispatch reads a term-backed `Fn{S, named}` as
    /// a parameterized type (via `type_dispatch_name`/`extract_type`): the same
    /// instantiation unifies and subtypes, a differing binding is rejected.
    #[test]
    fn parameterized_unify_subtype_term_backed() {
        use super::super::{types_compatible, unify_types};
        use crate::kb::subst::Substitution;
        use crate::kb::term_view::TermIdView;

        let mut kb = kb_with_prelude();
        let list = kb.intern("List");
        let int = kb.intern("Int64");
        let string = kb.intern("String");
        let t = kb.intern("T");

        let tb_int = term_backed_param(&mut kb, list, t, int);
        let tb_int2 = term_backed_param(&mut kb, list, t, int);
        let tb_str = term_backed_param(&mut kb, list, t, string);

        // Same instantiation unifies; a differing binding is rejected.
        let mut s = Substitution::new();
        assert!(
            unify_types(&mut kb, &mut s, &TermIdView(tb_int), &TermIdView(tb_int2)),
            "List[T=Int] unifies with itself"
        );
        let mut s2 = Substitution::new();
        assert!(
            !unify_types(&mut kb, &mut s2, &TermIdView(tb_int), &TermIdView(tb_str)),
            "List[T=Int] vs List[T=String] rejected at the binding"
        );

        // Subtype: same accept; differing reject.
        let mut s4 = Substitution::new();
        assert!(
            types_compatible(&mut kb, &mut s4, &TermIdView(tb_int), &TermIdView(tb_int2)),
            "List[T=Int] <: List[T=Int]"
        );
        let mut s5 = Substitution::new();
        assert!(
            !types_compatible(&mut kb, &mut s5, &TermIdView(tb_int), &TermIdView(tb_str)),
            "List[T=Int] is not <: List[T=String]"
        );
    }

    /// WI-361 PRODUCER FLIP: `make_sort_ref` emits the bare term `Ref(S)` and
    /// `make_parameterized_type` the term backing `Fn{S, named}` (base sort IS the
    /// functor, no `sort_ref`/`parameterized` wrapper); the readers classify the
    /// flipped producers' output, and empty bindings collapse to the bare `Ref(S)`.
    #[test]
    fn producer_flip_emits_term_backing() {
        use super::super::{extract_type, sort_functor_of, TypeExtractor};
        use crate::kb::term_view::TermIdView;
        let mut kb = kb_with_prelude();
        let int = kb.intern("Int64");
        let list = kb.intern("List");
        let t = kb.intern("T");

        // make_sort_ref(Int) -> the bare term `Ref(Int)`, NOT `sort_ref(name: …)`.
        let sr = kb.make_sort_ref(int);
        assert!(
            matches!(kb.get_term(sr), Term::Ref(s) if *s == int),
            "make_sort_ref flips to Ref(S); got {:?}",
            kb.get_term(sr)
        );

        // make_parameterized_type(make_sort_ref(List), [T = Ref(Int)]) ->
        // `Fn{List, named:[(T, Ref(Int))]}` — the base sort IS the functor.
        let base = kb.make_sort_ref(list);
        let int_ref = kb.make_sort_ref(int);
        let p = kb.make_parameterized_type(base, &[(t, int_ref)]);
        match kb.get_term(p).clone() {
            Term::Fn {
                functor,
                named_args,
                pos_args,
            } => {
                assert_eq!(functor, list, "functor IS the base sort (List)");
                assert!(pos_args.is_empty());
                assert_eq!(named_args.len(), 1);
                assert_eq!(named_args[0].0, t, "the binding is the `T` named arg");
            }
            other => panic!("make_parameterized_type flips to Fn{{S, named}}; got {other:?}"),
        }

        // make_parameterized_type with NO bindings collapses to the bare sort
        // `Ref(S)` — a no-binding parameterized IS the bare sort, never a
        // degenerate no-arg `Fn{S}` (which would classify as `Error`).
        let empty_base = kb.make_sort_ref(list);
        let empty_param = kb.make_parameterized_type(empty_base, &[]);
        assert!(
            matches!(kb.get_term(empty_param), Term::Ref(s) if *s == list),
            "empty-bindings parameterized collapses to bare Ref(S); got {:?}",
            kb.get_term(empty_param)
        );

        // Readers classify the flipped producers' output.
        assert!(
            matches!(extract_type(&kb, &TermIdView(sr)), TypeExtractor::SortRef(s) if s == int)
        );
        assert!(
            matches!(extract_type(&kb, &TermIdView(p)), TypeExtractor::Parameterized { base, .. } if base == list)
        );
        assert_eq!(
            sort_functor_of(&kb, p),
            Some(list),
            "term-backed Fn{{List,..}} -> List"
        );
    }
}

#[cfg(test)]
mod p4_tests {
    //! WI-342 P4-A — carrier-agnostic structural unification of a
    //! `Value`-carried `parameterized` (the denoted-bearing effect label),
    //! standalone (not yet inside a row — that's P4-B).
    use crate::kb::ClauseLabel;
    use super::super::unify_types;
    use crate::kb::load::register_prelude;
    use crate::kb::node_occurrence::{NodeOccurrence, TypeChild};
    use crate::kb::subst::Substitution;
    use crate::kb::term::{Term, TermId};
    use crate::kb::term_view::TermIdView;
    use crate::kb::ClauseKind;
    use crate::kb::KnowledgeBase;
    use crate::span::{SourceId, SourceSpan};
    use std::rc::Rc;

    fn kb_with_prelude() -> KnowledgeBase {
        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        kb
    }

    fn span() -> SourceSpan {
        SourceSpan::new(SourceId::from_raw(0), 0, 1)
    }

    /// `Value`-carried `parameterized(sort_ref(Modify), [p = denoted(Ref sym)])`
    /// — a ground `sort_ref` base, a poisoned (denoted-bearing) binding value.
    fn occ_param(
        kb: &mut KnowledgeBase,
        modify: crate::intern::Symbol,
        p: crate::intern::Symbol,
        sym: crate::intern::Symbol,
    ) -> Rc<NodeOccurrence> {
        let base = kb.make_sort_ref(modify);
        let denoted_occ = kb.make_denoted_occ_ref(sym, span(), None);
        kb.make_parameterized_occ(
            TypeChild::Interned(base),
            vec![(p, TypeChild::Node(denoted_occ))],
            span(),
            None,
        )
    }

    /// WI-470 regression: the occurrence-primary `make_arrow_value` must fold a
    /// row-tail `Var` (a row-polymorphic body's open tail) as `open(tail)`, NOT
    /// `present(var)`. The retired ground path got this from
    /// `build_canonical_effects_rows`; the always-Node path re-derives it. Without
    /// the fix the tail var is present-wrapped, so `decompose_effect_row` reads it
    /// as a present LABEL (the WI-441 bug class) — a closed row with a spurious var
    /// label instead of an open row.
    #[test]
    fn wi470_inferred_arrow_folds_row_tail_var_as_open_not_present() {
        use super::super::{arrow_parts, decompose_effect_row, make_arrow_value};
        use crate::eval::value::Value;
        use crate::kb::term::Var;
        let mut kb = kb_with_prelude();
        let int = Value::term(kb.make_sort_ref_by_name("anthill.prelude.Int64"));
        let label_t = kb.make_sort_ref_by_name("anthill.prelude.Bool");
        // A bare Global logic var is a row tail (a row-polymorphic open tail).
        let rho = kb.intern("rho");
        let vid = kb.fresh_var(rho);
        let tail_t = kb.alloc(Term::Var(Var::Global(vid)));
        assert!(
            kb.row_tail_var_of(tail_t).is_some(),
            "sanity: bare Global is a row tail"
        );

        // Inferred arrow `Int64 -> Int64 @ {Bool, ?rho}` — one present label + an
        // open tail. WI-470: occurrence-primary (`Value::Node`).
        let arrow = make_arrow_value(
            &mut kb,
            &int,
            &int,
            &[Value::term(label_t), Value::term(tail_t)],
            &[],
            span(),
            None,
        );
        assert!(
            matches!(arrow, Value::Node(_)),
            "WI-470: inferred arrow is occurrence-primary"
        );

        let (_, _, effects) = arrow_parts(&mut kb, &arrow).expect("arrow has effects parts");
        let effects = effects.expect("arrow synthesizes an effects child");
        let subst = Substitution::new();
        let (present, tails, _absent) =
            decompose_effect_row(&mut kb, &subst, &effects).expect("effects row decomposes");
        assert!(
            tails.contains(&tail_t),
            "row-tail var folds as open(tail); tails={tails:?}"
        );
        assert_eq!(
            present.len(),
            1,
            "exactly the real label is present (NOT the tail); present={present:?}"
        );
        assert!(
            present
                .iter()
                .any(|p| matches!(p, Value::Term { id: t, .. } if *t == label_t)),
            "the present label is Bool; present={present:?}",
        );
    }

    /// WI-470: `denoted_value_is_closed` distinguishes the three value-in-type shapes
    /// so the WI-385 groundness gate routes each to the validator that can DECIDE it —
    /// a closed value is conformance-checked here; a free var defers to inference; a
    /// binder-local param ref defers to the alignment-aware `validate_callback_effect_row`.
    /// None is silently skipped.
    #[test]
    fn wi470_denoted_value_is_closed_distinguishes_binder_relative() {
        use super::super::denoted_value_is_closed;
        use crate::intern::SymbolKind;
        use crate::kb::node_occurrence::Expr;
        use crate::kb::term::{Literal, Var};
        let mut kb = kb_with_prelude();

        // Closed: a literal value-in-type (the `3` of `Vector[Int64, 3]`).
        let lit = NodeOccurrence::new_expr(Expr::Const(Literal::Int(3)), span(), None);
        assert!(
            denoted_value_is_closed(&kb, &lit),
            "a literal value is closed"
        );

        // Not closed: a free logical var (the `?n` of `Vector[Int64, ?n]`) — inference.
        let n = kb.intern("n");
        let vid = kb.fresh_var(n);
        let var = NodeOccurrence::new_expr(Expr::Var(Var::Global(vid)), span(), None);
        assert!(
            !denoted_value_is_closed(&kb, &var),
            "a free var is not closed"
        );

        // Not closed: each value-PLACE kind is binder-relative (deferred to the
        // alignment-aware checker). Crucially `CallbackParam` — the `a` of a declared
        // `(a) -> Unit @ Modify[a]` — is the production own-param case the gate MUST
        // defer (testing `Param` alone masked the original miss; see WI-470 review).
        for (i, kind) in [
            SymbolKind::Param,
            SymbolKind::CallbackParam,
            SymbolKind::CallbackResult,
            SymbolKind::OpResult,
            SymbolKind::Field,
            SymbolKind::LocalLet,
        ]
        .into_iter()
        .enumerate()
        {
            let scope = kb.global_scope();
            let s = kb
                .symbols
                .define(&format!("p{i}"), &format!("wi470.test.p{i}"), kind, scope);
            let r = NodeOccurrence::new_expr(Expr::Ref(s), span(), None);
            assert!(
                !denoted_value_is_closed(&kb, &r),
                "a value-place ref ({kind:?}) is binder-relative, not closed",
            );
        }

        // Closed: a ref to a GLOBAL identity (Sort/Entity/Operation) — the `store` of
        // `Modify[store]` (a global resource), compared by symbol identity, not alignment.
        let scope = kb.global_scope();
        let store = kb
            .symbols
            .define("store", "wi470.test.store", SymbolKind::Entity, scope);
        let global_ref = NodeOccurrence::new_expr(Expr::Ref(store), span(), None);
        assert!(
            denoted_value_is_closed(&kb, &global_ref),
            "a global (non-place) ref is closed"
        );
    }

    /// WI-470/WI-600: a parameterized type's binding is READ identically whether the
    /// type is a hash-consed `TermId` (`Fn{List,[T=Int64]}`) or a `Value::Node`
    /// occurrence (the poisoned-receiver shape) — the carrier never erases the
    /// binding. This is the invariant `bind_spec_params_from_carrier` relies on after
    /// switching from `.as_term()` (which dropped the binding of a Node carrier) to
    /// the carrier-agnostic reader. WI-600: the reader (`parameterized_vid_bindings`)
    /// now keys each binding by the owner sort's canonical `Var::Global` param VarId
    /// (identity), not the short name.
    #[test]
    fn wi470_parameterized_vid_bindings_reads_both_carriers() {
        use super::super::{parameterized_vid_bindings, type_param_vid_in_sort};
        use crate::eval::value::Value;
        use crate::intern::SymbolKind;
        use crate::kb::term::{Term, Var};
        use crate::kb::term_view::TermIdView;
        let mut kb = kb_with_prelude();

        // Minimal owner sort `Box` with one type param `Box.T` aliased to a canonical
        // `Var::Global` — the shape the loader emits for `sort T = ?`. Built directly
        // because `register_prelude` loads no parametric stdlib sort, so
        // `type_param_vid_in_sort` has nothing to resolve.
        //
        // WI-954: "the shape the loader emits" is now THREE things, and this test used
        // to build one of them — the `SortAlias` fact. `T` is declared IN `Box`'s own
        // scope and registered as its type parameter (`add_type_param`), and its
        // canonical variable is PUBLISHED (`record_type_param_var`); a hand-built KB
        // that asserts only the fact describes a parameter no reader can find from its
        // sort. `assert_sort_alias` does all three for a loaded program.
        let global_scope = kb.global_scope();
        let global_domain = global_scope.owner();
        kb.symbols
            .define_qualified_only("Box", "Box", SymbolKind::Sort, global_scope);
        let box_sym = kb.resolve_symbol("Box");
        let box_scope = kb.symbols.scope_id(box_sym);
        kb.symbols
            .define_qualified_only("T", "Box.T", SymbolKind::Sort, box_scope);
        let box_t = kb.resolve_symbol("Box.T");
        kb.symbols.add_type_param(box_scope, "T", box_t);
        // SortAlias(Fn{Box.T}, Var::Global(vid)) — pos[0] is the nullary `Fn` head
        // `resolve_sort_alias` extracts the param functor from.
        let vid_seed = kb.fresh_var(box_t);
        let var_term = kb.alloc(Term::Var(Var::Global(vid_seed)));
        kb.record_type_param_var(box_t, vid_seed);
        let alias_sym = kb.resolve_symbol("SortAlias");
        let box_t_head = kb.make_name_term_from_sym(box_t);
        let sort_sort = ClauseKind::Sort;
        kb.assert_fact_carrier(
            alias_sym,
            vec![Value::term(box_t_head), Value::term(var_term)],
            Vec::new(),
            sort_sort,
            global_domain,
            None,
            ClauseLabel::Runtime,
        );
        let vid = type_param_vid_in_sort(&kb, box_sym, box_t)
            .expect("Box.T resolves to its canonical param VarId");

        let int = kb.resolve_symbol("anthill.prelude.Int64");
        let int_ref = kb.make_sort_ref(int);
        let box_ref = kb.make_sort_ref(box_sym);

        // Hash-consed (closed) carrier `Box[T = Int64]` = `Fn{Box, [T = Int64]}`.
        let term_ty = kb.make_parameterized_type(box_ref, &[(box_t, int_ref)]);
        let from_term = parameterized_vid_bindings(&kb, &TermIdView(term_ty), box_sym);

        // Occurrence carrier (the poisoned-receiver shape) `parameterized{Box, [T = Int64]}`.
        let node = kb.make_parameterized_occ(
            TypeChild::Interned(box_ref),
            vec![(box_t, TypeChild::Interned(int_ref))],
            span(),
            None,
        );
        let from_node = parameterized_vid_bindings(&kb, &Value::Node(node), box_sym);

        let one = |read: &[(crate::kb::term::VarId, Value)]| -> Value {
            assert_eq!(read.len(), 1, "one binding, for the one parameter");
            assert_eq!(read[0].0, vid, "keyed by Box.T's canonical VarId");
            read[0].1.clone()
        };
        assert!(
            matches!(one(&from_term), Value::Term { id, .. } if id == int_ref),
            "binding read from the TermId carrier, keyed by Box.T's canonical VarId"
        );
        assert!(
            crate::kb::term_view::views_structurally_equal(&kb, &one(&from_node), &one(&from_term)),
            "Node carrier yields the SAME binding (never erased)"
        );

        // WI-20260829-2NMXA — AN ARGUMENT THAT RIDES AN OCCURRENCE IS AN ARGUMENT. A type
        // argument holds a value (`Box[T = 3]`, `Strm[E = {Modify[k]}]`) on the occurrence
        // carrier, and the reader used to keep an argument only where it was a term: this
        // one read as a parameter the receiver had not written, and no provision's binding
        // over it was read at that receiver. FAILS with the reader narrowed to terms again.
        let three = NodeOccurrence::new_expr(
            crate::kb::node_occurrence::Expr::Const(crate::kb::term::Literal::Int(3)),
            span(),
            None,
        );
        let denoted = kb.make_denoted_occ(three, span(), None);
        let node_arg = kb.make_parameterized_occ(
            TypeChild::Interned(box_ref),
            vec![(box_t, TypeChild::Node(Rc::clone(&denoted)))],
            span(),
            None,
        );
        let from_node_arg = parameterized_vid_bindings(&kb, &Value::Node(node_arg), box_sym);
        assert!(
            matches!(one(&from_node_arg), Value::Node(arg) if Rc::ptr_eq(&arg, &denoted)),
            "an argument on the occurrence carrier is read, on that carrier"
        );
    }

    /// WI-361 regression: `more_general_type`'s bare-vs-parameterized join
    /// normalization must classify a `Value::Node` parameterized via the canonical
    /// `type_head` tag, not its raw functor. After the carrier flip the Node's raw
    /// functor is the base sort (`Modify`), not `parameterized`; a raw-functor read
    /// tags it `None` and the join returns the OVER-SPECIFIC parameterized side
    /// instead of the more-general bare sort. Both orderings must yield the bare.
    #[test]
    fn more_general_type_prefers_bare_over_value_node_parameterized() {
        use crate::eval::value::Value;
        let mut kb = kb_with_prelude();
        let modify = kb.intern("Modify");
        let p = kb.intern("resource");
        let c = kb.intern("c");

        // `Value::Node` `Modify[resource = denoted(c)]` (head functor = base sort
        // `Modify` post-flip) vs the bare sort `Modify` (`Ref(Modify)`).
        let node_param = Value::Node(occ_param(&mut kb, modify, p, c));
        let bare_tid = kb.make_sort_ref(modify);
        let bare = Value::term(bare_tid);

        let node_first = super::super::more_general_type(&kb, &node_param, &bare);
        let bare_first = super::super::more_general_type(&kb, &bare, &node_param);
        assert!(
            matches!(node_first, Value::Term { id: t, .. } if t == bare_tid),
            "join should pick the more-general bare sort, got {node_first:?}",
        );
        assert!(
            matches!(bare_first, Value::Term { id: t, .. } if t == bare_tid),
            "join must be commutative (bare sort either way), got {bare_first:?}",
        );
    }

    /// Value-vs-Value: two distinct-`Rc` `Value`-carried `Modify[c]` unify;
    /// `Modify[c]` vs `Modify[d]` is rejected.
    #[test]
    fn value_value_parameterized_denoted_unify() {
        let mut kb = kb_with_prelude();
        let modify = kb.intern("Modify");
        let p = kb.intern("resource");
        let c = kb.intern("c");
        let d = kb.intern("d");

        let occ_c1 = occ_param(&mut kb, modify, p, c);
        let occ_c2 = occ_param(&mut kb, modify, p, c);
        let mut s = Substitution::new();
        assert!(
            unify_types(&mut kb, &mut s, &occ_c1, &occ_c2),
            "Value Modify[c] vs Value Modify[c]"
        );

        let occ_d = occ_param(&mut kb, modify, p, d);
        let mut s2 = Substitution::new();
        assert!(
            !unify_types(&mut kb, &mut s2, &occ_c1, &occ_d),
            "Value Modify[c] vs Value Modify[d]"
        );
    }

    /// `Value`-carried arrow `Unit -> Unit` with a single present effect label
    /// `Modify[sym]`: arrow → effects_rows → present → parameterized(Modify,
    /// denoted(Ref sym)). Param/result are ground; the effect label is poisoned.
    fn value_modify_arrow(
        kb: &mut KnowledgeBase,
        modify: crate::intern::Symbol,
        p: crate::intern::Symbol,
        unit_ref: TermId,
        sym: crate::intern::Symbol,
    ) -> Rc<NodeOccurrence> {
        let label = occ_param(kb, modify, p, sym);
        let present = kb.make_present_occ(TypeChild::Node(label), span(), None);
        let rows = kb.make_effects_rows_occ(TypeChild::Node(present), span(), None);
        kb.make_arrow_occ(
            TypeChild::Interned(unit_ref),
            TypeChild::Interned(unit_ref),
            TypeChild::Node(rows),
            None,
            span(),
            None,
        )
    }

    /// WI-361: a `Value::Node` named tuple now exposes the SAME single `fields`
    /// child as its term twin, so `TermView` reads both alike — and
    /// `named_tuple_fields` returns its fields (previously EMPTY for a `Value::Node`
    /// tuple: the closed gap). A ground field reads as `Value::Term`, the poisoned
    /// one as `Value::Node`.
    #[test]
    fn node_named_tuple_reads_fields_through_termview() {
        use crate::eval::value::Value;
        use crate::kb::term_view::{TermView, ViewHead};
        let mut kb = kb_with_prelude();
        let modify = kb.intern("Modify");
        let p = kb.intern("resource");
        let c = kb.intern("c");
        let unit = kb.intern("Unit");
        let unit_ref = kb.make_sort_ref(unit);
        let int = kb.intern("Int64");
        let int_ref = kb.make_sort_ref(int);
        let f = kb.intern("f");
        let n = kb.intern("n");
        let fields_key = kb.intern("fields");

        // `(f: Unit -> Unit {Modify[c]}, n: Int)` as a `Value::Node` (poisoned `f`).
        let value_arrow_c = value_modify_arrow(&mut kb, modify, p, unit_ref, c);
        let tuple = Value::Node(kb.make_named_tuple_occ(
            vec![
                (f, TypeChild::Node(value_arrow_c)),
                (n, TypeChild::Interned(int_ref)),
            ],
            span(),
            None,
        ));

        // View surface mirrors the term form: one `fields` named child.
        assert!(
            matches!(tuple.head(&kb), ViewHead::Functor { named_arity: 1, .. }),
            "Node named tuple exposes one `fields` child, got {:?}",
            tuple.head(&kb),
        );
        assert!(
            tuple.named_arg(&kb, fields_key).is_some(),
            "the `fields` child is exposed"
        );

        // The closed gap: `named_tuple_fields` decodes BOTH fields for a Node tuple.
        let by: std::collections::HashMap<_, _> = super::super::named_tuple_fields(&kb, &tuple)
            .into_iter()
            .collect();
        assert_eq!(by.len(), 2, "two fields decoded, got {by:?}");
        assert!(
            matches!(by.get(&n), Some(Value::Term { .. })),
            "`n: Int64` rides as Value::Term"
        );
        assert!(
            matches!(by.get(&f), Some(Value::Node(_))),
            "poisoned `f` rides as Value::Node"
        );
    }

    /// WI-342 occurs-check over a `Value::Node` Rep-A type: binding `?v` to a Node
    /// `named_tuple` whose field mentions `?v` must be REJECTED (the view hides
    /// fields, so `occurs_in_view` walks the occurrence spine via
    /// `occ_holds_var`). Without the complete walk this would create a cyclic
    /// binding `?v = (f: ?v -> …)`.
    #[test]
    fn occurs_check_var_in_node_tuple_field() {
        use crate::kb::term::Var;
        let mut kb = kb_with_prelude();
        let unit = kb.intern("Unit");
        let unit_ref = kb.make_sort_ref(unit);
        let modify = kb.intern("Modify");
        let p = kb.intern("resource");
        let c = kb.intern("c");
        let f = kb.intern("f");
        let vsym = kb.intern("v");
        let vid = kb.fresh_var(vsym);
        let v_term = kb.alloc(Term::Var(Var::Global(vid)));

        // Node arrow `?v -> Unit {Modify[c]}` (Node because of the effect label),
        // with `?v` as its param; wrapped as the single field of a Node tuple.
        let label = occ_param(&mut kb, modify, p, c);
        let present = kb.make_present_occ(TypeChild::Node(label), span(), None);
        let rows = kb.make_effects_rows_occ(TypeChild::Node(present), span(), None);
        let arrow = kb.make_arrow_occ(
            TypeChild::Interned(v_term),
            TypeChild::Interned(unit_ref),
            TypeChild::Node(rows),
            None,
            span(),
            None,
        );
        let tuple = kb.make_named_tuple_occ(vec![(f, TypeChild::Node(arrow))], span(), None);

        let mut s = Substitution::new();
        assert!(
            !unify_types(&mut kb, &mut s, &TermIdView(v_term), &tuple),
            "occurs-check must reject binding ?v to a Node tuple whose field mentions ?v"
        );
    }
}

/// WI-341 Stage B — alpha-equivalence of callback-arrow binders. A callback's
/// own param (`Modify[a]`) is a binder whose alpha-canonical identity is its
/// POSITION; two callbacks' i-th params are the same up to renaming.
#[cfg(test)]
mod wi341_alpha_tests {
    use crate::kb::subst::Substitution;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;

    /// The (`Value`) type of an op's first parameter — a callback arrow.
    fn first_param_type(kb: &KnowledgeBase, op_qn: &str) -> crate::eval::value::Value {
        let op = kb
            .try_resolve_symbol(op_qn)
            .unwrap_or_else(|| panic!("resolve {op_qn}"));
        let rec = crate::kb::op_info::lookup_operation_info(kb, op)
            .unwrap_or_else(|| panic!("opinfo {op_qn}"));
        rec.params.into_iter().next().expect("a param").1
    }

    #[test]
    fn same_position_callback_binders_are_alpha_equivalent() {
        let src = r#"
namespace anthill.test.wi341alpha
  import anthill.prelude.{Unit, Cell}
  operation op1(f: (a: Cell) -> Unit @ Modify[a]) -> Unit = ()
  operation op2(g: (c: Cell) -> Unit @ Modify[c]) -> Unit = ()
end
"#;
        let mut kb = load_stdlib(Some(src));
        let f_arrow = first_param_type(&kb, "anthill.test.wi341alpha.op1");
        let g_arrow = first_param_type(&kb, "anthill.test.wi341alpha.op2");
        // The denoted-bearing callback arrows are `Value::Node` (Stage A).
        assert!(
            matches!(f_arrow, crate::eval::value::Value::Node(_)),
            "op1.f must be Value::Node"
        );
        assert!(
            matches!(g_arrow, crate::eval::value::Value::Node(_)),
            "op2.g must be Value::Node"
        );
        let mut subst = Substitution::new();
        assert!(
            super::super::unify_types(&mut kb, &mut subst, &f_arrow, &g_arrow),
            "`(a) -> Unit @ Modify[a]` and `(c) -> Unit @ Modify[c]` are alpha-equivalent"
        );
    }

    #[test]
    fn different_position_callback_binders_do_not_unify() {
        let src = r#"
namespace anthill.test.wi341alpha2
  import anthill.prelude.{Unit, Cell}
  operation op3(f: (a: Cell, b: Cell) -> Unit @ Modify[a]) -> Unit = ()
  operation op4(g: (c: Cell, d: Cell) -> Unit @ Modify[d]) -> Unit = ()
end
"#;
        let mut kb = load_stdlib(Some(src));
        let f_arrow = first_param_type(&kb, "anthill.test.wi341alpha2.op3");
        let g_arrow = first_param_type(&kb, "anthill.test.wi341alpha2.op4");
        let mut subst = Substitution::new();
        assert!(
            !super::super::unify_types(&mut kb, &mut subst, &f_arrow, &g_arrow),
            "a modify on param 0 vs param 1 must NOT unify (binder positions differ)"
        );
    }
}

/// WI-464 — variance-aware parameterized join (LUB) / meet (GLB). The join now
/// CONSTRUCTS a parameterized type per-binding by declared variance instead of only
/// widening the nominal side, and `meet_types` is its lattice dual (GLB down to the
/// `nothing` bottom). Loads the real stdlib (for the proposal-035 variance facts:
/// Option/Function covariance, Function.A contravariance) plus a small Animal/Box
/// fixture, then drives the private lattice ops directly.
#[cfg(test)]
mod wi464_variance_join_meet_tests {
    use super::super::{
        extract_sort_ref_sym, extract_type, join_types, meet_types, type_dispatch_name_view,
        TypeExtractor,
    };
    use crate::eval::value::Value;
    use crate::intern::Symbol;
    use crate::kb::term::TermId;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;

    const SRC: &str = r#"namespace test.wi464
  import anthill.prelude.{Option, Function, Int64}

  sort Animal
    entity cat
    entity dog
  end

  -- No variance fact ⇒ INVARIANT in T (the safe default for a mutable-shaped sort).
  sort Box
    sort T = ?
    entity box(v: T)
  end
end
"#;

    fn load_kb() -> KnowledgeBase {
        load_stdlib(Some(SRC))
    }

    fn sym(kb: &KnowledgeBase, qn: &str) -> Symbol {
        kb.try_resolve_symbol(qn)
            .unwrap_or_else(|| panic!("resolve {qn}"))
    }

    /// A bare `sort_ref` Value for the sort named `qn`.
    fn bare(kb: &mut KnowledgeBase, qn: &str) -> Value {
        let s = sym(kb, qn);
        Value::term(kb.make_sort_ref(s))
    }

    /// A parameterized Value `Base[param = arg, …]`, each arg a bare sort named by qn.
    /// Keys are interned BARE (`"T"` → the bare `T` symbol) — the spelling a written
    /// annotation lowers to.
    fn param(kb: &mut KnowledgeBase, base_qn: &str, binds: &[(&str, &str)]) -> Value {
        let base_sym = sym(kb, base_qn);
        let keyed: Vec<(Symbol, &str)> = binds.iter().map(|(p, a)| (kb.intern(p), *a)).collect();
        param_keyed(kb, base_sym, &keyed)
    }

    /// [`param`] with explicit base and binding-key SYMBOLS. WI-769: the two producers
    /// spell one slot's key differently — a rule citation keys `T` with the sort's
    /// CANONICAL param symbol (`anthill.prelude.Option.T`), a written annotation with
    /// the BARE last segment (`T`) — and a sort's base itself interns under multiple
    /// Symbol copies; this builder lets a test pick each spelling exactly.
    fn param_keyed(kb: &mut KnowledgeBase, base: Symbol, binds: &[(Symbol, &str)]) -> Value {
        let base_ref = kb.make_sort_ref(base);
        let term_binds: Vec<(Symbol, TermId)> = binds
            .iter()
            .map(|(p, arg_qn)| {
                let arg_sym = sym(kb, arg_qn);
                (*p, kb.make_sort_ref(arg_sym))
            })
            .collect();
        Value::term(kb.make_parameterized_type(base_ref, &term_binds))
    }

    /// Decompose a parameterized result into (base sort, bindings).
    fn as_param(kb: &KnowledgeBase, v: &Value) -> (Symbol, Vec<(Symbol, Value)>) {
        match extract_type(kb, v) {
            TypeExtractor::Parameterized { base, bindings } => (base, bindings),
            other => panic!("expected a parameterized type, got {other:?}"),
        }
    }

    /// The value bound to the parameter whose short name is `name`.
    fn binding<'a>(kb: &KnowledgeBase, binds: &'a [(Symbol, Value)], name: &str) -> &'a Value {
        binds
            .iter()
            .find(|(p, _)| kb.local_name_of(*p) == name)
            .map(|(_, v)| v)
            .unwrap_or_else(|| panic!("no `{name}` binding among the result bindings"))
    }

    /// By DECLARATION: a type names a constructor by its type face (`cat†`), and the
    /// question here is which sort the type is (WI-20260902-JB6RS).
    fn is_sort(kb: &KnowledgeBase, v: &Value, want: Symbol) -> bool {
        extract_sort_ref_sym(kb, v).map(Symbol::plain) == Some(want.plain())
    }
    fn is_nothing(kb: &KnowledgeBase, v: &Value) -> bool {
        type_dispatch_name_view(kb, v) == Some("nothing")
    }

    /// COVARIANT: `join(Option[T = cat], Option[T = dog]) = Option[T = Animal]` — the
    /// element parameter's two incomparable values join up the sort lattice to their
    /// common parent, and the result is a freshly CONSTRUCTED parameterized type (the
    /// behaviour join never had before WI-464).
    #[test]
    fn covariant_join_builds_parameterized_lub() {
        let mut kb = load_kb();
        let (animal, option) = (
            sym(&kb, "test.wi464.Animal"),
            sym(&kb, "anthill.prelude.Option"),
        );
        let a = param(
            &mut kb,
            "anthill.prelude.Option",
            &[("T", "test.wi464.Animal.cat")],
        );
        let b = param(
            &mut kb,
            "anthill.prelude.Option",
            &[("T", "test.wi464.Animal.dog")],
        );
        let j = join_types(&mut kb, a, b).expect("Option[cat] and Option[dog] have a join");
        let (base, binds) = as_param(&kb, &j);
        assert_eq!(base, option, "join base sort is Option");
        assert!(
            is_sort(&kb, binding(&kb, &binds, "T"), animal),
            "T binding joins cat/dog to Animal"
        );
    }

    /// INVARIANT: `Box` has no variance fact, so its `T` is invariant. The two binding
    /// values differ, so there is no parameterized LUB — and, since WI-20260829-WBXGX,
    /// **no join at all**.
    ///
    /// THIS ROW OVERTURNS WI-464'S RECORDED DECISION, which was that the bare base sort is
    /// "the conservative common supertype" and a safe fallback. It is an upper bound and it
    /// is not a usable one: [`types_compatible`] treats bare-vs-parameterized as compatible
    /// in BOTH directions, so bare `Box` is also BELOW `Box[T = cat]`, and a "least upper
    /// bound" that is simultaneously a lower bound launders the binding it dropped.
    ///
    /// MEASURED, which is why it was overturned rather than argued: with the fallback in
    /// place, `takeOpts([some(1), some("x")])` against `List[T = Option[T = Int64]]` loaded,
    /// putting a `String` where the signature says `Int64` — and so did the same shape
    /// through an `if`, since `compute_branch_join_type` calls this same function. Nothing
    /// else in the workspace depended on the fallback: the change turned exactly this test
    /// and its two `wi769` siblings red and no integration test at all.
    ///
    /// WHAT A CALLER DOES WITH THE `None` is the caller's question, and the two real ones
    /// answer it differently: a branch join with a declared destination still returns that
    /// destination (every branch conformed), and only an UNBOUNDED join reports the clash.
    #[test]
    fn invariant_join_has_no_lub_rather_than_widening_to_the_bare_base() {
        let mut kb = load_kb();
        let a = param(&mut kb, "test.wi464.Box", &[("T", "test.wi464.Animal.cat")]);
        let b = param(&mut kb, "test.wi464.Box", &[("T", "test.wi464.Animal.dog")]);
        assert!(
            join_types(&mut kb, a, b).is_none(),
            "an unequal INVARIANT binding has no join; the bare base is not one, because \
             it is also below both sides"
        );
    }

    /// CONTRAVARIANT: `Function.A` is contravariant, so its arm of the join takes the
    /// MEET of the two argument types — `meet(cat, dog) = nothing` — while the
    /// covariant `B` joins normally: `join(Function[A=cat,B=Int], Function[A=dog,B=Int])
    /// = Function[A = nothing, B = Int]`.
    #[test]
    fn contravariant_join_uses_meet() {
        let mut kb = load_kb();
        let (function, int) = (
            sym(&kb, "anthill.prelude.Function"),
            sym(&kb, "anthill.prelude.Int64"),
        );
        let a = param(
            &mut kb,
            "anthill.prelude.Function",
            &[
                ("A", "test.wi464.Animal.cat"),
                ("B", "anthill.prelude.Int64"),
            ],
        );
        let b = param(
            &mut kb,
            "anthill.prelude.Function",
            &[
                ("A", "test.wi464.Animal.dog"),
                ("B", "anthill.prelude.Int64"),
            ],
        );
        let j = join_types(&mut kb, a, b).expect("two Function types have a join");
        let (base, binds) = as_param(&kb, &j);
        assert_eq!(base, function, "join base sort is Function");
        assert!(
            is_nothing(&kb, binding(&kb, &binds, "A")),
            "contravariant A meets cat/dog to nothing"
        );
        assert!(
            is_sort(&kb, binding(&kb, &binds, "B"), int),
            "covariant B joins Int/Int to Int"
        );
    }

    /// GLB basics — `meet_types` is total (the lattice has a `nothing` bottom):
    /// `meet(Animal, cat) = cat` (the subtype), `meet(cat, dog) = nothing`
    /// (incomparable siblings), and a covariant parameterized meet recurses:
    /// `meet(Option[T=cat], Option[T=dog]) = Option[T = nothing]`.
    #[test]
    fn meet_glb_basics() {
        let mut kb = load_kb();
        let (cat, option) = (
            sym(&kb, "test.wi464.Animal.cat"),
            sym(&kb, "anthill.prelude.Option"),
        );

        let animal_v = bare(&mut kb, "test.wi464.Animal");
        let cat_v = bare(&mut kb, "test.wi464.Animal.cat");
        let m1 = meet_types(&mut kb, animal_v, cat_v);
        assert!(
            is_sort(&kb, &m1, cat),
            "meet(Animal, cat) is the subtype cat, got {m1:?}"
        );

        let cat_v = bare(&mut kb, "test.wi464.Animal.cat");
        let dog_v = bare(&mut kb, "test.wi464.Animal.dog");
        let m2 = meet_types(&mut kb, cat_v, dog_v);
        assert!(
            is_nothing(&kb, &m2),
            "meet(cat, dog) is the bottom type nothing, got {m2:?}"
        );

        let oa = param(
            &mut kb,
            "anthill.prelude.Option",
            &[("T", "test.wi464.Animal.cat")],
        );
        let ob = param(
            &mut kb,
            "anthill.prelude.Option",
            &[("T", "test.wi464.Animal.dog")],
        );
        let m3 = meet_types(&mut kb, oa, ob);
        let (base, binds) = as_param(&kb, &m3);
        assert_eq!(base, option, "meet base sort is Option");
        assert!(
            is_nothing(&kb, binding(&kb, &binds, "T")),
            "covariant T meets cat/dog to nothing"
        );
    }

    /// WI-769 — the binding-key rule ([`binding_for_param`]) in the LUB. One side keys
    /// `T` with Option's CANONICAL param symbol (the spelling a rule citation's
    /// `sort_type_params_as_pairs` produces), the other with the BARE `T` (the spelling
    /// a written annotation lowers to — [`param`] builds it). Raw `q == param` missed
    /// the pair, so the join silently dropped the whole schema to the bare base sort —
    /// which a downstream check then accepted against ANY parameterization (a bare `S`
    /// conforms to `S[anything]`), with no diagnostic. The join must bridge the
    /// spellings and keep `T = Animal` in BOTH argument orders, and the result must
    /// carry the CANONICAL key in both — the producer-canonicalized construction that
    /// keeps `join_types`' documented commutativity structural.
    #[test]
    fn wi769_join_bridges_canonical_vs_bare_param_keys() {
        let mut kb = load_kb();
        let (animal, option) = (
            sym(&kb, "test.wi464.Animal"),
            sym(&kb, "anthill.prelude.Option"),
        );
        let canon_t = sym(&kb, "anthill.prelude.Option.T");
        assert_ne!(
            canon_t,
            kb.intern("T"),
            "the two key spellings must be distinct symbols"
        );
        let a = param_keyed(&mut kb, option, &[(canon_t, "test.wi464.Animal.cat")]);
        let b = param(
            &mut kb,
            "anthill.prelude.Option",
            &[("T", "test.wi464.Animal.dog")],
        );
        for (x, y) in [(a.clone(), b.clone()), (b, a)] {
            let j = join_types(&mut kb, x, y)
                .expect("cross-spelled Option[cat] / Option[dog] must still join");
            let (base, binds) = as_param(&kb, &j);
            assert_eq!(base, option, "join base sort is Option");
            assert!(
                is_sort(&kb, binding(&kb, &binds, "T"), animal),
                "T must join cat/dog to Animal across the two key spellings — not be \
                 dropped to the bare base sort",
            );
            assert_eq!(
                binds[0].0, canon_t,
                "the result key is the canonical param symbol in both orders \
                 (structural commutativity)",
            );
        }
    }

    /// WI-769 — the same cross-spelled pair through the GLB. Pre-fix the key miss
    /// dropped the meet to the WHOLE-type bottom (`nothing`); it must instead keep the
    /// parameterized shape and meet per-binding (`Option[T = meet(cat, dog)]` =
    /// `Option[T = nothing]`), canonically keyed, in both argument orders.
    #[test]
    fn wi769_meet_bridges_canonical_vs_bare_param_keys() {
        let mut kb = load_kb();
        let option = sym(&kb, "anthill.prelude.Option");
        let canon_t = sym(&kb, "anthill.prelude.Option.T");
        assert_ne!(
            canon_t,
            kb.intern("T"),
            "the two key spellings must be distinct symbols"
        );
        let a = param_keyed(&mut kb, option, &[(canon_t, "test.wi464.Animal.cat")]);
        let b = param(
            &mut kb,
            "anthill.prelude.Option",
            &[("T", "test.wi464.Animal.dog")],
        );
        for (x, y) in [(a.clone(), b.clone()), (b, a)] {
            let m = meet_types(&mut kb, x, y);
            let (base, binds) = as_param(&kb, &m);
            assert_eq!(base, option, "meet base sort is Option");
            assert!(
                is_nothing(&kb, binding(&kb, &binds, "T")),
                "the meet must keep the parameterized shape (T meets to nothing), not \
                 bottom out the whole type",
            );
            assert_eq!(binds[0].0, canon_t, "canonical result key in both orders");
        }
    }

    /// WI-769 — the BASE guard: canonical sort identity, not raw symbol identity. A
    /// sort interns under multiple Symbol copies (a scan-time unresolved copy vs the
    /// resolved canonical — the wi617 twin pattern); the enrolled unify/subtype twins
    /// compare bases through the full type relation, which canonicalizes, but the raw
    /// `a_base != b_base` guard here read a twin pair as different sorts and turned a
    /// same-sort combine into a spurious no-join. Both argument orders, because the
    /// construction must land on the CANONICAL base (canonicalize at the producer,
    /// WI-581) whichever side carries the twin — a regression routing construction
    /// through either side's RAW symbol fails exactly one of the two orders.
    #[test]
    fn wi769_join_matches_base_sorts_canonically() {
        let mut kb = load_kb();
        let (animal, option) = (
            sym(&kb, "test.wi464.Animal"),
            sym(&kb, "anthill.prelude.Option"),
        );
        let canon_t = sym(&kb, "anthill.prelude.Option.T");
        let twin = kb.intern("anthill.prelude.Option");
        assert_ne!(twin, option, "the twin must be a distinct Symbol copy");
        assert_eq!(
            kb.canonical_sort_sym(twin),
            option,
            "…that canonicalizes to Option"
        );
        let bare_t = kb.intern("T");
        let a = param_keyed(&mut kb, twin, &[(bare_t, "test.wi464.Animal.cat")]);
        let b = param(
            &mut kb,
            "anthill.prelude.Option",
            &[("T", "test.wi464.Animal.dog")],
        );
        for (x, y) in [(a.clone(), b.clone()), (b, a)] {
            let j = join_types(&mut kb, x, y)
                .expect("Option under a twin base Symbol must still join with Option");
            let (base, binds) = as_param(&kb, &j);
            assert_eq!(base, option, "the combine constructs on the CANONICAL base");
            assert!(
                is_sort(&kb, binding(&kb, &binds, "T"), animal),
                "T joins cat/dog to Animal"
            );
            assert_eq!(binds[0].0, canon_t, "…and on the canonical param key");
        }
    }

    /// WI-769 (review) — label-bridging is not injective: a DUPLICATE-keyed side (the
    /// duplicate-slot producer defect class WI-764 recorded) resolves BOTH its entries
    /// to b's single `A` slot and never consults b's `B` — a constructed result would
    /// be a duplicate-keyed type that silently drops `B`, not even a bound of `b`. The
    /// combine must bow out — and since WI-20260829-WBXGX that means NO JOIN, not the bare
    /// base sort: see [`invariant_join_has_no_lub_rather_than_widening_to_the_bare_base`]
    /// for why the "conservative bound" was neither conservative nor a bound. The claim this
    /// row carries is unchanged and is the important one — the combine must not MINT a
    /// duplicate-keyed type that silently drops `B`.
    /// (The duplicate is built value-equal deliberately: `extract_type` reads named
    /// args BY KEY, so a duplicate-keyed term always PRESENTS as its first value
    /// repeated — a values-differing duplicate cannot reach the lattice as such. And
    /// `b`'s `A` must be a SIBLING of `a`'s, else `b <: a` holds and `join_types`
    /// returns `a` before the same-base combine runs at all.)
    #[test]
    fn wi769_duplicate_keyed_side_falls_back_conservatively() {
        let mut kb = load_kb();
        let function = sym(&kb, "anthill.prelude.Function");
        let canon_a = sym(&kb, "anthill.prelude.Function.A");
        let a = param_keyed(
            &mut kb,
            function,
            &[
                (canon_a, "test.wi464.Animal.cat"),
                (canon_a, "test.wi464.Animal.cat"),
            ],
        );
        let b = param(
            &mut kb,
            "anthill.prelude.Function",
            &[
                ("A", "test.wi464.Animal.dog"),
                ("B", "anthill.prelude.Int64"),
            ],
        );
        assert!(
            join_types(&mut kb, a, b).is_none(),
            "a duplicate-keyed side must bow out, not mint a duplicate-keyed type that \
             drops B"
        );
    }

    /// WI-769 (review sweep) — BOTH sides carrying both spellings of one slot: each
    /// a-key identity-hits its own b slot (the used-guard can't see it), and both
    /// re-key to the same declared symbol. The re-key COLLISION check must bow out rather
    /// than mint `Option[Option.T = .., Option.T = ..]` — a duplicate-keyed type whose
    /// by-key reads silently drop the second value. Bowing out is NO JOIN since
    /// WI-20260829-WBXGX (it was the bare base sort); the mint-nothing claim is unchanged.
    #[test]
    fn wi769_symmetric_mixed_spelling_duplicates_fall_back() {
        let mut kb = load_kb();
        let option = sym(&kb, "anthill.prelude.Option");
        let canon_t = sym(&kb, "anthill.prelude.Option.T");
        let bare_t = kb.intern("T");
        let a = param_keyed(
            &mut kb,
            option,
            &[
                (canon_t, "test.wi464.Animal.cat"),
                (bare_t, "anthill.prelude.Int64"),
            ],
        );
        let b = param_keyed(
            &mut kb,
            option,
            &[
                (canon_t, "test.wi464.Animal.dog"),
                (bare_t, "anthill.prelude.Int64"),
            ],
        );
        assert!(
            join_types(&mut kb, a, b).is_none(),
            "symmetric mixed-spelling duplicates must bow out, not mint a duplicate-keyed \
             result"
        );
    }

    /// WI-769 (review sweep) — a FOREIGN dotted key (another sort's `T`: here
    /// `Box.T` riding an `Option`) must keep its spelling: re-keying it to
    /// `Option.T` by short name would be a guess (the Identity-mode doc calls that
    /// pairing out), and the declared-scan gate keeps `same_label`'s both-dotted
    /// `debug_assert` off this path — pre-gate, this input PANICKED debug builds.
    #[test]
    fn wi769_foreign_dotted_key_keeps_its_spelling() {
        let mut kb = load_kb();
        let (animal, option) = (
            sym(&kb, "test.wi464.Animal"),
            sym(&kb, "anthill.prelude.Option"),
        );
        let box_t = sym(&kb, "test.wi464.Box.T");
        let a = param_keyed(&mut kb, option, &[(box_t, "test.wi464.Animal.cat")]);
        let b = param_keyed(&mut kb, option, &[(box_t, "test.wi464.Animal.dog")]);
        let j = join_types(&mut kb, a, b).expect("same-keyed Option[cat]/Option[dog] joins");
        let (base, binds) = as_param(&kb, &j);
        assert_eq!(base, option, "join base sort is Option");
        assert!(
            is_sort(&kb, binding(&kb, &binds, "T"), animal),
            "T joins cat/dog to Animal"
        );
        assert_eq!(
            binds[0].0, box_t,
            "a foreign dotted key keeps its spelling — no short-name re-key hijack",
        );
    }
}

#[cfg(test)]
mod wi617_canonical_provider_match_tests {
    //! WI-617 — `spec_has_any_providers` must compare a provider fact's spec base
    //! against the queried spec symbol under `canonical_sort_sym`, matching its
    //! sibling `impl_sorts_providing_spec`. A sort interns under multiple `Symbol`
    //! ids (a scan-time unresolved copy vs the resolved load-time copy). When a
    //! `SortProvidesInfo` fact's spec base interns under the NON-canonical copy, a
    //! raw `==` reads false, `carrier_is_abstract_spec` returns false, and the
    //! abstract-spec-carrier dispatch gates (WI-598/601/608/609/614) spuriously
    //! skip — regressing a legitimately-abstract spec value (a `FiniteCollection`
    //! `map`/`filter` result) to a loud "no such member (dot dispatch)" error.
    //!
    //! The load pipeline canonicalizes at the producer (WI-581), so this divergent
    //! interning is not reproducible through a source-level load — the test injects
    //! it directly, which is the level at which the gap is observable.
    use crate::kb::ClauseLabel;
    use super::super::{carrier_is_abstract_spec, provides_rids_by_spec, spec_has_any_providers};
    use crate::intern::SymbolKind;
    use crate::kb::term::Term;
    use crate::kb::ClauseKind;
    use crate::kb::KnowledgeBase;
    use smallvec::SmallVec;

    #[test]
    fn provider_fact_spec_base_under_noncanonical_symbol_still_counts() {
        let mut kb = KnowledgeBase::new();

        // The reflection functor `spec_has_any_providers` resolves by QN. Defined
        // (not merely interned) so `try_resolve_symbol` finds it AND so the fact's
        // head functor is canonical (satisfying the WI-581 assert on assert_fact).
        let root_scope = kb.global_scope();
        let provides_sym = kb.define_symbol(
            "SortProvidesInfo",
            "anthill.reflect.SortProvidesInfo",
            SymbolKind::Entity,
            root_scope,
        );

        // S_alt: an unresolved scan-time interning of the spec's QN. Interned
        // BEFORE the `define` below so the resolved copy becomes the canonical
        // `by_qualified_name` entry and S_alt is the non-canonical twin.
        let s_alt = kb.intern("test.finite.FiniteCollection");
        // S_canon: the resolved copy — registered in `by_qualified_name`, hence
        // the canonical symbol for the QN. No entity children ⇒ a spec sort.
        let s_canon = kb.define_symbol(
            "FiniteCollection",
            "test.finite.FiniteCollection",
            SymbolKind::Sort,
            root_scope,
        );

        // Precondition that makes the test discriminate raw `==` from canonical:
        // the two internings are distinct symbols yet canonicalize equal.
        assert_ne!(
            s_alt, s_canon,
            "the two internings must be distinct symbols"
        );
        assert_eq!(
            kb.canonical_sort_sym(s_alt),
            s_canon,
            "S_alt must canonicalize to S_canon",
        );

        // A provider fact `SortProvidesInfo(spec: Ref(S_alt))` — the spec base
        // carries the NON-canonical symbol, while the head functor stays canonical.
        let spec_key = kb.intern("spec");
        let spec_ref = kb.alloc(Term::Ref(s_alt));
        let head = kb.alloc(Term::Fn {
            functor: provides_sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(spec_key, spec_ref)]),
        });
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        kb.assert_fact(head, sort, domain, None, ClauseLabel::Runtime);

        // Query with the canonical symbol. Pre-fix `view_base_sym == spec_sort`
        // (S_alt == S_canon) is false; the canonical comparison is true.
        assert!(
            spec_has_any_providers(&kb, s_canon),
            "a provider fact whose spec base interns non-canonically must still \
             count as a provider (WI-617)",
        );
        // Query side is canonicalized symmetrically: querying with the
        // non-canonical twin also matches (both sides pass through
        // `canonical_sort_sym`).
        assert!(
            spec_has_any_providers(&kb, s_alt),
            "querying with the non-canonical twin must also match (query-side \
             canonicalization, WI-617)",
        );
        // The load-bearing consumer: the abstract-spec-carrier dispatch gate.
        assert!(
            carrier_is_abstract_spec(&kb, s_canon),
            "carrier_is_abstract_spec must see the non-canonical provider (WI-617)",
        );

        // Negative control: an unrelated sort with NO provider fact must read
        // false — pinning that the predicate is not vacuously true (a future
        // refactor that always returned true would be caught here).
        let unrelated = kb.define_symbol(
            "Unrelated",
            "test.finite.Unrelated",
            SymbolKind::Sort,
            root_scope,
        );
        assert!(
            !spec_has_any_providers(&kb, unrelated),
            "a sort with no provider fact must not count as having providers",
        );
    }

    /// A ROW FILED BEFORE ITS NAME MOVED IS FOUND WHERE THE NAME IS NOW (WI-20261010-ANK4X).
    /// The index keys a row when it is asserted, by `canonical_sort_sym` of the symbols
    /// its head spells — and a name's canonical symbol can move afterwards, both ways the
    /// symbol table has of moving one (`SymbolTable::set_canonical`):
    ///
    ///  1. the name is SPELLED before it is declared: the row is written with the
    ///     interned symbol, which is its own canonical image until the declaration
    ///     arrives and makes it the declared symbol's twin;
    ///  2. the qualified name is defined a second time, under another local name: the
    ///     symbol declared first is no longer its own image.
    ///
    /// The build this index used to be re-keyed every row at each rebuild, two or three
    /// times a load, so the question never arose. Now the symbol table counts the moves
    /// and a read that finds the count moved keys every row again. Found by
    /// /code-review, as the WI-617 row above with two of its lines the other way round.
    ///
    /// Injected, as that row is: a load defines every name it will use before it
    /// asserts a fact (scan pass 1), so no source reaches either move within one load.
    ///
    /// CONTROL, MEASURED (2026-10-11): with `set_canonical` counting nothing, this row
    /// fails at the first read after the declaration — the first provider is under the
    /// interned symbol and the read, looking under the declared one, finds the second
    /// alone. With only the arm for a name that had a canonical symbol and gets another
    /// out, it passes move 1 and fails at move 2's first read. In both it is the one
    /// failure of its modules' tests: the two WI-617 rows beside it pass either way,
    /// filing after every name they use is in the table.
    #[test]
    fn a_row_filed_before_its_name_moved_is_found_under_the_names_symbol_now() {
        let mut kb = KnowledgeBase::new();
        let root_scope = kb.global_scope();
        let provides_sym = kb.define_symbol(
            "SortProvidesInfo",
            "anthill.reflect.SortProvidesInfo",
            SymbolKind::Entity,
            root_scope,
        );
        let unrelated =
            kb.define_symbol("Unrelated", "test.moved.Unrelated", SymbolKind::Sort, root_scope);

        // The name is spelled, and a provision of it filed, before it is declared.
        let written = kb.intern("test.moved.Late");
        let spec_key = kb.intern("spec");
        let spec_ref = kb.alloc(Term::Ref(written));
        let head = kb.alloc(Term::Fn {
            functor: provides_sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(spec_key, spec_ref)]),
        });
        let domain = kb.intern("test");
        let first = kb.assert_fact(head, ClauseKind::Fact, domain, None, ClauseLabel::Runtime);
        assert!(
            spec_has_any_providers(&kb, written),
            "premise: the row is found under the symbol it was written with",
        );

        // MOVE 1 — the declaration arrives.
        let declared =
            kb.define_symbol("Late", "test.moved.Late", SymbolKind::Sort, root_scope);
        assert_ne!(written, declared, "premise: two symbols of one name");
        assert_eq!(
            kb.canonical_sort_sym(written),
            declared,
            "premise: the written symbol's canonical image has moved to the declared one",
        );
        // A second provision of the name, FILED WHILE THE FIRST ONE'S KEY IS BEHIND THE
        // TABLE — nothing has read the index since the declaration. It is filed under the
        // name's symbol as it is now; the first row is where it was until a read asks.
        let declared_ref = kb.alloc(Term::Ref(declared));
        let second_head = kb.alloc(Term::Fn {
            functor: provides_sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(spec_key, declared_ref)]),
        });
        let second = kb.assert_fact(
            second_head,
            ClauseKind::Fact,
            domain,
            None,
            ClauseLabel::Runtime,
        );
        assert_ne!(first, second, "premise: two rows");
        assert_eq!(
            provides_rids_by_spec(&kb, declared),
            vec![first, second],
            "a provision filed before its spec was declared and one filed after are both \
             provisions of the declared spec, in relation order",
        );
        assert!(
            spec_has_any_providers(&kb, declared),
            "a provision filed before its spec was declared is a provision of the \
             declared spec",
        );
        assert!(
            spec_has_any_providers(&kb, written),
            "and still one when asked with the symbol it was written with",
        );

        // MOVE 2 — the qualified name is defined again, under another local name.
        let again =
            kb.define_symbol("LateAgain", "test.moved.Late", SymbolKind::Sort, root_scope);
        assert_ne!(again, declared, "premise: a second resolved symbol of the name");
        assert_eq!(
            kb.canonical_sort_sym(declared),
            again,
            "premise: the first declaration's canonical image has moved to the second",
        );
        assert!(
            spec_has_any_providers(&kb, again),
            "the provision follows the name to the symbol that is canonical for it now",
        );
        assert!(spec_has_any_providers(&kb, declared), "asked with the earlier symbol too");

        assert!(
            !spec_has_any_providers(&kb, unrelated),
            "NEGATIVE: a sort nothing provides — the index did not come to answer yes",
        );
    }

    /// The spec bucket files a provision on whichever carrier its fact holds the spec:
    /// one with a binding written through a type alias is a value, and is a provider like
    /// any other. (Written for the scan that stood in for the bucket while the index was
    /// not built; since WI-20261010-ANK4X the row is filed where it is asserted, by the
    /// same read of the field.)
    ///
    /// Injected, as the row above is. FAILS with the filing reading a term alone (the
    /// `spec` field taken only where it is a `Value::Term`).
    #[test]
    fn a_provision_whose_spec_is_held_as_a_value_is_filed_under_its_spec() {
        use crate::eval::value::Value;
        use crate::kb::node_occurrence::{empty_span, NodeOccurrence, TypeChild, TypeNode};
        let mut kb = KnowledgeBase::new();
        let root_scope = kb.global_scope();
        let provides_sym = kb.define_symbol(
            "SortProvidesInfo",
            "anthill.reflect.SortProvidesInfo",
            SymbolKind::Entity,
            root_scope,
        );
        let sort_view = kb.define_symbol(
            "SortView",
            "anthill.reflect.SortView",
            SymbolKind::Entity,
            root_scope,
        );
        let spec = kb.define_symbol("Show", "test.scan.Show", SymbolKind::Sort, root_scope);
        let int = kb.define_symbol("Int", "test.scan.Int", SymbolKind::Sort, root_scope);
        let money = kb.define_symbol("Money", "test.scan.Money", SymbolKind::Sort, root_scope);

        // `Show[T = Money]` over `sort Money = Int`, as the loader stores it: a view
        // whose binding is the alias's occurrence.
        let int_ref = kb.alloc(Term::Ref(int));
        let binding = Value::Node(NodeOccurrence::new_type(
            TypeNode::Aliased {
                alias: money,
                stands_for: TypeChild::Interned(int_ref),
            },
            empty_span(),
            None,
        ));
        let spec_ref = kb.alloc(Term::Ref(spec));
        let t_key = kb.intern("T");
        let view = Value::Entity {
            functor: sort_view,
            pos: std::rc::Rc::from(vec![Value::term(spec_ref)]),
            named: std::rc::Rc::from(vec![(t_key, binding)]),
        };
        let spec_key = kb.intern("spec");
        let domain = kb.intern("test");
        kb.assert_fact_carrier(
            provides_sym,
            Vec::new(),
            vec![(spec_key, view)],
            ClauseKind::Fact,
            domain,
            None,
            ClauseLabel::Runtime,
        );
        assert!(
            spec_has_any_providers(&kb, spec),
            "a provision held as a value is a provider of its spec",
        );
        assert!(!spec_has_any_providers(&kb, int), "and of no other sort");
    }
}

#[cfg(test)]
mod wi621_carrier_neutral_goal_subst {
    //! WI-621 — the σ substitution ([`substitute_ref_terms`]) and the conjunction
    //! split ([`clause_conjuncts`]) over a value precondition / guard / postcondition
    //! goal are CARRIER-NEUTRAL: a DENOTED `Value::Node` goal grounds its `var_ref`
    //! parameters and decomposes its `conjunction` through the View layer, never
    //! reifying to a `TermId` (the retired `value_goal_term`) and never converting
    //! term↔occurrence. The common `Value::Term` goal rides the term fast path
    //! unchanged (covered by wi067 / wi539 / wi557); these tests exercise precisely
    //! the `Value::Node` carrier that fast path skips.
    use super::super::{clause_conjuncts, substitute_ref_terms};
    use crate::eval::value::Value;
    use crate::intern::{Symbol, SymbolKind};
    use crate::kb::load::register_prelude;
    use crate::kb::node_occurrence::{Expr, NodeOccurrence};
    use crate::kb::term::{Literal, Term};
    use crate::kb::term_view::{TermView, ViewHead};
    use crate::kb::KnowledgeBase;
    use crate::span::{SourceId, SourceSpan};
    use std::collections::HashMap;
    use std::rc::Rc;

    fn span() -> SourceSpan {
        SourceSpan::new(SourceId::from_raw(0), 0, 1)
    }

    fn e(x: Expr) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_expr(x, span(), None)
    }

    /// A `register_prelude` KB with the two reflect functors these tests build by
    /// hand (`var_ref`, `conjunction`) registered — `register_prelude` covers
    /// `eq` / literals but not the reflect `Expr` constructors a full stdlib load
    /// would. `name` is interned so a `var_ref`'s `name` child reads.
    fn kb() -> KnowledgeBase {
        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        let global = kb.global_scope();
        kb.symbols.define_qualified_only(
            "var_ref",
            "anthill.reflect.Expr.var_ref",
            SymbolKind::Entity,
            global,
        );
        kb.symbols
            .define_qualified_only("conjunction", "conjunction", SymbolKind::Entity, global);
        kb.intern("name");
        kb
    }

    /// σ grounds a `var_ref` parameter inside a DENOTED `Value::Node` goal:
    /// `eq(var_ref(b), 0)` with σ = {b ↦ 5} becomes `eq(5, 0)` — read + rebuilt
    /// through the View layer as a carrier-neutral `Value::Entity` (NOT a reified
    /// opaque `Value::Term` of the whole goal), with the parameter grounded.
    #[test]
    fn node_goal_var_ref_grounds_carrier_neutrally() {
        let mut kb = kb();
        let b = kb.intern("b");
        let eq = kb.eq_functor();
        let goal = Value::Node(e(Expr::Apply {
            recv_type: None,
            functor: eq,
            pos_args: vec![e(Expr::VarRef { name: b }), e(Expr::Const(Literal::Int(0)))],
            named_args: vec![],
            type_args: vec![],
        }));

        let mut sigma: HashMap<Symbol, _> = HashMap::new();
        sigma.insert(b, kb.alloc(Term::Const(Literal::Int(5))));
        let grounded = substitute_ref_terms(&mut kb, &goal, &sigma);

        // A transient goal is legitimately a non-hash-consed `Value::Entity` — never
        // reified whole to an opaque `Value::Term`.
        assert!(
            matches!(grounded, Value::Entity { .. }),
            "expected Entity, got {grounded:?}"
        );
        // Structurally `eq(5, 0)`.
        match grounded.head(&kb) {
            ViewHead::Functor {
                functor: f,
                pos_arity,
                ..
            } => {
                assert_eq!(f, eq);
                assert_eq!(pos_arity, 2);
            }
            other => panic!("expected Functor{{eq}}, got {other:?}"),
        }
        match grounded.pos_arg(&kb, 0).expect("operand 0").head(&kb) {
            ViewHead::Const(Literal::Int(5)) => {}
            other => panic!("var_ref(b) must ground to 5, got {other:?}"),
        }
        match grounded.pos_arg(&kb, 1).expect("operand 1").head(&kb) {
            ViewHead::Const(Literal::Int(0)) => {}
            other => panic!("second operand must stay 0, got {other:?}"),
        }
    }

    /// An UNMAPPED `var_ref` (a parameter with no σ binding — a symbolic argument)
    /// survives substitution intact: the open-world variable the resolver flounders
    /// on, so nothing is spuriously grounded.
    #[test]
    fn node_goal_unmapped_var_ref_survives() {
        let mut kb = kb();
        let b = kb.intern("b");
        let var_ref_sym = kb.resolve_symbol("anthill.reflect.Expr.var_ref");
        let eq = kb.eq_functor();
        let goal = Value::Node(e(Expr::Apply {
            recv_type: None,
            functor: eq,
            pos_args: vec![e(Expr::VarRef { name: b }), e(Expr::Const(Literal::Int(0)))],
            named_args: vec![],
            type_args: vec![],
        }));
        // σ binds a DIFFERENT symbol, so `b` stays symbolic.
        let mut sigma: HashMap<Symbol, _> = HashMap::new();
        sigma.insert(kb.intern("other"), kb.alloc(Term::Const(Literal::Int(9))));
        let out = substitute_ref_terms(&mut kb, &goal, &sigma);
        match out.pos_arg(&kb, 0).expect("operand 0").head(&kb) {
            ViewHead::Functor {
                functor: f, ..
            } => {
                assert_eq!(
                    f, var_ref_sym,
                    "an unmapped var_ref must survive, not ground"
                )
            }
            other => panic!("expected surviving var_ref, got {other:?}"),
        }
    }

    /// `clause_conjuncts` decomposes `conjunction(g1, g2)` carrier-neutrally when it
    /// is a DENOTED `Value::Node`, yielding the two goal conjuncts carrier-faithful
    /// (each still a `Value::Node`) — never reifying the wrapper.
    #[test]
    fn node_conjunction_splits_carrier_faithfully() {
        let mut kb = kb();
        let conjunction = kb.resolve_symbol("conjunction");
        let eq = kb.eq_functor();
        let goal = |n: i64| {
            e(Expr::Apply {
                recv_type: None,
                functor: eq,
                pos_args: vec![
                    e(Expr::Const(Literal::Int(n))),
                    e(Expr::Const(Literal::Int(0))),
                ],
                named_args: vec![],
                type_args: vec![],
            })
        };
        let conj = Value::Node(e(Expr::Apply {
            recv_type: None,
            functor: conjunction,
            pos_args: vec![goal(1), goal(2)],
            named_args: vec![],
            type_args: vec![],
        }));

        let parts = clause_conjuncts(&kb, &conj);
        assert_eq!(
            parts.len(),
            2,
            "conjunction(g1, g2) must split into 2 conjuncts"
        );
        assert!(
            parts.iter().all(|p| matches!(p, Value::Node(_))),
            "conjuncts stay carrier-faithful (Node), not reified",
        );

        // A non-conjunction goal is its own single conjunct.
        assert_eq!(clause_conjuncts(&kb, &Value::Node(goal(7))).len(), 1);
    }

    /// The rebuilt `Value::Entity` re-canonicalizes named args: a DENOTED `Value::Node`
    /// goal whose named children are in NON-canonical source order (which a
    /// non-entity-functor occurrence keeps) is rebuilt with `canonicalize_record_named_args`
    /// order — the invariant the order-sensitive discrim tree matches against. Without
    /// the sort the goal would descend a different trie path than a canonically-keyed
    /// KB fact and spuriously miss.
    #[test]
    fn node_goal_named_args_rebuilt_canonically() {
        let mut kb = kb();
        // Intern `a` before `z` so `a` has the lower Symbol index (the canonical
        // fallback order for a non-entity functor). `pred` is a plain (non-entity)
        // functor, so its occurrence keeps source order.
        let a = kb.intern("a");
        let z = kb.intern("z");
        let b = kb.intern("b");
        let pred = kb.intern("pred");
        // Build the goal with named args in NON-canonical order: `z` before `a`.
        let goal = Value::Node(e(Expr::Apply {
            recv_type: None,
            functor: pred,
            pos_args: vec![],
            named_args: vec![
                (z, e(Expr::VarRef { name: b })),
                (a, e(Expr::Const(Literal::Int(0)))),
            ],
            type_args: vec![],
        }));
        assert_eq!(
            goal.named_keys(&kb),
            vec![z, a],
            "source order is non-canonical (z, a)"
        );

        let mut sigma: HashMap<Symbol, _> = HashMap::new();
        sigma.insert(b, kb.alloc(Term::Const(Literal::Int(5))));
        let grounded = substitute_ref_terms(&mut kb, &goal, &sigma);

        // The rebuild must match canonicalize_record_named_args order for `pred`.
        let mut expected = vec![(z, ()), (a, ())];
        kb.canonicalize_record_named_args(pred, &mut expected);
        let expected_keys: Vec<Symbol> = expected.iter().map(|(k, _)| *k).collect();
        assert_ne!(
            expected_keys,
            vec![z, a],
            "canonical order must differ from source"
        );
        assert_eq!(
            grounded.named_keys(&kb),
            expected_keys,
            "rebuilt Entity named args must be canonically ordered",
        );
    }

    /// A σ-parameter nested inside a native `Value::Tuple` operand of a goal is
    /// grounded — the tuple reads as its `TupleLiteral(_1: …, _2: …)` twin, and the walk
    /// recurses into it as the term-side walk descends a tuple `Term::Fn`, not the
    /// verbatim `_` clone. The labels are interned, as a program that writes a pair has.
    #[test]
    fn tuple_operand_var_ref_grounds() {
        let mut kb = kb();
        let first = kb.intern(&crate::intern::positional_label(0));
        kb.intern(&crate::intern::positional_label(1));
        let b = kb.intern("b");
        let pred = kb.intern("pred");
        let var_ref_b = kb.make_var_ref_term(b);
        let zero = kb.alloc(Term::Const(Literal::Int(0)));
        // Goal `pred((var_ref(b), 0))` with a native tuple operand.
        let tuple = Value::Tuple {
            pos: Rc::from(vec![Value::term(var_ref_b), Value::term(zero)]),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };
        let goal = Value::Entity {
            functor: pred,
            pos: Rc::from(vec![tuple]),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };

        let mut sigma: HashMap<Symbol, _> = HashMap::new();
        sigma.insert(b, kb.alloc(Term::Const(Literal::Int(5))));
        let grounded = substitute_ref_terms(&mut kb, &goal, &sigma);

        let tuple_out = grounded.pos_arg(&kb, 0).expect("tuple operand");
        let tuple_literal = kb.resolve_symbol(crate::parse::desugar_target::qualified(
            crate::parse::desugar_target::TUPLE_LITERAL,
        ));
        assert!(
            matches!(
                tuple_out.head(&kb),
                ViewHead::Functor { functor: f, pos_arity: 0, named_arity: 2 } if f == tuple_literal
            ),
            "operand stays a tuple",
        );
        match tuple_out.named_arg(&kb, first).expect("tuple elem 0").head(&kb) {
            ViewHead::Const(Literal::Int(5)) => {}
            other => panic!("var_ref(b) inside the tuple must ground to 5, got {other:?}"),
        }
    }
}

#[cfg(test)]
mod wi799_tuple_align_policy {
    //! WI-799/WI-803 — [`TupleAlign`] is a POLICY over three axes, and the equality
    //! relation gets its own discipline.
    //!
    //! These drive [`align_named_tuple_slots`] and [`unify_named_tuple`]
    //! DIRECTLY rather than through a surface program, deliberately. The
    //! asymmetry this ticket fixes is not reachable from source: the only caller
    //! that reaches a width-mismatched `unify_named_tuple` is `check_apply_iter`'s
    //! INFERENCE unify, whose failure is tolerated because conformance
    //! ([`types_compatible`], which legitimately keeps width) decides acceptance
    //! separately — measured, by instrumenting every `unify_named_tuple` call in
    //! the suite (8254 of them; 4 width-mismatched, all from that one site, and
    //! flipping the mode changed no test outcome). So a surface test would pin
    //! nothing, and the relation has to be pinned where it lives.
    use super::super::*;
    use crate::kb::load::register_prelude;

    fn kb_with_prelude() -> KnowledgeBase {
        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        kb
    }

    /// `(a: Int64, b: Int64)` and `(a: Int64)` as field lists.
    fn fields(kb: &mut KnowledgeBase, names: &[&str]) -> Vec<(Symbol, Value)> {
        let int = kb.resolve_symbol("anthill.prelude.Int64");
        let int_ref = kb.alloc(Term::Ref(int));
        names
            .iter()
            .map(|n| (kb.intern(n), Value::Term { id: int_ref }))
            .collect()
    }

    fn aligns(kb: &mut KnowledgeBase, a: &[&str], b: &[&str], mode: TupleAlign) -> bool {
        slots(kb, a, b, mode).is_some()
    }

    fn slots(
        kb: &mut KnowledgeBase,
        a: &[&str],
        b: &[&str],
        mode: TupleAlign,
    ) -> Option<AlignedSlots> {
        let (af, bf) = (fields(kb, a), fields(kb, b));
        align_named_tuple_slots(kb, &af, &bf, mode)
    }

    /// WI-800 — WHICH slot of `a` each `b` component lands on, now that the
    /// alignment returns the correspondence itself rather than the type pairs.
    /// [`thread_expected_tuple_fields`] writes back into those slots, so the
    /// indices are load-bearing and not merely an implementation detail of the
    /// field-wise relations (which only ever consume them in order).
    #[test]
    fn alignment_reports_the_slot_each_component_matched() {
        let mut kb = kb_with_prelude();
        // Compared as SLICES so the assertion reads the returned `AlignedSlots`
        // itself rather than a `Vec` copy of it — the inline capacity can change
        // without touching this test.
        assert_eq!(
            slots(&mut kb, &["a", "b", "c"], &["a", "c"], TupleAlign::DATA).as_deref(),
            Some([0usize, 2].as_slice()),
            "a width drop must report the SURVIVING components' own slots",
        );
        // WI-803: DATA is `TupleOrder::Free`, so a PERMUTATION aligns — and the
        // slots report where each component actually sits, which is the whole
        // content of the correspondence for a reader that fetches by name.
        assert_eq!(
            slots(
                &mut kb,
                &["a", "b", "c"],
                &["c", "a"].as_slice(),
                TupleAlign::DATA
            )
            .as_deref(),
            Some([2usize, 0].as_slice()),
            "a permuted b-list reports each component's own slot in `a`",
        );
        // WI-803 INVERTED THIS. The scan used to RESUME after the previous match,
        // so a repeated label was taken by the match after the previous one —
        // `["a", "b", "a"]` against `["b", "a"]` gave slots [1, 2], the SECOND `a`.
        // `TupleOrder::Free` looks each name up from the start, which is
        // `field_access`' own rule, so it now takes the FIRST — and the relation
        // and the reader stop disagreeing on a duplicate label (WI-805).
        assert_eq!(
            slots(&mut kb, &["a", "b", "a"], &["b", "a"], TupleAlign::DATA).as_deref(),
            Some([1usize, 0].as_slice()),
            "each name is looked up from the START, so `a` is the FIRST one",
        );
        // ORDER still binds where position is load-bearing: the same permutation
        // is REFUSED for a parameter list and for an equality.
        assert!(
            !aligns(&mut kb, &["a", "b"], &["b", "a"], TupleAlign::PARAM_LIST),
            "a parameter list is applied positionally — no permutation",
        );
        assert!(
            !aligns(&mut kb, &["a", "b"], &["b", "a"], TupleAlign::EQUALITY),
            "order is part of a tuple's IDENTITY, so a permutation is not an equality",
        );
    }

    /// THE DEFECT. An equality relation that answers differently depending on
    /// which side the caller passed first. Under the old `ByName` mode — width
    /// SUBTYPING — the first of these succeeded and the second failed.
    #[test]
    fn equality_is_symmetric_under_width() {
        let mut kb = kb_with_prelude();
        assert!(
            !aligns(&mut kb, &["a", "b"], &["a"], TupleAlign::EQUALITY),
            "EQUALITY must not take a width step in the wide→narrow direction",
        );
        assert!(
            !aligns(&mut kb, &["a"], &["a", "b"], TupleAlign::EQUALITY),
            "EQUALITY must not take a width step in the narrow→wide direction",
        );
    }

    /// The control for the test above: the SUBTYPING discipline is where width
    /// belongs, and it is directional BY DESIGN there — `<:` is not symmetric.
    /// If this ever goes symmetric, width subtyping has been broken, and §4.5's
    /// "its inhabitants arrive by width subtyping from a wider tuple" (the only
    /// way a one-component tuple type is inhabited) goes with it.
    #[test]
    fn data_subtyping_keeps_its_direction() {
        let mut kb = kb_with_prelude();
        assert!(
            aligns(&mut kb, &["a", "b"], &["a"], TupleAlign::DATA),
            "DATA <: must admit width — a wider actual satisfies a narrower expected",
        );
        assert!(
            !aligns(&mut kb, &["a"], &["a", "b"], TupleAlign::DATA),
            "DATA <: must NOT invent components the actual does not have",
        );
    }

    /// WI-804: the width drop is NAME-KEYED, from anywhere, not a prefix.
    #[test]
    fn data_width_drops_from_the_middle() {
        let mut kb = kb_with_prelude();
        assert!(aligns(
            &mut kb,
            &["a", "b", "c"],
            &["a", "c"],
            TupleAlign::DATA
        ));
    }

    /// The SECOND axis, which WI-788 shipped a comment denying existed. Granting
    /// the synthetic escape to a data tuple would relate `(a: Int64, b: Int64)` to
    /// `(Int64, Int64)` — proposal 004 rule 4 makes those different types.
    #[test]
    fn synthetic_escape_is_the_param_lists_alone() {
        let mut kb = kb_with_prelude();
        assert!(
            aligns(&mut kb, &["a", "b"], &["_1", "_2"], TupleAlign::PARAM_LIST),
            "a named-binder callback must accept a multi-param op's eta arrow",
        );
        assert!(
            !aligns(&mut kb, &["a", "b"], &["_1", "_2"], TupleAlign::DATA),
            "a DATA tuple must not relate to its positional spelling",
        );
        assert!(
            !aligns(&mut kb, &["a", "b"], &["_1", "_2"], TupleAlign::EQUALITY),
            "EQUALITY must not inherit the param-list escape along with exact width",
        );
    }

    /// The fourth combination — `Subset` width with the synthetic escape — is
    /// UNCONSTRUCTIBLE outside `mod tuple_align`, which is load-bearing rather
    /// than tidy: the escape branch zips, and `zip` truncates, so that policy
    /// would relate `(a, b, c)` to the positional `(_1, _2)` by dropping `c`.
    /// This test pins that no discipline HAS that pairing; the seal (private
    /// fields, three consts as the only constructors) is what stops one being
    /// written, and the `debug_assert` in the escape branch is what would catch
    /// it if the seal were ever reopened.
    #[test]
    fn no_discipline_pairs_subset_width_with_the_synthetic_escape() {
        for (name, m) in [
            ("DATA", TupleAlign::DATA),
            ("PARAM_LIST", TupleAlign::PARAM_LIST),
            ("EQUALITY", TupleAlign::EQUALITY),
        ] {
            assert!(
                !(m.width() == TupleWidth::Subset && m.names() == TupleNames::ExactOrSynthetic),
                "{name} pairs subset width with the synthetic escape — that aligns by truncation",
            );
        }
    }

    /// The axes are INDEPENDENT, which is the whole point of the struct: no two
    /// disciplines agree on ALL of them, so no single enum over one axis can
    /// express the three.
    ///
    /// WI-803 weakened the original claim, which was "each differs from the other
    /// two in exactly ONE axis". With `order` added that is false — DATA and
    /// EQUALITY now differ on width AND order — and the assertions below were
    /// blind to it, testing only `width()` and `names()`. A test whose stated job
    /// is pinning the grid must cover the axis a ticket just added, or the axis
    /// ships unpinned.
    #[test]
    fn the_three_disciplines_are_distinct_points_in_the_grid() {
        assert_eq!(TupleAlign::EQUALITY.width(), TupleAlign::PARAM_LIST.width());
        assert_ne!(TupleAlign::EQUALITY.names(), TupleAlign::PARAM_LIST.names());
        assert_eq!(TupleAlign::EQUALITY.names(), TupleAlign::DATA.names());
        assert_ne!(TupleAlign::EQUALITY.width(), TupleAlign::DATA.width());
        // WI-803's axis: DATA is the only order-free discipline, and it is what
        // separates DATA from EQUALITY on a second coordinate.
        assert_eq!(TupleAlign::DATA.order(), TupleOrder::Free);
        assert_eq!(TupleAlign::PARAM_LIST.order(), TupleOrder::Preserved);
        assert_eq!(TupleAlign::EQUALITY.order(), TupleOrder::Preserved);
        assert_ne!(TupleAlign::EQUALITY.order(), TupleAlign::DATA.order());
    }
}

/// WI-802 — the `anthill.prelude.Function` recognizer has ONE owner.
///
/// The convention was hand-compared at three independent sites, so a rename or
/// namespace move of the stdlib sort could fix two and leave the third matching
/// nothing — and the third's failure is SILENT: the `Function`-slot argument
/// check simply stops firing, reverting to the no-check state WI-788 fixed, with
/// no test failing on the recognizer ITSELF. These tests are that missing
/// coverage: they fail at the recognizer, naming the cause, instead of leaving a
/// reader to infer it from the downstream callable-typing failures a broken
/// constant produces (44 in the `wi_tests` binary alone, measured by breaking
/// it; the workspace figure is higher).
#[cfg(test)]
mod wi802_function_spec_owner_tests {
    use super::super::{
        extract_sort_ref_sym, function_spec_parts, is_function_spec, FUNCTION_SPEC_QNAME,
    };
    use crate::eval::value::Value;
    use crate::intern::SymbolKind;
    use crate::kb::test_support::load_stdlib;

    /// THE guard the ticket asks for: the constant must name a sort the stdlib
    /// actually DECLARES. Rename or move `anthill.prelude.Function` and this
    /// fails here, pointing at the one line to update.
    #[test]
    fn the_recognizer_names_a_sort_the_stdlib_declares() {
        let kb = load_stdlib(None);
        let f = kb
            .try_resolve_symbol(FUNCTION_SPEC_QNAME)
            .unwrap_or_else(|| {
                panic!(
                    "the stdlib declares no `{FUNCTION_SPEC_QNAME}` — if the sort was \
                    renamed or moved, update FUNCTION_SPEC_QNAME, which is the ONE \
                    place kb::typing spells it"
                )
            });
        assert!(kb.has_kind(f, SymbolKind::Sort), "it must be a SORT");
        assert!(
            is_function_spec(&kb, f),
            "the owner recognizes its own referent"
        );
    }

    /// Identity is by QUALIFIED name, never by last segment (spec §8.6, the
    /// WI-672 direction): a bare `Function` is a DIFFERENT sort. Loosening the
    /// owner to a short-name compare would conflate a user's top-level
    /// `sort Function` with the stdlib spec and make it callable.
    ///
    /// Split from its sibling below because the two bare spellings reach
    /// `qualified_name_of` through DIFFERENT branches: an UNRESOLVED symbol
    /// falls back to its short name (this test), while a namespace-less
    /// top-level declaration is RESOLVED with a bare qualified name (the next).
    /// They need separate KBs — once a fixture declares `sort Function`,
    /// `intern("Function")` resolves to it and the unresolved branch is
    /// unreachable.
    #[test]
    fn an_unresolved_function_name_is_not_the_stdlib_sort() {
        let mut kb = load_stdlib(None);
        let unresolved = kb.intern("Function");
        assert!(
            kb.kinds(unresolved).is_empty(),
            "no such declaration ⇒ unresolved"
        );
        assert_eq!(
            kb.qualified_name_of(unresolved),
            "Function",
            "falls back to short name"
        );
        assert!(!is_function_spec(&kb, unresolved));
    }

    /// The case the doc actually warns about: a REAL user sort. A namespace-less
    /// top-level `sort Function` lands in `<global>` with the bare qualified name
    /// `Function`, so it is resolved — and must still not be the stdlib spec.
    #[test]
    fn a_user_declared_top_level_function_sort_is_not_the_stdlib_sort() {
        let kb = load_stdlib(Some("sort Function\n  sort A = ?\n  sort B = ?\nend\n"));

        let declared = kb
            .try_resolve_symbol("Function")
            .expect("top-level `sort Function`");
        assert!(kb.has_kind(declared, SymbolKind::Sort));
        assert_eq!(
            kb.qualified_name_of(declared),
            "Function",
            "resolved, bare QN"
        );
        assert!(
            !is_function_spec(&kb, declared),
            "a user's own sort is NOT the stdlib spec"
        );

        // ... and the stdlib one still is, in the very same KB.
        let stdlib = kb
            .try_resolve_symbol(FUNCTION_SPEC_QNAME)
            .expect("stdlib Function");
        assert!(is_function_spec(&kb, stdlib));
        assert_ne!(declared, stdlib, "two distinct symbols");
    }

    /// Both readers now inherit ONE rule about what counts as a callable rather
    /// than each restating it: a `Function` binding no `B` names no result type.
    /// `E` is genuinely optional — omitting it is effect-polymorphism, not a
    /// malformed type — so it must NOT be folded into the same refusal.
    #[test]
    fn a_result_binding_is_required_but_an_effect_row_is_not() {
        let mut kb = load_stdlib(None);
        let f = kb
            .try_resolve_symbol(FUNCTION_SPEC_QNAME)
            .expect("Function");
        let int_sym = kb
            .try_resolve_symbol("anthill.prelude.Int64")
            .expect("Int64");
        let int = Value::term(kb.make_sort_ref(int_sym));
        let (a, b, e) = (kb.intern("A"), kb.intern("B"), kb.intern("E"));

        assert!(
            function_spec_parts(&kb, f, &[(a, int.clone())]).is_none(),
            "no B ⇒ not a callable"
        );
        let bindings = [(a, int.clone()), (b, int.clone())];
        let (param, _result, effects) =
            function_spec_parts(&kb, f, &bindings).expect("A + B is a callable");
        assert!(param.is_some(), "A is read");
        assert!(
            effects.is_none(),
            "a Function without E is effect-polymorphic"
        );

        // E PRESENT — the positive half. Without this, a reader that always
        // returned `None` for E would satisfy the assertion above, and E is what
        // `arrow_parts_extracted` hands to the effect-row conformance checks.
        let with_e = [(a, int.clone()), (b, int.clone()), (e, int.clone())];
        let (_, _, effects) =
            function_spec_parts(&kb, f, &with_e).expect("A + B + E is a callable");
        assert_eq!(
            effects.and_then(|v| extract_sort_ref_sym(&kb, v)),
            Some(int_sym),
            "E is read back, not dropped",
        );

        // Same bindings under a NON-Function base: the recognizer, not the
        // binding names, is what admits this shape.
        let opt = kb
            .try_resolve_symbol("anthill.prelude.Option")
            .expect("Option");
        assert!(function_spec_parts(&kb, opt, &[(a, int.clone()), (b, int)]).is_none());
    }

    /// WI-708 / WI-726: a type param has TWO symbol spellings — the BARE last
    /// segment (`A`, what a written annotation lowers to) and the sort-CANONICAL
    /// one (`anthill.prelude.Function.A`, what a rule citation keys with). The
    /// reader matches by SHORT name precisely so both reach the same slot, which
    /// is why the doc cites [`same_label`]'s lookup rule rather than an identity
    /// comparison.
    ///
    /// Nothing pinned this: swapping `local_name_of` for `qualified_name_of` in
    /// `function_spec_parts` left ALL 3318 workspace tests green (measured), so
    /// the canonical spelling had zero coverage at this reader. It is a live
    /// spelling — `anthill.prelude.Function.A` resolves in a stdlib KB — so the
    /// tolerance is real, not dead generality.
    #[test]
    fn a_canonically_spelled_binding_key_reaches_the_same_slot() {
        let mut kb = load_stdlib(None);
        let f = kb
            .try_resolve_symbol(FUNCTION_SPEC_QNAME)
            .expect("Function");
        let int_sym = kb
            .try_resolve_symbol("anthill.prelude.Int64")
            .expect("Int64");
        let int = Value::term(kb.make_sort_ref(int_sym));

        let canon_a = kb
            .try_resolve_symbol("anthill.prelude.Function.A")
            .expect("canonical `A` param symbol");
        let canon_b = kb
            .try_resolve_symbol("anthill.prelude.Function.B")
            .expect("canonical `B` param symbol");
        assert_ne!(
            canon_a,
            kb.intern("A"),
            "canonical and bare are distinct symbols"
        );
        assert_eq!(kb.qualified_name_of(canon_a), "anthill.prelude.Function.A");

        let bindings = [(canon_a, int.clone()), (canon_b, int.clone())];
        let (param, result, _) =
            function_spec_parts(&kb, f, &bindings).expect("canonically-keyed bindings are read");
        assert_eq!(
            param.and_then(|v| extract_sort_ref_sym(&kb, v)),
            Some(int_sym),
            "canonical `A` binds the param slot",
        );
        assert_eq!(
            extract_sort_ref_sym(&kb, result),
            Some(int_sym),
            "canonical `B` binds the result slot",
        );
    }
}

#[cfg(test)]
mod wi842_bracketless_reader_tests {
    //! WI-842 (proposal 058 §4.9) — the two halves of the hardening rule, asked of
    //! the readers directly: a read that asks EXISTENCE stays boolean when a carrier
    //! has two providers, and a read that SELECTS sees BOTH of them.
    //!
    //! In-crate because both readers are `pub(crate)`, and asked of one KB so the two
    //! answers are about the same program — the integration pins
    //! (`wi842_bracketless_readers_test.rs`) drive what the eval and load surfaces then
    //! DO with those answers.
    use super::super::{sort_provides, spec_op_suppliers_for_carrier};
    use crate::kb::load::{self, NullResolver};
    use crate::kb::KnowledgeBase;

    /// `Leaf` self-provides `Desc` and owns `describe`; `Rival` provides `Desc` for
    /// `Leaf` too, with its own. The pair LOADS because `Rival` is CONCRETE and so
    /// exempt from the witness rule, leaving `Leaf`'s SELF-PROVIDER candidate alone in
    /// its group — so both readers can be asked about a genuinely two-provider
    /// carrier. (WI-855 measured a second reason, that a self-provider was a candidate
    /// of no kind at all; WI-859 retired that one and the exemption still holds.)
    const SRC: &str = r#"
namespace wi842u
  sort Desc
    sort T = ?
    operation describe(x: T) -> T
  end
  sort Leaf
    entity leaf
    provides Desc[T = Leaf]
    operation describe(x: Leaf) -> Leaf = x
  end
  sort Rival
    entity rival
    provides Desc[T = Leaf]
    operation describe(x: Leaf) -> Leaf = x
  end
  sort Stranger
    entity stranger
  end
end
"#;

    fn kb() -> KnowledgeBase {
        let parsed = crate::parse::parse(SRC).expect("parse");
        let mut kb = KnowledgeBase::new();
        if let Err(errs) = load::load_all(&mut kb, &[&parsed], &NullResolver) {
            panic!(
                "the two-provider program must LOAD — it is the only way to put two \
                 providers in front of a bracket-less read before phase 3b:\n{}",
                errs.iter()
                    .map(|e| e.to_string())
                    .collect::<Vec<_>>()
                    .join("\n")
            );
        }
        kb
    }

    #[test]
    fn an_existence_read_stays_boolean_with_two_providers() {
        let kb = kb();
        let leaf = kb.resolve_symbol("wi842u.Leaf");
        let desc = kb.resolve_symbol("wi842u.Desc");
        let stranger = kb.resolve_symbol("wi842u.Stranger");
        assert!(
            sort_provides(&kb, leaf, desc),
            "two providers satisfy `provides Desc` as well as one — an existence read \
             (the WI-300 `find_dictionary` / `@[simp]` guards) must stay TRUE and hand \
             the real choice to a selecting read (§4.9)"
        );
        assert!(
            !sort_provides(&kb, stranger, desc),
            "`Stranger` declares no provision at all — without this the assertion \
             above would pass for a reader that answers true for anything"
        );
    }

    #[test]
    fn a_selecting_read_sees_both_providers() {
        let mut kb = kb();
        let leaf = kb.resolve_symbol("wi842u.Leaf");
        let desc = kb.resolve_symbol("wi842u.Desc");
        let spec_op = kb.resolve_symbol("wi842u.Desc.describe");
        let short = kb.intern("describe");
        let cands = spec_op_suppliers_for_carrier(&kb, desc, leaf, spec_op, short);
        assert_eq!(
            cands.len(),
            2,
            "the carrier's OWN member and the WITNESS sort's member both supply \
             `describe` for `Leaf`; a length of 1 is the `or_else` chain this ticket \
             replaced, which stopped at its first hit"
        );
        let names: Vec<String> = cands
            .iter()
            .map(|c| kb.qualified_name_of(c.target).to_string())
            .collect();
        assert!(
            names.iter().any(|n| n.ends_with("Leaf.describe"))
                && names.iter().any(|n| n.ends_with("Rival.describe")),
            "both suppliers must be named, by their own operations; got {names:?}"
        );
    }
}

/// WI-955/WI-954 — [`reconstruct_sort_params`] reports a sort's DECLARED parameters
/// and nothing else, and its answer does not depend on the `SortAlias` index.
///
/// WI-955 wrote these to pin two data sources against each other: the WI-657(7)
/// `by_parent` index once the type-check had built it, and a live scan of the
/// `SortAlias` facts before it had. They disagreed — the scan read `<Holder>.mk.C`, an
/// OPERATION's WI-402 existential carrier, as a parameter named `mk.C` OF `Holder` and
/// injected a spurious `mk.C = ?_` binding into every constructor type built for it —
/// and WI-955 joined them onto one keying rule.
///
/// WI-954 REMOVED THE SECOND SOURCE. The reconstruction reads the parameters the loader
/// published, so there is no index to be present or absent and no window before it is
/// built. The tests keep TOGGLING `kb.sort_alias_index` because that is now the
/// experiment: the two answers must be the same because nothing here consults it. And
/// the property they were written for is the sharper one — `mk.C` is still not a
/// parameter of `Holder`, reached through the scope link on the declaration rather than
/// through a rule shared between two decoders.
#[cfg(test)]
mod wi955_one_alias_keying_tests {
    use super::super::{reconstruct_sort_params, value_type_term};
    use crate::eval::value::Value;
    use crate::kb::subst::Substitution;
    use crate::kb::term::Term;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;
    use crate::kb::Symbol;

    /// `Holder` is the ticket's shape: a parametric sort (`T`) whose constructor pins
    /// that param, PLUS a member whose WI-402 existential carrier `C` is declared one
    /// scope deeper (`…Holder.mk.C`). `Spec` and its `= spec` witness are the minimum
    /// that makes `mk` an existential return — `detect_existential_carrier` needs an
    /// `ensures` atom whose first positional is the declared return name.
    const SRC: &str = r#"
namespace test.wi955
  sort Spec
    entity spec
  end
  sort Holder
    sort T = ?
    entity holder(item: T)
    operation mk() -> C ensures Spec[C] = spec
  end
end
"#;

    /// The reconstruction's params for `sort_qn`, by name, from whichever data source
    /// `kb.sort_alias_index` currently selects.
    fn param_names(kb: &mut KnowledgeBase, sort: Symbol) -> Vec<String> {
        let params = reconstruct_sort_params(kb, sort, &Substitution::new());
        params
            .iter()
            .map(|(s, _)| kb.local_name_of(*s).to_string())
            .collect()
    }

    /// The reconstruction reports the DECLARED params, exactly, with the index present
    /// and with it cleared.
    ///
    /// WHAT IT CAUGHT (WI-955): with the pre-WI-954 scan's `.`-boundary prefix slice,
    /// the cleared-index answer was `["T", "mk.C"]` against a declared `["T"]`.
    /// WHAT IT CATCHES NOW: a reconstruction that reads a sort's parameters from
    /// anything but the declaration would go back to varying with the index — and one
    /// that merely LOSES them fails the `== declared` assertion rather than letting two
    /// sources agree at zero.
    #[test]
    fn both_paths_report_the_declared_params_and_nothing_else() {
        let mut kb = load_stdlib(Some(SRC));
        let holder = kb.try_resolve_symbol("test.wi955.Holder").expect("Holder");
        let declared = kb.type_params_of_sort(holder);
        assert_eq!(
            declared,
            vec!["T".to_string()],
            "the sort declares exactly `T`"
        );

        assert!(
            kb.sort_alias_index.is_some(),
            "the type-check built the index"
        );
        let indexed = param_names(&mut kb, holder);

        // The load-time window, where `load_phase_inner` has reset the index. Before
        // WI-954 this selected a different data source; now it must select nothing.
        kb.sort_alias_index = None;
        let scanned = param_names(&mut kb, holder);

        assert_eq!(
            indexed, declared,
            "with the index built: the declared params, exactly"
        );
        assert_eq!(
            scanned, declared,
            "with the index cleared: the same — and `mk.C` is the OPERATION's \
             existential carrier, not a param of the sort",
        );
    }

    /// The same property where a caller meets it: the constructor TYPE the value-typer
    /// builds. `holder(item: 42)` types as `Holder[T = Int64]` — the same hash-consed
    /// term with the index built and with it cleared.
    ///
    /// WHAT IT CAUGHT (WI-955): the pre-index build carried an extra `mk.C = ?_` named
    /// arg, so the two `TermId`s differed; the `T = Int64` binding itself passed either
    /// way (the spurious param was added, not substituted), which is why the render
    /// assertion below spells the WHOLE type rather than checking for the binding.
    #[test]
    fn the_constructor_type_is_identical_before_and_after_the_index() {
        let mut kb = load_stdlib(Some(SRC));
        let ctor = kb
            .try_resolve_symbol("test.wi955.Holder.holder")
            .expect("holder ctor");
        let item = kb.intern("item");
        let value = Value::Entity {
            functor: ctor,
            pos: vec![].into(),
            named: vec![(item, Value::Int(42))].into(),
        };
        let subst = Substitution::new();

        let indexed = value_type_term(&mut kb, &subst, &value);
        kb.sort_alias_index = None;
        let scanned = value_type_term(&mut kb, &subst, &value);

        let (i_tid, s_tid) = (indexed.expect_term(), scanned.expect_term());
        assert_eq!(
            i_tid,
            s_tid,
            "one written value, one type — whichever data source answered; got {} vs {}",
            render_type(&kb, i_tid),
            render_type(&kb, s_tid),
        );
        // Renders the BINDINGS, not just the keys: `Holder[T]` would pass a keys-only
        // check while carrying no `Int64` at all, so the field-driven pinning this
        // reconstruction exists for would go unmeasured.
        assert_eq!(
            render_type(&kb, i_tid),
            "test.wi955.Holder[T = anthill.prelude.Int64]",
            "the sort's own param, pinned by the field — and nothing else",
        );
    }

    /// `Sort[k1 = v1, …]` with each binding's sort head named, for an assertion whose
    /// failure message says what the type actually was.
    fn render_type(kb: &KnowledgeBase, tid: crate::kb::term::TermId) -> String {
        match kb.get_term(tid) {
            Term::Fn {
                functor,
                named_args,
                ..
            } => format!(
                "{}[{}]",
                kb.qualified_name_of(*functor),
                named_args
                    .iter()
                    .map(|(k, v)| format!(
                        "{} = {}",
                        kb.local_name_of(*k),
                        super::super::sort_functor_of(kb, *v)
                            .map(|s| kb.qualified_name_of(s).to_string())
                            .unwrap_or_else(|| format!("{:?}", kb.get_term(*v))),
                    ))
                    .collect::<Vec<_>>()
                    .join(", "),
            ),
            other => format!("{other:?}"),
        }
    }
}

/// WI-963 — the three checkable facts behind [`KnowledgeBase::make_type_var`]'s doc:
/// why an under-determined type is a TERM in the declared reflect vocabulary, why a
/// bare logic `Var` is not enough, and why interning it per NAME is right.
///
/// The question was asked twice about this code. A prose answer rots; these drive it.
#[cfg(test)]
mod wi963_type_var_representation_tests {
    use super::super::{type_head, unify_types, TypeHead};
    use crate::eval::value::Value;
    use crate::kb::subst::Substitution;
    use crate::kb::term::{Term, TermId, Var};
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;

    fn sort_ty(kb: &mut KnowledgeBase, qn: &str) -> TermId {
        let s = kb.try_resolve_symbol(qn).unwrap_or_else(|| panic!("{qn}"));
        kb.make_sort_ref(s)
    }

    /// A bare logic `Var` in TYPE position is a DIFFERENT type form from `type_var`, not a
    /// malformed one. Both are in the vocabulary and each says its own thing: `type_var` is
    /// the PLACEHOLDER (`entity TypeVar(name: Symbol)` — a type the extractor could not name,
    /// minted for an un-annotated lambda binder), while a logic variable is the ENGINE's, and
    /// its flex/rigid kind is the whole of what it means.
    ///
    /// WI-1079 REVERSED THIS ROW'S SECOND HALF, and the old text is worth keeping in view:
    /// "a bare `Var` has no functor, so it is not in the type vocabulary at all". That was
    /// true of the CODE (`type_head` bailed on `functor_sym()` being `None`) and false of the
    /// LANGUAGE — a skolem is a perfectly well-formed type, and reporting it through a variant
    /// whose payload its own doc calls "the offending input" made reflect unable to tell an
    /// opaque constant from a unifiable hole. The reflect layer's job is to represent the
    /// language's types, so a form it cannot express is a defect whether or not a corpus
    /// reaches it.
    ///
    /// CONTROL — three verdicts on three terms built in one test, so none passes vacuously,
    /// and the flex/rigid pair is built from the SAME name so the assertion cannot be
    /// satisfied by rendering. `TypeVar` fails if the stdlib entity is renamed or moved out of
    /// `TypeExtractor`; the other two fail on the WI-1079 back-out (deleting the `ViewHead::
    /// Var` arm in `type_head`), which puts both back to `Error` — that is this file's half of
    /// the measurement, and `wi1079_variable_forms_reflect_test` carries the rest.
    #[test]
    fn a_bare_logic_var_is_its_own_type_form_not_a_placeholder() {
        let mut kb = load_stdlib(None);
        let name = kb.intern("?_");
        let tv = kb.make_type_var(name);
        let flex_vid = kb.fresh_var(name);
        let flex_term = kb.alloc(Term::Var(Var::Global(flex_vid)));
        let rigid_vid = kb.fresh_var(name);
        let rigid_term = kb.alloc(Term::Var(Var::Rigid(rigid_vid)));

        match type_head(&kb, &Value::term(tv)) {
            TypeHead::TypeVar(s) => assert_eq!(kb.local_name_of(s), "?_", "carries its name"),
            _ => panic!("a type_var must classify as TypeHead::TypeVar"),
        }
        match type_head(&kb, &Value::term(flex_term)) {
            TypeHead::FlexVar(v) => assert_eq!(v.raw(), flex_vid.raw(), "carries its identity"),
            _ => panic!("a flexible logic var classifies as `TypeHead::FlexVar`"),
        }
        match type_head(&kb, &Value::term(rigid_term)) {
            TypeHead::Skolem(v) => assert_eq!(v.raw(), rigid_vid.raw(), "carries its identity"),
            _ => panic!("a rigid logic var classifies as `TypeHead::Skolem`"),
        }
    }

    /// THE load-bearing difference. A `type_var` is compatible-with-anything WITHOUT
    /// committing (the M6 flounder posture): it unifies with `Int64` and then, in the
    /// SAME substitution, with `String`, binding nothing either time. A logic `Var`
    /// unifies with `Int64` by BINDING itself, and that substitution then REFUSES
    /// `String` — "this type is undetermined" has silently become "it is `Int64`".
    ///
    /// CONTROL — all four verdicts were measured before being written here, and the two
    /// blocks are each other's control: they assert OPPOSITE outcomes for the same pair
    /// of unifications, so neither can pass by accident.
    ///
    /// The whole-system backout is stronger than this test and worth recording, because
    /// it says the representation is load-bearing for real code rather than only for
    /// these synthetic unifications: making `make_type_var` return a bare
    /// `Var::Global` stops THE STDLIB FROM LOADING, with exactly the commitment this
    /// test describes — `62:39 type mismatch in match.rule: expected Option[T = Pair[A =
    /// ?T, …]], got Option[T = Pair[A = ??_, …]]` (measured, `stream.anthill` and
    /// `list.anthill`). So these tests fail under that backout at their FIXTURE, not at
    /// their assertions; the assertions exist to name WHY, which a load error does not.
    #[test]
    fn a_type_var_never_commits_where_a_logic_var_does() {
        let mut kb = load_stdlib(None);
        let int_ty = sort_ty(&mut kb, "anthill.prelude.Int64");
        let str_ty = sort_ty(&mut kb, "anthill.prelude.String");
        let name = kb.intern("?_");
        let tv = kb.make_type_var(name);

        let mut s = Substitution::new();
        assert!(unify_types(
            &mut kb,
            &mut s,
            &Value::term(tv),
            &Value::term(int_ty)
        ));
        assert!(
            s.bindings.is_empty(),
            "a type_var matches without binding anything"
        );
        assert!(
            unify_types(&mut kb, &mut s, &Value::term(tv), &Value::term(str_ty)),
            "and still matches an INCOMPATIBLE second type — it never committed to Int64",
        );
        assert!(s.bindings.is_empty(), "still nothing bound");

        let vid = kb.fresh_var(name);
        let var_term = kb.alloc(Term::Var(Var::Global(vid)));
        let mut s2 = Substitution::new();
        assert!(unify_types(
            &mut kb,
            &mut s2,
            &Value::term(var_term),
            &Value::term(int_ty)
        ));
        assert_eq!(
            s2.bindings.len(),
            1,
            "a logic var unifies by BINDING itself"
        );
        assert!(
            !unify_types(
                &mut kb,
                &mut s2,
                &Value::term(var_term),
                &Value::term(str_ty)
            ),
            "and is then committed: the same var now REFUSES String — which is why an \
             under-determined type must not be carried as a logic var",
        );
    }

    /// A `type_var`'s identity is its NAME. Interning is therefore nominal identity —
    /// what CLAUDE.md's representation note reserves hash-consing FOR — not the
    /// per-site transient it would be if each unknown carried its own `VarId`.
    ///
    /// CONTROL — the third assertion is the one that fails if this reader ever moves to
    /// logic vars: two independently-minted `?_` VARS are distinct terms, so two
    /// undetermined types would stop being structurally equal. The first two would pass
    /// under any interning scheme and are here to say what the identity IS.
    #[test]
    fn a_type_vars_identity_is_its_name() {
        let mut kb = load_stdlib(None);
        let wildcard = kb.intern("?_");
        let named = kb.intern("?T");
        assert_eq!(
            kb.make_type_var(wildcard),
            kb.make_type_var(wildcard),
            "same name ⇒ one shared hash-consed term",
        );
        assert_ne!(
            kb.make_type_var(wildcard),
            kb.make_type_var(named),
            "different names stay distinct",
        );

        let (v1, v2) = (kb.fresh_var(wildcard), kb.fresh_var(wildcard));
        let t1 = kb.alloc(Term::Var(Var::Global(v1)));
        let t2 = kb.alloc(Term::Var(Var::Global(v2)));
        assert_ne!(
            t1, t2,
            "two logic vars of the SAME name are distinct terms — the contrast: as \
             logic vars, two undetermined types would never be structurally equal",
        );
    }
}

/// WI-958 — "which symbol declares this operation" now has ONE owner
/// ([`impl_parent_of_op`]), and "the parametric sort that declares it" has one more
/// on top of it ([`spec_op_parent_sort`]), which [`self_receiver_spec_sort`] narrows
/// rather than re-derives. Three qualified-name splits became one.
///
/// CONTROL, stated plainly: **no test here fails when the merge is backed out.** The
/// merge is behaviour-preserving by construction — each of the three sites computed
/// the same parent already, and the one gate it ADDS (`has_kind(Sort)` on
/// `self_receiver_spec_sort`) is unreachable, as [`spec_op_parent_sort`]'s doc records.
/// The ticket said as much: the value is that three copies cannot DRIFT.
///
/// So these are drift guards, and each test's own doc names the edit it catches and
/// what that edit actually does when MEASURED — which in two cases is not what this
/// module's first draft predicted. Read those, not a summary here.
#[cfg(test)]
mod wi958_one_op_parent_tests {
    use super::super::{
        impl_parent_of_op, lookup_operation_info_full, self_receiver_spec_sort, spec_op_parent_sort,
    };
    use crate::intern::SymbolKind;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::{KnowledgeBase, Symbol};

    /// The four shapes the three readers must tell apart, in one namespace:
    /// a parametric sort's op WITH a self-receiver (`take`) and WITHOUT one (`make`),
    /// a NON-parametric sort's op (`describe`), and a FREE op (`loose`).
    const SRC: &str = r#"
namespace test.wi958
  sort Spec
    sort T = ?
    operation take(s: Self) -> T
    operation make(x: T) -> Self
  end

  sort Plain
    entity plain(n: Int64)
    operation describe(p: Plain) -> Int64 = 0
  end

  operation loose(n: Int64) -> Int64 = 0
end
"#;

    fn sym(kb: &KnowledgeBase, qn: &str) -> Symbol {
        kb.try_resolve_symbol(qn)
            .unwrap_or_else(|| panic!("resolve {qn}"))
    }

    /// All three readers on one op, as qualified names — `None` renders as `-`.
    fn readers(kb: &KnowledgeBase, op_qn: &str) -> (String, String, String) {
        let op_sym = sym(kb, op_qn);
        let info = lookup_operation_info_full(kb, op_sym)
            .unwrap_or_else(|| panic!("{op_qn} has no OperationInfo"));
        let name = |s: Option<Symbol>| {
            s.map(|s| kb.qualified_name_of(s).to_string())
                .unwrap_or_else(|| "-".into())
        };
        (
            name(impl_parent_of_op(kb, op_sym)),
            name(spec_op_parent_sort(kb, op_sym)),
            name(self_receiver_spec_sort(kb, &info, op_sym)),
        )
    }

    /// DRIVES each reader's own gate, on the shape that gate exists to reject.
    ///
    /// CONTROLS, each MEASURED by making the edit and re-running:
    ///  - collapse `self_receiver_spec_sort` into `spec_op_parent_sort`: BOTH tests
    ///    fail, and not on an assertion — THE STDLIB STOPS LOADING (`collect.effects`
    ///    undeclared, `FiniteCollection.collect.requires` missing, `Stream` vs
    ///    `MappedStream` rule mismatch). The self-receiver gate is what keeps the
    ///    WI-357 carrier bind and effect-close off a non-receiver op. Any test using
    ///    the stdlib fixture catches this; it is here to say WHICH gate did it.
    ///  - drop the parametric gate from `spec_op_parent_sort`: row 3 fails (`Plain`,
    ///    a sort with no `sort <P> = ?`, would report as a spec sort).
    ///  - drop the `has_kind(Sort)` gate: NOTHING fails, here or in the workspace.
    ///    Expected — that gate is unreachable, exactly as its own doc says. It is not
    ///    dead code but an unmet precondition stated where it belongs; no test can
    ///    justify it, so this comment does.
    ///
    /// The merge itself is not controlled by this test: it passed before the merge too,
    /// since all three copies of the split agreed.
    #[test]
    fn each_reader_narrows_the_one_before_it() {
        let kb = load_stdlib(Some(SRC));
        let spec = "test.wi958.Spec";

        assert_eq!(
            readers(&kb, "test.wi958.Spec.take"),
            (spec.into(), spec.into(), spec.into()),
            "a parametric sort's op with a self-receiver param: all three answer the sort",
        );
        assert_eq!(
            readers(&kb, "test.wi958.Spec.make"),
            (spec.into(), spec.into(), "-".into()),
            "still a spec op — but no param is typed `Spec`, so it has no self-receiver",
        );
        assert_eq!(
            readers(&kb, "test.wi958.Plain.describe"),
            ("test.wi958.Plain".into(), "-".into(), "-".into()),
            "`Plain` declares no `sort <P> = ?`: the owner is a sort, but not a SPEC sort",
        );
        assert_eq!(
            readers(&kb, "test.wi958.loose"),
            ("test.wi958".into(), "-".into(), "-".into()),
            "a free op's owner is its NAMESPACE — deliberately returned, and gated off \
             by both spec readers",
        );
    }

    /// The evidence [`impl_parent_of_op`]'s doc rests on, re-measured rather than
    /// re-argued: the qualified-name split and the symbol table's scope link agree for
    /// every OPERATION — and disagree for the dot-less kernel-vocab names, where the
    /// split correctly finds no parent and the scope link offers the top-level scope.
    ///
    /// CONTROL, MEASURED — point `impl_parent_of_op` at `declaring_scope_symbol` and
    /// the second half fails (`` `Rule` has no parent to strip; declaring_scope_symbol
    /// answers Some("<global>") ``). It is the ONLY thing that fails: the whole
    /// workspace ran 4084 tests under that edit, 4083 of them green. That is the point
    /// of writing it — the reason `impl_parent_of_op` keeps the split is a domain
    /// argument no other test can hear, so without this the next reader would make the
    /// swap, see green, and land it.
    ///
    /// The first half (operations agree) is what makes the split legitimate at all,
    /// and passes either way by design.
    #[test]
    fn the_split_and_the_scope_link_agree_on_operations_only() {
        let kb = load_stdlib(None);
        // By SYMBOL, read through `qualified_name_of` — the same string
        // `impl_parent_of_op` splits. Walking `by_qualified_name`'s KEYS instead would
        // measure the wrong thing: one symbol can be registered under several (`BigInt`
        // and `anthill.prelude.BigInt` are one `Symbol`), and only the canonical name
        // is the one that gets split.
        let mut seen: std::collections::HashSet<Symbol> = Default::default();
        let mut names: Vec<(String, Symbol)> = Vec::new();
        for &s in kb.symbols.by_qualified_name.values() {
            if seen.insert(s) {
                names.push((kb.qualified_name_of(s).to_string(), s));
            }
        }

        let mut ops = 0usize;
        let mut disagreeing_ops: Vec<String> = Vec::new();
        // Dot-less names live directly in the `<global>` pseudo-scope: the split sees no
        // parent at all, the scope link sees that scope.
        let mut dotless_global: Vec<String> = Vec::new();
        for (qn, sym) in &names {
            let split = qn
                .rsplit_once('.')
                .and_then(|(p, _)| kb.try_resolve_symbol(p));
            let scope = kb.declaring_scope_symbol(*sym);
            if kb.has_kind(*sym, SymbolKind::Operation) {
                ops += 1;
                if split != scope {
                    disagreeing_ops.push(format!(
                        "{qn}: split={:?} scope={:?}",
                        split.map(|s| kb.qualified_name_of(s).to_string()),
                        scope.map(|s| kb.qualified_name_of(s).to_string()),
                    ));
                }
            }
            if !qn.contains('.') && split.is_none() && scope.is_some() {
                dotless_global.push(qn.clone());
            }
        }

        assert!(
            ops > 300,
            "the stdlib fixture must actually carry operations; got {ops}"
        );
        assert_eq!(
            disagreeing_ops,
            Vec::<String>::new(),
            "for an OPERATION the two answers are the same — the subject is a direct \
             child of the scope it wants, so the split has nothing to decide",
        );
        assert!(
            dotless_global.contains(&"Fact".to_string()),
            "the kernel vocabulary must still hold dot-less names — they are why \
             `impl_parent_of_op` cannot become `declaring_scope_symbol`; got \
             {dotless_global:?}",
        );
        for qn in &dotless_global {
            let s = sym(&kb, qn);
            assert_eq!(
                impl_parent_of_op(&kb, s),
                None,
                "`{qn}` has no parent to strip; `declaring_scope_symbol` answers \
                 {:?} instead, which a carrier-sort caller would take at face value",
                kb.declaring_scope_symbol(s)
                    .map(|p| kb.qualified_name_of(p).to_string()),
            );
        }
    }
}

/// WI-956 item 4 — `kind_of` vs `has_kind` at the gates that ask "is this a SORT".
///
/// The ticket asked whether the two are the same question. They are not, and the
/// difference is REACHABLE from source, not just in principle: `kind_of` reports the
/// FIRST-declared of a symbol's categories, so a sort whose ENTITY role registered
/// first does not look like a sort to it. The fixture below is the smallest program
/// that builds one WITH type parameters and an operation, which is what turns the
/// asymmetry from inert into a wrong answer.
///
/// Everything here fails on the pre-WI-956 code, and the failures were MEASURED by
/// restoring each `kind_of`, not predicted — see each test.
#[cfg(test)]
mod wi956_kind_gate_tests {
    use super::super::{
        call_bracket_scopes, impl_parent_of_op, impl_parent_sort_of_op, lookup_operation_info_full,
        sort_type_params_as_pairs,
    };
    use crate::intern::SymbolKind;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::{KnowledgeBase, Symbol};

    /// `Rec` is a sort whose symbol was registered under ANOTHER KIND FIRST, so
    /// `kind_of` reports something that is not `Sort` while `has_kind(Sort)` holds.
    /// That asymmetry is the whole subject of this module — the gates below must read
    /// membership, not the display head.
    ///
    /// THE FIXTURE WAS REPLACED WHEN 059 R1 LANDED (WI-997), exactly as the original
    /// note here anticipated. It used to write `entity Rec(n)` beside `sort Rec … end`,
    /// which is now refused as two declarations of one type. The shape that survives is
    /// 059 R2's SECONDARY ENTRY — `namespace Rec` at the address of `sort Rec` — and it
    /// poses the identical question: the namespace declaration lands first, so the
    /// symbol carries `Namespace` at its head and gains `Sort` from the reuse arm
    /// (WI-979). It is also the better fixture, being the pair the language blesses
    /// rather than one it was about to refuse.
    ///
    /// `peek` reads `Rec`'s own type parameter `T` from inside the secondary entry —
    /// 059 R2's measured symmetry, and what makes the type-param row below live.
    ///
    /// IT CARRIES A BODY BECAUSE 059 R3 REQUIRES ONE (WI-1000): an operation
    /// INTRODUCED by a secondary entry adds a complete new member, and a body-less
    /// declaration there would reserve an implementation slot on a type the entry is
    /// extending. `= x` changes nothing this module measures — the question is
    /// whether `peek` can SEE `T`, and its signature is untouched. `Ord.look` beside
    /// it stays body-less deliberately: it sits in a MAIN entry, where a body-less
    /// declaration remains legal, so the pair is also the control for that.
    ///
    /// `Ord` is the control: the same sort with nothing declared ahead of it, so its
    /// head IS `Sort`. Nothing else about it differs.
    const SRC: &str = r#"
namespace test.wi956
  namespace Rec
    operation peek(x: T) -> T = x
  end
  sort Rec
    sort T = ?
    entity Rec(n: Int64)
  end

  sort Ord
    sort U = ?
    operation look(x: U) -> U
  end
  entity Ord2(n: Int64)

  operation loose(n: Int64) -> Int64 = 0
end
"#;

    fn sym(kb: &KnowledgeBase, qn: &str) -> Symbol {
        kb.try_resolve_symbol(qn)
            .unwrap_or_else(|| panic!("resolve {qn}"))
    }

    /// The keyword `s` was first written with, by its NAME — the reading the five gates
    /// used to take, which this module measures against `has_kind`. Since WI-974 it can
    /// be spelled only so: `kind_of` is a display label, not comparable with a kind.
    fn written_keyword(kb: &KnowledgeBase, s: Symbol) -> Option<&'static str> {
        kb.kind_of(s).map(crate::intern::KindLabel::reflect_name)
    }

    /// The premise the rest of the module rests on: this fixture really does build a
    /// sort that `kind_of` calls something else, and it really is parametric. If the
    /// loader ever refuses the re-declaration, THIS is the test that says so — the
    /// others would then be passing over a fixture that no longer poses the question.
    #[test]
    fn a_sort_can_be_registered_under_another_kind_first() {
        let kb = load_stdlib(Some(SRC));
        let rec = sym(&kb, "test.wi956.Rec");
        assert_eq!(
            kb.symbols.get(rec).kinds(),
            crate::intern::KindSet::of_all(&[
                SymbolKind::Namespace,
                SymbolKind::Sort,
                SymbolKind::Entity
            ]),
            "the secondary entry registers Namespace first; `sort Rec` adds Sort \
             through the reuse arm, and its eponymous constructor adds Entity",
        );
        assert!(
            kb.has_kind(rec, SymbolKind::Sort),
            "`Rec` PLAYS the sort role"
        );
        assert_eq!(
            written_keyword(&kb, rec),
            Some("Namespace"),
            "…and the keyword written first is another — the whole asymmetry, in one assert",
        );
        assert_eq!(
            kb.type_params_of_sort(rec),
            vec!["T".to_string()],
            "and it is PARAMETRIC, which is what makes the misread cost something",
        );
        // The control sort, same shape, opposite declaration order.
        let ord = sym(&kb, "test.wi956.Ord");
        assert_eq!(written_keyword(&kb, ord), Some("Sort"));
        assert_eq!(kb.type_params_of_sort(ord), vec!["U".to_string()]);
    }

    /// The live consequence, and the reason item 4 is a FIX rather than a hardening:
    /// an operation of `Rec` could not see `Rec`'s own type parameter, so a written
    /// `peek[T = …]` had no `T` to bind.
    ///
    /// CONTROL, MEASURED by putting `kind_of(parent) == Some(Sort)` back into
    /// `call_bracket_scopes`: `peek` reports `[]` and this test fails; `look` reports
    /// `["U"]` either way. Nothing else in the workspace fails, which is exactly why
    /// the divergence survived two tickets that both looked at it.
    #[test]
    fn an_operation_sees_its_sorts_type_params_whichever_way_the_sort_was_declared() {
        let mut kb = load_stdlib(Some(SRC));
        let scopes = |kb: &mut KnowledgeBase, op_qn: &str| -> Vec<String> {
            let op = sym(kb, op_qn);
            let info = lookup_operation_info_full(kb, op)
                .unwrap_or_else(|| panic!("{op_qn} has no OperationInfo"));
            call_bracket_scopes(kb, &info, op)
                .iter()
                .map(|(s, _)| kb.local_name_of(*s).to_string())
                .collect()
        };
        assert_eq!(
            scopes(&mut kb, "test.wi956.Rec.peek"),
            vec!["T".to_string()],
            "`peek` is declared in `Rec`, which declares `T` — the bracket scopes must \
             carry it. Under `kind_of` this was empty.",
        );
        assert_eq!(
            scopes(&mut kb, "test.wi956.Ord.look"),
            vec!["U".to_string()],
            "the control: identical sort, declared sort-first. It passed before too — \
             which is the point, the answer must not depend on declaration order.",
        );
    }

    /// One gate, five readers. Each of the five sites that used to spell
    /// `impl_parent_of_op(..)` + a kind test now calls [`impl_parent_sort_of_op`], so
    /// this pins the gate itself rather than re-driving each caller: it answers the
    /// parent for a member op of EITHER declaration order, and `None` for a free op.
    ///
    /// CONTROL, MEASURED — restore `kind_of` inside `impl_parent_sort_of_op` and the
    /// `Rec.peek` row fails (`None`, where `impl_parent_of_op` alone answers `Rec`).
    /// The free-op row passes either way by design; it is here because it is the
    /// reason the gate exists at all, and a "fix" that dropped the gate entirely would
    /// let a NAMESPACE through and only this row would notice.
    #[test]
    fn the_parent_sort_gate_admits_a_sort_and_refuses_a_namespace() {
        let kb = load_stdlib(Some(SRC));
        let row = |op_qn: &str| -> (Option<String>, Option<String>) {
            let op = sym(&kb, op_qn);
            let name = |s: Option<Symbol>| s.map(|s| kb.qualified_name_of(s).to_string());
            (
                name(impl_parent_of_op(&kb, op)),
                name(impl_parent_sort_of_op(&kb, op)),
            )
        };
        assert_eq!(
            row("test.wi956.Rec.peek"),
            (Some("test.wi956.Rec".into()), Some("test.wi956.Rec".into())),
            "`Rec` IS the declaring sort; the gate must not lose it over registration \
             order",
        );
        assert_eq!(
            row("test.wi956.Ord.look"),
            (Some("test.wi956.Ord".into()), Some("test.wi956.Ord".into())),
        );
        // A FREE operation: the split answers its NAMESPACE, and the gate must drop it.
        let free = sym(&kb, "test.wi956.loose");
        assert!(
            kb.has_kind(
                impl_parent_of_op(&kb, free).expect("a namespace parent"),
                SymbolKind::Namespace
            ),
            "the fixture for this row must really be a free op",
        );
        assert_eq!(
            impl_parent_sort_of_op(&kb, free),
            None,
            "a namespace declares no type params and owns no requirement slots — \
             letting it through is what the gate exists to stop",
        );
    }

    /// The measurement `impl_parent_sort_of_op`'s doc rests on, re-run rather than
    /// re-argued: on the LIBRARIES the two spellings agree, so the fix is inert there
    /// and the fixture above is what makes it observable.
    ///
    /// This one passes either way by design. It is here so that a future library
    /// change which DOES introduce a kind-hidden parametric sort trips a test that
    /// names the reason, instead of surfacing as a missing type param somewhere else.
    #[test]
    fn on_the_libraries_the_two_spellings_still_agree() {
        let mut kb = load_stdlib(None);
        let mut seen: std::collections::HashSet<Symbol> = Default::default();
        let mut syms: Vec<Symbol> = Vec::new();
        for &s in kb.symbols.by_qualified_name.values() {
            if seen.insert(s) {
                syms.push(s);
            }
        }
        let hidden: Vec<Symbol> = syms
            .iter()
            .copied()
            .filter(|&s| {
                kb.has_kind(s, SymbolKind::Sort) && written_keyword(&kb, s) != Some("Sort")
            })
            .collect();
        assert!(
            hidden.len() > 40,
            "kind-hidden sorts must exist for this to measure anything (the top-level \
             `entity X(…)` sugar makes them); got {}",
            hidden.len(),
        );
        let mut carrying: Vec<String> = Vec::new();
        for &h in &hidden {
            if !kb.type_params_of_sort(h).is_empty()
                || !kb.named_requirement_slots(h).is_empty()
                || !sort_type_params_as_pairs(&mut kb, h).is_empty()
            {
                carrying.push(kb.qualified_name_of(h).to_string());
            }
        }
        assert_eq!(
            carrying,
            Vec::<String>::new(),
            "no LIBRARY sort is both kind-hidden and parametric — the sugar that hides \
             a sort desugars to a body of exactly one entity. That is why the fix needed \
             a hand-written re-declaration to drive, and why it was inert for two tickets.",
        );
        let ops: Vec<Symbol> = syms
            .iter()
            .copied()
            .filter(|&s| kb.has_kind(s, SymbolKind::Operation))
            .collect();
        assert!(
            ops.len() > 300,
            "the library fixture must carry operations; got {}",
            ops.len()
        );
        for &op in &ops {
            // A composite's derived `eq` member is the one library operation of a
            // kind-hidden sort (a top-level `entity X(…)` is its own sort): there the
            // fixed gate answers the sort, which is what the member is typed in, and the
            // written-keyword spelling answers nothing.
            if kb.is_derived_member(op) {
                assert_eq!(
                    impl_parent_sort_of_op(&kb, op),
                    impl_parent_of_op(&kb, op),
                    "`{}`: a derived member is its sort's",
                    kb.qualified_name_of(op),
                );
                continue;
            }
            assert_eq!(
                impl_parent_of_op(&kb, op).filter(|p| written_keyword(&kb, *p) == Some("Sort")),
                impl_parent_sort_of_op(&kb, op),
                "`{}`: the two gates disagree on a LIBRARY operation",
                kb.qualified_name_of(op),
            );
        }
    }
}

/// WI-956 — AN ALIAS IS FOUND BY ITS OWN SYMBOL, NEVER BY ITS LOCAL NAME.
///
/// [`resolve_sort_alias`] had a second pass keyed on the source's LOCAL name, run
/// whenever the exact one missed. A local name means nothing outside the scope that
/// declares it, so that pass answered with whichever same-named alias happened to come
/// first — an unrelated declaration's variable. WI-943 measured it doing exactly that
/// to a bracket parameter and fixed the caller; WI-956 deleted the pass.
///
/// MEASURED before deleting: with it forced to `None`, the FULL WORKSPACE ran 4091
/// tests, 0 failures. Nothing depended on the guess — which also means nothing but this
/// module notices if it comes back, and that is why this module exists.
#[cfg(test)]
mod wi956_alias_identity_tests {
    use super::super::{resolve_sort_alias, type_param_global_var};
    use crate::kb::term::{Term, Var};
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;

    /// Three declarations sharing ONE local name, `Wi956T`, in three different scopes:
    /// a type parameter, an alias to a concrete sort, and an ENTITY that is not an
    /// alias at all. The name is fixture-unique so nothing from the stdlib (which
    /// declares 37 sources short-named `T`) can answer in their place.
    ///
    /// The PARAMETER is declared FIRST on purpose. A restored by-name pass takes the
    /// first match in `rules_by_functor` order, so this order makes the borrowed answer
    /// a `Var` — which is what lets the second test below feel the difference at all.
    /// Written the other way round, the borrowed target is a `sort_ref`, `as_global`
    /// rejects it, and `type_param_global_var` answers `None` for the right result by
    /// the wrong route. (Measured: the first draft was written that way, and its
    /// control claim was false.)
    const SRC: &str = r#"
namespace test.wi956.alias
  import anthill.prelude.Int64
  sort Wi956Param
    sort Wi956T = ?
  end
  sort Wi956Fixed
    sort Wi956T = Int64
  end
  sort Wi956Other
    entity Wi956T(n: Int64)
  end
end
"#;

    fn is_var(kb: &KnowledgeBase, t: crate::kb::term::TermId) -> bool {
        matches!(kb.get_term(t), Term::Var(Var::Global(_)))
    }

    /// CONTROL, MEASURED by restoring the by-name pass (`.or_else(|| scan by local
    /// name)`) on `resolve_sort_alias`: the third row fails — `Wi956Other.Wi956T` is
    /// answered with `Wi956Fixed`'s `Int64` target, an alias belonging to a different
    /// declaration in a different scope. The first two rows pass either way by design;
    /// they are what says the deletion did not simply break the reader.
    #[test]
    fn an_alias_is_found_only_by_its_own_symbol() {
        let kb = load_stdlib(Some(SRC));
        let sym = |qn: &str| {
            kb.try_resolve_symbol(qn)
                .unwrap_or_else(|| panic!("resolve {qn}"))
        };

        let fixed = resolve_sort_alias(&kb, sym("test.wi956.alias.Wi956Fixed.Wi956T"))
            .expect("`sort Wi956T = Int64` asserts an alias");
        assert!(
            !is_var(&kb, fixed),
            "an alias to a concrete sort targets a sort_ref"
        );

        let param = resolve_sort_alias(&kb, sym("test.wi956.alias.Wi956Param.Wi956T"))
            .expect("`sort Wi956T = ?` asserts an alias");
        assert!(is_var(&kb, param), "a type param targets its backing Var");
        assert_ne!(
            fixed, param,
            "two declarations, two answers — not one name, one answer"
        );

        // THE POINT. Same local name, no alias of its own: the only truthful answer is
        // `None`. The deleted pass answered `fixed` here.
        assert_eq!(
            resolve_sort_alias(&kb, sym("test.wi956.alias.Wi956Other.Wi956T")),
            None,
            "`Wi956Other.Wi956T` is an entity, not an alias — sharing a LOCAL name with \
             one declared in another scope must not lend it that scope's target",
        );
    }

    /// The same removal seen through [`type_param_global_var`], whose LAST rung the
    /// deleted pass was — the rung WI-943 measured answering `cmp[T]` and `cmp2[T]`
    /// with one shared `anthill.kernel.T` var. Its two surviving rungs are both
    /// identities, so a symbol that is neither an alias nor a bracket parameter now
    /// resolves to nothing instead of to someone else's variable.
    ///
    /// CONTROL, MEASURED with the same edit as above: this fails, answering
    /// `Wi956Param`'s var for a symbol that is not a type parameter at all. The
    /// first row passes either way; it is here so a regression that merely EMPTIES
    /// the reader cannot be mistaken for the fix.
    #[test]
    fn a_type_param_reader_answers_nothing_rather_than_someone_elses_var() {
        let kb = load_stdlib(Some(SRC));
        let sym = |qn: &str| {
            kb.try_resolve_symbol(qn)
                .unwrap_or_else(|| panic!("resolve {qn}"))
        };
        assert!(
            type_param_global_var(&kb, sym("test.wi956.alias.Wi956Param.Wi956T")).is_some(),
            "a declared type param still resolves to its own var",
        );
        assert_eq!(
            type_param_global_var(&kb, sym("test.wi956.alias.Wi956Other.Wi956T")),
            None,
            "an entity that merely SHARES a type param's local name has no canonical \
             var, and must not borrow one",
        );
    }
}

/// WI-1083 — THE ∀ ITSELF, driven where it is minted. The integration rows
/// (`wi1083_polytype_test`) drive the CAPABILITY: a type-parameterized operation passed as a
/// function value and run. They cannot see the ∀, because `check_bare_ref` eliminates it at
/// the reference and each of their programs has one reference per operation — so a build that
/// skipped the wrapper entirely and freshened nothing would still pass every one of them.
/// These rows are what makes the form load-bearing rather than decorative: the binder list is
/// asserted to BE the signature-bound set, and two instantiations of one operation are
/// asserted to share no variable.
#[cfg(test)]
mod wi1083_poly_type_tests {
    use super::super::{
        extract_type, instantiate_poly_type, operation_as_function_value, type_head, TypeExtractor,
        TypeHead,
    };
    use crate::eval::value::Value;
    use crate::kb::node_occurrence::{empty_span, Expr, NodeOccurrence};
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;
    use std::rc::Rc;

    const SRC: &str = "namespace test.wi1083.unit\n\
        \x20 import anthill.prelude.{Int64, List}\n\
        \x20 operation idp[A](x: A) -> A = x\n\
        \x20 operation mono(x: Int64) -> Int64 = x\n\
        end\n";

    fn eta(kb: &mut KnowledgeBase, qn: &str) -> Value {
        let sym = kb
            .try_resolve_symbol(qn)
            .unwrap_or_else(|| panic!("no symbol {qn}"));
        let occ: Rc<NodeOccurrence> = NodeOccurrence::new_expr(Expr::Ref(sym), empty_span(), None);
        operation_as_function_value(kb, sym, &occ)
            .unwrap_or_else(|| panic!("{qn} must be an eta candidate"))
    }

    /// A type-parameterized operation's function-value type is a ∀; a MONOMORPHIC one's is the
    /// bare arrow it always was. Both halves together, because either alone is satisfied by a
    /// build that wraps everything or nothing — and wrapping everything would put a form every
    /// reader must see through on the path of every eta lift in the corpus.
    ///
    /// The binder is asserted by IDENTITY (`id`), never by name: WI-1079's rule is that two
    /// variables minted for one parameter name are different types that render alike, so a
    /// name comparison here could be satisfied by an unrelated `?A`.
    #[test]
    fn a_type_parameterized_operation_lifts_to_a_forall_and_a_monomorphic_one_does_not() {
        let mut kb = load_stdlib(Some(SRC));
        let poly = eta(&mut kb, "test.wi1083.unit.idp");
        let TypeExtractor::PolyType {
            binders,
            context,
            body,
        } = extract_type(&kb, &poly)
        else {
            panic!("a type-parameterized operation's value type must be a PolyType");
        };
        assert_eq!(binders.len(), 1, "exactly the operation's own `[A]`");
        // WI-20260904-50B2K part (c): an OPERATION's ∀ carries the EMPTY context — its
        // constraints are its written `requires`, whose owner is `SortRequiresInfo`. The
        // context exists for the type with no declaration site; see `generalize_eta_arrow`.
        assert!(
            context.is_empty(),
            "an operation's ∀ quantifies but constrains nothing here; got {context:?}"
        );
        let sym = kb.try_resolve_symbol("test.wi1083.unit.idp").expect("idp");
        let declared = crate::kb::op_info::lookup_operation_info(&kb, sym)
            .expect("op info")
            .type_params
            .clone();
        let crate::kb::term::Var::Global(want) = declared[0].1 else {
            panic!("an operation's `[A]` is a Global var");
        };
        match type_head(&kb, &binders[0]) {
            TypeHead::FlexVar(got) => assert_eq!(
                got.raw(),
                want.raw(),
                "the binder IS the variable the signature declares, by identity",
            ),
            _ => panic!("a binder is a variable"),
        }
        assert!(
            matches!(type_head(&kb, &body), TypeHead::Arrow),
            "and it quantifies an ARROW",
        );

        let mono = eta(&mut kb, "test.wi1083.unit.mono");
        assert!(
            matches!(type_head(&kb, &mono), TypeHead::Arrow),
            "a signature that binds nothing keeps the bare arrow — `PolyType([], …)` and the \
             arrow are the same type, and minting the wrapper anyway would cost every \
             monomorphic lift a form to see through",
        );
    }

    /// TWO INSTANTIATIONS SHARE NO VARIABLE — the property the deleted gate said an arrow could
    /// not have ("unfreshened type-param vars that alias across multiple eta-lifts of the same
    /// op"). Asserted on the parameter's variable IDENTITY, and against the DECLARED variable
    /// as a third value, so neither instantiation can pass by accidentally being the original.
    #[test]
    fn two_instantiations_of_one_operation_share_no_variable() {
        let mut kb = load_stdlib(Some(SRC));
        let poly = eta(&mut kb, "test.wi1083.unit.idp");
        let a = instantiate_poly_type(&mut kb, &poly).expect("a ∀ instantiates");
        let b = instantiate_poly_type(&mut kb, &poly).expect("a ∀ instantiates");
        let param_var = |kb: &KnowledgeBase, t: &Value| -> u32 {
            let TypeExtractor::Arrow { param, .. } = extract_type(kb, t) else {
                panic!("an instantiated ∀ over an arrow is an arrow");
            };
            match type_head(kb, &param) {
                TypeHead::FlexVar(v) => v.raw(),
                _ => panic!("the parameter is the instantiated variable"),
            }
        };
        let result_var = |kb: &KnowledgeBase, t: &Value| -> u32 {
            let TypeExtractor::Arrow { result, .. } = extract_type(kb, t) else {
                panic!("an instantiated ∀ over an arrow is an arrow");
            };
            match type_head(kb, &result) {
                TypeHead::FlexVar(v) => v.raw(),
                _ => panic!("the result is the instantiated variable"),
            }
        };
        let (ia, ib) = (param_var(&kb, &a.ty), param_var(&kb, &b.ty));
        assert_ne!(ia, ib, "each instantiation mints its own variable");
        // AND THE TIE SURVIVES: `idp`'s parameter and result are ONE variable, so an
        // instantiation that minted a fresh variable per OCCURRENCE instead of per BINDER
        // would break the very thing the signature says — that the result is the argument's
        // type. Asserted inside each instantiation, so it cannot be satisfied by the two
        // instantiations happening to agree.
        assert_eq!(
            ia,
            result_var(&kb, &a.ty),
            "one binder, one fresh variable — `∀A. (x: A) -> A` instantiates to `(x: ?A1) -> \
             ?A1`, not to two unrelated variables",
        );
        assert_eq!(ib, result_var(&kb, &b.ty));
        let TypeExtractor::PolyType { binders, .. } = extract_type(&kb, &poly) else {
            unreachable!("asserted a PolyType above");
        };
        let declared = match type_head(&kb, &binders[0]) {
            TypeHead::FlexVar(v) => v.raw(),
            _ => panic!("a binder is a variable"),
        };
        assert_ne!(ia, declared, "and neither of them is the declared one");
        assert_ne!(ib, declared);
    }

    /// NO BINDER SURVIVES INTO AN INSTANTIATION — asserted over the WHOLE type rather than
    /// at one position, on a MULTI-PARAMETER, HIGHER-ORDER operation, because that is the
    /// shape the sibling rows above cannot see.
    ///
    /// `idp` has ONE parameter, so its eta arrow's `param` is a bare `Term` and every
    /// rewriter reaches it. A parameter LIST is a `named_tuple`, and it rides the
    /// `Value::Node` carrier as soon as one field's type does — which a callback declaring
    /// `@ {EffP, -Modify[x]}` always does, because a `denoted`-bearing label cannot
    /// hash-cons. The first cut instantiated through `walk_type_deep_value`, whose
    /// `NamedTuple` arm answers "unchanged", so every binder in a PARAMETER position was
    /// left SHARED between references while the result position was correctly freshened —
    /// and both rows above stayed green throughout.
    ///
    /// ON THE STDLIB'S OWN `Iterable.map`, not a fixture: a hand-written
    /// `hof[A, B](x: A, f: (v: A) -> B)` does NOT reproduce it (its declared arrow field
    /// hash-conses, so the tuple stays Term-carried and the old walk reaches it), and a row
    /// built on one passed under the back-out. The corpus operation is the shape that
    /// actually leaks.
    ///
    /// CONTROL: with the walk put back to `walk_type_deep_value` this fails with
    /// `leaked [452, 453] of [452, 453, 51, 52, 53]` — `Dst` and `EffP`, the operation's own
    /// two binders, surviving into what is supposed to be a fresh instance. It asserts an
    /// ABSENCE, so it is paired with the positive assertion that the instantiation carries
    /// variables at all — an empty collect would otherwise satisfy it vacuously.
    #[test]
    fn no_declared_binder_survives_into_an_instantiation() {
        let mut kb = load_stdlib(Some(SRC));
        let poly = eta(&mut kb, "anthill.prelude.Iterable.map");
        let TypeExtractor::PolyType { binders, .. } = extract_type(&kb, &poly) else {
            panic!("a multi-parameter type-parameterized operation lifts to a PolyType");
        };
        let binder_ids: Vec<u32> = binders
            .iter()
            .map(|b| match type_head(&kb, b) {
                TypeHead::FlexVar(v) => v.raw(),
                _ => panic!("a binder is a variable"),
            })
            .collect();
        assert!(
            binder_ids.len() >= 2,
            "`map[Dst, EffP]` binds at least its own two: {binder_ids:?}",
        );
        let inst = instantiate_poly_type(&mut kb, &poly).expect("a ∀ instantiates");
        let mut seen_in_inst: Vec<crate::kb::term::VarId> = Vec::new();
        let mut seen = std::collections::HashSet::new();
        crate::kb::node_occurrence::collect_value_type(&kb, &inst.ty, &mut seen_in_inst, &mut seen);
        assert!(
            !seen_in_inst.is_empty(),
            "the instantiation carries variables — without this the absence below is vacuous",
        );
        let leaked: Vec<u32> = seen_in_inst
            .iter()
            .map(|v| v.raw())
            .filter(|v| binder_ids.contains(v))
            .collect();
        assert!(
            leaked.is_empty(),
            "every binder must be freshened, including the ones inside the parameter LIST \
             (a `named_tuple` on the Node carrier); leaked {leaked:?} of {binder_ids:?}",
        );
    }
}

/// WI-1084 — UNIFICATION ACROSS THE TWO SPELLINGS OF ONE TYPE, driven at the relation
/// itself. `docs/kernel-language.md` §4.4 says `Function[A, B, E]` and `arrow` ARE the same
/// type; `unify_types` had an arm for `(arrow, arrow)` only, so the mixed pair fell to the
/// `_ =>` subtype fallback — which decomposes but cannot BIND — and answered `false` with
/// ZERO bindings whether the pair agreed or not.
///
/// THE ARROW ROWS ARE THE CONTROL and were always correct. They are asserted beside the
/// `Function` rows so "false" cannot pass for a verdict: the whole finding is that one of
/// these four answers was false where the truth is TRUE, which is only visible as a
/// disagreement between two spellings of one question.
///
/// ## THREE LEVELS, each independently load-bearing — DRIVEN, one revert each, whole crate
///
/// | revert | cost |
/// |---|---|
/// | the two `unify_types` dispatch arms | **2** — this row, and `wi1083_polytype_test::a_result_type_disagreement_is_refused` (nothing binds `?A1`, so the result comparison has nothing to see) |
/// | `validate_arrow_param_result`'s σ-resolution of the RESULT | **1** — `…::a_result_type_disagreement_is_refused` (the binding exists but the groundness test reads the component as written) |
/// | `validate_callback_effect_row`'s no-places-to-align widening | **1** — `…::an_effect_row_disagreement_is_refused` |
///
/// So the RESULT-type hole needed the first two TOGETHER and the EFFECT-ROW hole needed the
/// third ALONE — three withholdings stacked over one root, which is why the first fix
/// changed no end-to-end verdict at all and why measuring each level separately was the only
/// way to know that.
///
/// NOTHING THE SUITE OR THE SEVEN CORPUS TIERS REACH MOVES under any of the three. That is
/// weaker than "nothing moves", deliberately — see
/// [`the_arms_make_unify_stricter_than_the_subtype_fallback_it_replaced`], which pins the one
/// judgement that genuinely CHANGES.
#[cfg(test)]
mod wi1084_arrow_function_unify_tests {
    use super::super::{instantiate_poly_type, operation_as_function_value, unify_types};
    use crate::kb::node_occurrence::{empty_span, Expr, NodeOccurrence};
    use crate::kb::subst::Substitution;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;
    use std::rc::Rc;

    const SRC: &str = "namespace test.wi1084\n\
        \x20 import anthill.prelude.{Int64, String, Function}\n\
        \x20 operation idp[A](x: A) -> A = x\n\
        \x20 operation arrowOk(f: (v: Int64) -> Int64) -> Int64 = f(3)\n\
        \x20 operation arrowBad(f: (v: Int64) -> String) -> String = f(3)\n\
        \x20 operation funOk(f: Function[A = Int64, B = Int64, E = {}]) -> Int64 = f(3)\n\
        \x20 operation funBad(f: Function[A = Int64, B = String, E = {}]) -> String = f(3)\n\
        end\n";

    /// `(verdict, bindings)` of unifying a fresh instance of `idp`'s ∀ against `callee`'s
    /// sole declared parameter type.
    fn unify_against_param(kb: &mut KnowledgeBase, callee: &str) -> (bool, usize) {
        let idp = kb.try_resolve_symbol("test.wi1084.idp").expect("idp");
        let occ: Rc<NodeOccurrence> = NodeOccurrence::new_expr(Expr::Ref(idp), empty_span(), None);
        let poly = operation_as_function_value(kb, idp, &occ).expect("idp eta-lifts");
        let inst = instantiate_poly_type(kb, &poly).expect("a ∀ instantiates");
        let sym = kb
            .try_resolve_symbol(callee)
            .unwrap_or_else(|| panic!("{callee}"));
        let param = crate::kb::op_info::lookup_operation_info(kb, sym)
            .expect("op info")
            .params[0]
            .1
            .clone();
        let mut subst = Substitution::new();
        let verdict = unify_types(kb, &mut subst, &inst.ty, &param);
        (verdict, subst.bindings.len())
    }

    /// THE HEADLINE, all four rows in one test so none can pass vacuously. Before this
    /// ticket the two `Function` rows were `(false, 0)` — indistinguishable from each other
    /// and both wrong about the agreeing one.
    #[test]
    fn the_two_spellings_of_one_slot_answer_alike() {
        let mut kb = load_stdlib(Some(SRC));
        assert_eq!(
            unify_against_param(&mut kb, "test.wi1084.arrowOk"),
            (true, 1),
            "CONTROL: the arrow spelling of an AGREEING slot unifies and binds `A := Int64`",
        );
        assert_eq!(
            unify_against_param(&mut kb, "test.wi1084.arrowBad"),
            (false, 1),
            "CONTROL: the arrow spelling of a DISAGREEING slot binds `A := Int64` from the \
             parameter and then refuses on the result",
        );
        assert_eq!(
            unify_against_param(&mut kb, "test.wi1084.funOk"),
            (true, 1),
            "the `Function` spelling of the SAME agreeing slot must answer the same — it \
             answered `(false, 0)` before, which is not a verdict but a fall-through",
        );
        assert_eq!(
            unify_against_param(&mut kb, "test.wi1084.funBad"),
            (false, 1),
            "and the disagreeing one must refuse HAVING BOUND `A` — the binding is what lets \
             the checks downstream see that the result contradicts the parameter",
        );
    }

    /// THE ONE JUDGEMENT THAT CHANGES, pinned because it is a real tightening and not a
    /// side effect. Before these arms `(arrow, parameterized)` was a form MISMATCH and took
    /// `unify_types`' `_ =>` fallback — which is [`types_compatible`], the SUBTYPE relation.
    /// So for this pair unify was literally equal to subtyping, and effects were compared
    /// COVARIANTLY: a pure arrow "unified" with a slot declaring `E = {Error}`.
    ///
    /// With an arm, unification means what it means everywhere else — EQUALITY, the same
    /// reading the `(arrow, arrow)` arm has always had (`unify_effect_rows`, not
    /// `subtype_effect_rows`). Subtyping is unchanged and still says yes, which is also
    /// right: a pure function IS usable where an effectful one is expected.
    ///
    /// WHY IT IS WORTH A ROW: three callers act on the verdict rather than discarding it —
    /// `constrain_vid` (which marks the substitution CONTRADICTORY on a false),
    /// `hint_instantiation_into` (which drops the pin) and `unify_parameterized_view`
    /// (which fails a whole binding set). The argument path is not among them; it discards
    /// the boolean by design. Nothing in the suite or the corpus reaches the difference —
    /// which is exactly why it needs asserting here rather than left to be discovered.
    #[test]
    fn the_arms_make_unify_stricter_than_the_subtype_fallback_it_replaced() {
        let src = "namespace test.wi1084b\n\
            \x20 import anthill.prelude.{Int64, Function, Error}\n\
            \x20 operation idm(x: Int64) -> Int64 = x\n\
            \x20 operation wider(f: Function[A = Int64, B = Int64, E = {Error}]) -> Int64 \
             effects {Error} = f(3)\n\
            end\n";
        let mut kb = load_stdlib(Some(src));
        let idm = kb.try_resolve_symbol("test.wi1084b.idm").expect("idm");
        let occ: Rc<NodeOccurrence> = NodeOccurrence::new_expr(Expr::Ref(idm), empty_span(), None);
        let arrow = operation_as_function_value(&mut kb, idm, &occ).expect("idm eta-lifts");
        let sym = kb.try_resolve_symbol("test.wi1084b.wider").expect("wider");
        let param = crate::kb::op_info::lookup_operation_info(&kb, sym)
            .expect("op info")
            .params[0]
            .1
            .clone();
        let mut s1 = Substitution::new();
        assert!(
            !unify_types(&mut kb, &mut s1, &arrow, &param),
            "UNIFY is equality: a pure arrow is not the same type as an `E = {{Error}}` slot. \
             This answered TRUE before the arms, because the pair fell through to the subtype \
             relation",
        );
        let mut s2 = Substitution::new();
        assert!(
            super::super::types_compatible(&mut kb, &mut s2, &arrow, &param),
            "SUBTYPING is unchanged and still accepts it — a pure function is usable where an \
             effectful one is expected. Asserted beside the row above so the two relations \
             are seen to DISAGREE on purpose rather than one of them being broken",
        );
    }
}

/// WI-864 — [`ProvidesIndex::carrier_edges`] is a MEMO OF [`provides_out_edges`], and a
/// memo is only sound while it answers what the function answers. These tests are that
/// equality, driven at the two states the KB is ever in (index live / index dropped) and
/// over EVERY sort the KB names rather than the handful the fixture writes.
///
/// A wrong answer here is not a slow one. `provides_out_edges` is the step relation of
/// [`sort_provides`], which decides subtype admissibility (`sort_provides_admissibly`),
/// the dispatch carrier filter, and requires-coverage — so an edge that falls out of the
/// memo is a PROVISION THAT STOPS EXISTING: a value of a carrier stops conforming to a
/// spec it provides, and a program that should load is refused. An edge that lingers
/// fails the other way, admitting a value nothing licenses. That is WI-954's failure mode
/// on the provides side, which is why the memo lives INSIDE `ProvidesIndex` (one
/// lifecycle, nothing new to remember) and why its agreement with the decode is tested
/// rather than argued.
#[cfg(test)]
mod wi864_provides_edges_tests {
    use super::super::{provides_out_edges, provides_out_edges_decoded, sort_provides};
    use crate::kb::term::Term;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::{KnowledgeBase, Symbol};

    /// A THREE-FLOOR provides tower plus a non-provider sibling. `Bottom` reaches `Top`
    /// only through `Mid`, so the answer is produced by the TRANSITIVE walk — the code
    /// WI-864 rewrote — and not by a single direct edge.
    const SRC: &str = r#"
namespace test.wi864
  import anthill.prelude.{Int64}
  sort Top
    sort T = ?
  end
  sort Mid
    sort T = ?
    provides Top[T = T]
  end
  sort Bottom
    sort T = ?
    provides Mid[T = T]
  end
  sort Unrelated
    sort T = ?
  end
end
"#;

    /// Every sort the KB names — the POPULATION, so the memo/decode comparison is not
    /// scoped to the fixture's four sorts. The stdlib alone contributes the diamond
    /// (`Ordered` → `Eq` + `PartialOrd` → `PartialEq`) this ticket is about.
    fn all_sorts(kb: &KnowledgeBase) -> Vec<Symbol> {
        let Some(sort_info) = kb.try_resolve_symbol("anthill.reflect.SortInfo") else {
            panic!("the stdlib declares SortInfo");
        };
        let mut out = Vec::new();
        for rid in kb.rules_by_functor(sort_info) {
            if !kb.is_fact(rid) {
                continue;
            }
            let head = kb.rule_head_value(rid);
            let Some(name_tid) = crate::kb::op_info::head_field_term(kb, head, "name") else {
                continue;
            };
            match kb.get_term(name_tid) {
                Term::Ref(s) => out.push(*s),
                Term::Fn { functor, .. } => out.push(*functor),
                _ => {}
            }
        }
        out
    }

    fn sym(kb: &KnowledgeBase, qn: &str) -> Symbol {
        kb.try_resolve_symbol(qn)
            .unwrap_or_else(|| panic!("{qn} resolves"))
    }

    /// THE MEMO IS THE FUNCTION, over the whole population. Every `provides_out_edges`
    /// answer comes from `carrier_edges`, filed row by row as the load asserted each
    /// provision (WI-20261010-ANK4X; built once per frozen state before it); and
    /// `provides_out_edges_decoded` decodes the relation as it stands, reading no bucket.
    /// The two lists must agree per carrier, ORDER INCLUDED — the walk takes the first
    /// reaching edge, so a permuted list is a different search.
    ///
    /// CONTROL, AND TWO OF THE THREE I EXPECTED DO NOT FIRE — measured, not predicted
    /// (at WI-864, on the builder the filing replaced):
    ///
    ///  * Building `carrier_edges` from the `unwrap_spec_view` base beside it (the OTHER
    ///    spec decode in the builder, `build_provides_index`) instead of `provides_spec_base_sym`:
    ///    ALL THREE TESTS STILL PASS. The two decodes agree on every provides fact this
    ///    corpus holds, so which one the memo is built from is unobservable today. Using
    ///    the consumer's own decode therefore ships on the rule that a memo should BE its
    ///    function rather than a lookalike — not on a failing case.
    ///  * Filing the edge under the RAW carrier instead of `canonical_sort_sym(carrier)`:
    ///    the whole workspace stays green (4984 tests). Every provides carrier here is a
    ///    resolved sort functor that is already its own canonical form — which is what
    ///    the filing's own `debug_assert` asserts — so the two keys coincide.
    ///    Canonical keying ships because the lookup key IS canonical (the walk
    ///    canonicalizes once and carries it) and because the sibling `by_carrier` bucket
    ///    keys that way for WI-672's reason. MEASURED INERT on this corpus; no test covers
    ///    it.
    ///
    /// The one control that DOES fire is the retraction test below. And none of the three
    /// fails with WI-864 backed out, nor can it: backed out, both arms ARE the decode.
    /// What these guard is the risk the memo introduces, which is the only new risk.
    #[test]
    fn the_memo_answers_what_the_live_decode_answers_for_every_carrier() {
        let kb = load_stdlib(Some(SRC));
        let sorts = all_sorts(&kb);
        assert!(
            sorts.len() > 50,
            "premise: the population is the KB's sorts, not the fixture's ({} found)",
            sorts.len(),
        );

        let via_memo: Vec<_> = sorts
            .iter()
            .map(|&s| provides_out_edges(&kb, kb.canonical_sort_sym(s)))
            .collect();
        let via_decode: Vec<_> = sorts
            .iter()
            .map(|&s| provides_out_edges_decoded(&kb, kb.canonical_sort_sym(s)))
            .collect();

        let mut with_edges = 0usize;
        for (i, s) in sorts.iter().enumerate() {
            if !via_memo[i].is_empty() {
                with_edges += 1;
            }
            assert_eq!(
                via_memo[i].as_slice(),
                via_decode[i].as_slice(),
                "provides out-edges of `{}` disagree between the memo and the live decode",
                kb.qualified_name_of(*s),
            );
        }
        assert!(
            with_edges >= 10,
            "premise: the comparison is not vacuous — only {with_edges} carriers have any \
             out-edge at all, so an all-empty agreement would prove nothing",
        );
    }

    /// THE CONSUMER, DRIVEN TRANSITIVELY. `Bottom provides Mid provides Top` is two hops:
    /// the walk must canonicalize, follow, and answer. `Unrelated` is the negative in the
    /// same run, so a walk that said `true` for everything would fail here rather than
    /// pass silently.
    ///
    /// ONE ARM since WI-20261010-ANK4X. It ran twice, with the memo and with the index
    /// dropped, and the second run was the walk over rows decoded live; no state of the
    /// KB takes that arm any more. That the edges the walk follows are the decode's is
    /// the test above, carrier by carrier.
    #[test]
    fn a_two_hop_chain_resolves_through_the_filed_edges() {
        let kb = load_stdlib(Some(SRC));
        let bottom = sym(&kb, "test.wi864.Bottom");
        let mid = sym(&kb, "test.wi864.Mid");
        let top = sym(&kb, "test.wi864.Top");
        let unrelated = sym(&kb, "test.wi864.Unrelated");

        assert!(sort_provides(&kb, bottom, mid), "Bottom provides Mid directly");
        assert!(
            sort_provides(&kb, bottom, top),
            "Bottom provides Top TRANSITIVELY (Bottom -> Mid -> Top)",
        );
        assert!(
            !sort_provides(&kb, bottom, unrelated),
            "Bottom does not provide Unrelated — the negative that says the walk \
             discriminates",
        );
        assert!(
            !sort_provides(&kb, top, bottom),
            "the relation is directed — Top does not provide Bottom",
        );
    }

    /// THE PRECONDITION IS DRIVABLE, so it is driven rather than merely asserted. A guard
    /// nothing can fire is a guard nobody has measured (and would be dead weight); this one
    /// fires, because `intern` mints a symbol WITHOUT registering its qualified name
    /// (`define_qualified_only` is the registering door), so an interned copy of a name the
    /// stdlib already owns is a genuine non-canonical symbol — precisely the shape WI-617
    /// says the KB grows on its own.
    ///
    /// WITHOUT the guard this call returns an EMPTY edge list — "this carrier provides
    /// nothing" — which is a wrong verdict, not a refusal. MEASURED: with the
    /// `debug_assert_eq!` removed, this test fails on the `should_panic` instead of the
    /// lookup, and the bare call answers `[]` for a carrier that provides `Top`.
    #[test]
    #[should_panic(expected = "is not canonical")]
    fn a_non_canonical_carrier_is_refused_loudly_not_answered_empty() {
        let mut kb = load_stdlib(Some(SRC));
        let mid_canon = kb.canonical_sort_sym(sym(&kb, "test.wi864.Mid"));
        // Premise: canonically, `Mid` HAS an out-edge — so an empty answer below would be
        // wrong rather than merely uninformative.
        assert!(
            !provides_out_edges(&kb, mid_canon).is_empty(),
            "premise: Mid provides Top, so the canonical lookup is non-empty",
        );

        // A second interned copy of the SAME qualified name: `intern` does not register it
        // in `by_qualified_name`, so the registered canonical stays the loader's symbol and
        // this copy is not its own canonical form.
        let twin = kb.intern("test.wi864.Mid");
        assert_ne!(
            twin,
            kb.canonical_sort_sym(twin),
            "premise: the interned twin is genuinely non-canonical — without this the test \
             would assert nothing",
        );
        let _ = provides_out_edges(&kb, twin);
    }

    /// The one `carrier provides spec` FACT, both ends canonical.
    ///
    /// BOTH ENDS, not the carrier alone. Selecting by carrier picks the right fact only
    /// while the carrier has exactly one provision — and later passes DO emit extra ones
    /// (`eq_derive` derives `NonEq`/`PartialEq` provisions for other carriers today).
    /// Unpinned, a test would one day retract an unrelated edge and then fail naming the
    /// wrong cause.
    fn the_provision_fact(kb: &KnowledgeBase, carrier: Symbol, spec: Symbol) -> crate::kb::RuleId {
        let provides_sym = kb.resolve_symbol("anthill.reflect.SortProvidesInfo");
        kb.rules_by_functor(provides_sym)
            .into_iter()
            .find(|rid| {
                if !kb.is_fact(*rid) {
                    return false;
                }
                let Some(named) = kb.fact_head_named_args(*rid) else {
                    return false;
                };
                let Some(c) = super::super::get_named_arg(kb, &named, "sort_ref")
                    .and_then(|t| crate::kb::load::sort_ref_functor(kb, t))
                else {
                    return false;
                };
                let Some(dst) = super::super::get_named_arg(kb, &named, "spec")
                    .and_then(|t| crate::kb::load::provides_spec_base_sym(kb, t))
                else {
                    return false;
                };
                kb.canonical_sort_sym(c) == carrier && kb.canonical_sort_sym(dst) == spec
            })
            .expect("the provision fact")
    }

    /// The filed index against a walk of the relation, bucket by bucket — every bucket,
    /// and not the one a reader in the test happened to ask.
    fn assert_the_index_is_the_relations(kb: &KnowledgeBase, when: &str) {
        let scanned = super::super::ProvidesIndex::from_scan(kb);
        let differences = kb.provides_index.borrow().differences_from(kb, &scanned);
        assert!(
            differences.is_empty(),
            "{when}, the filed index is not the relation's: {differences:?}",
        );
    }

    /// A PROVISION FACT THAT GAINS A BODY IS A ROW NO LONGER (WI-20261010-ANK4X). The
    /// index files a clause when it is stored, on its fact-ness then; the two
    /// generated-goal doors (`prepend_generated_body_goals`, its append peer) are where a
    /// stored clause's fact-ness changes afterwards, and a rule under the relation's
    /// functor is a row to no reader — every decode starts at `is_fact`.
    ///
    /// DRIVEN DIRECTLY: no load gives a provision fact a generated goal (a typed-head
    /// rule under a reflect functor is nobody's program), which is exactly why a filed
    /// row outliving its fact-ness there would be found by nothing.
    ///
    /// CONTROL, MEASURED (2026-10-11): with the unfile taken out of
    /// `KnowledgeBase::clause_became_bodied`, this test fails at the memo's assertion —
    /// alone of the 30 in the provider index's, the requires index's and the layer's
    /// modules.
    #[test]
    fn a_provision_fact_that_gains_a_body_leaves_the_index() {
        let mut kb = load_stdlib(Some(SRC));
        let bottom = kb.canonical_sort_sym(sym(&kb, "test.wi864.Bottom"));
        let mid = kb.canonical_sort_sym(sym(&kb, "test.wi864.Mid"));
        assert!(
            provides_out_edges(&kb, bottom).contains(&mid),
            "premise: Bottom -> Mid is an edge while the clause is a fact",
        );
        assert_the_index_is_the_relations(&kb, "premise: after the load");

        let rid = the_provision_fact(&kb, bottom, mid);
        // Any goal will do: what matters is that the clause has one.
        let goal = kb.term_body_to_nodes(&[kb.rule_head(rid)]);
        kb.prepend_generated_body_goals(rid, goal);
        assert!(!kb.is_fact(rid), "premise: the clause is a rule now");

        assert!(
            !provides_out_edges(&kb, bottom).contains(&mid),
            "through the MEMO filed while the clause was a fact: a rule is not a provision",
        );
        assert!(
            !provides_out_edges_decoded(&kb, bottom).contains(&mid),
            "through the DECODE, which starts at `is_fact` — the answer the memo has to match",
        );
        assert_the_index_is_the_relations(&kb, "after the clause gained a body");
    }

    /// A RETRACTED PROVISION IS NOT IN THE RELATION, AND THE MEMO MUST AGREE — the
    /// provides-side twin of WI-1112's `a_retracted_requires_fact_is_dropped_by_the_index`.
    /// `carrier_edges` carries the `RuleId` for exactly this: the retract takes the edge
    /// out by it (`unfile_provision_fact`, WI-20261010-ANK4X — a liveness filter at the
    /// read until then). `rules_by_functor`, which the decode walks, drops a retracted
    /// clause at query time.
    ///
    /// THIS SIDE FAILS UPWARD: an edge left in OUTLIVES its declaration, and a value keeps
    /// conforming to a spec nothing says it provides.
    ///
    /// CONTROL, MEASURED (2026-10-11): with the `unfile_provision_fact` call taken out of
    /// `KnowledgeBase::retract`, the first assertion on the memo below fails — this test
    /// alone, of the 30 in the provider index's, the requires index's and the layer's
    /// modules — where the decode, asked after it, answers without the row: the
    /// disagreement stated as a test.
    #[test]
    fn a_retracted_provision_is_dropped_by_the_memo_as_it_is_by_the_decode() {
        let mut kb = load_stdlib(Some(SRC));
        let bottom = kb.canonical_sort_sym(sym(&kb, "test.wi864.Bottom"));
        let mid = kb.canonical_sort_sym(sym(&kb, "test.wi864.Mid"));
        assert!(
            provides_out_edges(&kb, bottom).contains(&mid),
            "premise: Bottom -> Mid is an edge before the retraction",
        );

        let rid = the_provision_fact(&kb, bottom, mid);

        // A retractor that says nothing to the index — the retract itself must.
        kb.retract(rid);
        assert!(
            !provides_out_edges(&kb, bottom).contains(&mid),
            "through the MEMO filed BEFORE the retraction: a retracted provision must not \
             be served",
        );
        assert!(
            !sort_provides(&kb, bottom, mid),
            "and the walk over the memo no longer reaches Mid from Bottom",
        );
        assert!(
            !provides_out_edges_decoded(&kb, bottom).contains(&mid),
            "through the DECODE: `rules_by_functor` already filtered it — the answer the \
             memo has to match",
        );
        // THE WHOLE INDEX, not the one bucket read above: the row is out of the spec
        // bucket and the carrier bucket too, which no reader here asked.
        assert_the_index_is_the_relations(&kb, "after the retract");
    }
}

/// WI-20261010-ANK4X — THE AGREEMENT CONTROL, CONTROLLED.
///
/// `ANTHILL_PROVIDES_INDEX_AGREEMENT=1` makes every read of the provider index both ways
/// and panics on a difference, and "the agreement run was clean" is this change's
/// acceptance. A check that could not fail — the walk made equal to the bucket by
/// construction, the comparison dropped in an edit — would leave that acceptance green
/// while checking nothing, so the check itself is driven here: on what the index holds,
/// where it must pass, and on answers that are wrong in the two ways an index can be
/// wrong, where it must not. (That the SWITCH takes — the variable read, the reads
/// counted — is `wi_ank4x_provider_index_takes_rows_test`'s row, which runs in every
/// gate and writes what it observed into the log.)
///
/// CONTROL, MEASURED (2026-10-11): with `assert_bucket_agrees` made to return before it
/// compares, both `should_panic` rows FAIL — neither panics — and the first row still
/// passes, which is the point of having the other two.
#[cfg(test)]
mod wi_ank4x_agreement_control_tests {
    use super::super::{
        assert_bucket_agrees, filed_bucket, provider_index_agreement_reads_by_this_thread, Bucket,
    };
    use crate::kb::test_support::load_stdlib;
    use crate::kb::{KnowledgeBase, Symbol};

    const BUCKETS: [Bucket; 4] =
        [Bucket::SpecBase, Bucket::Carrier, Bucket::CarrierEdges, Bucket::Conditions];

    /// Every key some bucket of the stdlib's index is filed under: the sorts that
    /// provide, are provided, or carry a condition.
    fn sorts(kb: &KnowledgeBase) -> Vec<Symbol> {
        let sort_info = kb.try_resolve_symbol("anthill.reflect.SortInfo").expect("SortInfo");
        kb.rules_by_functor(sort_info)
            .into_iter()
            .filter_map(|rid| {
                let head = kb.rule_head_value(rid);
                let name = crate::kb::op_info::head_field_term(kb, head, "name")?;
                crate::kb::load::sort_ref_functor(kb, name).map(|s| kb.canonical_sort_sym(s))
            })
            .collect()
    }

    /// The check PASSES what the index holds, for every sort and every bucket — and is
    /// counted as made: a population of hundreds of keys, dozens of them with entries.
    #[test]
    fn the_check_passes_every_bucket_as_it_is_filed() {
        let kb = load_stdlib(None);
        let sorts = sorts(&kb);
        let before = provider_index_agreement_reads_by_this_thread();
        let mut with_entries = 0usize;
        for &sort in &sorts {
            for bucket in BUCKETS {
                let filed = filed_bucket(&kb, bucket, sort);
                with_entries += usize::from(!filed.is_empty());
                assert_bucket_agrees(&kb, bucket, sort, &filed);
            }
        }
        assert!(sorts.len() > 100, "premise: the population is the stdlib's sorts");
        assert!(
            with_entries > 100,
            "premise: the comparison is not of empty buckets — {with_entries} have entries",
        );
        assert_eq!(
            provider_index_agreement_reads_by_this_thread() - before,
            sorts.len() * BUCKETS.len(),
            "every check is counted, which is how a run says the control ran",
        );
    }

    /// A carrier with at least two provisions, so that an answer one short is not empty.
    fn a_carrier_with_provisions(kb: &KnowledgeBase) -> Symbol {
        sorts(kb)
            .into_iter()
            .find(|&s| filed_bucket(kb, Bucket::Carrier, s).len() >= 2)
            .expect("the stdlib has a carrier with two provisions")
    }

    /// AN ANSWER SHORT OF A LIVE ROW — the read that misses a row asserted earlier, which
    /// is what this change must not do — fails the check.
    #[test]
    #[should_panic(expected = "the provider index and the relation disagree")]
    fn an_answer_short_of_a_row_fails_the_check() {
        let kb = load_stdlib(None);
        let carrier = a_carrier_with_provisions(&kb);
        let mut filed = filed_bucket(&kb, Bucket::Carrier, carrier);
        filed.pop();
        assert_bucket_agrees(&kb, Bucket::Carrier, carrier, &filed);
    }

    /// AN ANSWER UNDER ANOTHER KEY — a row filed where its name no longer is — fails it:
    /// one carrier's rows given as the answer about another.
    #[test]
    #[should_panic(expected = "the provider index and the relation disagree")]
    fn an_answer_filed_under_another_key_fails_the_check() {
        let kb = load_stdlib(None);
        let carrier = a_carrier_with_provisions(&kb);
        let other = sorts(&kb)
            .into_iter()
            .find(|&s| s != carrier && filed_bucket(&kb, Bucket::Carrier, s).is_empty())
            .expect("the stdlib has a sort that provides nothing");
        let filed = filed_bucket(&kb, Bucket::Carrier, carrier);
        assert_bucket_agrees(&kb, Bucket::Carrier, other, &filed);
    }
}

/// WI-1112 — [`build_requires_index`] and the consumer it serves,
/// [`collect_sort_requires`], must answer the SAME chain the `rules_by_functor` scan
/// answered, and must keep answering it when the relation changes after the build.
///
/// A wrong answer here is not a slow one. `SortRequiresInfo` is where a sort's dictionary
/// slots come from, so a fact that falls out of a bucket is a REQUIREMENT THAT STOPS
/// EXISTING: the program loads clean, the slot is never synthesized, and the failure
/// surfaces at eval as an unbound `__req_*`. That is WI-954's measured failure mode, and
/// these tests are its entrances: the index disagreeing with the scan; the index missing a
/// carrier it cannot READ; the index outliving an assert; the index outliving a RETRACT
/// (the one that fails upward — a slot that will not stop existing); and the index and the
/// chain memos outliving a whole ENTRY POINT that writes. The last three were found by
/// review, not by the corpus.
#[cfg(test)]
mod wi1112_requires_index_tests {
    use crate::kb::ClauseLabel;
    use super::super::{build_requires_index, direct_requires};
    use crate::eval::value::Value;
    use crate::kb::node_occurrence::{Expr, NodeOccurrence};
    use crate::kb::term::{Literal, Term};
    use crate::kb::term_view::views_structurally_equal;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::{ClauseKind, KnowledgeBase, Symbol};
    use crate::span::{SourceId, SourceSpan};

    /// `Carrier` requires `Foo`, written in surface syntax so the ordinary loader path
    /// (`load_requires_decl` → `resolve_requires_bindings`) is the producer.
    const SRC: &str = r#"
namespace test.wi1112
  import anthill.prelude.{Int64}
  sort Foo
    sort T = ?
  end
  sort Bar
    sort T = ?
  end
  sort Carrier
    requires Foo[T = Int64]
    entity c(x: Int64)
  end
end
"#;

    /// Every sort the KB names, so the scan/index comparison is over the whole relation
    /// rather than the one sort the fixture wrote.
    fn all_sorts(kb: &KnowledgeBase) -> Vec<Symbol> {
        let Some(sort_info) = kb.try_resolve_symbol("anthill.reflect.SortInfo") else {
            panic!("the stdlib declares SortInfo");
        };
        let mut out = Vec::new();
        for rid in kb.rules_by_functor(sort_info) {
            if !kb.is_fact(rid) {
                continue;
            }
            let head = kb.rule_head_value(rid);
            let Some(name_tid) = crate::kb::op_info::head_field_term(kb, head, "name") else {
                continue;
            };
            match kb.get_term(name_tid) {
                Term::Ref(s) => out.push(*s),
                Term::Fn { functor, .. } => out.push(*functor),
                _ => {}
            }
        }
        out
    }

    /// `sort`'s direct requires as (required sort, spec), for comparing two data sources.
    fn entries(kb: &KnowledgeBase, sort: Symbol) -> Vec<(Symbol, Value)> {
        direct_requires(kb, sort)
            .into_iter()
            .map(|e| (e.required_sort, e.spec))
            .collect()
    }

    /// Clear the chain memos AND leave the index built — the state the load pipeline is
    /// in from `type_check_sorts` onward. `invalidate_requires_chain_cache` drops the
    /// index by design (that is test 3's subject), so the rebuild is explicit here.
    fn fresh_with_index(kb: &mut KnowledgeBase) {
        kb.invalidate_requires_chain_cache();
        build_requires_index(kb);
        assert!(kb.requires_index.is_some(), "the index is built");
    }

    /// Clear the chain memos and leave the index DROPPED — the load-time window, and the
    /// pre-WI-1112 behaviour of every call.
    fn fresh_with_scan(kb: &mut KnowledgeBase) {
        kb.invalidate_requires_chain_cache();
        assert!(
            kb.requires_index.is_none(),
            "invalidating the chain caches drops the index with them"
        );
    }

    /// THE EQUIVALENCE. For every sort in a fully-loaded KB, the indexed lookup and the
    /// live scan return the same requires entries, in the same order.
    ///
    /// NOT VACUOUS: the run asserts that the sorts compared number in the hundreds and
    /// that the entries found number in the dozens, so an index (or a scan) that answered
    /// EMPTY everywhere could not agree its way to a pass — the shape WI-1042 measured,
    /// where a domain restriction made agreement meaningless.
    ///
    /// CONTROL: fails on any keying change that is not the consumer's own — key the
    /// bucket on the raw `sort_ref` symbol instead of `canonical_sort_sym`, or on a last
    /// segment, and the sorts whose two spellings differ drop out.
    #[test]
    fn the_index_answers_exactly_what_the_scan_answers() {
        let mut kb = load_stdlib(Some(SRC));
        let sorts = all_sorts(&kb);
        assert!(
            sorts.len() > 100,
            "the stdlib names hundreds of sorts; got {}",
            sorts.len()
        );

        fresh_with_scan(&mut kb);
        let scanned: Vec<Vec<(Symbol, Value)>> = sorts.iter().map(|s| entries(&kb, *s)).collect();
        fresh_with_index(&mut kb);
        let indexed: Vec<Vec<(Symbol, Value)>> = sorts.iter().map(|s| entries(&kb, *s)).collect();

        let total: usize = scanned.iter().map(|e| e.len()).sum();
        assert!(
            total > 20,
            "the comparison must have entries to compare; got {total}"
        );
        for ((sort, s), i) in sorts.iter().zip(&scanned).zip(&indexed) {
            assert_eq!(
                s.len(),
                i.len(),
                "{}: scan and index must find the same number of requires entries \
                 (scan {:?}, index {:?})",
                kb.qualified_name_of(*sort),
                s.iter()
                    .map(|(r, _)| kb.qualified_name_of(*r))
                    .collect::<Vec<_>>(),
                i.iter()
                    .map(|(r, _)| kb.qualified_name_of(*r))
                    .collect::<Vec<_>>(),
            );
            for ((sr, ss), (ir, is)) in s.iter().zip(i) {
                assert_eq!(
                    sr,
                    ir,
                    "{}: same required sort in the same position",
                    kb.qualified_name_of(*sort)
                );
                assert!(
                    views_structurally_equal(&kb, ss, is),
                    "{}: same spec for {}",
                    kb.qualified_name_of(*sort),
                    kb.qualified_name_of(*sr),
                );
            }
        }
    }

    /// A VALUE-FACT `SortRequiresInfo` — a denoted-bearing spec (WI-662) — must land in a
    /// bucket. It has no `fact_head_named_args`, so a builder written the way
    /// `build_sort_info_index` writes its own (term-only named args) leaves it in NO
    /// bucket, and the requirement silently stops existing once the index is live.
    ///
    /// CONTROL: this is the ONE test that fails if `build_requires_index` reads the head
    /// term-only instead of through `rule_head_value` + `head_field_term`.
    /// `wi662_carrier_agnostic_requires_test` does NOT cover it — it reads the chain right
    /// after `invalidate_requires_chain_cache`, i.e. with the index dropped, so it
    /// measures the scan. The `requires_index.is_some()` assertion below is what makes
    /// this test measure the index instead.
    #[test]
    fn a_denoted_requires_fact_is_bucketed_not_dropped() {
        let mut kb = load_stdlib(Some(SRC));
        let carrier = kb
            .try_resolve_symbol("test.wi1112.Carrier")
            .expect("Carrier");
        let bar = kb.try_resolve_symbol("test.wi1112.Bar").expect("Bar");

        // The head shape `assert_fact_carrier` emits for a spec carrying a `Value::Node`
        // binding — not producible from surface syntax (WI-390 lowers every
        // term-representable spec), so it is built directly, exactly as wi662 does.
        let requires_sym = kb.resolve_symbol("anthill.reflect.SortRequiresInfo");
        let sort_ref_field = kb.intern("sort_ref");
        let spec_field = kb.intern("spec");
        kb.register_entity_fields(requires_sym, vec![sort_ref_field, spec_field]);
        let sortview = kb.resolve_symbol("anthill.reflect.SortView");
        let k = kb.intern("k");
        let sort_ref = Value::term(kb.make_name_term_from_sym(carrier));
        let bar_base = Value::term(kb.make_name_term_from_sym(bar));
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 0);
        let node = NodeOccurrence::new_expr(Expr::Const(Literal::Int(7)), span, None);
        let spec = Value::Entity {
            functor: sortview,
            pos: vec![bar_base].into(),
            named: vec![(k, Value::Node(node))].into(),
        };
        let domain = kb.intern("test.wi1112");
        kb.assert_fact_carrier(
            requires_sym,
            Vec::new(),
            vec![(sort_ref_field, sort_ref), (spec_field, spec)],
            ClauseKind::Requirement,
            domain,
            None,
            ClauseLabel::Runtime,
        );

        fresh_with_index(&mut kb);
        let found = entries(&kb, carrier);
        assert!(
            found.iter().any(|(r, _)| *r == bar),
            "the denoted `Carrier requires Bar[...]` must be reachable THROUGH the index; \
             got {:?}",
            found
                .iter()
                .map(|(r, _)| kb.qualified_name_of(*r))
                .collect::<Vec<_>>(),
        );
        // …and the surface-syntax requirement beside it, so the value fact did not
        // displace the term one in its bucket.
        let foo = kb.try_resolve_symbol("test.wi1112.Foo").expect("Foo");
        assert!(
            found.iter().any(|(r, _)| *r == foo),
            "the ordinary `requires Foo[T = Int64]` is still there"
        );
    }

    /// THE STALE-INDEX GUARD (WI-954's shape). A `SortRequiresInfo` fact asserted AFTER
    /// the index was built is still found, because the one call every producer already
    /// owes — `invalidate_requires_chain_cache` — drops the index with the chain memos.
    ///
    /// CONTROL: back out that one line in `KnowledgeBase::invalidate_requires_chain_cache`
    /// and this fails — the post-load index is live and `Carrier`'s bucket is the one
    /// built before the write, so the new requirement is invisible. The
    /// `requires_index.is_none()` assertion inside `fresh_with_scan` fails FIRST, which is
    /// the point: it names the mechanism rather than the symptom. Both
    /// `wi662_carrier_agnostic_requires_test` tests fail on the same back-out, for the
    /// same reason.
    #[test]
    fn a_requires_asserted_after_the_build_is_still_found() {
        let mut kb = load_stdlib(Some(SRC));
        let carrier = kb
            .try_resolve_symbol("test.wi1112.Carrier")
            .expect("Carrier");
        let bar = kb.try_resolve_symbol("test.wi1112.Bar").expect("Bar");
        assert!(
            kb.requires_index.is_some(),
            "the load leaves the index BUILT — otherwise this test's premise is empty \
             and it would pass on a scan that never had an index to go stale",
        );
        assert!(
            !entries(&kb, carrier).iter().any(|(r, _)| *r == bar),
            "premise: Carrier does not require Bar yet",
        );

        let requires_sym = kb.resolve_symbol("anthill.reflect.SortRequiresInfo");
        let sort_ref_field = kb.intern("sort_ref");
        let spec_field = kb.intern("spec");
        let sort_ref = Value::term(kb.make_name_term_from_sym(carrier));
        let bar_base = Value::term(kb.make_name_term_from_sym(bar));
        let domain = kb.intern("test.wi1112");
        kb.assert_fact_carrier(
            requires_sym,
            Vec::new(),
            vec![(sort_ref_field, sort_ref), (spec_field, bar_base)],
            ClauseKind::Requirement,
            domain,
            None,
            ClauseLabel::Runtime,
        );

        // What every producer of this relation owes, and all it owes.
        fresh_with_scan(&mut kb);
        assert!(
            entries(&kb, carrier).iter().any(|(r, _)| *r == bar),
            "the newly asserted requirement must be found",
        );

        // And the rebuild picks it up, so the index is not merely bypassed forever.
        fresh_with_index(&mut kb);
        assert!(
            entries(&kb, carrier).iter().any(|(r, _)| *r == bar),
            "the rebuilt index contains the fact asserted after the first build",
        );
    }

    /// A RETRACTED FACT IS NOT IN THE RELATION, AND THE BUCKET MUST AGREE. The two arms of
    /// `SymbolKeyedFactIndex::rids_or_scan` are only interchangeable if they answer alike,
    /// and retraction is the one input where they did not: `rules_by_functor` filters
    /// `retracted` at query time (its doc says "all ACTIVE"), while a bucket is frozen at
    /// build time and `is_fact` — the consumer's only per-fact guard — reads
    /// `body_nodes.is_empty()` and says `true` for a retracted slot.
    ///
    /// THIS SIDE FAILS UPWARD, which is what makes it worth a test of its own: everything
    /// else in this module guards against a requirement that stops existing, and this
    /// guards against one that will not stop — a dictionary slot outliving the declaration
    /// it came from. `KnowledgeBase::retract` is a RETRACTOR, and nothing made it owe
    /// `invalidate_requires_chain_cache`; the fix is therefore in `rids_or_scan` itself
    /// rather than in a rule someone must remember.
    ///
    /// CONTROL: drop the `is_rule_alive` filter from `rids_or_scan`'s index arm and the
    /// indexed half of this fails while the scanned half still passes — which is the
    /// disagreement stated as a test. Found by review, not by the corpus: eval's retract
    /// path refuses a `constant` functor and no `FactRef` exists for a load-time fact, so
    /// only a direct `kb.retract` reaches it.
    #[test]
    fn a_retracted_requires_fact_is_dropped_by_the_index_as_it_is_by_the_scan() {
        let mut kb = load_stdlib(Some(SRC));
        let carrier = kb
            .try_resolve_symbol("test.wi1112.Carrier")
            .expect("Carrier");
        let foo = kb.try_resolve_symbol("test.wi1112.Foo").expect("Foo");
        assert!(
            entries(&kb, carrier).iter().any(|(r, _)| *r == foo),
            "premise: Carrier requires Foo before the retraction",
        );

        let requires_sym = kb.resolve_symbol("anthill.reflect.SortRequiresInfo");
        let rid = kb
            .rules_by_functor(requires_sym)
            .into_iter()
            .find(|rid| {
                if !kb.is_fact(*rid) {
                    return false;
                }
                let head = kb.rule_head_value(*rid);
                let Some(sr) = crate::kb::op_info::head_field_term(&kb, head, "sort_ref") else {
                    return false;
                };
                let Some(functor) = crate::kb::term_view::TermView::head(&crate::kb::term_view::TermIdView(sr), &kb).functor_sym() else {
                    return false;
                };
                kb.canonical_sort_sym(functor) == kb.canonical_sort_sym(carrier)
            })
            .expect("the `requires Foo[T = Int64]` fact");

        // A retractor that does NOT invalidate — the case the fix has to survive. NO
        // REBUILD AFTER IT, and that is the whole experiment: `build_requires_index` reads
        // `rules_by_functor`, which filters retracted, so rebuilding here would refresh the
        // bucket and measure nothing. MEASURED — the first cut of this test did call
        // `fresh_with_index` and passed with the fix backed out. What has to be read is the
        // bucket built during the load, with the rid still in it.
        kb.retract(rid);
        assert!(
            kb.requires_index.is_some(),
            "the load's index is still the live one — nothing has rebuilt or dropped it",
        );
        assert!(
            !entries(&kb, carrier).iter().any(|(r, _)| *r == foo),
            "through the INDEX built BEFORE the retraction: a retracted requires fact must \
             not be served",
        );

        // The arm the index has to agree with, at the same KB state.
        kb.requires_index = None;
        assert!(
            !entries(&kb, carrier).iter().any(|(r, _)| *r == foo),
            "through the SCAN: `rules_by_functor` already filtered it",
        );
    }

    /// THE OTHER DOOR. The PARTIAL load path (`LoadOptions { run_typer: false }`, which
    /// replaced the retired single-file `load::load`) asserts
    /// `SortRequiresInfo` twice over (`load_requires_decl`, then
    /// `resolve_requires_bindings`' retract-and-re-assert) and NEVER reaches
    /// `type_check_sorts`, so nothing downstream of it would correct an index it
    /// inherited. Called on a KB that has already been through `load_all`, that index is
    /// live, and every requirement in the file being loaded is filed under a bucket that
    /// was built before the file existed.
    ///
    /// CONTROL, RE-MEASURED AT THIS DOOR (WI-20260901-Q8NH5). THREE writers leave the index
    /// `None` on the partial path — `load_phase_inner`'s opening `kb.requires_index = None`
    /// and the two pre-typer `invalidate_requires_chain_cache()` calls around
    /// `derive_forwarded_provisions` — and they are REDUNDANT with each other, which they
    /// were not while `load::load` ran none of them. So no single back-out names one of
    /// them: back out the reset alone and this passes (the full workspace too); back out
    /// BOTH invalidations and keep the reset and this still passes, only the memo row below
    /// failing; back out all three and this fails at the `is_none` assertion, and then,
    /// with that assertion removed too, at the requirement itself, which is the shape the
    /// user meets. What this row pins is therefore the RESULT — a partial load leaves no
    /// index a later reader can trust — and not any one line. The comment it used to carry
    /// ("this is the DRIVEN half of the rule; the equivalent reset in `load_phase_inner` is
    /// measured unobservable") split a rule across two doors that no longer exist.
    #[test]
    fn a_single_file_load_does_not_read_a_stale_index() {
        use crate::kb::load::{self, NullResolver};

        let mut kb = load_stdlib(Some(SRC));
        assert!(
            kb.requires_index.is_some(),
            "premise: the full load leaves the index BUILT",
        );

        let src = r#"
namespace test.wi1112b
  import anthill.prelude.{Int64}
  sort Spec
    sort T = ?
  end
  sort Client
    requires Spec[T = Int64]
    entity c(x: Int64)
  end
end
"#;
        let parsed = crate::parse::parse(src).expect("parse fixture");
        // WI-20260901-Q68AK — the PARTIAL path, which is what `load::load` used to be.
        // `build_requires_index` runs inside `type_check_sorts`, so `run_typer: false` is
        // the shape with no rebuild point — the one this pair is about.
        load::load_all_with(
            &mut kb,
            &[&parsed],
            &NullResolver,
            load::LoadOptions {
                run_typer: false,
                ..Default::default()
            },
        )
        .expect("partial load");

        assert!(
            kb.requires_index.is_none(),
            "a partial load asserts into the relation and has no rebuild point, so it must leave \
             the index dropped",
        );
        let client = kb
            .try_resolve_symbol("test.wi1112b.Client")
            .expect("Client");
        let spec = kb.try_resolve_symbol("test.wi1112b.Spec").expect("Spec");
        assert!(
            entries(&kb, client).iter().any(|(r, _)| *r == spec),
            "`Client requires Spec[T = Int64]`, declared through the partial entry \
             point, must be in the chain",
        );
    }

    /// AND THE CLOSING HALF OF THAT PAIR. The partial path also has to invalidate AFTER it
    /// writes, because the derived state it can invalidate is not only the index:
    /// `direct_requires` reads TWO relations (WI-1110), the memoized `requires_tree` is
    /// keyed per sort, and a load onto a KB whose chains are already warm — which is every
    /// load after a `load_all`, since `check_provider_requires` builds a chain for every
    /// provider it reads, which in the load that brought them is every one (behind a
    /// seal a later load's check reads the ones asserted since: WI-20261011-A3NND) — would
    /// otherwise serve the pre-load memo for a sort whose requirements the loaded file
    /// just changed.
    ///
    /// The second file changes the first file's chain through the relation `direct_requires`
    /// reads beside `SortRequiresInfo` (WI-1110): a CONVERSION, `provides Bar[T = T]` in a
    /// secondary entry at `Carrier`'s address, which gives `Carrier`'s chain a self-supplied
    /// `Bar` slot. Until 2026-12-21 it wrote `fact SortRequiresInfo(sort_ref: Carrier, spec:
    /// Bar)`, which a program may no longer write (kernel-language §5.1); a later file cannot
    /// add a `requires` to an earlier sort either (a secondary entry refuses one), so a
    /// conversion is how a later file changes that sort's chain.
    ///
    /// CONTROL: back out every pre-typer `invalidate_requires_chain_cache()` the partial path
    /// runs — the five in `load_phase_inner` above its `run_typer` stop, and the one that
    /// closes `condition_spec_provisions_on_their_provider` (WI-20261217-R4G9V), the first of
    /// them to run — and this fails: `requires_tree` answers from the memo warmed before the
    /// load. MEASURED 2026-12-21 with this fixture, and with `Carrier requires Bar` asserted
    /// through the knowledge base's API before the load instead, as a host does. Any of them
    /// clears the memo and nothing re-warms it during the walk, so one alone keeps it green —
    /// MEASURED, for both: the R4G9V call alone did — and this drives them as a set. This said
    /// "the pair" around `derive_forwarded_provisions` until R4G9V put a call ahead of it.
    #[test]
    fn a_single_file_load_drops_the_chain_memo_it_invalidates() {
        use crate::kb::load::{self, NullResolver};
        use crate::kb::typing::requires_tree;

        let mut kb = load_stdlib(Some(
            r#"
namespace test.wi1112d
  sort Bar
    sort T = ?
  end
  sort Carrier
    sort T = ?
  end
end
"#,
        ));
        let carrier = kb
            .try_resolve_symbol("test.wi1112d.Carrier")
            .expect("Carrier");
        let bar = kb.try_resolve_symbol("test.wi1112d.Bar").expect("Bar");

        // Warm the memo, as a full load does for every provider.
        let warm = requires_tree(&mut kb, carrier);
        assert!(
            !warm.iter().any(|n| n.entry.required_sort == bar),
            "premise: Carrier's chain holds no Bar slot before the second file",
        );
        assert!(
            kb.requires_chain_cache_contains(carrier),
            "premise: the chain is MEMOIZED — otherwise a stale read is unreachable and \
             this test measures nothing",
        );

        let src = r#"
namespace test.wi1112d.Carrier
  import test.wi1112d.{Bar}
  provides Bar[T = T]
end
"#;
        let parsed = crate::parse::parse(src).expect("parse fixture");
        // WI-20260901-Q68AK — the PARTIAL path, which is what `load::load` used to be.
        // `build_requires_index` runs inside `type_check_sorts`, so `run_typer: false` is
        // the shape with no rebuild point — the one this pair is about.
        load::load_all_with(
            &mut kb,
            &[&parsed],
            &NullResolver,
            load::LoadOptions {
                run_typer: false,
                ..Default::default()
            },
        )
        .expect("partial load");

        let after = requires_tree(&mut kb, carrier);
        assert!(
            after.iter().any(|n| n.entry.required_sort == bar),
            "the conversion the second file writes must reach the chain — the memo from \
             before the load must not be served",
        );
    }
}

#[cfg(test)]
mod wi866_dict_layout_agreement_tests {
    use super::super::{dict_layout, DictLayout};
    use crate::kb::test_support::load_stdlib;
    use crate::kb::{KnowledgeBase, Symbol};

    /// Two sorts with DIFFERENT `requires` chain lengths, so a swapped split is a
    /// different pair of numbers and not a self-cancelling one. `Ord` declares one
    /// (`provides WeakOrd`, WI-1110), `Holder` declares two.
    const SRC: &str = r#"
namespace test.wi866
  import anthill.prelude.{Int64, Bool, Eq, Ord}

  sort Holder
    sort T = ?
    requires Eq[T]
    requires Ord[T]
    entity holder(v: T)
  end
end
"#;

    fn sym(kb: &KnowledgeBase, qn: &str) -> Symbol {
        kb.try_resolve_symbol(qn)
            .unwrap_or_else(|| panic!("resolve {qn}"))
    }

    /// THE SYNTHETIC DIVERGENCE the ticket asks for, and the reason it is synthetic:
    /// no program can drive it. Both halves are produced by walking the very chains
    /// `dict_layout` counts, so production and prediction agree by construction and
    /// only an EDIT to one of those four functions can part them — which is exactly
    /// what the always-on check in `dict_sub_goals` exists to catch. So the divergence
    /// is built here by hand, at `divergence_from`, the one function that decides it.
    ///
    /// THE ROW THAT MATTERS IS `swapped`: it has the same ARITY as the prediction, so
    /// the pre-WI-866 `debug_assert_eq!` on `arity()` passes it, as do BOTH of
    /// `expand_dispatching_dict`'s own guards — and every frame slice then reads the
    /// other half's slots. `wrong_total` is the case that assert did cover; it is here
    /// to show this check is a superset, not a replacement.
    ///
    /// BACKED OUT (compare `arity()` instead of the halves): `swapped` fails and
    /// `agrees`/`wrong_total` pass — which is the whole finding.
    #[test]
    fn wi866_a_swapped_split_is_a_divergence() {
        let mut kb = load_stdlib(Some(SRC));
        let holder = sym(&kb, "test.wi866.Holder");
        let int64 = sym(&kb, "anthill.prelude.Int64");

        // The prediction for a `Holder` dictionary supplied by `Int64`: `Holder`'s two
        // `requires` then `Int64`'s (none), which is what makes a swap observable.
        let predicted = dict_layout(&mut kb, holder, int64, None);
        assert_eq!(
            (predicted.spec_len, predicted.provider_len),
            (2, 0),
            "the fixture must give the two halves DIFFERENT lengths, or a swap is not \
             a divergence: {}",
            predicted.describe(&kb),
        );

        let agrees = DictLayout::from_halves(&kb, holder, int64, None, 2, 0);
        assert!(
            agrees.divergence_from(&kb, &predicted).is_none(),
            "the CONTROL: a producer that built what `dict_layout` predicts diverges \
             from nothing",
        );

        let swapped = DictLayout::from_halves(&kb, holder, int64, None, 0, 2);
        assert_eq!(
            swapped.arity(),
            predicted.arity(),
            "the swap must be arity-preserving, or it is the case the OLD assert \
             already caught and this test measures nothing new",
        );
        let why = swapped
            .divergence_from(&kb, &predicted)
            .expect("a swapped split is a divergence even at equal arity");
        assert!(
            why.contains("2 for spec") && why.contains("0 for spec"),
            "the message must name BOTH halves of BOTH layouts — a bare `expected 2` \
             cannot say which half is short, which is the whole difficulty \
             `DictLayout` resolves; got: {why}",
        );

        let wrong_total = DictLayout::from_halves(&kb, holder, int64, None, 1, 0);
        assert!(
            wrong_total.divergence_from(&kb, &predicted).is_some(),
            "this check is a SUPERSET of the arity-only one it replaced",
        );
    }

    /// THE SELF CASE IS ONE LIST IN TWO ENCODINGS, and `from_halves` folds it to the
    /// layout's — without which the always-on check in `dict_sub_goals` would fire on
    /// every self-provision in the stdlib, since the producer hands in `(0, n)` there
    /// (it skips the spec half outright) while `dict_layout` counts `(n, 0)`.
    ///
    /// BACKED OUT (drop the fold from `from_halves`): this row fails and NOTHING ELSE
    /// does — measured, the whole `anthill-core` suite stays green at 4533 of 4534,
    /// with zero of the always-on layout raises. That is not the fold being harmless,
    /// it is the self case never reaching `dict_sub_goals` at all (480_537 reaches
    /// across `wi_tests`, none of them self-provided — a self-provision and a WI-415
    /// parent bundle build their dictionaries elsewhere). The fold is what keeps the
    /// FIRST such dispatch, whenever one arrives, from raising a false divergence
    /// instead of running; no fixture can stand in for it, so this row is what says
    /// the two encodings are one list.
    #[test]
    fn wi866_the_self_case_folds_to_one_list() {
        let mut kb = load_stdlib(Some(SRC));
        let holder = sym(&kb, "test.wi866.Holder");

        let predicted = dict_layout(&mut kb, holder, holder, None);
        assert_eq!(
            (predicted.spec_len, predicted.provider_len),
            (2, 0),
            "`dict_layout`'s self branch counts the ONE list as the spec half",
        );
        // What `dict_sub_goals` hands in for the same pair: no spec half at all.
        let produced = DictLayout::from_halves(&kb, holder, holder, None, 0, 2);
        assert!(
            produced.divergence_from(&kb, &predicted).is_none(),
            "the producer's `(0, n)` and the layout's `(n, 0)` are ONE list: {}",
            produced.describe(&kb),
        );
        assert_eq!(
            produced.spec_len, 2,
            "and the FOLDED value is the layout's, because `slots_for` indexes by it",
        );
    }
}

/// WI-20260820-CTD6D — THE ROW'S CARRIER SET, driven where the row machinery reads it.
///
/// The ticket asked whether an effect row can reach [`wrap_bare_effect_expr_as_row`] on a
/// carrier other than `Value::Term` / `Value::Node`, and said not to close it by widening
/// the match on a guess. The answer is no, BY CONSTRUCTION — every row-structural position
/// in the occurrence IR is a `TypeChild`, which has exactly those two variants, and the
/// wrapper's doc carries the full census. It is now TOTAL, and these rows keep that honest.
///
/// WHAT EACH ROW MEASURES, PER BACK-OUT. The back-out is restoring the `Option<Value>`
/// return with its `_ => None` arm, and the `.flatten()` / `?` the two callers used to
/// discharge it:
///
///  * [`a_row_shaped_value_on_a_third_carrier_is_refused_loudly`] — FAILS on the back-out
///    (the wrapper answers `None` and nothing panics). It is the ticket's deliverable: a
///    carrier the row IR does not admit is REPORTED, not silently declassified to an atom.
///  * [`a_zero_ary_row_on_the_symbolref_carrier_is_refused_loudly`] — also FAILS on the
///    back-out. It drives the OTHER way in, found by review: WI-436 reads a 0-ary row
///    constructor as a bare `ViewHead::Ref`, so a `Value::SymbolRef(empty_row)` is
///    row-shaped without ever having been in the row IR. Its verdict rests on a PRODUCER
///    census (`SymbolRef` has three minters, none of them an `EffectExpression` symbol)
///    rather than on the structural argument, which is why it gets its own row.
///  * [`the_classifier_admits_a_third_carrier_the_wrapper_must_refuse`] — passes EITHER
///    WAY, by design. It pins the ticket's premise rather than its fix: classification is
///    by FUNCTOR HEAD, which every carrier answers, so the wrapper really is the only thing
///    between a third-carrier row and the flatten. Without it the refusal row above could
///    be dismissed as unreachable by a different route.
///  * [`a_term_carried_bare_row_wraps_and_stays_ground`] and
///    [`a_node_carried_bare_row_wraps_and_stays_an_occurrence`] — pass either way, by
///    design. They drive the two LIVE arms and assert the wrap is carrier-PRESERVING,
///    which is the property the totality claim rests on. The `Node` one is not redundant
///    with the corpus: the probe that measured this ticket saw 97 799 values reach this
///    function across the whole workspace suite and EVERY one was `Value::Term`, so before
///    this row the `Value::Node` arm was executed by no test in the repo.
///
/// One guard cannot be driven from a test at all, and is stated here instead: the wrapper's
/// third arm is an or-pattern with no `_`, so a NEW `Value` variant is a COMPILE error at
/// that site rather than a silent inheritance of the old fallback.
#[cfg(test)]
mod ctd6d_row_carrier_tests {
    use super::super::{
        decompose_effect_row, type_head, value_is_bare_row_expr, wrap_bare_effect_expr_as_row, TypeHead,
    };
    use crate::kb::subst::Substitution;
    use crate::eval::value::Value;
    use crate::kb::load::register_prelude;
    use crate::kb::node_occurrence::TypeChild;
    use crate::kb::KnowledgeBase;
    use crate::span::{SourceId, SourceSpan};
    use std::rc::Rc;

    fn kb_with_prelude() -> KnowledgeBase {
        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        kb
    }

    fn span() -> SourceSpan {
        SourceSpan::new(SourceId::from_raw(0), 0, 1)
    }

    /// `merge(present(L), empty_row)` hash-consed — the bare shape a BOUND row tail walks
    /// to at a call site, and 24 of the 97 799 values the probe saw reach the wrapper.
    fn term_bare_row(kb: &mut KnowledgeBase) -> Value {
        let label_sym = kb.intern("CtdLabel");
        let label = kb.make_sort_ref(label_sym);
        let present = kb.make_effect_expression_present(label);
        let empty = kb.make_effect_expression_empty_row();
        Value::term(kb.make_effect_expression_merge(present, empty))
    }

    /// The same row as an OCCURRENCE — the carrier a denoted-bearing row (`{Modify[c] | ρ}`)
    /// takes, built through the `make_*_occ` family exactly as `fold_effect_row_occ` does.
    fn node_bare_row(kb: &mut KnowledgeBase) -> Value {
        let label_sym = kb.intern("CtdLabel");
        let label = kb.make_sort_ref(label_sym);
        let present = kb.make_present_occ(TypeChild::Interned(label), span(), None);
        let empty = kb.make_empty_row_occ(span(), None);
        Value::Node(kb.make_merge_occ(
            TypeChild::Node(present),
            TypeChild::Node(empty),
            span(),
            None,
        ))
    }

    /// The SAME `merge(left, right)` on a THIRD carrier — a `Value::Entity` over the prelude's
    /// `EffectExpression.merge` functor, the spine σ's splice builds around a binding the term
    /// walk cannot hold (WI-20260820-RDNS4 measured it reaching the wrapper). Minted by hand
    /// here, as the splice builds it.
    fn entity_bare_row(kb: &mut KnowledgeBase) -> Value {
        let merge = kb.resolve_symbol("anthill.prelude.EffectExpression.merge");
        let left_key = kb.intern("left");
        let right_key = kb.intern("right");
        let label_sym = kb.intern("CtdLabel");
        let label = kb.make_sort_ref(label_sym);
        let present = Value::term(kb.make_effect_expression_present(label));
        let empty = Value::term(kb.make_effect_expression_empty_row());
        Value::Entity {
            functor: merge,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(vec![(left_key, present), (right_key, empty)]),
        }
    }

    /// `empty_row` on a `Value::SymbolRef` — the OTHER way a value can be row-shaped, and
    /// the one the IR argument does not reach. WI-436 reads a 0-ary row constructor as a
    /// bare `ViewHead::Ref`, and `Value::SymbolRef` is contracted to be indistinguishable
    /// from its `Term::Ref` twin to every structural consumer, so it answers `functor_sym`
    /// exactly as the hash-consed spelling does. Found by review of this ticket.
    fn symbolref_bare_row(kb: &mut KnowledgeBase) -> Value {
        Value::SymbolRef(kb.resolve_symbol("anthill.prelude.EffectExpression.empty_row"))
    }

    /// THE PREMISE — passes either way. `value_is_bare_row_expr` reads only
    /// `head(kb).functor_sym()`, and a `Value::Entity` answers that as readily as a term does,
    /// so the Entity-carried `merge(…)` IS classified as a row and IS handed to the wrapper.
    /// That is what made the old `_ => None` a silent declassification rather than an
    /// unreachable arm.
    #[test]
    fn the_classifier_admits_an_entity_carried_row() {
        let mut kb = kb_with_prelude();
        let entity = entity_bare_row(&mut kb);
        assert!(
            value_is_bare_row_expr(&kb, &entity),
            "an Entity-carried `merge(…)` classifies as a bare row by functor head",
        );
        // And the two live carriers classify the same way, so the classifier is not what
        // separates them — only the wrapper is.
        let term = term_bare_row(&mut kb);
        let node = node_bare_row(&mut kb);
        assert!(value_is_bare_row_expr(&kb, &term), "term row classifies");
        assert!(value_is_bare_row_expr(&kb, &node), "node row classifies");
    }

    /// THE SECOND ESCAPE, driven — fails on the back-out for the same reason as the Entity
    /// row. `empty_row` is by volume the most common row shape reaching the wrapper (27 621
    /// of 97 799 probed calls), and on the `Value::SymbolRef` carrier it classifies as a row
    /// through WI-436's bare-`Ref` canonicalization while the IR argument never sees it. The
    /// verdict is the same — no producer of `SymbolRef` mints an `EffectExpression` symbol —
    /// but it is a PRODUCER census, not a structural one, so it is pinned here.
    #[test]
    #[should_panic(expected = "a carrier no row rides")]
    fn a_zero_ary_row_on_the_symbolref_carrier_is_refused_loudly() {
        let mut kb = kb_with_prelude();
        let sref = symbolref_bare_row(&mut kb);
        assert!(
            value_is_bare_row_expr(&kb, &sref),
            "a `SymbolRef(empty_row)` classifies as a bare row via the WI-436 `Ref` head",
        );
        let _ = wrap_bare_effect_expr_as_row(&mut kb, &sref);
    }

    /// AN ENTITY-CARRIED ROW WRAPS ON ITS SPINE, and reads as the row through the view: the
    /// wrapper is `effects_rows(…)` and its one label decomposes. It panicked "effect row on
    /// a THIRD carrier" until WI-20260820-RDNS4 found σ's splice minting one, and fails so
    /// with the `Value::Entity` arm backed out.
    #[test]
    fn an_entity_carried_bare_row_wraps_on_its_spine() {
        let mut kb = kb_with_prelude();
        let entity = entity_bare_row(&mut kb);
        let wrapped = wrap_bare_effect_expr_as_row(&mut kb, &entity);
        assert!(
            matches!(wrapped, Value::Entity { .. }),
            "an entity spine stays one, got {wrapped:?}",
        );
        assert!(
            matches!(type_head(&kb, &wrapped), TypeHead::EffectsRows),
            "and reads as `effects_rows(…)` through the view",
        );
        let (present, tails, absent) = decompose_effect_row(&mut kb, &Substitution::new(), &wrapped)
            .expect("the wrapped row decomposes");
        assert_eq!((present.len(), tails.len(), absent.len()), (1, 0, 0), "its one label: {present:?}");
    }

    /// A LIVE arm — passes either way. A ground row wraps to a ground `effects_rows(…)`.
    #[test]
    fn a_term_carried_bare_row_wraps_and_stays_ground() {
        let mut kb = kb_with_prelude();
        let row = term_bare_row(&mut kb);
        let wrapped = wrap_bare_effect_expr_as_row(&mut kb, &row);
        assert!(
            matches!(wrapped, Value::Term { .. }),
            "a hash-consed row stays hash-consed, got {wrapped:?}",
        );
        assert!(
            matches!(type_head(&kb, &wrapped), TypeHead::EffectsRows),
            "and it is the canonical `effects_rows(…)` wrapper the row machinery consumes",
        );
    }

    /// THE OTHER LIVE ARM — passes either way, and is the one NO other test in the repo
    /// reaches (see this module's doc: 0 of 97 799 corpus values took it). An occurrence row
    /// wraps to an OCCURRENCE `effects_rows(…)`; re-grounding it here would undo the WI-341
    /// occurrence preservation both callers exist to respect.
    #[test]
    fn a_node_carried_bare_row_wraps_and_stays_an_occurrence() {
        let mut kb = kb_with_prelude();
        let row = node_bare_row(&mut kb);
        let wrapped = wrap_bare_effect_expr_as_row(&mut kb, &row);
        assert!(
            matches!(wrapped, Value::Node(_)),
            "an occurrence row stays an occurrence — never re-grounded, got {wrapped:?}",
        );
        assert!(
            matches!(type_head(&kb, &wrapped), TypeHead::EffectsRows),
            "and reads as `effects_rows(…)` through the view, exactly as the term twin does",
        );
    }
}

/// WI-20260902-CZJ2N — `type_head` reads a SORT's two nullary spellings ALIKE, and the
/// distinction that matters is read elsewhere.
#[cfg(test)]
mod czj2n_nullary_sort_type_head_test {
    //! The nullary canon EXEMPTS a `SymbolKind::Sort` name, so `Fn{S, [], []}` and
    //! `Ref(S)` are still two TERMS — §8.3 / WI-391 / WI-387 make the first the concrete
    //! spec identity `sort_inst_to_value` builds and the second the dispatch WILDCARD a
    //! `provides Spec[T = T]` lowers to.
    //!
    //! [`super::super::type_head`] no longer tells them apart: `is_bare_ref` was
    //! `matches!(head, ViewHead::Ref(_))` and is now "nullary functor head", so the
    //! concrete spelling moved from `TypeHead::Error` to `TypeHead::SortRef(S)`. That is
    //! the reclassification this module pins, together with the reason it is harmless —
    //! the wildcard test [`super::super::impl_param_ref`] decides by the symbol's ROLE
    //! (is it one of the impl sort's type params?), and the loader already spells a param
    //! `Ref` and a non-param `Fn{S}` — so no reader needs the spelling to say which.
    //!
    //! WI-20260829-7QVD5 CHANGED THE CONTROL. It used to assert that `impl_param_ref`
    //! refused `Fn{S}` for a PARAM `S` — a raw-term read that made the goal side's
    //! spelling a contract every `SortGoal` producer had to honour. It now asserts the
    //! rule by role on both spellings, and the non-param half is what still keeps a
    //! concrete identity out of the wildcard arm.
    //!
    //! BACKED OUT (restore `is_bare_ref` to a `ViewHead::Ref` match — which no longer
    //! compiles, so: gate the arm on the term being a `Term::Ref`): the first row's
    //! `Fn{S}` half reports `TypeHead::Error` again. Restoring `impl_param_ref`'s raw
    //! `Term::Ref | Term::Ident` read fails the control's `Fn{S}`-param assertion; its
    //! non-param assertions pass either way BY DESIGN.
    use super::super::*;
    use crate::intern::SymbolKind;
    use smallvec::SmallVec;

    #[test]
    fn type_head_reads_both_nullary_sort_spellings_alike() {
        let mut kb = KnowledgeBase::new();
        let g = kb.global_scope();
        let s = kb.define_symbol("Shape", "Shape", SymbolKind::Sort, g);

        // Since WI-20260902-JB6RS the STORE holds one spelling (the canon exempts no
        // sort), so the nullary application is read where it can still be written: an
        // OCCURRENCE, `Expr::Apply` with no arguments, through the same view.
        let bare = Value::term(kb.alloc(Term::Ref(s)));
        let concrete = Value::Node(crate::kb::node_occurrence::NodeOccurrence::new_expr(
            crate::kb::node_occurrence::Expr::Apply {
                recv_type: None,
                functor: s,
                pos_args: Vec::new(),
                named_args: Vec::new(),
                type_args: Vec::new(),
            },
            crate::kb::node_occurrence::empty_span(),
            None,
        ));

        for (label, t) in [("bare", &bare), ("concrete", &concrete)] {
            assert!(
                matches!(type_head(&kb, t), TypeHead::SortRef(f) if f == s),
                "{label}: a nullary sort head is the sort reference"
            );
        }

        // THE CONTROL, and the reason the row above is not a loss: the WILDCARD test
        // decides by ROLE. A param is the wildcard however it is spelled…
        for (label, t) in [("bare", &bare), ("concrete", &concrete)] {
            assert_eq!(
                impl_param_ref(&kb, t, &[s]),
                Some(s),
                "{label}: a name that IS an impl param is the dispatch wildcard"
            );
        }
        // …and a sort that is NOT one is concrete however it is spelled, which is what
        // keeps a concrete provider's head out of the wildcard arm (wi210).
        for (label, t) in [("bare", &bare), ("concrete", &concrete)] {
            assert_eq!(
                impl_param_ref(&kb, t, &[]),
                None,
                "{label}: a sort that is not an impl param is never the wildcard"
            );
        }
    }

    /// And a head with POSITIONAL arguments is still malformed as a type — the arm this
    /// ticket's plan predicted would become unreachable, and did not.
    #[test]
    fn a_positional_head_is_still_not_a_type() {
        let mut kb = KnowledgeBase::new();
        let g = kb.global_scope();
        let s = kb.define_symbol("Shape", "Shape", SymbolKind::Sort, g);
        let arg = kb.alloc(Term::Const(crate::kb::term::Literal::Int(1)));
        let applied = kb.alloc(Term::Fn {
            functor: s,
            pos_args: SmallVec::from_elem(arg, 1),
            named_args: SmallVec::new(),
        });
        assert!(matches!(
            type_head(&kb, &TermIdView(applied)),
            TypeHead::Error
        ));
    }
}

/// WI-20260904-B1KFS — THE GROUNDNESS GATE ANSWERS ONE TYPE THE SAME WAY ON EITHER CARRIER.
#[cfg(test)]
mod groundness_gate_carrier_agreement_test {
    //! `KnowledgeBase::fn_value` builds a `Value::Entity` for ANY application with a
    //! non-leaf child, so a type carrying an occurrence child IS an `Entity` — and that is
    //! exactly what `KnowledgeBase::reify` hands back for such a type. Until this,
    //! [`super::super::resolved_type_is_ground_g`] gave the hash-consed spelling the
    //! structural walk and the `Entity` spelling `_ => false`, i.e. NOT GROUND — which at
    //! this gate's callers means SKIP THE CHECK. One type, two answers, and the disagreeing
    //! one silently withholds a type check.
    //!
    //! WHY A UNIT ROW AND NOT A PROGRAM: censused at delivery, **0** `Value::Entity`s reach
    //! this gate across 36 binaries and 6 376 tests, so no `.anthill` fixture can drive it
    //! today — the disagreement is LATENT. It is still worth removing, because latent is
    //! how it bit: WI-20260903-H054K's natural repair (route the type position's σ through
    //! `reify`) produced exactly this carrier and reported ZERO errors on a wrong program,
    //! and that ticket had to route around the gate rather than fix it.
    //!
    //! BACKED OUT (restore `_ => false` in `resolved_type_is_ground_g`): the GROUND pair
    //! fails — the term half says ground, the entity half says not — and the NON-GROUND
    //! pair keeps passing BY DESIGN, both halves answering `false` for different reasons.
    //! That is what makes the ground pair the measuring row and the other one the control:
    //! a fixture with only the non-ground pair would be green either way.
    use super::super::*;
    use crate::eval::value::Value;
    use crate::intern::SymbolKind;
    use smallvec::SmallVec;
    use std::rc::Rc;

    /// `Map[K = <child>]` built twice: hash-consed, and as the `Value::Entity` twin.
    fn both_spellings(kb: &mut KnowledgeBase, child: TermId) -> (Value, Value) {
        let g = kb.global_scope();
        let map = kb.define_symbol("Map", "Map", SymbolKind::Sort, g);
        let k = kb.intern("K");
        let term = kb.alloc(Term::Fn {
            functor: map,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(k, child)]),
        });
        let entity = Value::Entity {
            functor: map,
            pos: Rc::from(Vec::new()),
            named: Rc::from(vec![(k, Value::term(child))]),
        };
        (Value::term(term), entity)
    }

    #[test]
    fn one_type_answers_the_same_on_a_term_and_on_an_entity() {
        let mut kb = KnowledgeBase::new();
        let g = kb.global_scope();
        let boolean = kb.define_symbol("Bool", "Bool", SymbolKind::Sort, g);
        let concrete = kb.alloc(Term::Ref(boolean));
        let (term, entity) = both_spellings(&mut kb, concrete);

        assert_eq!(
            resolved_type_is_ground(&kb, &term),
            resolved_type_is_ground(&kb, &entity),
            "`Map[K = Bool]` is one type — the carrier it rides on must not change the \
             verdict, because at this gate's callers `false` means SKIP THE CHECK"
        );
        assert!(
            resolved_type_is_ground(&kb, &entity),
            "…and the answer is GROUND, not merely equal: a pair that agreed on `false` \
             would be the skip this row exists to remove, agreeing by accident"
        );
    }

    /// THE CONTROL, and the reason the row above measures something: the gate must still
    /// SAY NO. A free type variable in the same slot is non-ground on both carriers, so the
    /// agreement above is not bought by the predicate having started answering `true`.
    #[test]
    fn a_free_variable_is_non_ground_on_both_carriers() {
        let mut kb = KnowledgeBase::new();
        let name = kb.intern("T");
        let vid = kb.fresh_var(name);
        let open = kb.alloc(Term::Var(Var::Global(vid)));
        let (term, entity) = both_spellings(&mut kb, open);

        for (label, v) in [("term", &term), ("entity", &entity)] {
            assert!(
                !resolved_type_is_ground(&kb, v),
                "{label}: `Map[K = ?T]` has a free type variable in it and is not ground"
            );
        }
    }
}

/// WI-20260829-2NMXA — two readers a type that holds a value now reaches, each answering as
/// its term twin does.
#[cfg(test)]
mod wi_2nmxa_value_holding_type_reader_tests {
    //! UNIT ROWS, because no program in the suite tells either reader's two forms apart
    //! (MEASURED, each form backed out over the unit tests and `wi_tests`: no row moves).
    //!
    //! 1. A CHILD THAT IS A TYPE VARIABLE IS READ AS THE VARIABLE. `view_named_children`
    //!    widens a child through `view_item_value`, the one place that decides what a
    //!    child read off a view is; `ViewItem::to_value` hands a type variable back as the
    //!    occurrence it rides, which no σ walk can re-carry once it is the whole value.
    //!    BACKED OUT (`to_value` in the helper): the first row fails — the child walks to
    //!    itself with σ's binding unread.
    //!
    //! 2. THE TWO GROUNDNESS GATES DIFFER IN ONE THING. `type_is_ground` asks what a type
    //!    IS, `resolved_type_is_ground` whether the argument check can compare it, and the
    //!    second asks one thing more within a callable: its values need binder alignment.
    //!    WI-41YYE: an enclosing cell outside that boundary compares by identity. BACKED OUT
    //!    (`type_is_ground` as the plain view walk it first was): the guarded-atom row
    //!    fails — the view presents a guard as a child, and the gate has never read one.
    //!    The standalone cell row is now a WI-41YYE regression; its callable twin
    //!    remains deferred, as the alignment-aware validator owns that comparison.
    use super::super::*;
    use crate::eval::value::Value;
    use crate::intern::SymbolKind;
    use crate::kb::load::register_prelude;
    use crate::kb::node_occurrence::{empty_span, TypeChild};

    fn kb() -> KnowledgeBase {
        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        kb
    }

    #[test]
    fn a_type_variable_child_is_read_as_the_variable() {
        let mut kb = kb();
        let g = kb.global_scope();
        let sp = empty_span();
        let map = kb.define_symbol("Map2nmxa", "Map2nmxa", SymbolKind::Sort, g);
        let bool_sort = kb.define_symbol("Bool2nmxa", "Bool2nmxa", SymbolKind::Sort, g);
        let key = kb.intern("K");
        let name = kb.intern("T");
        let vid = kb.fresh_var(name);
        // `Map[K = ?T]`, the variable riding the occurrence carrier as every fresh one does.
        let base = kb.alloc(Term::Ref(map));
        let var = kb.type_var_child(Var::Global(vid), sp, None);
        let occ = kb.make_parameterized_occ(TypeChild::Interned(base), vec![(key, var)], sp, None);

        let children = view_named_children(&kb, &Value::Node(occ));
        let [(read_key, child)] = children.as_slice() else {
            panic!("one binding, `K`; got {children:?}");
        };
        assert_eq!(*read_key, key);

        let concrete = kb.alloc(Term::Ref(bool_sort));
        let mut subst = Substitution::new();
        subst.bind_value(&kb, vid, Value::term(concrete));
        let walked = walk_type_deep_value(&mut kb, &subst, child);
        assert!(
            matches!(walked, Value::Term { id, .. } if id == concrete),
            "σ binds `?T`, and the child read off the view must resolve to that binding; \
             got {walked:?}"
        );
    }

    #[test]
    fn a_guarded_atoms_guard_is_read_by_neither_groundness_gate() {
        let mut kb = kb();
        let g = kb.global_scope();
        let sp = empty_span();
        let label_sort = kb.define_symbol("Lbl2nmxa", "Lbl2nmxa", SymbolKind::Sort, g);
        let label = kb.alloc(Term::Ref(label_sort));
        let name = kb.intern("g");
        let guard_var = kb.fresh_var(name);
        // `{Lbl if ?g}`: a ground label under a guard that holds a variable.
        let guarded = kb.make_guarded_occ(
            TypeChild::Interned(label),
            Value::Var(Var::Global(guard_var)),
            sp,
            None,
        );
        let row = Value::Node(kb.make_effects_rows_occ(TypeChild::Node(guarded), sp, None));

        assert!(
            resolved_type_is_ground(&kb, &row),
            "the control: the argument check's gate counts the label and not the guard"
        );
        assert!(
            type_is_ground(&kb, &row),
            "and what the type IS says the same of it: the two gates differ in a value's \
             closedness and in nothing else"
        );
    }

    /// WI-41YYE: standalone row fails backed out; callable control passes either way.
    #[test]
    fn a_place_row_is_comparable_outside_a_callable_boundary() {
        let mut kb = kb();
        let g = kb.global_scope();
        let sp = empty_span();
        let modify = kb.define_symbol("Modify2nmxa", "Modify2nmxa", SymbolKind::Sort, g);
        let place = kb.define_symbol("k", "op2nmxa.k", SymbolKind::Param, g);
        let key = kb.intern("T");
        // `{Modify[k]}`, `k` a parameter of the operation that writes the type.
        let denoted = kb.make_denoted_occ_ref(place, sp, None);
        let base = kb.alloc(Term::Ref(modify));
        let label = kb.make_parameterized_occ(
            TypeChild::Interned(base),
            vec![(key, TypeChild::Node(denoted))],
            sp,
            None,
        );
        let present = kb.make_present_occ(TypeChild::Node(label), sp, None);
        let row = Value::Node(kb.make_effects_rows_occ(TypeChild::Node(present), sp, None));

        assert!(
            type_is_ground(&kb, &row),
            "`{{Modify[k]}}` holds no variable"
        );
        assert!(
            resolved_type_is_ground(&kb, &row),
            "an enclosing place outside a callable compares by identity"
        );
        let Value::Node(row_node) = row else {
            unreachable!()
        };
        let arrow = Value::Node(kb.make_arrow_occ(
            TypeChild::Interned(base),
            TypeChild::Interned(base),
            TypeChild::Node(row_node),
            None,
            sp,
            None,
        ));
        assert!(type_is_ground(&kb, &arrow), "the arrow holds no variable");
        assert!(
            !resolved_type_is_ground(&kb, &arrow),
            "a callable's place-bearing row needs binder alignment"
        );
    }
}

/// WI-20260904-B1KFS — THE DISPLAY AND THE σ-WALK ANSWER ONE TYPE THE SAME ON EITHER
/// CARRIER.
#[cfg(test)]
mod type_reader_carrier_agreement_test {
    //! The sibling of [`super::groundness_gate_carrier_agreement_test`], for the two
    //! readers that still disagreed after it. `KnowledgeBase::fn_value` builds a
    //! `Value::Entity` for ANY application with a non-leaf child — which is exactly what
    //! `KnowledgeBase::reify` hands back for a type carrying an occurrence — and both
    //! readers had an `other =>` arm that answered that carrier differently:
    //!
    //!  1. `type_display_name_value` fell to `resolved_functor_name`, i.e. the BARE
    //!     FUNCTOR. `Map[K = Bool]` rendered `"Map[K = Bool]"` as a term and `"Map"` as
    //!     its entity twin — the bindings silently dropped from a user-facing type error.
    //!  2. `walk_type_deep_value_g` fell to `other.clone()`, so an entity-carried type's
    //!     inner vars were never σ-resolved. That is the mistake the WI-441 comment one
    //!     line above it records having already been made and fixed for `Value::Node`.
    //!
    //! WHY UNIT ROWS AND NOT A PROGRAM: censused on the groundness gate at part 1, **0**
    //! `Value::Entity`s reach these readers across the corpus, so no `.anthill` fixture
    //! can drive either site today — the disagreement is LATENT, and latent is how it
    //! bit: WI-H054K's natural repair produced exactly this carrier and reported ZERO
    //! errors on a wrong program.
    //!
    //! WHICH ROWS FAIL WHEN THE CHANGE IS BACKED OUT (restore `resolved_functor_name` /
    //! `other.clone()`):
    //!
    //!  * `a_generic_application_shows_its_bindings_on_either_carrier` — FAILS: the
    //!    entity half renders `"Map"`.
    //!  * `an_arrow_is_an_arrow_on_either_carrier` — FAILS: the entity half renders
    //!    `"Arrow"`. This is the row the ticket asks for by name — fixing the generic
    //!    application while a meta-constructor still rendered as its bare functor would
    //!    leave a disagreement HARDER to see than the one it removed.
    //!  * `an_entity_carried_types_inner_var_is_resolved` — FAILS: the entity half keeps
    //!    the raw `?T`.
    //!  * `a_bare_sort_reference_agrees_either_way` — PASSES EITHER WAY BY DESIGN, and
    //!    that is its job: with no bindings to drop, the bare functor IS the whole
    //!    rendering, so a fixture built only from bare references would be green against
    //!    the defect. It is what keeps the agreement above from being bought by the
    //!    renderer having started answering one string to everything.
    //!  * `a_ground_type_walks_to_itself_on_either_carrier` — PASSES EITHER WAY BY
    //!    DESIGN, the σ-walk's control: with no var to resolve, `other.clone()` and the
    //!    structural walk agree, so this row measures the walk's *stability*, not its
    //!    reach.
    use super::super::*;
    use crate::eval::value::Value;
    use crate::intern::SymbolKind;
    use smallvec::SmallVec;
    use std::rc::Rc;

    /// `<base>[<param> = <child>]` built twice: hash-consed, and as the `Value::Entity`
    /// twin `KnowledgeBase::fn_value` would build for the same application.
    fn both_spellings(
        kb: &mut KnowledgeBase,
        base: &str,
        bindings: &[(&str, TermId)],
    ) -> (Value, Value) {
        let g = kb.global_scope();
        let f = kb.define_symbol(base, base, SymbolKind::Sort, g);
        let named: Vec<(Symbol, TermId)> =
            bindings.iter().map(|(p, c)| (kb.intern(p), *c)).collect();
        let term = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_vec(named.clone()),
        });
        let entity = Value::Entity {
            functor: f,
            pos: Rc::from(Vec::new()),
            named: Rc::from(
                named
                    .into_iter()
                    .map(|(p, c)| (p, Value::term(c)))
                    .collect::<Vec<_>>(),
            ),
        };
        (Value::term(term), entity)
    }

    fn sort_ref(kb: &mut KnowledgeBase, name: &str) -> TermId {
        let g = kb.global_scope();
        let s = kb.define_symbol(name, name, SymbolKind::Sort, g);
        kb.alloc(Term::Ref(s))
    }

    #[test]
    fn a_generic_application_shows_its_bindings_on_either_carrier() {
        let mut kb = KnowledgeBase::new();
        let boolean = sort_ref(&mut kb, "Bool");
        let (term, entity) = both_spellings(&mut kb, "Map", &[("K", boolean)]);

        assert_eq!(
            type_display_name_value(&kb, &term),
            type_display_name_value(&kb, &entity),
            "`Map[K = Bool]` is one type — the carrier it rides on must not change the \
             name a diagnostic shows for it"
        );
        assert_eq!(
            type_display_name_value(&kb, &entity),
            "Map[K = Bool]",
            "…and the shared answer is the FULL application, not the bare functor: a pair \
             that agreed on `\"Map\"` would be the silent drop this row exists to remove, \
             agreeing by accident"
        );
    }

    /// THE ROW THE TICKET NAMES. A meta-constructor is where the bare-functor fallback is
    /// least visible: `"Arrow"` reads like a type, so a reader does not see that the
    /// parameter and result were dropped.
    #[test]
    fn an_arrow_is_an_arrow_on_either_carrier() {
        let mut kb = KnowledgeBase::new();
        let int = sort_ref(&mut kb, "Int64");
        let string = sort_ref(&mut kb, "String");
        let (term, entity) =
            both_spellings(&mut kb, "Arrow", &[("param", int), ("result", string)]);

        assert_eq!(
            type_display_name_value(&kb, &term),
            type_display_name_value(&kb, &entity),
            "an arrow is an arrow on whichever carrier it rides"
        );
        assert_eq!(
            type_display_name_value(&kb, &entity),
            "Int64 -> String",
            "…and both name it as the ARROW, not as `\"Arrow\"`"
        );
    }

    /// THE DISPLAY CONTROL, and the reason the two rows above measure something: a bare
    /// sort reference has no bindings to drop, so the bare functor IS the whole
    /// rendering and both carriers said `"Map"` before this change too.
    #[test]
    fn a_bare_sort_reference_agrees_either_way() {
        let mut kb = KnowledgeBase::new();
        let (term, entity) = both_spellings(&mut kb, "Map", &[]);

        assert_eq!(type_display_name_value(&kb, &term), "Map");
        assert_eq!(type_display_name_value(&kb, &entity), "Map");
    }

    #[test]
    fn an_entity_carried_types_inner_var_is_resolved() {
        let mut kb = KnowledgeBase::new();
        let name = kb.intern("T");
        let vid = kb.fresh_var(name);
        let open = kb.alloc(Term::Var(Var::Global(vid)));
        let boolean = sort_ref(&mut kb, "Bool");
        let (term, entity) = both_spellings(&mut kb, "Map", &[("K", open)]);

        let mut subst = Substitution::new();
        subst.bind(&kb, vid, boolean);

        let walked_term = walk_type_deep_value(&mut kb, &subst, &term);
        let walked_entity = walk_type_deep_value(&mut kb, &subst, &entity);
        // The GROUND answer, built on the entity carrier, to compare both walks against.
        let (_, ground_entity) = both_spellings(&mut kb, "Map", &[("K", boolean)]);

        // STRUCTURALLY, NOT THROUGH THE DISPLAY. Reading this row's verdict off
        // `type_display_name_value` would make it fail when the DISPLAY half of this
        // ticket is backed out — one fixture measuring its neighbour's defect, and two
        // rows that could no longer tell the two axes apart. `views_structurally_equal`
        // is the carrier-aware compare, so it answers this question and only this one.
        assert!(
            views_structurally_equal(&kb, &walked_term, &walked_entity),
            "`Map[K = ?T]` under `?T ↦ Bool` is one resolved type on either carrier"
        );
        assert!(
            views_structurally_equal(&kb, &walked_entity, &ground_entity),
            "…and the var is RESOLVED, not merely equal: a pair that agreed on \
             `Map[K = ?T]` would be the skipped resolution this row exists to remove"
        );
    }

    /// WI-20260904-B1KFS review finding 2 — A `Value::Var` CHILD IS RESOLVED TOO.
    ///
    /// The entity arm walks its children, but a `Value::Var` child is a LEAF and fell to
    /// `other.clone()`, so `?T` stayed raw where the term twin `Term::Var(?T)` resolved —
    /// the same carrier disagreement, on the other var spelling. The shape is producible
    /// exactly because the var IS a leaf: `fn_value` builds the entity when a SIBLING
    /// child is non-leaf, so this fixture gives `Map` a second, `Value::Node`-carried
    /// binding to stand in for that sibling.
    ///
    /// BACKED OUT (drop the `Value::Var(Var::Global(..))` arm): THIS ROW FAILS and
    /// [`an_entity_carried_types_inner_var_is_resolved`] PASSES — that row's var rides as
    /// `Value::term(Term::Var(..))`, which the `Value::Term` arm already resolved. Two
    /// spellings of "a variable in a child slot", and only one of them was reached.
    #[test]
    fn a_value_var_child_of_an_entity_is_resolved() {
        let mut kb = KnowledgeBase::new();
        let g = kb.global_scope();
        let map = kb.define_symbol("Map", "Map", SymbolKind::Sort, g);
        let k = kb.intern("K");
        let name = kb.intern("T");
        let vid = kb.fresh_var(name);
        let boolean = sort_ref(&mut kb, "Bool");

        let entity = Value::Entity {
            functor: map,
            pos: Rc::from(Vec::new()),
            named: Rc::from(vec![(k, Value::Var(Var::Global(vid)))]),
        };
        let mut subst = Substitution::new();
        subst.bind(&kb, vid, boolean);

        let walked = walk_type_deep_value(&mut kb, &subst, &entity);
        let expected = Value::Entity {
            functor: map,
            pos: Rc::from(Vec::new()),
            named: Rc::from(vec![(k, Value::term(boolean))]),
        };
        assert!(
            views_structurally_equal(&kb, &walked, &expected),
            "`Map[K = ?T]` with the var carried as a `Value::Var` must resolve to \
             `Map[K = Bool]` — a `Value::Var` child is a leaf, not a thing already resolved"
        );
    }

    /// THE σ-WALK CONTROL: with nothing to resolve, the clone and the structural walk
    /// agree, so this row stays green with the change backed out. It pins that the new
    /// arm does not DISTURB a ground entity — the failure mode a rebuild invites.
    #[test]
    fn a_ground_type_walks_to_itself_on_either_carrier() {
        let mut kb = KnowledgeBase::new();
        let boolean = sort_ref(&mut kb, "Bool");
        let (term, entity) = both_spellings(&mut kb, "Map", &[("K", boolean)]);
        let subst = Substitution::new();

        let walked_term = walk_type_deep_value(&mut kb, &subst, &term);
        let walked_entity = walk_type_deep_value(&mut kb, &subst, &entity);

        assert!(views_structurally_equal(&kb, &walked_term, &term));
        assert!(views_structurally_equal(&kb, &walked_entity, &entity));
    }
}

/// WI-20260904-50B2K part (c) — **THE GATE'S OWN READER, DRIVEN AT DEPTH.**
///
/// Part (c)'s three questions — "is every variable in this value walk-local?", "does this
/// value mention this variable?", "which walk-minted variables is this argument typed at?"
/// — all reduce to one walk, `collect_value_type`, and all three fail in the UNSAFE direction
/// when it under-collects: a bare `Value::Var` must be seen at every depth.
///
/// The rows below build the value directly, a variable one carrier deep. A program reaches the
/// variable one TYPE NODE deep — a `NamedTuple` field of a lambda's own tuple of binders —
/// driven by `wi_6nmgq_lambda_requirement_passing_test`'s binder-list rows.
///
/// BACK-OUT: drop `collect_value_type`'s `Value::Var` arm, and the walk-local rows fail
/// (`a_bare_var_at_the_top_level_is_seen_by_both_predicates`,
/// `a_bare_var_one_carrier_deep_is_seen_by_the_walk_local_gate`,
/// `the_walk_is_recursive_not_one_level`); the occurs-check rows pass, that check has a walk of
/// its own.
#[cfg(test)]
mod part_c_bare_var_collection_test {
    use super::super::*;

    /// A KB a tuple value is read in, as eval leaves one: the prelude's `TupleLiteral`, and the
    /// positional labels of the widths the rows build.
    fn kb() -> KnowledgeBase {
        let mut kb = KnowledgeBase::new();
        crate::kb::load::register_prelude(&mut kb);
        for i in 0..2 {
            kb.intern(&crate::intern::positional_label(i));
        }
        kb
    }

    fn tuple_of(children: Vec<Value>) -> Value {
        Value::Tuple {
            pos: children.into(),
            named: Vec::new().into(),
        }
    }

    #[test]
    fn a_bare_var_at_the_top_level_is_seen_by_both_predicates() {
        let mut kb = kb();
        let name = kb.intern("?v");
        let v = kb.fresh_var(name);
        let val = Value::Var(Var::Global(v));

        let empty = Substitution::new();
        assert!(
            occurs_through(&kb, &empty, v, &val),
            "occurs-check must see it"
        );
        assert!(
            !value_vars_all_walk_local(&kb, &val, v.raw() + 1),
            "a var older than the watermark is not walk-local"
        );
        assert!(
            value_vars_all_walk_local(&kb, &val, v.raw()),
            "a var at the watermark IS walk-local"
        );
    }

    #[test]
    fn a_bare_var_one_carrier_deep_is_seen_by_the_occurs_check() {
        let mut kb = kb();
        let name = kb.intern("?v");
        let v = kb.fresh_var(name);
        let nested = tuple_of(vec![Value::Var(Var::Global(v))]);

        assert!(
            occurs_through(&kb, &Substitution::new(), v, &nested),
            "`(?v,)` mentions `?v` — a cyclic binding this misses is a stack overflow in \
             `resolve_type_deep_value`, not a wrong type"
        );
    }

    #[test]
    fn a_bare_var_one_carrier_deep_is_seen_by_the_walk_local_gate() {
        let mut kb = kb();
        let name = kb.intern("?v");
        let older = kb.fresh_var(name);
        let watermark = kb.var_watermark();
        let nested = tuple_of(vec![Value::Var(Var::Global(older))]);

        assert!(
            !value_vars_all_walk_local(&kb, &nested, watermark),
            "`(?older,)` is NOT walk-local — answering `true` here publishes a foreign \
             variable into the lambda's arrow, which is leak population (2)"
        );
    }

    #[test]
    fn the_walk_local_gate_still_admits_a_nested_walk_minted_var() {
        let mut kb = kb();
        let watermark = kb.var_watermark();
        let name = kb.intern("?v");
        let fresh = kb.fresh_var(name);
        let nested = tuple_of(vec![Value::Var(Var::Global(fresh))]);

        assert!(
            value_vars_all_walk_local(&kb, &nested, watermark),
            "the gate must not refuse a value whose only variable IS this walk's"
        );
    }

    /// **THE MUTUAL CYCLE THE OCCURS-CHECK'S OWN DOC NAMED, AND THE FIRST CUT ADMITTED.**
    ///
    /// `report_call_solutions` filters a candidate binding through this check, and its doc
    /// states the hazard as two calls contributing `?a := f(?b)` and `?b := g(?a)` — "each
    /// acyclic and walk-local ON ITS OWN". A DIRECT self-occurrence test passes both, since
    /// neither value mentions its own variable, so the check as first written was the one
    /// its own doc argued against. The cycle then reaches `resolve_type_deep_value`, whose
    /// recursion has no visited set: a STACK OVERFLOW, not a wrong type.
    ///
    /// Here `out` already holds `?b := (?a,)`, so offering `?a := (?b,)` must be REFUSED.
    /// BACK-OUT: make the filter a direct `vars.contains(&var)` again and this row fails
    /// while every other row in the module still passes — the transitive case is the only
    /// one that separates them. /code-review found it.
    #[test]
    fn a_binding_that_closes_a_cycle_through_an_earlier_one_is_refused() {
        let mut kb = kb();
        let na = kb.intern("?a");
        let nb = kb.intern("?b");
        let a = kb.fresh_var(na);
        let b = kb.fresh_var(nb);

        let mut out = Substitution::new();
        let b_val = tuple_of(vec![Value::Var(Var::Global(a))]);
        out.bind_value(&kb, b, b_val);

        let a_val = tuple_of(vec![Value::Var(Var::Global(b))]);
        assert!(
            occurs_through(&kb, &out, a, &a_val),
            "`?a := (?b,)` closes a cycle through the recorded `?b := (?a,)` and must be \
             refused; a direct occurs-check sees nothing here"
        );
        // CONTROL: with `out` EMPTY the same value is acyclic and must be admitted, so the
        // row above measures the TRANSITIVE step and not merely "this value has variables".
        assert!(
            !occurs_through(&kb, &Substitution::new(), a, &a_val),
            "with nothing recorded, `?a := (?b,)` is acyclic"
        );
    }

    /// **TWO CANDIDATES IN ONE BATCH CAN CLOSE A CYCLE NEITHER CLOSES ALONE**, which is the
    /// row above one level up — and the fix for that row did not cover this one.
    ///
    /// `report_call_solutions` filtered the WHOLE batch against `out` as it stood BEFORE any
    /// of the batch was bound, then bound them all. So with `out` holding `?c := (?a,)`, a σ
    /// carrying `?a := (?b,)` AND `?b := (?c,)` admits both — `?b` is unbound when `?a` is
    /// tested, `?a` is unbound when `?b` is tested — and `out` is cyclic afterwards. Same
    /// consequence as the row above: a stack overflow in `resolve_type_deep_value`, whose
    /// recursion has no visited set. /code-review found it.
    ///
    /// BACK-OUT: restore the collect-then-bind shape (filter in the iterator chain, bind in a
    /// second loop) and this row fails with BOTH bound, while the CONTROL below — the same σ
    /// with nothing recorded in `out` — passes either way, which is what says the row
    /// measures the growing-`out` step and not "the filter refuses things".
    #[test]
    fn two_candidates_in_one_batch_cannot_jointly_close_a_cycle() {
        let mut kb = kb();
        let watermark = kb.var_watermark();
        let na = kb.intern("?a");
        let nb = kb.intern("?b");
        let nc = kb.intern("?c");
        let a = kb.fresh_var(na);
        let b = kb.fresh_var(nb);
        let c = kb.fresh_var(nc);

        let mut subst = Substitution::new();
        subst.bind_value(&kb, a, tuple_of(vec![Value::Var(Var::Global(b))]));
        subst.bind_value(&kb, b, tuple_of(vec![Value::Var(Var::Global(c))]));

        let mut out = Substitution::new();
        out.bind_value(&kb, c, tuple_of(vec![Value::Var(Var::Global(a))]));
        report_call_solutions(&mut kb, Some(&mut out), &Substitution::new(), &subst, watermark);
        // WHICH one lands is asserted, not just HOW MANY. A sequential decision makes the
        // ITERATION ORDER part of the answer, and `subst` is an `imbl` map whose HAMT order
        // varies with a per-process seed — so `landed == 1` alone would pass while the
        // typer gave two different lambdas' arrows on two runs of one program. Candidates
        // are sorted by mint order, so the EARLIER variable wins. /code-review found it.
        assert!(
            out.resolve_as_value(a).is_some(),
            "`?a` is the earlier binding and must land",
        );
        assert!(
            out.resolve_as_value(b).is_none(),
            "`?b := (?c,)` closes a cycle once `?a := (?b,)` has landed and must be refused; \
             both landing is the batch defect, and either-one-at-random is the order defect",
        );

        // CONTROL: with `out` EMPTY the same two bindings are acyclic and BOTH must land, so
        // the row above measures the cycle and not a filter that refuses batches of two.
        let mut clean = Substitution::new();
        report_call_solutions(
            &mut kb,
            Some(&mut clean),
            &Substitution::new(),
            &subst,
            watermark,
        );
        assert_eq!(
            [a, b]
                .iter()
                .filter(|v| clean.resolve_as_value(**v).is_some())
                .count(),
            2,
            "with nothing recorded, both bindings are acyclic and must be reported",
        );
    }

    /// **A BINDING THAT PREDATES THIS ARGUMENT'S UNIFY IS NOT THIS ARGUMENT'S TO REPORT.**
    ///
    /// `subst` is ACCUMULATED across a call's argument loop and `unify_types` never rolls
    /// back, so `if !unified { return }` suppresses only the FAILING argument's report: the
    /// next argument that unifies hands over the whole σ, the failed unify's partial bindings
    /// included, and first-wins then makes them permanent for the walk. `before` is the σ as
    /// it stood before THIS unify, and a variable already bound there is skipped.
    ///
    /// BACK-OUT: drop the `before.resolve_as_value(..).is_none()` filter and this row fails
    /// with the stale binding reported. The CONTROL below offers the same σ with an EMPTY
    /// `before` and requires it to land, so the row measures the provenance filter and not a
    /// gate that refuses everything. /code-review found it, on the pass AFTER the doc claimed
    /// both halves were covered.
    #[test]
    fn a_binding_made_before_this_argument_is_not_reported_by_it() {
        let mut kb = kb();
        let watermark = kb.var_watermark();
        let np = kb.intern("?p");
        let p = kb.fresh_var(np);

        // The shape the reviewer named: arg[0] binds `?p := Int64` descending into a param
        // slot and then FAILS on the result slot, leaving the binding in σ; arg[1] unifies
        // cleanly and reports.
        let mut leftover = Substitution::new();
        leftover.bind_value(&kb, p, Value::Int(1));
        let subst = leftover.clone();

        let mut out = Substitution::new();
        report_call_solutions(&mut kb, Some(&mut out), &leftover, &subst, watermark);
        assert!(
            out.resolve_as_value(p).is_none(),
            "`?p` was bound by the FAILED unify before this argument ran; reporting it here \
             is the leak the `unified` gate was supposed to close",
        );

        // CONTROL: the same σ with nothing bound beforehand IS this argument's to report.
        let mut fresh = Substitution::new();
        report_call_solutions(
            &mut kb,
            Some(&mut fresh),
            &Substitution::new(),
            &subst,
            watermark,
        );
        assert!(
            fresh.resolve_as_value(p).is_some(),
            "a binding this argument's own unify made must still be reported",
        );
    }

    /// TWO DEEP, because a one-level fix and a recursive one agree at depth 1.
    #[test]
    fn the_walk_is_recursive_not_one_level() {
        let mut kb = kb();
        let name = kb.intern("?v");
        let older = kb.fresh_var(name);
        let watermark = kb.var_watermark();
        let deep = tuple_of(vec![tuple_of(vec![Value::Var(Var::Global(older))])]);

        assert!(occurs_through(&kb, &Substitution::new(), older, &deep));
        assert!(!value_vars_all_walk_local(&kb, &deep, watermark));
    }
}

/// WI-20260912-1QVWA — THE `OperationInfo` INDEX ([`crate::kb::KnowledgeBase::op_info_index`]).
/// Its two obligations: the keyed readers of the `OperationInfo` facts must answer through
/// a bucket exactly what they answered through the fact scan, and no reader may answer
/// from a bucket map that predates the facts it is asked about.
///
/// THE DEFECT WAS THE MISS. `op_records` (WI-656) caches every operation's signature, so
/// asking "is this symbol an operation?" about one that IS costs a map hit — and asking
/// about one that is NOT cost a walk of every `OperationInfo` fact in the KB, to answer
/// `None`. Entity CONSTRUCTORS are that population and the typer asks per application
/// node (`constrain_application` asks the operation table first and only then
/// `entity_field_types`, which is where the answer was). MEASURED on a debug stdlib load:
/// 1712 of 3363 `lookup_operation_info` calls were such misses, 189 ms of that call's
/// 198 ms.
///
/// A WRONG ANSWER HERE IS NOT A SLOW ONE, which is what these rows are for. A symbol that
/// falls out of a bucket STOPS BEING AN OPERATION for every reader downstream: its calls
/// lose their signature, [`operation_is_declared`] says no,
/// `op_info::declared_op_with_no_definition` turns an undefined call into a REFUTATION,
/// and `op_info::is_nullary_operation` rebuilds a bare goal as a plain name reference —
/// WI-20260902-VNWAW's headline, where `:- flag` proved nothing.
#[cfg(test)]
mod wi_1qvwa_op_info_index_tests {
    use crate::kb::ClauseLabel;
    use crate::eval::value::Value;
    use crate::intern::Symbol;
    use crate::kb::node_occurrence::Expr;
    use crate::kb::op_info::{
        declared_arity, head_name_ref, lookup_operation_info, operation_info_fact_counts,
        operation_is_declared,
    };
    use crate::kb::resolve::PredicateProof;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;

    /// A nullary operation named BARE in a rule body — the loader reading that a stale
    /// index silently changes (`load::Loader::nullary_op_call_or_ref`, which asks
    /// `is_nullary_operation` WHILE the file is loading, long before that phase's
    /// `build_op_signatures`). Loaded as a SECOND phase in the staleness row below, so the
    /// index it is read against is the one the stdlib phase left behind.
    const PHASE2: &str = r#"
namespace test.q1vwa
  import anthill.prelude.Bool
  operation flag() -> Bool = true
  rule bare_goal(1) :- flag
end
"#;

    /// Every keyed reader of the `OperationInfo` facts, answering about one symbol, as one
    /// comparable value. [`lookup_operation_info`] is reduced to its per-field COUNTS plus
    /// the return type AS IT PRINTS: its `Value` fields have no equality worth comparing,
    /// and a bucket that served a different fact would move exactly these.
    fn answers(
        kb: &KnowledgeBase,
        sym: Symbol,
    ) -> (
        bool,
        Option<usize>,
        Option<(usize, usize, usize)>,
        Option<String>,
    ) {
        (
            operation_is_declared(kb, sym),
            declared_arity(kb, sym),
            lookup_operation_info(kb, sym)
                .map(|r| (r.params.len(), r.effects.len(), r.type_params.len())),
            super::super::lookup_operation_return_type(kb, sym)
                .map(|ty| crate::kb::typing::type_display_name_value(kb, &ty)),
        )
    }

    /// Force every reader through the FALLBACK tier, which is the only tier the index
    /// serves. [`lookup_operation_info`] answers from `op_records`' cached signature first,
    /// so a comparison taken on a finished KB would consult neither arm for any real
    /// operation — it would compare the cache with itself, and the census would measure
    /// the misses alone.
    fn clear_signature_cache(kb: &mut KnowledgeBase) {
        for rec in kb.op_records.values_mut() {
            rec.signature = None;
        }
    }

    /// THE EQUIVALENCE, over EVERY SYMBOL THE KB HAS MINTED — not over a fixture's names
    /// and not over the operations alone. The population this index changed is the symbols
    /// that are NOT operations, so a census restricted to operations would miss it
    /// entirely; `symbol_count` is the whole table, so constructors, sorts, fields, params
    /// and unresolved names are all in it.
    ///
    /// NOT VACUOUS, asserted in both directions: the run requires hundreds of symbols that
    /// ARE declared operations and thousands that are not, so neither an index nor a scan
    /// that answered the same thing everywhere could agree its way to a pass.
    ///
    /// CONTROL — `index.insert(op_sym, rid)` removed from `build_op_signatures` (the index
    /// then published, `Some`, and empty): every operation answers `None`/`false` through
    /// the index arm while the scan arm still finds it, and this fails on the first one.
    /// Keying the bucket on `canonical_sort_sym` instead of the raw symbol is NOT pinned
    /// here and this says so rather than crediting the row: it would take two distinct
    /// symbols sharing one qualified name, and nothing in the stdlib writes that pair.
    #[test]
    fn the_index_answers_exactly_what_the_scan_answers() {
        let mut kb = load_stdlib(None);
        assert!(
            kb.op_info_index.is_some(),
            "premise: a full load leaves the index BUILT — otherwise both arms below are \
             the scan and the comparison is with itself",
        );
        clear_signature_cache(&mut kb);

        let n = kb.symbols.symbol_count();
        assert!(
            n > 2000,
            "a stdlib load mints thousands of symbols; got {n} — the census is not the \
             population it claims to be",
        );
        let syms: Vec<Symbol> = (0..n).map(Symbol::from_raw).collect();

        let indexed: Vec<_> = syms.iter().map(|s| answers(&kb, *s)).collect();
        kb.op_info_index = None;
        let scanned: Vec<_> = syms.iter().map(|s| answers(&kb, *s)).collect();

        let hits = scanned.iter().filter(|a| a.0).count();
        let misses = scanned.len() - hits;
        assert!(
            hits > 100,
            "the census must contain declared operations; got {hits}",
        );
        assert!(
            misses > 1000,
            "…and the MISSES this index exists for; got {misses}",
        );

        for ((sym, i), s) in syms.iter().zip(&indexed).zip(&scanned) {
            assert_eq!(
                i,
                s,
                "symbol {} ({}): the index arm and the scan arm must answer identically",
                sym.index(),
                kb.local_name_of(*sym),
            );
        }
    }

    /// A RETRACTED DECLARATION IS NOT IN THE RELATION, AND THE BUCKET MUST AGREE — the one
    /// input on which the two arms are not interchangeable by construction.
    /// `rules_by_functor` filters `retracted` at QUERY time (its doc says "all ACTIVE");
    /// a bucket is frozen at BUILD time, and `is_fact` reads a retracted slot's empty body
    /// as happily as a live one. So the filter has to be in `op_info_fact_rids` itself
    /// rather than in a rule a future retractor must remember.
    ///
    /// THIS SIDE FAILS UPWARD, which is why it is its own row: everything else here guards
    /// against an operation that stops existing, and this guards against one that will not
    /// stop — a signature outliving the declaration it came from.
    ///
    /// CONTROL: drop `is_rule_alive` from `op_info_fact_rids`' filter and the INDEX half
    /// fails while the SCAN half still passes, which is the disagreement stated as a test.
    /// NO REBUILD after the retraction, deliberately: `build_op_signatures` reads
    /// `rules_by_functor`, which filters retracted, so rebuilding here would refresh the
    /// bucket and measure nothing.
    #[test]
    fn a_retracted_operation_fact_is_dropped_by_the_index_as_it_is_by_the_scan() {
        let mut kb = load_stdlib(None);
        let counts = operation_info_fact_counts(&kb);
        let op_info = kb.resolve_symbol("anthill.reflect.OperationInfo");
        // WHICHEVER operation the walk reaches first, among those carrying EXACTLY ONE
        // fact: with two facts under one name, retracting the first leaves the second for
        // the reader to find and the row would measure nothing. (A `load_all` into a live
        // KB banks a second fact per type-parameter-bearing operation — WI-1049.)
        let (rid, op) = kb
            .rules_by_functor(op_info)
            .into_iter()
            .filter(|r| kb.is_fact(*r))
            .filter_map(|r| head_name_ref(&kb, kb.rule_head_value(r)).map(|s| (r, s)))
            .find(|(_, s)| counts.get(s).copied() == Some(1))
            .expect("the stdlib declares operations carrying one fact each");

        clear_signature_cache(&mut kb);
        assert!(
            operation_is_declared(&kb, op),
            "premise: `{}` is declared before the retraction",
            kb.qualified_name_of(op),
        );

        kb.retract(rid);
        assert!(
            kb.op_info_index.is_some(),
            "the load's own index is still the live one — nothing has rebuilt or dropped it",
        );
        assert!(
            !operation_is_declared(&kb, op),
            "through the INDEX built BEFORE the retraction: `{}`'s retracted declaration \
             must not be served",
            kb.qualified_name_of(op),
        );

        kb.op_info_index = None;
        assert!(
            !operation_is_declared(&kb, op),
            "through the SCAN, at the same KB state: `rules_by_functor` already filtered it",
        );
    }

    /// THE BUILD-ONCE WINDOW IS ENFORCED, NOT MERELY DOCUMENTED. Asserting an
    /// `OperationInfo` fact while the index is live files it in no bucket, so its operation
    /// reads as UNDECLARED to every keyed reader with no diagnostic anywhere — the failure
    /// the field doc's "standing rule" asks a future writer to avoid. Nothing in the tree
    /// does it (the loader asserts strictly before the build; `constant` closes the runtime
    /// door), so the rule was held by prose alone until `/code-review` said so.
    ///
    /// THE DOOR IS `assert_fact`'s OWN FUNNEL, not the three `assert_metadata_fact*`
    /// wrappers: this row goes through `assert_fact` — a `kb.assert_fact_carrier` of a
    /// reflect functor is what `wi1112_requires_index_tests` already does — and a guard on
    /// the metadata wrappers alone would not see it.
    ///
    /// CONTROL: remove the `debug_assert!` from `KnowledgeBase::push_value_head_entry`'s
    /// head-functor block and this row stops panicking, so `should_panic` fails. It is
    /// DEBUG-ONLY by construction; `cargo test` builds with `debug_assertions` on.
    #[test]
    #[should_panic(expected = "WI-20260912-1QVWA")]
    fn asserting_an_operation_info_fact_over_a_live_index_is_refused() {
        use crate::kb::term::Term;
        use crate::kb::ClauseKind;

        let mut kb = load_stdlib(None);
        assert!(
            kb.op_info_index.is_some(),
            "premise: the load leaves the index live, which is the window the guard is for",
        );
        let op_info = kb.resolve_symbol("anthill.reflect.OperationInfo");
        let domain = kb.intern("test.q1vwa.guard");
        let head = kb.alloc(Term::Ref(op_info));
        kb.assert_fact(head, ClauseKind::Fact, domain, None, ClauseLabel::Runtime);
    }

    /// THE STALE-INDEX GUARD, AT THE DOOR THAT OPENS IT. A second `load_all` into a live KB
    /// declares operations the first phase's buckets know nothing about, and the loader
    /// reads the relation WHILE that phase is loading — `nullary_op_call_or_ref` asks
    /// `is_nullary_operation` as it builds each rule-body goal, long before this phase's
    /// `build_op_signatures` replaces the index. With phase 1's index still live, `flag`
    /// has no bucket, so it is not an operation, so `:- flag` is built as a plain NAME
    /// reference and the goal proves nothing.
    ///
    /// CONTROL: back out `kb.op_info_index = None` at the top of `load_phase_inner` and
    /// the `bare_goal` row fails — phase 2 reads its own operation through phase 1's
    /// bucket map. The `declared_arity` row passes either way (phase 2's own
    /// `build_op_signatures` has rebuilt the index by the time the load returns), which is
    /// exactly why the loader-time reading is what this asserts.
    #[test]
    fn a_second_load_phase_is_not_read_through_the_first_phases_index() {
        use crate::kb::load::{self, NullResolver};

        let mut kb = load_stdlib(None);
        assert!(
            kb.op_info_index.is_some(),
            "premise: phase 1 leaves an index BUILT, so there is something to go stale",
        );

        let parsed = crate::parse::parse(PHASE2).expect("parse fixture");
        load::load_all(&mut kb, &[&parsed], &NullResolver)
            .map_err(|errs| errs.iter().map(|e| e.to_string()).collect::<Vec<_>>())
            .expect("the second phase loads clean");

        let flag = kb.try_resolve_symbol("test.q1vwa.flag").expect("flag");
        assert_eq!(
            declared_arity(&kb, flag),
            Some(0),
            "after the phase, the rebuilt index carries phase 2's own operation",
        );

        // THE LOADER'S READING, taken during phase 2 and frozen into the rule body: an
        // `Apply` is the nullary CALL, a `Ref` is the bare name that denotes nothing here.
        let bare = kb
            .try_resolve_symbol("test.q1vwa.bare_goal")
            .expect("bare_goal");
        let rid = *kb
            .rules_by_functor(bare)
            .first()
            .expect("the rule is indexed under its head functor");
        let body = kb.rule_body_nodes(rid);
        assert_eq!(body.len(), 1, "one body goal");
        assert!(
            matches!(
                body[0].as_expr(),
                Some(Expr::Apply { functor, pos_args, named_args, .. })
                    if *functor == flag && pos_args.is_empty() && named_args.is_empty()
            ),
            "`:- flag` must have been built as the nullary CALL; got {:?}",
            body[0].as_expr(),
        );

        assert!(
            matches!(
                kb.prove_rule_predicate(bare, vec![Value::Int(1)]),
                PredicateProof::Proved
            ),
            "…and the goal proves, because `flag`'s body is `true`",
        );
    }
}

/// WI-20260920-E3DC5 — the `ProvidesConditionInfo` bucket (`ProvidesIndex::
/// conditions_by_carrier`) and the two readers it changed: [`provision_conditions`],
/// which now asks the bucket instead of walking the whole relation, and
/// `conditioned_provision_pairs`, which now sweeps it once instead of once per carrier.
///
/// A WRONG ANSWER HERE IS NOT A SLOW ONE, and it fails in the dangerous direction. A
/// condition fact that falls out of a bucket makes a CONDITIONAL provision read as
/// UNCONDITIONAL — the carrier is then claimed to provide the spec at every binding,
/// including those where its `:- goals` tail does not hold. That is exactly the over-claim
/// `LoadError::ProvisionConditionsTooWeak` exists to refuse, manufactured by the reader
/// instead of written by an author; and on the forwarding path it is a derived lower-floor
/// row that `derive_forwarded_provisions` deliberately under-derives rather than
/// fabricate. The program loads clean either way, which is why this is tested and not
/// argued.
#[cfg(test)]
mod e3dc5_condition_index_tests {
    use crate::kb::ClauseLabel;
    use super::super::{
        conditioned_provision_pairs, impl_sorts_providing_spec, provision_conditions,
        provision_conditions_scanned, ProvisionConditions,
    };
    use crate::eval::value::Value;
    use crate::kb::node_occurrence::{Expr, NodeOccurrence};
    use crate::kb::term::{Literal, Term};
    use crate::kb::test_support::load_stdlib;
    use crate::kb::{ClauseKind, KnowledgeBase, Symbol};
    use crate::span::{SourceId, SourceSpan};

    /// A forwarding tower whose carriers differ in ONE respect: `CPlain` provides the
    /// forwarder unconditionally and `CCond` provides it under a `:- goals` tail. Both
    /// halves are needed in one fixture — the derived row for `CPlain` is the POSITIVE
    /// control that says the derivation ran at all, so `CCond`'s missing row means
    /// "refused" rather than "the pass did nothing".
    const SRC: &str = r#"
namespace test.e3dc5
  import anthill.prelude.{Int64}
  sort CLow
    sort T = ?
  end
  sort CFwd
    sort T = ?
    provides CLow[T = T]
  end
  sort CBnd
    sort T = ?
  end
  sort CPlain
    sort T = ?
    entity cplain(x: T)
    provides CFwd[T = Self]
  end
  sort CCond
    sort T = ?
    entity ccond(x: T)
    provides CFwd[T = Self] :- CBnd[T = T]
    -- WRITTEN BY HAND, as `pair.anthill` writes both of its floors: a carrier whose
    -- provision of a forwarder is conditional gets NO derived lower floor (the deriver
    -- under-derives rather than drop the `:- goals` tail), so without this clause the
    -- program is REFUSED — `check_provider_requires` reports that `CCond` provides
    -- `CFwd`, which requires `CLow`, and does not provide it. That refusal is itself
    -- the end-to-end evidence that the condition is seen; it cannot be asserted here
    -- because `load_stdlib` raises on any load error by design, so the guard is driven
    -- directly below instead.
    provides CLow[T = Self] :- CBnd[T = T]
  end
end
"#;

    /// Every sort the KB names — the POPULATION for the equivalence test, so it is not
    /// scoped to this fixture's five sorts. The stdlib supplies the conditional provisions
    /// that make the comparison non-vacuous (`Pair`'s two hand-written tails, and every
    /// row `eq_derive` derives for a composite).
    fn all_sorts(kb: &KnowledgeBase) -> Vec<Symbol> {
        let Some(sort_info) = kb.try_resolve_symbol("anthill.reflect.SortInfo") else {
            panic!("the stdlib declares SortInfo");
        };
        let mut out = Vec::new();
        for rid in kb.rules_by_functor(sort_info) {
            if !kb.is_fact(rid) {
                continue;
            }
            let head = kb.rule_head_value(rid);
            let Some(name_tid) = crate::kb::op_info::head_field_term(kb, head, "name") else {
                continue;
            };
            match kb.get_term(name_tid) {
                Term::Ref(s) => out.push(*s),
                Term::Fn { functor, .. } => out.push(*functor),
                _ => {}
            }
        }
        out
    }

    fn sym(kb: &KnowledgeBase, qn: &str) -> Symbol {
        kb.try_resolve_symbol(qn)
            .unwrap_or_else(|| panic!("{qn} resolves"))
    }

    /// The comparable shape of one sort's answer: `(provided spec, clause, how many
    /// conditions)`. The conditions themselves are `Value`s whose equality is structural
    /// and spelled elsewhere; what a bucket can get WRONG is which facts it hands over,
    /// and that is what the count and the grouping show.
    fn shape(kb: &KnowledgeBase, groups: &[ProvisionConditions]) -> Vec<(String, i64, usize)> {
        groups
            .iter()
            .map(|g| {
                (
                    kb.qualified_name_of(g.provided).to_string(),
                    g.clause,
                    g.conditions.len(),
                )
            })
            .collect()
    }

    /// THE BUCKET IS THE SCAN, over the whole population.
    ///
    /// Every `provision_conditions` call reads `conditions_by_carrier`, filed fact by
    /// fact as each condition was asserted (WI-20261010-ANK4X); and
    /// `provision_conditions_scanned` is the same grouping over `rules_by_functor` of
    /// every condition fact — the pre-E3DC5 path, and until ANK4X the path the derive
    /// block ran on with the index dropped. The two must agree sort for sort, group for
    /// group.
    ///
    /// NOT VACUOUS, and asserted so: the run checks that the population is the KB's
    /// hundreds of sorts and that dozens of condition GROUPS are actually found, so a
    /// bucket that answered EMPTY everywhere could not agree its way to a pass.
    ///
    /// CONTROL, MEASURED RATHER THAN ASSUMED — and the first two guesses were WRONG, which
    /// is why they are written down. Keying the bucket on the RAW `sort_ref` symbol instead
    /// of the canonical one, and reading `sort_ref` through a bare `Term::Fn` match instead
    /// of `sort_ref_functor`, were both tried: this test PASSES under either, because every
    /// condition fact in a stdlib load already has a `Term::Fn` `sort_ref` whose functor is
    /// canonical (conditions are written on sorts, never on constructor owners). Those are
    /// faithfulness choices the corpus cannot distinguish.
    ///
    /// What this test DOES catch is a bucket that is INCOMPLETE — the WI-954 failure mode,
    /// where the index answers where the scan would have spoken. Verified by dropping half
    /// the facts from the bucket (`rid.index() % 2 == 0`): this test fails, as do the other
    /// three in this module, the load itself having gone wrong. It passes either way if
    /// only `conditioned_provision_pairs` is reverted — that function is the next test's
    /// subject, and is not even consulted here.
    #[test]
    fn the_condition_bucket_answers_exactly_what_the_scan_answers() {
        let kb = load_stdlib(Some(SRC));
        let sorts = all_sorts(&kb);
        assert!(
            sorts.len() > 100,
            "premise: the population is the KB's sorts, not the fixture's ({} found)",
            sorts.len(),
        );

        let indexed: Vec<Vec<(String, i64, usize)>> = sorts
            .iter()
            .map(|&s| shape(&kb, &provision_conditions(&kb, s)))
            .collect();
        let scanned: Vec<Vec<(String, i64, usize)>> = sorts
            .iter()
            .map(|&s| shape(&kb, &provision_conditions_scanned(&kb, s)))
            .collect();

        let groups: usize = scanned.iter().map(|g| g.len()).sum();
        assert!(
            groups > 20,
            "premise: the comparison must have conditioned provisions to compare; got \
             {groups} groups across {} sorts",
            sorts.len(),
        );
        for ((s, i), scan) in sorts.iter().zip(&indexed).zip(&scanned) {
            assert_eq!(
                i,
                scan,
                "provision conditions of `{}` disagree between the bucket and the scan",
                kb.qualified_name_of(*s),
            );
        }
    }

    /// THE FUNCTION THAT CHANGED SHAPE, DRIVEN DIRECTLY.
    /// `conditioned_provision_pairs` was rewritten from a loop calling
    /// [`provision_conditions`] once PER CARRIER into one sweep of the condition facts,
    /// and its answer is what `derive_forwarded_provisions` consults twice: a conditional
    /// forwarder forwards nothing, and a conditional carrier row forwards with its `:- goals`
    /// tail copied (WI-20261121-TV0PA), because copying the head alone would claim a floor
    /// unconditionally at bindings where the source provision does not hold.
    ///
    /// POSITIVE AND NEGATIVE IN ONE RUN. `CCond` writes two conditional provisions and
    /// both pairs must be present; `CPlain` writes an unconditional one and its pair must
    /// be ABSENT — a sweep that returned every provision, or that keyed the pair wrongly,
    /// fails on the negative rather than passing silently. The stdlib's own conditional
    /// provisions are counted too, so the sweep is exercised over the whole relation and
    /// not just five fixture sorts.
    ///
    /// THE SWEEP READS `rules_by_functor` DIRECTLY — the whole relation, which is what a
    /// round of the derivation wants and no bucket is — so this test measures the path the
    /// load pipeline takes.
    ///
    /// CONTROL, VERIFIED: keep only the FIRST pair per carrier — the grouping hazard the
    /// per-carrier form carried, since [`provision_conditions`] returns one group per
    /// (clause, spec) and a sweep could collapse them — and this test fails on `CCond`'s
    /// second clause while the other three in this module still pass. It passes either way
    /// if only the `conditions_by_carrier` bucket is reverted: that bucket is the other
    /// tests' subject and is not consulted here.
    #[test]
    fn the_condition_sweep_finds_every_conditioned_pair_and_only_those() {
        let kb = load_stdlib(Some(SRC));
        let low = sym(&kb, "test.e3dc5.CLow");
        let fwd = sym(&kb, "test.e3dc5.CFwd");
        let plain = sym(&kb, "test.e3dc5.CPlain");
        let cond = sym(&kb, "test.e3dc5.CCond");
        let canon = |k: &KnowledgeBase, s: Symbol| k.canonical_sort_sym(s);

        let pairs = conditioned_provision_pairs(&kb);

        assert!(
            pairs.len() > 10,
            "premise: the stdlib's own conditional provisions are in the population, so \
             the sweep is exercised over the whole relation; got {} pairs",
            pairs.len(),
        );
        assert!(
            pairs.contains(&(canon(&kb, cond), canon(&kb, fwd))),
            "`CCond provides CFwd :- CBnd[T = T]` is conditioned and must be found",
        );
        assert!(
            pairs.contains(&(canon(&kb, cond), canon(&kb, low))),
            "`CCond provides CLow :- CBnd[T = T]` is conditioned and must be found — the \
             second clause of the same carrier, so a sweep keeping one pair per carrier \
             fails here",
        );
        assert!(
            !pairs.contains(&(canon(&kb, plain), canon(&kb, fwd))),
            "NEGATIVE: `CPlain provides CFwd` carries no tail, so its pair must be absent \
             — without this a sweep returning every provision would pass",
        );
    }

    /// THE CONSUMER, END TO END: the unconditional carrier DOES gain its derived row.
    ///
    /// The other half of the guard above, and the reason that one means something. If
    /// `derive_forwarded_provisions` derived nothing at all, every "is not conditioned"
    /// assertion would still hold while the feature was dead. Here the pass must actually
    /// have materialized `CPlain provides CLow[T = CPlain]` from `CFwd provides CLow[T = T]`.
    ///
    /// READ OFF THE DIRECT PROVISION RELATION (`impl_sorts_providing_spec`) and
    /// deliberately NOT off `sort_provides`, which is TRANSITIVE: `CPlain provides CFwd`
    /// and `CFwd provides CLow`, so the transitive question answers `true` whether or not
    /// a row was ever derived, and a test asking it would measure nothing.
    #[test]
    fn the_unconditional_carrier_gains_its_derived_lower_floor() {
        let kb = load_stdlib(Some(SRC));
        let low = sym(&kb, "test.e3dc5.CLow");
        let plain = sym(&kb, "test.e3dc5.CPlain");

        let carriers: Vec<Symbol> = impl_sorts_providing_spec(&kb, low)
            .into_iter()
            .map(|c| kb.canonical_sort_sym(c))
            .collect();
        let names: Vec<&str> = carriers.iter().map(|&c| kb.qualified_name_of(c)).collect();
        assert!(
            carriers.contains(&kb.canonical_sort_sym(plain)),
            "`CPlain` provides the forwarder unconditionally, so \
             `derive_forwarded_provisions` must materialize its `CLow` row. Carriers of \
             `CLow`: {names:?}",
        );
    }

    /// A DENOTED-BEARING CONDITION FACT MUST LAND IN A BUCKET.
    ///
    /// [`provision_conditions`] decodes its four fields carrier-agnostically
    /// (`head_field_term` / `head_field_value`), so it can read a head whose `condition`
    /// carries a `Value::Node` — WI-662's denoted-bearing shape, the one
    /// `fact_head_named_args` answers `None` for. A builder that read the head term-only
    /// would leave exactly those facts in NO bucket, and the provision would silently read
    /// UNCONDITIONAL once the index went live: the `ProvisionConditionsTooWeak` over-claim,
    /// minted by an index instead of written by an author.
    ///
    /// BUILT DIRECTLY, NOT FROM SOURCE, for the reason `wi1112`'s sibling test gives: the
    /// loader lowers every term-representable view (WI-390), so this head is not producible
    /// from surface syntax. `eq_derive`'s DERIVED conditions are term-carried too —
    /// MEASURED, the whole of this module still passes with a term-only builder — so this
    /// fixture is the only thing in the corpus that distinguishes the two decodes, and
    /// without it the builder's carrier-agnostic read would be untested.
    ///
    /// CONTROL: this is the ONE test that fails if the condition relation is bucketed
    /// through `fact_head_named_args` instead of `rule_head_value` + `head_field_term`.
    /// Verified by making that mutation on the builder (WI-20260920-E3DC5): this test
    /// fails and the other four in this module still pass. The decode is
    /// `decoded_condition_row`, which the filing calls where the builder did; and since
    /// WI-20261010-ANK4X the fact is filed by the assert below itself, so the test also
    /// drives the assert path for a fact no load produces.
    #[test]
    fn a_denoted_condition_fact_is_bucketed_not_dropped() {
        let mut kb = load_stdlib(Some(SRC));
        let plain = sym(&kb, "test.e3dc5.CPlain");
        let bnd = sym(&kb, "test.e3dc5.CBnd");
        let low = sym(&kb, "test.e3dc5.CLow");

        let before = provision_conditions(&kb, plain).len();

        // The head shape `assert_fact_carrier` emits for a condition whose view carries a
        // `Value::Node` binding. `sort_ref` and `provided` stay term-carried (the builder
        // and the consumer both read `sort_ref` as a term); the `condition` is what makes
        // `fact_head_named_args` `None` for the whole head.
        let cond_sym = kb.resolve_symbol("anthill.reflect.ProvidesConditionInfo");
        let sort_ref_field = kb.intern("sort_ref");
        let provided_field = kb.intern("provided");
        let condition_field = kb.intern("condition");
        let clause_field = kb.intern("clause");
        // WI-20261130-C77F3: a plain condition's `slot` is `none()`.
        let slot_field = kb.intern("slot");
        kb.register_entity_fields(
            cond_sym,
            vec![
                sort_ref_field,
                provided_field,
                condition_field,
                clause_field,
                slot_field,
            ],
        );
        let no_slot = Value::term(crate::kb::load::build_none(&mut kb));
        let sortview = kb.resolve_symbol("anthill.reflect.SortView");
        let k = kb.intern("k");
        let sort_ref = Value::term(kb.make_name_term_from_sym(plain));
        let low_base = Value::term(kb.make_name_term_from_sym(low));
        let bnd_base = Value::term(kb.make_name_term_from_sym(bnd));
        let provided = Value::Entity {
            functor: sortview,
            pos: vec![low_base].into(),
            named: Vec::new().into(),
        };
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 0);
        let node = NodeOccurrence::new_expr(Expr::Const(Literal::Int(7)), span, None);
        let condition = Value::Entity {
            functor: sortview,
            pos: vec![bnd_base].into(),
            named: vec![(k, Value::Node(node))].into(),
        };
        let clause = Value::term(kb.alloc(Term::Const(Literal::Int(97))));
        let rid = kb.assert_fact_carrier(
            cond_sym,
            Vec::new(),
            vec![
                (sort_ref_field, sort_ref),
                (provided_field, provided),
                (condition_field, condition),
                (clause_field, clause),
                (slot_field, no_slot),
            ],
            ClauseKind::Requirement,
            plain,
            None,
            ClauseLabel::Runtime,
        );
        assert!(
            kb.fact_head_named_args(rid).is_none(),
            "premise: the fact just asserted is a VALUE fact — `fact_head_named_args` is \
             `None` for it. Without this the test would not distinguish the two decodes",
        );

        // The scan is the reference: it is the decode the consumer has always used.
        let scanned = provision_conditions_scanned(&kb, plain);
        assert_eq!(
            scanned.len(),
            before + 1,
            "premise: the scan sees the new condition — it is the answer the bucket must \
             match",
        );

        // No build between the assert and this read: the assert filed the fact.
        let indexed = provision_conditions(&kb, plain);
        assert_eq!(
            shape(&kb, &indexed),
            shape(&kb, &scanned),
            "the denoted-bearing condition must be reachable through the bucket; a \
             term-only builder leaves it in none and the provision reads UNCONDITIONAL",
        );
    }
}

/// WI-20260923-N3W68 (#4) — the two occurs checks ask ONE leaf question.
#[cfg(test)]
mod wi_n3w68_occurs_bare_head_tests {
    //! [`super::super::occurs_in`] matched a `Term::Ref` leaf alone, while
    //! [`super::super::occurs_in_view`] matched any nullary functor head — which on a `TermId`
    //! is also the WI-359 nullary `Fn{p}` a sort parameter keeps under the CZJ2N canon. The σ
    //! walk chases BOTH spellings, so the `TermId` check let a binding through that
    //! `walk_type` then followed round the alias. Both checks now ask
    //! `bare_head_param_var` of the view head.
    //!
    //! A UNIT ROW, because no program reaches it: a temporary probe on the missed arm fired
    //! zero times across the stdlib, both example corpora and the 7410-test workspace suite.
    //! The terms here are the ones the canon would mint for a written parameter, built
    //! directly.
    //!
    //! BACK-OUT, MEASURED: restoring `occurs_in`'s `Term::Ref`-only leaf fails
    //! [`the_nullary_fn_spelling_of_a_parameter_occurs`] and only it — at the `occurs_in`
    //! assertion, with `occurs_in_view` still answering `true` beside it, which is the
    //! divergence itself. The two controls pass either way.
    use super::super::{bind_resolved, occurs_in, occurs_in_view, resolve_sort_alias, walk_type};
    use crate::eval::value::Value;
    use crate::intern::Symbol;
    use crate::kb::load::{self, NullResolver};
    use crate::kb::subst::Substitution;
    use crate::kb::term::{Term, TermId, Var, VarId};
    use crate::kb::term_view::TermIdView;
    use crate::kb::KnowledgeBase;
    use smallvec::SmallVec;

    const SRC: &str = r#"
namespace n3w68u
  sort Box[T]
    entity box(v: T)
  end
  sort Opt[T]
    entity none
    entity some(value: T)
  end
end
"#;

    fn kb() -> KnowledgeBase {
        let parsed = crate::parse::parse(SRC).expect("parse");
        let mut kb = KnowledgeBase::new();
        if let Err(errs) = load::load_all(&mut kb, &[&parsed], &NullResolver) {
            panic!(
                "fixture must load:\n{}",
                errs.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n")
            );
        }
        kb
    }

    /// A sort's parameter symbol and the canonical variable its `SortAlias` names.
    fn param(kb: &KnowledgeBase, qn: &str) -> (Symbol, VarId) {
        let sym = kb.resolve_symbol(qn);
        let alias = resolve_sort_alias(kb, sym).expect("a sort parameter has a SortAlias");
        let Term::Var(Var::Global(vid)) = kb.get_term(alias) else {
            panic!("`{qn}`'s alias is not a flex variable: {:?}", kb.get_term(alias));
        };
        (sym, *vid)
    }

    /// `Opt[T = leaf]` — the leaf as a CHILD, the WI-7TN1Q shape
    /// `?T_Box := Option[T = Ref(Box.T)]`.
    fn opt_of(kb: &mut KnowledgeBase, leaf: TermId) -> TermId {
        let opt = kb.resolve_symbol("n3w68u.Opt");
        let t = kb.resolve_symbol("n3w68u.Opt.T");
        kb.alloc(Term::Fn {
            functor: opt,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_elem((t, leaf), 1),
        })
    }

    #[test]
    fn the_nullary_fn_spelling_of_a_parameter_occurs() {
        let mut kb = kb();
        let (sym, vid) = param(&kb, "n3w68u.Box.T");
        let leaf = kb.make_name_term_from_sym(sym);
        // Since WI-20260902-JB6RS the nullary `Fn` spelling of a sort name is its `Ref`,
        // one term; the readers below must chase THAT to the variable.
        assert!(
            matches!(kb.get_term(leaf), Term::Ref(_)),
            "a sort name's nullary application is its bare `Ref`: {:?}",
            kb.get_term(leaf)
        );
        // WHY THE CHECK MUST SEE IT: the σ walk chases this spelling to the variable.
        let alias = resolve_sort_alias(&kb, sym).expect("alias");
        assert_eq!(walk_type(&kb, &Substitution::new(), leaf), alias);
        let wrapped = opt_of(&mut kb, leaf);
        assert!(
            occurs_in_view(&kb, vid, &TermIdView(wrapped)),
            "the view twin sees the parameter"
        );
        assert!(
            occurs_in(&kb, vid, wrapped),
            "the `TermId` occurs check must see what the view twin sees and what `walk_type` \
             chases — else `?T := Opt[T = Fn{{Box.T}}]` is admitted and cyclic"
        );
        assert!(
            !bind_resolved(&mut kb, &mut Substitution::new(), vid, Value::term(wrapped)),
            "the binding the occurs check exists to refuse"
        );
    }

    /// CONTROL — the `Ref` spelling, which both checks always saw. Passes either way.
    #[test]
    fn the_ref_spelling_of_a_parameter_occurs() {
        let mut kb = kb();
        let (sym, vid) = param(&kb, "n3w68u.Box.T");
        let leaf = kb.alloc(Term::Ref(sym));
        let wrapped = opt_of(&mut kb, leaf);
        assert!(occurs_in(&kb, vid, wrapped));
        assert!(occurs_in_view(&kb, vid, &TermIdView(wrapped)));
    }

    /// CONTROL — ANOTHER sort's parameter, in the widened spelling, is not an occurrence of
    /// this one: naming the variable, which WI-7TN1Q measured as the load-bearing half of
    /// `sort_param_ref_var`. Passes either way.
    #[test]
    fn another_sorts_parameter_does_not_occur() {
        let mut kb = kb();
        let (_, box_vid) = param(&kb, "n3w68u.Box.T");
        let (opt_t, _) = param(&kb, "n3w68u.Opt.T");
        let leaf = kb.make_name_term_from_sym(opt_t);
        let wrapped = opt_of(&mut kb, leaf);
        assert!(!occurs_in(&kb, box_vid, wrapped));
        assert!(!occurs_in_view(&kb, box_vid, &TermIdView(wrapped)));
    }
}

/// WI-20260923-N3W68 (#5) — an occurrence-carried row variable is a row TAIL.
#[cfg(test)]
mod wi_n3w68_row_tail_node_var_tests {
    //! `row_tail_termid` read a `TermId` var and a `Value::Var` as a row tail and answered
    //! `None` for the third spelling, `TypeNode::Var` — the carrier WI-20260904-02ERR gave
    //! `resolved_var` and `walk_value_to_resolved`. So `decompose_effect_row_raw` read an
    //! unbound one at the top of a row as the CLOSED empty row.
    //!
    //! A UNIT ROW, because no program reaches it — a temporary probe fired zero times across
    //! the stdlib, both example corpora and the 7410-test workspace suite.
    //!
    //! BACK-OUT, MEASURED: removing the `Value::Node` arm fails the first row alone — it
    //! decomposes to `([], [], [])`. The second passes either way, and it is the CONTROL:
    //! the review predicted a hard reject inside the algebra, but `open`'s tail reaches the
    //! reader through `named_child_value`, which hands the child back as a plain variable,
    //! so only the top-level read ever saw the occurrence carrier.
    use super::super::decompose_effect_row_raw;
    use crate::eval::value::Value;
    use crate::kb::load::register_prelude;
    use crate::kb::node_occurrence::{empty_span, TypeChild};
    use crate::kb::subst::Substitution;
    use crate::kb::term::{Term, Var, VarId};
    use crate::kb::KnowledgeBase;

    fn setup() -> (KnowledgeBase, VarId, Value) {
        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        let rho = kb.intern("rho");
        let vid = kb.fresh_var(rho);
        let occ = kb.make_type_var_occ(Var::Global(vid), empty_span(), None);
        (kb, vid, Value::Node(occ))
    }

    fn is_tail(kb: &KnowledgeBase, tails: &[crate::kb::term::TermId], vid: VarId) -> bool {
        matches!(tails, [t] if matches!(kb.get_term(*t), Term::Var(Var::Global(v)) if *v == vid))
    }

    #[test]
    fn a_bare_occurrence_carried_row_variable_is_an_open_row() {
        let (mut kb, vid, row) = setup();
        let (present, tails, absent) =
            decompose_effect_row_raw(&mut kb, &Substitution::new(), &row)
                .expect("a row variable is a well-formed row");
        assert!(
            present.is_empty() && absent.is_empty() && is_tail(&kb, &tails, vid),
            "an unbound row variable is an OPEN row with that variable as its tail, not the \
             closed `{{}}`: present={present:?} tails={tails:?} absent={absent:?}"
        );
    }

    #[test]
    fn an_occurrence_carried_row_variable_under_open_is_its_tail() {
        let (mut kb, vid, row) = setup();
        let Value::Node(var_occ) = row else { unreachable!() };
        let open = kb.make_open_occ(TypeChild::Node(var_occ), empty_span(), None);
        let wrapped = Value::Node(kb.make_effects_rows_occ(TypeChild::Node(open), empty_span(), None));
        let (present, tails, absent) =
            decompose_effect_row_raw(&mut kb, &Substitution::new(), &wrapped)
                .expect("`{open(?rho)}` is a well-formed row, not an unknown functor");
        assert!(
            present.is_empty() && absent.is_empty() && is_tail(&kb, &tails, vid),
            "present={present:?} tails={tails:?} absent={absent:?}"
        );
    }
}

/// WI-20260923-N3W68 (#12) — one nullary term, one answer.
#[cfg(test)]
mod wi_n3w68_nullary_meta_ctor_tests {
    //! `sort_sym_of_view` and `typaram_occurrence_sym` each answered the two spellings of
    //! `Nothing` differently: `Ref(Nothing)` fell through `extract_sort_ref_sym` (which reads
    //! it as `TypeHead::Nothing`, not a sort ref) to `None`, while `Fn{Nothing}` hit a
    //! nullary-`Fn` arm and answered `Some`. The CZJ2N canon makes those one term for every
    //! type reader; these two now agree with it.
    //!
    //! A UNIT ROW: only the `Ref` spelling reaches either function in any corpus (2074 times
    //! across the workspace suite, all `anthill.prelude.Nothing`, and never the `Fn` one).
    //!
    //! BACK-OUT, MEASURED: restoring either function's nullary-`Fn` answer fails this row at
    //! that function's `Fn`-spelling assertion.
    use super::super::{sort_sym_of_view, typaram_occurrence_sym};
    use crate::kb::term::Term;
    use crate::kb::test_support::load_stdlib;

    #[test]
    fn both_spellings_of_nothing_answer_alike() {
        let mut kb = load_stdlib(None);
        let nothing = kb.resolve_symbol("anthill.prelude.Nothing");
        let fn_spelling = kb.make_name_term_from_sym(nothing);
        // Since WI-20260902-JB6RS a sort's nullary application is its bare name, one term,
        // so both spellings below are that term; the row pins that it answers as before.
        assert!(
            matches!(kb.get_term(fn_spelling), Term::Ref(_)),
            "`anthill.prelude.Nothing`'s nullary application is its bare `Ref`: {:?}",
            kb.get_term(fn_spelling)
        );
        let ref_spelling = kb.alloc(Term::Ref(nothing));
        assert_eq!(sort_sym_of_view(&kb, &crate::kb::term_view::TermIdView(ref_spelling)), None);
        assert_eq!(
            sort_sym_of_view(&kb, &crate::kb::term_view::TermIdView(fn_spelling)),
            None,
            "the `Fn` spelling of `Nothing` must answer as its `Ref` spelling does"
        );
        assert_eq!(typaram_occurrence_sym(&kb, &ref_spelling), None);
        assert_eq!(
            typaram_occurrence_sym(&kb, &fn_spelling),
            None,
            "`Nothing` names no type parameter, in either spelling"
        );
    }
}

/// WI-20260923-N3W68 (#13, #15) — bare-name and place-head readers answer as their twins.
#[cfg(test)]
mod wi_n3w68_bare_name_reader_tests {
    //! #13 — `spec_binding_head_sym` now delegates to `view_ref_symbol`, the one bare-name
    //! reader; its own match did not read an `Ident`. #15 — `term_place_head_sym` now reads
    //! the heads its occurrence twin `occ_place_head_sym` reads: `Ident`, and the binder
    //! reference `var_ref(name: Ref(c))` (the term spelling of `Expr::VarRef`).
    //!
    //! UNIT ROWS: a probe on each missed shape fired zero times across the workspace suite —
    //! in particular a guarded `Modify[c]` label rides the OCCURRENCE carrier, so its place
    //! reaches the twin that already read it.
    //!
    //! BACK-OUTS, MEASURED: #13's own match restored fails the `Ident` assertion of the first
    //! row; #15's `Ref`-only arm restored fails the second row at `var_ref`. The `Ref`
    //! assertions in each are controls and pass either way.
    use super::super::{spec_binding_head_sym, term_place_head_sym};
    use crate::kb::load::register_prelude;
    use crate::kb::term::Term;
    use crate::kb::KnowledgeBase;
    use crate::parse::desugar_target as dt;
    use smallvec::SmallVec;

    fn kb() -> KnowledgeBase {
        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        kb
    }

    #[test]
    fn a_requires_binding_leaf_reads_every_bare_spelling() {
        let mut kb = kb();
        let s = kb.intern("n3w68.Leaf");
        let r = kb.alloc(Term::Ref(s));
        let i = kb.alloc(Term::Ident(s));
        assert_eq!(spec_binding_head_sym(&kb, &r), Some(s));
        assert_eq!(
            spec_binding_head_sym(&kb, &i),
            Some(s),
            "an `Ident` is a bare name to `view_ref_symbol`, and this reader is that one"
        );
    }

    #[test]
    fn a_term_place_reads_the_heads_its_occurrence_twin_reads() {
        let mut kb = kb();
        let c = kb.intern("n3w68.op.c");
        let r = kb.alloc(Term::Ref(c));
        assert_eq!(term_place_head_sym(&kb, r), Some(c));
        let var_ref = kb.make_var_ref_term(c);
        assert_eq!(
            term_place_head_sym(&kb, var_ref),
            Some(c),
            "`var_ref(name: Ref(c))` is the binder `c` — the term twin of `Expr::VarRef`"
        );
        let ident = kb.alloc(Term::Ident(c));
        assert_eq!(term_place_head_sym(&kb, ident), Some(c));
        let fa = kb
            .try_resolve_symbol(dt::qualified(dt::FIELD_ACCESS))
            .expect("the prelude registers `field_access`");
        let field = kb.intern("contents");
        let field_ref = kb.alloc(Term::Ref(field));
        let path = kb.alloc(Term::Fn {
            functor: fa,
            pos_args: SmallVec::from_slice(&[var_ref, field_ref]),
            named_args: SmallVec::new(),
        });
        assert_eq!(
            term_place_head_sym(&kb, path),
            Some(c),
            "a field path rooted at a binder reference is rooted at the binder"
        );
    }
}

/// WI-20260923-N3W68 (#14) — the return-type ctor walk sees under a ∀.
#[cfg(test)]
mod wi_n3w68_type_base_walk_tests {
    //! `type_mentions_sort` and `return_reducible_ctors` were two copies of one walk, and
    //! neither descended a `PolyType`, although the first's doc claimed to mirror
    //! `value_contains_projection` through every carrier. They now share
    //! `for_each_type_base`, which walks the ∀'s body.
    //!
    //! A UNIT ROW: a declared return type is never a ∀ (only an eta'd value is), and a probe
    //! saw a `PolyType` on neither walk across the workspace suite. The ∀ here is built the
    //! way the eta lift builds one (`make_poly_type_occ` over one flex binder and an empty
    //! context), around a body that mentions `Concat`.
    //!
    //! BACK-OUT, MEASURED: the `PolyType` arm removed from `for_each_type_base` fails the row
    //! at its first assertion; the bare-body assertions are the CONTROL and pass either way.
    use super::super::{return_reducible_ctors, type_mentions_sort, TYPE_CTORS};
    use crate::eval::value::Value;
    use crate::kb::node_occurrence::{empty_span, TypeChild};
    use crate::kb::term::{Term, Var};
    use crate::kb::test_support::load_stdlib;
    use smallvec::SmallVec;

    #[test]
    fn a_ctor_under_a_forall_is_seen_by_both_readers() {
        let mut kb = load_stdlib(None);
        let concat = kb.resolve_symbol("anthill.prelude.Concat");
        let relation = kb.resolve_symbol("anthill.prelude.Relation");
        let int = kb.make_sort_ref_by_name("anthill.prelude.Int64");
        let (a, b, t) = (kb.intern("A"), kb.intern("B"), kb.intern("T"));
        let ctor = kb.alloc(Term::Fn {
            functor: concat,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(a, int), (b, int)]),
        });
        let body = kb.alloc(Term::Fn {
            functor: relation,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_elem((t, ctor), 1),
        });
        // ONE binder: a ∀ with none is malformed, and `extract_type` reads it as `Error`.
        let x = kb.intern("X");
        let x_var = kb.fresh_var(x);
        let binder = kb.alloc(Term::Var(Var::Global(x_var)));
        let binders = crate::kb::load::build_value_list(&mut kb, vec![Value::term(binder)]);
        let context = crate::kb::load::build_value_list(&mut kb, Vec::new());
        let poly = Value::Node(kb.make_poly_type_occ(
            binders,
            context,
            TypeChild::Interned(body),
            empty_span(),
            None,
        ));
        let concat_slot = TYPE_CTORS
            .iter()
            .position(|c| c.qn == "anthill.prelude.Concat")
            .expect("`Concat` is in the reduction family");
        assert!(
            type_mentions_sort(&kb, &poly, concat),
            "the loud-refusal guard must see a `Concat` under a ∀"
        );
        assert!(
            return_reducible_ctors(&kb, &poly)[concat_slot],
            "the reduction gate must flag a `Concat` under a ∀"
        );
        // CONTROL: the same body with no ∀ around it — both walks always saw this.
        assert!(type_mentions_sort(&kb, &Value::term(body), concat));
        assert!(return_reducible_ctors(&kb, &Value::term(body))[concat_slot]);
    }
}

/// `projection_type_error`'s `#[track_caller]` — WI-510's construction-site origin must name
/// the CALLER of the helper, which is the whole reason the attribute exists.
#[cfg(test)]
mod projection_error_origin_test {
    //! THE CONTROL IS THE ATTRIBUTE'S PLACEMENT. From WI-20260909-S8CBV until the fix beside
    //! this test, the attribute (and its doc) sat on `delta_failure_text`, a function
    //! inserted between them and `projection_type_error`; with it there, the site below is
    //! `kb/typing/projection.rs` — the helper's own line — and the assertion fails, MEASURED.
    //! The site is a debugging origin, rendered only under `ANTHILL_DIAG_ORIGIN`, so no
    //! verdict or message moves either way; `wi510_typeerror_origin_test`'s rows pass both
    //! ways by design (they ask only that the site is in the typer's source).
    use super::super::{projection_type_error, TypeError, TypeErrorContext};
    use crate::kb::KnowledgeBase;

    #[test]
    fn a_projection_error_is_traced_to_the_code_that_raised_it() {
        let mut kb = KnowledgeBase::new();
        let op_name = kb.intern("f");
        let err = projection_type_error(
            &TypeErrorContext::OperationEffects { op_name },
            None,
            "a projection that cannot be eliminated",
        );
        let TypeError::Other { site, .. } = err else {
            panic!("`projection_type_error` builds a `TypeError::Other`, got {err:?}");
        };
        let file = site.file().replace('\\', "/");
        assert!(
            file.ends_with("kb/typing/tests.rs"),
            "the origin must be this call, not the helper: got {}:{}",
            file,
            site.line(),
        );
    }
}

/// WI-20261011-S8CYD — THE QUALIFIED TEXT OF A TYPE LEAVES NO CHILD OUT.
#[cfg(test)]
mod s8cyd_qualified_text_test {
    //! A proof record is named by [`super::super::type_qualified_text`], the diagnostic's
    //! walk in a third spelling. A diagnostic may leave a child of a type out — the two
    //! types it shows side by side are told apart some other way, or a note says they
    //! are not — and a NAME may not: two types that differ in that child would be one
    //! record. Three forms of the walk leave one out, and the name's spelling writes each
    //! in full (/code-review found the first; the other two were read off the walk):
    //!
    //! * an ARROW's effect row (`param -> result`);
    //! * a GUARDED effect atom's guard (its label alone);
    //! * a RIGID PROJECTION's `sort` (`var.member`).
    //!
    //! EACH ROW ASSERTS ITS CONTROL: the diagnostic's text of the two types is ONE text —
    //! that is the walk leaving the child out — and the qualified text is two.
    //!
    //! BACKED OUT, measured 2026-10-11, each on the tree as delivered
    //! (`docs/measurements/test-infrastructure/proof-record-names-2026-10-11.txt` §5):
    //! the arrow written without its row — the arrow row FAILS; the guarded atom written
    //! by its label — the atom row FAILS; the rigid projection written `var.member` —
    //! the projection row FAILS. Each fails alone.
    //!
    //! The terms are built by hand, because the last two shapes are the typer's and no
    //! stored spec has been seen to hold one: a provision cannot be written at them.
    use super::super::{type_display_name, type_qualified_text};
    use crate::kb::term::{Term, TermId};
    use crate::kb::term_view::ViewItem;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;
    use smallvec::SmallVec;

    fn application(kb: &mut KnowledgeBase, functor: &str, named: &[(&str, TermId)]) -> TermId {
        let functor = kb
            .try_resolve_symbol(functor)
            .unwrap_or_else(|| panic!("`{functor}` is declared"));
        let named_args = named.iter().map(|(key, value)| (kb.intern(key), *value)).collect();
        kb.alloc(Term::Fn {
            functor,
            pos_args: SmallVec::new(),
            named_args,
        })
    }

    fn sort(kb: &mut KnowledgeBase, name: &str) -> TermId {
        let symbol = kb
            .try_resolve_symbol(name)
            .unwrap_or_else(|| panic!("`{name}` is declared"));
        kb.make_sort_ref(symbol)
    }

    /// The two texts of each of `a` and `b`: a reader's must be ONE, a name's two.
    fn one_text_for_a_reader_and_two_for_a_name(kb: &KnowledgeBase, a: TermId, b: TermId) {
        assert_ne!(a, b, "the fixture: two types");
        assert_eq!(
            type_display_name(kb, a),
            type_display_name(kb, b),
            "the control: a diagnostic's text leaves out the child the two differ in"
        );
        let (name_a, name_b) = (
            type_qualified_text(kb, &ViewItem::Term(a)),
            type_qualified_text(kb, &ViewItem::Term(b)),
        );
        assert_ne!(name_a, name_b, "a name's text tells the two apart");
    }

    #[test]
    fn an_arrow_is_named_with_its_row() {
        let mut kb = load_stdlib(None);
        let int = sort(&mut kb, "anthill.prelude.Int64");
        let error = sort(&mut kb, "anthill.prelude.Error");
        let arrow = |kb: &mut KnowledgeBase, row: TermId| {
            let effects = application(
                kb,
                "anthill.prelude.TypeExtractor.EffectsRows",
                &[("effects_expr", row)],
            );
            application(
                kb,
                "anthill.prelude.TypeExtractor.Arrow",
                &[("param", int), ("result", int), ("effects", effects)],
            )
        };
        let pure_row = application(&mut kb, "anthill.prelude.EffectExpression.empty_row", &[]);
        let raising_row =
            application(&mut kb, "anthill.prelude.EffectExpression.present", &[("label", error)]);
        let (pure, raising) = (arrow(&mut kb, pure_row), arrow(&mut kb, raising_row));
        one_text_for_a_reader_and_two_for_a_name(&kb, pure, raising);
        assert_eq!(
            type_qualified_text(&kb, &ViewItem::Term(raising)),
            "anthill.prelude.Int64 -> anthill.prelude.Int64 @ {anthill.prelude.Error}"
        );
    }

    #[test]
    fn a_guarded_effect_atom_is_named_with_its_guard() {
        let mut kb = load_stdlib(None);
        let error = sort(&mut kb, "anthill.prelude.Error");
        let int = sort(&mut kb, "anthill.prelude.Int64");
        let no_guard = kb.build_list(&[]);
        let a_guard = kb.build_list(&[int]);
        let guarded = |kb: &mut KnowledgeBase, guard: TermId| {
            application(
                kb,
                "anthill.prelude.EffectExpression.guarded",
                &[("label", error), ("guard", guard)],
            )
        };
        let (unguarded, held_by_a_guard) = (guarded(&mut kb, no_guard), guarded(&mut kb, a_guard));
        one_text_for_a_reader_and_two_for_a_name(&kb, unguarded, held_by_a_guard);
    }

    #[test]
    fn a_rigid_projection_is_named_with_its_sort() {
        let mut kb = load_stdlib(None);
        let var = sort(&mut kb, "anthill.prelude.Int64");
        let member = sort(&mut kb, "anthill.prelude.Bool");
        let projection = |kb: &mut KnowledgeBase, of: &str| {
            let of = sort(kb, of);
            application(
                kb,
                "anthill.prelude.TypeExtractor.RigidTypeProjection",
                &[("sort", of), ("var", var), ("member", member)],
            )
        };
        let (of_eq, of_partial_eq) = (
            projection(&mut kb, "anthill.prelude.Eq"),
            projection(&mut kb, "anthill.prelude.PartialEq"),
        );
        one_text_for_a_reader_and_two_for_a_name(&kb, of_eq, of_partial_eq);
    }
}

/// WI-20261011-7G99A — `Unit` is the tuple of no components: a diagnostic calls it
/// `Unit`, and the qualified text a proof record's name is made of keeps `()`, since a
/// sort declared at the top level as `Unit` is named `Unit` there.
#[cfg(test)]
mod wi_7g99a_unit_display_test {
    use super::super::*;
    use crate::kb::load::register_prelude;
    use crate::kb::term_view::ViewItem;

    #[test]
    fn the_empty_tuple_is_unit_to_a_reader_and_a_tuple_to_a_name() {
        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        let unit = kb.make_named_tuple_type(&[]);
        assert_eq!(type_display_name(&kb, unit), "Unit");
        assert_eq!(type_qualified_text(&kb, &ViewItem::Term(unit)), "()");
    }
}

#[cfg(test)]
mod deep_resolve_link_carrier_tests {
    //! `resolve_type_deep_value` over one chain `S ↦ U ↦ Buf`, the link `S ↦ U` on each carrier
    //! a variable rides, read from each carrier `S` itself rides, at the top and as a child.
    //!
    //! ── WHICH ROWS FAIL WHEN A PART IS BACKED OUT (measured 2026-11-11) ──────
    //!
    //! 1. THE TOP-LEVEL ARM (`walk_var_chain` replaced by the two arms as they were: an occurrence
    //!    variable at the top left alone, a `Value::Var` walked one binding at a time): 3 FAIL —
    //!    [`a_link_is_followed_to_the_binding_on_every_carrier`],
    //!    [`a_child_linked_to_a_type_that_holds_a_value_reads_that_type`], and
    //!    [`a_cycle_of_links_ends_at_one_of_its_variables`], which overflows the stack.
    //! 2. THE CHILD ARM (a bound variable child read as the term its binding denotes, then walked
    //!    as a term): 1 FAILS, [`a_child_linked_to_a_type_that_holds_a_value_reads_that_type`].
    //! 3. THE SPLICE'S OPEN END (held as an interned `Term::Var`): 1 FAILS,
    //!    [`an_open_chain_end_off_the_term_carrier_interns_no_variable`].
    //! 4. THE EXPANSION GUARD (`DeepWalk::expanding`, a variable met again while its binding is
    //!    walked): [`a_binding_that_holds_its_own_variable_is_walked_once`] overflows the stack, and
    //!    so did three programs whose σ the unifier left cyclic — RDNS4's cyclic row and two
    //!    `d-mutual-callbacks` programs (`first=x,second=list-y,passed=let`,
    //!    `first=list-x,second=list-y,passed=let`): the child arm follows a binding off the term
    //!    carrier, which the term walk never entered. Since WI-20261003-KQ6DG those programs are
    //!    refused at the argument that closes the cycle, and the row here is the guard's witness.
    //!
    //! [`a_link_off_the_term_carrier_interns_no_variable`] passes under parts 2 and 3; under part 1
    //! the cycle row aborts the binary before its verdict is seen. Over the whole workspace with
    //! all three backed out, every integration binary passes: no program reaches these readers on
    //! these carriers today, and these rows are their witnesses.
    use super::super::{
        make_arrow_value, resolve_type_deep_value, value_vars_all_walk_local,
        views_structurally_equal,
    };
    use crate::eval::value::Value;
    use crate::kb::subst::Substitution;
    use crate::kb::term::{Term, TermId, Var, VarId};
    use crate::kb::node_occurrence::{TypeChild, TypeNode};
    use crate::kb::KnowledgeBase;
    use crate::span::{SourceId, SourceSpan};
    use smallvec::SmallVec;

    #[derive(Clone, Copy, Debug)]
    enum On {
        Term,
        Var,
        Node,
    }
    const ALL: [On; 3] = [On::Term, On::Var, On::Node];

    fn span() -> SourceSpan {
        SourceSpan::new(SourceId::from_raw(0), 0, 0)
    }

    fn carried(kb: &mut KnowledgeBase, v: VarId, on: On) -> Value {
        match on {
            On::Term => Value::term(kb.alloc(Term::Var(Var::Global(v)))),
            On::Var => Value::Var(Var::Global(v)),
            On::Node => Value::Node(kb.make_type_var_occ(Var::Global(v), span(), None)),
        }
    }

    fn chain(kb: &mut KnowledgeBase, link: On) -> (VarId, TermId, Substitution) {
        let s = kb.intern("S");
        let s = kb.fresh_var(s);
        let u = kb.intern("U");
        let u = kb.fresh_var(u);
        let buf = kb.intern("Buf");
        let buf = kb.alloc(Term::Ref(buf));
        let mut subst = Substitution::new();
        let l = carried(kb, u, link);
        subst.bind_value(kb, s, l);
        subst.bind_term(kb, u, buf);
        (s, buf, subst)
    }

    #[test]
    fn a_link_is_followed_to_the_binding_on_every_carrier() {
        let mut failed = Vec::new();
        for link in ALL {
            for start in ALL {
                let mut kb = KnowledgeBase::new();
                let (s, buf, subst) = chain(&mut kb, link);
                let at = carried(&mut kb, s, start);
                let read = resolve_type_deep_value(&mut kb, &subst, &at);
                if !views_structurally_equal(&kb, &read, &Value::term(buf)) {
                    failed.push(format!("link {link:?}, start {start:?}: {read:?}"));
                }
                // As a child: `F(t: S)` on the term carrier, `(S) -> S` on the occurrence one.
                let functor = kb.intern("F");
                let t = kb.intern("t");
                if let Value::Term { id, .. } = carried(&mut kb, s, On::Term) {
                    let app = kb.alloc(Term::Fn {
                        functor,
                        pos_args: SmallVec::new(),
                        named_args: SmallVec::from_elem((t, id), 1),
                    });
                    let want = kb.alloc(Term::Fn {
                        functor,
                        pos_args: SmallVec::new(),
                        named_args: SmallVec::from_elem((t, buf), 1),
                    });
                    let read = resolve_type_deep_value(&mut kb, &subst, &Value::term(app));
                    if !views_structurally_equal(&kb, &read, &Value::term(want)) {
                        failed.push(format!("link {link:?}, in a term: {read:?}"));
                    }
                }
                // `(S) -> S` reads `(Buf) -> Buf`: both children `Buf`, and no variable left
                // anywhere in it (`u32::MAX` admits none).
                let arrow = make_arrow_value(&mut kb, &at, &at, &[], &[], span(), None);
                let read = resolve_type_deep_value(&mut kb, &subst, &arrow);
                let children_buf = match &read {
                    Value::Node(occ) => matches!(
                        occ.as_type(),
                        Some(TypeNode::Arrow {
                            param: TypeChild::Interned(p),
                            result: TypeChild::Interned(r),
                            ..
                        }) if *p == buf && *r == buf
                    ),
                    _ => false,
                };
                if !children_buf || !value_vars_all_walk_local(&kb, &read, u32::MAX) {
                    failed.push(format!("link {link:?}, start {start:?}, in an arrow: {read:?}"));
                }
            }
        }
        assert!(failed.is_empty(), "{}", failed.join("\n"));
    }

    /// A variable CHILD read through the same chain, to a type that holds a value and so rides
    /// the occurrence carrier: `(S) -> S`, `S ↦ U`, `U ↦ Buf[N = 3]`. The child arm read a bound
    /// child as the term its binding denotes and walked that term, which stops at a binding off
    /// the term carrier: the link `S ↦ U` on the occurrence or value carrier read `U`.
    #[test]
    fn a_child_linked_to_a_type_that_holds_a_value_reads_that_type() {
        use crate::kb::node_occurrence::{Expr, NodeOccurrence};
        use crate::kb::term::Literal;
        let mut failed = Vec::new();
        for link in ALL {
            let mut kb = KnowledgeBase::new();
            let (s, buf, mut subst) = chain(&mut kb, link);
            let u = kb
                .value_global_var(subst.resolve_as_value(s).expect("bound"))
                .expect("a link");
            let three = NodeOccurrence::new_expr(Expr::Const(Literal::Int(3)), span(), None);
            let denoted = kb.make_denoted_occ(three, span(), None);
            let n = kb.intern("N");
            let holding = kb.make_parameterized_occ(
                TypeChild::Interned(buf),
                vec![(n, TypeChild::Node(denoted))],
                span(),
                None,
            );
            subst.bindings.insert(u, Value::Node(std::rc::Rc::clone(&holding)));
            let at = carried(&mut kb, s, On::Node);
            let arrow = make_arrow_value(&mut kb, &at, &at, &[], &[], span(), None);
            let read = resolve_type_deep_value(&mut kb, &subst, &arrow);
            let param = match &read {
                Value::Node(occ) => match occ.as_type() {
                    Some(TypeNode::Arrow { param, .. }) => Some(param.clone()),
                    _ => None,
                },
                _ => None,
            };
            // `Buf[N = 3]`: the parameterized type over `Buf`, with its `N`.
            let reads_holding = match &param {
                Some(TypeChild::Node(p)) => matches!(
                    p.as_type(),
                    Some(TypeNode::Parameterized { base: TypeChild::Interned(b), bindings })
                        if *b == buf && bindings.iter().any(|(k, _)| *k == n)
                ),
                _ => false,
            };
            if !reads_holding {
                failed.push(format!("link {link:?}: param {param:?}"));
            }
        }
        assert!(failed.is_empty(), "{}", failed.join("\n"));
    }

    /// A link onto an occurrence variable, or a `Value::Var` one, is read without interning a
    /// variable: the read went through a `Term::Var` of the chain's end, one per read.
    #[test]
    fn a_link_off_the_term_carrier_interns_no_variable() {
        for link in [On::Var, On::Node] {
            for start in ALL {
                let mut kb = KnowledgeBase::new();
                let (s, _, subst) = chain(&mut kb, link);
                let at = carried(&mut kb, s, start);
                let interned = kb.interned_global_var_count();
                resolve_type_deep_value(&mut kb, &subst, &at);
                assert_eq!(
                    kb.interned_global_var_count(),
                    interned,
                    "link {link:?}, start {start:?}: the read interned a variable"
                );
            }
        }
    }

    /// A chain that ends at an UNBOUND variable off the term carrier — `S ↦ U`, `U` open — read
    /// from the term `S` answers `U` and interns nothing: the splice held the end as a
    /// `Term::Var`, a per-site variable entering the hash-consed store. Read from the term spine
    /// `F(t: S)` it answers `F(t: U)`, which as a term interns `U`, as any term over it does.
    #[test]
    fn an_open_chain_end_off_the_term_carrier_interns_no_variable() {
        for link in [On::Var, On::Node] {
            let mut kb = KnowledgeBase::new();
            let s = kb.intern("S");
            let s = kb.fresh_var(s);
            let u = kb.intern("U");
            let u = kb.fresh_var(u);
            let mut subst = Substitution::new();
            let l = carried(&mut kb, u, link);
            subst.bind_value(&kb, s, l);
            let at = carried(&mut kb, s, On::Term);
            let Value::Term { id: ts, .. } = at else { unreachable!() };
            let functor = kb.intern("F");
            let t = kb.intern("t");
            let app = kb.alloc(Term::Fn {
                functor,
                pos_args: SmallVec::new(),
                named_args: SmallVec::from_elem((t, ts), 1),
            });
            let interned = kb.interned_global_var_count();
            let read = resolve_type_deep_value(&mut kb, &subst, &at);
            assert_eq!(kb.value_global_var(&read), Some(u), "link {link:?}: {read:?}");
            assert_eq!(
                kb.interned_global_var_count(),
                interned,
                "link {link:?}: the read interned the chain's end"
            );
            let tu = kb.alloc(Term::Var(Var::Global(u)));
            let want = kb.alloc(Term::Fn {
                functor,
                pos_args: SmallVec::new(),
                named_args: SmallVec::from_elem((t, tu), 1),
            });
            let read = resolve_type_deep_value(&mut kb, &subst, &Value::term(app));
            assert!(
                views_structurally_equal(&kb, &read, &Value::term(want)),
                "link {link:?}, in a term: {read:?}"
            );
        }
    }

    /// A binding that holds its own variable — `S ↦ F[T = S]` on the occurrence carrier — is
    /// walked once: the inner `S` answers itself, and the walk does not overflow the stack.
    #[test]
    fn a_binding_that_holds_its_own_variable_is_walked_once() {
        let mut kb = KnowledgeBase::new();
        let s = kb.intern("S");
        let s = kb.fresh_var(s);
        let f = kb.intern("F");
        let f = kb.alloc(Term::Ref(f));
        let t = kb.intern("T");
        let inner = kb.make_type_var_occ(Var::Global(s), span(), None);
        let holds = kb.make_parameterized_occ(
            TypeChild::Interned(f),
            vec![(t, TypeChild::Node(inner))],
            span(),
            None,
        );
        let mut subst = Substitution::new();
        subst.bind_value(&kb, s, Value::Node(holds));
        let at = carried(&mut kb, s, On::Node);
        let read = resolve_type_deep_value(&mut kb, &subst, &at);
        let inner_is_s = match &read {
            Value::Node(occ) => match occ.as_type() {
                Some(TypeNode::Parameterized { bindings, .. }) => matches!(
                    bindings.first().map(|(_, c)| c),
                    Some(TypeChild::Node(c))
                        if matches!(c.as_type(), Some(TypeNode::Var(Var::Global(v))) if *v == s)
                ),
                _ => false,
            },
            _ => false,
        };
        assert!(inner_is_s, "`F[T = S]`, the inner `S` left as itself: {read:?}");
    }

    /// `S ↦ U ↦ S` ends at a variable of the cycle, on every pair of carriers, and does not
    /// overflow the stack.
    #[test]
    fn a_cycle_of_links_ends_at_one_of_its_variables() {
        for first in ALL {
            for second in ALL {
                let mut kb = KnowledgeBase::new();
                let s = kb.intern("S");
                let s = kb.fresh_var(s);
                let u = kb.intern("U");
                let u = kb.fresh_var(u);
                let mut subst = Substitution::new();
                let to_u = carried(&mut kb, u, first);
                let to_s = carried(&mut kb, s, second);
                subst.bind_value(&kb, s, to_u);
                subst.bind_value(&kb, u, to_s);
                let at = carried(&mut kb, s, On::Var);
                let read = resolve_type_deep_value(&mut kb, &subst, &at);
                let end = kb.value_global_var(&read);
                assert!(
                    end == Some(s) || end == Some(u),
                    "links {first:?}, {second:?}: {read:?}"
                );
            }
        }
    }
}

mod occurs_through_sigma_tests {
    //! `bind_resolved`'s occurs check over σ ([`super::super::occurs_through`]): a variable
    //! held in the value through the binding of another, on every carrier the other rides; a
    //! bare head naming a sort parameter, read as its variable inside a binding; a σ that
    //! already holds a cycle, read to an end; and a variable met against itself on another
    //! carrier, which binds nothing.
    //!
    //! ── WHICH ROWS FAIL WHEN A PART IS BACKED OUT (measured 2026-11-11) ──────
    //!
    //! 1. THROUGH σ (`bind_resolved` asking the occurs check as written): 2 FAIL —
    //!    [`a_variable_held_through_another_binding_is_refused_and_recorded`] and
    //!    [`a_parameter_named_in_a_binding_is_read_as_its_variable`].
    //! 2. A VARIABLE AGAINST ITSELF BINDING NOTHING (the identity test in `bind_resolved`): 1
    //!    FAILS, [`a_variable_against_itself_on_any_carrier_binds_nothing`]; with the test on the
    //!    variable as handed alone, not on its links' end, the same row fails on its linked half,
    //!    on every carrier.
    //! 3. EACH BINDING READ ONCE (`occurs_through`'s `read`):
    //!    [`a_sigma_already_holding_a_cycle_is_read_to_an_end`] overflows the stack.
    //! 4. `map_held_arrows_on`'s `entered` (WI-20260820-RDNS4 part 5):
    //!    [`held_arrows_walk_a_cycle_once`] overflows the stack.
    //!
    //! [`a_variable_held_through_an_acyclic_binding_binds`] passes under every part. Each row was
    //! run alone, an overflow aborting the binary.
    use super::super::{bind_resolved, make_arrow_value, map_held_arrows, resolve_sort_alias};
    use crate::eval::value::Value;
    use crate::intern::Symbol;
    use crate::kb::load::{self, NullResolver};
    use crate::kb::subst::Substitution;
    use crate::kb::term::{Term, TermId, Var, VarId};
    use crate::kb::KnowledgeBase;
    use crate::span::{SourceId, SourceSpan};
    use smallvec::SmallVec;

    const SRC: &str = r#"
namespace kq6dgu
  sort Box[T]
    entity box(v: T)
  end
  sort Opt[T]
    entity none
    entity some(value: T)
  end
end
"#;

    fn kb() -> KnowledgeBase {
        let parsed = crate::parse::parse(SRC).expect("parse");
        let mut kb = KnowledgeBase::new();
        if let Err(errs) = load::load_all(&mut kb, &[&parsed], &NullResolver) {
            panic!(
                "fixture must load:\n{}",
                errs.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n")
            );
        }
        kb
    }

    fn span() -> SourceSpan {
        SourceSpan::new(SourceId::from_raw(0), 0, 0)
    }

    fn var(kb: &mut KnowledgeBase, name: &str) -> VarId {
        let name = kb.intern(name);
        kb.fresh_var(name)
    }

    /// `Opt[T = leaf]`.
    fn opt_of(kb: &mut KnowledgeBase, leaf: TermId) -> TermId {
        let opt = kb.resolve_symbol("kq6dgu.Opt");
        let t = kb.resolve_symbol("kq6dgu.Opt.T");
        kb.alloc(Term::Fn {
            functor: opt,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_elem((t, leaf), 1),
        })
    }

    fn var_term(kb: &mut KnowledgeBase, v: VarId) -> TermId {
        kb.alloc(Term::Var(Var::Global(v)))
    }

    #[derive(Clone, Copy, Debug)]
    enum On {
        Term,
        Var,
        Node,
    }
    const ALL: [On; 3] = [On::Term, On::Var, On::Node];

    fn carried(kb: &mut KnowledgeBase, v: VarId, on: On) -> Value {
        match on {
            On::Term => Value::term(var_term(kb, v)),
            On::Var => Value::Var(Var::Global(v)),
            On::Node => Value::Node(kb.make_type_var_occ(Var::Global(v), span(), None)),
        }
    }

    /// `?b ↦ Opt[T = ?a]`: `(?b) -> ?b` holds no `?a` as written, and is `?a` inside itself once
    /// `?b` is read. Binding `?a` to it is refused, binds nothing, and is recorded, wherever `?b`
    /// rides in it.
    #[test]
    fn a_variable_held_through_another_binding_is_refused_and_recorded() {
        let mut failed = Vec::new();
        for on in ALL {
            let mut kb = kb();
            let (a, b) = (var(&mut kb, "a"), var(&mut kb, "b"));
            let mut subst = Substitution::new();
            let at = var_term(&mut kb, a);
            let opt_a = opt_of(&mut kb, at);
            subst.bind_term(&kb, b, opt_a);
            let held = carried(&mut kb, b, on);
            let arrow = make_arrow_value(&mut kb, &held, &held, &[], &[], span(), None);
            let bound = bind_resolved(&mut kb, &mut subst, a, arrow);
            let recorded = subst.occurs_refusals.iter().map(|(v, _)| *v).collect::<Vec<_>>();
            if bound || subst.resolve_as_value(a).is_some() || recorded != [a] {
                failed.push(format!("{on:?}: bound {bound}, recorded {recorded:?}"));
            }
        }
        assert!(failed.is_empty(), "{}", failed.join("\n"));
    }

    /// CONTROL — the same shape with no way back: `?b ↦ Opt[T = Box]` binds `?a`. Passes either
    /// way.
    #[test]
    fn a_variable_held_through_an_acyclic_binding_binds() {
        let mut kb = kb();
        let (a, b) = (var(&mut kb, "a"), var(&mut kb, "b"));
        let boxed = kb.resolve_symbol("kq6dgu.Box");
        let boxed = kb.alloc(Term::Ref(boxed));
        let opt_box = opt_of(&mut kb, boxed);
        let mut subst = Substitution::new();
        subst.bind_term(&kb, b, opt_box);
        let held = carried(&mut kb, b, On::Var);
        let arrow = make_arrow_value(&mut kb, &held, &held, &[], &[], span(), None);
        assert!(bind_resolved(&mut kb, &mut subst, a, arrow));
        assert!(subst.resolve_as_value(a).is_some() && subst.occurs_refusals.is_empty());
    }

    /// A written `T` inside `sort Box[T]` lowers to `Ref(Box.T)`, which σ reads as the
    /// parameter's variable: `?w ↦ Opt[T = Ref(Box.T)]`, so binding that variable to `Opt[T =
    /// ?w]` closes a cycle through the alias.
    #[test]
    fn a_parameter_named_in_a_binding_is_read_as_its_variable() {
        let mut kb = kb();
        let t_sym: Symbol = kb.resolve_symbol("kq6dgu.Box.T");
        let alias = resolve_sort_alias(&kb, t_sym).expect("a sort parameter has a SortAlias");
        let Term::Var(Var::Global(t_var)) = *kb.get_term(alias) else {
            panic!("`Box.T`'s alias is not a flex variable");
        };
        let w = var(&mut kb, "w");
        let named = kb.alloc(Term::Ref(t_sym));
        let opt_t = opt_of(&mut kb, named);
        let mut subst = Substitution::new();
        subst.bind_term(&kb, w, opt_t);
        let at_w = var_term(&mut kb, w);
        let opt_w = opt_of(&mut kb, at_w);
        assert!(!bind_resolved(&mut kb, &mut subst, t_var, Value::term(opt_w)));
        assert!(subst.resolve_as_value(t_var).is_none());
    }

    /// A σ bound by hand around the check may already hold a cycle (`?b ↦ Opt[T = ?c]`, `?c ↦
    /// Opt[T = ?b]`): each variable's binding is read once, and binding `?a`, which is in no
    /// cycle, to `Opt[T = ?b]` binds.
    #[test]
    fn a_sigma_already_holding_a_cycle_is_read_to_an_end() {
        let mut kb = kb();
        let (a, b, c) = (var(&mut kb, "a"), var(&mut kb, "b"), var(&mut kb, "c"));
        let (bt, ct) = (var_term(&mut kb, b), var_term(&mut kb, c));
        let (opt_b, opt_c) = (opt_of(&mut kb, bt), opt_of(&mut kb, ct));
        let mut subst = Substitution::new();
        subst.bind_term(&kb, b, opt_c);
        subst.bind_term(&kb, c, opt_b);
        assert!(bind_resolved(&mut kb, &mut subst, a, Value::term(opt_b)));
    }

    /// A variable against itself on another carrier — the identity fast-path of `unify_types`
    /// compares carriers — binds nothing, agrees, and records no refusal; so does a variable
    /// whose links end at it, which a caller handing an unwalked value may pass.
    #[test]
    fn a_variable_against_itself_on_any_carrier_binds_nothing() {
        let mut failed = Vec::new();
        for on in ALL {
            let mut kb = kb();
            let a = var(&mut kb, "a");
            let mut subst = Substitution::new();
            let itself = carried(&mut kb, a, on);
            let agreed = bind_resolved(&mut kb, &mut subst, a, itself);
            if !agreed || subst.resolve_as_value(a).is_some() || !subst.occurs_refusals.is_empty() {
                failed.push(format!("{on:?}: agreed {agreed}, refusals {:?}", subst.occurs_refusals));
            }
            // And an unwalked variable whose links end at `a`: `?w ↦ a`, on this carrier.
            let w = var(&mut kb, "w");
            let link = carried(&mut kb, a, on);
            subst.bind_value(&kb, w, link);
            let linked = bind_resolved(&mut kb, &mut subst, a, Value::Var(Var::Global(w)));
            if !linked || subst.resolve_as_value(a).is_some() || !subst.occurs_refusals.is_empty() {
                failed.push(format!("{on:?} through a link: agreed {linked}"));
            }
        }
        assert!(failed.is_empty(), "{}", failed.join("\n"));
    }

    /// `map_held_arrows` over a σ holding a cycle bound by hand (`?a ↦ Opt[T = ?b]`, `?b ↦ Opt[T
    /// = ?a]`) reads each variable once on a path and ends. The unifier no longer leaves such a
    /// σ, so no program reaches the guard: this row is its witness (WI-20260820-RDNS4 part 5).
    #[test]
    fn held_arrows_walk_a_cycle_once() {
        let mut kb = kb();
        let (a, b) = (var(&mut kb, "a"), var(&mut kb, "b"));
        let (at, bt) = (var_term(&mut kb, a), var_term(&mut kb, b));
        let (opt_a, opt_b) = (opt_of(&mut kb, at), opt_of(&mut kb, bt));
        let mut subst = Substitution::new();
        subst.bind_term(&kb, a, opt_b);
        subst.bind_term(&kb, b, opt_a);
        let mut visited = 0;
        let out = map_held_arrows(&mut kb, &subst, &Value::term(at), None, true, &mut |_, _, _| {
            visited += 1;
            None
        });
        assert!(out.is_none() && visited == 0, "no arrow in it: {out:?}, {visited}");
    }
}

mod wi_0h36m_no_term_form_tests {
    //! WI-20261221-0H36M: an occurrence with no term form, read where a term is asked for.
    //! `occurrence_to_term` reified one to `⊥` in a release build and asserted in a debug
    //! one. The readers of a value a program writes, or σ splices in, now ask
    //! `try_occurrence_to_term` and answer in their own channel, and that variant is total
    //! over a pattern; the typer's reader of a pattern's annotation, which has a term form by
    //! its producers, panics naming that.
    //! No program was found to reach any of them with one (MEASURED 2026-12-22: an `if` in an
    //! effect's guard is refused at its comparison; a `lambda` passed where a guard calls the
    //! parameter loads and reads its guard), so these drive the readers with the one such
    //! occurrence a program does make, a `lambda` body.
    //!
    //! ── WHICH ROWS FAIL WHEN THE CHANGE IS BACKED OUT (measured 2026-12-22) ──────
    //!
    //! With `node_occurrence.rs` and `typing/effects.rs` as they were,
    //! [`an_unreadable_guard_is_not_read_as_one_that_holds`],
    //! [`a_pattern_with_a_sub_pattern_of_no_term_form_has_none`],
    //! [`a_pattern_with_an_annotation_of_no_term_form_has_none`] and
    //! [`the_typer_refuses_an_annotation_of_no_term_form_naming_its_producers`] fail — the
    //! first three on the debug assertion (a release build, by reading the code, read the
    //! guard as `:- true` and put `⊥` in the pattern), the fourth on its message. The two
    //! controls pass either way, by design.
    use super::super::guard_conjuncts;
    use crate::eval::value::Value;
    use crate::kb::node_occurrence::{
        pattern_annotation_value, reassemble_pattern_subpatterns, try_occurrence_to_term,
        with_pattern_annotation, Expr, NodeOccurrence,
    };
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;
    use std::rc::Rc;

    const SRC: &str = r#"
namespace wi0h36m.noterm
  import anthill.prelude.{Int64, List, Option}
  import anthill.prelude.List.{cons, nil}
  import anthill.prelude.Option.{some, none}
  operation f() -> (x: Int64) -> Int64 = lambda (x: Int64) -> x
  operation xs() -> List[T = Int64] = cons(1, cons(2, nil()))
  operation l() -> Int64
    = let x: Int64 = 1
      x
  operation m(o: Option[T = Int64]) -> Int64 =
    match o case some(y) -> y case none() -> 0
end
"#;

    fn body(kb: &KnowledgeBase, qn: &str) -> Rc<NodeOccurrence> {
        let sym = kb
            .try_resolve_symbol(qn)
            .unwrap_or_else(|| panic!("{qn} not resolved"));
        Rc::clone(
            kb.op_body_node(sym)
                .unwrap_or_else(|| panic!("{qn} has no body")),
        )
    }

    fn lambda(kb: &KnowledgeBase) -> Rc<NodeOccurrence> {
        let occ = body(kb, "wi0h36m.noterm.f");
        assert!(
            matches!(occ.as_expr(), Some(Expr::Lambda { .. })),
            "the fixture's `f` must be a lambda, got {:?}",
            occ.as_expr()
        );
        occ
    }

    fn let_pattern(kb: &KnowledgeBase) -> Rc<NodeOccurrence> {
        match body(kb, "wi0h36m.noterm.l").as_expr() {
            Some(Expr::Let { pattern, .. }) => Rc::clone(pattern),
            other => panic!("the fixture's `l` must be a let, got {other:?}"),
        }
    }

    /// `some(y)`, the first branch's pattern of `m`.
    fn some_pattern(kb: &KnowledgeBase) -> Rc<NodeOccurrence> {
        match body(kb, "wi0h36m.noterm.m").as_expr() {
            Some(Expr::Match { branches, .. }) => Rc::clone(&branches[0].pattern),
            other => panic!("the fixture's `m` must be a match, got {other:?}"),
        }
    }

    /// A guard read as no conjunct at all is `:- true`, which holds wherever it is asked:
    /// a guarded element of an operation's row would admit any effect of its label.
    #[test]
    fn an_unreadable_guard_is_not_read_as_one_that_holds() {
        let mut kb = load_stdlib(Some(SRC));
        let guard = Value::Node(lambda(&kb));
        let read = guard_conjuncts(&mut kb, &guard);
        assert!(
            read.is_none(),
            "a guard with no term form must not be read: {read:?}"
        );
    }

    /// CONTROL: a guard on the same carrier with a term form is read, element by element.
    #[test]
    fn a_guard_with_a_term_form_is_read() {
        let mut kb = load_stdlib(Some(SRC));
        let guard = Value::Node(body(&kb, "wi0h36m.noterm.xs"));
        let read = guard_conjuncts(&mut kb, &guard).expect("a list with a term form is read");
        assert_eq!(read.len(), 2, "{read:?}");
    }

    /// `try_occurrence_to_term` is total over a pattern's children too: a sub-pattern with no
    /// term form — σ splices a bound value into an Expr-kind one — makes the pattern have
    /// none, as for any other occurrence.
    #[test]
    fn a_pattern_with_a_sub_pattern_of_no_term_form_has_none() {
        let mut kb = load_stdlib(Some(SRC));
        let rebuilt = reassemble_pattern_subpatterns(&some_pattern(&kb), &[lambda(&kb)]);
        assert_eq!(try_occurrence_to_term(&mut kb, &rebuilt), None);
    }

    /// And an annotation with no term form, which no program was found to write: the reifier
    /// answers for it as for any part of the pattern.
    #[test]
    fn a_pattern_with_an_annotation_of_no_term_form_has_none() {
        let mut kb = load_stdlib(Some(SRC));
        let annotated = with_pattern_annotation(&let_pattern(&kb), lambda(&kb));
        assert_eq!(try_occurrence_to_term(&mut kb, &annotated), None);
    }

    /// CONTROL: the patterns as written have a term form.
    #[test]
    fn written_patterns_have_a_term_form() {
        let mut kb = load_stdlib(Some(SRC));
        for pattern in [some_pattern(&kb), let_pattern(&kb)] {
            assert!(
                try_occurrence_to_term(&mut kb, &pattern).is_some(),
                "{pattern:?}"
            );
        }
    }

    /// An annotation has a term form by its producers; one without is refused by the typer's
    /// reader, naming that — not typed at `⊥`.
    #[test]
    #[should_panic(expected = "a pattern's annotation has no term form")]
    fn the_typer_refuses_an_annotation_of_no_term_form_naming_its_producers() {
        let mut kb = load_stdlib(Some(SRC));
        let annotated = with_pattern_annotation(&let_pattern(&kb), lambda(&kb));
        let ann = Rc::clone(annotated.pattern_type_ann().expect("annotated above"));
        let _ = pattern_annotation_value(&mut kb, &ann);
    }
}

mod wi_0h36m_holder_read_at_two_types_tests {
    //! WI-20261221-0H36M: the body's record of a path's openings (`PathOpenings`) read one
    //! holder at two types. Two types the path is named at — the value's own and the one a `let`
    //! that writes its variable's type binds it at; the program rows are
    //! `wi_0h36m_annotated_alias_of_a_path_test`'s — are one value read twice, and admitted; two
    //! that are not both is a re-key that gave the path another value, a broken invariant, and a
    //! panic in every build, related types included. No program reaches that since
    //! `wrapped_arg_params` (HQH9K's part 11), so it is driven here.
    //!
    //! ── WHICH ROWS FAIL WHEN THE CHECK IS BACKED OUT (measured 2026-12-24) ──────
    //!
    //! With the second type admitted whatever the path is named at (`slot`'s check off), the
    //! three `should_panic` rows FAIL, none panicking; the control passes, by design. (Against
    //! `elaborate.rs` as at HEAD this module does not compile: `PathOpenings::aliased_at` is
    //! new.)
    use super::super::{open_existentials, PathOpenings, Recorded, ValuePath};
    use crate::eval::value::Value;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;
    use crate::span::{SourceId, SourceSpan};
    use std::collections::{HashMap, HashSet};

    fn sort(kb: &mut KnowledgeBase, name: &str) -> Value {
        let s = kb.try_resolve_symbol(name).expect("a stdlib sort");
        Value::term(kb.make_sort_ref(s))
    }

    /// Read the field `f` off the holder `h`, at `holder`, kept in `openings`.
    fn read(kb: &mut KnowledgeBase, openings: &PathOpenings, holder: &Value) {
        let segs = [kb.intern("h"), kb.intern("f")];
        let path = ValuePath::of(&segs).expect("a field's path");
        let field = sort(kb, "anthill.prelude.Int64");
        let _ = open_existentials(
            kb,
            HashMap::new(),
            &field,
            &HashSet::new(),
            &[],
            Some(path),
            Some(Recorded {
                openings,
                path,
                holder,
            }),
            SourceSpan::new(SourceId::from_raw(0), 0, 0),
            None,
        );
    }

    #[test]
    #[should_panic(
        expected = "which are not both types the path is named at: a re-key gave a path another value"
    )]
    fn a_holder_read_at_an_unrelated_type_is_a_broken_invariant() {
        let mut kb = load_stdlib(None);
        let openings = PathOpenings::default();
        let first = sort(&mut kb, "anthill.prelude.Int64");
        let other = sort(&mut kb, "anthill.prelude.String");
        read(&mut kb, &openings, &first);
        read(&mut kb, &openings, &other);
    }

    /// … and at a type its first conforms to, where no name of the path is bound at it: a sort
    /// beside its entity is a re-key too, unless a `let` names the path at it.
    #[test]
    #[should_panic(
        expected = "which are not both types the path is named at: a re-key gave a path another value"
    )]
    fn a_holder_read_at_a_related_type_no_name_is_bound_at_is_a_broken_invariant() {
        let mut kb = load_stdlib(None);
        let openings = PathOpenings::default();
        let entity_ty = sort(&mut kb, "anthill.prelude.Option.none");
        let sort_ty = sort(&mut kb, "anthill.prelude.Option");
        read(&mut kb, &openings, &entity_ty);
        read(&mut kb, &openings, &sort_ty);
    }

    /// … and where the path is named at ONE of them only — an unannotated `let t = k` names `k`
    /// at its own type, which admits no other (review: the first check took a named first
    /// opening for leave to read the holder at anything).
    #[test]
    #[should_panic(
        expected = "which are not both types the path is named at: a re-key gave a path another value"
    )]
    fn a_holder_named_at_its_own_type_only_is_read_at_no_other() {
        let mut kb = load_stdlib(None);
        let h = kb.intern("h");
        let openings = PathOpenings::default();
        let entity_ty = sort(&mut kb, "anthill.prelude.Option.none");
        let sort_ty = sort(&mut kb, "anthill.prelude.Option");
        openings.aliased_at(vec![h], &entity_ty);
        read(&mut kb, &openings, &entity_ty);
        read(&mut kb, &openings, &sort_ty);
    }

    /// THE CONTROL: the same two types, the path named at both — the value's own type and the
    /// one a `let` writes — in either order.
    #[test]
    fn a_holder_read_at_two_types_the_path_is_named_at_is_admitted() {
        let mut kb = load_stdlib(None);
        let h = kb.intern("h");
        let sort_ty = sort(&mut kb, "anthill.prelude.Option");
        let entity_ty = sort(&mut kb, "anthill.prelude.Option.none");
        for (first, second) in [(&sort_ty, &entity_ty), (&entity_ty, &sort_ty)] {
            let openings = PathOpenings::default();
            openings.aliased_at(vec![h], &entity_ty);
            openings.aliased_at(vec![h], &sort_ty);
            read(&mut kb, &openings, first);
            read(&mut kb, &openings, second);
        }
    }
}

/// WI-20261221-0H36M, the second part — the invariant `forwarded_rows_to_derive` refuses
/// where a row of a conditioned provision has no clause at its view: no condition of the
/// provision is filed at a view none of its rows carries. Every writer files a row's conditions
/// at the row's own view, so only a KB made by hand breaks it: here a condition of `W`'s `Eq` is
/// filed at `V`'s view, `Eq[T = D]`, which no row of `W` carries. The row it would
/// misread is `W`'s `Eq[T = C]`, derived from `Hash[T = C]` beside the conditioned `Eq[T =
/// Box[T = Int64]]` (the program rows, `wi_0h36m_forwarded_row_of_a_conditioned_pair_test`).
///
/// Backed out (MEASURED 2026-12-24): with `provides_index.rs` as at HEAD both rows FAIL at the
/// stop the pair-level reading made, the KB as loaded included; with that stop taken out, as in a
/// release build, both FAIL — no panic, and `W`'s `PartialEq[T = C]` reached through `Hash`
/// alone; with the invariant not checked, the `should_panic` row FAILS and the other passes.
mod wi_0h36m_condition_at_no_row_tests {
    use super::super::provides_index::{
        condition_rids_by_carrier, decoded_condition_row, forwarded_rows_to_derive, provides_rows,
        ConditionFactWriter,
    };
    use super::super::type_display_name_value;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;

    const PROGRAM: &str = "namespace wi_0h36m_norow
  import anthill.prelude.{Int64, Bool, Eq, Hash}
  sort C
    entity c(v: Int64)
  end
  sort Box
    sort T = ?
    entity box(v: T)
  end
  sort W
    provides Eq[T = Box[T = Int64], eq = W.eb] :- Eq[T = Int64]
    operation eb(x: Box[T = Int64], y: Box[T = Int64]) -> Bool = true
    provides Hash[T = C, hash = W.hc, eq = W.ec]
    operation hc(x: C) -> Int64 = 1
    operation ec(x: C, y: C) -> Bool = true
  end
  sort D
    entity d(v: Bool)
  end
  sort V
    provides Eq[T = D, eq = V.ev]
    operation ev(x: D, y: D) -> Bool = true
  end
end
";

    /// The KB, `W`'s condition of `Eq` filed again at `V`'s view of `Eq` when `orphan`.
    fn kb(orphan: bool) -> KnowledgeBase {
        let mut kb = load_stdlib(Some(PROGRAM));
        let w = kb.resolve_symbol("wi_0h36m_norow.W");
        let v = kb.resolve_symbol("wi_0h36m_norow.V");
        let eq = kb.canonical_sort_sym(kb.resolve_symbol("anthill.prelude.Eq"));
        let condition = condition_rids_by_carrier(&kb, w)
            .into_iter()
            .filter_map(|rid| decoded_condition_row(&kb, rid))
            .find(|(_, base, _)| kb.canonical_sort_sym(*base) == eq)
            .map(|(_, _, condition)| condition)
            .expect("`W`'s `Eq` is conditioned");
        if orphan {
            let view = provides_rows(&kb)
                .find(|r| {
                    kb.canonical_sort_sym(r.provider) == kb.canonical_sort_sym(v)
                        && kb.canonical_sort_sym(r.spec_base) == eq
                })
                .map(|r| r.spec_view)
                .expect("`V` provides `Eq`");
            ConditionFactWriter::resolve(&mut kb).assert_derived(&mut kb, w, view, &condition, 99);
        }
        kb
    }

    #[test]
    #[should_panic(expected = "a view none of its rows carries")]
    fn a_condition_at_a_view_no_row_carries_is_a_broken_invariant() {
        forwarded_rows_to_derive(&kb(true));
    }

    /// The KB as loaded: `W`'s `Eq[T = C]` has no clause at its view and no condition is filed
    /// anywhere but at `Eq[T = Box[T = Int64]]`, so the row is forwarded — and `W`'s
    /// `PartialEq[T = C]`, which `Hash`'s own forwarding to `PartialEq` gives it as well, is
    /// recorded as reached through `Eq` too, beside `Hash`. Nothing is left to derive.
    #[test]
    fn the_kb_as_loaded_forwards_the_row_and_derives_without_a_stop() {
        let kb = kb(false);
        let w = kb.canonical_sort_sym(kb.resolve_symbol("wi_0h36m_norow.W"));
        let partial_eq = kb.canonical_sort_sym(kb.resolve_symbol("anthill.prelude.PartialEq"));
        let at_c: Vec<(String, Vec<String>)> = provides_rows(&kb)
            .filter(|r| {
                kb.canonical_sort_sym(r.provider) == w
                    && kb.canonical_sort_sym(r.spec_base) == partial_eq
            })
            .map(|r| {
                let routes = kb.derived_provision_routes_of(r.rid);
                let routes = routes
                    .iter()
                    .map(|s| kb.qualified_name_of(*s).to_string())
                    .collect();
                (type_display_name_value(&kb, &r.spec_view), routes)
            })
            .filter(|(view, _)| view.contains("[T = C,"))
            .collect();
        assert!(
            matches!(at_c.as_slice(), [(_, routes)]
                if routes.iter().any(|r| r == "anthill.prelude.Eq")
                    && routes.iter().any(|r| r == "anthill.prelude.Hash")),
            "`W`'s one `PartialEq[T = C]`, reached through `Hash` and `Eq`: {at_c:?}"
        );
        assert!(forwarded_rows_to_derive(&kb).pending.is_empty());
    }
}

/// WI-20261221-0H36M, second part — a type σ splices an occurrence-carried binding into, under
/// a type occurrence, is placed as a child of it, or the walk panics in every build
/// (`result.rs` `rewrite_occ_deep`): its child form is the builders' (`entity_type_on_builders`),
/// and a spliced type none of them takes is a typer bug. It was a debug assertion, and a release
/// build kept the term walk's answer, the binding dropped. No program is known to reach it now:
/// the one found to, a type naming an unresolved name, is rebuilt as written
/// (`sort_application_value`; `wi_0h36m_unresolved_type_under_a_splice_test`). So the broken
/// state is built by hand here: `empty_row`, the closed empty row, applied to a binding — a form
/// no builder takes.
///
/// Back-out (MEASURED 2026-12-25): with the check off, as a release build was at HEAD, the
/// `should_panic` row fails — the walk answers, the term walk's `empty_row[T = ?a]` kept; as at
/// HEAD it fails too, at the old assertion's message. THE CONTROL, a sort's application, is
/// spliced either way.
mod wi_0h36m_spliced_type_child_tests {
    use super::super::result::walk_type_deep_value_g;
    use super::super::type_display_name_value;
    use crate::eval::value::Value;
    use crate::kb::effect_ctor::EffectCtor;
    use crate::kb::node_occurrence::{empty_span, NodeOccurrence, TypeChild, TypeNode};
    use crate::kb::subst::Substitution;
    use crate::kb::term::{Term, Var};
    use crate::kb::test_support::load_stdlib;
    use crate::kb::KnowledgeBase;
    use smallvec::smallvec;

    /// `Option[T = <head>[T = ?a]]` on the occurrence carrier, its child interned, and σ binding
    /// `?a` to the type occurrence `Option[T = Int64]`; the walk's answer, rendered.
    fn walk_with_head(kb: &mut KnowledgeBase, head: &str) -> String {
        let option = kb
            .try_resolve_symbol("anthill.prelude.Option")
            .expect("Option");
        let int64 = kb
            .try_resolve_symbol("anthill.prelude.Int64")
            .expect("Int64");
        let head = kb.try_resolve_symbol(head).expect("the head");
        let t = kb.symbols.intern("T");
        let a_name = kb.symbols.intern("a");
        let a = kb.fresh_var(a_name);
        let a_term = kb.alloc(Term::Var(Var::Global(a)));
        let inner = kb.alloc(Term::Fn {
            functor: head,
            pos_args: smallvec![],
            named_args: smallvec![(t, a_term)],
        });
        let option_ref = kb.make_sort_ref(option);
        let int64_ref = kb.make_sort_ref(int64);
        let outer = NodeOccurrence::new_type(
            TypeNode::Parameterized {
                base: TypeChild::Interned(option_ref),
                bindings: vec![(t, TypeChild::Interned(inner))],
            },
            empty_span(),
            None,
        );
        let bound = NodeOccurrence::new_type(
            TypeNode::Parameterized {
                base: TypeChild::Interned(option_ref),
                bindings: vec![(t, TypeChild::Interned(int64_ref))],
            },
            empty_span(),
            None,
        );
        let mut subst = Substitution::new();
        subst.bind_value(kb, a, Value::Node(bound));
        let walked = walk_type_deep_value_g(kb, &subst, &Value::Node(outer), true);
        type_display_name_value(kb, &walked)
    }

    #[test]
    #[should_panic(expected = "the spliced type has no occurrence child")]
    fn a_spliced_type_no_builder_takes_is_a_broken_invariant() {
        let mut kb = load_stdlib(None);
        walk_with_head(&mut kb, EffectCtor::EmptyRow.qualified_name());
    }

    /// CONTROL — a sort's application takes the binding: passes either way.
    #[test]
    fn a_spliced_sort_application_is_placed() {
        let mut kb = load_stdlib(None);
        let got = walk_with_head(&mut kb, "anthill.prelude.Option");
        assert!(
            got.contains("Option[T = Option[T = Option[T = Int64]]]"),
            "{got}"
        );
    }
}

/// WI-20261228-0SEQ1 — the class of a sort reads the types written at the rule heads of its
/// rules (`a_rule_receives_on_the_sort`), and its memo is taken against the count of clauses
/// stored, which storing those types does not move.
#[cfg(test)]
mod class_memo_tests {
    use crate::eval::value::Value;
    use crate::kb::test_support::load_stdlib;
    use crate::kb::typing::{sort_class, SortClass};

    /// `Shape` declares a rule, and no variable of its rule head is typed: a sort with a
    /// dictionary. The type stored for the variable afterwards makes the rule one that receives
    /// on `Shape`, and the class asked again is the one of a sort with values of its own. FAILS
    /// with the memo not forgotten where the types are stored
    /// (`KnowledgeBase::install_rule_type_bounds`): the second answer is the first, remembered.
    #[test]
    fn storing_the_types_of_a_rule_head_forgets_the_class_memo() {
        let mut kb = load_stdlib(Some(
            "namespace anthill.test.classmemo\n  sort Shape\n    rule round(?s) :- false\n  end\nend\n",
        ));
        let shape = kb.try_resolve_symbol("anthill.test.classmemo.Shape").expect("the sort");
        assert_eq!(sort_class(&kb, shape), SortClass::Dictionary);
        let round = kb.try_resolve_symbol("anthill.test.classmemo.Shape.round").expect("the rule");
        let rid = kb.rules_by_functor(round)[0];
        let head_var = kb.rule_globals(rid)[0];
        let written = Value::term(kb.make_sort_ref(shape));
        kb.install_rule_type_bounds(rid, &[(head_var, written)]);
        assert_eq!(sort_class(&kb, shape), SortClass::OwnValues);
    }
}
