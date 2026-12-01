//! Type unification (`unify_types`) over views, terms and values, and deep walks of
//! resolved types.

use super::*;

/// Unify two types **carrier-agnostically** (WI-342 P3): each side is any
/// [`TermView`] — a `TermId` (wrap in [`TermIdView`]) or a `Value`-carried type
/// (a `Value::Node` occurrence from `make_*_occ`, a `Value::Var`, …). This is
/// the migrated entry point — there is no `TermId`-only facade; callers holding
/// a `TermId` pass `&TermIdView(t)`.
///
/// Each side is resolved through the substitution to a `Value` — the same
/// carrier-agnostic representation [`Substitution`] already stores bindings in
/// (`Value::Term` is the hash-consed carrier; `Value::Node` an occurrence type;
/// `Value::Var` a logic var). This slice (P3) carries the var-bind + `denoted`
/// paths; the structural arms (`unify_parameterized`/`unify_arrow`/rows) are
/// still `TermId`-only and are reached only when BOTH sides resolve to
/// `Value::Term` — full structural unification of `Value`-carried
/// arrows/parameterized/rows is P4 (slice b).
///
/// WI-307 v1a: `kb` is `&mut` for fresh tail-variable allocation in the row
/// arms; all type-checker call sites already hold `&mut KnowledgeBase`.
/// WI-400 — the ζ (receiver σ-equality) decision for an expression-carried projection
/// at the type-relation boundary, shared by `unify_types` and the `types_compatible`
/// (subtype) dispatchers so the two relations treat a neutral identically (the design's
/// "refuse a bare projection symmetrically").
///
/// A projection that reaches a type relation is a NEUTRAL: δ-grounding already ran at the
/// env-bearing site (operation call / `let` / operation body-binding) and could not make
/// the member manifest (an abstract receiver), so the rigid `ExprCarried` survived. Returns
/// `Some(verdict)` when at least one side is an `ExprCarried` head, `None` when neither is
/// (the caller continues its ordinary structural dispatch). The verdict:
///
///   - **both neutral** — equal iff they project the SAME member off σ-EQUAL receivers: a
///     structural CHECK, never a binding. `ExprCarried` is a NON-INJECTIVE head
///     (`peek(a).T` and `peek(b).T` may both be `Int64` without `a = b`), so the relation
///     must NOT decompose `p.M =?= q.M` into `p =?= q`. The base scope compares receivers
///     structurally (eager let-alias canonicalization at the formation site is the deferred
///     increment that makes `let y = z ⟹ y.M ≡ z.M`; the union-find-over-σ generality is
///     the deferred flexible / rule-body case);
///   - **one neutral, one concrete** — a rigid abstract type is neither sub- nor
///     super-type of a concrete type, so refused (`expected String, got s.cell.T`). The
///     inference wildcards (`type_var` / `nothing`) are handled by the callers BEFORE this,
///     so a neutral still flows into an unconstrained var for inference.
///
/// Design: path-dependent-types.md §4 (ζ/δ/η), §4.1.
pub(super) fn expr_carried_zeta<A: TermView, B: TermView>(
    kb: &KnowledgeBase,
    a: &A,
    b: &B,
) -> Option<bool> {
    // WI-428: a `RigidTypeProjection` (`P.Key`, the type-keyed neutral) is the second
    // neutral kind, treated exactly like `ExprCarried` at the relation boundary: two
    // rigid projections are equal iff same member off the same subject under the same
    // declaring sort (a structural CHECK — non-injective, never decomposed into a
    // subject unification); a neutral never equals a concrete type; the two neutral
    // KINDS never equal each other (an expression-keyed and a type-keyed neutral have
    // no conversion in the base scope — δ-normalization across kinds is the recorded
    // §5.3 convergence).
    let a_neutral = matches!(
        type_head(kb, a),
        TypeHead::ExprCarried | TypeHead::RigidProjection
    );
    let b_neutral = matches!(
        type_head(kb, b),
        TypeHead::ExprCarried | TypeHead::RigidProjection
    );
    if !a_neutral && !b_neutral {
        return None;
    }
    if a_neutral != b_neutral {
        let (neutral, other) = if a_neutral {
            (extract_type(kb, a), b.head(kb))
        } else {
            (extract_type(kb, b), a.head(kb))
        };
        if let Some(same) = projection_is_instance_member(kb, &neutral, other) {
            return Some(same);
        }
    }
    if a_neutral && b_neutral {
        match (extract_type(kb, a), extract_type(kb, b)) {
            (
                TypeExtractor::ExprCarried {
                    value: va,
                    member: ma,
                },
                TypeExtractor::ExprCarried {
                    value: vb,
                    member: mb,
                },
            ) => {
                return Some(same_qname(kb, ma, mb) && views_structurally_equal(kb, &va, &vb));
            }
            (
                TypeExtractor::RigidTypeProjection {
                    sort: sa,
                    subject: va,
                    member: ma,
                },
                TypeExtractor::RigidTypeProjection {
                    sort: sb,
                    subject: vb,
                    member: mb,
                },
            ) => {
                // Subject identity via [`SubjectKey`] (the param's alias-var id), NOT
                // raw term identity: two occurrences of one projection may carry Refs
                // to DIFFERENT symbol registrations of the same param (the inner
                // self-named `ns.W.P.P` vs the outer `ns.W.P`).
                let subjects_eq = match (&va, &vb) {
                    (Value::Term { id: ta, .. }, Value::Term { id: tb, .. }) => {
                        match (subject_key_of_term(kb, *ta), subject_key_of_term(kb, *tb)) {
                            (Some(ka), Some(kb2)) => subject_keys_equal(kb, ka, kb2),
                            _ => views_structurally_equal(kb, &va, &vb),
                        }
                    }
                    _ => views_structurally_equal(kb, &va, &vb),
                };
                return Some(
                    same_qname(kb, ma, mb) && same_sort_canonical(kb, sa, sb) && subjects_eq,
                );
            }
            _ => return Some(false),
        }
    }
    Some(false)
}

/// WI-20261020-DNX0E — is the rigid `other` the member a body's `requires` clause leaves
/// unwritten (GVGSQ), of its instance at the type parameter `P` the rigid projection `neutral`
/// is taken off, under the member's name? Then the two are one type: `P.Val` is what the
/// signature writes for the `Val` a `requires Storage[C = P]` leaves to the instance
/// ([`MintedParam::Member`]'s `at`). `None` where `other` is no such rigid, and the neutral
/// stays the rigid type it is.
fn projection_is_instance_member(
    kb: &KnowledgeBase,
    neutral: &TypeExtractor,
    other: ViewHead,
) -> Option<bool> {
    let TypeExtractor::RigidTypeProjection {
        sort,
        subject,
        member,
    } = neutral
    else {
        return None;
    };
    let ViewHead::Var(Var::Rigid(r)) = other else {
        return None;
    };
    let Some(MintedParam::Member { at: Some(at), .. }) = kb.minted_param(r.name()) else {
        return None;
    };
    // An operation's parameter written by name keys by its symbol, with no alias to the
    // variable: it is the one the projection's declaring operation's bracket declares under
    // that name, as `op_bracket_declares` reads it — a sort and an operation of one name each
    // declare their own (WI-20261025-TGAAD).
    let same_param = match subject_key_of(kb, subject) {
        Some(SubjectKey::Var(x)) => x == at.raw(),
        Some(SubjectKey::Sym(s)) => matches!(
            crate::kb::op_info::declared_type_param_var(kb, *sort, kb.local_name_of(s)),
            Some(Var::Global(v) | Var::Rigid(v)) if v == at
        ),
        None => false,
    };
    Some(same_param && same_qname(kb, *member, r.name()))
}

/// WI-20261103-JGW88 — is the effect atom `incurred` the row a body's `requires` clause leaves
/// unwritten, of its instance at the type parameter the written atom `declared` projects off —
/// `Strm[C = P].E` against `effects {P.E}` under `requires Strm[C = P]`? The ζ arm's identity
/// ([`projection_is_instance_member`]) asked of a row's atoms, which the row checks compare
/// structurally and do not unify: a body's coverage ([`undeclared_effects`]) and a row against
/// a row ([`relate_effect_rows`]).
pub(super) fn atom_is_projected_instance_member(
    kb: &KnowledgeBase,
    declared: &Value,
    incurred: &Value,
) -> bool {
    // The incurred side first: almost no atom is such a member, and asking costs a lookup
    // where reading the declared one's projection builds its extractor.
    let head = incurred.head(kb);
    let ViewHead::Var(Var::Rigid(r)) = head else {
        return false;
    };
    if !matches!(kb.minted_param(r.name()), Some(MintedParam::Member { at: Some(_), .. })) {
        return false;
    }
    projection_is_instance_member(kb, &extract_type(kb, declared), head) == Some(true)
}

/// **WHAT SURVIVES A `false` — the rule ~16 discarding callers depend on** (WI-20260904-60143).
///
/// This relation does NOT roll back. Everything it bound on the way down stays in `subst`
/// whatever it answers, and that is DELIBERATE: the argument-unification sites discard the
/// boolean by design (unify is EQUALITY, argument passing is SUBTYPING plus conversions, so a
/// unify-`false` must not by itself reject), and what they take from the call is the
/// SUBSTITUTION — the whole relation's contract (WI-1084's mixed `arrow`/`Function` arm was
/// added to BIND). A rollback was BUILT AND MEASURED on
/// this tree and costs four rows, each a groundness-gated refusal reached *by* the partial
/// binding: `wi1084_arrow_function_unify_tests::the_two_spellings_of_one_slot_answer_alike`,
/// `wi1078_unbound_return_var_test::the_tie_survives_the_opening`,
/// `wi1082_self_return_tie_test::a_bodyless_member_cannot_launder_either`, and
/// `wi1083_polytype_test::a_result_type_disagreement_is_refused`. The variable pinned by an
/// AGREEING component is what makes the disagreeing one read ground and therefore comparable.
///
/// **SO NO AUTHORIAL ORDER MAY DECIDE WHICH OF THEM SURVIVE.** That is the whole of the fix,
/// and it is narrower than "descend totally". A list whose slot order is the AUTHOR'S — a
/// parameterized type's bindings (`Pair[A = …, B = …]` or `Pair[B = …, A = …]`), a tuple's
/// fields, a function type's parameter list `A` (either spelling, [`unify_function_types`]) —
/// unifies EVERY slot and returns their CONJUNCTION, so
/// what a `false` leaves behind is "every slot that agreed" and not "the slots written before
/// the one that did not" ([`unify_parameterized_view`], [`unify_named_tuple_as`];
/// `wi_60143_total_unify_descent_test` drives one back-out per loop). A later slot cannot
/// un-say an earlier one's disagreement, so the early exit only ever decided which half of σ
/// a discarding caller got to read.
///
/// An arrow's `param` / `result` / `effects` are NOT such a list — their order is fixed by the
/// FORM, so stopping at the first disagreeing part is already a function of the two types
/// alone. Those keep the short-circuit, and [`unify_function_types`] carries the measurement that
/// says they must: continuing past a disagreeing `param` fills unwritten carrier params from
/// a unify that failed, and turns a refusal into a clean load. A HEAD mismatch — differing
/// functors, a missing component — exits hard for the same reason: those are
/// unrelatable shapes, not disagreeing slots.
///
/// **WHAT A CALLER MAY THEREFORE ASSUME — AND THE BINDINGS ARE NOT ALL OF IT.** On `false`,
/// σ holds what agreed: evidence about the argument, not an instantiation of the call, and now
/// the same evidence however the disagreeing type was spelled. On `true`, σ is a unifier.
///
/// σ carries two more channels that neither verdict resets. `occurs_refusals` records each
/// binding refused because its variable occurs in it ([`bind_resolved`]); a caller reporting
/// why a unify failed reads what that unify added, by the length before it
/// ([`no_finite_type_since`]). And the sticky `contradiction` flag
/// and `contradiction_details`, set by `Substitution::bind` / `bind_value` on a conflicting
/// re-bind. It is NOT inert — the member rule and the override's instantiation read what a
/// unify recorded there ([`first_genuine_contradiction_since`], [`first_genuine_conflict_on`])
/// — so a caller reasoning from the paragraph above must know σ carries more than bindings.
/// (Until proposal 070's stage (e) a bare sort reference also WROTE through it: the canonical
/// channel of [`unify_parameterized_with_sort_ref`], and the member tie that read it.)
///
/// A caller that reads σ as an ANSWER
/// and must not absorb a failed unify's evidence takes the probe-commit instead: `let mut
/// probe = subst.clone(); if unify_types(kb, &mut probe, ..) { *subst = probe; }`
/// (`Substitution::clone` is O(1) — `imbl`, WI-569). SIX sites do exactly that today and say
/// why at each: [`hint_instantiation_into`], the `lacks`-conflict probe, the
/// contradiction-replay scratch, the operation-return check, and the two row-matching loops
/// (`pair_present_labels` / `cover_present_labels`), whose restore is a BACKTRACK between
/// candidate labels rather than a rollback of the verdict.
pub fn unify_types<A: TermView, B: TermView>(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a: &A,
    b: &B,
) -> bool {
    let a = walk_view(kb, subst, a);
    let b = walk_view(kb, subst, b);

    // Identity fast-path. A hash-consed `TermId` carrier has O(1) structural eq
    // (shared id ⇒ equal). WI-470: an occurrence-carried type (now the primary
    // arrow/row form) recovers a cheap fast-path via `Rc::ptr_eq` — two slots
    // holding the SAME occurrence are trivially unifiable. This catches shared
    // spines (the common case: one inferred type threaded to two sites) without
    // materializing; structurally-distinct-but-equal Node arrows fall through to
    // the carrier-agnostic structural arms below (correct, just not O(1)).
    match (&a, &b) {
        (Value::Term { id: x, .. }, Value::Term { id: y, .. }) if x == y => return true,
        (Value::Node(x), Value::Node(y)) if Rc::ptr_eq(x, y) => return true,
        _ => {}
    }

    // Var arms — a logic var may be a hash-consed `Term::Var(Global)` or a
    // `Value::Var(Global)`; bind the other side by its carrier.
    if let Some(vid) = resolved_var(kb, &a) {
        return bind_resolved(kb, subst, vid, b);
    }
    if let Some(vid) = resolved_var(kb, &b) {
        return bind_resolved(kb, subst, vid, a);
    }

    // WI-399: an un-eliminated expression-carried projection (`s.T` / `s.cell.T`)
    // must NEVER reach unification. Every projection is discharged at its typing
    // SITE — where the env resolves the receiver's type: an operation call
    // (`check_apply_iter`, via `param_to_arg_type`) or a `let` annotation
    // (`visit_type`, via the env's `var_bindings`). A projection head that survives
    // to here was reached from a site that does NOT yet eliminate (a rule body, a
    // higher-order apply) — so the receiver's type is not known at unification. Refuse
    // EXPLICITLY here rather than rely on the structural fallback below, which would
    // reach `types_compatible`'s `_ => false` only after treating the opaque
    // `ExprCarried` head as a plain term — making the "no un-eliminated projection
    // passes a type relation" invariant legible at the unify boundary the WI-399
    // design names. Placed AFTER the var arms so a var still binds (mirroring how the
    // subtype sibling `types_compatible` lets `type_var`/`nothing` win first): the two
    // relations refuse a bare projection symmetrically — there it is `_ => false` by
    // construction, here it is this guard.
    // WI-400 (ζ — the σ-equality arm, replacing the WI-399 safety-net guard).
    if let Some(verdict) = expr_carried_zeta(kb, &a, &b) {
        return verdict;
    }

    match (&a, &b) {
        // Both hash-consed → today's `TermId` structural dispatch. This is the
        // hot path (no producer mints `Value`-carried types yet) and stays free
        // of the carrier-agnostic `denoted` check: two `TermId` `denoted`s with
        // distinct refs have distinct TermIds (→ `false` via the dispatch) and
        // equal ones share a TermId (→ the identity fast-path above), so the
        // `denoted` Ref-compare is only needed when hash-cons identity is lost
        // (a `Value` carrier on at least one side).
        (Value::Term { id: x, .. }, Value::Term { id: y, .. }) => {
            unify_term_dispatch(kb, subst, *x, *y)
        }
        // At least one `Value` carrier (hash-cons identity is lost). Dispatch
        // structurally through the carrier-agnostic [`TermView`] arms (WI-342
        // P4): a `Value`-carried `denoted` / `parameterized` unifies against its
        // ground twin (cross-carrier) or another `Value` carrier.
        //
        // "Forms not yet wired return `false` (sound: refuses rather than
        // mis-unifies)" is what this said, and it is STALE and teaches the wrong
        // reading. An unwired form is a SILENT SKIP, not a sound refusal — it is
        // indistinguishable from a genuine mismatch at every reader. The arms are
        // now measured to be in step with the term dispatch, and the `_` arm of
        // `types_compatible_view_structural` asserts loudly when a SAME-FORM pair
        // reaches it, which is the only shape an omission can take.
        _ => unify_view_structural(kb, subst, &a, &b),
    }
}

/// WI-342 P4: carrier-agnostic structural dispatch — the [`TermView`] analog of
/// [`unify_term_dispatch`], reached from [`unify_types`] when at least one side
/// is a non-hash-consed carrier (a `Value::Node`). Reads each side's functor
/// name and immediate children through [`TermView`] and recurses via the generic
/// [`unify_types`], so a child of any carrier unifies uniformly.
///
/// This is deliberately a *separate* dispatch from [`unify_term_dispatch`]
/// rather than a single generic one folded over both arms: the `(Term, Term)`
/// path is the hot, heavily row-tested path (WI-307/328) and stays byte-
/// identical. Consolidating the two dispatches once the row machinery is fully
/// carrier-agnostic (P4-B) is a follow-up.
fn unify_view_structural<A: TermView, B: TermView>(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a: &A,
    b: &B,
) -> bool {
    // WI-361: dispatch on the CANONICAL type tag (`type_head`), not the raw
    // functor — a flipped parameterized carrier / term-backed `Fn{S, named}`
    // reports its base sort as the raw functor, so raw-functor dispatch would miss
    // the `parameterized` arm (and the `denoted` alpha-equivalence path beneath it).
    // WI-342: every arm of `unify_term_dispatch` has a carrier-agnostic peer here,
    // so the dispatch is wired natively for both carriers with no re-ground bridge.
    // The arms below mirror `unify_term_dispatch`'s exactly (same functor pairs,
    // same helpers); the final `_` mirrors its `_ => types_compatible` fallback.
    match (
        type_dispatch_name_view(kb, a),
        type_dispatch_name_view(kb, b),
    ) {
        (Some("denoted"), Some("denoted")) => unify_denoted_view(kb, a, b),
        (Some("parameterized"), Some("parameterized")) => unify_parameterized_view(kb, subst, a, b),
        (Some("parameterized"), Some("sort_ref")) => {
            unify_parameterized_with_sort_ref(kb, subst, a, b)
        }
        (Some("sort_ref"), Some("parameterized")) => {
            unify_parameterized_with_sort_ref(kb, subst, b, a)
        }
        // Every arrow is a `Function` — see [`unify_function_types`], which relates either
        // spelling against either.
        (Some("arrow"), Some("arrow"))
        | (Some("arrow"), Some("parameterized"))
        | (Some("parameterized"), Some("arrow")) => unify_function_types(kb, subst, a, b),
        (Some("named_tuple"), Some("named_tuple")) => unify_named_tuple(kb, subst, a, b),
        // WI-441 (was the weaker WI-320 structural unify): a top-level row
        // pair takes the FULL row algorithm — the structural inner-unify was
        // order-sensitive over `merge`, rejecting equal rows written in
        // different binding orders (the two-row carriers' `{SourceEffects, TransformEffects}`).
        (Some("effects_rows"), Some("effects_rows")) => unify_effect_rows(kb, subst, a, b),
        // Mirrors `unify_term_dispatch`'s `_ => types_compatible(...)` — a unify of
        // any other (form-mismatched) pair falls back to the subtype check, which is
        // itself carrier-agnostic (no re-ground). WI-441: a pair with ONE
        // row-shaped side (a bare `open(?ρ)` row-var binding vs a rigid row
        // var; an `effects_rows` vs a bare expression) is a ROW comparison —
        // the generic fallback cannot equate `?ρ` with `open(?ρ)`.
        _ => {
            if value_is_row_shaped(kb, a) || value_is_row_shaped(kb, b) {
                unify_effect_rows(kb, subst, a, b)
            } else {
                types_compatible(kb, subst, a, b)
            }
        }
    }
}

/// WI-342: the sole `parameterized` unification, carrier-agnostic over
/// [`TermView`] — both the `TermId` dispatch (via [`TermIdView`]) and the
/// `Value` carrier route here. Bases unify via the generic [`unify_types`];
/// bindings are matched by param name (a-side bindings present on the b-side
/// must unify; b-only bindings are width-ignored).
/// The base of a parameterized type as a unifiable term (WI-453). A type-param base
/// — the marked carrier `F` of a `sort Spec[F[T]]`, var-backed by WI-452's
/// `SortAlias` — resolves to its backing `Var` so the parameterized unify can FILL
/// it (`F[T=A] ≟ Option[T=X]` ⟹ `F := Option` at a use-site; `F → skolem` at a
/// def-site, so `F[T=A] ≟ F[T=B]` stays a rigid decomposition). A concrete base
/// (`Option`, `List`) has no var-target SortAlias and stays `Ref(base)`. Only
/// reached when the two bases DIFFER (same-functor unify never needs the alias scan).
pub(super) fn parameterized_base_term(kb: &mut KnowledgeBase, base: Symbol) -> TermId {
    let var = resolve_sort_alias(kb, base)
        .filter(|t| matches!(kb.get_term(*t), Term::Var(Var::Global(_))));
    var.unwrap_or_else(|| kb.alloc(Term::Ref(base)))
}

/// How [`binding_for_param`] compares two parameterized types' binding KEYS — chosen from
/// the two bases via [`BindingKeyMatch::for_bases`] rather than passed as a bare flag,
/// because the two modes have opposite failure modes and nothing else distinguishes them.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum BindingKeyMatch {
    /// Both types are instances of ONE sort: match by LABEL. Within a single sort, short
    /// name IS the canonical param identity (a sort's params have distinct labels), so
    /// [`same_label`] is exact — and it is required, because the two producers key the same
    /// slot differently (see [`binding_for_param`]).
    Label,
    /// The bases are DIFFERENT sorts: do not add a label match. Both callers' base checks
    /// deliberately accept different bases related by provider admissibility (`List provides
    /// Stream`, WI-344), and pairing a bare `T` with a foreign sort's QUALIFIED `Stream.T`
    /// would be a guess; cross-sort callers translate through an explicitly aligned provider
    /// view instead.
    ///
    /// This mode is NOT a barrier between two sorts' slots, and must not be read as one.
    /// Identity is tried first regardless of mode, and a WRITTEN key is `reintern(p.last())`
    /// — the bare symbol `T`, ONE globally-interned symbol shared by every sort. So two
    /// different sorts' bare-written `T` slots can pair by raw identity. Before S7YF5,
    /// providers were compared this way too. Measured over the `wi_tests` corpus: of 47,432 calls, 19,463 have
    /// different-sort bases and 16,681 of those share an exact key symbol — chiefly
    /// `MappedStream`/`Stream` and `List`/`Stream` on `T`. That pairing is CORRECT there
    /// only by convention: `stdlib/anthill/prelude/combinators.anthill` deliberately names
    /// each carrier's params to match `Stream`'s. S7YF5 now translates provider instances
    /// through their provision before comparing slots, in both subtype and unify.
    /// What this mode withholds is the additional bare↔foreign-qualified match;
    /// a caller still has to establish which sort owns the slots it compares.
    ///
    /// And nothing catches a misuse at runtime: [`same_label`]'s `debug_assert` fires only
    /// when BOTH names are dotted, while the characteristic input here is a bare key whose
    /// qualified name is just `"T"`. Do not weaken this gate expecting CI to notice.
    Identity,
}

impl BindingKeyMatch {
    pub(super) fn for_bases(kb: &KnowledgeBase, a_base: Symbol, b_base: Symbol) -> Self {
        if same_sort_canonical(kb, a_base, b_base) {
            BindingKeyMatch::Label
        } else {
            BindingKeyMatch::Identity
        }
    }
}

/// WI-726 / WI-764 — look a parameterized type's binding up by its PARAM KEY.
///
/// The two producers key the SAME slot with DIFFERENT symbols: a `Relation[T = (name,
/// age)]` VALUE (built via [`assemble_relation_type`] → [`sort_type_params_as_pairs`]) keys
/// `T` with the sort's CANONICAL param symbol `anthill.prelude.Relation.T`, while a WRITTEN
/// signature type `Relation[T = L]` keys it with a BARE last-segment `T` (the loader lowers
/// via `reintern(p.last())`). Raw `p == param` misses that pair, so the slot does not match
/// and the two sides disagree about a type they both describe.
///
/// IDENTITY IS TRIED FIRST across the whole slice, and a label match only on miss. That
/// keeps the common case at one integer compare per binding (identity is what nearly every
/// call resolves on), keeps [`same_label`] — and its `debug_assert` — off the typer's hot
/// conformance path, and makes an exact key win over a merely same-labelled one should a
/// bindings list ever carry both spellings of one slot.
///
/// Shared by the UNIFY ([`unify_parameterized_view`]) and SUBTYPE
/// ([`parameterized_compatible_view`]) directions: WI-726 fixed this in unify only, and the
/// subtype twin kept raw identity — which is exactly the WI-764 bug (a written `Relation[T
/// = .., E = ..]` op-return annotation did not conform against the same relation cited from
/// a rule). Those two now share one rule.
///
/// WI-768 enrolled DISPATCH into this same rule — `match_candidate_against_goal`'s arm-(2)
/// binding lookup and `values_structurally_equal`'s nested one. Before that, dispatch and
/// the typer DISAGREED about the canonical-vs-bare pair: a spec-op call on a rule citation
/// type-checked (WI-764 taught conformance to accept it) and then silently failed to
/// dispatch — the provider was dropped, so the call was never pinned to it.
///
/// The `specificity` bump beside that lookup meant enrolling could move overload ORDERING
/// as well as acceptance, so WI-764 deferred it. MEASURED rather than assumed: over the
/// `wi_tests` corpus all 116 arm-(2) binding lookups already resolved on RAW identity
/// (`raw=true label=true`, every one), so no candidate changes from dropped to kept and
/// every candidate's specificity score is unchanged. The ordering effect is nil for
/// existing code; it appears only for the newly-accepted pair, where the alternative was
/// no candidate at all.
///
/// WI-843 RETIRED THE SECOND HALF OF THAT ARGUMENT. It used to read "two providers of
/// one spec for one carrier — the shape where a changed score could flip a winner — is
/// separately refused as an ambiguous witness". That refusal is gone: 058 tier 3 lets
/// two NAMEABLE providers coexist, so such a pair now reaches `pick_most_specific` and
/// the score DOES decide it (measured under WI-843: a ground `Monoid[T = List[T =
/// Int64]]` beside a parametric `Monoid[T = List[T = E]]` loads and answers the ground
/// one). The MEASUREMENT above still stands on its own — every existing arm-(2) lookup
/// resolved on raw identity, so no existing candidate's score moved — but the appeal to
/// a load-time backstop no longer does.
///
/// WI-769 enrolled the LUB/GLB lattice (`combine_parameterized_same_base`): its raw-identity
/// key miss silently dropped the WHOLE schema (bare base sort for the LUB, `nothing` for the
/// GLB), which a downstream check then accepted against any parameterization (a bare `S`
/// conforms to `S[anything]`). Its base guard is canonical for the same reason. NOTE the
/// ticket's "binding matcher executed by ZERO tests" measurement was an artifact of scoping
/// to the `wi_tests` binary: at workspace scope the WI-464 lattice unit tests drive the
/// matcher directly (4 hits, all bare/bare keys — which is why the miss stayed invisible).
///
/// WI-825 enrolled the cover verdict (`parts_verdict`'s arm for two applications): the
/// recursive per-argument named-binding lookup routes through this rule, its `key_match`
/// derived once from `for_bases` (which is `Label` under the same-base gate the arm already
/// applies), so the structural compound comparison cannot drift from the unify/subtype ones.
///
/// WI-826 enrolled the requirement-cover KEY ITERATION — `supply_covers_demanded_keys`
/// (both cover walks: `entries_cover` and `requires_entry_covers_goal`, the latter's
/// second leg too). It had been a hand-rolled `find(same_label)` inside `entries_cover`,
/// i.e. label-ONLY, and consolidating the two walks was about to give that spelling a
/// second reader. `Label` is `for_bases`' verdict under the same-spec gate every caller
/// applies, so enrolling only ADDS the identity-first pass.
///
/// STILL NOT enrolled — one site. Enumerated deliberately: WI-726 and WI-764
/// diverged precisely because `0f31beb2` had consolidated that pair *to keep them in
/// lockstep* and the doc then claimed a lockstep that no longer held. Keep this list
/// honest, or the rule drifts again.
///
/// * `goals_equal` — cycle detection over two `SortGoal`s. This one does NOT carry the
///   WI-768 bug (it already matches by `same_label`, so it bridges the bare-vs-canonical
///   pair), but it is a fourth hand-rolled spelling of this rule and DIFFERS from it: it is
///   label-ONLY, so it lacks the identity-first pass that makes an exact key beat a merely
///   same-labelled one, and it puts `same_label`'s `debug_assert` on the path
///   unconditionally instead of only after an identity miss. Its `spec_sort` guard already
///   establishes `Label`, so enrolling it is `binding_for_param(kb, &b.bindings, *k,
///   BindingKeyMatch::Label)` — left alone here only because changing its tie-breaking is a
///   behavior change outside WI-768's demonstrated defect.
///
/// WI-860 enrolled the DEFAULT-ROW carrier overlap ([`carrier_views_overlap`], 058
/// §3.6's `one_default`): a same-family per-parameter walk of exactly the
/// `sigma_pair_precise` shape, so `Label` is again `for_bases`' verdict under the base
/// gate it already applies and enrolling only adds the identity-first pass. It lives in
/// this module rather than in `kb::defaults` so it could.
///
/// Related, kept in situ: `variance_fact_params` bridges a variance fact's bare-written
/// `param` against either key spelling via sort-gated [`same_label`] (WI-764-annotated).
/// It is a fact-arg matcher, not a bindings-list lookup, so it does not enroll — but a
/// change to the key rule must visit it too, or variance lookup diverges from binding
/// lookup and a covariant param silently reads as invariant.
pub(super) fn binding_for_param<'a, T>(
    kb: &KnowledgeBase,
    bindings: &'a [(Symbol, T)],
    param: Symbol,
    mode: BindingKeyMatch,
) -> Option<&'a T> {
    binding_index_for_param(kb, bindings, param, mode).map(|i| &bindings[i].1)
}

/// [`binding_for_param`] by INDEX — the actual rule. Separate so a caller needing MUTABLE
/// access to the slot (`unroll_annotation_with_inferred`, which merges an annotation's
/// bindings with the value's) shares this one definition instead of hand-rolling a third
/// spelling of it; a `&mut` borrow cannot be handed back through the by-reference form.
pub(super) fn binding_index_for_param<T>(
    kb: &KnowledgeBase,
    bindings: &[(Symbol, T)],
    param: Symbol,
    mode: BindingKeyMatch,
) -> Option<usize> {
    if let Some(i) = bindings.iter().position(|(p, _)| *p == param) {
        return Some(i);
    }
    match mode {
        BindingKeyMatch::Identity => None,
        BindingKeyMatch::Label => bindings.iter().position(|(p, _)| same_label(kb, *p, param)),
    }
}

pub(super) fn unify_parameterized_view<A: TermView, B: TermView>(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a: &A,
    b: &B,
) -> bool {
    // WI-361: read base + bindings via `extract_type` — both carriers present the
    // term backing `Fn{S, named}` (base = functor, bindings = named args). Each
    // base is a sort; present it as a bare `Ref(S)` and recurse `unify_types`,
    // preserving the full base relation (incl. WI-344 provider admissibility),
    // not a sort-symbol shortcut.
    let (a_base, mut a_bindings) = match extract_type(kb, a) {
        TypeExtractor::Parameterized { base, bindings } => (base, bindings),
        _ => return false,
    };
    let (b_base, mut b_bindings) = match extract_type(kb, b) {
        TypeExtractor::Parameterized { base, bindings } => (base, bindings),
        _ => return false,
    };
    // Two `Function`s are two function types, and relate as every pair of them does
    // ([`unify_function_types`]): their `A`s as parameter lists, not as two data tuples.
    if is_function_spec(kb, a_base)
        && is_function_spec(kb, b_base)
        && function_spec_parts(kb, a_base, &a_bindings).is_some()
        && function_spec_parts(kb, b_base, &b_bindings).is_some()
    {
        return unify_function_types(kb, subst, a, b);
    }
    // Either side may be the refining one: a callback's parameter meets the declared callback's
    // with the refined sort first — `ap(f: (n: Narrow2[Q = String]) -> Z)` given `idW[Y](x:
    // Wide[W = Y]) -> Y` is at `Y = String`, so `Z = String`.
    if a_base != b_base
        && (unify_through_refinement(kb, subst, a, a_base, b, b_base)
            || unify_through_refinement(kb, subst, b, b_base, a, a_base))
    {
        return true;
    }
    // Proposal 074 stage 8 (H4's rule): an application of a higher-kinded parameter against a
    // concrete sort's is read BY ORDER ([`unify_constructor_application`]).
    if a_base != b_base {
        if let Some(verdict) =
            unify_constructor_application(kb, subst, a_base, &a_bindings, b_base, &b_bindings)
        {
            return verdict;
        }
        if let Some(verdict) =
            unify_constructor_application(kb, subst, b_base, &b_bindings, a_base, &a_bindings)
        {
            return verdict;
        }
    }
    // WI-453 (§5.4): when the two bases DIFFER, a type-param base (the marked
    // carrier `F`) resolves to its backing Var so `F[T=A] ≟ Option[T=X]` FILLS
    // `F := Option` (use-site) / skolem-compares (def-site). Same-functor unify
    // (`List ≟ List`, `F ≟ F`) takes the trivial Ref path — no alias scan.
    let (a_base_ty, b_base_ty) = if a_base == b_base {
        (kb.alloc(Term::Ref(a_base)), kb.alloc(Term::Ref(b_base)))
    } else {
        (
            parameterized_base_term(kb, a_base),
            parameterized_base_term(kb, b_base),
        )
    };
    if !unify_types(kb, subst, &TermIdView(a_base_ty), &TermIdView(b_base_ty)) {
        return false;
    }
    // WI-726: key comparison via [`binding_for_param`] — the two producers spell one slot's
    // key either canonically or bare. An a-side param the b-side does not bind is WIDTH-
    // ignored (unify is width-tolerant here by design; the subtype twin is the direction
    // that rejects) — which is exactly why the key match must be right: before WI-726 a
    // key MISS was indistinguishable from a genuinely absent binding, so the slot was
    // skipped, `unify_types` returned true without binding it, and the op type param
    // surfaced later as `UnconstrainedTypeParam` far from the cause.
    let mut key_match = BindingKeyMatch::for_bases(kb, a_base, b_base);
    if key_match == BindingKeyMatch::Identity {
        // Inference owes the same translation as subtyping: Car.T and Sp.T
        // may have the same written key while the provision binds Sp.T to
        // List[T = Car.T]. Pairing raw keys would infer Int64 instead of List[Int64].
        if let Some((view, _)) = subtype_provider_view(kb, b_base, a_base) {
            b_bindings = provider_view_at_instance(kb, subst, b_base, &b_bindings, view)
                .0
                .into_vec();
            key_match = BindingKeyMatch::Label;
        } else if let Some((view, _)) = subtype_provider_view(kb, a_base, b_base) {
            a_bindings = provider_view_at_instance(kb, subst, a_base, &a_bindings, view)
                .0
                .into_vec();
            key_match = BindingKeyMatch::Label;
        }
    }
    // WI-20260904-60143 — EVERY SLOT, THEN THE VERDICT (`&=`, not `return false`). See
    // [`unify_types`]' "what survives a `false`" note: the discarding callers read this σ,
    // and THIS LIST'S ORDER IS THE AUTHOR'S, so stopping at the first disagreeing slot made
    // WHICH bindings they read a function of how the slots were spelled. Measured,
    // `take[X](p: Pair[A = Int64, B = X])` given `Pair[A = String, B = Int64]` refused with
    // `expected Pair[A = Int64, B = ?X]` — a raw inference variable in a user-facing message
    // — while the same disagreement written `Pair[A = X, B = Int64]` refused with the pinned
    // `Pair[A = Int64, B = Int64]`. One program, two slot orders, two messages. A LATER slot
    // cannot un-say an earlier one's disagreement (the verdict is a conjunction either way),
    // so the only thing the early exit bought was the arbitrariness.
    let mut ok = true;
    for (param, av) in &a_bindings {
        if let Some(bv) = binding_for_param(kb, &b_bindings, *param, key_match) {
            ok &= unify_types(kb, subst, av, bv);
        }
    }
    ok
}

/// Proposal 074 stage 8 (§6, H4's rule; kernel-language §5.4) — `M[T = A] ≟ S[…]`, where
/// `carrier` (`M`) is a higher-kinded parameter and `other` (`S`) a concrete sort: `Some` of the
/// verdict, `None` where `carrier` is no higher-kinded parameter or its variable is neither free
/// nor filled with a constructor (a definition site's rigid, compared as written).
///
/// FILLED (`M := Box`, from a bracket or a provision): the constructor applied at `args` by
/// order ([`apply_constructor`]) against `other`. FREE: the ways `S`'s parameters split into the
/// constructor's and the application's. The application takes as many as `M` declares, in
/// declaration order, none with a default; every other one `other` writes, and the constructor
/// writes it too. `Box[V = Int64]` against `M[T]` is the one split `M := Box`, `A ≟ Int64`.
/// `Result[E = Boom, T = Int64]` is two, `M := Result[E = Boom]` and `M := Result[T = Int64]`;
/// where two remain, a parameter of `S` that is a row takes no argument of `M` (a type), and
/// for a SPEC's own parameter the constructors its provisions at `S` write choose (decided with
/// the user 2026-11-24): `Result provides Monad[M = Result[E = E]]` leaves the first. Any other
/// count is no unification (an operation's own parameter, proposal 074 part 3, refuses two).
/// MEASURED before: the keys were matched by name, so `Box`'s `V` was skipped and `Result`'s
/// `T` was paired for the name alone.
fn unify_constructor_application(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    carrier: Symbol,
    args: &[(Symbol, Value)],
    other: Symbol,
    other_bindings: &[(Symbol, Value)],
) -> Option<bool> {
    if !is_higher_kinded_param(kb, carrier) {
        return None;
    }
    genuine_concrete_sort(kb, other)?;
    let var_t = resolve_sort_alias(kb, carrier)
        .filter(|t| matches!(kb.get_term(*t), Term::Var(Var::Global(_))))?;
    let walked = walk_term_to_resolved(kb, subst, var_t);
    let empty = crate::kb::node_occurrence::empty_span();
    // Still its own variable is free, not a constructor of itself.
    let own = kb.value_global_var(&walked) == kb.value_global_var(&Value::term(var_t));
    if let Some(ctor) = (!own).then(|| constructor_of(kb, &walked)).flatten() {
        let other_base = kb.make_sort_ref(other);
        let other_ty = parameterized_value(kb, other_base, other_bindings, empty, None);
        return Some(match apply_constructor(kb, &ctor, carrier, args, empty, None) {
            Some(applied) => unify_types(kb, subst, &applied, &other_ty),
            None => false,
        });
    }
    // Free, or nothing this reads.
    kb.value_global_var(&walked)?;
    let slots: Vec<Symbol> = kb.type_param_syms_of(carrier).to_vec();
    let declared: Vec<Symbol> = kb.type_param_syms_of(other).to_vec();
    let candidates = constructor_candidates(kb, carrier, other, other_bindings);
    let [(split, ctor_value)] = candidates.as_slice() else {
        return Some(false);
    };
    let (split, ctor_value) = (split.clone(), ctor_value.clone());
    let short = |kb: &KnowledgeBase, s: Symbol| short_name_of(kb.local_name_of(s)).to_string();
    let written_at = |kb: &KnowledgeBase, q: Symbol| {
        let want = short(kb, q);
        other_bindings
            .iter()
            .find(|(k, _)| short(kb, *k) == want)
            .map(|(_, v)| v.clone())
    };
    let mut ok = unify_types(kb, subst, &TermIdView(var_t), &ctor_value);
    for (slot, j) in slots.iter().zip(split.iter()) {
        let want = short(kb, *slot);
        let arg = args.iter().find(|(k, _)| short(kb, *k) == want).map(|(_, v)| v.clone());
        if let (Some(arg), Some(b)) = (arg, written_at(kb, declared[*j])) {
            ok &= unify_types(kb, subst, &arg, &b);
        }
    }
    Some(ok)
}

/// Proposal 074 stage 8 — the constructors a carrier `M` (`M[T]`) can be for the application
/// `other[other_bindings]` to be an application of it: each a split of `other`'s parameters
/// into the application's (as many as `M` declares, in order, none with a default) and the
/// constructor's (each written there), with the constructor value — `Result[E = Boom]` for
/// `Result[E = Boom, T = Int64]` at `M[T]`. Where two remain, a row parameter of `other` takes
/// no argument of `M` (a type); then, for a SPEC's own parameter, the constructors its
/// provisions at `other` write choose. More than one left is a call the bracket must decide
/// (an operation's own parameter, H2), none is no fit.
pub(super) fn constructor_candidates(
    kb: &mut KnowledgeBase,
    carrier: Symbol,
    other: Symbol,
    other_bindings: &[(Symbol, Value)],
) -> Vec<(Vec<usize>, Value)> {
    let slots: Vec<Symbol> = kb.type_param_syms_of(carrier).to_vec();
    let declared: Vec<Symbol> = kb.type_param_syms_of(other).to_vec();
    let short = |kb: &KnowledgeBase, s: Symbol| short_name_of(kb.local_name_of(s)).to_string();
    let written_at = |kb: &KnowledgeBase, q: Symbol| {
        let want = short(kb, q);
        other_bindings
            .iter()
            .find(|(k, _)| short(kb, *k) == want)
            .map(|(_, v)| v.clone())
    };
    let defaulted = |kb: &KnowledgeBase, q: Symbol| kb.sort_param_defaults.contains_key(&q);
    let mut candidates: Vec<Vec<usize>> = index_subsets(declared.len(), slots.len())
        .into_iter()
        .filter(|split| {
            declared.iter().enumerate().all(|(j, q)| {
                if split.contains(&j) {
                    !defaulted(kb, *q)
                } else {
                    defaulted(kb, *q) || written_at(kb, *q).is_some()
                }
            })
        })
        .collect();
    if candidates.len() > 1 {
        let rows = declared_effect_row_params(kb, other);
        let rows: Vec<String> = rows.iter().map(|r| short(kb, *r)).collect();
        let typed: Vec<Vec<usize>> = candidates
            .iter()
            .filter(|split| split.iter().all(|j| !rows.contains(&short(kb, declared[*j]))))
            .cloned()
            .collect();
        if !typed.is_empty() {
            candidates = typed;
        }
    }
    if candidates.len() > 1 {
        if let Some(spec) = kb
            .declaring_scope_symbol(carrier)
            .filter(|s| kb.has_kind(*s, crate::intern::SymbolKind::Sort))
        {
            let bindings: Vec<Value> = provides_rows_of_spec(kb, spec)
                .filter_map(|row| provision_binding_value_at_param(kb, carrier, &row.spec_view))
                .collect();
            let other_canon = kb.canonical_sort_sym(other);
            let mut opens: Vec<Vec<String>> = Vec::new();
            for b in bindings {
                if let Some(c) = constructor_of(kb, &b) {
                    if kb.canonical_sort_sym(c.base) == other_canon {
                        opens.push(c.open.iter().map(|o| short(kb, *o)).collect());
                    }
                }
            }
            candidates.retain(|split| {
                let names: Vec<String> = split.iter().map(|j| short(kb, declared[*j])).collect();
                opens.contains(&names)
            });
        }
    }
    let empty = crate::kb::node_occurrence::empty_span();
    candidates
        .into_iter()
        .map(|split| {
            let ctor_bindings: Vec<(Symbol, Value)> = declared
                .iter()
                .enumerate()
                .filter(|(j, _)| !split.contains(j))
                .filter_map(|(_, q)| {
                    let v = written_at(kb, *q)?;
                    let key = kb.intern(&short(kb, *q));
                    Some((key, v))
                })
                .collect();
            let other_base = kb.make_sort_ref(other);
            let ctor_value = if ctor_bindings.is_empty() {
                Value::term(other_base)
            } else {
                parameterized_value(kb, other_base, &ctor_bindings, empty, None)
            };
            (split, ctor_value)
        })
        .collect()
}

/// Every order-preserving choice of `k` indices out of `0..n`, in lexicographic order.
fn index_subsets(n: usize, k: usize) -> Vec<Vec<usize>> {
    fn go(start: usize, n: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for i in start..n {
            cur.push(i);
            go(i + 1, n, k, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    if k <= n {
        go(0, n, k, &mut Vec::new(), &mut out);
    }
    out
}

/// THE ONE UNIFICATION OF TWO FUNCTION TYPES, whichever spelling each is written in — an
/// `arrow`, a `Function[A, B, E]`, or one of each. Every arrow is a `Function`
/// (kernel-language §4.4: `(p₁: T₁, …, pₙ: Tₙ) -> R @ E` is `Function[A = (p₁: T₁, …), B = R,
/// E = E]`), so the two spellings decompose through [`arrow_parts`] onto the same three parts
/// and relate the same way. `A` through [`unify_arrow_params`]; the result through
/// [`unify_types`]; the rows through [`unify_effect_rows`].
///
/// WI-1084 is why the mixed pair has an arm at all: without one it fell to the subtype fallback,
/// which decomposes but cannot BIND, so `idp[A](x: A) -> A` instantiated to `(x: ?A1) -> ?A1`
/// learned nothing from a `Function[A = Int64, B = Int64]` slot.
///
/// A missing `A` (a `Function` that binds none) is POLYMORPHIC and constrains nothing; so is a
/// missing row — only the `Function` spelling can leave one out, an arrow always carries its
/// `effects` child.
///
/// WI-20260904-60143 — THE PARTS KEEP THE SHORT-CIRCUIT, and that is the line that ticket drew.
/// What had to become total is a list whose order is AUTHORIAL — a parameterized type's
/// bindings, a tuple's fields, and the parameter list `A` reaching [`unify_named_tuple_as`] —
/// because there "which bindings survive a `false`" was a function of how the slots were
/// spelled. `A` / result / row are fixed by the FORM. AND CONTINUING HERE IS UNSOUND, MEASURED:
/// a disagreeing `A` means the two are not the same function, so a result binding taken across
/// it is drawn from two unrelated types —
/// `wi_mdwew_bare_spec_arg_provision_test::ambient_requires_compound_clause_value_is_not_bound_verbatim`
/// went from REFUSED to a clean load with it made total.
pub(super) fn unify_function_types<A: TermView, B: TermView>(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a: &A,
    b: &B,
) -> bool {
    let Some(((a_param, a_result, a_eff), (b_param, b_result, b_eff))) =
        function_parts_at_one_binders(kb, a, b)
    else {
        return false;
    };
    if let (Some(x), Some(y)) = (&a_param, &b_param) {
        if !unify_arrow_params(kb, subst, x, y) {
            return false;
        }
    }
    if !unify_types(kb, subst, &a_result, &b_result) {
        return false;
    }
    match (a_eff, b_eff) {
        (None, _) | (_, None) => true,
        (Some(ae), Some(ee)) => {
            let ae = callable_row(kb, a, ae);
            let ee = callable_row(kb, b, ee);
            unify_effect_rows(kb, subst, &ae, &ee)
        }
    }
}

/// The parts ([`arrow_parts`]) of the function types `a` and `b`, `b`'s own parameters named as
/// `a` names its own at the same positions — so two arrows that differ only in their
/// parameters' names are one type (kernel-language §4.4): `(k: Cell[V = Int64]) -> Unit @
/// {Modify[k]}` and `(j: Cell[V = Int64]) -> Unit @ {Modify[j]}`. `b`'s are unchanged where
/// either records no parameters ([`arrow_own_binders`]) or the two record different counts: a
/// type that records none names none of its own. `None` where either is no function type.
pub(super) fn function_parts_at_one_binders<A: TermView, B: TermView>(
    kb: &mut KnowledgeBase,
    a: &A,
    b: &B,
) -> Option<(FunctionParts, FunctionParts)> {
    let ea = extract_callable_type(kb, a);
    let eb = extract_callable_type(kb, b);
    let a_parts = arrow_parts_extracted(kb, &ea)?;
    let b_parts = arrow_parts_extracted(kb, &eb)?;
    let b_parts = match (extracted_own_binders(kb, &ea), extracted_own_binders(kb, &eb)) {
        (Some(a_binders), Some(b_binders)) => parts_at_binders(kb, &a_binders, &b_binders, b_parts),
        _ => b_parts,
    };
    Some((a_parts, b_parts))
}

/// A function type's parameter tuple, result and row, as [`arrow_parts`] reads them.
pub(super) type FunctionParts = (Option<Value>, Value, Option<Value>);

/// `parts` with each of `theirs` renamed to `mine` at the same position.
fn parts_at_binders(
    kb: &mut KnowledgeBase,
    mine: &[Option<Symbol>],
    theirs: &[Option<Symbol>],
    parts: FunctionParts,
) -> FunctionParts {
    if mine.len() != theirs.len() {
        return parts;
    }
    let renamed: HashMap<Symbol, Symbol> = theirs
        .iter()
        .zip(mine)
        .filter_map(|(theirs, mine)| match (theirs, mine) {
            (Some(theirs), Some(mine)) if theirs != mine => Some((*theirs, *mine)),
            _ => None,
        })
        .collect();
    if renamed.is_empty() {
        return parts;
    }
    let (param, result, eff) = parts;
    (
        param.map(|p| substitute_ref_syms_value(kb, &p, &renamed)),
        substitute_ref_syms_value(kb, &result, &renamed),
        eff.map(|e| substitute_ref_syms_value(kb, &e, &renamed)),
    )
}

/// Decode a `List[record]` of two-field records into `(symbol-field, value-field)`
/// pairs, carrier-agnostic over [`TermView`] — a hash-consed `Term` cons-list OR a
/// `Value::Entity` cons-list (the WI-361 poisoned `named_tuple` `fields` carrier).
/// Shared by a `parameterized`'s `bindings` (`TypeBinding{param, value}`) and a
/// `named_tuple`'s `fields` (`TypeField{name, type}`). `sym_key` names the
/// `Ref`-valued field (read as a `Symbol`), `val_key` the type-valued field (read
/// as a `Value`); a cell that is not a `cons` record or is missing either field is
/// skipped.
pub(crate) fn list_records_to_pairs<V: TermView>(
    kb: &KnowledgeBase,
    list: &V,
    sym_key: &str,
    val_key: &str,
) -> Vec<(Symbol, Value)> {
    let (Some(head_key), Some(tail_key)) = (kb.lookup_symbol("head"), kb.lookup_symbol("tail"))
    else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut next = decode_cons_cell(kb, list, head_key, tail_key, sym_key, val_key, &mut out);
    while let Some(cell) = next {
        next = decode_cons_cell(kb, &cell, head_key, tail_key, sym_key, val_key, &mut out);
    }
    out
}

/// WI-1083 — decode a `List[T]` of BARE elements, carrier-agnostic over [`TermView`]:
/// the element sibling of [`list_records_to_pairs`], which decodes a list whose cells
/// hold two-field RECORDS. A `PolyType`'s `binders` is a `List[Term]` of variables —
/// there is no record to unpack, so reusing the pair decoder would have meant giving
/// each binder a wrapper record it does not have.
///
/// Same cons/nil spine and the same tolerance: a non-`cons` cell simply ends the walk,
/// so a `nil` (or a malformed list) reads as the empty list rather than an error. The
/// one producer is [`crate::kb::load::build_value_list`], whose output this reverses.
pub(crate) fn value_list_elements<V: TermView>(kb: &KnowledgeBase, list: &V) -> Vec<Value> {
    let (Some(head_key), Some(tail_key)) = (kb.lookup_symbol("head"), kb.lookup_symbol("tail"))
    else {
        return Vec::new();
    };
    let mut out = Vec::new();
    if !is_list_cons_cell(kb, list) {
        return out;
    }
    let Some(first) = named_child_value(kb, list, head_key) else {
        return out;
    };
    out.push(first);
    let mut cell = named_child_value(kb, list, tail_key);
    while let Some(c) = cell {
        if !is_list_cons_cell(kb, &c) {
            break;
        }
        match named_child_value(kb, &c, head_key) {
            Some(h) => out.push(h),
            None => break,
        }
        cell = named_child_value(kb, &c, tail_key);
    }
    out
}

/// WI-20260904-50B2K part (c) — is this view the EMPTY list, as opposed to something
/// [`value_list_elements`] merely failed to decode?
///
/// That decoder is deliberately tolerant — "a `nil` (or a malformed list) reads as the empty
/// list rather than an error" — which is exactly the ambiguity the `binders` arm of
/// [`extract_type`] refuses to live with. `binders` can afford to reject an empty answer
/// outright, because a ∀ with no binders is malformed anyway. A CONTEXT may legitimately be
/// empty, so it needs the distinction drawn rather than assumed: `nil` is the head
/// [`crate::kb::load::build_value_list`] writes for an empty list, and anything else that
/// decoded to nothing did not decode.
pub(super) fn value_is_nil_list<V: TermView>(kb: &KnowledgeBase, v: &V) -> bool {
    let Some(nil) = kb.try_resolve_symbol("anthill.prelude.List.nil") else {
        return false;
    };
    matches!(
        v.head(kb),
        ViewHead::Functor { functor: f, .. } if kb.canonical_sym(f) == kb.canonical_sym(nil)
    )
}

/// Is this view a `List.cons` cell? The spine test [`value_list_elements`] and
/// [`decode_cons_cell`] both walk on — ONE owner, so the two decoders cannot come to
/// disagree about what a list cell is.
pub(super) fn is_list_cons_cell<V: TermView>(kb: &KnowledgeBase, v: &V) -> bool {
    match v.head(kb) {
        ViewHead::Functor {
            functor: f, ..
        } => kb.qualified_name_of(f) == "anthill.prelude.List.cons",
        _ => false,
    }
}

/// One step of [`list_records_to_pairs`]: if `cell` is a `cons` record, push its
/// `head` record's `(sym_key, val_key)` pair into `out` and return its `tail` as a
/// [`Value`]; otherwise (nil / non-cons) `None`.
fn decode_cons_cell<V: TermView>(
    kb: &KnowledgeBase,
    cell: &V,
    head_key: Symbol,
    tail_key: Symbol,
    sym_key: &str,
    val_key: &str,
    out: &mut Vec<(Symbol, Value)>,
) -> Option<Value> {
    if !is_list_cons_cell(kb, cell) {
        return None;
    }
    if let Some(rec) = named_child_value(kb, cell, head_key) {
        if let (Some(s), Some(v)) = (
            view_child_sym(kb, &rec, sym_key),
            view_child_value(kb, &rec, val_key),
        ) {
            out.push((s, v));
        }
    }
    named_child_value(kb, cell, tail_key)
}

/// A [`ViewItem`] (which may borrow `kb`) as an owned [`Value`], freeing the
/// caller's `kb` borrow before a `&mut kb` recursion.
pub(super) fn view_item_value(item: &ViewItem) -> Value {
    match item {
        ViewItem::Term(t) => Value::term(*t),
        ViewItem::Value(v) => (*v).clone(),
        ViewItem::Owned(v) => v.clone(),
        // WI-20260904-02ERR: through the choke point, so an arrow param that IS a type
        // variable reads back as `Value::Var` and the σ walks resolve it. Leaving it a
        // `Value::Node` made `resolved_type_is_ground` answer false and skipped
        // `arrow_params_compatible` entirely — a wrong accept (`/code-review`).
        ViewItem::Node(rc) => crate::kb::node_occurrence::occurrence_as_type_value(rc),
    }
}

/// WI-342 P3: resolve a view through the substitution to a `Value` (the
/// carrier-agnostic resolved type). The concrete carrier is recovered via
/// [`TermView::as_bind_value`] — a `TermId` carrier runs the existing
/// `walk_type` (var + sort-alias resolution); a `Value` carrier walks
/// `Value::Term`/`Value::Var` and surfaces the rest (`Value::Node`, entities).
pub(super) fn walk_view(kb: &KnowledgeBase, subst: &Substitution, v: &impl TermView) -> Value {
    match v.as_bind_value() {
        BindValue::Term(t) => walk_term_to_resolved(kb, subst, t),
        BindValue::Value(val) => walk_value_to_resolved(kb, subst, val),
        BindValue::Path(_) => {
            // A discrim-tree var-path is not a type carrier — refuse rather than
            // fabricate one (`Unit` unifies with nothing meaningful here).
            debug_assert!(false, "unify_types: Path carrier in a type position");
            Value::Unit
        }
    }
}

/// Walk a `TermId`-carried type, then surface a non-`Term` `Value` binding the
/// `TermId` walk can't see (`walk_type` narrows to `Value::Term`, skipping
/// non-`Term` bindings).
pub(super) fn walk_term_to_resolved(kb: &KnowledgeBase, subst: &Substitution, t: TermId) -> Value {
    let t2 = walk_type(kb, subst, t);
    if let Term::Var(Var::Global(vid)) = kb.get_term(t2) {
        if let Some(v) = subst.resolve_as_value(*vid) {
            if !matches!(v, Value::Term { .. }) {
                return walk_value_to_resolved(kb, subst, v.clone());
            }
        }
    }
    Value::term(t2)
}

/// Walk a `Value`-carried type through the substitution. `Value::Term` defers to
/// the `TermId` walk; an unbound `Value::Var` resolves through `subst`; every
/// other form (`Value::Node`, entities) is already resolved.
pub(super) fn walk_value_to_resolved(
    kb: &KnowledgeBase,
    subst: &Substitution,
    val: Value,
) -> Value {
    // Iterative + cycle-guarded (WI-417): follow a `Value::Var` binding chain via
    // `resolve_as_value`. A `Value::Term` defers to the (guarded) `walk_type`
    // path; an unbound var / non-var carrier ends the chain. A cyclic `Value::Var`
    // substitution returns a representative instead of recursing forever.
    let mut cur = val;
    let mut visited: SmallVec<[VarId; 4]> = SmallVec::new();
    loop {
        match cur {
            Value::Term { id: t, .. } => return walk_term_to_resolved(kb, subst, t),
            Value::Var(Var::Global(vid)) => {
                if visited.contains(&vid) {
                    return Value::Var(Var::Global(vid));
                }
                match subst.resolve_as_value(vid) {
                    Some(bound) => {
                        visited.push(vid);
                        cur = bound.clone();
                    }
                    None => return Value::Var(Var::Global(vid)),
                }
            }
            // WI-20260904-02ERR: THE THIRD SPELLING OF A TYPE VARIABLE, chased exactly like
            // the two above. The doc's "every other form is already resolved" stopped being
            // true when a variable gained the occurrence carrier: a `TypeNode::Var` returned
            // as-is is an UNWALKED var, so a BOUND one would be compared structurally
            // against its own binding and mismatch.
            Value::Node(ref occ) if occ_type_var_global(occ).is_some() => {
                let vid = occ_type_var_global(occ).expect("guarded by the arm");
                if visited.contains(&vid) {
                    return cur;
                }
                match subst.resolve_as_value(vid) {
                    Some(bound) => {
                        visited.push(vid);
                        cur = bound.clone();
                    }
                    None => return cur,
                }
            }
            other => return other,
        }
    }
}

/// WI-394: a `TermId`-consuming caller that walked a var which actually
/// resolved to a non-`Term` carrier (a `Value::Node` denoted / written
/// effect-row binding) would misread the bare var as unresolved — both
/// `walk_type` and `walk_type_deep` deliberately STOP at a non-`Term`
/// binding, returning the var unchanged. Surface such a binding by lowering
/// it faithfully to a `TermId` (`value_to_term`, lossless for a `Node` via
/// WI-390 `occurrence_to_term`). A `Term` binding or an unbound var returns `walked`
/// unchanged. A type variable bound to a carrier with no term form is a malformation of
/// whatever bound it, and panics naming it.
/// Callers that can consume a `Value` directly should instead walk via
/// `walk_term_to_resolved` / `walk_value_to_resolved`; this is the bridge for
/// the sites that genuinely need a `TermId` (storage / structural compare).
pub(super) fn surface_node_binding_to_term(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    walked: TermId,
) -> TermId {
    let vid = match kb.get_term(walked) {
        Term::Var(Var::Global(vid)) => *vid,
        _ => return walked,
    };
    let bound = match subst.resolve_as_value(vid) {
        Some(v) if !matches!(v, Value::Term { .. }) => v.clone(),
        _ => return walked,
    };
    value_to_term(kb, &bound).expect("a type variable is bound to a type, which has a term")
}

/// The logic-var id a resolved type *is*, if any — a hash-consed
/// `Term::Var(Global)` or a `Value::Var(Global)`.
pub(super) fn resolved_var(kb: &KnowledgeBase, r: &Value) -> Option<VarId> {
    match r {
        Value::Term { id: t, .. } => match kb.get_term(*t) {
            Term::Var(Var::Global(vid)) => Some(*vid),
            _ => None,
        },
        Value::Var(Var::Global(vid)) => Some(*vid),
        // WI-20260904-02ERR: the occurrence-carried spelling. Its absence here was the
        // single most consequential `_ =>` in the census: `unify_types` asks this before
        // its structural arms, so a `TypeNode::Var` read as "not a variable" fell through
        // to a STRUCTURAL comparison and an identity lambda's `?param` stopped unifying
        // with `Int64` — MEASURED as "type mismatch in main.return (op-return): expected
        // Int64, got ??param" on `let f = lambda x -> x  f(7)`.
        Value::Node(occ) => occ_type_var_global(occ),
        _ => None,
    }
}

/// WI-20260904-02ERR: the `VarId` of an occurrence that IS a flex type variable, else
/// `None`. One reader for the shape, so the σ walk and the unifier cannot disagree about
/// what counts as a variable.
fn occ_type_var_global(occ: &Rc<NodeOccurrence>) -> Option<VarId> {
    match occ.as_type() {
        Some(TypeNode::Var(Var::Global(vid))) => Some(*vid),
        _ => None,
    }
}

/// Bind `vid` to a resolved type by its carrier (WI-342 P3): `bind_term` for a
/// hash-consed `TermId`, `bind_value` for any other `Value` carrier. `other` that is `vid`
/// itself, on any carrier, binds nothing and agrees. `false`, binding nothing, where `vid`
/// occurs in `other` read through σ ([`occurs_through`]): no finite type solves the binding,
/// and the pair is recorded in `subst.occurs_refusals` for a caller that reports it
/// ([`no_finite_type_since`]).
pub(super) fn bind_resolved(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    vid: VarId,
    other: Value,
) -> bool {
    // The identity fast-path of `unify_types` compares carriers: `Term::Var(v)` against
    // `Value::Var(v)` reaches here as `v` against itself, and a caller that hands an unwalked
    // variable may hand one whose links end at `vid`.
    if let Some(w) = resolved_var(kb, &other) {
        let end = sigma_chain_end(kb, subst, w).and_then(|end| kb.value_global_var(end));
        if w == vid || end == Some(vid) {
            return !subst.is_contradiction();
        }
    }
    if occurs_through(kb, subst, vid, &other) {
        subst.occurs_refusals.push((vid, other));
        return false;
    }
    match other {
        Value::Term { id: t, .. } => subst.bind_term(kb, vid, t),
        other => subst.bind_value(kb, vid, other),
    }
    !subst.is_contradiction()
}

/// The refusal of an argument whose unification with its parameter's type refused a binding
/// for its variable occurring in it: the first such refusal `subst` recorded at or after
/// `from` ([`Substitution::occurs_refusals`]'s length before the unify), the variable and the
/// type it would have held read through σ. `None` where the unify recorded none — its failure,
/// if it failed, is another relation's to judge.
#[track_caller]
pub(super) fn no_finite_type_since(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    from: usize,
    context: TypeErrorContext,
    span: Option<Span>,
) -> Option<TypeError> {
    let (vid, holds) = subst.occurs_refusals.get(from)?.clone();
    let holds = resolve_type_deep_value(kb, subst, &holds);
    // A variable a type parameter of the call is linked to — a `let`-held lambda's binder, which
    // the call's `A` was bound to — is named by that parameter, the earliest where several are:
    // the program says `A`, and the binder's own variable prints as no name it wrote.
    let parameter = (!kb.is_canonical_type_param_var(vid))
        .then(|| {
            let mut linked: SmallVec<[VarId; 2]> = subst
                .iter()
                .map(|(v, _)| *v)
                .filter(|&v| {
                    kb.is_canonical_type_param_var(v)
                        && sigma_chain_end(kb, subst, v)
                            .is_some_and(|end| kb.value_global_var(end) == Some(vid))
                })
                .collect();
            linked.sort_by_key(|v| v.raw());
            linked.first().copied()
        })
        .flatten();
    let (var, holds) = match parameter {
        Some(p) => {
            let mut renamed = Substitution::new();
            renamed.bind_value(kb, vid, Value::Var(Var::Global(p)));
            let holds = resolve_type_deep_value(kb, &renamed, &holds);
            (Value::Var(Var::Global(p)), holds)
        }
        None => (Value::Var(Var::Global(vid)), holds),
    };
    Some(TypeError::NoFiniteType {
        span,
        context,
        var,
        holds,
        site: TypeError::here(),
    })
}

/// The occurs check unification asks: does `vid` occur in `v` read through σ — in `v`, or in
/// the binding of a variable `v` holds, at any depth? `B := List[T = A]` beside `A := List[T =
/// B]` holds no `B` as written, and is `B` inside itself once `A` is read; a deep reader of
/// such a σ does not return. A bare head naming a sort-level type parameter is that
/// parameter's variable here, as it is to [`walk_type`] ([`bare_head_param_var`]). Each
/// variable's binding is read once, so a σ that already holds a cycle is read to an end.
pub(super) fn occurs_through(
    kb: &KnowledgeBase,
    subst: &Substitution,
    vid: VarId,
    v: &impl TermView,
) -> bool {
    fn reaches(
        kb: &KnowledgeBase,
        subst: &Substitution,
        vid: VarId,
        read: &std::cell::RefCell<SmallVec<[VarId; 8]>>,
        w: VarId,
    ) -> bool {
        if w == vid {
            return true;
        }
        if read.borrow().contains(&w) {
            return false;
        }
        read.borrow_mut().push(w);
        subst
            .resolve_as_value(w)
            .is_some_and(|bound| view_holds_var(kb, bound, &|x| reaches(kb, subst, vid, read, x)))
    }
    let read = std::cell::RefCell::new(SmallVec::new());
    view_holds_var(kb, v, &|w| reaches(kb, subst, vid, &read, w))
}

/// Short functor name of a resolved type, carrier-agnostically (via [`TermView`]).
pub(super) fn resolved_functor_name<'a>(
    kb: &'a KnowledgeBase,
    r: &impl TermView,
) -> Option<&'a str> {
    // WI-436: a bare `Ref(c)` is the 0-ary application of `c` — read its functor
    // symbol off either spelling (`functor_sym` accepts both `Functor` and
    // `Ref`), so a 0-ary EffectExpression / reflect constructor canonicalized to
    // the bare `Ref` (`empty_row`, `wildcard`, …) is still recognized by name.
    r.head(kb).functor_sym().map(|sym| kb.local_name_of(sym))
}

/// WI-342 P3: unify two `denoted` types by their carried value. For the value
/// forms produced today the carried value is an `Expr::Ref(sym)` / `Term::Ref`
/// occurrence — both expose `ViewHead::Ref` — so two `denoted` unify iff their
/// value refers to the same symbol. Works cross-carrier (a ground
/// `denoted(Ref(c))` unifies with a `Value`-carried `denoted(Node(Ref(c)))`),
/// which is what lets P3 run while loaders stay on the legacy path.
pub(super) fn unify_denoted_view<A: TermView, B: TermView>(
    kb: &mut KnowledgeBase,
    a: &A,
    b: &B,
) -> bool {
    // Sequential (not a single tuple) so each `&mut kb` borrow is released
    // before the next — `denoted_ref_sym` interns the `value` field symbol.
    let sa = denoted_ref_sym(kb, a);
    let sb = denoted_ref_sym(kb, b);
    match (sa, sb) {
        (Some(sa), Some(sb)) => {
            if sa == sb {
                return true;
            }
            // ALPHA-EQUIVALENCE of a binder-naming effect target — §5.5. Two arrows
            // compared whole have their own parameters renamed to one another's first
            // ([`function_parts_at_one_binders`]), and their labels meet here as one symbol. What
            // meets here as two is a label a row variable was made to LACK — a
            // label over a callback's parameter, held in σ ([`Substitution::add_lacks`],
            // [`callback_at_slot`]) — compared with a label over another callback's
            // parameter, a provider member's against its spec's: no arrow around the
            // pair renames it, and the two are one where they stand at one position
            // among their callbacks' parameters (`Strm.each.f.k`, `Each.each.f.k`).
            //
            // SOUNDNESS INVARIANT (position-only comparison), which is local to
            // this site and NOT in the spec: a raw `Modify[CallbackParam]` label
            // exists ONLY inside its own callback arrow's `effects` child, or a lacks
            // set taken from one — `region::op_boundary_effects` re-keys any callback
            // Modify to a concrete op place (input / result), or drops it, before it
            // reaches a top-level op effect row. Keep callback-Modify labels
            // arrow-local.
            match (
                callback_binder_position(kb, sa),
                callback_binder_position(kb, sb),
            ) {
                (Some(pa), Some(pb)) => pa == pb,
                _ => false,
            }
        }
        // WI-302: a non-`Ref` carried value — a COMPOUND value FIELD-PATH
        // (`c.contents` / `result.a`, a `DotApply` chain) — compares by STRUCTURAL
        // equality of the two carried value occurrences. The value is opaque (it
        // INDEXES the type; there is no binding to unify, exactly as the `sa == sb`
        // Ref arm is plain identity), so two such denoteds are the same type iff their
        // value paths are structurally identical — `Modify[c.contents]` unifies with
        // `Modify[c.contents]` but not `Modify[d.contents]`. (A literal carried value
        // compares structurally too; a bound-name nested apply still needs alpha-aware
        // comparison — deferred, and `views_structurally_equal` conservatively refuses
        // it, never a wrong accept.)
        _ => {
            let value_key = kb.intern("value");
            match (a.named_arg(kb, value_key), b.named_arg(kb, value_key)) {
                (Some(va), Some(vb)) => views_structurally_equal(kb, &va, &vb),
                _ => false,
            }
        }
    }
}

/// WI-341 alpha-equivalence: the 0-based position of a `CallbackParam` binder
/// among its callback's parameters — its alpha-canonical identity. `None` for a
/// non-binder symbol (an op param / result / sort), which is compared by
/// identity instead. The parent callable is the place's qualified name minus its
/// last segment (`<op>.f.a` → `<op>.f`), and its ordered params are on its symbol
/// (`SymbolTable::arg_places`).
pub(super) fn callback_binder_position(kb: &KnowledgeBase, sym: Symbol) -> Option<usize> {
    let callback = callback_of_place(kb, sym)?;
    kb.symbols
        .arg_places(callback)
        .iter()
        .position(|&p| p == sym)
}

/// The callback a `CallbackParam` place is a parameter of (`<op>.f.a` → `<op>.f`); `None` for
/// any other symbol.
fn callback_of_place(kb: &KnowledgeBase, sym: Symbol) -> Option<Symbol> {
    if !kb.kinds(sym).is_place(crate::intern::SymbolKind::CallbackParam) {
        return None;
    }
    let qn = kb.qualified_name_of(sym);
    let parent_qn = qn.rsplit_once('.').map(|(p, _)| p)?;
    kb.try_resolve_symbol(parent_qn)
}

/// The symbol a `denoted`'s `value` child refers to, if it is a NAME-shaped
/// occurrence — read carrier-agnostically through [`TermView`]. `intern` (not
/// `lookup_symbol`) so the read is robust in a KB that hasn't interned the
/// well-known `value` field symbol (a production KB always has via stdlib load).
///
/// WI-20260902-CZJ2N: the arity pin is the retired `ViewHead::Ref` variant. Two
/// `denoted` types unify iff their value refers to the SAME SYMBOL, so an APPLIED
/// value (`some(?x)`) must keep answering `None` here and fall to the structural
/// comparison, not report `some`.
fn denoted_ref_sym(kb: &mut KnowledgeBase, r: &impl TermView) -> Option<Symbol> {
    let value_key = kb.intern("value");
    let child = r.named_arg(kb, value_key)?;
    match child.head(kb) {
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        } => Some(s),
        _ => None,
    }
}

/// Occurs check over a [`TermView`] (the `Value`-carried analog of
/// [`occurs_in`]): does `vid` appear anywhere inside `v`, as written?
pub(super) fn occurs_in_view(kb: &KnowledgeBase, vid: VarId, v: &impl TermView) -> bool {
    view_holds_var(kb, v, &|w| w == vid)
}

/// Does `v` hold a type variable — a flex `Global`, or a bare head naming a sort-level type
/// parameter, read as its variable ([`view_holds_var`])?
pub(super) fn holds_a_type_var(kb: &KnowledgeBase, v: &impl TermView) -> bool {
    view_holds_var(kb, v, &|_| true)
}

/// Does `v` hold a type variable that is no declared type parameter's own — one inference
/// still has to solve ([`KnowledgeBase::is_canonical_type_param_var`])?
pub(super) fn holds_an_unsolved_type_var(kb: &KnowledgeBase, v: &impl TermView) -> bool {
    view_holds_var(kb, v, &|w| !kb.is_canonical_type_param_var(w))
}

/// Does `v` hold a variable `hit` answers for — a flex `Global` it names, or one a bare head
/// naming a sort-level type parameter stands for ([`bare_head_param_var`])? The walk of
/// both occurs checks, [`occurs_in_view`] as written and [`occurs_through`] through σ.
///
/// A `Value::Node` type is walked completely via [`occ_holds_var`] (which reads
/// the occurrence storage directly), not through the view alone — belt-and-braces
/// so a var nested in a parameterized binding / named-tuple field can't be missed,
/// which would let `bind_resolved` create a cyclic binding. A hash-consed type is
/// walked as the term it is ([`term_holds_var`]); every other carrier uses the view walk.
fn view_holds_var(kb: &KnowledgeBase, v: &impl TermView, hit: &dyn Fn(VarId) -> bool) -> bool {
    match v.as_bind_value() {
        // A hash-consed type is walked where it is stored ([`occurs_in`], which says why):
        // the two checks ask one question of a leaf, and this is nearly every binding.
        BindValue::Term(t) => return term_holds_var(kb, t, hit),
        BindValue::Value(Value::Node(occ)) => return occ_holds_var(kb, &occ, hit),
        _ => {}
    }
    match v.head(kb) {
        // Only a flex `Global` can be the var being bound; a `Rigid` / `DeBruijn`
        // head is a distinct constant/binder and never occurs as `vid` (it would
        // formerly have read as `Opaque` and fallen through to `false`).
        ViewHead::Var(x) => x.as_global().is_some_and(hit),
        head @ ViewHead::Functor {
            pos_arity,
            named_arity,
            ..
        } => {
            // WI-20260911-7TN1Q: a BARE head naming a sort-level type parameter IS an
            // occurrence of that parameter's variable — [`bare_head_param_var`], the one
            // predicate [`occurs_in`] asks too.
            if pos_arity == 0 && named_arity == 0 {
                return bare_head_param_var(kb, &head).is_some_and(hit);
            }
            view_any_child(kb, v, pos_arity, |c| view_holds_var(kb, c, hit))
        }
        _ => false,
    }
}

/// Complete occurs-check over a `Value::Node` occurrence spine — walks ALL
/// children (including the bindings/fields the [`TermView`] doesn't expose for
/// Rep-A `parameterized`/`named_tuple`). A ground `TypeChild` defers to the
/// hash-consed [`term_holds_var`]; a poisoned child recurses.
fn occ_holds_var(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, hit: &dyn Fn(VarId) -> bool) -> bool {
    let child = |kb: &KnowledgeBase, c: &TypeChild| match c {
        TypeChild::Interned(t) => term_holds_var(kb, *t, hit),
        TypeChild::Node(n) => occ_holds_var(kb, n, hit),
    };
    if let Some(tn) = occ.as_type() {
        return match tn {
            // WI-20260904-02ERR: THE OCCURS CHECK'S WHOLE SUBJECT. Its interned twin is
            // caught by `occurs_in` through the `Interned` arm; missing it here would let
            // `?T := List[?T]` through and build an infinite type.
            TypeNode::Var(Var::Global(w)) => hit(*w),
            TypeNode::Var(_) => false,
            TypeNode::Aliased { stands_for, .. } | TypeNode::Defaulted { stands_for, .. } => {
                child(kb, stands_for)
            }
            // A `denoted`'s carried value is a VALUE reference — an `Expr::Ref` or a
            // WI-302 field-access path (`c.contents`, a `DotApply` chain over value
            // Refs + field names) — never a type var, so it cannot capture `vid`.
            TypeNode::Denoted { .. } => false,
            TypeNode::Parameterized { base, bindings } => {
                child(kb, base) || bindings.iter().any(|(_, c)| child(kb, c))
            }
            TypeNode::EffectsRows { effects_expr } => child(kb, effects_expr),
            TypeNode::Arrow {
                param,
                result,
                effects,
                binders: _,
            } => child(kb, param) || child(kb, result) || child(kb, effects),
            // WI-361: `fields` is the `Value`-carried `List[TypeField]`; the
            // view walk descends its cons cells + records and
            // into any poisoned (`Value::Node`) field type via `occ_holds_var`.
            TypeNode::NamedTuple { fields } => view_holds_var(kb, fields, hit),
            // WI-397: the receiver occurrence + the ground `member` ref.
            TypeNode::ExprCarried { value, member } => child(kb, value) || child(kb, member),
            // WI-1083: an occurs-check asks whether binding `vid` here would build a
            // cycle, so BOTH lists are searched — a bound occurrence is still an
            // occurrence, and reporting it is the conservative direction (a missed
            // occurrence is an infinite type, a spurious one only refuses a binding).
            TypeNode::PolyType {
                binders,
                context,
                body,
            } => {
                view_holds_var(kb, binders, hit)
                    || view_holds_var(kb, context, hit)
                    || child(kb, body)
            }
        };
    }
    if let Some(en) = occ.as_effect_expr() {
        return match en {
            EffectExprNode::Present { label } | EffectExprNode::Absent { label } => {
                child(kb, label)
            }
            // WI-478: the var may occur in the label (a `TypeChild`) or inside the
            // guard's `Value`-carried goal list (`occurs_in_view`, as NamedTuple).
            EffectExprNode::Guarded { label, guard } => {
                child(kb, label) || view_holds_var(kb, guard, hit)
            }
            EffectExprNode::Merge { left, right } => child(kb, left) || child(kb, right),
            EffectExprNode::Open { tail } => child(kb, tail),
            EffectExprNode::EmptyRow => false,
        };
    }
    false
}

/// The `TermId`-only structural dispatch (functor-pair match) — reached from
/// [`unify_types`] only when both sides resolve to a hash-consed `Term`.
///
/// WI-342 dispatch consolidation: the `parameterized` and `arrow` arms now route
/// through the carrier-agnostic [`unify_parameterized_view`] / [`unify_function_types`]
/// (wrapping each ground `TermId` in [`TermIdView`]) — one implementation per
/// relation, shared with the `Value`-carrier path in [`unify_view_structural`].
/// The remaining arms stay `TermId`-specific because they have no `Value`-carried
/// counterpart yet (`unify_parameterized_with_sort_ref`, `unify_named_tuple`) or
/// are deliberately weaker here than the row algorithm
/// (`effects_rows`-vs-`effects_rows`, see [`unify_view_structural`]).
fn unify_term_dispatch(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a_resolved: TermId,
    b_resolved: TermId,
) -> bool {
    // WI-361: dispatch on the canonical form tag so a term-backed `Ref(S)` /
    // `Fn{S,named}` routes through the same arms as the deep `sort_ref` /
    // `parameterized` (identical to the raw functor name on the deep form).
    let a_functor = type_dispatch_name(kb, a_resolved);
    let b_functor = type_dispatch_name(kb, b_resolved);

    match (a_functor, b_functor) {
        // WI-342 dispatch consolidation: the `parameterized` / `arrow` arms route
        // through the carrier-agnostic `*_view` relations (wrapping each ground
        // `TermId` in `TermIdView`) — one implementation per relation, no
        // term-specific twin to drift from. The `*_view` fns are byte-equivalent
        // to the deleted `unify_parameterized` / `unify_arrow` for the TermId
        // carrier (same base/param/result/binding logic + empty-row synthesis).
        (Some("parameterized"), Some("parameterized")) => {
            unify_parameterized_view(kb, subst, &TermIdView(a_resolved), &TermIdView(b_resolved))
        }
        (Some("parameterized"), Some("sort_ref")) => unify_parameterized_with_sort_ref(
            kb,
            subst,
            &TermIdView(a_resolved),
            &TermIdView(b_resolved),
        ),
        (Some("sort_ref"), Some("parameterized")) => unify_parameterized_with_sort_ref(
            kb,
            subst,
            &TermIdView(b_resolved),
            &TermIdView(a_resolved),
        ),
        // The term-dispatch twin of the view arms — one type, two spellings.
        (Some("arrow"), Some("arrow"))
        | (Some("arrow"), Some("parameterized"))
        | (Some("parameterized"), Some("arrow")) => {
            unify_function_types(kb, subst, &TermIdView(a_resolved), &TermIdView(b_resolved))
        }
        (Some("named_tuple"), Some("named_tuple")) => {
            unify_named_tuple(kb, subst, &TermIdView(a_resolved), &TermIdView(b_resolved))
        }
        (Some("effects_rows"), Some("effects_rows")) => {
            // WI-441 (was the WI-320 structural inner-unify): the FULL row
            // algorithm — the structural form was order-sensitive over
            // `merge`, rejecting equal rows written in different orders.
            unify_effect_rows(kb, subst, &TermIdView(a_resolved), &TermIdView(b_resolved))
        }
        _ => {
            // WI-441: a pair with one ROW-shaped side (a bare `open(?ρ)`
            // binding vs a rigid row var, etc.) is a row comparison — see
            // the view-dispatch twin.
            if value_is_row_shaped(kb, &TermIdView(a_resolved))
                || value_is_row_shaped(kb, &TermIdView(b_resolved))
            {
                unify_effect_rows(kb, subst, &TermIdView(a_resolved), &TermIdView(b_resolved))
            } else {
                types_compatible(kb, subst, &TermIdView(a_resolved), &TermIdView(b_resolved))
            }
        }
    }
}

/// `parameterized(B, [P = V, …])` against the bare `sort_ref(B)`: COMPATIBLE BY WIDTH, and
/// nothing is bound. A bare reference writes no slot — each is open (kernel-language §8.1) —
/// so there is nothing on its side for the written bindings to disagree with, and nothing
/// of theirs for it to take.
///
/// WI-20261001-80ZV8, stage (e) of proposal 070 — IT USED TO BIND: each written binding went
/// into the sort's CANONICAL parameter variable, the "canonical channel" by which a member
/// declared with a bare receiver (`reverse(xs: List)` inside `sort List`) reached its
/// argument's element — the implicit self tie, on the unifier's side. No declaration reaches
/// the typer with its own sort bare any more (`Self` writes this instance; a reference that
/// leaves a slot out is the sort at `?`), and the one reader that had been left to it reads
/// the sort at its own parameters instead (a constructor meeting its expected type:
/// `check_constructor_iter`, `ctor_field_expected`). MEASURED with the binding off and those
/// two not yet changed: 10 rows of the whole workspace failed, every one through them.
///
/// A sort_ref to an alias resolves to its shape first (WI-381), so the alias's fixed
/// bindings are enforced against the parameterized side; a base mismatch, or a side that is
/// not what its name says, falls back to the plain compatibility relation.
pub(super) fn unify_parameterized_with_sort_ref<P: TermView, S: TermView>(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    parameterized: &P,
    sort_ref: &S,
) -> bool {
    // WI-361: read base form-agnostically — deep `parameterized(base, bindings)` OR
    // term-backed `Fn{S, named}`. WI-342: carrier-agnostic over [`TermView`].
    let TypeExtractor::Parameterized {
        base: pbase_sym, ..
    } = extract_type(kb, parameterized)
    else {
        return types_compatible(kb, subst, parameterized, sort_ref);
    };
    let Some(sref_sym) = extract_sort_ref_sym(kb, sort_ref) else {
        return types_compatible(kb, subst, parameterized, sort_ref);
    };
    // WI-381: a sort_ref to a structured (ground) defined-type / alias resolves to its
    // underlying shape first — `IntStream` ⟹ `Stream[T = Int]` — so the alias's fixed
    // bindings are ENFORCED against the parameterized side. Re-dispatch through `unify_types`.
    if let Some(shape) = resolve_alias_shape(kb, sref_sym) {
        return unify_types(kb, subst, parameterized, &TermIdView(shape));
    }
    if pbase_sym != sref_sym {
        return unify_through_refinement(kb, subst, sort_ref, sref_sym, parameterized, pbase_sym)
            || types_compatible(kb, subst, parameterized, sort_ref);
    }
    true
}

/// `refining`, headed by `sa`, which refines `sb`, the sort of the application `refined`, through
/// `requires`, unified with it through the instance of `sb` the clauses give `refining`,
/// where exactly one answer fits ([`refinement_unifiers`]): `takeAt[Y](x: Wide[W = Y])` given a
/// `Narrow` under `requires Wide[W = Int64]` binds `Y` to `Int64`, and given a `Narrow2[Q =
/// String]` under `requires Wide[W = Q]` binds it to `String`. `false`, binding nothing, where
/// `refining`'s sort does not refine `refined`'s, where no instance fits, and where several give
/// different answers (`requires Wide[W = Int64]` beside `requires Wide[W = String]`): no clause
/// says which, and the caller reads the pair as it would without this. Its `true` is a binding,
/// as unification's is, whichever side the caller put first: whether a value of the one type is
/// admitted at the other is the subtype relation's question.
pub(super) fn unify_through_refinement<A: TermView, B: TermView>(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    refining: &A,
    sa: Symbol,
    refined: &B,
    sb: Symbol,
) -> bool {
    if nominal_leg(kb, sa, sb) != Some(NominalLeg::Refines) {
        return false;
    }
    match <[Substitution; 1]>::try_from(refinement_unifiers(kb, subst, refining, sa, refined, sb)) {
        Ok([one]) => {
            *subst = one;
            true
        }
        Err(_) => false,
    }
}

/// Occurs check: does `vid` appear anywhere inside `term`?
///
/// WI-20260911-7TN1Q: "appear" includes a BARE head NAMING the variable's parameter —
/// the spelling a written `T` inside `sort Box[T]` actually lowers to. See
/// [`sort_param_ref_is_var`] for why that is the walk's own rule and not a widening, and
/// [`bare_head_is_param_var`] for which heads are bare.
///
/// The children are walked on the term directly rather than through [`occurs_in_view`]:
/// this is the check every hash-consed binding in [`bind_resolved`] pays, and the view's
/// `named_keys` allocates per node. What the two must not differ on is the LEAF — the
/// question WI-20260923-N3W68 (#4) found them answering two ways — and that is one
/// predicate.
pub(super) fn occurs_in(kb: &KnowledgeBase, vid: VarId, term: TermId) -> bool {
    term_holds_var(kb, term, &|w| w == vid)
}

/// [`view_holds_var`] on the term carrier, walked where the term is stored.
fn term_holds_var(kb: &KnowledgeBase, term: TermId, hit: &dyn Fn(VarId) -> bool) -> bool {
    term_any_subterm(kb, term, &|t, node| match node {
        Term::Var(Var::Global(v)) => hit(*v),
        // An interior node is not an occurrence itself; the walk descends it.
        Term::Fn {
            pos_args,
            named_args,
            ..
        } if !pos_args.is_empty() || !named_args.is_empty() => false,
        // A leaf: `Ref(p)`, the nullary `Fn{p}`, an `Ident`, a literal, a non-flex var.
        _ => bare_head_param_var(kb, &TermIdView(t).head(kb)).is_some_and(hit),
    })
}

/// WI-20260923-N3W68 (#4) — the variable of the sort-level type parameter a BARE view head
/// names, if it names one. The leaf question of BOTH occurs checks, asked of the view head so
/// they cannot disagree about which spellings are bare.
///
/// They did. [`occurs_in`] matched `Term::Ref` alone while [`occurs_in_view`] matched any
/// nullary functor head, which on a `TermId` also covers the WI-359 nullary `Fn{p}` — the
/// spelling a `SymbolKind::Sort` name KEEPS under the WI-20260902-CZJ2N canon
/// (`nullary_name_canons_to_ref`), and that `make_name_term_from_sym` mints for a sort
/// parameter. [`walk_type`]'s alias hop reads its subject through `extract_sort_ref_sym`
/// → [`type_head`], where both spellings are one nullary head, so it chased the `Fn`
/// spelling while the `TermId` occurs check did not see it: a binding
/// `?T := Opt[T = Fn{Box.T}]` passed the check and was cyclic through the alias — the
/// WI-7TN1Q stack overflow, one spelling over. An `Ident` is NOT bare here, and is not in
/// `walk_type`'s hop either: [`type_head`] reads a `ViewHead::Ident` as `Error`.
///
/// MEASURED, and the reason the fix ships with a unit row rather than a program: across
/// `stdlib/`, `examples/github-todo`, `rustland/anthill-todo/anthill` and the workspace
/// suite (7410 tests), a temporary probe on the missed arm fired ZERO times, and none on
/// the `Fn` spelling reaching `walk_type`'s hop either. No source spelling brings the `Fn`
/// form to a binding today, so the widening refuses nothing any corpus writes.
fn bare_head_param_var(kb: &KnowledgeBase, head: &ViewHead) -> Option<VarId> {
    match head {
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        } => sort_param_ref_var(kb, *s),
        _ => None,
    }
}

/// WI-20260911-7TN1Q — the variable `Var::Global(vid)` that is the `SortAlias` target of
/// `sym`, where `sym` is a sort-level type PARAMETER. The alias-aware half of the occurs
/// check, asked of a bare head by [`bare_head_param_var`] for both [`occurs_in`] and
/// [`occurs_in_view`].
///
/// MIRRORS [`walk_type`]'S ALIAS HOP EXACTLY — the same `is_sort_param_symbol` gate and
/// the same `resolve_sort_alias` read — and that correspondence is the whole
/// justification: the occurs check must refuse precisely the bindings the σ walk can
/// chase, no more. A written `T` inside `sort Box[T]` lowers to `Term::Ref(Box.T)`, the
/// parameter's SYMBOL, not to its variable; `walk_type` resolves that `Ref` back to
/// `?T_Box`, so `?T_Box := Option[T = Ref(Box.T)]` is cyclic THROUGH THE ALIAS and
/// `walk_type_deep_g` chased it until the stack ended (WI-20260911-7TN1Q, reachable from
/// WI-841 on; `wi_7tn1q_occurs_check_sort_alias_test` carries the six programs).
///
/// THE `is_sort_param_symbol` GATE IS NOT LOAD-BEARING, and saying so is the honest half:
/// a top-level `sort Term = ?` in `anthill.reflect` also has a `SortAlias`-to-`Var` entry,
/// and MEASURED with the gate forced open (`if false && !is_sort_param_symbol`) the three
/// corpora load with identical fact/rule counts and `anthill-core`'s 6045 tests pass. It
/// stays because the CORRESPONDENCE with `walk_type` is the entire argument for this arm's
/// scope — an occurs check that refused more than the walk can chase would be refusing
/// bindings for no reason — not because a row needs it. `walk_type` states the same gate's
/// purpose at its own site.
///
/// WHAT NAMING THE VARIABLE IS FOR, by contrast, is measured: answering "is `sym` ANY sort
/// parameter" instead of "which one" refuses `Duo.pairOf[A = Box[T = T]]()` written
/// inside `sort Box[T]`, a legitimate program — back-out (E) of the test file, 1 red.
///
/// THE CENSUS, with a temporary probe on every firing: the arm fires NOWHERE in `stdlib/`,
/// `examples/github-todo`, `rustland/anthill-todo/anthill`, or the workspace suite —
/// only on the programs the test file names.
fn sort_param_ref_var(kb: &KnowledgeBase, sym: Symbol) -> Option<VarId> {
    if !is_sort_param_symbol(kb, sym) {
        return None;
    }
    match kb.get_term(resolve_sort_alias(kb, sym)?) {
        Term::Var(Var::Global(v)) => Some(*v),
        _ => None,
    }
}

/// Like [`walk_type`] but recurses into `Term::Fn` children so Var bindings propagate
/// into nested positions like `Option[T = Var(vid)]`. PURE σ-propagation: a NEUTRAL head
/// (`RigidProjection` / `ExprCarried`) is an inert leaf — the walk never σ-substitutes or
/// δ-grounds it (see [`walk_type_deep_g`]). The call-site result-resolve points use the
/// grounding sibling [`resolve_type_deep_value`]; internal unification keeps using the shallow
/// `walk_type` since the per-functor `unify_parameterized` / `unify_arrow` arms already
/// recurse structurally.
pub(super) fn walk_type_deep(kb: &mut KnowledgeBase, subst: &Substitution, ty: TermId) -> TermId {
    walk_type_deep_g(kb, subst, ty, false)
}

/// WI-453 (§5.4 concrete fill): if `functor` is a marked carrier (a type-param with a
/// `SortAlias → Var`, WI-452) that has FILLED to a CONCRETE constructor through `subst`
/// (`F := Option`, `F := Pair[A = Int64]`), return that constructor ([`constructor_of`]). An
/// unfilled / abstract / skolemized carrier — the var resolves to itself, a rigid skolem, or
/// another sort-param — yields `None`, so the application keeps its symbol functor (def-site
/// decomposition unaffected; the undischarged fill surfaces as a loud no-instance error at
/// dispatch, not here).
///
/// Proposal 074 stage 8 (H4's rule): the constructor, not a bare sort — it is applied at the
/// application's arguments BY ORDER ([`apply_constructor`]), so `M[T = A]` with `M := Box` is
/// `Box[V = A]`. MEASURED before: the fill kept the application's keys under the sort, `Box[T =
/// A]`, and a bracket's `[M = Pair[A = Int64]]` filled nothing.
pub(super) fn filled_constructor(kb: &mut KnowledgeBase, subst: &Substitution, functor: Symbol) -> Option<Constructor> {
    let var_t = resolve_sort_alias(kb, functor)
        .filter(|t| matches!(kb.get_term(*t), Term::Var(Var::Global(_))))?;
    // WI-394: walk to a `Value` so a non-`Term` (`Value::Node`) fill is seen
    // through the view; a `Node` that is not a concrete sort application yields
    // `None` ("not filled to a constructor"), the same as a bare var.
    let walked = walk_term_to_resolved(kb, subst, var_t);
    // Still its own variable: unfilled, not a constructor of itself.
    if kb.value_global_var(&walked) == kb.value_global_var(&Value::term(var_t)) {
        return None;
    }
    constructor_of(kb, &walked)
}

/// WI-20261024-XGRKZ — `ty` with each application headed by a higher-kinded parameter that
/// `subst` fills with a concrete sort read as that sort's application: `F[T = Int64]` with `F
/// := Option` is `Option[T = Int64]`. The WI-453 fill of the grounding walk
/// ([`walk_type_deep_g`] with `ground` set) ALONE — no projection is δ-grounded — for a check
/// that reads the pure σ walk and must still see the type an argument is taken at. Sound for
/// the reason the fill is: the application is injective. `None` where nothing is filled.
pub(super) fn fill_higher_kinded_heads(kb: &mut KnowledgeBase, subst: &Substitution, ty: &Value) -> Option<Value> {
    map_type_bottom_up(kb, ty, &mut |kb, node| {
        let TypeExtractor::Parameterized { base, bindings } = extract_type(kb, node) else {
            return None;
        };
        let ctor = filled_constructor(kb, subst, base)?;
        let (span, owner) = site_of(node);
        apply_constructor(kb, &ctor, base, &bindings, span, owner)
    })
}

/// WI-956 — "`s` is a GENUINE CONCRETE sort": not a sort-type-param (an abstract
/// carrier, which must stay abstract and forward), and a name that really plays the
/// sort role. Two readers ask it in the same two lines — [`constructor_of`] on a
/// marked carrier's fill and [`ground_rigid_projection_if_concrete`] on an op
/// type-param's fill — and both mean it as "may I treat this as a carrier now".
///
/// `has_kind`, not the `kind_of` both used to spell — and say the strength of that
/// honestly, because it is NOT the driven half of WI-956. MEASURED over stdlib +
/// anthill-stl: 64 of 2598 symbols are sorts whose ENTITY role registered first (the
/// top-level `entity X(…)` sugar of §6.3 — `reflect.SortInfo`, `prelude.TypeBinding`,
/// …), and `kind_of` answers "not a sort" for every one, which here reads as "the fill
/// is not concrete". A HARDENING, not a fix: no program could be built to observe it,
/// because a kind-hidden sort cannot currently carry the `provides` or the member this
/// grounding reads. The only two ways to make one are that sugar, whose desugared body
/// is exactly one entity, and re-declaring the name with a body — and the re-declared
/// body does not resolve names from its namespace (MEASURED: `provides Resource[…]`
/// inside one reports *unresolved name 'Resource'*), which is its own defect and not
/// this one. Kept anyway: `kind_of` is documented for DISPLAY, and a membership gate
/// that happens to be unreachable is still asking the wrong question. The same misread
/// on the PARENT side is reachable and driven — see [`impl_parent_sort_of_op`].
pub(crate) fn genuine_concrete_sort(kb: &KnowledgeBase, s: Symbol) -> Option<Symbol> {
    if is_sort_param_symbol(kb, s) || !kb.has_kind(s, crate::intern::SymbolKind::Sort) {
        return None;
    }
    Some(s)
}

/// Shared body of [`walk_type_deep`] (`ground = false`, pure σ) and the grounding entry
/// [`resolve_type_deep_value`] (`ground = true`). When `ground` is set, the call-time
/// concrete-fill (δ-reduction) applies: a `RigidProjection` whose subject has resolved
/// (through `subst`) to a CONCRETE sort grounds via [`ground_rigid_projection_if_concrete`]
/// (the §5.4 concrete fill ⟹ CHECK); an abstract-subject projection stays the rigid
/// neutral. Keeping that grounding OUT of the `ground = false` walk is what lets the
/// ordinary σ-walk (rigidify, effect resolution, goal canonicalization) never accidentally
/// ground — or σ-substitute through — a projection's identity slot.
pub(super) fn walk_type_deep_g(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    ty: TermId,
    ground: bool,
) -> TermId {
    let resolved = walk_type(kb, subst, ty);
    match kb.get_term(resolved) {
        Term::Fn { .. } => {
            // PURE σ STOPS AT A NEUTRAL HEAD. A `RigidProjection`'s `subject` and an
            // `ExprCarried`'s receiver are IDENTITY slots — `expr_carried_zeta` compares
            // two neutrals by them STRUCTURALLY, never a unification position — and the
            // WI-392/424 rigidify pass must not rewrite them either (that would erase the
            // identity and the WI-400 non-injectivity `P.K ≢ Q.K`). So the deep walk
            // treats both as inert leaves. δ-grounding a CONCRETE-subject `RigidProjection`
            // (`P.V` with `P := CounterState` ⟹ `CounterState.V`, the §5.4 concrete fill ⟹
            // CHECK) happens ONLY when `ground` is set — i.e. through [`resolve_type_deep_value`]
            // at the call-site result-resolve points — never as a side effect of an
            // ordinary σ-walk.
            let head = type_head(kb, &TermIdView(resolved));
            if matches!(head, TypeHead::RigidProjection) {
                // An instance member's subject is an application (`Storage[C = ?p]` of
                // `Storage[C = ?p].Val`), whose variables are walked as any type's are, and
                // once its carrier is fixed the member is the type the provisions say, on
                // every walk: it names no parameter whose identity a check must keep. The
                // subject of a projection off a parameter or a sort is a name, and stays.
                let (resolved, instance) =
                    walk_instance_member_subject(kb, subst, resolved, ground);
                return if ground || instance {
                    ground_rigid_projection_if_concrete(kb, subst, resolved).unwrap_or(resolved)
                } else {
                    resolved
                };
            }
            if matches!(head, TypeHead::ExprCarried) {
                return resolved;
            }
            // WI-453 (§5.4 concrete fill, INJECTIVE application): when grounding, a
            // parameterized type whose FUNCTOR is a marked carrier `F` filled to a
            // concrete sort `C` grounds its base — `F[T=A]` with `F := Option` ⟹
            // `Option[T=A]` (the table's `F := List` decomposition). Gated on `ground`
            // (the call-site result-resolve points), like the RigidProjection fill: a
            // pure σ walk leaves the symbol functor alone, so the def-site
            // `F[T=A] ≟ F[T=B]` decomposition (base-symbol equality) is untouched. Sound
            // because the application is injective — there is no non-injective neutral
            // identity to protect (that is the §5.3 projection, handled above).
            if ground {
                let functor = match kb.get_term(resolved) {
                    Term::Fn { functor, .. } => Some(*functor),
                    _ => None,
                };
                let filled = functor.and_then(|f| Some((f, filled_constructor(kb, subst, f)?)));
                if let Some((carrier, ctor)) = filled {
                    let named: Vec<(Symbol, TermId)> = match kb.get_term(resolved) {
                        Term::Fn { named_args, .. } => {
                            named_args.iter().map(|(s, t)| (*s, *t)).collect()
                        }
                        _ => Vec::new(),
                    };
                    let walked: Vec<(Symbol, Value)> = named
                        .into_iter()
                        .map(|(s, t)| (s, Value::term(walk_type_deep_g(kb, subst, t, ground))))
                        .collect();
                    let span = crate::kb::node_occurrence::empty_span();
                    if let Some(applied) = apply_constructor(kb, &ctor, carrier, &walked, span, None) {
                        return crate::kb::node_occurrence::value_to_term(kb, &applied)
                            .expect("a constructor applied at types is a type, which has a term");
                    }
                }
            }
            kb.map_fn_children(resolved, |kb, child| {
                walk_type_deep_g(kb, subst, child, ground)
            })
        }
        _ => resolved,
    }
}

/// The type an instance member `v` reads to where `subst` fixes its carrier
/// ([`instance_member_at`]), for a reader that meets it before a walk does: a row's labels
/// ([`decompose_effect_row_raw`]). `None` for any other type, and while the carrier is not
/// fixed.
pub(super) fn read_instance_member<V: TermView>(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    v: &V,
) -> Option<Value> {
    if !matches!(type_head(kb, v), TypeHead::RigidProjection) {
        return None;
    }
    let TypeExtractor::RigidTypeProjection {
        sort,
        subject,
        member,
    } = extract_type(kb, v)
    else {
        return None;
    };
    let bindings = instance_member_bindings(kb, sort, &subject)?;
    instance_member_at(kb, subst, sort, &bindings, member)
}

/// The instance member `proj` with its subject walked through `subst` ([`walk_type_deep_g`]),
/// and `true`; any other projection as it is, and `false`.
fn walk_instance_member_subject(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    proj: TermId,
    ground: bool,
) -> (TermId, bool) {
    let TypeExtractor::RigidTypeProjection {
        sort,
        subject: Value::Term { id: subject, .. },
        member,
    } = extract_type(kb, &TermIdView(proj))
    else {
        return (proj, false);
    };
    if instance_member_bindings(kb, sort, &Value::term(subject)).is_none() {
        return (proj, false);
    }
    let walked = walk_type_deep_g(kb, subst, subject, ground);
    if walked == subject {
        return (proj, true);
    }
    (kb.make_rigid_projection(sort, walked, member), true)
}

/// WI-383: δ-ground a `RigidProjection` when its subject has resolved (through `subst`) to
/// a CONCRETE sort — the call-time concrete-fill CHECK. The member resolves off the
/// carrier via [`project_type_member`] (including through the carrier's `provides` facts,
/// the WI-376 path). Returns `None` — leaving the projection the opaque rigid neutral —
/// when the subject is still abstract (a var / rigidify-pass rigid var / an enclosing
/// sort-param carrier, i.e. the §5.4 abstract fill ⟹ ADD/forward case) or when the member
/// does not ground off the carrier (the un-discharged requirement surfaces at the call's
/// own `requires` check, not here). Soundness: WI-400's rule forbids BINDING vars to force
/// `P.K ≡ Q.K`; reading a member off an ALREADY-concrete subject binds nothing.
fn ground_rigid_projection_if_concrete(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    proj: TermId,
) -> Option<TermId> {
    let TypeExtractor::RigidTypeProjection {
        sort,
        subject,
        member,
    } = extract_type(kb, &TermIdView(proj))
    else {
        return None;
    };
    // An instance member (`Storage[C = ?p].Val`) is read off its instance where its carrier is
    // fixed ([`instance_member_at`]).
    if let Some(bindings) = instance_member_bindings(kb, sort, &subject) {
        let read = instance_member_at(kb, subst, sort, &bindings, member)?;
        let read = crate::kb::node_occurrence::value_to_term(kb, &read)
            .expect("a provision's binding is a type, which has a term");
        return Some(walk_type_deep(kb, subst, read));
    }
    // WI-383: an OPERATION-type-param projection grounds below (decl_sort = the op). A
    // SORT-type-param projection (decl_sort = a sort) grounds through the requirement that
    // lends its member ([`ground_sort_param_projection`], WI-20261003-QGVB1) — where that
    // requirement writes the member, the eliminator has already read it at the declaration.
    //
    // WI-956 answered this ticket's question — is the gate doing MORE than "the owner is
    // an operation"? It was doing LESS. `kind_of` asks which keyword came FIRST, and an
    // `entity foo(…)` + `operation foo(…)` pair really does register
    // `[Entity, Sort, Operation]` (MEASURED), which `kind_of` reports as `Entity`.
    //
    // A HARDENING, not a fix, and no test claims otherwise: that collision is not a
    // usable program. MEASURED on the fixture — with `entity getV(k: Int64)` beside
    // `operation getV[T](target: T) -> T.V`, the ENTITY wins the call site and the load
    // fails in the entity's own field check (*type mismatch in getV.k (entity-field)*)
    // long before any projection grounds. So the divergence cannot be observed here
    // today; `has_kind` is used because a membership gate should ask the membership
    // question, not because a program noticed. (`kind_of`'s doc: for DISPLAY only.)
    //
    // Switching does not blur the WI-383 split. The op-record lookup two lines down is
    // what decides: a name playing both roles reaches `declared_type_param_var`, which
    // answers `None` unless the OPERATION's BRACKET declares this param — so the split
    // still turns on where the param was declared, never on a registration order.
    if !kb.has_kind(sort, crate::intern::SymbolKind::Operation) {
        return ground_sort_param_projection(kb, subst, sort, &subject, member);
    }
    // The subject `Ref` is a DISTINCT registration of the op type-param from the canonical
    // inference var the call binds (an op type-param has no `SortAlias`, so
    // `walk_type(subject)` lands on an unbound sibling var). Go to the op's own
    // `OperationInfo.type_params`, whose var IS the one arg-inference binds — the same
    // authority [`type_param_global_var`] consults for a written occurrence (WI-943).
    //
    // WI-954 PUBLISHED THAT VARIABLE AND THIS SITE STILL DOES NOT READ THE MAP, because
    // the question here is not "what does this parameter denote" but "is it the
    // OPERATION'S BRACKET that declared it" — the WI-383 split. The map is keyed by the
    // parameter's symbol, and a symbol playing both the `Sort` and `Operation` roles
    // owns one scope, so a scope-keyed read cannot separate the sort body's
    // `sort T = ?` from the operation's `[T]`; nor would it answer `None` for WI-402's
    // existential carrier, which is op-scoped but is not a bracket parameter. See
    // [`op_info::declared_type_param_var`](crate::kb::op_info::declared_type_param_var).
    let Value::Term { id: subj_t, .. } = subject else {
        return None;
    };
    let subj_sym = extract_sort_ref_sym(kb, &TermIdView(subj_t))?;
    let subj_name = kb.local_name_of(subj_sym).to_owned();
    let tp_var = crate::kb::op_info::declared_type_param_var(kb, sort, &subj_name)?;
    let tp_var = type_param_var_term(kb, tp_var);
    // WI-394: walk to a `Value` so a non-`Term` (`Value::Node`) subject fill is
    // seen through the view; a `Node` that is not a concrete `sort_ref` yields
    // `None`, keeping the projection the abstract neutral (as a bare var did).
    let walked = walk_term_to_resolved(kb, subst, tp_var);
    // A genuine concrete sort only: never a sort-type-param (abstract carrier → forward),
    // and not an operation / other kind. WI-956 gave that test its one owner, shared with
    // `constructor_of` which asks it in the same two lines. Bare or APPLIED: the call binds
    // `P` to `Wrap[T = Int64]` where the argument's type writes `Wrap`'s parameter, and the
    // carrier is `Wrap` (WI-20261104-G36KK; a bare sort alone was read, and `P.Val` off that
    // argument was left the neutral the caller was then refused on).
    let s = genuine_concrete_sort(kb, sort_functor_of_view(kb, &walked)?)?;
    // SOUND grounding (WI-383 /code-review): read `member` ONLY through a spec that
    // LICENSES this projection — an op `requires Spec[C = subject]` clause that declares
    // `member` and mentions the subject — AND that the carrier `s` actually PROVIDES; then
    // read `member`'s binding from THAT provision. NOT the spec-agnostic
    // `project_type_member` first-match over the carrier's provides: that read the member
    // off an arbitrary (possibly UNLICENSED) provided spec and made the result depend on
    // `provides` declaration order (two soundness holes). A carrier that does not provide
    // the licensing spec leaves the projection the opaque neutral — the requirement is
    // unmet and the call is rejected downstream, never silently ground to a wrong member.
    let member_str = kb.local_name_of(member).to_owned();
    let key = subject_key_of_term(kb, subj_t)?;
    let mut mentions_subject = false;
    for e in op_requires_entries(kb, sort) {
        if !spec_mentions_key(kb, &e.spec, key) {
            continue;
        }
        mentions_subject = true;
        if !kb
            .type_params_of_sort(e.required_sort)
            .iter()
            .any(|d| d.as_str() == member_str)
        {
            continue;
        }
        // WI-20261104-G36KK — the carrier's own provision that answers the argument's type, its
        // binding as that type reads it: one naming the provider's own parameter (`Wrap provides
        // Storage[C = Wrap, Val = T]`) is the argument's type argument for it, as the spec's own
        // call on that argument reads it — `Int64` at `Wrap[T = Int64]`, the caller's `Q` at
        // `Wrap[T = Q]`, and at a bare `Wrap` the unknown the argument's type opened for `T`.
        // Read off the carrier's merged own view, a provision at one application was read at
        // every one, and the binding as written named the provider's declaration-wide parameter.
        // Where a witness answers there too, or no own provision does, the requirement below is
        // read through the provisions that answer the instance.
        let recv = walk_type_deep_value(kb, subst, &walked);
        let Some(b) = own_provision_member_at(kb, s, &recv, e.required_sort, &member_str) else {
            continue;
        };
        // A term walk answers a term: the binding's, on whichever carrier it rides — one written
        // through a type alias is an occurrence.
        let bound = crate::kb::node_occurrence::value_to_term(kb, &b).expect(
            "a provision's binding at a receiver's type arguments is a type, which has a term",
        );
        // WI-391: the provider binding is the canonical `Ref(S)` shape, so the grounded
        // member walks directly (the late nullary-`Fn` normalization is retired).
        return Some(walk_type_deep(kb, subst, bound));
    }
    // WI-20261003-QGVB1 — no provision OF the carrier lends it (a witness provides the spec
    // for it, or the requirement leaves the member unwritten): read through the requirement,
    // as a sort's parameter is ([`ground_sort_param_projection`]) — `f[X](x: X, y: X.Q)
    // requires Pair[P = X]` at `X = Leaf` reads `Q` from the one provision answering `Pair[P =
    // Leaf]`, and where none says one type the call cannot read it
    // ([`UnreadProjection`]).
    if mentions_subject {
        let params: SmallVec<[(Symbol, VarId); 4]> =
            crate::kb::op_info::lookup_operation_info(kb, sort)?
                .type_params
                .into_iter()
                .filter_map(|(name, var)| match var {
                    Var::Global(v) => Some((name, v)),
                    _ => None,
                })
                .collect();
        let sigma = params_bound_by(kb, subst, &params);
        let chain = op_requires_chain_rc(kb, sort);
        let read = member_through_lending_requirement(kb, &chain, &subject, member, &sigma)?;
        let read = crate::kb::node_occurrence::value_to_term(kb, &read)
            .expect("a requirement's binding is a type, which has a term");
        return Some(walk_type_deep(kb, subst, read));
    }
    // WI-383 SELF-CARRIER (implicit licensing): no `requires` bound mentions the subject,
    // so the projection is self-licensed — `T.member` reads the carrier's OWN declared
    // `sort <member>` (the resource-declares-its-value-type tie). Ground only a MANIFEST
    // member (`sort V = Int64`, whose SortAlias target is a concrete sort); an abstract
    // `sort V = ?` (target a Var) or a carrier lacking the member stays the neutral
    // (rejected downstream). Gated on `!mentions_subject` so an EXTERNAL licensing bound
    // the carrier failed to provide is NEVER bypassed by reading the carrier's own member
    // (the Q3 soundness rule).
    if !mentions_subject {
        let member_qn = format!("{}.{}", kb.qualified_name_of(s).to_owned(), member_str);
        if let Some(member_sym) = kb.symbols.by_qualified_name.get(&member_qn).copied() {
            // Must be the carrier's OWN declared abstract-sort member (`sort <member> = …`):
            // a Sort symbol with an EXACT `SortAlias`. A name-directed pass is deliberately
            // NOT consulted here — it would return an UNRELATED sort's same-named member when
            // this child is an entity/operation/body-sort that merely shares the name (a
            // soundness hole); WI-956 deleted the one that existed, so [`resolve_sort_alias`]
            // now matches only this symbol for every caller.
            if kb.has_kind(member_sym, crate::intern::SymbolKind::Sort) {
                if let Some(target) = resolve_sort_alias(kb, member_sym) {
                    let g = walk_type_deep(kb, subst, target);
                    // Ground ONLY a manifest member (`sort V = Int64`). An abstract
                    // `sort V = ?` (resolves to a Var) or a sibling-param alias
                    // (`sort V = W`, resolves to a sort-param ref) is NOT ground and stays
                    // the neutral (rejected downstream).
                    if type_value_is_ground(kb, g) {
                        // WI-391: the SortAlias target is the canonical `Ref(S)` shape
                        // (`type_expr_to_value`), so the manifest member grounds directly.
                        return Some(g);
                    }
                }
            }
        }
    }
    None
}

/// WI-20261003-QGVB1 — the `params` `subst` has bound to a type, by short name: the bindings a
/// lending requirement is read at ([`member_through_lending_requirement`]).
fn params_bound_by(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    params: &[(Symbol, VarId)],
) -> SmallVec<[(String, Value); 4]> {
    let mut sigma = SmallVec::new();
    for &(name, v) in params {
        let Some(bound) = spec_param_binding(kb, subst, v) else {
            continue;
        };
        if matches!(bound.head(kb), ViewHead::Var(_)) || is_type_param_view(kb, &bound) {
            continue;
        }
        sigma.push((short_name_of(kb.local_name_of(name)).to_owned(), bound));
    }
    sigma
}

/// WI-20261003-QGVB1 — `ty` with each parameter projection whose parameter `subst` has bound to
/// a concrete sort read as the call reads it ([`ground_rigid_projection_if_concrete`]), and
/// nothing else walked: what a call's argument is checked against where its parameter's type
/// is such a projection, which the elimination leaves the neutral it is at the declaration.
/// A rigid projection always hash-conses (its three slots are ground), so its term is read.
pub(super) fn ground_param_projections(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    ty: &Value,
) -> Value {
    rewrite_type_leaves(kb, ty, &|kb, node| {
        if !matches!(type_head(kb, node), TypeHead::RigidProjection) {
            return None;
        }
        let Value::Term { id, .. } = node else {
            return None;
        };
        ground_rigid_projection_if_concrete(kb, subst, *id).map(Value::term)
    })
    .unwrap_or_else(|| ty.clone())
}

/// WI-20261003-QGVB1 — a parameter projection [`ground_param_projections`] left in a call's
/// parameter type though the call has bound its parameter to a concrete sort.
pub(super) struct UnreadProjection {
    /// The declaration whose parameter it projects off: a sort, or an operation.
    decl: Symbol,
    subject: Value,
    member: Symbol,
    /// The concrete sort the call bound the parameter to.
    carrier: Symbol,
    /// The type it bound it at: the sort, or the sort applied (`Wrap[T = Int64]`), whose type
    /// arguments say which provisions answer.
    carrier_ty: Value,
}

impl UnreadProjection {
    /// The first such projection in `ty`: a projection left in it that the call does not read
    /// ([`ground_rigid_projection_if_concrete`]). One it reads is the reading itself — a recursive
    /// call's own projection, which its argument writes back: in `g2`, `g2(n + 1, wrap(v: y), y)`
    /// binds `g2`'s `P` to `Wrap[T = P.Val]`, and `P.Val` there reads as `P.Val` (WI-20261104-G36KK;
    /// taken for unread, the recursion was refused "`P.Val` does not read at this call").
    pub(super) fn find(kb: &mut KnowledgeBase, subst: &Substitution, ty: &Value) -> Option<Self> {
        let left: std::cell::RefCell<Vec<(Symbol, Value, Symbol)>> =
            std::cell::RefCell::new(Vec::new());
        type_any_part(kb, ty, &|te| {
            if let TypeExtractor::RigidTypeProjection {
                sort,
                subject,
                member,
            } = te
            {
                left.borrow_mut().push((*sort, subject.clone(), *member));
            }
            None
        });
        for (sort, subject, member) in left.into_inner() {
            if let Ok(subject_t) = crate::kb::node_occurrence::value_to_term(kb, &subject) {
                let proj = kb.make_rigid_projection(sort, subject_t, member);
                if ground_rigid_projection_if_concrete(kb, subst, proj).is_some() {
                    continue;
                }
            }
            if let Some(mut unread) = Self::at_carrier(kb, subst, sort, &subject, member) {
                // The carrier as the call holds it: a variable the call bound is read as what it
                // holds — `Two[A = Int64, B = ??_]`, not the call's own `Two[A = ?A, B = ?B]`, where
                // a constructed argument's slots were opened (WI-20261130-PNDTK, review).
                unread.carrier_ty = walk_type_deep_value(kb, subst, &unread.carrier_ty);
                return Some(unread);
            }
        }
        None
    }

    /// The projection `sort`'s `subject.member` as the call left it unread, where the call has bound
    /// what it projects off to a concrete sort — bare or applied, as the grounding reads it.
    fn at_carrier(
        kb: &KnowledgeBase,
        subst: &Substitution,
        sort: Symbol,
        subject: &Value,
        member: Symbol,
    ) -> Option<Self> {
        if let Some(bindings) = instance_member_bindings(kb, sort, subject) {
            let (carrier, carrier_ty) = instance_member_carrier(kb, subst, sort, &bindings)?;
            return Some(UnreadProjection {
                decl: sort,
                subject: subject.clone(),
                member,
                carrier,
                carrier_ty,
            });
        }
        let subj = view_ref_symbol(kb, subject)?;
        let walked = if kb.has_kind(sort, crate::intern::SymbolKind::Operation) {
            let name = kb.local_name_of(subj).to_owned();
            match crate::kb::op_info::declared_type_param_var(kb, sort, &name)? {
                Var::Global(v) => {
                    walk_value_to_resolved(kb, subst, subst.resolve_as_value(v)?.clone())
                }
                _ => return None,
            }
        } else {
            let var_t = kb.canonical_type_param_var(subj)?;
            walk_term_to_resolved(kb, subst, var_t)
        };
        let carrier = genuine_concrete_sort(kb, sort_functor_of_view(kb, &walked)?)?;
        Some(UnreadProjection {
            decl: sort,
            subject: subject.clone(),
            member,
            carrier,
            carrier_ty: walked,
        })
    }

    /// The carrier as the refusal names it: the sort by its qualified name, an application of it
    /// as the type it is (`Wrap[T = Int64]`) — its type arguments say which provisions answer.
    fn carrier_shown(&self, kb: &KnowledgeBase) -> String {
        if extract_sort_ref_sym(kb, &self.carrier_ty).is_some() {
            kb.qualified_name_of(self.carrier).to_owned()
        } else {
            type_display_name_value(kb, &self.carrier_ty)
        }
    }

    /// WI-20261104-G36KK — does any provision of `spec` answer the carrier at all, its own or a
    /// witness's? Where none does the member names nothing at this call, and the refusal says so:
    /// "write it in the requirement" sent the reader to a requirement nothing can answer.
    fn carrier_provides(&self, kb: &mut KnowledgeBase, spec: Symbol) -> bool {
        let spec_canon = kb.canonical_sort_sym(spec);
        provides_rows_of_provider(kb, self.carrier)
            .any(|row| kb.canonical_sort_sym(row.spec_base) == spec_canon)
            || !witnesses_covering(kb, &self.carrier_ty, self.carrier, spec).is_empty()
    }

    /// Why the call cannot read it, where a requirement lends it: that requirement leaves the
    /// member unwritten and the provisions answering the rest do not name one type for it, or
    /// it writes the member as a type this call does not fix. A parameter type taking any
    /// argument there would meet a dictionary at one type (MEASURED: `Partial.p(leaf(),
    /// leaf())` behind `p(x: MT, y: MT.Q)` under `requires Pair[P = MT]` loaded beside a
    /// caller holding `Pair[P = Leaf, Q = Pebble]`). `None` where no requirement lends it — a
    /// carrier's own member, read as it was.
    pub(super) fn why_unread(&self, kb: &mut KnowledgeBase) -> Option<String> {
        let member = kb.local_name_of(self.member).to_owned();
        // An instance member names its lender itself. Whether no provision answers the
        // instance, or those that do name no one type, the read fails the same way.
        if instance_member_bindings(kb, self.decl, &self.subject).is_some() {
            let instance = type_display_name_value(kb, &self.subject);
            let carrier = self.carrier_shown(kb);
            if !self.carrier_provides(kb, self.decl) {
                return Some(format!(
                    "`{instance}.{member}` does not read at this call, where its carrier is \
                     `{carrier}`: nothing provides `{}` there",
                    kb.qualified_name_of(self.decl),
                ));
            }
            return Some(format!(
                "`{instance}.{member}` does not read at this call, where its carrier is \
                 `{carrier}`: no one provision answering `{instance}` names one type for \
                 `{member}` — write it in the requirement that lends it",
            ));
        }
        let chain: Vec<RequiresEntry> =
            if kb.has_kind(self.decl, crate::intern::SymbolKind::Operation) {
                op_requires_chain_rc(kb, self.decl).as_ref().clone()
            } else {
                requires_chain(kb, self.decl)
            };
        let key = subject_key_of(kb, &self.subject)?;
        let entry = lending_requirement(kb, &chain, key, &member)?;
        let shown = format!(
            "`{}.{member}` does not read at this call, where `{}` is `{}`",
            type_display_name_value(kb, &self.subject),
            type_display_name_value(kb, &self.subject),
            self.carrier_shown(kb),
        );
        let spec = entry.required_sort;
        if !self.carrier_provides(kb, spec) {
            return Some(format!(
                "{shown}: nothing provides `{}` there, so `{member}` names no type",
                kb.qualified_name_of(spec),
            ));
        }
        let lender = render_requires_entry(kb, entry);
        Some(match spec_binding_value(kb, &entry.spec, &member) {
            None => format!(
                "{shown}: the requirement `{lender}` that lends it leaves `{member}` unwritten, \
                 and no one provision answering the rest names one type for it — write it in \
                 the requirement"
            ),
            Some(v) => format!(
                "{shown}: the requirement `{lender}` that lends it writes it as `{}`, which this \
                 call does not fix",
                type_display_name_value(kb, &v),
            ),
        })
    }
}

/// WI-20261003-QGVB1 — a SORT-parameter projection (`P.Key`, `P` a parameter of the spec
/// `decl`) where the call has bound `P` to a concrete sort: read through the requirement of
/// `decl` that lends the member, at the parameters the call has bound
/// ([`member_through_lending_requirement`]). `Sp.op(car(n: 1), 5)` behind `op(s: Self, x:
/// P.Key)` under `requires Storage[C = P]`, `Car` providing `Sp[P = MemStore]`, read `x`'s
/// type as the neutral and passed an `Int64` where `MemStore`'s `Key` is `String`, and a
/// result typed `P.Val` met an `Int64` annotation as a neutral (MEASURED). Where the
/// requirement writes the member (`Key = String`), it was read at the declaration and no
/// projection is left to reach here.
fn ground_sort_param_projection(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    decl: Symbol,
    subject: &Value,
    member: Symbol,
) -> Option<TermId> {
    let subj_sym = view_ref_symbol(kb, subject)?;
    let subj_var = type_param_global_var(kb, subj_sym)?;
    let own = own_params_of(kb, decl);
    if !own.iter().any(|&(_, v)| v == subj_var) {
        return None;
    }
    let subj_name = short_name_of(kb.local_name_of(subj_sym)).to_owned();
    let sigma = params_bound_by(kb, subst, &own);
    let (_, bound) = sigma.iter().find(|(n, _)| *n == subj_name)?;
    // Bare or applied, as an operation's parameter is ([`ground_rigid_projection_if_concrete`],
    // WI-20261104-G36KK): the requirement's goal at `C = Wrap[T = Int64]` is answered by
    // `Wrap`'s provision at its `T = Int64`.
    let carrier = genuine_concrete_sort(kb, sort_functor_of_view(kb, bound)?)?;
    let chain = requires_chain(kb, decl);
    // The carrier's own provision first, read at the argument's type arguments as an operation's
    // parameter reads it ([`own_provision_member_at`]): what the argument writes for its own
    // parameter — the caller's `Q`, a projection off it, a variable a later argument fixes — is
    // the member, where the requirement's goal below reads only a type with no parameter in it
    // (`h[Q](w: Wrap[T = Q]) -> Q = Sp.g(w)` was refused "expected ?Q, got P.Val").
    let name = kb.local_name_of(member).to_owned();
    let lender = subject_key_of(kb, subject)
        .and_then(|key| lending_requirement(kb, &chain, key, &name))
        .map(|entry| entry.required_sort);
    if let Some(spec) = lender {
        let recv = walk_type_deep_value(kb, subst, bound);
        if let Some(read) = own_provision_member_at(kb, carrier, &recv, spec, &name) {
            let read = crate::kb::node_occurrence::value_to_term(kb, &read).expect(
                "a provision's binding at a receiver's type arguments is a type, which has a term",
            );
            return Some(walk_type_deep(kb, subst, read));
        }
    }
    let read = member_through_lending_requirement(kb, &chain, subject, member, &sigma)?;
    let read = crate::kb::node_occurrence::value_to_term(kb, &read)
        .expect("a requirement's binding is a type, which has a term");
    Some(walk_type_deep(kb, subst, read))
}

/// Walk a type term through the substitution, resolving Vars and type params.
///
/// Iterative (not recursive) so a CYCLIC substitution cannot overflow the host
/// stack. A cycle arises (WI-416) when two distinct `Var` instances of the
/// SAME sort-parameter cross-bind — e.g. typing `member(x, items)` from inside
/// a sort whose element unifies with `List.T` can leave `subst[a] = Var(b)`,
/// `subst[b] = Ref(Coll.T)`, and `SortAlias(Coll.T) = Var(a)`, so the chain
/// `a -> Ref -> a` never terminates. Every var in such a cycle is unified to
/// the same (here abstract) type, so on revisiting a var we stop and return the
/// current term — a sound representative of the equivalence class. The
/// `visited` set is a stack-local `SmallVec`; the overwhelmingly common chain
/// is 0–2 hops, so it never allocates and the linear `contains` is trivial.
pub(super) fn walk_type(kb: &KnowledgeBase, subst: &Substitution, ty: TermId) -> TermId {
    let mut ty = ty;
    // 0–2 hops in practice; inline-4 never spills for any realistic alias chain.
    let mut visited: SmallVec<[VarId; 4]> = SmallVec::new();
    loop {
        if let Term::Var(Var::Global(vid)) = kb.get_term(ty) {
            let vid = *vid;
            if visited.contains(&vid) {
                return ty; // WI-416: cycle — `ty` is a representative.
            }
            match subst.resolve_as_value(vid) {
                Some(Value::Term { id: bound, .. }) => {
                    visited.push(vid);
                    ty = *bound;
                    continue;
                }
                // Non-`Term` (a denoted `Value::Node`) or unbound: keep the var.
                // This term-only walker deliberately stops here; its carrier-aware
                // caller `walk_term_to_resolved` surfaces a `Value::Node` binding
                // afterward via `resolve_as_value`.
                _ => return ty,
            }
        }
        // WI-361: a bare sort — `Ref(S)` (its nullary `Fn{S}` is the same term since
        // WI-20260902-JB6RS; `extract_sort_ref_sym` reads both spellings). Any other shape (a parameterized / arrow /
        // non-type term) is left unchanged.
        let sym = match extract_sort_ref_sym(kb, &TermIdView(ty)) {
            Some(s) => s,
            None => return ty,
        };
        // Only resolve the sort ref through its SortAlias-to-Var if the symbol is
        // a *sort-level type parameter* (registered via `sort T = ?` inside a sort
        // body). Top-level abstract sorts like `sort Term = ?` in anthill.reflect
        // also have a SortAlias-to-Var entry, but they're concrete-but-opaque types
        // from a typer perspective — collapsing every `sort_ref(Term)` into Term's
        // alias Var would lose the sort-ref form and surface as `TermId(N)` in
        // diagnostics.
        if !is_sort_param_symbol(kb, sym) {
            return ty;
        }
        let alias_target = match resolve_sort_alias(kb, sym) {
            Some(t) => t,
            None => return ty,
        };
        let Term::Var(Var::Global(vid)) = kb.get_term(alias_target) else {
            return alias_target;
        };
        let vid = *vid;
        if visited.contains(&vid) {
            return alias_target; // WI-416: cycle — the alias var represents it.
        }
        match subst.resolve_as_value(vid) {
            // Term-narrow (term-world alias chase): only a `Value::Term` binding
            // is a `TermId` this loop can chase; a non-`Term` carrier (a `Value::Node`
            // effect-row/occurrence binding) is not representable here, so the alias
            // var represents it — as before.
            Some(Value::Term { id: bound, .. }) => {
                let bound = *bound;
                visited.push(vid);
                ty = bound;
                continue;
            }
            _ => return alias_target,
        }
    }
}
