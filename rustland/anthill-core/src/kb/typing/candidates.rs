//! Provider candidates for a goal: collecting, matching against the goal, choosing the
//! most specific, and their sub-goals.

use super::*;

/// WI-508: distinct carrier sorts that `provides` `spec_sort` (canonical,
/// deduped, the spec sort itself excluded). Mirrors `spec_has_any_providers`'
/// indexed walk.
pub(crate) fn impl_sorts_providing_spec(kb: &KnowledgeBase, spec_sort: Symbol) -> Vec<Symbol> {
    let mut out: Vec<Symbol> = Vec::new();
    let spec_canon = kb.canonical_sort_sym(spec_sort);
    for row in provides_rows_of_spec_in(kb, spec_canon, provides_rids_by_spec(kb, spec_canon)) {
        let carrier = kb.canonical_sort_sym(row.provider);
        if carrier != spec_canon && !out.contains(&carrier) {
            out.push(carrier);
        }
    }
    out
}

/// WI-508: resolve a NULLARY spec op (carrier only in the result, e.g.
/// `MutableCollection.new() -> C`) to its concrete impl op when the dispatch found no
/// candidate (the carrier is not pinned by any argument).
///
/// Priority:
/// - (a) the EXPECTED RETURN TYPE names a concrete carrier sort ⇒ that carrier
///   is PINNED; use its override (or give up — never silently pick a different
///   provider for an explicitly named carrier);
/// - (b) no carrier pinned and 2+ providers ⇒ `Ambiguous` (a loud error), save where the
///   call is written in a body `entered_at_instance` of the spec ([`entered_at_an_instance_of`]):
///   there no carrier pinned is the instance the body runs at, whatever the count.
///
/// `None` keeps the caller's `NoCandidates` (no provider; ONE provider and no carrier
/// pinned; a named carrier that does not provide the spec; a call at the instance a body
/// runs at; or a provider whose nullary override needs a dispatch dict — see
/// `nullary_carrier_impl_op`).
///
/// ONE PROVIDER DOES NOT PIN THE CARRIER (kernel-language.md §5.4: a member's instance is
/// fixed by an argument or the type expected of its result). It did — "information
/// hiding" — and `let _ = Mon.make()` over `sort Mon { sort C = ?; operation make() -> C
/// }` ran `Box`'s member because `Box` was the one sort providing `Mon` (MEASURED,
/// WI-20261017-CK7PP), which a second provider loaded beside it would have turned into a
/// refusal. Left `NoCandidates`, the call's open carrier is refused as any other is.
pub(super) fn resolve_nullary_result_carrier(
    kb: &mut KnowledgeBase,
    spec_sort: Symbol,
    spec_op_sym: Symbol,
    resolved_ret: &Value,
    entered_at_instance: bool,
) -> Option<DispatchOutcome> {
    let spec_canon = kb.canonical_sort_sym(spec_sort);
    // (a) A concrete (non-type-param) carrier named by the expected return type
    // is PINNED: resolve through it exclusively. A still-abstract return (the
    // spec's own carrier param, e.g. an unannotated `let x = new()`) falls
    // through to the provider-count path below.
    if let Some(base) = carrier_sort_of_value(kb, resolved_ret) {
        if !is_sort_param_symbol(kb, base) {
            let carrier = kb.canonical_sort_sym(base);
            if carrier != spec_canon {
                if !sort_provides(kb, carrier, spec_sort) {
                    return None;
                }
                // What the carrier supplies, read as a dictionary of it is (WI-20261025-7K84M):
                // its own member, or its provision's binding, and two of them refused.
                return match resolve_op_target(kb, carrier, spec_op_sym) {
                    Ok(impl_op) => nullary_carrier_impl_op(kb, impl_op, spec_op_sym)
                        .map(DispatchOutcome::Unique),
                    Err(refusal) => Some(DispatchOutcome::Unsupplied(
                        refusal.rendered(kb, spec_op_sym),
                    )),
                };
            }
        }
    }
    // (b) No carrier pinned — ambiguous where several provide the spec.
    if entered_at_instance {
        return None;
    }
    let providers = impl_sorts_providing_spec(kb, spec_sort);
    match providers.as_slice() {
        [] | [_] => None,
        // WI-843: the SECOND `Ambiguous` producer, and it names its own candidates
        // — these are the providers THIS path counted (`impl_sorts_providing_spec`,
        // no goal to match against), so reusing `resolve_inner`'s list here would
        // report a set nothing on this path consulted. Always `at_call_goal`: this
        // path resolves the CALL's own nullary dispatch, with no sub-resolution.
        many => Some(DispatchOutcome::Ambiguous(InstanceTie {
            spec: spec_sort,
            candidates: many.iter().copied().collect(),
            at_call_goal: true,
            // Always `at_call_goal`, so there is no enclosing provider and no slot.
            slot: None,
            preference: None,
        })),
    }
}

/// WI-508 helper: `impl_op`, what a carrier supplies for a nullary spec op, where it is a
/// RUNNABLE override usable via a plain PinNow redirect. `None` when the carrier does not
/// override the op (the body-less spec op is returned), or when the resolved op's OWN defining
/// sort declares `requires` — such an op would be classified `ConcreteApplyWithin`
/// (needing a dispatch dict) by the `Unique` arm, which this nullary path does
/// not build; it falls through to the caller's existing diagnostic rather than
/// emit a dict-less classification eval can't honor.
///
/// The requires-check keys on `impl_parent_of_op(impl_op)`, NOT on `carrier`, to
/// mirror the `Unique` arm's own PinNow-vs-`ConcreteApplyWithin` decision. They
/// coincide when the carrier overrides the op (the op's parent IS the carrier),
/// but diverge for an INHERITED defaulted op (`build_sort_ops_table` pass 2
/// records an intermediate spec's runnable default for a non-overriding carrier):
/// a requires-bearing default on a requires-free carrier would otherwise slip a
/// carrier-only check and reach a dict-less `ConcreteApplyWithin`.
fn nullary_carrier_impl_op(
    kb: &mut KnowledgeBase,
    impl_op: Symbol,
    spec_op_sym: Symbol,
) -> Option<Symbol> {
    // A member this runtime can run, a body or its host implementation, as the `Unique` arm
    // of the call's dispatch pins one. Asked for a body alone, a host member left the call
    // as the spec operation, which has no body: loaded clean, died at run time (MEASURED,
    // `wi_c6gk8_known_type_call_test::a_nullary_members_host_implementation_is_pinned`).
    if impl_op == spec_op_sym || !op_is_interpretable(kb, impl_op) {
        return None;
    }
    impl_parent_of_op(kb, impl_op)?;
    // WI-869: the DICTIONARY chain (`op_reads_requirement_slots`), which is the same
    // question the two `classify_pin_or_apply_within` sites ask — "would this callee
    // read requirement slots this path cannot fill". A sort whose only requirements are
    // its provisions' conditions declares no `requires` at all, so the old spelling
    // said "no slots" and this path handed back a dict-less classification for a body
    // that reads them.
    if op_reads_requirement_slots(kb, impl_op) {
        return None;
    }
    Some(impl_op)
}

/// WI-1110 — the impl sorts [`collect_provides_candidates`] offers for `goal`, in the
/// order it offers them.
///
/// A DIAGNOSTIC READER, and the ticket that added it could not be measured without one:
/// its defect was a candidate that should never have been offered, and cycle detection
/// rejected that candidate afterwards, so every observable outcome — the load verdict,
/// the resolved tree, the error text — was IDENTICAL with and without it. The only place
/// the difference exists is this list. Carries no policy of its own: it is
/// `collect_provides_candidates` with the head-only match (`sigma = None`), projected to
/// the impl symbol.
pub fn dispatch_candidate_impl_sorts(kb: &mut KnowledgeBase, goal: &SortGoal) -> Vec<Symbol> {
    collect_provides_candidates(kb, goal, None)
        .into_iter()
        .map(|c| c.impl_sort)
        .collect()
}

/// Does provision `row` answer no goal of its own — a CONVERSION (WI-1110: `Ord provides
/// WeakOrd[T = T]`, "hold an `Ord[T]` and you can obtain a `WeakOrd[T]`") or a row DERIVED
/// through one (WI-1111)? Such a row stays a live fact, since `derive_forwarded_provisions`
/// reads it to materialize each carrier's own row; so a reader that must tell a conversion
/// from a membership claim skips it, relocating the answer to those rows rather than losing it.
/// ONE PREDICATE, TWO READERS: the provider search ([`collect_provides_candidates`]) and the
/// guard's provision question (`provision_admits_carriers`, WI-20260925-PRVA2 (c)), which must
/// agree about which rows are instances — the guard read a conversion as a provision with only
/// variables in it and admitted every carrier pair the search then found nothing for.
///
/// Asked of every row of a spec on each search, and most rows are then dropped: the row's
/// bindings are decoded for the question ([`ProvidesRow::bindings`]), each on the carrier
/// the row holds it on.
pub(super) fn is_conversion_row(kb: &KnowledgeBase, row: &ProvidesRow) -> bool {
    is_conversion_edge_at(kb, row.provider, row.spec_base, &row.bindings(kb))
        || kb
            .derived_provision_origin_of(row.rid)
            .is_some_and(|origin| chain_has_conversion(kb, row.provider, origin))
}

/// WI-1111 — HOW FAR THIS SEARCH REACHES, reviewed and recorded so the next reader does
/// not re-derive it. The question was whether a goal answerable only through a CHAIN of
/// parametrized `requires` and `provides` edges is found, and found at the right bindings.
///
/// ONE HOP, DELIBERATELY, because the OTHER hops are materialized rather than searched.
/// This function matches the goal against `SortProvidesInfo` rows whose spec base equals
/// the goal's; multi-hop reach comes from [`derive_forwarded_provisions`], which walks the
/// forwarding tower at load time and asserts a DIRECT row per carrier per floor. Depth is
/// therefore free — the bounded fixpoint doubles its reach per round, and three floors
/// settle in two. What WI-1111 measured and fixed was that the materialization was
/// narrower than the exclusion it justifies:
///
///   * A RENAMING or PERMUTING forwarding (`provides Sp[X = A]`, `provides Sp[X = B,
///     Y = A]`) derived NOTHING, because the pass copied bindings instead of translating
///     them — and, not being an identity forwarding, was not a conversion either, so the
///     FORWARDER was offered as the `impl_sort` for every `Sp` goal (its own parameters
///     being wildcards, the permuting form answered the MIRRORED goal too). The program
///     loaded clean and died at eval. [`forwarding_param_map`] now translates.
///   * A DERIVED SPEC-TO-SPEC ROW from a two-floor tower escaped the skip below, because
///     the chain deliberately holds no entry for a derived row. The second skip asks it
///     through its ORIGIN edge.
///   * AN OPLESS MULTI-PARAMETER FLOOR was never classified a conversion, because
///     [`provision_is_conversion`]'s conjunct 2 read `spec_carrier_param_or_sole(..) ==
///     None` as "self-representing" when it also means "no operation names a carrier and
///     there is not exactly one parameter to be it". Split there.
///
/// THE CALLER'S OWN CHAIN IS A SEPARATE ROUTE and needed nothing: `ResolutionScope::
/// available_requires` plus the Strategy 1/2/3 projection search composes across more than
/// one hop of parametrized `requires` and meets this route at the end, including when the
/// last link is a conversion. Driven by `a_two_hop_requires_chain_reaches_the_provider`
/// and `a_requires_chain_ending_in_a_conversion_reaches_the_provider`, whose answers
/// discriminate between two carriers rather than merely arriving.
///
/// WHAT A GOAL WITH NO ANSWER GETS is an EMPTY candidate list, and the refusal built on it
/// names the spec and the binding (`no impl provides …; `Other` provides no …`) — not a
/// cycle, and not an unrelated missing requirement. One caveat, and it is not this
/// function's: a spec-op call at a CONCRETE receiver written in a sort that declares no
/// `requires` is unchecked at load whatever this list says, so it loads clean and traps at
/// eval (WI-1110's shape A; WI-879 owns it). `the_direct_call_mask_is_not_this_tickets`
/// pins it.
pub(super) fn collect_provides_candidates(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    // WI-827: the call-site σ (`ResolutionScope.sigma`), threaded through so a
    // per-call element is classified by its σ-role (rigid / wildcard /
    // concrete) not its surface spelling. `None` keeps the head-only match.
    sigma: Option<&SigmaCtx>,
) -> Vec<Candidate> {
    // WI-20261011-A3NND — a run of the provision check asks what it put here.
    note_candidate_search(kb, goal, sigma);
    candidates_at(kb, goal, sigma, &[], GoalReading::CallSite)
}

/// WI-20261003-QGVB1 — what the provisions answering the slots a goal WRITES say of the slots
/// it leaves `open` ([`open_slots_said`]).
pub(super) enum OpenSlotsSaid {
    /// One provision answers, or several that name the same types: each open slot's type, in
    /// the order of `open` — `None` where the provision leaves it to a parameter of its own
    /// that the written slots do not fix (`MemStore2[K] provides Storage[…, Key = K]` asked
    /// at a bare `MemStore2`).
    One(Vec<Option<Value>>),
    /// Several answer, naming different types for them: the providers.
    Apart(Vec<Symbol>),
    /// None answers.
    Nothing,
}

/// WI-20261003-QGVB1 — the slots a requirement leaves `open` as the provisions that answer the
/// rest say them. A requirement that leaves a slot unwritten requires the spec at any binding
/// of it (kernel-language §8.1), and the dictionary that meets it is the one a provision
/// answering the rest names: one provision, or several that name the same types. Two that
/// name different ones — `LeafLeaf` at `Pair[P = Leaf, Q = Leaf]` beside `AnyPebble[X]` at
/// `Pair[P = X, Q = Pebble]`, for `requires Pair[P = MT]` at `MT = Leaf` — leave the
/// requirement saying neither. Read from the carrier's own view alone, the open slot was
/// filled from `LeafLeaf` and `AnyPebble` never weighed (MEASURED: `Partial.p(leaf(),
/// pebble())` refused "expected Leaf"; the same for an operation's own `requires Pair[P =
/// X]`), and where `AnyPebble` was the only provision the slot was not filled at all and the
/// requirement refused "nothing provides" (MEASURED).
///
/// Each answering provision's binding is read at what matching the written slots bound of its
/// own parameters. A search with slots open is one a provision a later load adds can answer
/// otherwise, so a run of the provision check that makes it holds nothing
/// ([`note_open_slot_search`]).
pub(super) fn open_slots_said(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    open: &[Symbol],
) -> OpenSlotsSaid {
    note_open_slot_search();
    let (written, open_names) = written_slots(kb, goal, open);
    // Every slot the goal holds open discriminates no provider, the ones not asked here too:
    // left out of the search, each would refuse every row that writes it (WI-387).
    let mut unread = open_names.clone();
    for k in &goal.left_open {
        let name = short_name_of(kb.local_name_of(*k)).to_owned();
        if !unread.contains(&name) {
            unread.push(name);
        }
    }
    let candidates = candidates_at(kb, &written, None, &unread, GoalReading::CallSite);
    let mut said: Option<Vec<Option<Value>>> = None;
    for cand in &candidates {
        let view = provision_fact_spec(kb, cand.row)
            .expect("a candidate is a provision row, which holds its spec");
        let row = spec_view_bindings_value(kb, &view);
        let mut values = Vec::with_capacity(open_names.len());
        for name in &open_names {
            let value = row
                .iter()
                .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == name)
                .map(|(_, b)| sigma_subst_type(kb, b, &cand.impl_subst))
                .filter(|v| !view_contains_type_param(kb, v));
            values.push(value);
        }
        match &said {
            None => said = Some(values),
            Some(first) => {
                let agree = first.iter().zip(&values).all(|pair| match pair {
                    (Some(a), Some(b)) => views_structurally_equal(kb, a, b),
                    _ => false,
                });
                if !agree {
                    return OpenSlotsSaid::Apart(
                        candidates.iter().map(|c| c.impl_sort).collect(),
                    );
                }
            }
        }
    }
    match said {
        Some(said) => OpenSlotsSaid::One(said),
        None => OpenSlotsSaid::Nothing,
    }
}

/// The slots a requirement a call fixes only in part leaves `open`, as kernel-language §8.7
/// answers a dispatch: the one provision that answers what the call writes; of several, the
/// strictly more specific (`Both` at `Spec2[A = WIS, B = NoSp]` over `AnyA` at `Spec2[A = X, B =
/// NoSp]`); the default; and otherwise [`OpenSlotsSaid::Apart`], naming the provisions no
/// other outranks. A chosen provision that leaves an open slot to a parameter of its own says
/// `None` there, as [`open_slots_said`] does.
pub(super) fn open_slots_chosen(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    open: &[Symbol],
    // The provider the call selects for the requirement (`useB[Spec2 = Both](…)`): the
    // provisions it makes are the only candidates.
    selected: Option<Symbol>,
) -> OpenSlotsSaid {
    note_open_slot_search();
    let (written, open_names) = written_slots(kb, goal, open);
    let mut unread = open_names.clone();
    for k in &goal.left_open {
        let name = short_name_of(kb.local_name_of(*k)).to_owned();
        if !unread.contains(&name) {
            unread.push(name);
        }
    }
    let mut candidates = candidates_at(kb, &written, None, &unread, GoalReading::CallSite);
    if let Some(selected) = selected {
        candidates.retain(|c| same_sort_canonical(kb, c.impl_sort, selected));
    }
    if candidates.is_empty() {
        return OpenSlotsSaid::Nothing;
    }
    let chosen = match pick_most_specific(kb, &candidates) {
        Some(i) => i,
        None => {
            let top = maximal_candidates(kb, &candidates);
            match silence_chooses(kb, &written, &candidates, &top) {
                Ok(i) => i,
                Err(SilenceTie { among: top, .. }) => {
                    let mut providers: Vec<Symbol> = Vec::new();
                    for &i in &top {
                        let p = candidates[i].impl_sort;
                        if !providers.contains(&p) {
                            providers.push(p);
                        }
                    }
                    return OpenSlotsSaid::Apart(providers);
                }
            }
        }
    };
    let cand = &candidates[chosen];
    let view = provision_fact_spec(kb, cand.row)
        .expect("a candidate is a provision row, which holds its spec");
    let row = spec_view_bindings_value(kb, &view);
    let said = open_names
        .iter()
        .map(|name| {
            row.iter()
                .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == name)
                .map(|(_, b)| sigma_subst_type(kb, b, &cand.impl_subst))
                .filter(|v| !view_contains_type_param(kb, v))
        })
        .collect();
    OpenSlotsSaid::One(said)
}

/// Each parameter of `goal`'s spec it leaves out — unbound, or bound to a variable nothing has
/// fixed (the call's result, left open) — with what the provisions answering the ones it
/// writes say of it ([`open_slots_said`]): at `Pc[C = Bag]`, `Element = Int64` beside `Bag
/// provides Pc[C = Bag, Element = Int64]`, and at `Pc[C = Box[T = Int64]]` the same beside
/// `Box[T] provides Pc[C = Box[T = T], Element = T]`. A goal that leaves a parameter out
/// matches no provision as it stands, nor one a variable holds. Empty where it leaves none
/// out, or where the provisions say none of them, or say them apart; a parameter they leave to
/// one of their own is left out. Empty, too, where it writes none: `Desc.name()` names no
/// instance, and the one provider of `Desc` is no answer for it (WI-20261017-CK7PP).
pub(super) fn params_the_provisions_say(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
) -> Vec<(Symbol, Value)> {
    let Some((written, unwritten)) = left_out_of(kb, goal) else {
        return Vec::new();
    };
    let OpenSlotsSaid::One(said) = open_slots_said(kb, &written, &unwritten) else {
        return Vec::new();
    };
    unwritten
        .into_iter()
        .zip(said)
        .filter_map(|(param, said)| Some((param, said?)))
        .collect()
}

/// WI-20261126-QG6ZR — the parameters of its spec a goal writes, each with the sort it fixes
/// there, where NO provision answers them ([`open_slots_said`]): `Sp.cnt([w(n: 1)])` over `cnt(xs:
/// List[T = A]) -> Int64 = 0` fixes `A = W` and leaves `B` out, and the only provision is at `A =
/// Other`. Decision 1 of `docs/design/spec-carrier-set.md`: what a call leaves unfixed is read off
/// the provisions at what it fixes, and where there is none nothing can run it. `None` where the
/// goal leaves nothing out, writes a binding that is no ground type at a sort, or a provision
/// answers.
pub(super) fn written_slots_no_provision_answers(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
) -> Option<Vec<(Symbol, Symbol)>> {
    let (written, unwritten) = left_out_of(kb, goal)?;
    let bindings: Vec<(Symbol, Symbol)> = written
        .bindings
        .iter()
        .filter(|(_, v)| type_is_fixed(kb, v))
        .filter_map(|(k, v)| carrier_sort_of_value(kb, v).map(|sort| (*k, sort)))
        .collect();
    if bindings.is_empty() || bindings.len() != written.bindings.len() {
        return None;
    }
    matches!(open_slots_said(kb, &written, &unwritten), OpenSlotsSaid::Nothing).then_some(bindings)
}

/// `goal` split into the parameters of its spec it writes and those it leaves out — unbound,
/// or bound to a variable nothing has fixed ([`params_the_provisions_say`]). `None` where it
/// leaves none out, or writes none.
fn left_out_of(kb: &mut KnowledgeBase, goal: &SortGoal) -> Option<(SortGoal, Vec<Symbol>)> {
    let unwritten: Vec<Symbol> = spec_param_vars(kb, goal.spec_sort)
        .into_iter()
        .map(|(param, _)| param)
        .filter(|param| {
            goal_binding_value(kb, goal, *param).is_none_or(|v| kb.value_global_var(v).is_some())
        })
        .collect();
    let written = SortGoal {
        spec_sort: goal.spec_sort,
        bindings: goal
            .bindings
            .iter()
            .filter(|(_, v)| kb.value_global_var(v).is_none())
            .cloned()
            .collect(),
        carrier: goal.carrier.clone(),
        left_open: goal.left_open.clone(),
    };
    (!unwritten.is_empty() && !written.bindings.is_empty()).then_some((written, unwritten))
}

/// `goal` with the parameters it leaves out that its provisions say
/// ([`params_the_provisions_say`]).
pub(super) fn goal_completed_by_provisions(kb: &mut KnowledgeBase, goal: &SortGoal) -> SortGoal {
    let spec_qn = kb.qualified_name_of(goal.spec_sort).to_string();
    let mut completed = goal.clone();
    for (param, said) in params_the_provisions_say(kb, goal) {
        let key = spec_param_key(kb, &spec_qn, kb.local_name_of(param), param);
        let name = kb.local_name_of(key).to_owned();
        completed.bindings.retain(|(k, _)| *k != key && kb.local_name_of(*k) != name);
        completed.left_open.retain(|k| short_name_of(kb.local_name_of(*k)) != name);
        completed.bindings.push((key, said));
    }
    completed
}

/// Bind each parameter of `spec` a call's `subst` leaves open to what its provisions say
/// ([`params_the_provisions_say`]) — the variable it is bound to where it is bound to one — so
/// the instance, the call's own `requires` read at it and its result are read at it. `false`
/// where nothing was bound.
pub(super) fn bind_params_the_provisions_say(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    spec: Symbol,
) -> bool {
    let goal = sort_goal_from_subst(kb, subst, spec, None);
    let said = params_the_provisions_say(kb, &goal);
    let vars = spec_param_vars(kb, spec);
    for (param, said) in &said {
        let (_, vid) = vars
            .iter()
            .find(|(p, _)| p == param)
            .expect("a parameter the provisions say is one `spec_param_vars` named");
        let open = match spec_param_binding(kb, subst, *vid) {
            Some(bound) => kb
                .value_global_var(&bound)
                .expect("a parameter the provisions say is unbound or at an open variable"),
            None => *vid,
        };
        subst.bind_value(kb, open, said.clone());
    }
    !said.is_empty()
}

/// Bind each type-var of `spec` a call's `subst` leaves open to what the provisions of the
/// provider the call names write for it (WI-20261003-FFY4R; WI-20261122-CXR5B, decision 1 of
/// `docs/design/spec-carrier-set.md`: a bracket naming a provider fixes that provider's
/// provisions, and what the call leaves unfixed is read off them). `Mk.viaDefault[Mk = W2]()`,
/// whose arguments and expected type say nothing of `C`, is at `W2`'s `provides Mk[C = A]`, so
/// its instance, its result and the dispatch of its body's calls are read at `A`; and
/// `Dflt.dflt[Dflt = W1]()` over `dflt() -> T` is at `W1`'s `Dflt[T = Int64]`. Left open, the
/// goal the call states names no binding the provider wrote, no provision answers it, and the
/// call was refused "no impl matches" with the bracket written (d11, MEASURED) — or, read only
/// at the spec's one carrier parameter, which `Dflt` has none of, never bound.
///
/// Every type-var counts, not one parameter: a type-var is bound where the provider's
/// provisions of `spec` all write it, and write it one GROUND type. A parameter already bound
/// is the call's, held to the selection by its checks; a binding to the provider's own
/// parameter (`Ones provides Src[T = T]`) is no ground type and leaves it open. `false` where
/// nothing was bound.
pub(super) fn bind_carrier_the_witness_says(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    spec: Symbol,
    witness: Symbol,
) -> bool {
    let spec_canon = kb.canonical_sort_sym(spec);
    let views: Vec<SmallVec<[(Symbol, Value); 2]>> = provides_rows_of_provider(kb, witness)
        .filter(|row| kb.canonical_sort_sym(row.spec_base) == spec_canon)
        .map(|row| row.bindings(kb))
        .collect();
    if views.is_empty() {
        return false;
    }
    let mut bound = false;
    for (param, vid) in spec_param_vars(kb, spec) {
        let open = match spec_param_binding(kb, subst, vid) {
            None => vid,
            Some(at) => match kb.value_global_var(&at) {
                Some(var) => var,
                None => continue,
            },
        };
        let label = short_name_of(kb.local_name_of(param)).to_owned();
        let written: Vec<Option<Value>> = views
            .iter()
            .map(|view| {
                view.iter()
                    .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == label)
                    .map(|(_, v)| v.clone())
                    .filter(|v| type_is_ground(kb, v))
            })
            .collect();
        let Some(Some(first)) = written.first().cloned() else {
            continue;
        };
        let one_type = written.iter().all(|w| {
            w.as_ref()
                .is_some_and(|w| unify_types(kb, &mut Substitution::new(), w, &first))
        });
        if one_type {
            subst.bind_value(kb, open, first);
            bound = true;
        }
    }
    bound
}

/// Bind each parameter of `requirement`'s spec a call's `subst` leaves open to the type the
/// requirement that answers the call writes for it, read at the body's rigids where it names
/// a parameter in scope: under `requires Pc[C = C, Element = Bit]`, `Pc.both()` is at
/// `Element = Bit`, and under `requires Pc[C = C, Element = E]` at the caller's `E`; so are
/// its own `requires Unit[T = Element]` and its result. A parameter bound to one of the
/// caller's own parameters is not open. `false` where nothing was bound.
pub(super) fn bind_params_the_requirement_says(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &mut Substitution,
    requirement: &SortGoal,
) -> bool {
    let rigids = env.param_rigids();
    let mut bound = false;
    for (param, vid) in spec_param_vars(kb, requirement.spec_sort) {
        let Some(written) = goal_binding_value(kb, requirement, param).cloned() else {
            continue;
        };
        // Each name of a parameter in scope, at any depth, is the body's rigid for it.
        let said = rewrite_type_leaves(kb, &written, &|kb, leaf| {
            let var = match leaf.head(kb) {
                ViewHead::Var(Var::Global(var)) => var,
                _ => type_param_global_var(kb, ref_or_nullary_name_view(kb, leaf)?)?,
            };
            let (_, rigid) = rigids.iter().find(|(param, _)| *param == var)?;
            Some(Value::term(*rigid))
        })
        .unwrap_or(written);
        if !type_is_determined(kb, &said) || type_mentions_type_var(kb, &said) {
            continue;
        }
        let open = match spec_param_binding(kb, subst, vid) {
            None => vid,
            Some(bound) => match kb.value_global_var(&bound) {
                Some(var) if !rigids.iter().any(|(param, _)| *param == var) => var,
                _ => continue,
            },
        };
        subst.bind_value(kb, open, said);
        bound = true;
    }
    bound
}

/// WI-20261003-QGVB1 — why no provision answers a `goal` whose requirement leaves slots open
/// that several provisions answer, each naming other types for them ([`open_slots_said`]):
/// the slots, the providers and the goal they answer.
pub(super) struct OpenSlotsNamedApart {
    /// What leaves the slots unwritten: "the requirement", "the bracket".
    writer: &'static str,
    slots: Vec<String>,
    providers: Vec<String>,
    answered: String,
}

impl OpenSlotsNamedApart {
    /// `None` where that is not why: the goal leaves nothing open, or the provisions that
    /// answer the rest say it alike.
    pub(super) fn of(kb: &mut KnowledgeBase, goal: &SortGoal) -> Option<Self> {
        let open = goal.left_open.to_vec();
        if open.is_empty() {
            return None;
        }
        let OpenSlotsSaid::Apart(providers) = open_slots_said(kb, goal, &open) else {
            return None;
        };
        let (written, slots) = written_slots(kb, goal, &open);
        Some(Self::named(kb, "the requirement", slots, &providers, &written))
    }

    /// The same of a call's bracket, which leaves out the parameters [`left_out_of`] names:
    /// `Pc[C = Bag].both()` beside `WInt provides Pc[C = Bag, Element = Int64]` and `WStr
    /// provides Pc[C = Bag, Element = String]`.
    pub(super) fn of_bracket(kb: &mut KnowledgeBase, goal: &SortGoal) -> Option<Self> {
        let (written, unwritten) = left_out_of(kb, goal)?;
        let OpenSlotsSaid::Apart(providers) = open_slots_said(kb, &written, &unwritten) else {
            return None;
        };
        let slots = unwritten
            .iter()
            .map(|k| short_name_of(kb.local_name_of(*k)).to_owned())
            .collect();
        Some(Self::named(kb, "the bracket", slots, &providers, &written))
    }

    fn named(
        kb: &KnowledgeBase,
        writer: &'static str,
        slots: Vec<String>,
        providers: &[Symbol],
        written: &SortGoal,
    ) -> Self {
        OpenSlotsNamedApart {
            writer,
            slots,
            providers: providers
                .iter()
                .map(|p| kb.qualified_name_of(*p).to_string())
                .collect(),
            answered: format_goal(kb, written),
        }
    }

    /// "the requirement leaves `Q` unwritten, and `A` and `B` answer `Pair[P = Leaf]` naming
    /// different types for it".
    pub(super) fn account(&self) -> String {
        let quote = |xs: &[String], sep: &str| {
            xs.iter()
                .map(|x| format!("`{x}`"))
                .collect::<Vec<_>>()
                .join(sep)
        };
        format!(
            "{} leaves {} unwritten, and {} answer `{}` naming different types for it",
            self.writer,
            quote(&self.slots, ", "),
            quote(&self.providers, " and "),
            self.answered,
        )
    }
}

/// Why no provision answers a `goal` that leaves a slot of a type in it unfixed: the
/// provisions that answer it do so at instances of that slot only (§5.2). The slots, as
/// `N` of `Buf`, and those providers.
pub(super) struct UnfixedAtInstances {
    /// Each slot, as the parameter's short name and its sort's.
    slots: Vec<(String, String)>,
    pub(super) providers: Vec<String>,
}

impl UnfixedAtInstances {
    /// `None` where that is not why: the goal fixes every slot of every type it holds, a
    /// provision answers it as it stands — one that holds at every value of the slot, whose
    /// failure is then beneath it — or no provision answers it at any value of the slots it
    /// leaves unfixed. Asked where only a search beneath had failed, a derived row generic in
    /// the slot (`TypeValue[T = List[T = E]]` at a bare `List`) was named as one at an
    /// instance, and its library's own repair dropped (MEASURED: `wi_n31xx…::a_library_spec_
    /// with_no_answering_row_is_refused_naming_a_value`).
    pub(super) fn of(
        kb: &mut KnowledgeBase,
        goal: &SortGoal,
        sigma: Option<&SigmaCtx>,
    ) -> Option<Self> {
        let mut slots: Vec<(String, String)> = Vec::new();
        for (_, v) in &goal.bindings {
            unfixed_slots_of(kb, v, &mut slots);
        }
        if slots.is_empty() || !candidates_at(kb, goal, sigma, &[], GoalReading::CallSite).is_empty()
        {
            return None;
        }
        let mut providers: Vec<String> = Vec::new();
        for cand in candidates_at(kb, goal, sigma, &[], GoalReading::AtAnyInstance) {
            let name = kb.qualified_name_of(cand.impl_sort).to_string();
            if !providers.contains(&name) {
                providers.push(name);
            }
        }
        (!providers.is_empty()).then_some(UnfixedAtInstances { slots, providers })
    }

    /// "nothing here fixes `N` of `Buf`, and `QB` provides `Store` only at an instance of
    /// it: write it in the type of the value".
    pub(super) fn account(&self, spec: &str) -> String {
        let slots: Vec<String> = self
            .slots
            .iter()
            .map(|(param, sort)| format!("`{param}` of `{sort}`"))
            .collect();
        let providers: Vec<String> = self.providers.iter().map(|p| format!("`{p}`")).collect();
        let provide = if providers.len() == 1 { "provides" } else { "provide" };
        let it = if slots.len() == 1 { "it" } else { "them" };
        format!(
            "nothing here fixes {}, and {} {provide} `{spec}` only at an instance of {it}: \
             write {it} in the type of the value",
            slots.join(", "),
            providers.join(" and "),
        )
    }
}

/// Each slot of a sort in `ty` that `ty` leaves unfixed — left out, or given the
/// placeholder of a parameter nothing named — as `N` of `Buf`, pushed to `out`.
fn unfixed_slots_of(kb: &mut KnowledgeBase, ty: &Value, out: &mut Vec<(String, String)>) {
    if !applies_a_sort_with_its_variables(kb, ty) {
        return;
    }
    let Some((base, written)) = sort_application_parts(kb, ty) else {
        return;
    };
    let sort_name = short_name_of(kb.local_name_of(base)).to_owned();
    for param in kb.type_params_of_sort(base) {
        let short = short_name_of(&param).to_owned();
        if sort_param_is_effect_row(kb, base, &short) {
            continue;
        }
        let value = written
            .iter()
            .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == short)
            .map(|(_, v)| v.clone());
        match value {
            Some(v) if !is_unfixed_element(kb, &v) => {
                unfixed_slots_of(kb, &v, out)
            }
            _ => {
                let slot = (short, sort_name.clone());
                if !out.contains(&slot) {
                    out.push(slot);
                }
            }
        }
    }
}

/// `goal` at the slots it writes, and the short names of the `open` ones it leaves out.
fn written_slots(
    kb: &KnowledgeBase,
    goal: &SortGoal,
    open: &[Symbol],
) -> (SortGoal, Vec<String>) {
    let written = SortGoal {
        spec_sort: goal.spec_sort,
        bindings: goal
            .bindings
            .iter()
            .filter(|(k, _)| !open.contains(k))
            .cloned()
            .collect(),
        carrier: goal.carrier.clone(),
        left_open: goal.left_open.clone(),
    };
    let names = open
        .iter()
        .map(|k| short_name_of(kb.local_name_of(*k)).to_owned())
        .collect();
    (written, names)
}

/// 077 S3b.6b++ — is `spec` a MEMBERSHIP TEST of its type: `SortDomain`, whose `check` asks
/// whether a value is of the type and whose `fill` makes one, or `Fillable`, which makes one?
fn is_membership_spec(kb: &KnowledgeBase, spec: Symbol) -> bool {
    [SORT_DOMAIN_SPEC, FILLABLE_SPEC]
        .iter()
        .any(|q| kb.try_resolve_symbol(q).is_some_and(|s| same_sort_canonical(kb, spec, s)))
}

/// 077 S3b.6b++ — A MEMBERSHIP TEST IS ITS TYPE'S OWN. A provision answers `SortDomain[T = Tag]`
/// (or `Fillable[T = Tag]`) only where it is written at `Tag`'s sort: one written at a sort
/// `Tag` requires or provides tests the wider type, which holds of values that are no `Tag`.
/// A constructor names its sort (`some[T = Int64]` is an `Option`). A type that names no sort
/// — a type parameter, an arrow, a tuple, the bottom type — is matched as before, by its own
/// arms of [`match_candidate_against_goal`].
///
/// MEASURED before: over `sort Marker[T] end` and `sort Tag { entity tag(n: Int64) requires
/// Marker[Int64] }`, `Tag`'s own provision failed its requirement, which nothing provides, and
/// the one of a sort checked only at load, `Marker provides SortDomain[T = Marker[T = T]]`,
/// answered through `Tag <: Marker[T = Int64]`: `SortDomain[Tag].check(1)` held,
/// `SortDomain[Tag].fill(?x)` left `?x` unbound, and an operation that counts the values of its
/// `X` with `requires SortDomain[T = X]` counted three at `X = Tag`, where one is a `Tag`. Now
/// each is refused at load, as `eq` at `Tag` is ("no provider answers `Marker[T = Int64]`"),
/// and a provision of `Marker[T = Int64]` makes them answer, `check(1)` with no solution.
fn written_at_the_asked_sort(kb: &mut KnowledgeBase, written: &Value, asked: &Value) -> bool {
    let named = |kb: &mut KnowledgeBase, ty: &Value| match type_head(kb, ty) {
        TypeHead::SortRef(s) | TypeHead::Parameterized { base: s } => kb.type_arg_owner(s),
        _ => None,
    };
    match (named(kb, written), named(kb, asked)) {
        (Some(w), Some(a)) => same_sort_canonical(kb, w, a),
        _ => true,
    }
}

/// [`collect_provides_candidates`], each spec parameter named in `open` discriminating no
/// provider ([`open_slots_said`]).
fn candidates_at(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    sigma: Option<&SigmaCtx>,
    open: &[String],
    reading: GoalReading,
) -> Vec<Candidate> {
    // WI-660: the spec-base bucket (built index) or the full scan, re-filtered BY CANONICAL
    // SORT (WI-20260923-N3W68 #10 — see [`provides_rows_of_spec_in`]). Collected — the loop
    // below borrows `kb` mutably.
    let candidates: Vec<ProvidesRow> = provides_rows_of_spec(kb, goal.spec_sort).collect();
    // Spec's type-param short names — hoisted out of the candidate
    // loop so the inner binding-walk just does a string membership
    // check instead of format!+resolve+sort-alias per binding.
    let type_param_names: Vec<String> = kb.type_params_of_sort(goal.spec_sort);

    // WI-714 (proposal 052): transitive-carrier acceptance (below) is a FALLBACK,
    // enabled only when the carrier does NOT directly provide the spec. A carrier
    // that BOTH directly and transitively provides `Stream` — `List provides Stream`
    // AND `List provides FiniteStream provides Stream` — must keep resolving to its
    // DIRECT impl; broadening unconditionally matched both and regressed to
    // `Ambiguous` (wi357). A `Relation` provides `Stream` ONLY through the chain
    // `Relation provides LogicalStream provides Stream` (no direct fact), so the
    // fallback fires exactly for it. Computed once (immutable) before the mutable
    // candidate loop.
    let carrier_directly_provides = goal
        .carrier
        .as_ref()
        .is_some_and(|c| provider_spec_view_bindings(kb, c.sort, goal.spec_sort).is_some());

    // The column whose instance grounds a provider's own parameters ([`MatchAt::of_column`]).
    let carrier_column = spec_carrier_param_or_sole(kb, goal.spec_sort);
    // A membership test is answered at its type's own sort ([`written_at_the_asked_sort`]).
    let membership = is_membership_spec(kb, goal.spec_sort);

    let mut out: Vec<Candidate> = Vec::new();
    for row in candidates {
        // WI-1110 — A CONVERSION IS NOT A PROVIDER. `Ord provides WeakOrd[T = T]` says
        // "hold an `Ord[T]` and you can obtain a `WeakOrd[T]`"; it does not say anything
        // has type `Ord`, and nothing ever will. Offering it here made `Ord` an answer to
        // every `WeakOrd` goal — MEASURED on the shipped tree, `WeakOrd[T = Int64]`
        // returned `[Ord, Int64]` and `WeakOrd[T = <rigid>]` returned `[Ord]` ALONE — so
        // every ordering goal at a real carrier carried a spurious second candidate
        // eliminated only by cycle detection running and failing, and at an abstract
        // element the only candidate offered was one that cannot answer.
        //
        // NOT A LOST ANSWER, A RELOCATED ONE: the row's carriers get their own direct
        // provision materialized by [`derive_forwarded_provisions`], whose predicate is
        // strictly wider than [`provision_is_conversion`] — so `Int64 provides WeakOrd`
        // exists as a fact and answers the goal `Ord` used to be offered for.
        //
        // The `goal.carrier = Some(..)` route (a VALUE dispatching a spec op, which
        // reaches `LogicalStream provides Stream` deliberately — WI-714 / WI-495 /
        // WI-496) is out of reach here rather than exempted: a conversion's target has a
        // carrier PARAMETER by construction, and a spec with one is not the
        // self-representing kind a value's static type dispatches through.
        //
        // A SKIP AT TWO READERS, NOT A CHANGE TO THE RELATION. The conversion stays a
        // live `SortProvidesInfo` fact — it has to, because `derive_forwarded_provisions`
        // reads it to materialize each carrier's row — so every OTHER reader still sees
        // it. MEASURED on the shipped tree rather than reasoned about, because a review
        // raised it as a hole and the measurement says something more precise:
        //
        //   sort_provides(Ord, WeakOrd)          = true
        //   sort_provides(Eq, PartialEq)         = true
        //   sort_ops_lookup(Ord, "compare")      = anthill.prelude.WeakOrd.compare
        //   sort_ops_lookup(Eq,  "eq")           = anthill.prelude.PartialEq.eq
        //
        // Every one of those is the RIGHT answer, and it is right for the conversion's
        // own reason: "hold an `Ord[T]` and you can obtain a `WeakOrd[T]`" is exactly
        // what "Ord provides WeakOrd, and `compare` is reachable through it" says. These
        // readers are not being fooled; they are reading the edge correctly. What they
        // cannot do is TELL a conversion from a membership claim — which only the two
        // readers below need to, one because a conversion can answer no goal (nothing
        // has type `Ord`) and one because its obligations belong to the eventual carrier.
        //
        // So the limitation is narrower than "patched readers": a FUTURE reader that
        // needs the distinction must be taught it here as these two were, because the
        // relation does not carry it. The finished shape marks the ROW (as
        // `mark_derived_provision` marks a derived one) so the relation itself
        // distinguishes a conversion. That is a change to the provision relation's
        // schema, and this ticket already moves the dictionary layout twice. WI-1111 owns
        // it, together with the prior question of whether this skip is needed at all once
        // a self-supplied slot is a projection rather than a search — see
        // [`SupplySource`].
        //
        // WI-1111 — AND A DERIVED ROW IS A CONVERSION WHEN THE EDGE IT WAS DERIVED
        // THROUGH IS ONE. A two-floor tower (`Top provides Mid[T = T]`,
        // `Mid provides Low[T = T]`) makes [`derive_forwarded_provisions`] assert
        // `Top provides Low[T = T]` — a row whose carrier is a SPEC and whose shape is a
        // conversion's, which the skip above cannot see: [`self_supplied_entries`]
        // deliberately reads no derived row back into the chain (it would give `Top` a
        // second slot for a dictionary already reachable inside its first), so
        // [`chain_has_conversion`] answers `false` for exactly these.
        //
        // MEASURED, and it is WI-1110's headline defect one floor up: `Low[T = Car,
        // E = Bool]` offered `["Top", "Car"]`, and the goals no carrier answers —
        // `Low[T = Car, E = Int64]`, the mirrored `Low[T = Bool, E = Car]` — offered
        // `["Top"]` ALONE, so a dispatch that should be refused resolved to a spec that
        // declares no operation and died at eval.
        //
        // THE ORIGIN IS THE QUESTION, NOT THE SHAPE, so that this stays the chain's
        // answer rather than a second copy of the predicate: `derived_provision_origin_of`
        // gives the forwarder the row came through (`Mid`), and `Top provides Mid` being
        // a conversion is what says `Top` already HOLDS a `Low` dictionary inside its
        // `Mid` slot. Nothing is deleted — the tower's real carriers get their own derived
        // `Low` rows in the same pass, which is the `conversion ⟹ derived-through`
        // invariant applied one level up. A derived row at a real carrier
        // (`Car provides Low[T = Car]`) has a concrete carrier binding, its origin edge is
        // no conversion, and it stays.
        //
        // BOTH SKIPS ARE ONE PREDICATE, [`is_conversion_row`], which the guard's provision
        // question (`provision_admits_carriers`, WI-20260925-PRVA2 (c)) asks too — the future
        // reader that needs the distinction, taught it here as the first paragraph says.
        if is_conversion_row(kb, &row) {
            continue;
        }
        let impl_sort = row.provider;

        // WI-350: when the call supplies a concrete receiver carrier (a
        // self-receiver spec — `head(s: Stream)` with `s : List[…]`),
        // keep only the impl that carrier provides. Without this, a spec
        // whose carrier is not a type parameter (Stream's only param is
        // the *element*) matches every impl's universally-quantified
        // `fact Stream[T]` and resolves `Ambiguous` for ≥2 impls — even a
        // fully concrete call. For type-parameter-carrier specs (`Eq`,
        // `Numeric`, `Iterable`) `goal.carrier` is `None` and binding
        // matching below does the discrimination. Canonicalize both sides:
        // `impl_sort` (a `SortProvidesInfo.sort_ref` functor) and the carrier
        // may be interned under different copies of the same logical sort —
        // the same normalization `sort_ops_lookup` applies to `impl_sort`.
        if let Some(carrier) = goal.carrier.as_ref().map(|c| c.sort) {
            // WI-714 (proposal 052): accept the provider when the carrier IS the
            // impl sort (the direct hot path) OR — only as a FALLBACK, when the
            // carrier does not directly provide the spec — when it TRANSITIVELY
            // provides it (a provider CHAIN). A `Relation[T, E]` value dispatches a
            // `Stream` op (`takeN`/`find`/`isEmpty`) whose only provider of
            // `Stream` is `LogicalStream` (`impl_sort = LogicalStream`), reached via
            // `Relation provides LogicalStream provides Stream`. Before 052 the typer
            // never saw a 2-hop carrier (a `.map` return type collapses to the direct
            // provider `Stream`), so exact-equality sufficed; a relation is the first
            // value whose STATIC type is two `provides` hops from the spec.
            // `sort_provides` is transitive and cycle-guarded.
            let impl_canon = kb.canonical_sort_sym(impl_sort);
            let carrier_canon = kb.canonical_sort_sym(carrier);
            let accept = impl_canon == carrier_canon
                || (!carrier_directly_provides && sort_provides(kb, carrier, impl_sort));
            if !accept {
                continue;
            }
        }

        let impl_param_set = impl_param_symbols(kb, impl_sort);
        let mut impl_subst: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
        let mut notes = MatchNotes {
            reading,
            ..MatchNotes::default()
        };
        let mut all_match = true;
        let mut resolved_head_bindings: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
        // Decoded here, for the rows the conversion test and the carrier filter kept.
        let view_bindings = row.bindings(kb);
        for (binding_short, candidate_value) in &view_bindings {
            let short_name = kb.local_name_of(*binding_short);
            if !type_param_names.iter().any(|n| n == short_name) {
                // Op-binding (auto-bound `eq`/`neq`/…) — doesn't drive
                // dispatch.
                continue;
            }
            if open.iter().any(|n| n == short_name_of(short_name)) {
                continue;
            }
            let per_call_value = match goal_binding_value(kb, goal, *binding_short) {
                Some(t) => t.clone(),
                None => {
                    // WI-387 + WI-714: the goal under-constrains this spec param (no
                    // per-call value). The decision turns on the param's ROLE:
                    //  - An EFFECT-ROW param the goal omits is NON-discriminating on
                    //    BOTH paths — carrier-less (provider admissibility: "does some
                    //    carrier provide Stream?") AND the concrete self-receiver path
                    //    (`goal.carrier = Some`), where the carrier filter above has
                    //    ALREADY selected the impl. A row is the observation effect,
                    //    not carrier identity, so it must not drop the candidate (two
                    //    providers still resolve `Ambiguous`; the dispatch analogue of
                    //    FIX 3 — a provided `E` covers, it does not demand). Keyed on
                    //    the SPEC PARAM (`sort_param_is_effect_row`), not the binding
                    //    value's surface shape, so it holds whether the provider writes
                    //    a concrete row (`E = {}`) OR threads its own param (`E = E`,
                    //    LogicalStream / Relation — a bare param ref, not an
                    //    `effects_rows` literal); else `head`/`find` on such a carrier
                    //    resolve `NoCandidates`.
                    //  - A TYPE param the goal omits (a concrete `T = Int` on `fact
                    //    Eq[T = Int]`) IS discriminating and keeps the strict reject —
                    //    else every concrete `Eq` impl would match a bare `Eq` goal (a
                    //    coherence violation: wi325 / wi237); WI-357's pre-dispatch
                    //    element re-walk owns the self-receiver element threading.
                    let param_name = kb.local_name_of(*binding_short).to_string();
                    if sort_param_is_effect_row(kb, goal.spec_sort, &param_name) {
                        continue;
                    }
                    //  - WI-20261122-CXR5B (c3/g4 of `docs/design/spec-carrier-set.md`): where
                    //    the carrier filter above has selected the row and the row binds the
                    //    param to a PARAMETER OF ITS PROVIDER (`Ones provides Src[T = T]`), the
                    //    provision is at every value of it, and a goal that leaves it out is at
                    //    one of them: `Src.make[Src = Ones]()`, the call naming its provider and
                    //    fixing no `T`. Rejected, that call matched no provision (g4, MEASURED).
                    //    A concrete binding (`Eq[T = Int]`) and a structured one stay
                    //    discriminating, and so does every binding of a goal with no carrier.
                    if goal.carrier.is_some() && impl_param_ref(kb, candidate_value, &impl_param_set).is_some() {
                        continue;
                    }
                    all_match = false;
                    break;
                }
            };
            let at = MatchAt::of_column(kb, carrier_column, *binding_short);
            if !match_candidate_against_goal(
                kb,
                impl_sort,
                at, // a top-level binding: at its column, arm (2a) views the goal's carrier
                candidate_value,
                &per_call_value,
                &impl_param_set,
                &mut impl_subst,
                &mut notes,
                sigma,
            ) {
                all_match = false;
                break;
            }
            if membership && !written_at_the_asked_sort(kb, candidate_value, &per_call_value) {
                all_match = false;
                break;
            }
            // Build resolved head bindings inline; consumers want the
            // per-callsite ground value (not the candidate's free
            // pattern).
            resolved_head_bindings.push((*binding_short, per_call_value));
        }
        if !all_match {
            continue;
        }
        // WI-20260828-EKWDC — AND THE RECEIVER'S OWN ARGUMENTS FILL WHAT THE PROVISION
        // HEAD LEFT FREE. See [`carrier_arg_impl_subst`] for the rule and the shape it
        // exists for.
        carrier_arg_impl_subst(kb, goal, impl_sort, &impl_param_set, &mut impl_subst);
        // A PROVISION THE BOTTOM TYPE MET AT A STRUCTURED HEAD left that head's parameters
        // open: where its conditions name one, which of its instances answers is a guess, and
        // it is no candidate (the WI-824/828 rule that no answer is the honest one for what
        // nothing pinned). `ListDesc provides Desc[T = List[T = E]] :- Desc[T = E]` met at
        // `Nothing` asks `Desc[T = E]` of an `E` nothing names.
        if !notes.open_at_bottom.is_empty()
            && provider_conditions_name(kb, impl_sort, &impl_subst, goal.spec_sort, &notes.open_at_bottom)
        {
            continue;
        }
        let cand = Candidate {
            impl_sort,
            resolved_head_bindings,
            impl_subst,
            row: row.rid,
        };
        // WI-1032 — TWO PROVISIONS THAT SAY THE SAME THING ARE ONE CANDIDATE. The rule
        // was already written down, one layer over, at [`Provider::SelfProvider`]: "Two
        // self-provisions of one spec by one carrier are therefore ONE candidate, which is
        // right: they name one member set, and a disagreement between their BINDINGS is
        // `ConflictingProvisionBindings`'s (WI-842), not a second dictionary." The LOAD
        // grouping had it — `record` collapses duplicate `SelfProvider`s — and this
        // collector did not.
        //
        // Structural equality is the whole criterion and it is SOUND BY CONSTRUCTION: a
        // `Candidate` is `(impl_sort, resolved_head_bindings, impl_subst)` beside the row
        // its head is read from, and everything downstream — the resolved tree node, the
        // subgoals `requires_chain(impl_sort)` instantiates through `impl_subst`, the rank
        // its head has ([`pick_most_specific`]) — is a function of exactly those. Two
        // candidates equal in the three, whose rows' heads each answer the other's, resolve
        // and rank identically, so picking either is picking the same thing. This is NOT
        // first-match: candidates that differ in ANY of it are all kept, and
        // `pick_most_specific` still refuses to choose among them.
        //
        // WHAT IT FIXES, measured: `sort Leaf { provides Desc[T = Leaf]; operation
        // describe … }` beside a namespace `fact Desc[T = Leaf]` is ONE dictionary written
        // in two places, and the CALL was refused — `2 instances provide Desc (Leaf,
        // Leaf)`, naming one carrier twice and advising a repair that changes nothing. A
        // program with a single implementation, rejected.
        //
        // WHICH COHERENCE CELL THAT IS, stated because the first cut of this comment got
        // it WRONG and review measured it: NOT WI-859's (1 fact, 0 witnesses, 1
        // self-provider). `Provider::Fact` is recorded only when the provision BINDS an op
        // (`provision_binds_any_op` → `binding_op_symbol`, which demands a
        // `SymbolKind::Operation` value), and a bare `fact Desc[T = Leaf]` binds a SORT. So
        // both provisions classify as `SelfProvider(Leaf)`, `record` collapses them, and
        // the group holds ONE — cell (0, 0, 1), which the size gate skips and
        // `fact_beside_self_provider_is_one_carrier` never sees. WI-859's licence for its
        // own cell was therefore never falsified by this; the shape that IS in (1, 0, 1) is
        // the op-binding pair below, which genuinely has a conflict.
        //
        // AND IT IS IN THE COLLECTOR, not at `pick_most_specific`, because a SECOND
        // consumer counts: `check_selection_bindings` refuses an unthreadable selection on
        // `candidates.len() > 1`, and its own doc says why the sole-provider case is
        // accepted — "with a sole provider the pin necessarily names it, so accepting is
        // exact rather than lenient". Two provisions saying one thing ARE a sole provider,
        // so deduping here makes that gate exact too; deduping at the tie would have left
        // it refusing a selection that could not have differed.
        //
        // The op-binding leg is why the CONFLICTING pair collapses rather than merely
        // rendering badly: the loop above `continue`s on any binding that is not a spec
        // TYPE param, so a `fact Desc[T = Leaf, describe = otherDescribe]` differs from a
        // bare `provides Desc[T = Leaf]` in nothing this struct records. As PROVISIONS they
        // agree, so collapsing them is right, and it is what lets the genuine conflict
        // reach the reader that can SEE it — WI-1027's supplier tie, which names the two
        // texts by supply route instead of printing the carrier twice.
        //
        // ONE ASYMMETRY THIS CREATES, recorded because it is the WI-838 shape: for the
        // `[SelfProvider, Fact]` pair the LOAD grouping still counts TWO (its `record`
        // dedup is per-KIND and cannot merge a `SelfProvider(Symbol)` with a
        // `Fact(TermId)`), while this collector now counts ONE. Benign today — the group
        // is admitted by `fact_beside_self_provider_is_one_carrier` and the conflict lands
        // on the supplier tie — but the two readers no longer agree about how many
        // provisions a carrier has, and the arm's own justification ("the group cannot tell
        // that shape from a rival, because the question is per-OP and a group is per-SPEC")
        // described a symmetric ignorance that is now one-sided.
        //
        // CANONICAL, not raw, on the carrier: one qualified name can be interned under
        // several `Symbol`s, and `push_supplier_deduped` dedups canonically for exactly
        // that reason — "a raw compare would let ONE operation reached through two interned
        // copies read as two candidates — refusing a correct program". No driver exists
        // today (WI-838 measured every provision's carrier equal to its canonical symbol),
        // so this is untested; it is spelled the strong way because the untested direction
        // is refusing a correct program, and because the named owner of the rule spells it
        // so. The other three fields compare by what they hold: per-call values from ONE
        // goal, so two provisions that agree produce the same value at each key — the same
        // `TermId` where it is a term, and structurally the same where it rides another
        // carrier ([`same_bindings`]).
        let cand_carrier = kb.canonical_sort_sym(cand.impl_sort);
        let mut same = false;
        for c in &out {
            if kb.canonical_sort_sym(c.impl_sort) == cand_carrier
                && same_bindings(kb, &c.resolved_head_bindings, &cand.resolved_head_bindings)
                && same_bindings(kb, &c.impl_subst, &cand.impl_subst)
                && (c.row == cand.row
                    || head_answers(kb, c.row, cand.row) && head_answers(kb, cand.row, c.row))
            {
                same = true;
                break;
            }
        }
        if !same {
            out.push(cand);
        }
    }
    out
}

/// Two binding lists that say the same thing in the same order: each key, and each value —
/// a hash-consed one by its `TermId`, one on another carrier by its structure. The equality
/// two lists of `TermId`s had by `==`, for bindings that may ride any carrier.
pub(super) fn same_bindings(
    kb: &KnowledgeBase,
    a: &[(Symbol, Value)],
    b: &[(Symbol, Value)],
) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).all(|((ka, va), (kb_, vb))| {
            ka == kb_
                && match (va, vb) {
                    (Value::Term { id: x, .. }, Value::Term { id: y, .. }) => x == y,
                    _ => views_structurally_equal(kb, va, vb),
                }
        })
}

/// WI-20260828-EKWDC — extend a candidate's impl-param substitution with the arguments
/// the RECEIVER's own type wrote at that carrier.
///
/// `impl_subst` is what [`candidate_provider_sub_goals`] instantiates the carrier's
/// `requires` chain through, and it is built by matching the PROVISION HEAD against the
/// goal. A head names only the parameters the spec is about, so every other parameter of
/// the carrier stays a bare reference into the carrier's own declaration. The stdlib's
/// `MappedStream` was the measured case: it declared `requires Iterable[C = Source,
/// Element = SourceElement, E = SourceEffects]`, three parameters that `provides Stream[T = T,
/// E = {SourceEffects, TransformEffects}]` does not write, so the sub-goal that reached the
/// resolver was `Iterable[C = MappedStream.Source, …]`, which asks about a PARAMETER; nothing
/// provides that, and `Stream.splitFirst(mapped(xs, inc))` was refused for a receiver whose
/// type is fully ground. (That clause is deleted since WI-20261005-2KV4Y — no body read it; the
/// shape is driven by `wi_ekwdc_carrier_requires_instantiation_test`'s `Pairer`.)
///
/// ADDITIVE, NEVER OVERRIDING. Only a parameter the head match left unbound is filled.
/// The head match is what the goal DEMANDED of this provision, so it stays the
/// authority; a receiver argument is what the value happens to be, which can only be
/// consulted where the demand said nothing. That also bounds the change: no dispatch
/// whose head already pinned a parameter can resolve differently than before.
///
/// ACROSS THE PROVIDER CHAIN AS WELL AS AT THE CARRIER ITSELF, through
/// [`provision_path_subst`]. `collect_provides_candidates` accepts a candidate the carrier
/// reaches only TRANSITIVELY (WI-714), so `impl_sort` can be a sort the receiver's type
/// never mentions; there it is the carrier's PROVISION that connects them, composed per
/// hop. At zero hops that walk is the identity and this is the receiver's arguments
/// aligned to the carrier's parameters, which is the shape [`GoalCarrier`] exists for.
///
/// JOINED BY SHORT NAME, which is exact here and nowhere else: both sides are parameters
/// of ONE sort, and [`impl_param_symbols`] already resolves them from that sort's
/// qualified name. (Across scopes it would not be — a `requires` clause and the spec it
/// names mint different symbols for one parameter, which is why
/// [`direct_requires`] compares local names and why `resolve_requires_bindings` re-keys.)
///
/// THE RECEIVER IS THE PROVIDER ITSELF here — [`SortGoal::carrier`] is where a
/// self-receiver spec's carrier lives (WI-350) — so its arguments are the provider's
/// type-vars. Through a BINDING it is not: a bare reference to the provider's sort there is
/// any instance of it, and the matcher's arm that aligned one with the goal's slots (`Set
/// provides PartialEq[T = Set]` against a `Set[T = Int64]`) is gone (WI-20261215-AEZR4); a
/// binding written at the provider's own parameters (`Self`) binds them by matching.
pub(super) fn carrier_arg_impl_subst(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    impl_sort: Symbol,
    impl_params: &[Symbol],
    impl_subst: &mut SmallVec<[(Symbol, Value); 2]>,
) {
    let Some(carrier) = goal.carrier.as_ref() else {
        return;
    };
    let Some(path) = sort_args_viewed_at(kb, carrier.sort, &carrier.args, impl_sort) else {
        return;
    };
    // RE-KEYED THROUGH `impl_params`, the caller's own parameter symbols, rather than
    // trusting the walk's keys to have landed on the same ones. They are resolved from a
    // qualified name at both ends, so today they agree — but `carrier.sort` is CANONICAL
    // (`canonical_sort_sym`) where `impl_sort` is the raw `SortProvidesInfo.sort_ref`
    // functor, and the typer canonicalizes exactly because one qualified name can be
    // interned under several `Symbol`s (WI-838/WI-864). A disagreement would be SILENT IN
    // BOTH DIRECTIONS: the additivity test below would not see the head match's binding,
    // so a duplicate key would be pushed, and [`sigma_subst_type`]'s `*k == s` would
    // never match the `Ref` in the `requires` clause, so the fill would do nothing.
    for (param, value) in align_by_short_name(kb, &path, impl_params) {
        if impl_subst.iter().any(|(k, _)| *k == param) {
            continue;
        }
        impl_subst.push((param, value));
    }
}

/// `sort` at the arguments `args`, read AT `base` — a sort it provides, or itself: `base`'s
/// own parameters in the receiver's terms. The receiver's arguments are first re-keyed by
/// `sort`'s own parameter symbols — the form [`sigma_subst_type`] matches, and
/// the starting substitution of [`provision_path_subst`]'s walk; at zero hops that IS the
/// answer. `None` when `sort` does not reach `base`.
///
/// The one spelling of that read for [`carrier_arg_impl_subst`], whose receiver is the
/// goal's carrier, and [`carrier_viewed_at`], whose receiver is a binding's value.
fn sort_args_viewed_at(
    kb: &mut KnowledgeBase,
    sort: Symbol,
    args: &[(Symbol, Value)],
    base: Symbol,
) -> Option<SmallVec<[(Symbol, Value); 2]>> {
    let params = impl_param_symbols(kb, sort);
    let own = align_by_short_name(kb, args, &params);
    let mut visited: SmallVec<[Symbol; 8]> = SmallVec::new();
    provision_path_subst(kb, sort, &own, base, &mut visited)
}

/// WI-20260828-EKWDC — re-key `pairs` by the parameter symbols of one sort, joining on
/// SHORT NAME. The written key of a type argument and the sort's own parameter symbol are
/// two spellings of one parameter; see [`carrier_arg_impl_subst`] for why that join is
/// exact within a sort and nowhere else. A key naming no parameter of the sort is
/// dropped — it constrains nothing the substitution can reach.
pub(super) fn align_by_short_name<T: Clone>(
    kb: &KnowledgeBase,
    pairs: &[(Symbol, T)],
    params: &[Symbol],
) -> SmallVec<[(Symbol, T); 2]> {
    let mut out: SmallVec<[(Symbol, T); 2]> = SmallVec::new();
    for (written, value) in pairs {
        let short = short_name_of(kb.local_name_of(*written));
        if let Some(param) = params
            .iter()
            .copied()
            .find(|&p| short_name_of(kb.local_name_of(p)) == short)
        {
            out.push((param, value.clone()));
        }
    }
    out
}

/// WI-20260828-EKWDC (two-hop) — the substitution from `impl_sort`'s OWN type parameters
/// to types in the RECEIVER's terms, following the `provides` chain from `from` to
/// `impl_sort`.
///
/// AT ZERO HOPS this is the identity: `from` IS the sort whose provision head was
/// matched, so its parameters are already the receiver's own and `from_subst` is the
/// answer. That is the shape [`GoalCarrier`] was introduced for.
///
/// AT ONE OR MORE HOPS the receiver's arguments are NOT the answer, and this is the whole
/// reason the walk exists. `collect_provides_candidates` accepts a candidate the carrier
/// reaches only TRANSITIVELY (WI-714: `Relation provides LogicalStream provides Stream`),
/// so `impl_sort` is a sort the receiver's type never mentions — `Chained[Out = Int64]`
/// says nothing about `Mid.Src`. What connects them is the CARRIER'S PROVISION: `Chained
/// provides Mid[Src = Heavy, Out = Out]` maps the intermediate's parameters to types
/// written in the carrier's own parameter space, and instantiating THOSE at `from_subst`
/// carries the receiver's arguments across the hop. Composed per hop, exactly as
/// [`transitive_provision_view`] composes its own view, and recursive for the same reason:
/// nothing bounds the chain at one edge.
///
/// MEASURED as the shape it exists for — one fixture, two carriers differing in whether
/// the sort carrying the `requires` is the receiver's own or one hop away:
///
/// ```text
/// sort Mid { sort Src = ?  sort Out = ?          -- constructor-less
///   requires Tagger[T = Src]                     -- names Src
///   provides Stream[T = Out, E = {}]             -- names Out, NOT Src
///   operation splitFirst(m: Mid) -> ... }
/// sort Chained { sort Out = ?  entity chained(item: Heavy, out: Out)
///   provides Mid[Src = Heavy, Out = Out]  ... }
/// ```
///
/// `Stream.splitFirst(chained(heavy(7), 42))` asked `Tagger[T = Mid.Src]` — the
/// INTERMEDIATE's declaration parameter — and is now `Tagger[T = Heavy]`, read off the
/// provision.
///
/// FIRST PATH WINS where several reach `impl_sort`, and the cycle guard is `visited`.
/// Both are [`transitive_provision_view`]'s properties, held for its reasons: a carrier
/// with two routes to one spec is a coherence question its own readers answer, not one to
/// re-decide here.
fn provision_path_subst(
    kb: &mut KnowledgeBase,
    from: Symbol,
    from_subst: &[(Symbol, Value)],
    impl_sort: Symbol,
    visited: &mut SmallVec<[Symbol; 8]>,
) -> Option<SmallVec<[(Symbol, Value); 2]>> {
    if same_sort_canonical(kb, from, impl_sort) {
        return Some(from_subst.iter().cloned().collect());
    }
    if visited.iter().any(|&v| same_sort_canonical(kb, v, from)) {
        return None;
    }
    visited.push(from);
    // THE DIRECT EDGE FIRST. `directly_provided_specs` returns provides-facts in
    // assertion order, so a plain DFS would take whichever edge happens to come first —
    // and where `from` reaches `impl_sort` BOTH directly and through an intermediate
    // (`List provides Stream` beside `List provides FiniteStream provides Stream`, the
    // very shape WI-714's fallback is written around), that means discharging
    // `impl_sort`'s `requires` at what the INTERMEDIATE's provision binds rather than at
    // what `from` itself wrote. `collect_provides_candidates`, this walk's only caller,
    // states the preference one level up — "accept when the carrier IS the impl sort (the
    // direct hot path) OR — only as a FALLBACK … when it TRANSITIVELY provides it" — and
    // a walk that contradicted its own caller would bind a requirement to the wrong type
    // with both arms naming a concrete sort, so nothing downstream could tell.
    //
    // NOT the same question as the "first path wins" note above, which is about two
    // routes to one SPEC — a coherence matter its own readers answer. This is two routes
    // to one PROVIDER SORT, which coherence does not refuse.
    let mut edges = directly_provided_specs(kb, from);
    if let Some(i) = edges
        .iter()
        .position(|&e| same_sort_canonical(kb, e, impl_sort))
    {
        edges.swap(0, i);
    }
    for intermediate in edges {
        let Some(view) = provider_spec_view_bindings(kb, from, intermediate) else {
            continue;
        };
        // `view` keys the INTERMEDIATE's parameters and writes their values in `from`'s
        // parameter space; instantiate those values at `from_subst` so what crosses the
        // hop is in the receiver's terms.
        let inter_params = impl_param_symbols(kb, intermediate);
        let mut inter_subst: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
        for (key, value) in view {
            let short = short_name_of(kb.local_name_of(key)).to_string();
            let Some(param) = inter_params
                .iter()
                .copied()
                .find(|&p| short_name_of(kb.local_name_of(p)) == short)
            else {
                continue;
            };
            let instantiated = sigma_subst_type(kb, &value, from_subst);
            inter_subst.push((param, instantiated));
        }
        if let Some(found) =
            provision_path_subst(kb, intermediate, &inter_subst, impl_sort, visited)
        {
            return Some(found);
        }
    }
    None
}

/// Is `functor` THE reflect view wrapper `anthill.reflect.SortView`? The ONE discriminant
/// for "this stored spec term is a view, whose positional 0 is the base" (WI-20260923-N3W68
/// #9) — for the typer and the loader's provision decoders (`provides_spec_base_sym`,
/// `qualified_spec_text`, `spec_binding_texts`) alike.
///
/// NOT for the reflect builtins that read an instance a PROGRAM builds
/// (`extract_sort_ref`, `resolve_sort_instantiation_param`): they keep reading the LOCAL
/// NAME, because their input is a reflective value whose author may spell the wrapper
/// unqualified — `SortView(Eq, T = Int64)` interned bare, which is how their own tests
/// build it. The provision relation's `spec` field is minted by the loader with the reflect
/// symbol itself, so for it identity is exact.
///
/// BY IDENTITY, NOT BY NAME (WI-20260923-32XFQ). The qualified name compared EXACTLY, so a
/// copy of the symbol interned in another scope still answers — and a USER sort that
/// happens to be called `SortView` does not. It used to be asked by name at every site: a
/// dotted suffix here (`anything.SortView`, admitted as a "re-export" nothing writes), the
/// last segment in the loader (which also takes a top-level `SortView`), the local name in
/// the builtins. A spec its author called `SortView` was then read as the wrapper, its
/// "base" looked for in a positional slot a bare spec has none of, and its provision
/// decoded as NOTHING — MEASURED, `Widget provides SortView` hid a defaulted member from
/// `widget(n: 1).describe()`, namespaced or not (`wi_32xfq_found_divergences_test`). N3W68
/// had already unified the typer's five spellings on the suffix; the census it ran could not
/// see this, because no corpus names a sort `SortView`.
pub(crate) fn is_sort_view_functor(kb: &KnowledgeBase, functor: Symbol) -> bool {
    kb.qualified_name_of(functor) == "anthill.reflect.SortView"
}

/// Unwrap a stored `SortView(base, …named)` term into `(base_sort_sym, named_bindings)`.
/// Accepts a bare functor (no SortView wrap) as the no-bindings case. Returns `None` for
/// shapes that don't fit either case (caller must filter).
///
/// [`unwrap_spec_view_value`] for a hash-consed view: each binding is the term the view
/// stores, answered as a value like every other reader's.
pub(crate) fn unwrap_spec_view(
    kb: &KnowledgeBase,
    spec_view_tid: TermId,
) -> Option<(Symbol, SmallVec<[(Symbol, Value); 2]>)> {
    let base = crate::kb::load::provides_spec_base_sym(kb, spec_view_tid)?;
    Some((base, spec_view_bindings(kb, spec_view_tid)))
}

/// The NAMED bindings of a stored spec view, each the term it stores: a `SortView`'s named
/// arguments, and none for a bare spec or a bare application. The bindings half of
/// [`unwrap_spec_view`], for a reader that already holds the base.
pub(super) fn spec_view_bindings(
    kb: &KnowledgeBase,
    spec_view_tid: TermId,
) -> SmallVec<[(Symbol, Value); 2]> {
    stored_spec_view_bindings(kb, spec_view_tid)
        .iter()
        .map(|(k, v)| (*k, Value::term(*v)))
        .collect()
}

/// [`spec_view_bindings`] where the view stores them, nothing built: for a reader that asks
/// a question of the bindings and keeps none of them.
pub(super) fn stored_spec_view_bindings(
    kb: &KnowledgeBase,
    spec_view_tid: TermId,
) -> &[(Symbol, TermId)] {
    match kb.get_term(spec_view_tid) {
        Term::Fn {
            functor,
            named_args,
            ..
        } if is_sort_view_functor(kb, *functor) => named_args,
        _ => &[],
    }
}

/// The NAMED bindings of a spec view on any carrier — [`spec_view_bindings`] for a term,
/// and the view's named children for a view that holds a value; none for a bare spec or a
/// bare application. The bindings half of [`unwrap_spec_view_value`].
pub(super) fn spec_view_bindings_value(
    kb: &KnowledgeBase,
    spec: &Value,
) -> SmallVec<[(Symbol, Value); 2]> {
    if let Value::Term { id, .. } = spec {
        return spec_view_bindings(kb, *id);
    }
    let is_view = matches!(
        spec.head(kb),
        ViewHead::Functor { functor: f, .. } if is_sort_view_functor(kb, f)
    );
    if is_view {
        view_named_children(kb, spec)
    } else {
        SmallVec::new()
    }
}

/// The base and the named bindings of a spec, EACH BINDING ON THE CARRIER IT RIDES — the one
/// reading of a spec view, for a `RequiresEntry.spec` and a stored provision alike. The base
/// is [`crate::kb::load::provides_spec_base_sym_view`]'s; a ground `Value::Term` takes
/// [`unwrap_spec_view`]'s decode of the bindings, and a spec that holds a value
/// (`Value::Entity` / `Value::Node`, e.g. `Foo[E = {Modify[c]}]`, `Store[State = Buf[T =
/// Int64, N = 3]]`) is decoded via [`TermView`], a binding that rides an occurrence coming
/// back as that occurrence.
///
/// It used to answer `TermId`s, and a binding on another carrier had none: it was dropped
/// from the list, and a reader that needed it lowered the whole spec first. Every reader
/// takes the bindings through the view now.
pub(crate) fn unwrap_spec_view_value(
    kb: &KnowledgeBase,
    spec: &Value,
) -> Option<(Symbol, SmallVec<[(Symbol, Value); 2]>)> {
    if let Value::Term { id, .. } = spec {
        return unwrap_spec_view(kb, *id);
    }
    let base = crate::kb::load::provides_spec_base_sym_view(kb, spec)?;
    Some((base, spec_view_bindings_value(kb, spec)))
}

/// Look up `goal.bindings[short]` (the per-call value for the spec's
/// short parameter name). Compared by **resolved short name** rather
/// than symbol-identity: the candidate's binding_short and the goal's
/// stored key may have been interned through different paths (the
/// candidate-side loader vs. the goal-construction call below) — but
/// they always render to the same short name (e.g. "T").
pub(super) fn goal_binding_value<'g>(
    kb: &KnowledgeBase,
    goal: &'g SortGoal,
    short: Symbol,
) -> Option<&'g Value> {
    if let Some(v) = goal
        .bindings
        .iter()
        .find(|(k, _)| *k == short)
        .map(|(_, v)| v)
    {
        return Some(v);
    }
    let name = kb.local_name_of(short);
    goal.bindings
        .iter()
        .find(|(k, _)| kb.local_name_of(*k) == name)
        .map(|(_, v)| v)
}

/// Type-param short-name symbols declared on an impl sort. Used to
/// distinguish impl-param `Ref(EqList.A)` from concrete refs (e.g.,
/// `Ref(Int)`) when matching the candidate's head.
pub(super) fn impl_param_symbols(kb: &KnowledgeBase, impl_sort: Symbol) -> SmallVec<[Symbol; 2]> {
    let mut out: SmallVec<[Symbol; 2]> = SmallVec::new();
    let impl_qn = kb.qualified_name_of(impl_sort).to_string();
    for short in kb.type_params_of_sort(impl_sort) {
        let qn = format!("{impl_qn}.{short}");
        if let Some(s) = kb.try_resolve_symbol(&qn) {
            out.push(s);
        }
    }
    out
}

/// Where [`match_candidate_against_goal`] stands in the binding it started at.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum MatchAt {
    /// The binding itself, at the spec's carrier column ([`spec_carrier_param_or_sole`]),
    /// the one its operations receive on: arm (2a) reads it.
    Top,
    /// The binding itself, at another column of the spec: arm (2a) reads it as it reads the
    /// carrier's.
    Column,
    /// A part of the binding.
    Part,
    /// Inside an arrow's parameter, which that arrow matches back the other way as a
    /// whole: an arrow in here does not match its own parameters back again. Each one
    /// did, and the work doubled at each arrow nested in a parameter.
    InParameter,
}

impl MatchAt {
    /// Where a part of a value read here stands.
    fn part(self) -> MatchAt {
        match self {
            MatchAt::InParameter => MatchAt::InParameter,
            MatchAt::Top | MatchAt::Column | MatchAt::Part => MatchAt::Part,
        }
    }

    /// Where the binding of a spec's parameter `key` is matched from, given the spec's carrier
    /// column (`carrier`, [`spec_carrier_param_or_sole`], asked once per goal): [`MatchAt::Top`]
    /// at it, [`MatchAt::Column`] at every other one, and at every column of a spec with none
    /// (a self-representing one, whose parameters are its elements).
    pub(super) fn of_column(kb: &KnowledgeBase, carrier: Option<Symbol>, key: Symbol) -> MatchAt {
        let at_carrier = carrier.is_some_and(|c| {
            short_name_of(kb.local_name_of(c)) == short_name_of(kb.local_name_of(key))
        });
        if at_carrier {
            MatchAt::Top
        } else {
            MatchAt::Column
        }
    }
}

/// Match a candidate-side value (potentially containing impl-param
/// `Ref`s) against a per-call value. Captures impl-subst bindings on
/// the way; returns false on shape mismatch. Recursive on parametric
/// values so `List[T = A]` properly binds `A` to the per-call's `T`, and
/// on the parts of an arrow, paired as two arrows are related.
pub(super) fn match_candidate_against_goal(
    kb: &mut KnowledgeBase,
    impl_sort: Symbol,
    at: MatchAt,
    // The provision's side and the goal's, each on the carrier it rides: a call asks a spec
    // at types, and one that holds a value is an occurrence. Every arm below reads both
    // through the view.
    candidate_value: &Value,
    per_call_value: &Value,
    impl_params: &[Symbol],
    impl_subst: &mut SmallVec<[(Symbol, Value); 2]>,
    notes: &mut MatchNotes,
    // WI-827: the call-site σ (`None` on the σ-less dispatch/diagnostic path).
    sigma: Option<&SigmaCtx>,
) -> bool {
    // (1) Candidate side is an impl-param ref → bind it (or check consistency
    // with an earlier binding). Both σ modes live in [`match_impl_param`] so
    // they cannot drift (mirrors [`binding_pair_covers`]).
    if let Some(p) = impl_param_ref(kb, candidate_value, impl_params) {
        return match_impl_param(kb, sigma, p, per_call_value, impl_subst);
    }
    // (1.2) WI-20261005-SGXYH — A SLOT NOTHING AT THE CALL FIXES IS MET ONLY BY A PARAMETER
    // (§5.2): a provision that holds at every value of it answers, and one at an instance —
    // `N = Bool`, `N = Option[T = Int64]`, an arrow — does not. Arm (3)'s subtype relation read
    // the placeholder as compatible with anything, and the provision then chose the slot for
    // the call: one at `N = Bool` answered `buf(v: 1)`, two tied, and beside a provision
    // generic in `N` the instance won (MEASURED: 41 over 60). Arm (2) took the placeholder
    // apart as an application of the `TypeVar` extractor, so a provision at a structured
    // instance was never named, and two of them loaded and died at run time
    // (`AmbiguousSpecOpDispatch`). A candidate that is a type parameter of another scope
    // answers anywhere, as arm (3) says. A provision's head asked for its specificity is no
    // call, and is read as before ([`GoalReading::ProvisionHead`]).
    if is_unfixed_element(kb, per_call_value) && !is_type_param_view(kb, candidate_value) {
        match notes.reading {
            GoalReading::CallSite => return false,
            GoalReading::AtAnyInstance => return true,
            GoalReading::ProvisionHead => {}
        }
    }
    // One reading of the candidate's head serves the two arms that turn on it.
    let candidate_head = type_head(kb, candidate_value);
    // (1.4) 077 S3b step 6b — EVERY ARROW IS A `Function` (kernel-language §4.4): at a
    // provision written at `Function`, bare or applied, the goal's arrow is that application,
    // its parameter at `A`, its result at `B`, its row at `E` ([`arrow_as_function`]). Matched as
    // the arrow, no provision of `Function` answered it: `TypeValue[T = (Int64) -> Int64]` was
    // refused where `TypeValue[T = Function[A = Int64, B = Int64]]` loaded (MEASURED), `Function`'s
    // derived row being written at the bare `Function`, which arm (3) reads by its sort.
    if matches!(type_head(kb, per_call_value), TypeHead::Arrow) {
        let names_function = match candidate_head {
            TypeHead::SortRef(s) | TypeHead::Parameterized { base: s } => kb
                .try_resolve_symbol(FUNCTION_SPEC_QNAME)
                .is_some_and(|f| same_sort_canonical(kb, f, s)),
            _ => false,
        };
        if names_function {
            if let Some(as_function) = arrow_as_function(kb, per_call_value) {
                return match_candidate_against_goal(
                    kb,
                    impl_sort,
                    at,
                    candidate_value,
                    &as_function,
                    impl_params,
                    impl_subst,
                    notes,
                    sigma,
                );
            }
        }
    }
    // (1.5) Candidate side is an ARROW — matched part by part, the parts paired as two
    // arrows are related ([`arrow_part_pairs`]): the parameters of a list by position,
    // the names lining up or one list written without names. A goal that is no arrow —
    // a type parameter included, which matching does not bind (WI-824, below) — an arrow
    // of another parameter count, and one whose list does not align have no pairs.
    //
    // An arrow is an application of the `Arrow` extractor, and read as one by arm (2) its
    // parameter list was a named tuple whose `fields` were matched as data, each field's
    // NAME a leaf: a provider at `(Int64, Int64) -> Int64` did not answer a call at `(p:
    // Int64, q: Int64) -> Int64`, nor the pair swapped (MEASURED: the call refused "no
    // provision of `Apply` answers at `(p: Int64, q: Int64) -> Int64`", a `requires` at
    // the one beside a provider at the other "no impl provides", and a selected witness
    // "provides no instance at these bindings").
    //
    // THE TWO ROWS ARE ONE ROW (kernel-language §5.2), matched as a row
    // ([`match_candidate_rows`]): taken for a leaf, every row matched every other by its head,
    // and a provider at `(Int64) -> Int64` answered a call at `(Int64) -> Int64 @
    // {ConsoleOutput}` — its member, declared over a pure function, ran one that printed
    // (MEASURED).
    //
    // A PARAMETER IS MET AS ITSELF, a result through the subtype relation: two arrows are
    // one binding where their parameter lists relate as two lists do and the call's result
    // is the provision's or below it. Matched one way only, a parameter took the goal's as
    // a subtype of the provision's — a provision at `(Animal) -> Int64`, whose member hands
    // the callback an `animal`, answered a callback that reads a `Dog`'s field (MEASURED:
    // the run died "entity has no field"), and once the bottom type no longer stopped it, a
    // callback taking `Nothing`. So each parameter part is matched back the other way at
    // the bindings the match made (the result part is the last), as a whole: an arrow
    // inside it is matched back with it ([`MatchAt::InParameter`]).
    if matches!(candidate_head, TypeHead::Arrow) {
        let Some(pairs) = arrow_part_pairs(kb, candidate_value, per_call_value) else {
            // The bottom type is below every arrow, and fixes none of its parts.
            if matches!(type_head(kb, per_call_value), TypeHead::Nothing) {
                note_open_at_bottom(kb, candidate_value, impl_params, notes);
                return true;
            }
            return false;
        };
        let param_count = pairs.parts.len().saturating_sub(1);
        let parts_match = pairs.parts.iter().enumerate().all(|(i, (c_part, p_part))| {
            let part_at = if i < param_count { MatchAt::InParameter } else { at.part() };
            match_candidate_against_goal(
                kb,
                impl_sort,
                part_at,
                c_part,
                p_part,
                impl_params,
                impl_subst,
                notes,
                sigma,
            )
        });
        // Matched back with the roles swapped: the goal's parameter as the head, the
        // provision's at the bindings made as the goal — so a part is compared as deep as
        // the match itself reads it (`List[T = Dog]` against `List[T = Animal]`).
        let params = &pairs.parts[..param_count];
        let params_as_themselves = parts_match
            && (at == MatchAt::InParameter
                || params.iter().all(|(c_part, p_part)| {
                    let at_bindings = sigma_subst_type(kb, c_part, impl_subst);
                    match_candidate_against_goal(
                        kb,
                        impl_sort,
                        MatchAt::InParameter,
                        p_part,
                        &at_bindings,
                        &[],
                        &mut SmallVec::new(),
                        &mut MatchNotes::default(),
                        sigma,
                    )
                }));
        let (c_row, p_row) = &pairs.rows;
        return params_as_themselves
            && match_candidate_rows(
                kb,
                impl_sort,
                c_row,
                p_row,
                impl_params,
                impl_subst,
                notes,
                sigma,
            );
    }
    // (2) Candidate side is a parametric Fn — recurse into its bindings.
    //
    // A VALUE standing in a type position — the `3` of `provides Store[State = Buf[T =
    // Int64, N = 3]]` — is NOT one: it is a LEAF, left to arm (3), which relates it by
    // value (`dispatch_values_match`). WI-20260924-F3FYJ: `denoted(value: 3)` is an
    // application of the `Denoted` extractor, so it fell in here as a STRUCTURED head, and
    // WI-824's rule below (a bare element does not match a structured head) refused it
    // against the call's open `N` — every provision at a value-in-type binding was
    // invisible to load-time arbitration. MEASURED: two carriers at `N = 3` / `N = 4`
    // loaded clean and died "ambiguous dispatch" at run time, where the typed twin (`N =
    // Int64` / `String`) is a load error; a `[Store = C2]` bracket was dropped; beside a
    // typed provider the call silently took the typed one. `value` is a field of the
    // extractor, not a spec parameter — the reason `parametric_view_parts` keeps
    // `effects_rows` out of this arm too.
    let candidate_parts = if matches!(candidate_head, TypeHead::Denoted) {
        None
    } else {
        parametric_view_parts(kb, candidate_value)
    };
    if let Some((c_base, c_bindings)) = candidate_parts {
        // A PARAMETRIC VARIANT ON THE GOAL'S SIDE IS ITS SORT AT THE SAME ARGUMENTS
        // ([`variant_at_its_sort`]): a carrier typed `Wrap.wrap[V = Int64]` is a
        // `Wrap[V = Int64]`, and it is `Wrap`'s provision — its own, or one reached through
        // a spec `Wrap` provides — that answers for it. Compared as the constructor, its
        // base differed from every provision's and `Desc.describe(x)` over such an `x` was
        // refused, "`Wrap.wrap` provides no `Desc`" (MEASURED). A bare variant reaches arm
        // (3), which asks the subtype relation and always took it.
        //
        // NOT WHERE THE PROVISION IS WRITTEN AT THAT VARIANT ITSELF (`provides Desc[T =
        // Wrap.wrap[V = Int64]]`): the two sides then have one base, and are matched as
        // they stand.
        let per_call_at_sort = match extract_type(kb, per_call_value) {
            TypeExtractor::Parameterized { base, bindings }
                if !same_sort_canonical(kb, base, c_base) =>
            {
                variant_at_its_sort(kb, base, &bindings)
            }
            _ => None,
        };
        let per_call_value = per_call_at_sort.as_ref().unwrap_or(per_call_value);
        // THE BOTTOM TYPE IS BELOW EVERY APPLICATION, and fixes none of its arguments:
        // `Nothing` meets `List[T = E]` as it meets a bare `Leaf` through arm (3), with `E`
        // left open — so two spellings of one provision (`Stamp[T = Box]`, `Stamp[T =
        // Box[V = V]]`) answer it alike. Before (2a), which would view it at the head's sort
        // and bind `E` to whatever that view leaves.
        if matches!(type_head(kb, per_call_value), TypeHead::Nothing) {
            note_open_at_bottom(kb, candidate_value, impl_params, notes);
            return true;
        }
        // A SORT WRITTEN WITH SLOTS LEFT OUT IS THAT SORT AT AN OPEN SLOT IN EACH (§8.1; see
        // [`unwritten_slots_opened_at`]), so `Bag` is matched as `Bag[T = ?]` is.
        if let Some(opened) = (notes.reading != GoalReading::ProvisionHead)
            .then(|| unwritten_slots_opened_at(kb, per_call_value, c_base))
            .flatten()
        {
            return match_candidate_against_goal(
                kb,
                impl_sort,
                at,
                candidate_value,
                &opened,
                impl_params,
                impl_subst,
                notes,
                sigma,
            );
        }
        // (2a) WI-20261001-80ZV8 — THE GOAL'S VALUE IS A CARRIER OF THE CANDIDATE'S SORT.
        // `sort Strm … provides Iter[C = Strm[T = T, E = E], …]` — the form `C = Self`
        // lowers to — against the goal `Iter[C = One[T = Int64], …]`, where `One provides
        // Strm[T, {}]`: a `One[T = Int64]` IS a `Strm[T = Int64, E = {}]`, and that is the
        // value this candidate is matched against. See [`carrier_viewed_at`].
        //
        // IT IS WHAT THE BARE SPELLING HAS ALWAYS MEANT. `C = Strm` reaches arm (3), whose
        // `dispatch_values_match` asks the SUBTYPE relation and so accepts every carrier of
        // `Strm`; an APPLICATION came here and was held to the same base, so the written
        // form of one provision answered for a literal `Strm[…]` alone and every carrier
        // lost the spec (MEASURED on a miniature and on the stdlib's `Stream provides
        // Iterable[C = …]`: eleven load errors from one line, six `no impl matches` and
        // five `provides …, which requires …, but … does not provide …`, the hand-written
        // form and `Self` alike). The written form says MORE than the bare one — its
        // bindings carry the provider's parameters — so here they are matched rather than
        // ignored: `T` and `E` are bound from the carrier's own provision.
        //
        // STILL MATCHING, NOT UNIFICATION (WI-824, below): the goal's value is rewritten
        // by a fact about its own sort and then matched as it stands. A bare type
        // parameter has no provision to be read through and is refused exactly as before.
        // TOP LEVEL ONLY: this is the provision's carrier slot, not a type nested in one.
        //
        // GATED ON THE CANDIDATE'S SORT HAVING A PROVIDER AT ALL, which is an index read
        // and is false for nearly every candidate head (`List[A]`, `Pair[A, B]` — data
        // sorts nothing provides), so the provision walk below runs only where it can
        // answer.
        //
        // AND ONLY WHERE A PROVIDER'S VALUE IS ONE OF THE CANDIDATE'S SORT: a `List` is a
        // `Stream` (`List provides Stream[T = T, E = {}]`), and a sort its provision puts at
        // one of the spec's own parameters — `Shape provides SortDomain[T = Shape]`, a `B`
        // providing `Tagger[C = B]` — is no value of the spec but that parameter's
        // ([`provider_conforms_to`] reads the first half off the spec, [`stands_at_a_column`]
        // the second off the provision as written: a `List[T = List[T = Int64]]` is a
        // `Stream` whose `T` is a list, `List provides Stream[T = T]` naming no `List`). A spec
        // receiving on itself is not asked the second: its provider's value is one of its own
        // values even where the provision puts the provider at its element too (`Tree provides
        // Coll[T = Tree]`, a collection of trees; found by /code-review, MEASURED). Viewed as one, `Shape` met `SortDomain`'s own derived
        // `TypeValue[T = SortDomain[T = T]] :- TypeValue[T = T]` at `T = Shape`, and
        // `TypeValue[T = Shape]` asked itself — "construction is cyclic" (MEASURED,
        // WI-20261215-AEZR4, once the derived rows were written at their own parameters).
        if matches!(at, MatchAt::Top | MatchAt::Column)
            && spec_has_any_providers(kb, c_base)
            && provider_conforms_to(kb, c_base)
        {
            if let Some(viewed) = carrier_viewed_at(kb, per_call_value, c_base).filter(|_| {
                spec_is_self_representing(kb, c_base)
                    || !stands_at_a_column(kb, per_call_value, c_base)
            }) {
                // The view is keyed by `c_base`'s own parameters, as the candidate's
                // bindings are: one sort on both sides, so the key rule is the same-base
                // arm's ([`BindingKeyMatch::for_bases`] is its owner).
                let key_match = BindingKeyMatch::for_bases(kb, c_base, c_base);
                for (k, c_val) in &c_bindings {
                    let Some(p_val) = binding_for_param(kb, &viewed, *k, key_match).cloned() else {
                        return false;
                    };
                    if !match_candidate_against_goal(
                        kb,
                        impl_sort,
                        at.part(),
                        c_val,
                        &p_val,
                        impl_params,
                        impl_subst,
                        notes,
                        sigma,
                    ) {
                        return false;
                    }
                }
                return true;
            }
        }
        // Per-call side must also be parametric with the same base.
        let (p_base, p_bindings) = match parametric_view_parts(kb, per_call_value) {
            Some(parts) => parts,
            None => {
                // WI-824: a BARE TYPE-PARAM element does NOT match a STRUCTURED
                // candidate head. Matching a var
                // against a structure is unification; dispatch is MATCHING, and
                // the goal side is what the call already fixed. `FT` is not
                // provably `Wrap[A = E]` for any `E` — accepting PINNED the
                // call to an impl the caller never chose, and since the result
                // was `Unique`, WI-325's abstract-call protection (which guards
                // `NoCandidates` / `NoMatch`) never saw it: the program died at
                // eval reading a field the value lacks, or computed a WRONG
                // VALUE silently. The rule, the conditional twin that never
                // mis-pinned, and the row this changes are in
                // `docs/design/spec-instance-dispatch.md` §"Step 3 is MATCHING,
                // not unification"; the witnesses are
                // `wi824_abstract_mispin_test.rs`.
                //
                // ONE rule for the whole branch, deliberately — not "refuse a
                // rigid skolem, keep the leniency for an element nothing pins".
                // The narrower form was written first and is MEASURED IDENTICAL
                // (of 17 678 σ-present firings here, every one classifies
                // rigid), so the two differ only in what they claim. The
                // narrow claim does not hold up: WI-507's unpinned-sibling
                // case, which the leniency exists for, meets an impl-param REF
                // and so is decided by arm (1) — not by this branch, whose
                // candidate side is a parameterized application; and an element
                // nothing determines is exactly what WI-828 calls genuinely
                // unconstrained and refuses to guess at.
                //
                // The neighbours this agrees with, neither a duplicate of it:
                //  - step (3) refuses a rigid against a CONCRETE candidate
                //    (`dispatch_values_match`) — the same rule one candidate
                //    shape over, emergent there rather than stated.
                //  - [`match_impl_param`] refuses a rigid meeting a DISAGREEING
                //    stored value (WI-827), i.e. slot RECONCILIATION. A rigid
                //    still RECORDS into an empty slot there — arm (1)'s
                //    candidate side is a VARIABLE, which a skolem does match.
                //
                // THE σ-LESS PATH NOW KEEPS THE RULE TOO (WI-20260925-4ZZKZ). It
                // kept the unification leniency "verbatim (WI-827's discipline)",
                // and what that bought was a GUESS: an open element admitted against
                // whichever provider happens to write a STRUCTURED head. The stdlib
                // has one such `Eq` head — `SortedSet`'s `Eq[T = SortedSet[T, O]]` —
                // so every σ-less `Eq[T = X.T]` / `Eq[T = ?]` "chose" `SortedSet`,
                // built its dictionary and recorded its spec half absent (MEASURED:
                // ~500 of the 720 load-time `Unavailable` slots across the suite,
                // from the req-insertion DIAGNOSTIC dict and route 4's provision leg,
                // which WI-20261005-2KV4Y has since deleted).
                // No answer is the honest one for a goal the call never pinned.
                return false;
            }
        };
        // WI-768: this arm requires ONE base, and that is exactly the question
        // [`BindingKeyMatch::for_bases`] answers — so derive the guard and the key-match
        // mode from a single canonical comparison. `Label` here means "same sort", which
        // arm (2) demands; `Identity` means the bases are different sorts, which it
        // rejects. Reading the mode rather than hardcoding `Label` keeps the gate in the
        // one place that owns it (a caller must not pick a mode by hand).
        //
        // This also WIDENS the old raw `c_base != p_base`: the same sort interned under
        // two copies is one base, as the arm that stood below then already read it
        // (`canonical_sort_sym`), so raw `!=` had the two arms disagreeing about sort
        // identity inside one function. MEASURED INERT on the corpus — of 265 arm-(2)
        // calls, 235 differ in base and EVERY one is `same_sort_canonical == false`
        // (`MutableStack` vs `List`, …), i.e. genuinely different sorts. Nothing in the
        // corpus discriminates the widening; it ships on consistency with the
        // sort-identity rule (WI-672), NOT on a failing case, and no test covers it.
        let key_match = BindingKeyMatch::for_bases(kb, c_base, p_base);
        if key_match != BindingKeyMatch::Label {
            return false;
        }
        // WI-768: one base ⟹ compare binding KEYS by the shared rule. The two producers
        // spell one slot differently — a WRITTEN `provides Spec[T = Relation[T = .., E =
        // ..]]` keys `T`/`E` BARE (loader `reintern(p.last())`), a relation VALUE from a
        // rule citation keys them CANONICALLY (`anthill.prelude.Relation.T`) — and raw
        // identity missed that pair and DROPPED the provider, so dispatch disagreed with
        // the typer that WI-764 had already taught to accept it.
        // Each candidate binding must find a matching per-call binding.
        for (k, c_val) in &c_bindings {
            let p_val = match binding_for_param(kb, &p_bindings, *k, key_match) {
                Some(v) => v.clone(),
                // WI-20261001-80ZV8 — THE GOAL'S CARRIER LEAVES ONE OF ITS NAMED SLOTS
                // UNWRITTEN, and the candidate is that sort's own provision forwarding the
                // slot (`O = O`, which is what `Self` lowers to). The type parameters have
                // fixed WHICH carrier this is; a named slot says which DICTIONARY fills it,
                // and that is [`carried_slot`]'s question, asked once the provider is
                // chosen. So nothing is recorded for it here and the match goes on.
                //
                // Refusing made the two spellings of one provision disagree. `provides
                // Rel[T = Keyed]` reached an arm (since removed, WI-20261215-AEZR4) that
                // aligned what the goal writes and left the slot to that classifier — "its
                // provider `Keyed` cannot answer it here", with the slot named. `provides
                // Rel[T = Self]` came here and
                // lost the provider at the head, so the refusal read "nothing provides
                // `Rel[T = Keyed[…]]`" about a sort that does (MEASURED:
                // `wi_4zzkz_spec_half_refusal_test`, the one row the fixture migration
                // changed the verdict text of).
                //
                // ONLY THAT SHAPE. A head that writes a WITNESS at the slot (`O =
                // ByLength`) is more specific than a goal that leaves it out and stays
                // unmatched, as does a provider for some OTHER sort's carrier forwarding
                // the slot to a parameter of its own: left unbound there, that parameter
                // would be searched, and the instance found is one `O`'s, not every `O`'s.
                //
                // ARM (2a) KEEPS ITS REFUSAL for the same missing slot, and no loading
                // program tells the two spellings apart there: a carrier OF this sort
                // whose own provision leaves the slot out is refused under the bare
                // spelling as well, at the abstract parameter arm (3) leaves it with
                // (MEASURED — "`WeakOrd[T = Keyed.T]` beneath it does not hold").
                None if forwards_own_named_slot(kb, impl_sort, c_base, *k, c_val, impl_params) => {
                    continue
                }
                None => return false,
            };
            if !match_candidate_against_goal(
                kb,
                impl_sort,
                at.part(), // a nested sub-binding
                c_val,
                &p_val,
                impl_params,
                impl_subst,
                notes,
                sigma,
            ) {
                return false;
            }
        }
        return true;
    }
    // (2.5) is gone (WI-20261215-AEZR4). It aligned a BARE reference to the provider's own sort
    // at the spec's carrier column with the goal's slots — `provides PartialEq[T = Set]` matched
    // against `Set[T = Int64]` bound the provider's `T` to `Int64` — reading the bare name as the
    // carrier at its own parameters. A bare name is any instance (proposal 070 §1.3; a provision
    // holds at every choice of its provider's type-vars, kernel-language §8.7), so `Wrap[T]
    // provides Storage[C = Wrap, Val = T]` answered a `Wrap[T = Int64]` only at `Val = Int64`, and
    // `Storage.get(wrap(v: 1), "s")` was refused (MEASURED). The rows that read it — the derived
    // `PartialEq`/`Eq`/`Hash`/`NonEq`, whose conditions name the provider's type-vars — are
    // written at the carrier's own parameters now (`eq_derive::carrier_at_own_params`), which arm
    // (2) and (2a) match as they match a written `Self`. A bare head reaches step (3) below, any
    // instance of its sort.
    // (3) Concrete sort ref/identifier — use the existing shallow check.
    if dispatch_values_match(kb, per_call_value, candidate_value) {
        // THE BOTTOM TYPE MEETS A BARE HEAD OF THE PROVIDER'S OWN SORT as it meets the
        // application (arm 2): `Nothing` fixes none of the provider's parameters — so `Desc[T
        // = Box]` and `Desc[T = Box[V = V]]` are alike no candidate where a condition asks
        // about `V`.
        if matches!(type_head(kb, per_call_value), TypeHead::Nothing)
            && extract_sort_ref_sym(kb, candidate_value)
                .is_some_and(|s| same_sort_canonical(kb, s, impl_sort))
        {
            for p in impl_params {
                if !notes.open_at_bottom.contains(p) {
                    notes.open_at_bottom.push(*p);
                }
            }
        }
        return true;
    }
    false
}

/// Is `ty` an element of a goal nothing at the call fixes ([`GoalReading`]): the anonymous
/// placeholder a parameter no argument names is given (`buf(v: 1)`'s `N`), or a flexible
/// variable — the one a bare sort is opened at, or one inference has not bound?
///
/// NOT the empty literal's element ([`EMPTY_LITERAL_ELEMENT`]): it stands for a type no
/// value has, below every instance, and `Store.peek([])` beside a provision at `List[T =
/// Int64]` answers as `let xs = []` does (MEASURED: read as unfixed it was refused, naming
/// `T` of `List`, where the named spelling ran). Nor a named placeholder (`TypeVar[name =
/// T]`, a sort's own parameter as a field reads it), nor a skolem: an opened existential is
/// fixed, by the callee, and no type written at the call could say it.
fn is_unfixed_element(kb: &KnowledgeBase, ty: &Value) -> bool {
    match type_head(kb, ty) {
        TypeHead::TypeVar(name) => anonymous_var_name(kb, name),
        TypeHead::FlexVar(_) => true,
        _ => false,
    }
}

/// `value`, a reference to or an application of `base` itself that leaves some of its
/// parameters out, at a fresh variable in each it leaves out; `None` for any other value.
///
/// WI-20261005-SGXYH — THE BARE SPELLING IS THE OPEN-SLOT SPELLING (§8.1), read in the
/// matcher so that every reader of a goal reads it: a requirement's construction, the
/// named-slot inference, a selection's check, a spec operation's dispatch. A result nothing
/// has named is typed at the bare sort (`size(MutableStack.new())` owes `Iterable[C =
/// MutableStack, …]`), and a provision binds the applied form (`Iterable[C = MutableStack[T],
/// …]`), which the bare one did not match. WI-20261005-2KV4Y read it in the dictionary
/// construction alone, and asked it only where the goal as written found nothing — so
/// beside `Gen provides Store[State = X]`, which matches `Bag` as written, `User.go1(Bag.
/// empty())` ran Gen (55) where `User[S = Bag[T = ?]].go1(…)` reached `PBag provides
/// Store[State = Bag[T = E]]` (7), a selection of `PBag` was refused beside `Gen`, and a
/// direct `Store.peek(Bag.empty())` ran Gen too (MEASURED). Each element is opened where it
/// stands, so a bare sort is opened in whichever element of the goal it is written
/// (`…a_bare_sort_is_opened_in_whichever_element_it_stands`).
fn unwritten_slots_opened_at(kb: &mut KnowledgeBase, value: &Value, base: Symbol) -> Option<Value> {
    let head = match type_head(kb, value) {
        TypeHead::SortRef(sort) | TypeHead::Parameterized { base: sort } => sort,
        _ => return None,
    };
    if !same_sort_canonical(kb, head, base) || !applies_a_sort_with_its_variables(kb, value) {
        return None;
    }
    expand_sort_application(kb, value)
}

/// Is `ty` a reference to, or an application of, a sort that declares parameters and has a
/// variable for each?
///
/// [`expand_sort_application`] rebuilds the application from those variables, and its
/// reader ASSERTS on a declared parameter that has none ([`published_param_var`], WI-954).
/// One shape has none: the dotted `sort Inner.T = ?` of a secondary entry, which the loader
/// has already refused and the typer still walks. Expanded on the way to a refusal, such a
/// sort turned the load's two errors into a panic (MEASURED: `wi1000`'s dotted fixture with
/// its provision taken away; `wi_2kv4y_unfixed_carrier_test
/// …a_sort_the_loader_has_refused_is_not_opened`). It is not a sort this reading can state,
/// and the goal as written is what is reported for it.
fn applies_a_sort_with_its_variables(kb: &KnowledgeBase, ty: &Value) -> bool {
    let head = extract_sort_ref_sym(kb, ty).or_else(|| match extract_type(kb, ty) {
        TypeExtractor::Parameterized { base, .. } => Some(base),
        _ => None,
    });
    head.is_some_and(|sort| {
        let declared = kb.type_param_syms_of(sort);
        !declared.is_empty()
            && declared
                .iter()
                .all(|&param| kb.canonical_type_param_var(param).is_some())
    })
}

/// What matching a provision's head against a goal noted beside its verdict.
#[derive(Clone, Debug, Default)]
pub(super) struct MatchNotes {
    /// The provider's parameters the bottom type left open where it met a structured head:
    /// `Nothing` is a subtype of every `List[T = E]` and fixes no `E`. A provision whose
    /// conditions name one is no candidate ([`provider_conditions_name`]): which of its
    /// instances would answer is a guess.
    pub(super) open_at_bottom: SmallVec<[Symbol; 2]>,
    /// What the goal side is, which decides how an element nothing fixes is met and whether
    /// a sort written with slots left out is opened ([`GoalReading`]).
    pub(super) reading: GoalReading,
}

/// What [`match_candidate_against_goal`]'s goal side is, and so how it meets an element
/// nothing at the call fixes ([`is_unfixed_element`]): the placeholder a parameter no
/// argument names is given (`buf(v: 1)`'s `N`), or a slot a sort written with parameters left
/// out leaves open (`Bag.empty()`'s `T`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum GoalReading {
    /// A call's goal: only a provision's own parameter meets such an element, so a provision
    /// that holds at every value of the slot answers and one at an instance of it does not
    /// (§5.2).
    #[default]
    CallSite,
    /// A call's goal, any type meeting such an element. Asked only to name the provisions at
    /// an instance that the call would need the slot written for ([`UnfixedAtInstances`]).
    AtAnyInstance,
    /// Another provision's head, asked whether a row answers there ([`head_answers_at`]): it
    /// is compared as written. Opened, a bare head (`Desc[T = Box]`) and an applied one
    /// (`Desc[T = Box[V = W]]`) answered each other and tied, where the applied one is the
    /// more specific (MEASURED: `Store.peek(b)` at a `Box[V = Int64]` refused as ambiguous
    /// where it answered through the applied head).
    ProvisionHead,
}

/// Record in `notes` the provider's parameters the structured head `candidate_value` holds,
/// met by the bottom type, which fixes none of them.
fn note_open_at_bottom(
    kb: &KnowledgeBase,
    candidate_value: &Value,
    impl_params: &[Symbol],
    notes: &mut MatchNotes,
) {
    for p in impl_params {
        if value_names_param(kb, candidate_value, *p) && !notes.open_at_bottom.contains(p) {
            notes.open_at_bottom.push(*p);
        }
    }
}

/// Does `v` name the type parameter `param` anywhere: by its name, or by its variable, as a
/// parameter is written in one clause and in another (`node_occurrence::type_in_clause_canon`).
/// [`view_contains_type_param`]'s walk, asked of one parameter.
pub(super) fn value_names_param(kb: &KnowledgeBase, v: &Value, param: Symbol) -> bool {
    let var = kb.canonical_type_param_var(param).and_then(|t| match kb.get_term(t) {
        Term::Var(Var::Global(var)) => Some(*var),
        _ => None,
    });
    view_names_param(kb, v, kb.canonical_sym(param), var)
}

fn view_names_param<V: TermView>(kb: &KnowledgeBase, v: &V, param: Symbol, var: Option<VarId>) -> bool {
    match v.head(kb) {
        ViewHead::Var(Var::Global(x)) => Some(x) == var,
        ViewHead::Ident(s) => kb.canonical_sym(s) == param,
        ViewHead::Functor {
            functor, pos_arity, ..
        } => {
            kb.canonical_sym(functor) == param
                || view_any_child(kb, v, pos_arity, |a| view_names_param(kb, a, param, var))
        }
        _ => false,
    }
}

/// A provision's arrow row matched against the call's: one row, as the parameters and the
/// result are one type (kernel-language §5.2). Each label the provision writes meets one of
/// the call's ([`match_candidate_against_goal`], which binds a provider's parameter written
/// in it — `Error[T = A]`); then a CLOSED provision row has nothing left over on the call's
/// side, and a provision row open at the provider's own row parameter (`@ {R}`) binds that
/// parameter to what is left over ([`match_impl_param`], held to one row with a binding
/// made elsewhere in the provision). The parameter is its variable here, a row's tail being
/// one (`node_occurrence::type_in_clause_canon`).
///
/// MATCHING, NOT UNIFICATION, as the rest of the lookup: a call row open at a variable is
/// answered only by a provision open at a parameter, never by a closed one, which would
/// guess what the variable is. A tail that is no parameter of the provider (`?`) takes the
/// rest and binds nothing. A provision row with two tails cannot say which takes what, and
/// answers no call. Labels are paired in order, the first of the call's each meets.
#[allow(clippy::too_many_arguments)]
fn match_candidate_rows(
    kb: &mut KnowledgeBase,
    impl_sort: Symbol,
    candidate_row: &Value,
    per_call_row: &Value,
    impl_params: &[Symbol],
    impl_subst: &mut SmallVec<[(Symbol, Value); 2]>,
    notes: &mut MatchNotes,
    sigma: Option<&SigmaCtx>,
) -> bool {
    // Both rows as written, as the leaf arm reads a pair under a fresh substitution.
    let none = Substitution::new();
    let (Some((c_present, c_tails, c_absent)), Some((p_present, p_tails, p_absent))) = (
        decompose_effect_row_raw(kb, &none, candidate_row),
        decompose_effect_row_raw(kb, &none, per_call_row),
    ) else {
        return false;
    };
    let binder = match c_tails.as_slice() {
        [] => None,
        [tail] => Some(row_tail_param(kb, *tail, impl_params)),
        _ => return false,
    };
    let meet = |kb: &mut KnowledgeBase,
                    c_labels: &[Value],
                    p_labels: &[Value],
                    impl_subst: &mut SmallVec<[(Symbol, Value); 2]>,
                    notes: &mut MatchNotes|
     -> Option<Vec<Value>> {
        let mut left: Vec<Option<&Value>> = p_labels.iter().map(Some).collect();
        for c_label in c_labels {
            let met = left.iter().position(|p| {
                p.is_some_and(|p_label| {
                    let (saved_subst, saved_notes) = (impl_subst.clone(), notes.clone());
                    let met = match_candidate_against_goal(
                        kb,
                        impl_sort,
                        MatchAt::Part,
                        c_label,
                        p_label,
                        impl_params,
                        impl_subst,
                        notes,
                        sigma,
                    );
                    if !met {
                        (*impl_subst, *notes) = (saved_subst, saved_notes);
                    }
                    met
                })
            })?;
            left[met] = None;
        }
        Some(left.into_iter().flatten().cloned().collect())
    };
    let Some(rest_present) = meet(kb, &c_present, &p_present, impl_subst, notes) else {
        return false;
    };
    let Some(rest_absent) = meet(kb, &c_absent, &p_absent, impl_subst, notes) else {
        return false;
    };
    match binder {
        None => {
            rest_present.is_empty() && rest_absent.is_empty() && p_tails.is_empty()
        }
        Some(None) => true,
        Some(Some(param)) => {
            let rest = if c_present.is_empty() && c_absent.is_empty() {
                per_call_row.clone()
            } else {
                row_type_from_parts(kb, &rest_present, &rest_absent, &p_tails)
            };
            match_impl_param(kb, sigma, param, &rest, impl_subst)
        }
    }
}

/// The provider's parameter a provision row's tail is, if it is one: the row parameter's
/// variable (a row's tail is one, `node_occurrence::type_in_clause_canon`) whose parameter
/// is one of `impl_params`. `None` for any other tail.
fn row_tail_param(kb: &KnowledgeBase, tail: TermId, impl_params: &[Symbol]) -> Option<Symbol> {
    let Term::Var(Var::Global(vid)) = kb.get_term(tail) else {
        return None;
    };
    kb.type_param_of_canonical_var(*vid)
        .filter(|p| impl_params.contains(p))
}

/// WI-20261001-80ZV8 — the binding `key = value` of a provision head's `base[…]` is the
/// provider's own named slot forwarded under its own name: `O = O` in `sort Keyed {
/// requires O: WeakOrd[T]; provides Rel[T = Keyed[T = T, O = O]] }`. See arm (2) of
/// [`match_candidate_against_goal`], its one caller.
fn forwards_own_named_slot(
    kb: &KnowledgeBase,
    impl_sort: Symbol,
    base: Symbol,
    key: Symbol,
    value: &Value,
    impl_params: &[Symbol],
) -> bool {
    if !same_sort_canonical(kb, base, impl_sort) {
        return false;
    }
    let Some(param) = impl_param_ref(kb, value, impl_params) else {
        return false;
    };
    let forwarded = short_name_of(kb.local_name_of(param));
    kb.named_requirement_slots(impl_sort).iter().any(|slot| {
        let binder = kb.local_name_of(slot.binder);
        binder == forwarded && binder == short_name_of(kb.local_name_of(key))
    })
}

/// WI-20261215-AEZR4 — does the provision of `base` by `value`'s sort, as written (direct, or
/// composed through the sorts it provides), put that sort itself at one of `base`'s parameters —
/// `Shape provides SortDomain[T = Shape]`? Such a provider is that parameter's value, not the
/// spec's. Asked of the provision and not of the view at `value`: `List provides Stream[T = T]`
/// names no `List`, and a `List[T = List[T = Int64]]`, viewed, has a `List` at `T` all the same
/// (found by /code-review: read off the view, `Iterable.find` over a list of lists was refused).
fn stands_at_a_column(kb: &KnowledgeBase, value: &Value, base: Symbol) -> bool {
    let Some(sort) = sort_functor_of_view(kb, value) else {
        return false;
    };
    let mut visited: SmallVec<[Symbol; 8]> = SmallVec::new();
    transitive_provider_spec_view_bindings(kb, sort, base, &mut visited)
        .is_some_and(|view| view.iter().any(|(_, b)| composed_self_reference(kb, sort, b)))
}

/// WI-20261001-80ZV8 — `value` READ AT `base`, a sort its own sort provides: the
/// parameters of `base`, in the value's own terms ([`sort_args_viewed_at`]). `One[T =
/// Int64]` at `Strm` is `[T ↦ Int64, E ↦ {}]` through `One provides Strm[T, {}]`; through
/// more than one hop it is the composition [`provision_path_subst`] walks. `None` when the
/// value heads no sort (a type parameter, a variable, a structural type), when its sort IS
/// `base` — the same-base arm's case — or when that sort does not provide `base`.
///
/// A PARAMETERLESS carrier is a sort applied to nothing, and is read too:
/// [`parametric_view_parts`] answers only for an application, so `Fin` — `sort Fin {
/// provides Stream[T = Int64, E = {}] }` — would otherwise be the one carrier a written
/// provision could not answer for (MEASURED: four rows of
/// `wi590_conditional_finiteness_test`).
fn carrier_viewed_at(
    kb: &mut KnowledgeBase,
    value: &Value,
    base: Symbol,
) -> Option<SmallVec<[(Symbol, Value); 2]>> {
    let (sort, args) = sort_instance_parts(kb, value)?;
    if same_sort_canonical(kb, sort, base) {
        return None;
    }
    sort_args_viewed_at(kb, sort, &args, base)
}

/// The sort a type value is an instance of and the bindings it writes: an application's
/// own, and none for a sort applied to nothing ([`parametric_view_parts`] answers only
/// for an application). `None` for a type parameter, and for a value that heads no sort
/// (a variable, a structural type).
pub(super) fn sort_instance_parts<V: TermView>(
    kb: &KnowledgeBase,
    value: &V,
) -> Option<(Symbol, SmallVec<[(Symbol, Value); 2]>)> {
    match parametric_view_parts(kb, value) {
        Some(parts) => Some(parts),
        None if is_type_param_view(kb, value) => None,
        None => Some((extract_sort_ref_sym(kb, value)?, SmallVec::new())),
    }
}

/// WI-827 — reconcile an impl param `p` against a per-call element, recording
/// the binding into `impl_subst` (or checking consistency with an earlier one).
/// Both σ modes live here so they cannot drift, mirroring [`binding_pair_covers`].
///
/// **`Some(ctx)` — σ-PRESENT (call-site dict build).** Classify the element by
/// its σ-ROLE, spelling-neutrally (the head-only `Var::Rigid` test below
/// mis-reads a compound requirement's `Ref`-spelled interior — an abstract
/// element `substitute_spec_via_subst` preserved — as a non-rigid wildcard and
/// skips recording it):
///  - unbound-global sibling wildcard (WI-507): accept WITHOUT recording;
///  - empty slot: first writer records (rigid-terminal or concrete alike) —
///    recording a `Ref`-spelled skolem lets the conditional sub-goal instantiate
///    at it and resolve `FromScope` instead of keeping the raw impl param and
///    dying Cyclic (defect a);
///  - occupied slot: one slot names ONE type, so the two values reconcile only
///    when they ARE the same type — the same rigid class (defect b), or
///    σ-structural equality for concretes (a compound interior compared
///    component-wise, defect c). A rigid meeting a distinct rigid or ANY
///    concrete disagrees (a skolem is never provably a specific concrete); a
///    concrete meeting a different concrete disagrees. Every disagreement
///    REFUSES — never a yield, which would drop a slot's constraint and build an
///    unsound dict (`diagonal_distinct_rigids_refused`,
///    `diagonal_mixed_rigid_concrete_refused`).
///
/// **`None` — σ-LESS (dispatch / diagnostic path).** The pre-WI-827 head-only
/// rule, verbatim — verified no divergence, this path never builds a dict.
fn match_impl_param(
    kb: &mut KnowledgeBase,
    sigma: Option<&SigmaCtx>,
    p: Symbol,
    per_call_value: &Value,
    impl_subst: &mut SmallVec<[(Symbol, Value); 2]>,
) -> bool {
    let per_call_value = &sole_projected_row(kb, per_call_value);
    let is_rigid = |kb: &KnowledgeBase, v: &Value| matches!(v.head(kb), ViewHead::Var(Var::Rigid(_)));
    let Some(ctx) = sigma else {
        // WI-507: a type-param WILDCARD on the per-call side — the enclosing
        // sort's own param left unpinned because no call arg determined it
        // (a carrier-only `clear(c)` pins only the carrier `C`, so the spec's
        // sibling `Element` arrives as `Ref(Sort.Element)`) — matches any
        // impl-param binding WITHOUT constraining it: the concrete carrier
        // already pins the shared impl param `T`, and this sibling is whatever
        // that pinning implies via the provider's `provides` fact. Without this
        // the sibling clashes with the already-bound `T` (`values_structurally_
        // equal(Int64, Ref(Sort.Element))`), defeating dispatch-dict resolution
        // and leaving the body's deferred spec-op call with no `__req_*` to
        // read at eval. The all-wildcard call already resolves (its carrier is
        // a wildcard too, so `T` never pins); this extends the same leniency to
        // the carrier-concrete / sibling-abstract mix — matching the wildcard
        // tolerance the parametric arm and `entries_cover` already apply.
        if is_type_param_view(kb, per_call_value) {
            // WI-821: a RIGID per-call value is a definite per-body skolem
            // (the enclosing sort's own param), not an unpinned wildcard —
            // RECORD it (first writer wins, never rejecting the match) so a
            // resolution sub-goal instantiates at it (`Desc[T = Wrap[A = E]]`
            // matched at `A := rigid GT` must yield sub-goal `Desc[rigid GT]`,
            // which resolves FromScope against the caller's chain). Left
            // unbound, the sub-goal keeps the raw impl param, matches the
            // SAME parametric fact again, and dies Cyclic. Other type-param
            // spellings (an unpinned `Ref(Sort.Element)` sibling) stay
            // unconstraining exactly as WI-507 established.
            if is_rigid(kb, per_call_value) && !impl_subst.iter().any(|(k, _)| *k == p) {
                impl_subst.push((p, per_call_value.clone()));
            }
            return true;
        }
        if let Some(slot) = impl_subst.iter_mut().find(|(k, _)| *k == p) {
            if values_structurally_equal(kb, &slot.1, per_call_value) {
                return true;
            }
            // WI-821 order symmetry: a stored RIGID yields to an incoming
            // CONCRETE, exactly as an incoming rigid already yields to a
            // stored concrete (the type-param early-return above skips the
            // slot). Without this, a provider binding one impl param in two
            // spec slots was accepted or SILENTLY DROPPED depending on which
            // binding the fact happened to declare first. Either order now
            // ends with the concrete in the slot; only concrete/concrete
            // disagreement rejects.
            if is_rigid(kb, &slot.1) {
                slot.1 = per_call_value.clone();
                return true;
            }
            return false;
        }
        impl_subst.push((p, per_call_value.clone()));
        return true;
    };

    // σ-PRESENT — classify by σ-role.
    let incoming = sigma_class_terminal(kb, ctx, per_call_value);
    // Unbound-global sibling wildcard (WI-507): accept, do not constrain.
    if matches!(incoming, Some((_, false))) {
        return true;
    }
    // Empty slot — first writer records (rigid-terminal or concrete alike).
    let Some(i) = impl_subst.iter().position(|(k, _)| *k == p) else {
        impl_subst.push((p, per_call_value.clone()));
        return true;
    };
    let stored = &impl_subst[i].1;
    // One impl-param slot names ONE type. Two per-call values reconcile only
    // when they ARE the same type — never by yielding one to the other, which
    // would silently drop a slot's constraint and build an unsound dict (a
    // diagonal `Spec[T = E, U = E]` at `T := rigidCT, U := Pebble` cannot be one
    // `E`: `rigidCT` is a universally-quantified skolem, never provably that
    // concrete). So:
    //  - incoming rigid vs stored: the SAME rigid class agrees; a distinct
    //    rigid OR any concrete disagrees (a rigid ≠ a concrete);
    //  - incoming concrete vs stored: σ-structural equality
    //    ([`sigma_pair_precise`]) agrees; anything else — a different concrete
    //    OR a rigid — disagrees.
    // Either disagreement REFUSES the candidate (the sound outcome — see
    // `diagonal_distinct_rigids_refused` / `diagonal_mixed_rigid_concrete_refused`).
    if let Some((vid, true)) = incoming {
        return matches!(
            sigma_class_terminal(kb, ctx, stored),
            Some((svid, true)) if svid == vid
        );
    }
    sigma_pair_precise(kb, ctx, stored, per_call_value)
}

/// WI-20261005-KSSA4 — a row holding ONE label that is itself a projected row (`{s.E}`)
/// is that row (`s.E`): the spelling a slot is reconciled in.
///
/// A receiver's row slot left to itself is the projection `s.E`, and a row parameter bound
/// from it is the single-label row `{s.E}` — in a row a projection is an atom
/// ([`effect_row_param_value`]). Type unification equates the two; this reconciliation
/// compares structurally and did not, so a goal that names one row both ways —
/// `Iterable[C = Stream[T, E = s.E], …, E = {s.E}]`, what `MappedStream`'s `requires`
/// asks of a stream whose row its caller left open — bound the provider's row parameter
/// twice and was refused "no impl matches" (MEASURED: `MappedStream.map(s, f)` over
/// `s: Stream[T = Int64]`). The same limit as a row VARIABLE's two spellings, which
/// `effect_row_param_value` keeps from arising; a projection cannot be kept bare there,
/// since it must be an atom of the rows it joins.
fn sole_projected_row(kb: &mut KnowledgeBase, value: &Value) -> Value {
    if !matches!(type_head(kb, value), TypeHead::EffectsRows) {
        return value.clone();
    }
    let Some((present, tails, absent)) =
        decompose_effect_row_raw(kb, &Substitution::new(), value)
    else {
        return value.clone();
    };
    match (present.as_slice(), tails.is_empty() && absent.is_empty()) {
        ([label], true) if matches!(type_head(kb, label), TypeHead::ExprCarried) => label.clone(),
        _ => value.clone(),
    }
}

/// The impl param a candidate head value NAMES, if it names one: a bare name — any
/// spelling of it, read through the view (`Ref`, the nullary `Fn`, `Ident`) — whose
/// symbol is one of `impl_params`. `None` otherwise.
///
/// A provision's binding names the provider's parameter by its name wherever the
/// parameter is written in it, inside an arrow or a tuple too: the loader holds the type a
/// type position lowers there in the clause canon (`Loader::sort_binding_to_value`). The
/// parameter's variable stays only at a row's tail, which the lookup reads as a row
/// ([`match_candidate_rows`]).
///
/// WI-20260829-7QVD5 — CLASSIFIED BY THE SYMBOL'S ROLE, NOT ITS SPELLING. This read the
/// raw term and accepted only `Ref`/`Ident`, and a test pinned the nullary `Fn{S}` of a
/// param as "the concrete identity" (wi210). That distinction was never this function's
/// to draw: the loader already decides it by role — `sort_inst_to_value` lowers a
/// type-param name to `Ref(param)` and every other sort to `Fn{S}` — and `impl_params`
/// holds only the impl sort's declared type params, so a `Fn{S}` of a NON-param was
/// refused here by the membership test, not by its spelling. What wi210 needs is that a
/// universal `provides Spec[T = T]` and a `fact Spec[T = T]` emit the same binding,
/// which the loader owns. Reading the raw shape made the goal side's spelling a
/// contract every producer had to honour — the asymmetry this ticket was opened for.
pub(super) fn impl_param_ref<V: TermView>(
    kb: &KnowledgeBase,
    value: &V,
    impl_params: &[Symbol],
) -> Option<Symbol> {
    let sym = match value.head(kb) {
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        }
        | ViewHead::Ident(s) => s,
        // Read as a wildcard by the caller's leaf arm, the provider's own parameter would
        // match anything and bind nothing; the loader writes it so only at a row's tail,
        // which never reaches here.
        ViewHead::Var(Var::Global(vid)) => {
            debug_assert!(
                kb.type_param_of_canonical_var(vid)
                    .is_none_or(|p| !impl_params.contains(&p)),
                "a provision's binding holds the variable of its provider's parameter `{}` \
                 where the loader writes its name (`Loader::sort_binding_to_value`)",
                kb.qualified_name_of(kb.type_param_of_canonical_var(vid).unwrap()),
            );
            return None;
        }
        _ => return None,
    };
    impl_params.contains(&sym).then_some(sym)
}

/// Decompose a parametric value `Functor(named: [(k, v), ...])` into `(functor, bindings)`,
/// its bindings each on the carrier it rides. `None` for non-parametric shapes (bare refs,
/// literals). Both sides of a match are read by it — a provision's binding and the call's,
/// each a term unless it holds a value — through the view, where an occurrence presents the
/// functor and the keys its term twin does. Three shapes are told apart:
///
/// * a `SortView` is the provision-side parametric encoding, unwrapped by its positional
///   base into `(base, bindings)`;
/// * `effects_rows(effects_expr = E)` is a structural type that wraps an effect
///   expression, not a parametric spec carrier — `effects_expr` is a field, not a spec
///   parameter — and answers `None` (WI-320: read as an application it carried a phantom
///   `effects_expr = E` binding that spec resolution took for a satisfaction site);
/// * any other application is parametric when it has named arguments: a parameterized type
///   is `Fn{S, named}`, its base the functor and its bindings the named arguments (WI-361).
pub(crate) fn parametric_view_parts<V: TermView>(
    kb: &KnowledgeBase,
    value: &V,
) -> Option<(Symbol, SmallVec<[(Symbol, Value); 2]>)> {
    let ViewHead::Functor {
        functor,
        ..
    } = value.head(kb)
    else {
        return None;
    };
    let named = |kb: &KnowledgeBase| view_named_children(kb, value);
    if is_sort_view_functor(kb, functor) {
        let base = value.pos_arg(kb, 0).and_then(|p| match p.head(kb) {
            ViewHead::Functor {
                functor: s, ..
            }
            | ViewHead::Ident(s) => Some(s),
            _ => None,
        })?;
        return Some((base, named(kb)));
    }
    let f_qn = kb.qualified_name_of(functor);
    if f_qn == "EffectsRows" || f_qn.ends_with(".EffectsRows") {
        return None;
    }
    let named = named(kb);
    (!named.is_empty()).then_some((functor, named))
}

/// Structural equality check on two type values — used when an impl
/// param is encountered twice in the head and must bind consistently.
///
/// ON ANY CARRIER, with one answer: two hash-consed terms are the same exactly when they
/// are one `TermId`, and a value on another carrier is the same as what it is structurally
/// equal to — so a type that holds a value compares as its term twin would.
pub(super) fn values_structurally_equal<A: TermView, B: TermView>(
    kb: &KnowledgeBase,
    a: &A,
    b: &B,
) -> bool {
    let identical = match (a.as_bind_value(), b.as_bind_value()) {
        (BindValue::Term(x), BindValue::Term(y)) => x == y,
        _ => views_structurally_equal(kb, a, b),
    };
    if identical {
        return true;
    }
    // Hash-consing collapses identical structures into one TermId, so
    // distinct ids generally indicate a shape difference. Still, walk
    // sort_ref / parametric forms to catch the shallow encoding noise.
    let a_sym = sort_sym_of_view(kb, a);
    let b_sym = sort_sym_of_view(kb, b);
    match (a_sym, b_sym) {
        (Some(x), Some(y)) if x == y => {
            // Check nested bindings if parametric.
            match (parametric_view_parts(kb, a), parametric_view_parts(kb, b)) {
                (Some((ab_base, ab)), Some((bb_base, bb))) => {
                    if ab.len() != bb.len() {
                        return false;
                    }
                    // WI-768: the second raw-identity binding lookup of the same defect
                    // class as arm (2) above — enrolled in the shared rule so the two
                    // cannot drift apart the way `unify_parameterized_view` and
                    // `parameterized_compatible_view` did between WI-726 and WI-764.
                    //
                    // UNDEMONSTRATED, unlike arm (2), and deliberately shipped without a
                    // test rather than with one that passes for another reason. Both sides
                    // here are PER-CALL values (`impl_subst` only ever stores the per-call
                    // side), so they normally share a producer and therefore a spelling.
                    // The obvious probe — an impl param bound twice, meeting a
                    // citation-typed argument at one occurrence and an annotation-typed one
                    // at the other — was built and did NOT discriminate: it dispatches
                    // identically with this lookup reverted to raw identity (the two values
                    // reach the `a == b` fast path above). If a case is ever found, it
                    // presents as arm (2) did — a key miss reads as "these two bindings of
                    // one param disagree" and drops the candidate.
                    let key_match = BindingKeyMatch::for_bases(kb, ab_base, bb_base);
                    ab.iter().all(|(k, av)| {
                        binding_for_param(kb, &bb, *k, key_match)
                            .is_some_and(|bv| values_structurally_equal(kb, av, bv))
                    })
                }
                _ => true,
            }
        }
        _ => false,
    }
}

/// WI-20260922-ATFGH — [`DefaultRung::Unranked`]'s choice: the candidate when every
/// candidate is ONE provider (a provider may contribute several rows — a written
/// provision and a derived one — and those are one choice, not a tie), else `None`.
/// Among one provider's rows the most specific is taken, then the first. `order` is the
/// specificity table over `candidates` ([`specificity_order`]).
pub(super) fn sole_provider_in(
    kb: &KnowledgeBase,
    candidates: &[Candidate],
    order: &[Vec<bool>],
) -> Option<usize> {
    let first = candidates.first()?.impl_sort;
    let canon = kb.canonical_sort_sym(first);
    candidates
        .iter()
        .all(|c| c.impl_sort == first || kb.canonical_sort_sym(c.impl_sort) == canon)
        .then(|| most_specific_in(order).unwrap_or(0))
}

/// [`pick_most_specific`] over a specificity table already computed ([`specificity_order`]):
/// the candidate more specific than every other, found in one pass and confirmed in another.
pub(super) fn most_specific_in(order: &[Vec<bool>]) -> Option<usize> {
    let n = order.len();
    if n <= 1 {
        return (n == 1).then_some(0);
    }
    let mut best = 0;
    for i in 1..n {
        if order[i][best] {
            best = i;
        }
    }
    (0..n).all(|i| i == best || order[best][i]).then_some(best)
}

/// [`maximal_candidates`] over a specificity table already computed: the candidates no other
/// is more specific than.
pub(super) fn maximal_in(order: &[Vec<bool>]) -> Vec<usize> {
    (0..order.len())
        .filter(|&i| (0..order.len()).all(|j| !order[j][i]))
        .collect()
}

/// Coherence-by-specificity (kernel-language §8.7, *Which one a call gets*): the candidate
/// more specific than every other, or `None` where there is none — two whose heads neither
/// is more specific than the other, at the top, tie ([`maximal_candidates`] names them).
///
/// ONE ORDER ON THE PROVISIONS' HEADS, not a count: `a` is more specific than `b` where `b`
/// answers at `a`'s head and `a` does not answer at `b`'s ([`heads_more_specific`]). A count of the
/// parts a head fixes ranked heads the order leaves apart — `Desc[T = Tri[A = Dog, B =
/// Animal, C = Animal]]` over `Desc[T = Tri[A = Animal, B = Dog, C = Dog]]` at a
/// `Tri[Dog, Dog, Dog]`, a silent pick where the two tie — and left a chain unranked: at a
/// `Dog`, a provision at `Animal` is more specific than one at `Being`, and at `Nothing` the
/// bottom type's own than every other.
///
/// Found in one pass and confirmed in another: where a greatest candidate exists the first
/// pass ends at it, since none is more specific than it.
pub(super) fn pick_most_specific(kb: &mut KnowledgeBase, candidates: &[Candidate]) -> Option<usize> {
    if candidates.len() <= 1 {
        return candidates.first().map(|_| 0);
    }
    let heads = ranked_heads(kb, candidates);
    let mut best = 0;
    for i in 1..heads.len() {
        if heads_more_specific(kb, &heads[i], &heads[best]) {
            best = i;
        }
    }
    (0..heads.len())
        .all(|i| i == best || heads_more_specific(kb, &heads[best], &heads[i]))
        .then_some(best)
}

/// The candidates no other is more specific than ([`heads_more_specific`]): the tie a dispatch
/// with no greatest candidate stands at, which a default arbitrates and an ambiguity names.
pub(super) fn maximal_candidates(kb: &mut KnowledgeBase, candidates: &[Candidate]) -> Vec<usize> {
    let heads = ranked_heads(kb, candidates);
    (0..heads.len())
        .filter(|&i| {
            (0..heads.len()).all(|j| i == j || !heads_more_specific(kb, &heads[j], &heads[i]))
        })
        .collect()
}

/// WI-20261204-HHHCD — the specificity order over `candidates` as a table: `[i][j]` where
/// candidate `i` is strictly more specific than candidate `j` ([`heads_more_specific`]), each head
/// decoded once. What admission walks its tiers by (`synth::admit_candidates`).
pub(super) fn specificity_order(kb: &mut KnowledgeBase, candidates: &[Candidate]) -> Vec<Vec<bool>> {
    let heads = ranked_heads(kb, candidates);
    (0..heads.len())
        .map(|i| {
            (0..heads.len())
                .map(|j| i != j && heads_more_specific(kb, &heads[i], &heads[j]))
                .collect()
        })
        .collect()
}

/// Does the provision `row` answer at the head of the provision `asked`: `asked`'s bindings
/// read as a goal, its provider's own parameters made rigid, so each is a type no provision
/// names and `row` meets one only through a parameter of its own (a rigid does not match a
/// concrete head, WI-824). The match is [`candidates_at`]'s, binding by binding; a type
/// parameter `asked` leaves unwritten is any, which a row that writes it does not answer at.
pub(super) fn head_answers(kb: &mut KnowledgeBase, row: RuleId, asked: RuleId) -> bool {
    match (ranked_head(kb, row), ranked_head(kb, asked)) {
        (Some(row), Some(asked)) => head_answers_at(kb, &row, &asked),
        _ => false,
    }
}

/// A provision's head as the ranking reads it, decoded once for every comparison it is in:
/// the bindings it writes for its spec's type parameters, those bindings as the goal another
/// provision is asked at ([`head_answers`]), and its provider's own parameters.
struct RankedHead {
    row: RuleId,
    provider: Symbol,
    written: Vec<(Symbol, Value)>,
    as_goal: SortGoal,
    impl_params: SmallVec<[Symbol; 2]>,
}

fn ranked_head(kb: &mut KnowledgeBase, row: RuleId) -> Option<RankedHead> {
    let decoded = decode_provides_row(kb, row, |_| true)?;
    let type_param_names: Vec<String> = kb.type_params_of_sort(decoded.spec_base);
    let written: Vec<(Symbol, Value)> = decoded
        .bindings(kb)
        .into_iter()
        .filter(|(k, _)| type_param_names.iter().any(|n| n == kb.local_name_of(*k)))
        .collect();
    let impl_params = impl_param_symbols(kb, decoded.provider);
    let rigids: Vec<(Symbol, Value)> = impl_params
        .iter()
        .map(|&p| (p, Value::term(ranking_rigid(kb, p))))
        .collect();
    let bindings = written
        .iter()
        .map(|(k, v)| (*k, sigma_subst_type(kb, v, &rigids)))
        .collect();
    Some(RankedHead {
        row,
        provider: decoded.provider,
        written,
        as_goal: SortGoal {
            spec_sort: decoded.spec_base,
            bindings,
            carrier: None,
            left_open: SmallVec::new(),
        },
        impl_params,
    })
}

fn ranked_heads(kb: &mut KnowledgeBase, candidates: &[Candidate]) -> Vec<Option<RankedHead>> {
    candidates.iter().map(|c| ranked_head(kb, c.row)).collect()
}

/// Is `a` strictly more specific than `b`: `b`'s provision answers at `a`'s head and `a`'s
/// does not answer at `b`'s ([`head_answers`]), over two decoded heads; a row that does not
/// decode answers nowhere.
fn heads_more_specific(kb: &mut KnowledgeBase, a: &Option<RankedHead>, b: &Option<RankedHead>) -> bool {
    let (Some(a), Some(b)) = (a, b) else {
        return false;
    };
    a.row != b.row && head_answers_at(kb, b, a) && !head_answers_at(kb, a, b)
}

/// [`head_answers`] over two decoded heads.
fn head_answers_at(kb: &mut KnowledgeBase, row: &RankedHead, asked: &RankedHead) -> bool {
    let goal = &asked.as_goal;
    let mut impl_subst: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    let mut notes = MatchNotes {
        reading: GoalReading::ProvisionHead,
        ..MatchNotes::default()
    };
    let carrier_column = spec_carrier_param_or_sole(kb, goal.spec_sort);
    for (key, candidate_value) in &row.written {
        let Some(asked_value) = goal_binding_value(kb, goal, *key).cloned() else {
            let short = kb.local_name_of(*key).to_string();
            if sort_param_is_effect_row(kb, goal.spec_sort, &short) {
                continue;
            }
            return false;
        };
        let at = MatchAt::of_column(kb, carrier_column, *key);
        if !match_candidate_against_goal(
            kb,
            row.provider,
            at,
            candidate_value,
            &asked_value,
            &row.impl_params,
            &mut impl_subst,
            &mut notes,
            None,
        ) {
            return false;
        }
    }
    true
}

/// The rigid [`head_answers`] reads the provider parameter `param` as, minted once
/// ([`KnowledgeBase::ranking_rigids`]).
fn ranking_rigid(kb: &mut KnowledgeBase, param: Symbol) -> TermId {
    if let Some(&rigid) = kb.ranking_rigids.get(&param) {
        return rigid;
    }
    let rigid = fresh_rigid_named(kb, param);
    kb.ranking_rigids.insert(param, rigid);
    rigid
}

/// Whether a condition of `impl_sort`'s provision at `spec`, or a `requires` of its own,
/// names one of `params`: the parameters a match left open ([`MatchNotes::open_at_bottom`]).
fn provider_conditions_name(
    kb: &mut KnowledgeBase,
    impl_sort: Symbol,
    impl_subst: &[(Symbol, Value)],
    spec: Symbol,
    params: &[Symbol],
) -> bool {
    let names = |kb: &KnowledgeBase, goal: &SortGoal| {
        goal.bindings
            .iter()
            .any(|(_, v)| params.iter().any(|p| value_names_param(kb, v, *p)))
    };
    let own = candidate_provider_sub_goals(kb, impl_sort, impl_subst, spec);
    if own.iter().any(|g| names(kb, g)) {
        return true;
    }
    alternative_condition_goals(kb, impl_sort, impl_subst, spec)
        .is_some_and(|groups| groups.iter().flatten().any(|g| names(kb, g)))
}

/// WI-20261204-41GH9 — why [`silence_chooses`] chose none: the candidates it stands among
/// (the defaults where one or more is, else every tied one) and, where the preference step
/// found two it could not order, which two.
pub(super) struct SilenceTie {
    pub(super) among: Vec<usize>,
    pub(super) gap: Option<crate::kb::preferences::PreferenceGap>,
}

/// 078 §3.2 STEPS 4 AND 5 — what silence takes among the candidates specificity leaves tied
/// (`tied`, [`maximal_candidates`]): 058's DEFAULT RUNG, then the PREFERENCE RELATION.
///
/// Step 4: each tied candidate is asked whether the default lookup names it at the place its
/// own provision is for ([`candidate_is_a_default`]); where one or more is, the rest are
/// dropped, and where exactly one remains it answers. A default is preferred over a candidate
/// that is not one, and a fact never displaces a carrier's own provision: 058 §3.6's "fill
/// silence, never overwrite speech".
///
/// Step 5: over what step 4 leaves — the defaults where two or more are (`Set.empty()`, where
/// `HashSet` and `SortedSet` are each the default at its own carrier), every tied candidate
/// where none is — the `PreferredProvider` facts of the goal's spec choose the one above
/// every other ([`crate::kb::preferences::preferred_among`]). None, and the call is the
/// ambiguity it was, naming those candidates and the two the facts leave apart.
///
/// ONLY AMONG THE TIE: a default arbitrates the most specific candidates and never one a more
/// specific candidate outranks — handed every candidate, a self-provision default at `Desc[T =
/// Box[B = B]]` answered over two witnesses at `Desc[T = Box[B = Int64]]` that tie, where the
/// dispatch is refused (MEASURED).
pub(super) fn silence_chooses(
    kb: &KnowledgeBase,
    goal: &SortGoal,
    candidates: &[Candidate],
    tied: &[usize],
) -> Result<usize, SilenceTie> {
    let defaults: Vec<usize> = tied
        .iter()
        .copied()
        .filter(|&i| candidate_is_a_default(kb, goal, &candidates[i]))
        .collect();
    let among = if defaults.is_empty() { tied.to_vec() } else { defaults };
    if let [only] = among[..] {
        return Ok(only);
    }
    match crate::kb::preferences::preferred_among(
        kb,
        goal.spec_sort,
        among.iter().map(|&i| candidates[i].impl_sort),
    ) {
        Ok(j) => Ok(among[j]),
        Err(gap) => Err(SilenceTie { among, gap }),
    }
}

/// 078 §3.2 step 4, per candidate (decided with the user 2026-12-04): does the default lookup
/// name `c`'s provider at the PLACE `c`'s own provision is for?
///
/// A candidate's provider IS its `impl_sort` — for a witness the witness sort, for a
/// carrier-keyed provision the carrier — the symbol [`crate::kb::defaults::DefaultRow::provider`]
/// carries. The place:
/// - for a SELF-REPRESENTING spec (WI-1076), the provider's own type — the row 058 §3.6
///   infers for every provision of such a spec, keyed by the provider's sort
///   ([`crate::kb::defaults::CarrierKey::Base`]). A call with no value of the spec cannot say
///   its place, so one lookup at the call answered none (`Set.empty[T = Int64]()`: both
///   providers fit, two rows, no answer); asked per candidate, each is the default at its own;
/// - for a spec with a dictionary, the spec's parameters as the candidate's head matched the
///   goal (`Candidate::resolved_head_bindings`, the goal's own values) — where the goal binds
///   a type-var to a carrier, the lookup the index answers there. A goal binding none to a
///   carrier (`Ord[T = E]` inside a generic body) has no default: the abstract goal resolves
///   through the caller's own `requires`, not through a default.
///
/// The lookup is the INDEX's ([`crate::kb::defaults::default_provider_for`]), not the bare
/// relation: where two providers each own one carrier and one is marked, the relation answers
/// both and the lookup takes the mark.
fn candidate_is_a_default(kb: &KnowledgeBase, goal: &SortGoal, c: &Candidate) -> bool {
    let spec = kb.canonical_sort_sym(goal.spec_sort);
    let provider = kb.canonical_sort_sym(c.impl_sort);
    let key = if spec_is_self_representing(kb, spec) {
        crate::kb::defaults::CarrierKey::Base(provider)
    } else {
        match bindings_carrier_key(kb, spec, &c.resolved_head_bindings) {
            Some(key) => key,
            None => return false,
        }
    };
    crate::kb::defaults::default_provider_for(kb, spec, key) == Some(provider)
}

/// WI-861 — the CARRIER a spec's bindings name, as 058 §3.6's rows are keyed: the SUBSTITUTED
/// SORT, its bindings of the spec's type-vars (WI-20261122-CXR5B, decision 5 of
/// `docs/design/spec-carrier-set.md`). A row answers where every type-var the bindings and the
/// row both bind overlaps ([`carrier_meets_goal`]), so a spec of several type-vars is told
/// apart by all of them, and no single parameter is read.
///
/// `None` for bindings that bind no type-var of the spec to a carrier — every binding absent or
/// a TYPE PARAMETER (`Ord[T = E]` inside a generic body). A default for "any carrier" is not a
/// thing 058 §3.6 can express. Bindings binding SOME type-var to a carrier are keyed, and a type
/// parameter at another meets no row's sort there ([`bindings_meet`]), only a row leaving that
/// type-var out. A self-representing spec is the caller's to key by its provider
/// ([`candidate_is_a_default`]).
fn bindings_carrier_key<'g>(
    kb: &KnowledgeBase,
    spec: Symbol,
    bindings: &'g [(Symbol, crate::eval::value::Value)],
) -> Option<crate::kb::defaults::CarrierKey<'g>> {
    // A sort with a dictionary and no parameter has one type, which every goal at it is
    // (proposal 074 stage 3): its default is the default at that type.
    let type_vars = &sort_carrier(kb, spec).type_vars;
    let fixes_a_carrier = (type_vars.is_empty() && is_parameterless_dictionary_sort(kb, spec))
        || type_vars.iter().any(|&tv| {
            binding_for_param(kb, bindings, tv, BindingKeyMatch::Label)
                .is_some_and(|b| !is_type_param_view(kb, b))
        });
    fixes_a_carrier.then_some(crate::kb::defaults::CarrierKey::Goal(bindings))
}

/// Build subgoals for a chosen conditional candidate by substituting
/// the impl-side substitution into the impl sort's **direct** `requires`
/// (WI-239). Filters out op-bindings (which the loader stores alongside
/// type-param bindings on a `SortView` — see `find_requires_slot`'s same
/// distinction) — only type-param bindings drive resolution.
///
/// WI-239: direct, not transitive. The resolution tree mirrors the
/// runtime requirement-value tree: each `Conditional` node bundles one
/// `sub_resolution` per *direct* require, and transitive requires are
/// resolved recursively when those sub-resolutions are themselves
/// `Conditional`. This keeps a constructed requirement value's arity
/// equal to `synth_req_names(impl_sort)` (also direct) — the invariant
/// eval's `expand_dispatching_dict` cross-checks. A flat chain here
/// would over-count the sub-resolutions (the duplicated-subtree problem)
/// and break that arity check.
/// WI-653 — decode ONE op-level `requires` entry into `{canonical spec type-param ↦
/// carrier}`, the carrier expressed in the OPERATION's own scope (a `Ref` to the
/// enclosing sort / op type-param, e.g. `Ref(List.T)`). The carrier link IS present in
/// the stored op-`requires` — it is just held in a shape the named-only decoders
/// (`unwrap_spec_view`, `entry_type_param_bindings`, `spec_mentions_key`) silently drop:
///   * POSITIONAL `Fn{spec, [c0, c1, …]}` — the common `requires Eq[T]` form; paired
///     against the spec's declared type-params in SOURCE order (`type_params_of_sort`).
///   * NAMED `Fn{spec, [(short, c)]}` — an explicit `Spec[C = T]`, the WI-201 bare-spec
///     sugar, or a WI-320 auto-require; keyed by the short param name.
/// Op-`requires` is always this bare `Fn{spec, …}` — never a `SortView` wrapper (that
/// is the SORT-level requires shape; see `push_op_requires_clause`, which takes the
/// spec application verbatim). Every key is routed through [`type_param_sym_of_binding`]
/// / `try_resolve_symbol` so the map key is the CANONICAL spec-param symbol the
/// reached-requirement `Ref`s use — the interning bridge without which
/// [`sigma_subst_type`]'s `Symbol`-equality composition is a silent no-op (the
/// wall the prior carrier-aware attempt hit). Non-type-param keys (`eq`, `neq`, …) are
/// dropped.
pub(super) fn op_requires_entry_carrier_map(
    kb: &KnowledgeBase,
    entry: &RequiresEntry,
) -> SmallVec<[(Symbol, Value); 2]> {
    let spec_qn = kb.qualified_name_of(entry.required_sort).to_string();
    let mut out: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    // Positional carriers pair with the spec's declared type-params by the language's
    // rule — the next param no NAMED binding took (`KnowledgeBase::positional_param_slots`).
    // WI-20260923-N3W68 (#9): this zipped params against positionals by RAW INDEX, so an
    // op-scoped `requires Spec2[T = X, Y]` paired `Y` with `T` — the parameter the name had
    // already bound — and never with `U`. A positional with no slot binds no parameter: the
    // loader refuses an over-applied op-scoped `requires` where it is written.
    let params = kb.type_params_of_sort(entry.required_sort);
    let bound_by_name = |kb: &KnowledgeBase, keys: &[Symbol], d: &str| {
        keys.iter().any(|k| {
            type_param_sym_of_binding(kb, *k, &spec_qn)
                .is_some_and(|p| short_name_of(kb.local_name_of(p)) == d)
        })
    };
    // ONE READ FOR EVERY CARRIER, each binding on the carrier it rides. A spec with no
    // application head — a bare name — carries no bindings.
    let spec = &entry.spec;
    let ViewHead::Functor { pos_arity, .. } = spec.head(kb) else {
        return out;
    };
    let named = view_named_children(kb, spec);
    let keys: SmallVec<[Symbol; 2]> = named.iter().map(|(k, _)| *k).collect();
    let slots = KnowledgeBase::positional_param_slots(
        &params,
        |d| bound_by_name(kb, &keys, d),
        pos_arity,
    );
    for (v, slot) in view_pos_children(kb, spec, pos_arity).into_iter().zip(slots) {
        // No slot: refused at load where it is written (the op-contract arity gate in
        // `convert_term`), and binding nothing.
        let Some(short) = slot.map(|i| &params[i]) else {
            continue;
        };
        if let Some(param) = kb.try_resolve_symbol(&format!("{spec_qn}.{short}")) {
            out.push((param, v));
        }
    }
    // Named carriers (sugar / explicit `Spec[C = T]`) — keyed by short param name,
    // resolved to the canonical spec-param symbol.
    for (k, v) in named {
        if let Some(param) = type_param_sym_of_binding(kb, k, &spec_qn) {
            out.push((param, v));
        }
    }
    out
}

/// WI-653 — compose `parent_map` ({parent spec's type-param ↦ carrier in op scope})
/// through ONE reached sort-level requirement, yielding {reached spec's type-param ↦
/// carrier in op scope}. The reached `SortView` binding is spec-param-relative
/// (`Foo requires Bar[T = Foo.B]`); substituting the parent map re-scopes it to the
/// op's carrier (`Bar[T = Host.B]`). This carrier-threading step is exactly what the
/// carrier-blind BFS skipped.
pub(super) fn compose_reached_carrier_map(
    kb: &mut KnowledgeBase,
    parent_map: &[(Symbol, Value)],
    reached: &RequiresEntry,
) -> SmallVec<[(Symbol, Value); 2]> {
    let mut out: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    // A reached SORT-level requirement's `spec` is always a decodable spec application
    // (a `SortView`, or a bare `Fn`/`Ref` → empty bindings). A shape `unwrap_spec_view`
    // cannot decode is an unexpected `SortRequiresInfo` form — surface it loudly rather
    // than silently returning an empty (carrier-less) map that would false-reject a
    // legitimate coverage.
    let Some((base, bindings)) = unwrap_spec_view_value(kb, &reached.spec) else {
        debug_assert!(
            false,
            "WI-653: reached requirement spec {} did not decode as a spec view",
            type_display_name_value(kb, &reached.spec),
        );
        return out;
    };
    let base_qn = kb.qualified_name_of(base).to_string();
    for (k, v) in &bindings {
        let Some(reached_param) = type_param_sym_of_binding(kb, *k, &base_qn) else {
            continue;
        };
        let composed = sigma_subst_type(kb, v, parent_map);
        out.push((reached_param, composed));
    }
    out
}

/// WI-653 — does the reached target-spec carrier map σ-align with the deferred call's
/// carriers? Every target type-param the call PINNED that the reached map also bound
/// must share a σ-class ([`sigma_pair_precise`] — type-param↔type-param by σ, concrete↔
/// concrete structurally); at least one such param must overlap (an empty overlap does
/// not confirm coverage). A `requires Foo[A, B]` reaching `Bar[T = Foo.B]` binds
/// `Bar.T ↦ …B`, so a `Bar`-op called over `A` (`Bar.T ↦ …A`) fails the σ-check and is
/// correctly NOT licensed.
pub(super) fn reached_carrier_matches_call(
    kb: &mut KnowledgeBase,
    ctx: &SigmaCtx,
    reached_map: &[(Symbol, Value)],
    call_carriers: &[(Symbol, Value)],
) -> bool {
    let mut aligned = false;
    for (cp, cc) in call_carriers {
        let Some(rc) = reached_map
            .iter()
            .find(|(rp, _)| *rp == *cp)
            .map(|(_, v)| v)
        else {
            // A slot the requirement leaves unwritten is any type, its instance's unknown
            // (§5.4): a call that fixes it at a type of its own is not a call through that
            // instance (`Spec2.both(a, b)` with `a: WIS` under `requires Spec2[B = P]`).
            if type_is_ground(kb, cc) && !is_type_param_view(kb, cc) {
                return false;
            }
            continue;
        };
        if !sigma_pair_precise(kb, ctx, rc, cc) {
            return false;
        }
        aligned = true;
    }
    aligned
}

/// WI-562/WI-653: does the enclosing operation's OWN op-scoped `requires` chain
/// (WI-448) cover `spec_sort` OVER THE CALL'S CARRIER? Used only in the FAILED dispatch
/// arms (`NoMatch` / abstract `NoCandidates`) to LICENSE an abstract spec-op call in
/// the op's body that the op explicitly declared it `requires` — `List.member requires
/// Eq[T]` covering its `eq(head, x)` — and deferring the call to the slot it names
/// (the op-scoped dual of the sort-level defer-to-requirement).
/// Only a FAILED abstract dispatch reaches these arms — a concrete call resolves
/// `Unique` (keeping its impl effect-grounding, WI-365) and never gets here.
///
/// WI-644 / proposal 004: TRANSITIVE coverage. `requires Eq[T]` covers a `PartialEq.eq`
/// call because `Eq requires PartialEq` — the partial ops moved onto the `PartialEq`/
/// `PartialOrd` bases, so a comparison-only op that declares `requires Eq`/`requires
/// Ord` (`List.member`) reaches its `eq`/`gt` through the chain.
///
/// WI-653: CARRIER-AWARE. The prior version compared only spec SYMBOLS, so a `requires
/// Foo[A, B]` whose `Foo requires Bar[B]` wrongly licensed a `Bar`-op over the SIBLING
/// `A` (the threaded `Foo` dict bundles a `Bar[B]` sub-dict, never `Bar[A]`). The
/// carrier link is present in the stored op-`requires` but held positionally; this BFS
/// threads it — [`op_requires_entry_carrier_map`] seeds each top-level requirement's
/// `{spec param ↦ op carrier}` map and [`compose_reached_carrier_map`] re-scopes each
/// reached spec-param-relative `SortView` binding through it, so at `target` the reached
/// carrier is expressed in the op's scope and [`reached_carrier_matches_call`] σ-aligns
/// it with the call's carrier. `call_carriers` empty (a fully-open call that pinned no
/// carrier) falls back to carrier-blind symbol reachability — the pre-WI-653 license.
pub(super) fn op_requires_covers(
    kb: &mut KnowledgeBase,
    ctx: &SigmaCtx,
    op_requires: &[RequiresEntry],
    spec_sort: Symbol,
    call_carriers: &[(Symbol, Value)],
) -> bool {
    let target = kb.canonical_sort_sym(spec_sort);
    let blind = call_carriers.is_empty();
    // BFS over the requires graph. State: (current spec, {current spec's canonical
    // type-param ↦ carrier in the op's own scope}). Dedup on the FULL state, not the
    // spec alone: a carrier-divergent diamond (a shared intermediate spec re-reached
    // under a different carrier) must be re-explored, else a legit coverage reachable
    // only via the second carrier would be missed (a false reject). Full-state dedup
    // stays terminating — well-formed `requires` graphs are acyclic and carriers only
    // re-scope toward the op's own (finite) params, so the distinct states are finite.
    type State = (Symbol, SmallVec<[(Symbol, Value); 2]>);
    let mut stack: Vec<State> = op_requires
        .iter()
        .map(|e| {
            (
                kb.canonical_sort_sym(e.required_sort),
                op_requires_entry_carrier_map(kb, e),
            )
        })
        .collect();
    let mut visited: Vec<State> = Vec::new();
    while let Some(state) = stack.pop() {
        if visited
            .iter()
            .any(|seen: &State| seen.0 == state.0 && same_bindings(kb, &seen.1, &state.1))
        {
            continue;
        }
        visited.push(state.clone());
        let (cs, map) = &state;
        if *cs == target && (blind || reached_carrier_matches_call(kb, ctx, map, call_carriers)) {
            return true;
        }
        for reached in direct_requires_chain(kb, *cs) {
            let composed = compose_reached_carrier_map(kb, map, &reached);
            stack.push((kb.canonical_sort_sym(reached.required_sort), composed));
        }
    }
    false
}

/// Does what `op` requires, or the sort it is written in requires, reach `spec_sort` at the
/// carrier `carrier` of the spec's parameter `param` — directly, or through what it requires in
/// turn (`requires Ord[T = T]` reaches `Eq[T = T]`)? Read outside any call, so σ is empty: an
/// operation's own type parameter is the same type written by its name (`Eq[T = T]`) or held
/// as its variable (`x: T`).
pub(crate) fn requires_reach_at(
    kb: &mut KnowledgeBase,
    op: Symbol,
    spec_sort: Symbol,
    param: Symbol,
    carrier: &Value,
) -> bool {
    let mut seeds = (*op_requires_chain_rc(kb, op)).clone();
    if let Some(sort) = impl_parent_sort_of_op(kb, op) {
        seeds.extend(direct_requires_chain(kb, sort));
    }
    let subst = Substitution::new();
    let ctx = SigmaCtx {
        subst: &subst,
        param_rigids: &[],
    };
    op_requires_covers(kb, &ctx, &seeds, spec_sort, &[(param, carrier.clone())])
}

/// WI-653 — [`op_requires_covers`] at a body-call site: assemble the σ context and the
/// deferred call's carriers from the per-call `subst`, then run carrier-aware coverage.
/// Factors the identical wiring the `NoMatch` / `NoCandidates` arms of `check_apply_iter`
/// share.
///
/// The call's carriers are its [`spec_param_bindings`]: `{spec type-param ↦ carrier}`, a
/// param σ left unbound omitted — a wildcard for coverage. EMPTY means the call pinned no
/// carrier (the fully-open case), which [`op_requires_covers`] treats as the pre-WI-653
/// carrier-blind licence. Deliberately less eager than the abstract-param DIAGNOSTIC loop
/// in `check_apply` (which treats a `None`-resolved param as still-abstract for a WI-325
/// flag): omitting an unbound param is sound here because the `blind` fallback is a
/// licence at no carrier, not a wrong-carrier one. A pinned carrier that is not a term —
/// a type holding a value, or an effect row carrying one — counts like any other
/// (WI-20260929-WBHTM). It used to be omitted, and an omitted PINNED carrier is not that
/// wildcard: with nothing else pinned the licence went `blind`, carrier and all, and a call
/// on a `Buf` was licensed by `requires Store[State = S]` and ran another sort's provider.
pub(super) fn op_requires_covers_call(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    spec_sort: Symbol,
) -> bool {
    // No op-scoped `requires` covers nothing — [`op_requires_covers`] answers `false` on an
    // empty chain without reading the carriers, so they are not built for it.
    if env.op_requires().is_empty() {
        return false;
    }
    let ctx = SigmaCtx {
        subst,
        param_rigids: env.param_rigids(),
    };
    let call_carriers = spec_param_bindings(kb, subst, spec_sort);
    op_requires_covers(kb, &ctx, env.op_requires(), spec_sort, &call_carriers)
}

/// WI-857 — the sub-requirement goals a dictionary for `goal` supplied by
/// `impl_sort` bundles, in [`DictLayout`] order: the SPEC half (the spec's own
/// `requires` chain at this goal's bindings) then the PROVIDER half
/// ([`candidate_provider_sub_goals`], the pre-WI-857 list). One producer for one
/// layout — `dict_layout(goal.spec_sort, impl_sort).arity()` counts what this
/// returns, and every consumer slices by that same layout.
///
/// The spec half goes through [`provider_requires_subgoals`], which is the very
/// walk `check_provider_requires` (WI-343/WI-356) already runs to VERIFY that each
/// spec-level `requires`, instantiated at the provision's bindings, resolves. That
/// check is why the spec half can be built at all: the information was already
/// established at load and merely not put in the dictionary. σ is the candidate's
/// RESOLVED head bindings — the per-call values, so a parametric provision
/// (`fact Ord[T = Duo[A, B]]` matched at `Duo[Int64, Int64]`) instantiates the
/// spec's chain at the call's carrier and not at the provision's pattern.
///
/// `impl_sort == goal.spec_sort` (a sort providing its own spec) contributes the
/// provider half ALONE, per the layout's one-list rule.
pub(super) fn dict_sub_goals(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    impl_sort: Symbol,
    impl_subst: &[(Symbol, Value)],
    head_bindings: &[(Symbol, Value)],
    // The resolving frame's rigids ([`provider_requires_subgoals`]'s row rule).
    rigid_params: &[(VarId, TermId)],
) -> DictSubGoals {
    let mut goals: Vec<SortGoal> = Vec::new();
    if !same_sort_canonical(kb, impl_sort, goal.spec_sort) {
        // σ keyed by the spec's short param name — `provider_requires_subgoals`'
        // convention, and the only key that reaches the stdlib shorthand
        // (`Ord requires Eq[T]` stores the value as `Eq`'s OWN `T`).
        let sigma: SmallVec<[(String, Value); 2]> = head_bindings
            .iter()
            .map(|(k, v)| (kb.local_name_of(*k).to_string(), v.clone()))
            .collect();
        goals.extend(provider_requires_subgoals(kb, goal.spec_sort, &sigma, rigid_params));
    }
    let provider_half_start = goals.len();
    let provider_goals = candidate_provider_sub_goals(kb, impl_sort, impl_subst, goal.spec_sort);
    let provider_len = provider_goals.len();
    goals.extend(provider_goals);

    // The self case's one list came out of `candidate_provider_sub_goals` laid out for
    // `goal.spec_sort` — which, there, is the provider itself.
    let layout = DictLayout::from_halves(
        kb,
        goal.spec_sort,
        impl_sort,
        Some(goal.spec_sort),
        provider_half_start,
        provider_len,
    );
    // WI-866 — THE PRODUCER/CONSUMER CONTRACT: this list IS the layout
    // `expand_dispatching_dict` and `stand_in_requirement` PREDICT from the two sorts
    // alone. See [`check_against_prediction`] for why it is checked here and why it
    // raises the way it does.
    check_against_prediction(kb, layout, "the resolver's sub-goal list");
    DictSubGoals {
        goals,
        provider_half_start,
    }
}

/// WI-866 — what [`dict_sub_goals`] produced.
///
/// TWO LENGTHS THAT ARE NOT ONE NUMBER, which is why this is a struct and not the
/// `(goals, usize, mask)` tuple it replaced. [`DictLayout`]'s `spec_len` answers
/// *which slice of the dictionary does an op owned by sort X read*
/// ([`DictLayout::slots_for`]); `provider_half_start` answers *where in `goals` does
/// `candidate_provider_sub_goals`' output begin*. They coincide everywhere except the
/// self case (a sort providing its own spec, or a WI-415 parent bundle), where the
/// layout folds the one list into the spec half (`n, 0`) while the producer emitted
/// all of it from the provider walk and so starts that half at 0. A single
/// `spec_half_len` served both readings by accident of the non-self case being the
/// common one, and only this field is the producer's.
///
/// THE LAYOUT ITSELF IS NOT CARRIED, deliberately: nothing downstream of here holds a
/// goal, so nothing downstream can be handed the produced layout instead of
/// predicting one — [`Interpreter::expand_dispatching_dict`] has a runtime
/// `Dictionary` value and `stand_in_requirement` two bare symbols. It is built and
/// CHECKED against the prediction inside [`dict_sub_goals`], which is what makes
/// those predictions safe; a field nobody reads would not add a source of truth, only
/// a copy of one.
pub(super) struct DictSubGoals {
    /// The sub-requirement goals in dictionary-slot order.
    pub(super) goals: Vec<SortGoal>,
    /// Where [`candidate_provider_sub_goals`]' half begins in `goals`. The index
    /// [`slot_pin_at`]'s `chain_index` is relative to — NOT the layout's `spec_len`,
    /// see the type's own doc.
    pub(super) provider_half_start: usize,
}

/// The PROVIDER half of [`dict_sub_goals`]: the impl sort's dictionary chain FOR THE
/// PROVISION BEING DISPATCHED (proposal 066 §7 — its `requires` plus that provision's
/// `:- goals`), instantiated at the substitution matching its head against the goal —
/// the conditional evidence the provision's member bodies read.
///
/// WI-869 laid this out per CARRIER — every provision's conditions — and left a
/// sibling provision's slots `Unavailable` by a strictness mask. A member backs only its
/// own provision (§7.3), so a dispatch through `goal_spec` reaches a member of
/// `goal_spec`'s block or an operation outside every block, and this chain is exactly
/// the frame either one reads.
pub(super) fn candidate_provider_sub_goals(
    kb: &mut KnowledgeBase,
    impl_sort: Symbol,
    impl_subst: &[(Symbol, Value)],
    goal_spec: Symbol,
) -> Vec<SortGoal> {
    let chain = provider_dispatch_chain(kb, impl_sort, goal_spec);
    instantiate_provider_entries(kb, &chain, impl_subst)
}

/// Proposal 066 §7 — the ALTERNATIVE clauses of `impl_sort`'s provision of `goal_spec`,
/// each instantiated like [`candidate_provider_sub_goals`]: `Some(groups)` when the
/// carrier provides the spec through two or more written clauses, all conditioned, and
/// the dispatch holds iff ONE group resolves. `None` when there are no alternatives to
/// decide — one clause (its conditions are the layout's own slots), or an unconditioned
/// clause among them, which holds outright.
///
/// Alternatives contribute no SLOT (no body reads them — §7.5 refuses a `where` block on
/// such a spec), so they are decided here and not laid out. WI-869 laid every clause's
/// conditions into one chain and demanded all of them: the conjunction WI-1033 had
/// already measured wrong for the entailment check, still wrong at the dispatch.
pub(super) fn alternative_condition_goals(
    kb: &mut KnowledgeBase,
    impl_sort: Symbol,
    impl_subst: &[(Symbol, Value)],
    goal_spec: Symbol,
) -> Option<Vec<Vec<SortGoal>>> {
    let clauses = kb.provides_clause_count(impl_sort, goal_spec) as usize;
    if clauses < 2 {
        return None;
    }
    // A clause with no condition makes the provision hold outright. Asked of the clause
    // record, not as `conditioned groups < clause count`: two clauses writing the SAME
    // conditions are one entry in the count and two groups below, so beside an
    // unconditioned clause the difference was zero and the outright clause was dropped
    // (found by /code-review, WI-20260925-P5G39, whose load check reads the same
    // predicate — the two must agree on which clauses a provision has).
    if kb.provides_unconditioned_clause(impl_sort, goal_spec) {
        return None;
    }
    let spec_canon = kb.canonical_sort_sym(goal_spec);
    let conditional: Vec<Vec<ProvisionCondition>> = provision_conditions(kb, impl_sort)
        .into_iter()
        .filter(|g| kb.canonical_sort_sym(g.provided) == spec_canon)
        .map(|g| g.conditions)
        .collect();
    let base = direct_requires_chain_rc(kb, impl_sort);
    let mut groups = Vec::with_capacity(conditional.len());
    for conditions in conditional {
        let mut entries: Vec<RequiresEntry> = Vec::with_capacity(conditions.len());
        for condition in &conditions {
            // A condition restating a sort-level `requires` is already a slot.
            if let Some(entry) = condition_requires_entry(kb, impl_sort, condition, &base) {
                entries.push(entry);
            }
        }
        groups.push(instantiate_provider_entries(kb, &entries, impl_subst));
    }
    Some(groups)
}

/// A provider chain's entries as the sub-goals a dispatch resolves, at `impl_subst` —
/// shared by the laid-out half and the alternatives, so one decoding serves both.
pub(super) fn instantiate_provider_entries(
    kb: &mut KnowledgeBase,
    chain: &[RequiresEntry],
    impl_subst: &[(Symbol, Value)],
) -> Vec<SortGoal> {
    // The resolver's impl-side template: σ keyed by SYMBOL, since these entries' values
    // reference the impl's OWN parameters (see [`provider_requires_subgoals`] for the
    // by-name keying the spec half needs instead).
    requires_chain_goals(kb, chain, &|kb, v| {
        let named = sigma_subst_type(kb, v, impl_subst);
        row_tails_at(kb, &named, impl_subst)
    })
}

/// `v` with each row tail that is a provider's row parameter replaced by the row
/// `impl_subst` binds the parameter to, the row rebuilt flat: its labels beside the bound
/// row's, its tail the bound row's own. A row's tail is the parameter's VARIABLE in a clause
/// (`node_occurrence::type_in_clause_canon`), which [`sigma_subst_type`] — reading names —
/// passes by: `requires Mark[T = (A) -> A @ {R}]` on a provider the lookup bound at `R =
/// {}` was asked at `@ {?R}`, which no provision at a closed row answers (MEASURED). The
/// lookup binds a row parameter only where it stands at a row's tail
/// ([`match_candidate_rows`]), so a variable of one met anywhere else is not one of these.
fn row_tails_at(kb: &mut KnowledgeBase, v: &Value, impl_subst: &[(Symbol, Value)]) -> Value {
    let mut tails = Substitution::new();
    let mut bound: Vec<TermId> = Vec::new();
    for var in kb.collect_vars(v) {
        let Some(param) = kb.type_param_of_canonical_var(var) else {
            continue;
        };
        if let Some((_, row)) = impl_subst.iter().find(|(k, _)| *k == param) {
            tails.bind_value(kb, var, row.clone());
            bound.push(kb.alloc(Term::Var(Var::Global(var))));
        }
    }
    if bound.is_empty() {
        return v.clone();
    }
    let none = Substitution::new();
    rewrite_type_leaves(kb, v, &|kb, node| {
        if !matches!(type_head(kb, node), TypeHead::EffectsRows) {
            return None;
        }
        let (_, written_tails, _) = decompose_effect_row_raw(kb, &none, node)?;
        if !written_tails.iter().any(|t| bound.contains(t)) {
            return None;
        }
        // Read through `tails`, a bound tail is the row it is bound to.
        let (present, rest, absent) = decompose_effect_row_raw(kb, &tails, node)?;
        Some(row_type_from_parts(kb, &present, &absent, &rest))
    })
    .unwrap_or_else(|| v.clone())
}
