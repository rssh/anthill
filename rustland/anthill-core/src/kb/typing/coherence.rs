//! Load-time provider checks: requires entailment, eq/neq exclusivity, provider
//! operations, coherence groups and binding agreement.

use super::*;

/// WI-429: end-of-load formation validation for STORED `RigidTypeProjection`
/// terms. The typer validates a projection where it ELIMINATES one (op
/// signatures, call sites, let annotations — `resolve_rigid_projection`), but
/// a projection stored in a position the typer never eliminates (an entity
/// FIELD type, a fact / constraint / rule type slot) previously loaded
/// SILENTLY — a typo'd member (`MemStore.Kye`) or a bare-spec subject
/// (`Storage.Key` outside the sort) sat in the KB as a malformed type. The
/// loader records every formation (`kb.rigid_projection_formations`, with
/// source spans); this sweep re-runs the eliminator's own
/// `resolve_rigid_projection` on each — requires/provides info is complete by
/// this point in the load pipeline — and surfaces any rejection as a
/// load-blocking error. Valid outcomes (`Grounded` / `Neutral`) pass; the
/// sweep validates formation only and stores nothing, so a projection in an
/// eliminated position is at worst validated twice with the same verdict.
pub fn validate_rigid_projection_formations(
    kb: &mut KnowledgeBase,
) -> Vec<crate::kb::load::LoadError> {
    let formations = std::mem::take(&mut kb.rigid_projection_formations);
    let mut errors = Vec::new();
    let mut seen: HashSet<TermId> = HashSet::new();
    for (tid, source_span) in formations {
        // One hash-consed projection can be formed at many sites; one verdict
        // suffices (the first formation's span reports it).
        if !seen.insert(tid) {
            continue;
        }
        let TypeExtractor::RigidTypeProjection {
            sort,
            subject,
            member,
        } = extract_type(kb, &TermIdView(tid))
        else {
            unreachable!(
                "rigid_projection_formations holds a non-RigidTypeProjection term \
                 — loader recording bug"
            );
        };
        let ctx = TypeErrorContext::EntityField {
            entity: sort,
            field: member,
        };
        let span = Some(Span::new(source_span.start(), source_span.end()));
        if let Err(te) = resolve_rigid_projection(kb, sort, &subject, member, &ctx, span) {
            errors.push(te.to_load_error(kb));
        }
    }
    errors
}

/// WI-20260925-P5G39 (058 §3.10) — the ASSUMPTIONS a provision of the carrier is checked
/// under: `roots` — the carrier's sort-level `requires` and one clause's conditions — and
/// everything their specs' `requires` chains make of them.
///
/// `provides Spec[C] :- G…` claims `Spec` only where `G…` holds, and a sort-level
/// `requires` conditions EVERY provision of the carrier (its dictionaries all carry it),
/// so each is what a generic body's `requires` already is: `Candidate::Assumption`.
///
/// GROUND ONES TOO, deliberately. A second /code-review pass read `sort Cell requires
/// Lo[T = Cell]` beside `provides Hi[T = Cell]` (with `Hi requires Lo[T = T]`) as
/// CIRCULAR and had ground entries refused rather than assumed; MEASURED, that refused
/// `provides Hi[T = Cell] :- Lo[T = Cell]` — a provision whose requirement IS its written
/// condition — and every sort with an unprovided ground `requires`, through its derived
/// `Eq`, which the old check loaded. It is not unsound either way: such a provision is
/// claimed only where `Lo[Cell]` holds, i.e. VACUOUSLY, and a USE of it is refused at the
/// call site because nothing supplies `Lo[Cell]` (pinned by
/// `a_ground_requirement_is_assumed_and_its_use_is_refused`).
///
/// Each root is composed into the carrier's own terms through its own bindings —
/// `build_requires_tree` seeded from the entry, as `op_scoped_defer_location` builds an
/// operation's half.
///
/// CLOSED, because an assumption answers a goal only by COVER — the resolver's FromScope
/// lookup — and a condition implies more than it says: `Ord[A]` implies `WeakOrd[A]` (a
/// conversion), hence `Eq[A]`, `PartialOrd[A]` and `PartialEq[A]`. The resolver's own
/// through-a-slot step (`scope_chain_cover`) walks the same tree to answer a sub-goal, but
/// it runs only once no entry covers and only under σ at depth; spelling the closure out
/// here makes every implied entry a direct cover. The PAIRING survives
/// the composition: `Big[X = P, Y = Q] requires Small[X = X, Y = Y]` yields `Small[X = P,
/// Y = Q]` and not `Small[X = Q, Y = P]` (`a_permuted_inner_condition_is_not_entailed`).
fn closed_under_requires(kb: &mut KnowledgeBase, roots: Vec<RequiresEntry>) -> Vec<RequiresEntry> {
    // The roots FIRST, as a prefix: for the sort level that is the carrier's direct
    // chain in order — the frame an operation body of the carrier sees, which is what a
    // named slot's position (`NamedRequirementSlot::slot`) indexes.
    let mut closed = roots.clone();
    for root in &roots {
        let child_subst = build_child_subst_map(kb, root);
        let mut visited: Vec<Symbol> = Vec::new();
        let tree = build_requires_tree(kb, root.required_sort, &child_subst, &mut visited);
        closed.extend(flatten_requires_tree(&tree));
    }
    closed
}

/// WI-20260925-P5G39 — the carrier as its provision check reads it: at its OWN type
/// parameters, each RIGID, with what its sort-level `requires` lets every clause assume.
/// Built once per CARRIER: a carrier makes many provisions, and each mint is fresh
/// variables and terms.
///
/// A provision is checked for every instantiation of its carrier at once, so the
/// carrier's parameters are universally quantified — skolems, which unify with nothing
/// but themselves. With no σ the resolver matched a goal element head-only and read a
/// bare parameter as a wildcard: `Eq[T = Pair.A]` unified the open `A` with
/// `SortedSet`'s head `Eq[T = SortedSet[T, O]]`, "chose" `SortedSet`, and failed inside
/// it. Under σ a rigid element matches only a VARIABLE head (a generic witness,
/// `provides Mon[T = E]`) or an assumption, and a scope entry covers a goal only on
/// σ-class agreement ([`requires_entry_covers_goal`]'s σ mode).
struct CarrierAtOwnParams {
    /// Each parameter's canonical variable bridged to a fresh rigid ([`rigid_bridge`]), as
    /// an operation body of the carrier holds them. The bridge is what makes a written
    /// `Pair.A` RIGID rather than merely present: without it the element classifies as an
    /// unbound global, which the impl-param matcher accepts WITHOUT RECORDING (WI-507's
    /// sibling wildcard), so a generic witness's own conditions were instantiated at its
    /// raw parameter.
    param_rigids: Vec<(VarId, TermId)>,
    /// `C[P = C.P, …]` — the carrier APPLIED to its own parameters, which is what a bare
    /// `C` in the provision's own head denotes (`provides Eq[Pair]` is about `Pair[A = A,
    /// B = B]`). Spelled out because the resolver reads a bare `C` as saying NOTHING about
    /// the parameters: the provision match then records none of them, and a NAMED slot
    /// (`requires O: WeakOrd[T]`) — a parameter too (§4.7) — reads as a head that forgot
    /// `O = O`, which is refused (MEASURED: an entity sort declaring a named slot failed
    /// its derived `Eq`). The self-application is threaded by the match's self-provides
    /// arm, as a call's `Tagged[T = String, O = ByLength]` is. `None` for a carrier with
    /// no parameter, where a bare `C` is the whole type.
    ///
    /// WHY HERE AND NOT IN THE RESOLVER: what a bare parametric carrier denotes depends on
    /// where it is written. In a signature it leaves the parameters universally quantified
    /// — a named slot there is ERASED (WI-1094) and refusing it is right — while in the
    /// carrier's own provision it is the carrier at its own parameters. Only the check
    /// knows which reading it is asking.
    ///
    /// The named slot's sub-goal is then answered by the ASSUMPTION covering it — the
    /// sort-level `O: WeakOrd[T]`, through the scope lookup — and not bound to a frame
    /// position: the binder reaches `carried_slot` as the parameter's canonical variable,
    /// not as the rigid, so it reads as unspoken and the scope answers. That is the whole
    /// of what a load verdict asks (is the slot satisfiable here), and nothing is emitted
    /// from this tree. The assumptions' prefix IS the body's frame (the direct chain, in
    /// order), so a change that routes this binder through `own_named_frame_slot` — which
    /// indexes the frame by the slot's position — would find the slot where it looks;
    /// `a_named_slot_on_a_parametric_carrier…` is the row that would say otherwise.
    applied: Option<TermId>,
    /// The carrier's sort-level `requires`, closed ([`closed_under_requires`]) — every
    /// clause's assumptions start here, since a sort-level `requires` conditions every
    /// clause.
    sort_level: Vec<RequiresEntry>,
}

impl CarrierAtOwnParams {
    /// `Err(param)`: the carrier declares `param` with no published canonical variable
    /// (WI-954's divergence — a dotted `sort Inner.T = ?` written in a sort registers `T`
    /// on the sort while defining it elsewhere). Asked BEFORE reading the parameters,
    /// whose reader asserts on exactly that and would otherwise turn a program the load
    /// has already refused (proposal 059 R3 refuses the spelling in a secondary entry)
    /// into a crash; the caller reports it instead.
    fn of(kb: &mut KnowledgeBase, carrier: Symbol) -> Result<Self, Symbol> {
        if let Some(&unpublished) = kb
            .type_param_syms_of(carrier)
            .iter()
            .find(|p| kb.canonical_type_param_var(**p).is_none())
        {
            return Err(unpublished);
        }
        let pairs = sort_type_params_as_pairs(kb, carrier);
        let params = param_pairs_as_vars(kb, &pairs);
        let rigidify = rigidify_op_type_params(kb, &params);
        let param_rigids = rigid_bridge(&rigidify, &params);
        // Keyed by the DECLARED parameter symbol, as the loader's own self-application
        // (`domain_self_type`) keys it; the value is the parameter's reference, which
        // renders by name in a refusal where its canonical variable would print `?`.
        let applied = (!params.is_empty()).then(|| {
            let bindings: Vec<(Symbol, TermId)> = params
                .iter()
                .map(|(param, _)| (*param, kb.make_sort_ref(*param)))
                .collect();
            let base = kb.make_sort_ref(carrier);
            kb.make_parameterized_type(base, &bindings)
        });
        // The memoized tree's subtrees are already composed into the carrier's terms, so
        // they are read, not rebuilt: the direct entries first (the frame prefix, see
        // [`closed_under_requires`]), their closure after.
        let tree = requires_tree(kb, carrier);
        let mut sort_level: Vec<RequiresEntry> = tree.iter().map(|n| n.entry.clone()).collect();
        for node in tree.iter() {
            sort_level.extend(flatten_requires_tree(&node.sub_requires));
        }
        Ok(CarrierAtOwnParams {
            param_rigids,
            applied,
            sort_level,
        })
    }
}

/// [`CarrierAtOwnParams::applied`] for every BARE reference to the carrier in `goal`'s
/// bindings, at any depth (`List[T = Pair]` is a list of `Pair`s at `Pair`'s own
/// parameters too) — [`rewrite_bare_carrier_refs`].
fn goal_at_own_params(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    carrier: Symbol,
    applied: TermId,
) -> SortGoal {
    let carrier_canon = kb.canonical_sort_sym(carrier);
    let bindings = goal
        .bindings
        .iter()
        .map(|(k, v)| {
            // Every hash-consed part of the binding by the one rule; a binding that holds
            // a value has its spine rebuilt around the answers ([`try_rewrite_type_terms`]).
            let at_own = try_rewrite_type_terms(kb, v, &|kb, part| {
                Some(rewrite_bare_carrier_refs(kb, part, carrier_canon, &|_, _| applied))
            })
            .expect("a rewrite that declines no part answers for the whole");
            (*k, at_own)
        })
        .collect();
    SortGoal {
        spec_sort: goal.spec_sort,
        bindings,
        carrier: goal.carrier.clone(),
        left_open: goal.left_open.clone(),
    }
}

/// `t` with every BARE reference to the carrier `carrier_canon`, at any depth, replaced by
/// `replace(kb, reference)` — [`goal_at_own_params`]'s leaf set. A `SortView` wrapper is kept
/// WHOLE: its `pos_args[0]` is the view's BASE, not a type argument, and rewriting it would
/// leave a wrapper `unwrap_spec_view` no longer reads.
fn rewrite_bare_carrier_refs(
    kb: &mut KnowledgeBase,
    t: TermId,
    carrier_canon: Symbol,
    replace: &impl Fn(&mut KnowledgeBase, TermId) -> TermId,
) -> TermId {
    rewrite_term_leaves(kb, t, &|kb, leaf| {
        if let Term::Fn { functor, .. } = kb.get_term(leaf) {
            if is_sort_view_functor(kb, *functor) {
                return Some(leaf);
            }
        }
        extract_sort_ref_sym(kb, &TermIdView(leaf))
            .filter(|s| kb.canonical_sort_sym(*s) == carrier_canon)?;
        Some(replace(kb, leaf))
    })
}

/// WI-20260925-P5G39 — one clause of a provision, and what it lets the check assume.
struct ClauseScope {
    /// The clause's `:- goals`, as written (empty for the unconditioned clause).
    conditions: Vec<ProvisionCondition>,
    /// The carrier's sort-level assumptions, then this clause's conditions, closed
    /// ([`closed_under_requires`]).
    assumptions: Vec<RequiresEntry>,
}

/// WI-20260925-P5G39 — one provision's resolution context: the carrier at its own
/// parameters, and its clauses — each an ALTERNATIVE (066 §7), so the required goal must
/// hold under EVERY one, because each is a way for the provision to hold.
struct ProvisionScope {
    own: Rc<CarrierAtOwnParams>,
    clauses: Vec<ClauseScope>,
}

impl ProvisionScope {
    /// `Err` names the carrier and spec of a condition with no readable spec head. The
    /// loader refuses that at a `provides … :-` clause and asserts no fact, but a
    /// `ProvidesConditionInfo` fact can also be WRITTEN, and its decoder checks only the
    /// `provided` head (found by /code-review: a written one panicked the load).
    fn of(
        kb: &mut KnowledgeBase,
        own: Rc<CarrierAtOwnParams>,
        carrier: Symbol,
        spec: Symbol,
    ) -> Result<Self, crate::kb::load::LoadError> {
        // Keyed exactly as the resolver keys a provision's clauses at a dispatch
        // (`alternative_condition_goals`, `provider_dict_chain`): by carrier and provided
        // spec.
        let mut written: Vec<Vec<ProvisionCondition>> = provision_conditions(kb, carrier)
            .into_iter()
            .filter(|g| same_sort_canonical(kb, g.provided, spec))
            .map(|g| g.conditions)
            .collect();
        // A clause with no condition makes the provision hold OUTRIGHT, beside any
        // conditioned one — the dispatch reads it so — so it is checked assuming nothing
        // beyond the sort level. Without it, `provides Big[T = Box]` written beside
        // `provides Big[T = Box] :- Cond[B]` was checked only under `Cond[B]`, and adding
        // the conditioned clause turned a refusal into a load.
        if written.is_empty() || kb.provides_unconditioned_clause(carrier, spec) {
            written.push(Vec::new());
        }
        let mut clauses = Vec::with_capacity(written.len());
        for conditions in written {
            let mut roots: Vec<RequiresEntry> = Vec::with_capacity(conditions.len());
            for written in &conditions {
                // WI-20261130-C77F3 — a slot condition (`O: Ord[T]`) is assumed AS ONE: it
                // answers a goal of `Ord[T]` (what holds) and the goal of the same slot, and no
                // plain condition answers that slot's goal (`requires_entry_covers_goal`). Read
                // as a plain `Ord[T]`, it let `:- Ord[T]` entail an inner `:- O: Ord[T]`
                // (MEASURED, review).
                let supply = match written {
                    ProvisionCondition::Spec(_) => SupplySource::Required,
                    &ProvisionCondition::AtSlot { slot, .. } => SupplySource::SlotWitness { slot },
                };
                let condition = written.spec();
                let Some(required_sort) = spec_base_functor(kb, condition) else {
                    return Err(crate::kb::load::LoadError::Other {
                        message: format!(
                            "a condition of `{} provides {}` has no readable spec head, so \
                             the provision's contract cannot be checked under it",
                            kb.qualified_name_of(carrier),
                            kb.qualified_name_of(spec),
                        ),
                    });
                };
                let entry = RequiresEntry {
                    required_sort,
                    spec: condition.clone(),
                    // A `provides … :- goals` tail is an INBOUND obligation on whoever
                    // wants the provision, not a conversion the spec supplies.
                    supply,
                    binder: None,
                };
                roots.push(entry);
            }
            let mut assumptions = own.sort_level.clone();
            assumptions.extend(closed_under_requires(kb, roots));
            // WI-20261013-50ZMN — AS WHAT HOLDS, NOT AS WHO HOLDS IT. Two requirements of
            // the carrier under two names (`requires Plus: Mon[T]`, `requires Times:
            // Mon[T]`) are two dictionaries, and a search that would hand one of them on
            // is refused for having no way to say which (`resolve_inner`'s scope lookup).
            // Here nothing is handed on: an assumption is a fact the clause may use, and
            // either of the two is that fact. So the names are left out, and the two are
            // one assumption written twice. The positions are the frame's all the same.
            for assumed in &mut assumptions {
                assumed.binder = None;
            }
            clauses.push(ClauseScope {
                conditions,
                assumptions,
            });
        }
        Ok(ProvisionScope { own, clauses })
    }
}

/// What a body written in a spec owes when it is entered through a dictionary of one of its
/// providers ([`spec_body_supply`]).
pub(crate) enum SpecBodySupply {
    /// The operation is no such body, its `requires` are not the provision's, or the provider
    /// writes its own member: the dictionary places nothing for it.
    Nothing,
    /// The body's own slots, by name, each resolved at the provider's own parameters. A
    /// `FromScope` leaf names an entry of the provider's frame chain, which is the dictionary's
    /// provider half from its first slot ([`DictLayout::slots_for`]).
    Slots(Vec<(Symbol, ResolvedRequiresNode)>),
    /// The provision owes a requirement nothing answers here, said in a sentence. The load
    /// refuses such a provision where it is written, so a dictionary of it is not entered.
    Refused(String),
}

/// The requirements of `op`, a body written in its spec whose `requires` are the provision's
/// ([`spec_body_requires_are_the_provisions`]), for the provision `provider` makes of that spec:
/// at the provision's binding and at `provider`'s own parameters, under what the provision's
/// frame holds — the slots of its dictionary's provider half. `Point provides PartialOrd[Point]`
/// writing only `compare` takes `PartialOrd.gt`'s body, whose `requires WeakOrd[T]` is
/// `WeakOrd[T = Point]` here; a `Cell[E]` providing it under `:- WeakOrd[E]` answers
/// `WeakOrd[T = Cell[E]]` through that condition's slot.
///
/// Not laid out in the dictionary (see [`spec_body_requirements_of_row`]): the body's frame is
/// built from the dictionary when the body is entered, and read off the provision, never off
/// the arguments of the call (proposal 073 §6.3).
pub(crate) fn spec_body_supply(kb: &mut KnowledgeBase, op: Symbol, provider: Symbol) -> SpecBodySupply {
    if !spec_body_requires_are_the_provisions(kb, op) {
        return SpecBodySupply::Nothing;
    }
    let Some(spec) = defaulted_spec_op_parent(kb, op) else {
        return SpecBodySupply::Nothing;
    };
    if same_sort_canonical(kb, spec, provider) || resolve_op_target(kb, provider, op).ok() != Some(op) {
        return SpecBodySupply::Nothing;
    }
    let refused = |kb: &KnowledgeBase, why: String| {
        SpecBodySupply::Refused(format!(
            "`{}` provides `{}` and takes `{}`'s body, {why}",
            kb.qualified_name_of(provider),
            kb.qualified_name_of(spec),
            kb.qualified_name_of(op),
        ))
    };
    let spec_canon = kb.canonical_sort_sym(spec);
    // Several clauses of one provision at one head (alternative conditions, 066 §7) are one
    // provision here: the body's requirement is read at the head they share.
    let mut rows: Vec<ProvidesRow> = Vec::new();
    for row in provides_rows_of_provider(kb, provider) {
        if kb.canonical_sort_sym(row.spec_base) == spec_canon
            && !rows.iter().any(|r| {
                crate::kb::term_view::views_structurally_equal(kb, &r.spec_view, &row.spec_view)
            })
        {
            rows.push(row);
        }
    }
    let [row] = rows.as_slice() else {
        return refused(
            kb,
            format!("and provides it by {} clauses: which one the dictionary holds is not read", rows.len()),
        );
    };
    let Some(bound) = spec_body_requirements_of_row(kb, row)
        .into_iter()
        .find(|b| b.member == op)
    else {
        return SpecBodySupply::Nothing;
    };
    if !bound.unfixed.is_empty() {
        return refused(kb, "and leaves a parameter its `requires` names unwritten".to_string());
    }
    let chain = op_dict_entries(kb, op);
    let names = chain.names(kb);
    let op_names: Vec<Symbol> = names[chain.sort_len().min(names.len())..].to_vec();
    if op_names.len() != bound.entries.len() {
        return refused(
            kb,
            format!(
                "whose {} requirement(s) its frame names {} slot(s) for",
                bound.entries.len(),
                op_names.len()
            ),
        );
    }
    let own = match CarrierAtOwnParams::of(kb, provider) {
        Ok(own) => own,
        Err(param) => {
            return refused(
                kb,
                format!("and `{}` has no published variable", kb.qualified_name_of(param)),
            )
        }
    };
    let key = provision_layout_key(kb, provider, Some(spec));
    let frame: Vec<RequiresEntry> = provider_dict_chain(kb, provider, key).to_vec();
    let no_call = Substitution::new();
    let sigma = SigmaCtx {
        subst: &no_call,
        param_rigids: &own.param_rigids,
    };
    let scope = ResolutionScope {
        available_requires: &frame,
        sigma: Some(&sigma),
        pin: None,
        sub_goal_requires: &[],
    };
    let mut slots = Vec::with_capacity(op_names.len());
    for (entry, name) in bound.entries.iter().zip(op_names) {
        let goals = requires_chain_goals(kb, std::slice::from_ref(entry), &|_, v| v.clone());
        let [goal] = goals.as_slice() else {
            return refused(kb, format!("whose `{}` reads as no one goal", render_requires_entry(kb, entry)));
        };
        let goal = match own.applied {
            Some(applied) => goal_at_own_params(kb, goal, provider, applied),
            None => goal.clone(),
        };
        match resolve_within_provider(kb, &goal, &scope, provider).0 {
            ResolutionResult::Resolved(tree) => slots.push((name, tree)),
            _ => {
                return refused(
                    kb,
                    format!("and nothing answers its `{}` there", render_requires_entry(kb, entry)),
                )
            }
        }
    }
    SpecBodySupply::Slots(slots)
}

/// WI-20260925-P5G39 — [`CarrierAtOwnParams`] for `carrier`, built once; `None` when it
/// cannot be built, which is REPORTED the first time and only then, naming the carrier's
/// declaration.
fn carrier_at_own_params(
    kb: &mut KnowledgeBase,
    cache: &mut HashMap<Symbol, Option<Rc<CarrierAtOwnParams>>>,
    errors: &mut Vec<crate::kb::load::LoadError>,
    carrier: Symbol,
) -> Option<Rc<CarrierAtOwnParams>> {
    let key = kb.canonical_sort_sym(carrier);
    if let Some(hit) = cache.get(&key) {
        return hit.clone();
    }
    let built = match CarrierAtOwnParams::of(kb, carrier) {
        Ok(own) => Some(Rc::new(own)),
        Err(param) => {
            errors.push(crate::kb::load::LoadError::Other {
                message: format!(
                    "`{}` declares `{}` as a type parameter, but no variable was published \
                     for it, so the contracts of its provisions cannot be checked at its own \
                     parameters (WI-954)",
                    kb.qualified_name_of(carrier),
                    kb.qualified_name_of(param),
                ),
            });
            None
        }
    };
    cache.insert(key, built.clone());
    built
}

/// The clause a refusal is about, when the provision has more than one to choose from.
fn clause_of(kb: &KnowledgeBase, clause: &ClauseScope) -> crate::kb::load::ProvisionClause {
    use crate::kb::load::ProvisionClause;
    if clause.conditions.is_empty() {
        return ProvisionClause::Unconditioned;
    }
    let rendered: Vec<String> = clause
        .conditions
        .iter()
        .map(|condition| {
            let c = condition.spec();
            let spec = match spec_base_functor(kb, c) {
                Some(required_sort) => render_requires_entry(
                    kb,
                    &RequiresEntry {
                        required_sort,
                        spec: c.clone(),
                        supply: SupplySource::Required,
                        binder: None,
                    },
                ),
                // Unreachable here: `ProvisionScope::of` refused such a clause.
                None => format_precondition_clause(kb, c),
            };
            match condition {
                ProvisionCondition::Spec(_) => spec,
                ProvisionCondition::AtSlot { slot, .. } => {
                    format!("{}: {spec}", short_name_of(kb.local_name_of(*slot)))
                }
            }
        })
        .collect();
    ProvisionClause::Conditioned(rendered.join(", "))
}

/// WI-343/WI-356 — provider-side requires coverage. For every provision
/// `X provides Spec[σ]`, each spec-level `requires` of `Spec`, **instantiated at the
/// provision's bindings σ**, must itself hold. An unsatisfied requirement means the
/// provision is unsound: `X` is declared to provide `Spec`, yet `Spec`'s contract (its
/// `requires`) does not hold at `X`'s bindings.
///
/// Binding-precise and transitive where the representation allows it (WI-356).
/// `provider_requires_subgoals` substitutes σ into each `requires R[…]` clause (σ keyed
/// by short *name* — see there). Each goal is then RESOLVED — through the canonical
/// resolver, binding-precise (a provider satisfying `R` at the *wrong* bindings fails)
/// AND transitive (the resolver recurses into `R`'s own `requires`). `Ord[T=Int] requires
/// Eq[T]` is checked as `Eq[T=Int]`. The carrier's parameters are its OWN, and
/// WI-20260925-P5G39 resolves under exactly what the provision may assume about them —
/// its clause's conditions and the sort-level chain, closed ([`closed_under_requires`]) —
/// with the parameters rigid ([`CarrierAtOwnParams`]). For EVERY clause of the provision
/// the goal must resolve, because each clause is a way for the provision to hold.
///
/// WITNESS-LOCALLY (058 §3.8, [`resolve_within_provider`]): the goal is a slot of the
/// carrier's OWN dictionary, and a dictionary resolves a sub-goal its provider itself
/// provides to that provider's provision. Two coexisting bundles (`ByFst`, `BySnd`, each
/// `provides WeakOrd[Duet[A, B]]` beside `provides Ord[Duet[A, B]]`) otherwise TIE on the
/// `WeakOrd` goal of each one's `Ord`.
///
/// WI-20260925-4ZZKZ — FOR EVERY GOAL, the ones σ leaves abstract included. Those used to
/// fall back to v0's base-level existence check ("some sort named in the provision
/// provides `R`", at ANY bindings), justified by two stdlib realities — the shorthand
/// `requires Ring[F]` dropping `F`→`Ring.T`, and `FiniteCollection requires Iterable[C =
/// C]` at `List` holding only through `Stream`. MEASURED under P5G39's route: neither
/// survives (the bare stdlib's precise and loose verdicts agree on every such goal). What
/// the fallback still admitted was unsound: `WTop provides Top[T = Wrap[E = E]]` with no
/// `Base[T = Wrap[E]]` anywhere loaded because `Wrap` provides `Base` at `Int64`, and the
/// absence then reached every dictionary built for it as a spec-half slot recorded absent.
///
/// A resolution that fails in the PROVIDER half of the carrier's own provision of the
/// required spec ([`unentailed_condition`]) is WI-1033's `ProvisionConditionsTooWeak`: the
/// carrier DOES provide it, only under a written condition this clause does not entail,
/// which the refusal names. Any other failure is `UnsatisfiedProviderRequires`, whose
/// [`requirement_failure_of`] says which kind — no provider, a tie, a cycle, a provider
/// that refuses the goal, or a goal beneath the chosen provider (a requirement reaching
/// the carrier nested, `Small[Seq[Box]]`, fails at `Box`'s condition beneath `Seq`). A
/// provision with several clauses names the one the requirement fails under.
///
/// The `EffectsRuntime` kind-anchor (synthesized from `effects E = ?`) is
/// skipped: it is satisfied structurally by the effect-row machinery, never
/// by a carrier `fact`.
///
/// WI-20261011-A3NND — WHICH PROVISIONS: the ones no seal holds as checked, or all of
/// them — `checked_provisions` (its module doc) decides, and says what holds the
/// narrowed run to the full one. A row asserted BELOW this call in a load is that
/// load's [`check_provider_requires_since`].
pub fn check_provider_requires(kb: &mut KnowledgeBase) -> ProvisionCheck {
    let rows = rows_a_run_reads(kb);
    let check = check_provisions_from(kb, rows.first_slot, rows.why);
    count_rows_checked(check.rows_read);
    // A run that read every row has nothing to be compared with, and is not counted as
    // one the oracle judged.
    if rows.first_slot > 0 && provision_oracle_on() {
        // After the narrowed run has ended, and aside: it counts no row.
        let every = check_provisions_from(kb, 0, rows.why);
        provision_oracle_verdict(kb, &rows, &check.errors, &every.errors);
    }
    check
}

/// [`check_provider_requires`] for the provisions asserted since the KB held
/// `first_slot` clauses — the rows a pass BELOW that check derived, which no run of it
/// in this load has read. `eq_derive::run` is such a pass: MEASURED, the eight `NonEq`
/// provisions it derives for the standard library's composites that reach a `Float`
/// were first checked by whichever load came NEXT, and by none when no load did.
pub(crate) fn check_provider_requires_since(kb: &mut KnowledgeBase, first_slot: usize) -> ProvisionCheck {
    let check = check_provisions_from(kb, first_slot, WhyTheseRows::DerivedBelowTheCheck);
    count_rows_checked(check.rows_read);
    check
}

fn check_provisions_from(
    kb: &mut KnowledgeBase,
    first_slot: usize,
    why: WhyTheseRows,
) -> ProvisionCheck {
    let open = OpenGoalCount::begin();
    let (errors, rows_read) = provision_requirement_errors(kb, first_slot);
    let open_goals = open.end();
    ProvisionCheck {
        held: errors.is_empty() && open_goals == 0,
        errors,
        rows_read,
        open_goals,
        first_slot,
        why,
    }
}

/// The check proper, over the provision rows in a rule slot at or above `first_slot`.
fn provision_requirement_errors(
    kb: &mut KnowledgeBase,
    first_slot: usize,
) -> (Vec<crate::kb::load::LoadError>, usize) {
    use crate::kb::load::LoadError;

    // Snapshot each provision before the requires walk, which mutates `kb`
    // (`provider_requires_subgoals` allocates substituted terms).
    struct Provision {
        carrier: Symbol,
        spec: Symbol,
        /// σ — the spec's type-param **short name** → the provision's
        /// binding value (`"F" → Float`). Keyed by short name, not symbol:
        /// the stdlib shorthand `requires Eq[T]` stores the requires-binding
        /// value as the *required* spec's own param (`Eq.T`), linked to the
        /// enclosing param only by the shared short name, so a symbol-keyed
        /// σ would never reach it. Each value on the carrier the view holds it on.
        sigma: SmallVec<[(String, Value); 2]>,
        /// WI-1110 — the row this provision was decoded from, kept so a refusal can ask
        /// [`KnowledgeBase::derived_provision_origin_of`] whether the author wrote it.
        /// The relocation this ticket performs routes obligations through DERIVED rows —
        /// `Half` writes `provides Ord[T = Half]` and is refused about `WeakOrd` — so
        /// without it every such message names a clause that is not in the source. WI-1109
        /// added the provenance channel for exactly this wording one check over
        /// (`check_provider_operations`); this is its second reader.
        rid: crate::kb::RuleId,
        /// The members of a third sort the provision binds, with what their frames read at
        /// its bindings ([`bound_member_requirements_of_row`]), and the bodies in the spec it
        /// takes, with their `requires` there ([`spec_body_requirements_of_row`]) — owed as
        /// the spec's `requires` is.
        members: Vec<BoundMemberRequirements>,
    }
    let mut provisions: Vec<Provision> = Vec::new();
    let rows: Vec<ProvidesRow> = provides_rows_from(kb, first_slot).collect();
    let rows_read = rows.len();
    for row in rows {
        let spec_base = row.spec_base;
        // A spec whose contract asks for itself at a larger type is refused where it is
        // declared, and its contract is asked of no provision: no resolution of it ends.
        if growing_self_requirement(kb, spec_base).is_some() {
            continue;
        }
        let spec_qn = kb.qualified_name_of(spec_base).to_string();
        let mut sigma: SmallVec<[(String, Value); 2]> = SmallVec::new();
        // The view's RAW arguments, not `row.bindings`: σ takes its positionals too.
        let view = &row.spec_view;
        if let ViewHead::Functor {
            functor,
            pos_arity,
            ..
        } = view.head(kb)
        {
            // Named bindings (`F = Float`, `C = List[T]`).
            for (k, v) in view_named_children(kb, view) {
                if is_type_param_binding(kb, k, &spec_qn) {
                    sigma.push((kb.local_name_of(k).to_string(), v));
                }
            }
            // Positional bindings (`VectorSpace[Vec3, Float]`): `unwrap_spec_view`
            // keeps only named args, so the view's positionals are paired here, by the
            // language's rule — `KnowledgeBase::positional_param_slots`: the next param no
            // named binding took. A `SortView` wrapper carries the spec base in
            // `pos_args[0]`; a bare parameterized term does not.
            //
            // WI-20260923-N3W68 (#9) — this was the THIRD copy of that fill, and the one
            // that TRUNCATED: a `zip` against the free params dropped a positional past them
            // without a word, where its siblings refuse (`goal_from_op_requires_entry`) or
            // keep the entry as written (`normalize_op_requires_entry`). A positional with
            // no slot is now one of two things, neither of them a binding: the WI-407
            // CARRIER slot of a spec with no parameters (`NonMonotonicStore[FileStore]` —
            // the only shape a census found reaching here), or an over-application the
            // loader REFUSES where it is written (`sort_inst_to_value`, the op-contract
            // gate in `convert_term`). The `SortView` test was also the dotless
            // `ends_with("SortView")`; it is [`is_sort_view_functor`] now.
            let skip = if is_sort_view_functor(kb, functor) { 1 } else { 0 };
            if pos_arity > skip {
                let declared = kb.type_params_of_sort(spec_base);
                let slots = KnowledgeBase::positional_param_slots(
                    &declared,
                    |d| sigma.iter().any(|(n, _)| n == d),
                    pos_arity - skip,
                );
                for (at, slot) in (skip..pos_arity).zip(slots) {
                    // No slot: the carrier slot of a parameterless spec, or an over-application
                    // the loader has ALREADY REPORTED for this very load — the refused
                    // provision is still in the relation when this pass runs, so the two
                    // cannot be told apart here, and neither is a binding.
                    if let Some(i) = slot {
                        let val = view.pos_arg(kb, at).expect("pos_arg within arity");
                        sigma.push((declared[i].clone(), view_item_value(&val)));
                    }
                }
            }
        }
        let mut members = bound_member_requirements_of_row(kb, &row);
        members.extend(spec_body_requirements_of_row(kb, &row));
        provisions.push(Provision {
            carrier: row.provider,
            spec: spec_base,
            sigma,
            rid: row.rid,
            members,
        });
    }

    let mut errors = Vec::new();
    // WI-20260925-P5G39 — per carrier, see [`carrier_at_own_params`].
    let mut own_params: HashMap<Symbol, Option<Rc<CarrierAtOwnParams>>> = HashMap::new();
    for p in &provisions {
        // WI-1110 — A CONVERSION OWES NOTHING HERE, and the obligation is not waived but
        // RELOCATED. `Ord provides WeakOrd[T = T]` is a spec's `provides`: it says an
        // `Ord[T]` dictionary yields a `WeakOrd[T]` one, and asking whether `Ord`
        // provides `WeakOrd`'s own `requires Eq[T]` is the wrong question — `Ord` is a
        // spec, it provides nothing and never will. The obligation belongs to whatever
        // CARRIER eventually provides `Ord`, and it gets there through the chain: the
        // conversion is a chain entry of `Ord` ([`self_supplied_entries`]), so
        // `Int64 provides Ord` is checked for `WeakOrd[Int64]`, which the DERIVED row
        // `Int64 provides WeakOrd` answers — and that row is itself a provision this
        // same loop then checks for `Eq[Int64]` and `PartialOrd[Int64]`.
        //
        // THIS REPLACES WI-1109's `forwarded_to_requires`, which relocated the same
        // obligation to the forwarder's own `requires` — and so needed `Ord` to restate
        // `requires Eq[T]` / `requires PartialOrd[T]` for a floor it does not itself
        // constrain. DRIVEN: deleting those two clauses with the old escape in place
        // fails the stdlib load with two `UnsatisfiedProviderRequires`; with this skip
        // they are no longer needed and the carrier is still asked. BOTH relocated
        // obligations are driven, and they need two fixtures rather than one:
        // `an_ord_carrier_still_owes_eq` measures `PartialOrd` (its carrier is a TOTAL
        // composite, so `eq_derive` has already paid its `Eq` — the test's own doc says
        // so and forbids repairing it to `Eq`), and `a_parametric_ord_carrier_owes_eq`
        // measures `Eq` on a PARAMETRIC composite, which `eq_derive` does not classify.
        if is_conversion_edge_named(kb, p.carrier, p.spec, &p.sigma) {
            continue;
        }
        // WI-20260925-P5G39 — what this provision may assume, built on its FIRST goal: most
        // provisions have none (a spec with no `requires`), and building it mints the
        // carrier's rigids and composes a chain per condition. `Some(None)`: it could not be
        // built, and why has been reported where that was found — each goal then goes
        // unresolved.
        let mut scope_of_provision: Option<Option<ProvisionScope>> = None;
        // The spec's `requires` at σ, then each bound member's frame: the call the binding
        // stands for is typed at the provision (073 §6.3), so what it passes is owed here.
        let mut goals: Vec<(SortGoal, Option<&BoundMemberRequirements>)> =
            provider_requires_subgoals(kb, p.spec, &p.sigma, &[])
                .into_iter()
                .map(|g| (g, None))
                .collect();
        for bound in &p.members {
            // A member whose parameters the provision does not fix, or fixes twice, owes its
            // requirements at no one type: refused as such, and its goals not asked.
            let unfit = if let Some((param, first, second)) = &bound.conflicting {
                Some(crate::kb::load::RequirementFailure::MemberParamTwice {
                    param: kb.qualified_name_of(*param).to_string(),
                    first: declared_type_display(kb, first),
                    second: declared_type_display(kb, second),
                })
            } else if !bound.unfixed.is_empty() {
                let goal = bound
                    .entries
                    .iter()
                    .find(|e| bound.unfixed.iter().any(|&u| value_names_param(kb, &e.spec, u)))
                    .map(|e| render_requires_entry(kb, e))
                    .unwrap_or_default();
                Some(crate::kb::load::RequirementFailure::UnfixedMemberParams {
                    goal,
                    params: bound
                        .unfixed
                        .iter()
                        .map(|&u| kb.qualified_name_of(u).to_string())
                        .collect(),
                })
            } else {
                None
            };
            if let Some(failure) = unfit {
                let required = bound.entries.first().map_or(p.spec, |e| e.required_sort);
                errors.push(LoadError::UnsatisfiedMemberRequires {
                    carrier: kb.qualified_name_of(p.carrier).to_string(),
                    spec: kb.qualified_name_of(p.spec).to_string(),
                    op: bound.op.clone(),
                    member: kb.qualified_name_of(bound.member).to_string(),
                    spec_body: bound.spec_body,
                    required: kb.qualified_name_of(required).to_string(),
                    clause: None,
                    failure,
                });
                continue;
            }
            for g in requires_chain_goals(kb, &bound.entries, &|_, v| v.clone()) {
                goals.push((g, Some(bound)));
            }
        }
        for (goal, member) in goals {
            let required = goal.spec_sort;
            // WI-1110: `derived_from` is `Some(origin)` when the row is one this load
            // DERIVED, so the message can stop attributing a `provides` clause to an
            // author who wrote a different one.
            let derived_from = |kb: &KnowledgeBase| {
                kb.derived_provision_origin_of(p.rid)
                    .map(|o| kb.qualified_name_of(o).to_string())
            };
            if scope_of_provision.is_none() {
                let built = carrier_at_own_params(kb, &mut own_params, &mut errors, p.carrier)
                    .and_then(|own| match ProvisionScope::of(kb, own, p.carrier, p.spec) {
                        Ok(ps) => Some(ps),
                        Err(refusal) => {
                            errors.push(refusal);
                            None
                        }
                    });
                scope_of_provision = Some(built);
            }
            let Some(Some(ps)) = &scope_of_provision else {
                continue;
            };
            let goal = match ps.own.applied {
                Some(applied) => goal_at_own_params(kb, &goal, p.carrier, applied),
                None => goal,
            };
            // No call site, so nothing to chase: the whole σ context is the rigid bridge.
            let no_call = Substitution::new();
            let sigma = SigmaCtx {
                subst: &no_call,
                param_rigids: &ps.own.param_rigids,
            };
            let several = ps.clauses.len() > 1;
            for clause in &ps.clauses {
                let scope = ResolutionScope {
                    available_requires: &clause.assumptions,
                    sigma: Some(&sigma),
                    // A DECLARATION is being validated: no call site, so no selection.
                    pin: None,
                    // The assumptions are CLOSED ([`closed_under_requires`]): the
                    // resolver's through-a-slot step, which still runs over them for a
                    // sub-goal no entry covers, cannot find what they lack.
                    sub_goal_requires: &[],
                };
                let (failure, top) = match resolve_within_provider(kb, &goal, &scope, p.carrier) {
                    (ResolutionResult::Resolved(_), _) => continue,
                    failed => failed,
                };
                if let Some(bound) = member {
                    let clause = several.then(|| clause_of(kb, clause));
                    errors.push(LoadError::UnsatisfiedMemberRequires {
                        carrier: kb.qualified_name_of(p.carrier).to_string(),
                        spec: kb.qualified_name_of(p.spec).to_string(),
                        op: bound.op.clone(),
                        member: kb.qualified_name_of(bound.member).to_string(),
                        spec_body: bound.spec_body,
                        required: kb.qualified_name_of(required).to_string(),
                        clause,
                        failure: requirement_failure_of(
                            kb,
                            &failure,
                            top.as_ref(),
                            &goal,
                            p.carrier,
                            p.spec,
                        ),
                    });
                    break;
                }
                let unentailed = unentailed_condition(kb, &failure, top.as_ref(), p.carrier);
                // The open slots' account, where it is why: not beside a parameter of the
                // PROVIDED spec the provision leaves unwritten, whose repair comes first.
                let apart = match unentailed {
                    None if spec_params_named_in(kb, &goal, p.spec).is_empty() => {
                        OpenSlotsNamedApart::of(kb, &goal)
                    }
                    _ => None,
                };
                let clause = several.then(|| clause_of(kb, clause));
                errors.push(match unentailed {
                    Some(unentailed) => LoadError::ProvisionConditionsTooWeak {
                        carrier: kb.qualified_name_of(p.carrier).to_string(),
                        spec: kb.qualified_name_of(p.spec).to_string(),
                        required: kb.qualified_name_of(required).to_string(),
                        unentailed,
                        derived_from: derived_from(kb),
                        clause,
                    },
                    None => LoadError::UnsatisfiedProviderRequires {
                        carrier: kb.qualified_name_of(p.carrier).to_string(),
                        spec: kb.qualified_name_of(p.spec).to_string(),
                        required: kb.qualified_name_of(required).to_string(),
                        derived_from: derived_from(kb),
                        clause,
                        failure: match apart {
                            Some(apart) => crate::kb::load::RequirementFailure::OpenSlotsNamedApart {
                                account: apart.account(),
                            },
                            None => requirement_failure_of(
                                kb,
                                &failure,
                                top.as_ref(),
                                &goal,
                                p.carrier,
                                p.spec,
                            ),
                        },
                    },
                });
                // One report per requirement: a second clause failing the same goal
                // repeats the same repair.
                break;
            }
        }
    }
    (errors, rows_read)
}

/// WI-1033 — the condition a `ProvisionConditionsTooWeak` names, when the failure is one:
/// the resolver CHOSE the carrier's own provision of the required spec, and a goal of its
/// PROVIDER half — the provision's own conditions, which this clause does not entail —
/// found nothing. Named as the resolver instantiated it, not as the innermost goal it
/// forwarded: for `provides Lo[T = Cell] :- Lawful[T = Seq[E = A]]` that innermost goal
/// is `Lawful[T = Cell.A]`, two levels below anything the author wrote. A provision decided
/// among ALTERNATIVE clauses lays no condition out as a slot; there the resolver's own
/// account (the innermost goal) is the one there is.
///
/// READ OFF THE RESOLUTION THAT FAILED ([`TopFailure`]). WI-20260925-P5G39 re-derived it —
/// collected and ranked the candidates again and re-resolved the provider half with a
/// plain `resolve` — and /code-review found both halves of that able to disagree with the
/// resolution that actually ran: no locality, no slot pins, no named-slot rung, and no
/// SPEC half, whose failure (the carrier's OTHER provision breaking its own contract) then
/// fell through and was blamed on this provision's conditions.
fn unentailed_condition(
    kb: &KnowledgeBase,
    failure: &ResolutionResult,
    top: Option<&TopFailure>,
    carrier: Symbol,
) -> Option<String> {
    let top = top.filter(|t| same_sort_canonical(kb, t.provider, carrier))?;
    match (failure, &top.at) {
        (
            ResolutionResult::NoMatch { .. } | ResolutionResult::Undecided { .. },
            FailedAt::Slot {
                goal,
                provider_half: true,
            },
        ) => Some(match goal.carrier.as_ref().filter(|c| c.at_slot) {
            // WI-20261130-C77F3 — a slot condition, written as one: `O: Ord[T = …]`.
            Some(c) => format!("{}: {}", short_name_of(kb.local_name_of(c.sort)), format_goal(kb, goal)),
            None => format_goal(kb, goal),
        }),
        (
            ResolutionResult::NoMatch { goal_text, .. } | ResolutionResult::Undecided { goal_text, .. },
            FailedAt::Alternatives,
        ) => {
            Some(goal_text.clone())
        }
        _ => None,
    }
}

/// The parameters of `spec` that `goal`'s bindings still name anywhere — what a provision
/// that omitted them leaves open (the loader writes an omitted binding as the spec's own
/// parameter), qualified.
fn spec_params_named_in(kb: &KnowledgeBase, goal: &SortGoal, spec: Symbol) -> Vec<String> {
    // Through the view: a bare name — a reference, the nullary application, an unresolved
    // identifier — is one leaf on any carrier, and every application is walked.
    fn walk<V: TermView>(kb: &KnowledgeBase, t: &V, own: &[String], out: &mut Vec<String>) {
        if let Some(s) = view_ref_symbol(kb, t) {
            let qn = kb.qualified_name_of(s);
            if own.iter().any(|p| p == qn) && !out.iter().any(|o| o == qn) {
                out.push(qn.to_string());
            }
            return;
        }
        if let ViewHead::Functor { pos_arity, .. } = t.head(kb) {
            view_any_child(kb, t, pos_arity, |c| {
                walk(kb, c, own, out);
                false
            });
        }
    }
    let own: Vec<String> = kb
        .type_param_syms_of(spec)
        .iter()
        .map(|p| kb.qualified_name_of(*p).to_string())
        .collect();
    let mut out = Vec::new();
    for (_, v) in &goal.bindings {
        walk(kb, v, &own, &mut out);
    }
    out
}

/// Is `goal` about `carrier` — does one of its bindings name the carrier (bare or
/// applied)? Then a provision ON the carrier is the repair a missing provider asks for.
fn goal_is_about(kb: &KnowledgeBase, goal: &SortGoal, carrier: Symbol) -> bool {
    goal.bindings.iter().any(|(_, v)| {
        unwrap_spec_view_value(kb, v)
            .map(|(base, _)| base)
            .or_else(|| extract_sort_ref_sym(kb, v))
            .is_some_and(|s| same_sort_canonical(kb, s, carrier))
    })
}

/// WI-20260925-4ZZKZ — the resolver's failure as the refusal reports it, classified by
/// WHERE it happened ([`TopFailure`]). No provider chosen: the goal's own `NoMatch` is the
/// plain absence, its own tie names the candidates. A provider chosen: it refused the goal
/// itself (a named slot its carrier's type leaves unanswerable — the hint says which), or a
/// goal beneath it failed, named as that goal. A cycle is a cycle wherever it closes.
fn requirement_failure_of(
    kb: &KnowledgeBase,
    failure: &ResolutionResult,
    top: Option<&TopFailure>,
    goal: &SortGoal,
    carrier: Symbol,
    spec: Symbol,
) -> crate::kb::load::RequirementFailure {
    use crate::kb::load::RequirementFailure;
    // An omission first: whatever else failed, a goal the provision left open cannot be
    // answered by adding a provider, and every other wording would say it could.
    let unwritten = spec_params_named_in(kb, goal, spec);
    if !unwritten.is_empty() {
        return RequirementFailure::Unwritten {
            goal: format_goal_as_written(kb, goal),
            params: unwritten,
        };
    }
    match (failure, top) {
        (ResolutionResult::Cyclic { path, .. }, _) => {
            RequirementFailure::Cyclic { path: path.clone() }
        }
        (
            ResolutionResult::NoMatch { hint, .. } | ResolutionResult::Undecided { hint, .. },
            Some(TopFailure {
                provider,
                at: FailedAt::Refused,
            }),
        ) => RequirementFailure::Refused {
            provider: kb.qualified_name_of(*provider).to_string(),
            hint: hint.clone(),
        },
        // A type the requirement names has a `requires` nothing answers: no provider was
        // chosen for it, and the resolver's account names the type. Read as `Below`, it said
        // "its provider `rc.Cat` was chosen", and `wi_v69ps_s3b_type_value_made_from_the_type_
        // test::the_refusal_names_a_provider_of_the_requirement_as_its_repair` fails (MEASURED).
        (
            ResolutionResult::NoMatch { hint, .. } | ResolutionResult::Undecided { hint, .. },
            Some(TopFailure {
                at: FailedAt::OfType { goal: required },
                ..
            }),
        ) => RequirementFailure::OfType {
            goal: format_goal(kb, required),
            detail: hint.clone(),
        },
        (
            ResolutionResult::NoMatch { goal_text, .. }
            | ResolutionResult::Undecided { goal_text, .. }
            | ResolutionResult::Ambiguous { goal_text, .. },
            Some(TopFailure { provider, .. }),
        ) => RequirementFailure::Below {
            provider: kb.qualified_name_of(*provider).to_string(),
            goal: goal_text.clone(),
            // The goal beneath is named above, so a `NoMatch`'s own account is the detail.
            detail: match failure {
                ResolutionResult::NoMatch { hint, .. } | ResolutionResult::Undecided { hint, .. } => {
                    hint.clone()
                }
                other => describe_resolution_failure(kb, other),
            },
        },
        // The requirement named as the provision's own bindings wrote it: one written
        // through a type alias is led by the alias. (An undecided goal — two requirements
        // of the scope that both answer it — is reported as it was while it was a `NoMatch`.)
        (ResolutionResult::NoMatch { .. } | ResolutionResult::Undecided { .. }, None) => {
            RequirementFailure::NoProvider {
                goal: format_goal_as_written(kb, goal),
                about_carrier: goal_is_about(kb, goal, carrier),
            }
        }
        (ResolutionResult::Ambiguous { goal_text, tie, .. }, None) => {
            RequirementFailure::Ambiguous {
                goal: goal_text.clone(),
                candidates: tie_candidate_names(kb, tie),
            }
        }
        (ResolutionResult::Resolved(_), _) => {
            unreachable!("requirement_failure_of is asked only of a failed resolution")
        }
    }
}

/// WI-658: `Eq` ⊥ `NonEq` — a carrier must not provide BOTH the lawful
/// (reflexive) `Eq` and the witnessed non-reflexive `NonEq`. Walk the
/// `SortProvidesInfo` facts, group by canonical carrier, and flag any carrier
/// seen providing both. OPT-IN by construction: a carrier providing neither, or
/// only one, is untouched — the check does nothing without a `NonEq` (or `Eq`)
/// declaration to contradict. The error list is sorted by carrier name so the
/// diagnostic order is deterministic.
///
/// WI-658 / WI-664 — grouping is by the carrier's canonical BASE sort symbol,
/// which for the CONCRETE carriers in play (`Float`; the WI-664 composites `Point`
/// / … derived from `SortProvidesInfo` facts whose `sort_ref` is a nullary carrier
/// name) IS the full carrier — so a user `provides Eq[Point]` and the derived
/// `NonEq[Point]` group together and the conflict fires.
///
/// WI-20260919-9KYPA — A CONDITIONAL PAIR IS NOT A CONTRADICTION, and that is now
/// reachable rather than hypothetical. `eq_derive` derives BOTH halves for a parametric
/// carrier — `Eq[List] :- Eq[T]` and `NonEq[List] :- NonEq[T]` — and they do not
/// contradict: they hold at DIFFERENT arguments (`List[T = Int64]` lawful,
/// `List[T = Float]` partial), which is the whole point of deriving them. Grouping by
/// base symbol alone would read that pair as `List` claiming both, and refuse every
/// parametric carrier in the stdlib. So the conflict now needs an UNCONDITIONAL claim on
/// at least one side: an unconditional `Eq` asserts lawfulness at every argument, which
/// any `NonEq` contradicts, and symmetrically. Both-conditional is admitted.
///
/// That is the exact shape the older LIMITATION note here predicted and it is worth
/// saying how this differs from the remedy it prescribed ("key on the SPEC's
/// carrier-binding value, NOT `sort_ref`"). No row is per-INSTANTIATION even now: a
/// derived conditional row still spells the bare base in `sort_ref` and puts the
/// argument dependence in its `:- NonEq[T]` conditions, so the binding-aware key would
/// have nothing to separate. Reading the CONDITIONS is what separates them.
///
/// Its resolution is deliberately coarse — "does this spec have any condition clause at
/// this carrier", not "are the two sides' conditions complementary". For the derived
/// pairs they always are, by construction (one is the mirror of the other). A carrier
/// mixing an unconditional clause with a conditional one for the SAME spec would read as
/// conditional and escape; nothing writes that today, and refusing it needs the clause-
/// level accounting `provides_clause_count` would have to be made exact for first.
pub fn check_eq_noneq_exclusive(kb: &mut KnowledgeBase) -> Vec<crate::kb::load::LoadError> {
    use crate::kb::load::LoadError;
    let (Some(eq_sym), Some(noneq_sym)) = (
        kb.try_resolve_symbol("anthill.prelude.Eq"),
        kb.try_resolve_symbol("anthill.prelude.NonEq"),
    ) else {
        // No NonEq spec loaded ⇒ nothing can conflict.
        return Vec::new();
    };
    let eq_canon = kb.canonical_sort_sym(eq_sym);
    let noneq_canon = kb.canonical_sort_sym(noneq_sym);

    // canonical carrier symbol → the providers of its `Eq` rows, and of its `NonEq` rows.
    type Providers = SmallVec<[Symbol; 1]>;
    let mut seen: std::collections::HashMap<Symbol, (Providers, Providers)> =
        std::collections::HashMap::new();
    for row in provides_rows(kb) {
        let spec_canon = kb.canonical_sort_sym(row.spec_base);
        if spec_canon != eq_canon && spec_canon != noneq_canon {
            continue;
        }
        // AT THE CARRIER THE ROW IS ABOUT (WI-20261126-DHB0C): its provider's own values, or the
        // sort a witness's binding names. Keyed by provider, a witness's `Eq[T = Other]` was
        // `W`'s, so a composite with a `Float` field that witnessed another sort's `Eq` was
        // refused once it derived its own `NonEq`, "`W` provides both" (MEASURED), while the
        // witness's claim about `Other` was judged at no carrier at all. A witness binding no
        // sort (a tuple) is about a former, whose `NonEq` is its components' and no row.
        let carrier = if provision_is_own(kb, row.spec_base, row.provider, &row.spec_view) {
            Some(row.provider)
        } else {
            sort_carrier(kb, row.spec_base)
                .type_vars
                .first()
                .and_then(|&tv| provision_binding_value_at_param(kb, tv, &row.spec_view))
                .and_then(|bound| spec_view_base(kb, &bound))
                .filter(|&base| kb.has_kind(base, crate::intern::SymbolKind::Sort))
        };
        let Some(carrier) = carrier else {
            continue;
        };
        let entry = seen.entry(kb.canonical_sort_sym(carrier)).or_default();
        let side = if spec_canon == eq_canon { &mut entry.0 } else { &mut entry.1 };
        if !side.contains(&row.provider) {
            side.push(row.provider);
        }
    }

    // WI-20260919-9KYPA — both sides present is no longer the whole test; at least one
    // must be UNCONDITIONAL — its provider's provision of the spec with no condition clause
    // (the coarse reading above). Asked only of the carriers that hold both, so the
    // `provision_conditions` scan (a per-functor fact walk) costs nothing on the
    // overwhelming majority that hold one or neither.
    let outright = |kb: &KnowledgeBase, providers: &Providers, spec: Symbol| {
        providers.iter().any(|&p| !provision_is_conditional(kb, p, spec))
    };
    let mut conflicts: Vec<String> = seen
        .into_iter()
        .filter(|(_, (eqs, noneqs))| !eqs.is_empty() && !noneqs.is_empty())
        .filter(|(_, (eqs, noneqs))| {
            outright(kb, eqs, eq_canon) || outright(kb, noneqs, noneq_canon)
        })
        .map(|(carrier, _)| kb.qualified_name_of(carrier).to_string())
        .collect();
    conflicts.sort();
    conflicts.dedup();
    conflicts
        .into_iter()
        .map(|carrier| LoadError::IncompatibleEqNonEq { carrier })
        .collect()
}

/// The part of the key `ty` that does not provide `Eq` where each ABSTRACT part of it does
/// ([`is_abstract_key_part`]), or `None` where `ty` provides it. `Eq` at an abstract part is
/// the best case for it: a key with no `Eq` even then has none whatever the part is bound
/// to, so it is refused where it is written, and the rest of the key is judged here. A tuple provides `Eq` when each of its components' types does,
/// and the unit always: a tuple has no sort to carry a provision, so it is read by its
/// components, and the first that does not is the part. Any other type is the part itself
/// when [`eq_holds_at`] says no.
///
/// `operation` is the operation the key is written in, whose frame the judgment assumes
/// ([`KeyAtRigidParts::assumed`]).
fn unlawful_eq_part(
    kb: &mut KnowledgeBase,
    eq_sym: Symbol,
    ty: &Value,
    operation: Option<Symbol>,
) -> Option<Value> {
    if let Some(fields) = schema_fields(kb, ty) {
        // A tuple whose `PartialEq` is written has no derived `Eq`: it is judged whole, as a
        // sort with a written equality is, lawful only where `Eq` is written beside it.
        // Asked of the resolver at the tuple itself: [`eq_holds_at`] reads a key's tuples by
        // this function, and would ask it again.
        if tuple_equality_is_written(kb, ty) {
            let lawful = matches!(resolve_spec_at(kb, eq_sym, ty), Some(ResolutionResult::Resolved(_)));
            return (!lawful).then(|| ty.clone());
        }
        return fields
            .iter()
            .find_map(|(_, field)| unlawful_eq_part(kb, eq_sym, field, operation));
    }
    if is_abstract_key_part(kb, ty) || eq_holds_at(kb, eq_sym, ty, operation) {
        return None;
    }
    Some(ty.clone())
}

/// Is `part` of a key abstract — a type parameter, a type variable, a projection that stays
/// neutral? A key's projections are read before it is judged ([`read_projection_key`]), so
/// a projection still in it is one nothing fixes.
fn is_abstract_key_part(kb: &KnowledgeBase, part: &Value) -> bool {
    match extract_type(kb, part) {
        TypeExtractor::ExprCarried { .. }
        | TypeExtractor::RigidTypeProjection { .. }
        | TypeExtractor::TypeVar(_)
        | TypeExtractor::FlexVar { .. }
        | TypeExtractor::Skolem { .. } => true,
        TypeExtractor::SortRef(s) => is_sort_param_symbol(kb, s),
        _ => false,
    }
}

/// Does `ty`, no tuple, provide `Eq` where each of its abstract parts does? It is asked the
/// goal `Eq[T = ty]` through the canonical instance resolver, the one
/// `spec_resolves_at_bindings` runs for a field's declared spec, so an unconditional
/// provision (`Int64`, a composite whose fields are all lawful) and a conditional one
/// (`Eq[List] :- Eq[T]`) are answered by one question, the conditional one at `ty`'s own
/// argument. A type with an abstract part is asked it at [`KeyAtRigidParts`], under what
/// that assumes: `Pair[A = F, B = Int64]` provides it, through `Pair`'s conditions `Eq[A]`
/// (assumed) and `Eq[B]` (`Int64`'s), and `Pair[A = F, B = Float]` does not.
///
/// A TIE between two providers is an `Eq` the type has: which one a call dispatches to is
/// that call's question, and a call that requires `Eq` there reports the tie, naming both.
fn eq_holds_at(
    kb: &mut KnowledgeBase,
    eq_sym: Symbol,
    ty: &Value,
    operation: Option<Symbol>,
) -> bool {
    let result = match KeyAtRigidParts::of(kb, eq_sym, ty, operation) {
        None => resolve_spec_at(kb, eq_sym, ty),
        Some(at) => {
            // No call site, so nothing to chase: the whole σ context is the rigid bridge.
            let no_call = Substitution::new();
            let sigma = SigmaCtx {
                subst: &no_call,
                param_rigids: &at.param_rigids,
            };
            let scope = ResolutionScope {
                available_requires: &at.assumed,
                sigma: Some(&sigma),
                pin: None,
                // The assumptions are closed ([`closed_under_requires`]).
                sub_goal_requires: &[],
            };
            spec_goal_at(kb, eq_sym, &at.key).map(|goal| resolve(kb, &goal, &scope))
        }
    };
    matches!(
        result,
        Some(ResolutionResult::Resolved(_) | ResolutionResult::Ambiguous { .. })
    )
}

/// A key with its abstract parts ([`is_abstract_key_part`]) made RIGID, and what its
/// judgment assumes about them, as a provision's contract is checked at its carrier's own
/// parameters ([`CarrierAtOwnParams`]): resolved under σ, a rigid matches only itself and
/// an assumption covers a goal only at its own rigid. Assumed with no σ, `Eq[T = F]` would
/// cover `Eq[T = Float]` too ([`requires_entry_covers_goal`]'s coarse mode).
///
/// A TUPLE NESTED IN THE KEY whose components provide `Eq` ([`unlawful_eq_part`]) is such a
/// part too, `Eq` assumed at it: a tuple has no sort to carry a provision, so the resolver,
/// asked a condition at one (`List`'s `Eq[T = (a: Int64, b: Int64)]`), finds none. A nested
/// tuple whose components do not is left as it is, and fails a condition that reaches it;
/// one no condition reaches does not decide the key.
struct KeyAtRigidParts {
    /// The key, each distinct part a rigid of its own.
    key: Value,
    /// Each type parameter among the parts, its canonical variable bridged to its rigid, so
    /// a requirement written over the parameter is about the rigid.
    param_rigids: Vec<(VarId, TermId)>,
    /// `Eq` at each rigid, the frame of the operation the key is written in — its sort's
    /// chain under the provision whose block holds it, then its own `requires` — and what
    /// the declaration of each parameter among the parts requires, closed under `requires`.
    /// A declaration's requirements are assumed as every other check of it assumes them:
    /// under `requires Ord[T = F]`, `Box[T = F]` provides `Eq` where `Box provides Eq :-
    /// Ord[T]`, `F` the operation's parameter or its sort's.
    assumed: Vec<RequiresEntry>,
}

impl KeyAtRigidParts {
    /// `None` where `ty` has no such part.
    fn of(
        kb: &mut KnowledgeBase,
        eq_sym: Symbol,
        ty: &Value,
        operation: Option<Symbol>,
    ) -> Option<Self> {
        let t_param = *kb.type_param_syms_of(eq_sym).first()?;
        // Each distinct part, the type parameter it is where it is one, and its rigid. One
        // parameter is one part however it is spelled — its name or its variable.
        let parts: std::cell::RefCell<Vec<(Value, Option<Symbol>, TermId)>> =
            std::cell::RefCell::new(Vec::new());
        let key = rewrite_type_leaves(kb, ty, &|kb, part| {
            if schema_fields(kb, part).is_some() {
                if unlawful_eq_part(kb, eq_sym, part, operation).is_some() {
                    return None;
                }
            } else if !is_abstract_key_part(kb, part) {
                return None;
            }
            let param = param_of_key_part(kb, part);
            let met = parts
                .borrow()
                .iter()
                .find(|(p, pp, _)| match (param, pp) {
                    (Some(param), Some(pp)) => param == *pp,
                    (None, None) => views_structurally_equal(kb, p, part),
                    _ => false,
                })
                .map(|(_, _, rigid)| *rigid);
            let rigid = met.unwrap_or_else(|| {
                let rigid = fresh_rigid_named(kb, param.unwrap_or(t_param));
                parts.borrow_mut().push((part.clone(), param, rigid));
                rigid
            });
            Some(Value::term(rigid))
        })?;
        let mut roots = Vec::new();
        let mut param_rigids = Vec::new();
        // The declarations whose requirements are in `roots` already.
        let mut owners: Vec<Symbol> = Vec::new();
        if let Some(op) = operation {
            roots.extend(op_dict_entries(kb, op).entries().iter().cloned());
            owners.push(op);
            owners.extend(impl_parent_of_op(kb, op));
        }
        for (_, param, rigid) in parts.into_inner() {
            let spec = sort_view_value(kb, eq_sym, [(t_param, Value::term(rigid))])
                .expect("a KB that holds `anthill.prelude.Eq` holds `anthill.reflect.SortView`");
            roots.push(RequiresEntry {
                required_sort: eq_sym,
                spec,
                supply: SupplySource::Required,
                binder: None,
            });
            let Some(param) = param else { continue };
            // A parameter with no canonical variable (WI-954's, refused at its declaration)
            // or no scope assumes less, never more: what it would assume is not read, and
            // the key is refused rather than passed.
            if let Some(vid) = type_param_global_var(kb, param) {
                param_rigids.push((vid, rigid));
            }
            let Some(owner) = kb.symbols.declaring_scope(param).map(|s| s.owner()) else {
                continue;
            };
            if owners.contains(&owner) {
                continue;
            }
            owners.push(owner);
            if crate::kb::op_info::lookup_operation_info(kb, owner).is_some() {
                roots.extend(op_requires_chain_rc(kb, owner).iter().cloned());
            } else {
                roots.extend(direct_requires_chain_rc(kb, owner).iter().cloned());
            }
        }
        let mut assumed = closed_under_requires(kb, roots);
        // As what holds, not as who holds it ([`ProvisionScope::of`]): two requirements
        // under two names are one fact here.
        for entry in &mut assumed {
            entry.binder = None;
        }
        Some(KeyAtRigidParts {
            key,
            param_rigids,
            assumed,
        })
    }
}

/// The type parameter a key's abstract part is — by its name, or by its canonical
/// variable — or `None` for any other abstract part.
fn param_of_key_part(kb: &KnowledgeBase, part: &Value) -> Option<Symbol> {
    match part.head(kb) {
        ViewHead::Var(Var::Global(vid)) => kb.type_param_of_canonical_var(vid),
        _ => view_ref_symbol(kb, part).filter(|s| is_sort_param_symbol(kb, *s)),
    }
}

/// WI-20261102-7AB56 — the type a use-site key that holds a type projection stands for:
/// the key with its projections read. A projection that stays NEUTRAL — a member the
/// receiver's declared type leaves open (`x.E` over `x: Leaf`) or a bound leaves unfixed
/// (`P.Key` under `requires Storage[C = P]`) — stays in the key, an abstract part of it as a
/// type parameter is ([`unlawful_eq_part`]); `Err` says why a projection does not read
/// here.
///
/// An expression-carried projection's receiver is read as a parameter of the operation the
/// key is written in (`operation`), at its DECLARED type: the table the body check
/// discharges the signature's projections against, so `x.E` over `x: Leaf[E = Float]` is
/// `Float` here as it is there. A receiver that is no parameter — a binder of the body, a
/// key written outside an operation — has no type here, and is the `Err`. A rigid
/// projection (`P.Key`, `MemStore.Key`) names its declaration and reads through it with no
/// table. A reading is read again while it changes: a member may be a projection off a
/// sibling parameter (`x: Leaf[E = y.F]`) or a bound may fix it to another (`Key = Q.Key`),
/// and each reading takes one step. A chain that does not settle within [`KEY_READINGS`]
/// steps past the parameters is the `Err` too, never a pass: a chain without a cycle
/// passes through each parameter and each bound once, and a cycle is refused at the
/// declaration (`param_projection_cycle`).
fn read_projection_key(
    kb: &mut KnowledgeBase,
    key: &Value,
    operation: Option<Symbol>,
    op_params: &mut HashMap<Symbol, Option<HashMap<Symbol, Value>>>,
    (sort, param): (Symbol, Symbol),
) -> Result<Value, String> {
    let no_params = HashMap::new();
    let params = match operation {
        Some(op) => op_params
            .entry(op)
            .or_insert_with(|| {
                crate::kb::op_info::lookup_operation_info(kb, op)
                    .map(|info| info.params.into_iter().collect())
            })
            .as_ref()
            .ok_or_else(|| {
                format!(
                    "the signature of `{}` is not recorded",
                    kb.qualified_name_of(op)
                )
            })?,
        None => &no_params,
    };
    let ctx = TypeErrorContext::SortParameter { sort, param };
    // WI-20261103-95S43 — off a parameter typed by a type-var of the spec the operation is
    // declared in, the spec's own member, as the body reads it ([`own_carrier_member`]).
    let spec = operation.and_then(|op| impl_parent_sort_of_op(kb, op));
    let own_carrier = |kb: &mut KnowledgeBase, _: &Value, recv_ty: &Value, member: Symbol| {
        declared_own_carrier_member(kb, spec?, operation, recv_ty, member)
    };
    let discharge = Discharge {
        reading: Some(&own_carrier),
        ..Discharge::new(params, Receivers::Own(None), &ctx, None)
    };
    let mut read = key.clone();
    for _ in 0..params.len() + KEY_READINGS {
        let mut receivers = Vec::new();
        collect_projection_receivers(kb, &read, &mut receivers);
        if let Some(head) = receivers.iter().find(|r| !params.contains_key(r)) {
            let head = kb.local_name_of(*head);
            return Err(match operation {
                Some(op) => format!(
                    "its receiver `{head}` is no parameter of `{}`",
                    kb.qualified_name_of(op)
                ),
                None => format!("its receiver `{head}` is written outside an operation"),
            });
        }
        let next = discharge
            .eliminate(kb, &read)
            .map_err(|e| delta_failure_text(&e))?;
        if !value_contains_projection(kb, &next) || views_structurally_equal(kb, &next, &read) {
            return Ok(next);
        }
        read = next;
    }
    Err(format!(
        "it does not settle in {} readings: its projections read through one another",
        params.len() + KEY_READINGS
    ))
}

/// The readings [`read_projection_key`] takes past one per parameter, for the bounds a chain
/// reads through. Far past any chain a program writes; reaching it is refused, not passed.
const KEY_READINGS: usize = 32;

/// WI-644 / WI-835 — USE-SITE `requires Eq` enforcement. A parametric sort with a
/// `requires Eq[param]` clause (`Map requires Eq[T = K]`, `Set requires Eq[T]`),
/// instantiated with `param` bound to a type that does not provide `Eq`, is a load
/// error: `Map[K = Float]` (IEEE `nan != nan`), `Map[K = OpRef]` and `Set[T = Function[…]]`
/// (no equality at all) are refused; `Map[K = TotalFloat]`, `Map[K = Int64]` and
/// `Map[K = (Int64, Bool)]` load (kernel-language.md, the `=` paragraph).
///
/// POSITIVE: the bound type must provide `Eq` ([`eq_holds_at`]). It was negative — it
/// refused only a witnessed `NonEq` — while the resolver counted structural equality as a
/// universal `Eq` instance and a lawful composite derived no `Eq`; neither holds now (a
/// call requiring `Eq[T = OpRef]` is refused, and `eq_derive` derives `Eq` for a lawful
/// composite and `Eq[S] :- Eq[T]` for a parametric one), and the negative check let a key
/// with no equality at all load (user, 2026-10-26). An ABSTRACT part of the bound type — a
/// type parameter, a type variable, a projection nothing fixes — is not checked here; the
/// key is judged with `Eq` assumed there ([`unlawful_eq_part`]), the best case for the part,
/// so `Set[T = F]` and `Set[T = (a: F, b: Int64)]` load and `Set[T = (a: F, b: Float)]` and
/// `Set[T = Pair[A = F, B = Float]]`, lawful for no `F`, are refused (WI-20261103-SWPHB: a
/// key with an abstract part was skipped whole). What a call binds the part to is not
/// checked by this pass — non-scope (3): `k[F = Float]({1.5})` over `k[F](s: Set[T = F])`
/// writes no `Set[T = Float]`.
///
/// A PROJECTION is judged as the type it stands for (WI-20261102-7AB56,
/// [`read_projection_key`]): `Set[T = x.E]` at the member `x`'s declared type fixes —
/// refused over `x: Leaf[E = Float]`, loaded over `x: Leaf[E = Int64]` — and `P.Key` at what
/// the `requires` bounding `P` fixes. Where nothing fixes the member the projection is an
/// abstract part, as a type parameter is. Read as written, `x.E` was a ground type of its own
/// that provides nothing, so every such key was refused, and `P.Key` an abstract one, so
/// none was. A projection that does not read where the key is written — its receiver a
/// binder of the body, its member undeclared — is refused as not judged
/// ([`crate::kb::load::LoadError::KeyEqNotJudged`]).
///
/// SCOPE (WI-835) — EVERY written parameterized type instantiation, wherever the
/// type is written. The sites are recorded at the type LOWERINGS (see
/// [`crate::kb::ParameterizedSite`]) rather than gathered from a list of storage
/// positions here, so a new type position cannot silently escape by being added
/// elsewhere. MEASURED covered, each by its own probe and pinned by its own test:
/// an entity field; an operation PARAMETER and RETURN type; a `const`'s type; a
/// `sort S = …` alias; a body `let` annotation; a typed lambda binder; a binding
/// value inside a `requires` / `provides` clause, an operation's `requires` included
/// (WI-20260929-TJ3G4: lowered as a term, it recorded nothing); a key whose type holds a
/// value (`Buf[T = Float, N = 3]`); the positional spelling
/// `Map[Float, Int64]`; a DENOTED-bearing instantiation's non-denoted siblings
/// (`Map[K = Float, V = Buf[T = Int64, N = 3]]`); and any of those NESTED inside a
/// tuple, an arrow parameter, or another instantiation (`Map[K = Set[T = Float]]`
/// refuses on the INNER `Set`, at the inner base name's own span).
///
/// WI-644 shipped this scoped to ENTITY FIELDS only, which left the ticket's own
/// acceptance program (`operation m() -> Map[K = Float, V = Int64]`) loading clean;
/// that mismatch between "the data-STORAGE position" and "the positions a Float key
/// is actually written in" is what WI-835 closes. Enumerating positions is what
/// produced the mismatch, so the scope now rides on the producers instead — plural:
/// `type_expr_to_value`'s doc calls itself "the SOLE type lowering" and it is not,
/// which is how a spec clause's `Map[K = Float]` escaped a first cut of this.
///
/// Complements the op-USE dispatch discharge (WI-300 Tier B), which already rejects
/// CALLING an `Eq`-op over a Float-collection (`eq(a: Set[Float], …)`). Runs after
/// `eq_derive::run`, so a Float-composite's derived `NonEq` is visible — which is
/// also why the check is DEFERRED to here rather than run at the lowering.
///
/// Deliberate non-scope (documented, not silently dropped):
///
/// (1) A DIRECT `requires Eq` or `requires Hash` only, each judged at its own spec — a
/// container whose requirement is TRANSITIVE (`sort S requires Ord[T]`, and `Ord requires
/// Eq`) is not chased; the stdlib key containers require one directly (`Map` `Hash`,
/// `Set`/`Lattice`/`Ord` `Eq`).
///
/// (2) — closed. A tuple key whose unlawfulness is in a component (`Map[K = (a: Float)]`)
/// is refused: [`unlawful_eq_part`] reads a tuple by its components, and one nested in an
/// application is read so too ([`KeyAtRigidParts`]).
///
/// (3) A container type the author never WRITES — one the typer infers at a call
/// site — has no written instantiation to record; the declared signature it flows
/// into or out of is what carries the refusal.
///
/// (4) An operation's `ensures` clause, a `fact`'s bracket and a rule body are lowered as
/// terms, as an operation's `requires` is, and record no site: `ensures Holder[C = Map[K =
/// Float, V = Int64]]`, `fact Holder[C = Map[K = Float, V = Int64]]` and `rule r(?x) :-
/// known(Map[K = Float, V = Int64])` load (measured for WI-20260929-TJ3G4, which recorded
/// the brackets written as type arguments in an operation's `requires` alone).
///
/// (5) A projection off a binder of an operation's BODY (`let y = x`, a `match` arm's
/// binder) is refused as not judged: this pass has the operation's declared parameters and
/// not the body's scope — WI-20261103-BANCC.
pub(crate) fn check_use_site_requires_eq(
    kb: &mut KnowledgeBase,
    sites: &[crate::kb::ParameterizedSite],
) -> Vec<crate::kb::load::LoadError> {
    use crate::kb::load::LoadError;
    let Some(eq_sym) = kb.try_resolve_symbol("anthill.prelude.Eq") else {
        return Vec::new();
    };
    // A key is judged at each `Eq` or `Hash` clause its container writes, at that clause's
    // spec: `Map requires Hash[T = K]`, `Set requires Eq[T]`.
    let key_specs: Vec<Symbol> = std::iter::once(eq_sym)
        .chain(kb.try_resolve_symbol("anthill.prelude.Hash"))
        .map(|s| kb.canonical_sort_sym(s))
        .collect();

    // WI-20260831-V25N3: the sites arrive from the caller's single drain (see
    // `load_phase_inner`), not from a drain of this pass's own — the written-row-label
    // check reads the SAME batch, and whichever check drained would have left the other
    // seeing nothing.

    let mut errors = Vec::new();
    // Per SITE, not per (container, carrier) pair: two `Map[K = Float]`s in two
    // places are two things to fix, and collapsing them would drop a diagnostic.
    // The key carries the whole `SourceSpan` — byte offsets alone repeat ACROSS
    // FILES, so a span-only key would silently drop the second file's refusal.
    let mut seen: HashSet<(Symbol, String, Symbol, crate::span::SourceSpan)> = HashSet::new();
    // A base's `Eq` `requires` clauses with their RAW (unsubstituted) bindings — a
    // function of the BASE alone, so computed once per distinct base rather than once
    // per site. An EMPTY vec is a cached answer, not a missing one: it means "this
    // base requires no `Eq`", the overwhelmingly common case (`Option`, `List`,
    // `Result`, …), and it short-circuits the σ walk below — so those bases cost one
    // map hit per site instead of two `direct_requires_chain` clones.
    let mut eq_clauses: HashMap<Symbol, Vec<SortGoal>> = HashMap::new();
    // An operation's declared parameters by symbol — `None` where its signature is not
    // recorded — read once per operation a projection key is written in
    // ([`read_projection_key`]).
    let mut op_params: HashMap<Symbol, Option<HashMap<Symbol, Value>>> = HashMap::new();
    for site in sites {
        let (base, site_span) = (site.base, site.span);
        // σ = declared param name → bound type. The lowering already mapped any
        // POSITIONAL argument onto its declared parameter (`Map[Float, Int64]` ⇒
        // `K = Float`), so this is a rename, not a re-derivation — re-deriving it
        // here would duplicate that mapping and, since the recorded bindings are
        // always named, leave the positional half unreachable.
        //
        // A VALUE IS NOT A KEY, AND THAT IS ALL THIS FILTER DROPS (WI-20260831-V25N3
        // widened the recorded bindings to carry a denoted one too). A `denoted` binding
        // stands a VALUE in a type-argument position — `Buf[T = Int64, N = 3]`'s `N` — and
        // names no carrier whose `NonEq` provisions could be looked up. A TYPE that holds
        // such a value somewhere inside is still a type and is a key like any other: `Map[K
        // = Vec[T = Float, N = 3]]` is refused as `Map[K = Vec[T = Float, N = Bool]]` is.
        // The filter used to keep the hash-consed bindings only, which dropped both.
        let sigma: SmallVec<[(String, Value); 2]> = site
            .bindings
            .iter()
            .filter(|(_, v)| !is_denoted_type(kb, v))
            .map(|(k, v)| (kb.local_name_of(*k).to_string(), v.clone()))
            .collect();
        // Base's `requires` clauses, both σ-substituted (`Map[K=Float]` ⇒ `Eq[T =
        // Float]`) and RAW. The raw pass names the parameter the diagnostic must
        // report: the substituted binding is the carrier `Float`, while the clause
        // as written is `Eq[T = K]`, so `K` — the container's OWN parameter, which
        // is what the author has to change — is only recoverable from the raw form.
        // Reading it back out of σ by matching the carrier would misname the
        // parameter whenever two params bind the same carrier (`Map[K = Float, V =
        // Float]`). Both derive from the one `direct_requires_chain(base)`, so they
        // are clause- and binding-aligned by construction.
        //
        // The RAW pass is per-BASE and cached: it does not depend on σ, and
        // `direct_requires_chain` clones its memoized entry vector on every call, so
        // recomputing it per SITE multiplied that clone by every `Option[…]` /
        // `List[…]` written anywhere. A base with no `Eq` clause caches an empty vec
        // and every later site of it costs one map hit.
        let raw_goals = eq_clauses.entry(base).or_insert_with(|| {
            provider_requires_subgoals(kb, base, &[], &[])
                .into_iter()
                .filter(|g| key_specs.contains(&kb.canonical_sort_sym(g.spec_sort)))
                .collect()
        });
        if raw_goals.is_empty() {
            continue;
        }
        // Re-walk with σ applied. Filtered to the `Eq` clauses the same way, so the
        // two vectors stay index-aligned with the cached raw ones.
        let goals: Vec<SortGoal> = provider_requires_subgoals(kb, base, &sigma, &[])
            .into_iter()
            .filter(|g| key_specs.contains(&kb.canonical_sort_sym(g.spec_sort)))
            .collect();
        for (gi, goal) in goals.iter().enumerate() {
            for (bi, (key, written)) in goal.bindings.iter().enumerate() {
                // WI-20261102-7AB56 — a projection is read for the type it stands for: nothing
                // provides `Eq` at a projection, and one that stays neutral is an abstract part
                // of the key.
                let read;
                let val = if value_contains_projection(kb, written) {
                    let param = container_param(kb, raw_goals, &sigma, (gi, bi), *key);
                    match read_projection_key(
                        kb,
                        written,
                        site.operation,
                        &mut op_params,
                        (base, param),
                    ) {
                        Ok(ty) => {
                            read = ty;
                            &read
                        }
                        Err(reason) => {
                            let err = LoadError::KeyEqNotJudged {
                                container: kb.qualified_name_of(base).to_string(),
                                param: kb.local_name_of(param).to_string(),
                                spec: kb.qualified_name_of(goal.spec_sort).to_string(),
                                key: key_as_written(kb, written),
                                reason,
                                span: Some(site_span.span),
                            };
                            errors.push(err.located_in_kb_source(kb, site_span.source));
                            continue;
                        }
                    }
                } else {
                    written
                };
                // At the WHOLE bound type, not the head carrier's own provisions: an edge
                // `sort_provides(List, Eq)` says nothing about the argument, and the
                // conditional row's `:- Eq[T]` is what tells `List[T = Int64]` from
                // `List[T = Float]`.
                let spec = kb.canonical_sort_sym(goal.spec_sort);
                let Some(part) = unlawful_eq_part(kb, spec, val, site.operation) else {
                    continue;
                };
                let param = container_param(kb, raw_goals, &sigma, (gi, bi), *key);
                let carrier = key_as_written(kb, val);
                if seen.insert((kb.canonical_sort_sym(base), carrier.clone(), param, site_span)) {
                    // A tuple's component, where the key is a tuple.
                    let part = (!views_structurally_equal(kb, &part, val))
                        .then(|| key_as_written(kb, &part));
                    let err = LoadError::KeyWithoutEq {
                        container: kb.qualified_name_of(base).to_string(),
                        param: kb.local_name_of(param).to_string(),
                        spec: kb.qualified_name_of(goal.spec_sort).to_string(),
                        // WI-20260919-9KYPA — the WHOLE bound type, not its head sort.
                        // `Eq` is decided at the argument, so naming the head would print
                        // "`anthill.prelude.List` does not provide `Eq`" — a claim about
                        // `List` that is FALSE (it is `List[T = Int64]`-lawful) and that
                        // points the author at a container they have no reason to stop
                        // using. The refusal is about `List[T = Float]`; say that.
                        //
                        // `format_term_for_goal`, not `type_display_name`: this message
                        // has always printed QUALIFIED carrier names, and that renderer
                        // prints local ones — switching would have silently shortened
                        // `anthill.prelude.Float` to `Float` in every pre-existing
                        // refusal. This one qualifies the base and recurses into the
                        // arguments, which is the same convention `format_goal` uses for
                        // the sibling requirement diagnostics. A type parameter prints by its
                        // name ([`key_as_written`]).
                        carrier,
                        part,
                        span: Some(site_span.span),
                    };
                    // WI-745: attribute to the file the site's span indexes into, so
                    // the refusal renders `path:line:col` rather than naming no file.
                    errors.push(err.located_in_kb_source(kb, site_span.source));
                }
            }
        }
    }
    errors
}

/// A key as a refusal prints it ([`format_value_for_goal`]), each type parameter by its name
/// where the key holds the parameter's variable: `(a: F, b: anthill.prelude.Float)`, not
/// `(a: ?F, b: anthill.prelude.Float)`. The term walk of
/// [`crate::kb::node_occurrence::value_in_clause_canon`], on any carrier: a key read
/// through its projections may ride the value carrier, which that function refuses.
fn key_as_written(kb: &mut KnowledgeBase, key: &Value) -> String {
    let named = try_rewrite_type_terms(kb, key, &|kb, t| {
        Some(crate::kb::node_occurrence::type_in_clause_canon(kb, t))
    })
    .expect("a rewrite that declines no part answers for the whole");
    format_value_for_goal(kb, &named)
}

/// The container's own parameter that carries the binding `key` of `check_use_site_requires_eq`'s
/// σ-substituted goal at `(goal, binding)`, read from the RAW clause aligned with it. A
/// clause that binds a CONCRETE carrier outright (`requires Eq[T = Float]`, an ill-formed
/// sort no instantiation can fix) has no container param to name, so the spec's own
/// binding key is reported instead.
fn container_param(
    kb: &KnowledgeBase,
    raw_goals: &[SortGoal],
    sigma: &[(String, Value)],
    (goal, binding): (usize, usize),
    key: Symbol,
) -> Symbol {
    raw_goals
        .get(goal)
        .and_then(|g| g.bindings.get(binding))
        .filter(|(k, _)| *k == key)
        // The same "is this a bare name" rule σ-substitution applied, so the parameter
        // reported is the one that carried the carrier in.
        .and_then(|(_, raw)| view_ref_symbol(kb, raw))
        // Accept the raw name only when it is the one σ actually substituted — the SAME
        // comparison `subst_requires_value` makes (bare `local_name_of` against the σ key),
        // so the parameter reported is exactly the parameter that carried the carrier in.
        .filter(|s| sigma.iter().any(|(n, _)| n == kb.local_name_of(*s)))
        .unwrap_or(key)
}

/// WI-363: provider-side **operation** coverage — the op-level twin of
/// [`check_provider_requires`]. For each `fact Spec[X]` (a `SortProvidesInfo`
/// fact), every operation `Spec` declares must be *backed* for `X` by something
/// the EVALUATOR can dispatch to (WI-818): a runnable body or a builtin. An op
/// with neither resolves to nothing at runtime, so the satisfaction fact is
/// unsound — reported as a load-blocking
/// [`LoadError::UnbackedProviderOperation`].
///
/// The accepted backing kinds:
///   - **host carriers** (`Int`/`Float`/… via `provides X language rust`): their
///     ops are backed by the host artifact (`Int.compare` is `i64`'s `Ord`), so
///     the whole provision is skipped — detected by an
///     `anthill.realization.Implementation` fact targeting `X`. Mirrors how
///     [`check_provider_requires`] skips `EffectsRuntime`.
///   - **spec/carrier op body**: a runnable `operation … = …` on `Spec` or `X`
///     (resolved via `sort_ops` + `op_has_runnable_body`).
///   - **builtin**: an op mapped to a resolver builtin (`PartialEq.eq`, `Numeric.add`).
///   - **instance-fact op binding** (WI-431, checked by the caller): a
///     provision that BINDS the op (`fact Spec[X, op = boundOp]`) backs it with
///     the bound operation — any provision of the provider's one view of the spec at
///     the same application, as dispatch reads it (§8.7, WI-20261025-7K84M).
///
/// A RULE does not back an operation (WI-818, reversing WI-363's original
/// reading): an equational law (`rule op(args) <=> rhs`) or a relational clause
/// (`op(args, r) :- body`) is SPECIFICATION the SLD world resolves against, not
/// something the evaluator can run — counting them certified programs that
/// loaded clean and then died at run time (`UnknownOperation`). See
/// [`op_backed`].
///
/// Nor does a `@[simp]` equation (WI-885): it inlines a call that names the operation,
/// and a dispatch runs no equation. A member the provision supplies that one defines
/// ALONE is refused as [`SimpDefinedProviderOperation`] ([`defined_by_simp_alone`]), even
/// where a spec default backs the operation, since that default would otherwise run in
/// the member's place.
///
/// [`SimpDefinedProviderOperation`]: crate::kb::load::LoadError::SimpDefinedProviderOperation
///
/// SCOPE: the provisions whose provider a call can reach with nothing behind it —
/// one with constructors (`sorts_with_constructors`), a host-realized carrier, and a
/// witness provision ([`provider_owes_operations`], WI-20260909-M8QWJ). A
/// sub-interface (`Ord provides WeakOrd[T = T]`, `NonMonotonicStore provides Store`)
/// is skipped: its values are its providers', so a call reaches their members.
///
/// WI-928 corrects one example this doc used to give: `Vec3` was named here as a
/// value-less "namespace-level provision head", and it is nothing of the kind —
/// `entity Vec3(x: Float, y: Float, z: Float)` is a §6.3 free-standing entity,
/// every bit as instantiable as the `sort` spelling. It read as abstract only
/// because a free-standing entity emitted no `SortInfo`, so the concreteness
/// question was answered by an omission.
///
/// WI-931 spent that correction: §6.3's free-standing carriers are checked here
/// like any other, with no staging left. The 12 reports the widening produced
/// were all TRUE and are all closed at their source — `Vec3` gained runnable
/// bodies for the four `VectorSpace` members its relational rules only specified
/// (a rule is not backing, WI-818), the six persistence operations moved from a
/// hardcoded eval registration no load-time reader could see to `operation_map`
/// clauses that every reader can (`rustland/anthill-stl/anthill/persistence.anthill`),
/// and `BulkStore`, whose sole member no host implemented, was deleted outright
/// by WI-932 — a spec this check forbids anyone from ever providing is a shape
/// with no realization, not a pending gap. (Rationale in full:
/// `stdlib/anthill/persistence/store.anthill`'s header.)
pub fn check_provider_operations(kb: &mut KnowledgeBase) -> Vec<crate::kb::load::LoadError> {
    use crate::kb::load::LoadError;
    // Not merely an empty relation: `check_member_blocks_have_one_clause` below runs
    // whatever the provisions are, and a KB with no `SortProvidesInfo` skips it too.
    if kb
        .try_resolve_symbol("anthill.reflect.SortProvidesInfo")
        .is_none()
    {
        return Vec::new();
    }
    let effects_runtime = effects_runtime_sym(kb);

    // Host-realized carriers (`Implementation.target` QNs) — a carrier whose
    // operations are implemented by a host artifact rather than by an anthill body.
    //
    // WI-880 — THIS IS NO LONGER A WHOLESALE SKIP, and the narrowing is the
    // per-carrier version of the very defect WI-876 fixed per-spec-op. It used to
    // read "it is a host carrier, so assume every operation is backed", which is a
    // claim about the CARRIER answering a question asked about an OPERATION. Since
    // WI-876 backing is knowable per operation, so the flag now only decides whether
    // a SPEC-LEVEL `operation_map` counts (see [`op_backed`]'s `host_realized` leg);
    // an operation this host realizes NOWHERE is refused like any other.
    //
    // MEASURED — before the narrowing, a `provides Widget3 language rust` carrier
    // with body-less, UNMAPPED, unimplemented `compare`/`eq` plus `fact Ord[Widget3]`
    // LOADED CLEAN, so `op_is_executable`'s host-mapping leg was correct by
    // construction and reached by nothing. It is reached now:
    // `wi880_arithmetic_mapping_test::a_host_carrier_still_owes_an_operation_no_host_realizes`.
    //
    // NO LANGUAGE FILTER, deliberately, and WI-886 is why the question has to be
    // answered rather than inherited: `emit_implementation_fact` emits a row for
    // EVERY `provides X language <L>` block, so a cpp-only binding puts `X` here for
    // the rust build too. That is CORRECT for this check and wrong for eval, and the
    // two now say so in the same vocabulary — a LOAD check asks "does the program
    // declare an implementation", which a cpp mapping answers (matching
    // [`op_is_executable`]'s language-agnostic `is_host_mapped_op`), while eval asks
    // "can THIS runtime call it" and reads `is_interpreter_mapped_op`
    // ([`op_is_interpretable`]). Before the narrowing the two legs of this one check
    // disagreed about what "host-realized" means and nothing noticed, because the
    // wholesale skip never consulted an operation at all.
    let mut host_targets: std::collections::HashSet<String> = std::collections::HashSet::new();
    if let Some(impl_sym) = kb.try_resolve_symbol("anthill.realization.Implementation") {
        for rid in kb.rules_by_functor(impl_sym) {
            if !kb.is_fact(rid) {
                continue;
            }
            let Some(named) = kb.fact_head_named_args(rid) else {
                continue;
            };
            let Some(target) = get_named_arg(kb, &named, "target") else {
                continue;
            };
            if let Some(qn) = impl_target_qn(kb, target) {
                host_targets.insert(qn);
            }
        }
    }

    // Every sort's own declared operations (one shared `SortInfo` scan).
    let own_ops: HashMap<Symbol, Vec<Symbol>> =
        crate::kb::load::sorts_and_own_ops(kb).into_iter().collect();
    // Concrete carriers (have constructors). An *abstract* carrier providing
    // `fact Spec[Self]` (e.g. `LogicalStream`, `Stream`-provides-`Iterable`) is a
    // sub-interface whose ops may stay primitives — only concrete carriers must
    // back every op (they are the runtime witnesses).
    let concrete = crate::kb::load::sorts_with_constructors(kb);

    // Snapshot the provisions before the per-op walk (which interns short names,
    // mutating `kb` — can't overlap the `rules_by_functor` borrow). See
    // [`Provision`] for what each field is.
    let provisions = collect_provisions(kb);

    let mut errors = Vec::new();
    check_member_blocks_have_one_clause(kb, &mut errors);
    // WI-885 — read by `defined_by_simp_alone`, below: the `@[simp]` subjects once per check,
    // the `@[host_implemented]` set on first use, and the members already refused, so a
    // member two rows supply (a written provision and one derived from it) is one refusal.
    let simp_subjects = crate::kb::simp_rewrite::simp_equation_subjects(kb);
    let mut host_claimed: Option<std::collections::HashSet<Symbol>> = None;
    let mut simp_refused: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
    for p in &provisions {
        if Some(p.spec) == effects_runtime {
            continue;
        }
        // WI-1103 — a row `eq_derive::run` DERIVED. Its `NonEq` witness `nonEqRefl` is
        // a propagated classification (the partial field is the witness), not a
        // hand-declared primitive, so it is not held to op-backing — the decision is
        // `eq_derive`'s module header's, and this is where it is read. It used to be
        // read from the PASS ORDER (`run` stands below this check), which protects the
        // row being created and not the row that already exists: a second
        // `load_phase_inner` over the same KB reaches these rows here, BEFORE
        // `eq_derive` re-runs, and refused a KB that had just loaded clean.
        //
        // ONLY this walk skips. The coherence grouping below and
        // `check_provision_binding_agreement` still see the derived rows, because
        // their questions — is there a second candidate for this dictionary, do the
        // bindings agree — are about what the relation SAYS, and a derived row says
        // it as loudly as a written one.
        if kb.is_unbacked_derived_provision(p.rid) {
            continue;
        }
        // A `provides NamedTuple` is refused whole (`written_tuple_provisions`); an
        // operation advised for it would be a repair for a clause that may not be written.
        if kb.is_named_tuple_sort(p.spec) {
            continue;
        }
        // WHO OWES THE OPERATIONS. A provider with constructors (the runtime witnesses), a
        // host-realized carrier and a WITNESS provision (WI-20260909-M8QWJ) — see
        // [`provider_owes_operations`]. Any other provider is a sub-interface whose ops may
        // stay primitives for ITS providers to supply.
        let host_realized = host_targets.contains(kb.qualified_name_of(p.carrier));
        if !provider_owes_operations(kb, p, concrete.contains(&p.carrier), host_realized) {
            continue;
        }
        let carrier_qn = kb.qualified_name_of(p.carrier).to_string();
        let Some(spec_ops) = own_ops.get(&p.spec) else {
            continue;
        };
        let bindings = merged_provision_bindings(kb, p.carrier, p.spec, p.rid, &p.spec_view);
        for &spec_op in spec_ops {
            // An operation answered from its dictionary is backed by no carrier's member
            // ([`answered_by_its_dictionary`]), so a carrier's operation of its name is no
            // member it lacks.
            if answered_by_its_dictionary(kb, spec_op) {
                continue;
            }
            // A composite's derived `eq` is its `PartialEq` provision's member, not an
            // operation the sort read as a spec asks of its providers.
            if kb.is_derived_member(spec_op) {
                continue;
            }
            let op_short = kb
                .qualified_name_of(spec_op)
                .rsplit('.')
                .next()
                .unwrap_or("")
                .to_string();
            // Proposal 066 §7.3 — A MEMBER BACKS ONLY ITS OWN PROVISION. The carrier's
            // operation of this name, written in ANOTHER provision's `where` block,
            // exists only where that provision's conditions hold, so it is not this
            // provision's `op_short`. Refused rather than skipped to a default: the
            // carrier op of that name is what a dispatch by name would reach, with a
            // dictionary laid out for a provision it does not belong to.
            if let Some(foreign) = foreign_block_member(kb, &carrier_qn, &op_short, p.spec) {
                errors.push(LoadError::Other {
                    message: format!(
                        "`provides {spec}[…]` on `{carrier_qn}` has no `{op_short}`: \
                         `{carrier_qn}.{op_short}` is written in the `where` block of \
                         `provides {owner}[…]`, and a block member backs only its own \
                         provision (proposal 066 §7). Give `{spec}` its own `{op_short}` \
                         in a `where` block of its provision",
                        spec = kb.qualified_name_of(p.spec),
                        owner = kb.qualified_name_of(foreign),
                    ),
                });
                continue;
            }
            // WI-885 — A `@[simp]` EQUATION IS NO DICTIONARY ENTRY. What this provision
            // puts where `spec_op`'s implementation goes — the provider's own member of
            // this name (a witness's too: the witness IS the provider here), and the
            // operation an instance fact binds — must be something a dispatch can run.
            // One defined by a `@[simp]` equation alone is not: the equation rewrites a
            // call that NAMES the member where the carrier is known, while a call through
            // the spec invokes the dictionary's symbol (§5.3). Asked BEFORE `op_backed`,
            // which a spec default satisfies — and then the default ran in the member's
            // place. MEASURED, one program that loaded clean: `C.f(c)` answered the
            // equation's 2, `Sp.f(c)` the default's 1, and the call through a requirement
            // died `OperationBodyMissing`. Without a default it was `UnbackedProviderOperation`,
            // whose text said `C` has no own `f`.
            let op_short_sym = kb.intern(&op_short);
            // A witness provision's member is the witness's as it supplies the carrier named
            // (WI-20261126-DHB0C, [`provision_own_op`]).
            let witnessed = witness_dispatch_carrier(kb, p.spec, p.carrier, &p.spec_view);
            let own = provision_own_op(kb, p.carrier, witnessed.map(|_| p.rid), spec_op, op_short_sym);
            let bound = instance_fact_op_in_bindings(kb, &bindings, &op_short);
            let own_canon = own.map(|o| kb.canonical_sym(o));
            let simp_alone: SmallVec<[Symbol; 2]> = own
                .into_iter()
                .chain(bound.filter(|&b| Some(kb.canonical_sym(b)) != own_canon))
                .filter(|&m| defined_by_simp_alone(kb, m, &simp_subjects, &mut host_claimed))
                .collect();
            if !simp_alone.is_empty() {
                // A default BODY is what ran in the member's place. A builtin spec op is not
                // one: `PartialEq.eq`'s builtin dispatches to the carrier's `eq`, and reached it.
                let spec_default = op_has_runnable_body(kb, spec_op);
                // WI-1109's channel, as on `UnbackedProviderOperation` below: a row the
                // loader derived is not named as if the author wrote it.
                let derived_from = kb
                    .derived_provision_origin_of(p.rid)
                    .map(|origin| kb.qualified_name_of(origin).to_string());
                for member in simp_alone {
                    if !simp_refused.insert(kb.canonical_sym(member)) {
                        continue;
                    }
                    let site = kb
                        .op_decl_sites
                        .get(&member)
                        .and_then(|sites| sites.first())
                        .copied();
                    let error = LoadError::SimpDefinedProviderOperation {
                        member: kb.qualified_name_of(member).to_string(),
                        provider: carrier_qn.clone(),
                        spec: kb.qualified_name_of(p.spec).to_string(),
                        op: op_short.clone(),
                        spec_default,
                        carrier_eq: kb.is_eq_dispatch_target(member),
                        derived_from: derived_from.clone(),
                        span: site.map(|s| s.span),
                    };
                    errors.push(match site {
                        Some(s) => error.located_in_kb_source(kb, s.source),
                        None => error,
                    });
                }
                continue;
            }
            if op_backed(
                kb,
                p.carrier,
                &carrier_qn,
                spec_op,
                &op_short,
                host_realized,
            ) {
                continue;
            }
            // WI-431: a retroactive INSTANCE FACT (`fact CpsMonad[F = Option,
            // pure = optionPure, …]`) backs a spec op by BINDING it in the fact
            // — the op-valued binding IS the dictionary entry. Coverage moves to
            // the fact: an op bound here (to an operation) is backed without the
            // carrier owning it or the spec defaulting it. A type-only provision
            // (`provides Stream[T = X]`) has no op-valued binding, so this never
            // matches and pre-WI-431 coverage is unchanged.
            //
            // WI-20261025-7K84M — the bindings are the provider's merged VIEW of the spec at
            // this provision's application ([`merged_provision_bindings`]), as dispatch reads
            // them: `provides Desc[T = Leaf]` in `Leaf`'s body is backed by the `describe =
            // other` of a `namespace Leaf` entry. Read off this row alone, the pair was
            // refused "backs no operation" on every route while its defaulted twin ran `other`.
            if bound.is_some() {
                continue;
            }
            errors.push(LoadError::UnbackedProviderOperation {
                carrier: carrier_qn.clone(),
                spec: kb.qualified_name_of(p.spec).to_string(),
                op: op_short,
                // WI-1109: a row this loader DERIVED must not be reported as if the
                // author wrote it. The refusal itself stands — a concrete carrier owes
                // the operation however the row arrived — so this names the source
                // rather than exempting the row.
                derived_from: kb
                    .derived_provision_origin_of(p.rid)
                    .map(|origin| kb.qualified_name_of(origin).to_string()),
            });
        }
    }

    check_operations_left_to_providers(kb, &provisions, &concrete, &host_targets, effects_runtime, &mut errors);

    // COHERENCE (WI-431 rule 2 / WI-450 witness flavor / WI-838 the MIXED pair /
    // WI-859 the self-provider) — the VERDICT half; what is SEEN is
    // [`provider_coherence_groups_with`], whose doc owns why the two are separate.
    let groups = provider_coherence_groups_with(kb, &provisions, &own_ops, &concrete);
    for ProviderGroup {
        spec,
        carrier,
        candidates,
    } in &groups
    {
        // A group of one candidate is the ordinary single-provider case; skipping it
        // keeps the name allocations below to the erroring groups only (every load has
        // many groups and almost never an erroring one).
        if candidates.len() < 2 {
            continue;
        }
        // WI-843 (058 §4.1 tier 3 / §4.3) — THE COEXISTENCE RULE, stated once and as
        // itself rather than left to emerge from which per-kind counter happens to
        // fire. Every candidate nameable ⇒ the group is admissible, and an unselected
        // dispatch against it is refused at that CALL
        // ([`LoadError::UnselectedInstance`]) instead of here. `AmbiguousWitness` is
        // DELETED rather than gated: the group it refused is now legal, and a dormant
        // variant would invite a second grouping to grow back around it.
        //
        // Reading the rule off the counters is precisely how WI-838's blind spot was
        // built — the grouping was generalised over kinds while the verdict stayed a
        // per-kind pair, so an unenumerated combination defaulted to ADMIT. Here the
        // default is the rule, and [`Provider::is_nameable`] is a `match` that a new
        // provider kind cannot skip.
        //
        // This gate is also what makes the skip above honest again: a witness-only
        // group is now the COMMON legal case, and it no longer allocates two qualified
        // names and a `Vec` of every witness before discovering it can raise nothing.
        //
        // Coexistence past this point is only sound because every BRACKET-LESS
        // provider reader was hardened first (WI-842, §4.9): the sem-eq index and the
        // carrier-keyed provision reader still refuse at LOAD (neither has a nameable
        // candidate or a site to complain from), and the value-directed chain goes loud
        // at the read. Delete this refusal without that and coexistence lands on silent
        // first-match.
        //
        // WI-859's SECOND admission arm — see [`fact_beside_self_provider_is_one_carrier`]
        // for why a lone instance fact beside the carrier's own provision is admitted
        // rather than refused, and for the measurement that decided it.
        if candidates.iter().all(Provider::is_nameable)
            || fact_beside_self_provider_is_one_carrier(candidates)
        {
            continue;
        }
        // THE VERDICT MATRIX (WI-859) — every composition and its answer, measured cell
        // by cell over the stdlib and the whole corpus BEFORE any arm here was written.
        // The per-cell counts are the measurement record and live in
        // `docs/design/058-implementation.md` §11, where they can be dated rather than
        // rot here. Write a group as (f facts, w witnesses, s self-providers); `s` is 0
        // or 1, because a `SelfProvider`'s identity IS the group's own carrier key and
        // duplicates collapse at `record`.
        //
        //   (0, ≥1, *)  ADMIT — every candidate nameable (058 tier 3)
        //   (1,  0, 1)  ADMIT — may be ONE dictionary, see the helper above
        //   (≥2, *, *)  AmbiguousInstanceFact, where two of the facts are at ONE application
        //   (≥1, ≥1, *) MixedProviderKinds (whose message names the fact and the
        //               witnesses; a self-provider in that group goes unnamed)
        //
        // NO VERDICT CHANGED by adding the kind — it changes what is SEEN.
        //
        // WI-20261122-CXR5B — facts at DIFFERENT applications are no ambiguity: a fact group
        // is keyed at its provider, and one provider's `Coll[C = Foo, Elem = Int64, first =
        // f1]` beside `Coll[C = Foo, Elem = String, first = f2]` is two carriers, two
        // dictionaries a call tells apart by what it fixes (decision 1 of
        // `docs/design/spec-carrier-set.md`, d5). A self-representing spec is one
        // application per provider (decision 7), so its two facts stay refused here.
        //
        // THE SPACE IS TILED, which is what keeps the NEXT kind from defaulting to
        // ADMIT the way WI-838's did. Reaching here means f ≥ 1 (else every candidate
        // is nameable) and (f, w, s) ≠ (1, 0, 1) (the arm just above), while
        // f + w + s ≥ 2 (the size skip) — so f > 1, or f = 1 with w ≥ 1. The
        // `debug_assert` below ENFORCES that rather than leaving it argued, and is also
        // what makes the second admission arm load-bearing — DRIVEN: delete that arm and
        // this fires on the two wi837 `Pebble` fixtures — and, since that was written, on
        // `test.wi859.rival` and WI-1032's `test.wi1032.conflict` too, so "both" is a floor
        // rather than the count.
        let spec_qn = kb.qualified_name_of(*spec).to_string();
        let carrier_qn = kb.qualified_name_of(*carrier).to_string();
        let fact_applications: SmallVec<[&SpecApplication; 2]> = candidates
            .iter()
            .filter_map(|c| match c {
                Provider::Fact { at, .. } => Some(at),
                Provider::Witness(_) | Provider::SelfProvider(_) => None,
            })
            .collect();
        let facts = fact_applications.len();
        let witnesses: Vec<String> = candidates
            .iter()
            .filter_map(|c| match c {
                Provider::Witness(w) => Some(kb.qualified_name_of(*w).to_string()),
                Provider::Fact { .. } | Provider::SelfProvider(_) => None,
            })
            .collect();
        debug_assert!(
            facts > 1 || !witnesses.is_empty(),
            "coherence group ({spec_qn}, {carrier_qn}) was admitted by neither arm and is \
             named by neither diagnostic — an unenumerated composition, which is how \
             WI-838's blind spot was built. Candidates: {candidates:?}"
        );
        // The most facts at one application.
        let at_one_application = fact_applications
            .iter()
            .map(|a| fact_applications.iter().filter(|b| a.same(kb, b)).count())
            .max()
            .unwrap_or(0);
        if at_one_application > 1 {
            errors.push(LoadError::AmbiguousInstanceFact {
                carrier: carrier_qn.clone(),
                spec: spec_qn.clone(),
                count: at_one_application,
            });
        }
        // WI-838 — the MIXED pair. The witness leg still RECORDS into the grouping
        // above even though two witnesses alone no longer refuse: dropping witnesses
        // from it would re-open the cross-kind blind spot, and this arm is what needs
        // to see them.
        if facts > 0 && !witnesses.is_empty() {
            errors.push(LoadError::MixedProviderKinds {
                carrier: carrier_qn.clone(),
                spec: spec_qn,
                fact_count: facts,
                witnesses,
            });
        }
    }

    errors.extend(check_provision_binding_agreement(kb, &provisions));
    errors
}

/// 077 S3b, the step after 6b++ (decided with the user 2026-12-17: "provider should implement
/// operations directly or indirectly", and "1 - yes") — A SORT THAT LEAVES AN OPERATION TO ITS
/// PROVIDERS HOLDS EACH OF THEM TO IT, AT ITS PROVISION. A sort without constructors that
/// provides a spec with no parameter (`Mid provides Sp`) and does not implement `Sp`'s body-less
/// `name` leaves it to its providers: a call in `Mid.other(m: Self)` runs the `name` of `m`'s
/// provider (kernel-language §5.4, "At the provision"; `synth::implements_operation`). So a
/// provider whose values are its own — one [`provider_owes_operations`] holds, or an opaque one —
/// that reaches `Sp` through such sorts (`W provides Mid`; `W provides Mid2`, `Mid2 provides
/// Mid`) implements `name` itself, or a sort on the way does (`synth::implements_directly`, the
/// test the call asks), and is refused here where none does, naming the provision written on it
/// (`V provides Mid` with no `name`). A spec the provider provides itself is the walk above's.
///
/// Held here, where every load checks every provision, a provider a later load adds is held as
/// one written beside `Mid`, and `Mid` with no provider yet loads. MEASURED before: a library of
/// `Sp` and `Mid` alone was refused at the call ("give `Mid` a member `name`"), and a provider
/// that implemented no `name` loaded, `Mid.other(v())` answering nothing when it ran.
fn check_operations_left_to_providers(
    kb: &mut KnowledgeBase,
    provisions: &[Provision],
    concrete: &std::collections::HashSet<Symbol>,
    host_targets: &std::collections::HashSet<String>,
    effects_runtime: Option<Symbol>,
    errors: &mut Vec<crate::kb::load::LoadError>,
) {
    let mut by_provider: HashMap<Symbol, Vec<&Provision>> = HashMap::new();
    for p in provisions {
        by_provider.entry(kb.canonical_sort_sym(p.carrier)).or_default().push(p);
    }
    let owes = |kb: &KnowledgeBase, p: &Provision| {
        let host_realized = host_targets.contains(kb.qualified_name_of(p.carrier));
        provider_owes_operations(kb, p, concrete.contains(&p.carrier), host_realized)
    };
    let mut refused: std::collections::HashSet<(Symbol, Symbol)> = std::collections::HashSet::new();
    // What each provided sort reaches, walked once: it does not depend on the provider.
    let mut reach_of: HashMap<Symbol, Vec<(Symbol, Vec<Symbol>)>> = HashMap::new();
    for p in provisions {
        if Some(p.spec) == effects_runtime
            || kb.is_unbacked_derived_provision(p.rid)
            || kb.is_named_tuple_sort(p.spec)
        {
            continue;
        }
        let provider = kb.canonical_sort_sym(p.carrier);
        if !owes(kb, p) && !kb.opaque_sorts.contains(&provider) {
            continue;
        }
        let provided = kb.canonical_sort_sym(p.spec);
        let reached = reach_of
            .entry(provided)
            .or_insert_with(|| {
                let mut reached = Vec::new();
                specs_left_to_providers(kb, &by_provider, &owes, &mut vec![provided], &mut reached);
                reached
            })
            .clone();
        // The provision the author wrote, where the loader derived this row from one
        // (WI-1109's channel): the refusal sends the author to text in the file.
        let written_as = kb
            .derived_provision_origin_of(p.rid)
            .map(|origin| kb.qualified_name_of(origin).to_string())
            .unwrap_or_else(|| kb.qualified_name_of(p.spec).to_string());
        let written: Vec<Symbol> = by_provider[&provider]
            .iter()
            .map(|row| kb.canonical_sort_sym(row.spec))
            .collect();
        for (spec, way) in reached {
            if written.contains(&spec) {
                continue;
            }
            let bodiless: Vec<Symbol> = crate::kb::op_requirements::operations_of_sort(kb, spec)
                .into_iter()
                .filter(|op| !op_is_executable(kb, *op))
                .collect();
            for op in bodiless {
                let short = kb.qualified_name_of(op).rsplit('.').next().unwrap_or("").to_string();
                let short_sym = kb.intern(&short);
                if std::iter::once(provider)
                    .chain(way.iter().copied())
                    .any(|on_the_way| super::synth::implements_directly(kb, spec, on_the_way, op, short_sym))
                {
                    continue;
                }
                if !refused.insert((provider, kb.canonical_sym(op))) {
                    continue;
                }
                errors.push(crate::kb::load::LoadError::UnbackedProviderOperation {
                    carrier: kb.qualified_name_of(provider).to_string(),
                    spec: kb.qualified_name_of(spec).to_string(),
                    op: short,
                    derived_from: Some(written_as.clone()),
                });
            }
        }
    }
}

/// The sorts with a dictionary and no parameter that the last sort of `path` provides, through
/// sorts that leave their operations to their providers ([`check_operations_left_to_providers`]),
/// each with the sorts on every way to it (the provided sort first). A witness provision on the way
/// ([`provider_owes_operations`]) names its provider the dictionary at another type, and is no
/// way a value of the provider takes; a cycle of provisions is walked once.
fn specs_left_to_providers(
    kb: &KnowledgeBase,
    by_provider: &HashMap<Symbol, Vec<&Provision>>,
    owes: &dyn Fn(&KnowledgeBase, &Provision) -> bool,
    path: &mut Vec<Symbol>,
    reached: &mut Vec<(Symbol, Vec<Symbol>)>,
) {
    let from = *path.last().expect("a path holds its provider");
    let Some(rows) = by_provider.get(&from) else {
        return;
    };
    for row in rows {
        if owes(kb, row) {
            continue;
        }
        let spec = kb.canonical_sort_sym(row.spec);
        if path.contains(&spec) {
            continue;
        }
        if is_parameterless_dictionary_sort(kb, spec) {
            match reached.iter_mut().find(|(s, _)| *s == spec) {
                Some((_, way)) => {
                    for &on_the_way in path.iter() {
                        if !way.contains(&on_the_way) {
                            way.push(on_the_way);
                        }
                    }
                }
                None => reached.push((spec, path.clone())),
            }
        }
        path.push(spec);
        specs_left_to_providers(kb, by_provider, owes, path, reached);
        path.pop();
    }
}

/// WI-363 / WI-20260909-M8QWJ — must the PROVIDER of `p` back every operation of the spec
/// it provides, or may they stay primitives for the provider's own providers to supply?
///
/// Three providers owe them, because a call can reach each with no one behind it:
///
///   * one WITH CONSTRUCTORS (`concrete`): a value of it is a runtime witness, and a call
///     on that value dispatches to it (WI-363);
///   * a HOST-REALIZED carrier (`host_realized`), unless the row forwards the carrier's
///     own parameters: `Int64`, `Float`, … have no constructors, yet their values are as
///     real as an entity's — `provides Additive[T = Int64]` with no `zero` loaded clean
///     and `Additive.zero` at `Int64` died at eval. Its spec-level `operation_map` counts
///     for it ([`op_backed`]'s `host_realized` leg);
///   * a WITNESS provision ([`is_witness_provision`]): a provider that names, at the
///     spec's carrier, a type other than itself — `sort Hi { provides Lo[T = Int64] }`
///     makes `Hi` the provider of `Lo` at `Int64`, so `Lo.lo(1)` dispatches to `Hi`, and
///     with no `lo` on `Hi` it loaded clean and died at eval. Nothing stands behind a
///     witness: values of `Int64` are not values of `Hi`.
///
/// What is left is a SUB-INTERFACE: a provision at the provider's own parameters (`Ord
/// provides WeakOrd[T = T]`), or at the provider itself (`NonMonotonicStore provides
/// Store`, or `sort Mid { sort Out = ?  provides Stream[T = Out, E = {}] }` — `Stream`
/// is self-representing, its carrier is `Mid`). Its values are its providers' values, so
/// a call reaches THEIR members, and it may leave the operations to them.
///
/// A FORWARDING ROW IS A SUB-INTERFACE EVEN ON A HOST CARRIER, and that is a known gap,
/// not the rule's intent: `Relation provides LogicalStream[T = T, E = E]` backs none of
/// `LogicalStream`'s construction operations (`empty`, `pure`, `mplus`, `guard`,
/// `interleave`), which no carrier implements, and `LogicalStream.guard(true)` dies at
/// eval. Holding the row to them asks for host functions nobody has written — the same
/// standing as `Set`'s symbolic algebra (kernel-language.md §8.3).
fn provider_owes_operations(
    kb: &KnowledgeBase,
    p: &Provision,
    concrete: bool,
    host_realized: bool,
) -> bool {
    if concrete {
        return true;
    }
    if same_sort_canonical(kb, p.carrier, p.spec) {
        return false;
    }
    let bindings = spec_view_bindings_value(kb, &p.spec_view);
    (host_realized && !is_param_forwarding(kb, p.carrier, p.spec, &bindings))
        || is_witness_provision(kb, p, &bindings)
}

/// WI-20260909-M8QWJ — does `p` name its provider the WITNESS for another type? A provision
/// that is not its provider's own (decision 6 of `docs/design/spec-carrier-set.md`; it was
/// read at the spec's single carrier parameter, WI-20261122-CXR5B) and binds a type that is
/// neither a parameter of the provider (a forwarding of the carrier — the provider's own
/// providers stand behind it) nor the provider itself. A composite of the provider's
/// parameter is such a type too: `sort Hi { sort T = ?  provides Lo[T = Box[T = T]] }`
/// names `Hi` the provider at `Box[…]`, which no dispatch reaches through `Hi`'s own
/// providers (MEASURED: `Lo.lo(box(…))` died at eval beside a `C provides Hi[T = C]` that
/// implements `lo` over `Box[T = C]`).
///
/// A SELF-REPRESENTING spec (`Stream`, whose operations receive the spec itself) has the
/// provider as its carrier, so no row of it is a witness. A spec whose operations name NONE
/// of its parameters has no carrier parameter either, and is read at every binding: a row
/// that names another type at any of them is a witness — `sort Hi { provides MySpec[T =
/// Int64] }` over `sort MySpec { sort T = ?; operation ping() -> Int64 }` makes `Hi` the
/// dictionary a `requires MySpec[T = A]` hands over at `Int64` (MEASURED by review: with no
/// `ping` on `Hi`, `g[A](x: A) requires MySpec[T = A] = MySpec.ping()` loaded and `g(1)`
/// died at eval).
fn is_witness_provision(
    kb: &KnowledgeBase,
    p: &Provision,
    bindings: &[(Symbol, Value)],
) -> bool {
    let names_another_type = |value: &Value| {
        type_param_local_name(kb, value).is_none()
            && !carrier_sort_of_value(kb, value)
                .is_some_and(|s| same_sort_canonical(kb, s, p.carrier))
    };
    // WI-20261122-CXR5B (decision 6 of `docs/design/spec-carrier-set.md`) — a witness is a
    // provision that is NOT its provider's own (`SpecApplication::is_own_of`: the provider heads
    // the carrier, every provision of a self-representing spec, or one of its bindings) and
    // binds another type: a forwarding of the provider's own parameters (`Ord provides WeakOrd[T
    // = T]`) stays a sub-interface. It read the binding at the single carrier parameter, so a
    // constructor-less `MyBag provides Bag2[T = Int64, C = Self]` over `put(c: C, x: T)` was a
    // witness at `Int64`, refused "backs no operation", with `T` declared first, and its own
    // provision, which may leave `put` to its providers, with `C` first (MEASURED).
    !SpecApplication::of_view(kb, p.spec, &p.spec_view).is_own_of(kb, p.carrier)
        && bindings.iter().any(|(_, value)| names_another_type(value))
}

/// Every `anthill.reflect.SortProvidesInfo` fact, as [`Provision`] rows.
fn collect_provisions(kb: &KnowledgeBase) -> Vec<Provision> {
    provides_rows(kb)
        .map(|row| Provision {
            carrier: row.provider,
            spec: row.spec_base,
            spec_view: row.spec_view,
            rid: row.rid,
        })
        .collect()
}

/// One coherence group: everything that supplies a dictionary for one
/// `(spec, dispatch carrier)`. See [`provider_coherence_groups_with`].
struct ProviderGroup {
    /// The spec, canonical.
    pub(super) spec: Symbol,
    /// The DISPATCH carrier, canonical — not the provider: a witness sort groups
    /// under the carrier it names, which is the whole point of the key.
    pub(super) carrier: Symbol,
    /// The candidates, in the order the provisions were recorded.
    pub(super) candidates: SmallVec<[Provider; 2]>,
}

/// WI-859 — THE PROBE: who the coherence grouping records for one `(spec, carrier)`,
/// each candidate rendered `kind:qualified-name` (`self:ns.Leaf`,
/// `witness:ns.Rival`, `fact` — an instance fact has no name, which is the point of
/// the nameability gate). Empty when no group exists.
///
/// Rendered rather than structural, deliberately. This exists so that WHAT IS SEEN can
/// be asserted apart from WHAT IS REFUSED — the two halves whose disagreement is this
/// check's whole history, and a distinction no verdict can show, since the cells WI-859
/// populates are precisely the ones whose verdict did not change. Handing out
/// [`Provider`] instead would publish a hash-consed `spec_view` id with no meaning
/// outside this module, and `ProviderGroup`'s invariants (canonical keys, per-kind
/// dedup) live in a private closure.
///
/// NOT the reader for 058 phase 8b's `self_provides`. This carries the coherence pass's
/// POLICY — the op-less-spec exemption drops a self-provision whose spec declares no
/// ops, and the concrete-provider exemption reshapes the witness leg — and a defaults
/// relation must inherit none of it; `witness_dispatch_carrier` over
/// [`provides_rows_of_spec`] is the policy-free classifier for that.
///
/// COST: two full `SortInfo` scans, so this is a probe entry point, not a load-path
/// one. `check_provider_operations` has both in hand and calls the grouping directly.
pub fn provider_coherence_candidates(
    kb: &KnowledgeBase,
    spec_qn: &str,
    carrier_qn: &str,
) -> Vec<String> {
    let own_ops: HashMap<Symbol, Vec<Symbol>> =
        crate::kb::load::sorts_and_own_ops(kb).into_iter().collect();
    let concrete = crate::kb::load::sorts_with_constructors(kb);
    let groups = provider_coherence_groups_with(kb, &collect_provisions(kb), &own_ops, &concrete);
    groups
        .iter()
        .find(|g| {
            kb.qualified_name_of(g.spec) == spec_qn && kb.qualified_name_of(g.carrier) == carrier_qn
        })
        .map(|g| {
            g.candidates
                .iter()
                .map(|c| match c {
                    Provider::Fact { .. } => "fact".to_string(),
                    Provider::Witness(w) => format!("witness:{}", kb.qualified_name_of(*w)),
                    Provider::SelfProvider(c) => format!("self:{}", kb.qualified_name_of(*c)),
                })
                .collect()
        })
        .unwrap_or_default()
}

/// The GROUPING half of the coherence check, separated from the VERDICT
/// ([`check_provider_operations`]) because the entire history of this check is a
/// grouping and a verdict that disagreed about which combinations exist. Probed
/// through [`provider_coherence_candidates`].
///
/// Two dictionaries for one `(spec, carrier)` are ambiguous whatever KIND supplies
/// them, and grouping BY KIND is exactly what let the cross-kind pair through
/// (WI-838): the instance-fact rule keyed a provision on its own `sort_ref`, and the
/// witness rule skipped every provision whose provider IS the carrier — so a
/// namespace-level `fact Combiner[T = Tag, combine = …]` (whose derived `sort_ref`
/// IS `Tag`) was invisible to the witness grouping, while `sort WitCombiner provides
/// Combiner[T = Tag]` binds no op and was invisible to the fact grouping. That pair
/// LOADED CLEAN, and the two dispatch routes did not even agree on the winner:
/// MEASURED, value-directed dispatch ran the INSTANCE FACT's op (its `or_else`
/// chain, which WI-842 replaced with a loud multi-candidate read) while the
/// THREADED-DICT route dies `EvalError::Internal("unhandled Expr variant")`. Hence
/// one group per `(spec, dispatch carrier)` holding candidates of every kind — a
/// kind can no longer have a grouping of its own to hide in.
///
/// Insertion-order grouping keeps the diagnostics deterministic.
///
/// Symbol identity: keys are CANONICAL. The instance-fact rule used to key RAW on
/// the stated ground that provider symbols are already canonical (both sides come
/// from post-load `SortProvidesInfo` facts) — MEASURED true: across the stdlib and
/// the whole test corpus, no provision has a `spec`/`carrier` that differs from its
/// canonical symbol, so canonicalizing the key changes no existing grouping while
/// giving the cross-kind check the key the witness side already used. A `spec_view`
/// is still compared RAW, so copy-divergent-but-identical facts stay idempotent
/// (`cross_namespace_identical_instances_*`).
fn provider_coherence_groups_with(
    kb: &KnowledgeBase,
    provisions: &[Provision],
    own_ops: &HashMap<Symbol, Vec<Symbol>>,
    concrete: &std::collections::HashSet<Symbol>,
) -> Vec<ProviderGroup> {
    let mut groups: Vec<ProviderGroup> = Vec::new();
    // The one insertion point, so a candidate of ANY kind dedups by the same rule:
    // an idempotent re-record (a repeated identical fact, a witness recorded twice,
    // a carrier's two self-provisions at two applications) shares its `Provider` and
    // collapses.
    let mut record = |spec: Symbol, carrier: Symbol, cand: Provider| match groups
        .iter_mut()
        .find(|g| g.spec == spec && g.carrier == carrier)
    {
        Some(g) => {
            if !g.candidates.contains(&cand) {
                g.candidates.push(cand);
            }
        }
        None => groups.push(ProviderGroup {
            spec,
            carrier,
            candidates: SmallVec::from_elem(cand, 1),
        }),
    };
    for p in provisions {
        let spec_canon = kb.canonical_sort_sym(p.spec);
        let binds_op = provision_binds_any_op(kb, &p.spec_view);
        // KIND 1 — INSTANCE FACT: the provision itself BINDS an op, and that
        // op-valued binding IS the dictionary entry. A type-only provision
        // (`provides Stream[T = X]`) supplies no dictionary and never participates
        // as a fact, so existing `provides` / type-only `fact`s (e.g. Cell's
        // `provides Modifiable[T = Self]`) are never over-rejected. Its dispatch
        // carrier is the provision's own `sort_ref`: the loader DERIVES a
        // namespace-level `fact Spec[T = Carrier, …]`'s `sort_ref` from the carrier
        // binding, so `sort_ref` already IS the carrier.
        if binds_op {
            record(
                spec_canon,
                kb.canonical_sort_sym(p.carrier),
                Provider::Fact {
                    identity: match kb.value_fact_dedup_key(&p.spec_view) {
                        Some(application) => InstanceIdentity::Application(application),
                        None => InstanceIdentity::OwnFact(p.rid),
                    },
                    at: SpecApplication::of_view(kb, p.spec, &p.spec_view),
                },
            );
        }
        // The OP-LESS SPEC exemption, shared by kinds 2 and 3: a spec that declares
        // no ops has no dictionary to be ambiguous about — a bare carrier spec
        // (`sort W449Outer { sort C = ? }`) provided by two carriers is
        // binding-extraction plumbing, not a dispatch conflict. ASYMMETRIC with the
        // fact leg on purpose-of-record: the fact leg's peer gate is
        // `provision_binds_any_op`, which is per PROVISION rather than per SPEC, so
        // two facts binding a non-spec op on an op-less spec still collide while two
        // witnesses of it do not. Pre-existing, left as found — lifting `own_ops` to
        // the group would change the fact rule in that corner and needs its own
        // measurement.
        let spec_has_ops = own_ops.get(&p.spec).is_some_and(|ops| !ops.is_empty());
        if !spec_has_ops {
            continue;
        }
        // KINDS 2 AND 3 PARTITION the remaining provisions on ONE question — does
        // this provision name a dispatch carrier OTHER than its provider — asked
        // through the single owner of that criterion, which is also what
        // [`provision_supplier`] (dispatch) asks. A `match` rather than two `if`s so
        // the two kinds cannot both claim one provision, nor both miss it: missing it
        // is exactly what WI-859 fixes, and claiming it twice would make ONE
        // provision a group of two.
        match witness_dispatch_carrier(kb, p.spec, p.carrier, &p.spec_view) {
            // KIND 2 — WITNESS SORT, under an exemption that is POLICY, not
            // classification, and so is applied here rather than hidden inside the
            // classifier: a CONCRETE provider (with constructors) is a backend whose
            // VALUES carry their own sort, so value-directed dispatch distinguishes
            // them by the value. Two concrete backends providing one spec at the same
            // bindings is the existential / manifest-provider pattern (`MemStore` /
            // `DiskStore` provide `KVStore[K = String]`, design §5 — selected by the
            // `ensures` return), NOT an ambiguity. NOTE the mismatch, since it is what
            // bounds WI-838: the RATIONALE is about the GROUP (the value picks among
            // the candidates) while the GATE is PER CANDIDATE, so a concrete witness
            // beside an instance fact is exempted too even though no value
            // distinguishes those. Pinned as-is by
            // `concrete_witness_beside_a_fact_stays_exempt`; WI-838's scope was the
            // cross-kind BLIND SPOT, not the exemption's criterion, and widening it is
            // a design increment of its own.
            Some(carrier_canon) if !concrete.contains(&p.carrier) => record(
                spec_canon,
                carrier_canon,
                Provider::Witness(kb.canonical_sort_sym(p.carrier)),
            ),
            Some(_) => {}
            // KIND 3 — SELF-PROVIDER (WI-859, the prerequisite of 058 §3.6's
            // `one_default`): the provision's dispatch carrier IS the provider, so the
            // dictionary is the CARRIER'S OWN MEMBERS —
            // `sort Leaf { fact Desc[T = Leaf]; operation describe(…) = … }`.
            //
            // The criterion is `witness_dispatch_carrier == None` and NOT a second
            // reading of "provider is carrier", deliberately: [`provision_supplier`]
            // keys exactly this case at `canonical_sort_sym(provider)`, so grouping it
            // any other way would put the load check and the dispatch reader on
            // different carriers — the disagreement WI-838 exists to prevent. That
            // folds in the bare / own-param-bound provision (`provides Spec`,
            // `provides Spec[T = OwnParam]`, where no SORT is named): dispatch keys
            // those at the provider too.
            //
            // The CONCRETE-provider exemption is NOT applied here, and the asymmetry
            // is the point. It reads a concrete provider as a manifest BACKEND whose
            // values tell it apart from a rival backend; a self-provider is not a
            // rival backend but the carrier the group is keyed ON, so no value
            // distinguishes it from anything else in its group. Applying the exemption
            // would exempt nearly every real carrier and leave the kind empty —
            // WI-855's `Leaf` is concrete.
            None if !binds_op => {
                let carrier_canon = kb.canonical_sort_sym(p.carrier);
                record(
                    spec_canon,
                    carrier_canon,
                    Provider::SelfProvider(carrier_canon),
                )
            }
            // A carrier-keyed provision that BINDS an op is kind 1, recorded above.
            None => {}
        }
    }
    groups
}

/// WI-859 — the group compositions admitted DESPITE holding an unnameable candidate:
/// exactly one instance fact beside the carrier's own provision, and nothing else.
///
/// The nameability rule (058 §4.3) refuses a group holding a candidate no bracket can
/// spell, on the ground that two dictionaries need one selected. This composition is
/// the one where there need not BE two. A `SelfProvider` supplies whatever the CARRIER
/// owns, per op — which for a given op may be nothing — so `sort Pebble { entity
/// pebble(…); provides PartialEq[T = Pebble] }` beside a namespace-level `fact
/// PartialEq[T = Pebble, eq = pebbleEq]` is ONE dictionary written in two places, the
/// retroactive-instance shape WI-431 exists to support and WI-837 pins
/// (`a_type_only_provision_does_not_hide_a_later_eq_binding`, which asserts the fact's
/// `eq` ANSWERS). The group cannot tell that shape from a rival, because the question
/// is per-OP and a group is per-SPEC.
///
/// MEASURED before it was decided, over the stdlib and the whole corpus: this
/// composition occurs exactly twice, and the two are the two shapes —
/// `test.wi837.hidden.Pebble` (the fact completes a type-only self-provision, loads
/// clean, answers) and `test.wi837.ownplusfact.Pebble` (the fact rivals the carrier's
/// OWN `eq` member, and is already refused — `AmbiguousEqDispatch`). Refusing the
/// composition would have taken the first with the second.
///
/// So the RIVAL half stays owned by the readers that can count per op, which is where
/// §3.7's discipline puts it: `EqDispatchIndex` refuses at load for the `Eq` family
/// (no call site exists — dispatch fires from unification), `spec_op_suppliers_for_
/// carrier` is loud at the value-directed read for every other spec, and a
/// typer-classified call raises `UnselectedInstance`. Each is driven in
/// `wi859_self_provider_candidate_test`. This arm therefore admits no silence: it
/// admits a group whose conflict, if it has one, is refused by a check that can see it.
///
/// ASYMMETRIC with the fact + WITNESS pair, which is still refused at load
/// ([`LoadError::MixedProviderKinds`]) even though a MEMBERLESS witness supplies no
/// dictionary either and could be a completion by the same argument. Left as WI-838
/// found it: that leg's criterion is its own to widen, and doing it here would move a
/// verdict this phase measured as unchanged.
///
/// THE DEEPER ALTERNATIVE, recorded rather than taken. This arm exists because kind 3's
/// criterion is one notch coarser than its dispatch twin: [`Provider::SelfProvider`] is
/// recorded from the PROVISION, while `SupplyRoute::Own` is derived from
/// [`carrier_own_op`] — "the carrier actually has a member". Gating kind 3 on the
/// carrier owning at least one of the spec's ops would split this cell BY
/// CONSTRUCTION: a completion becomes a group of one (the size gate admits it) and a
/// rival a group of two (seen). It is not taken here because the rival half would then
/// need a VERDICT of its own — a new load refusal, which is the one thing WI-859 scoped
/// itself out of. Phase 8b meets the same fork when `self_provides` has to say whether
/// a carrier that owns no member self-provides at all.
fn fact_beside_self_provider_is_one_carrier(candidates: &[Provider]) -> bool {
    matches!(
        candidates,
        [Provider::Fact { .. }, Provider::SelfProvider(_)]
            | [Provider::SelfProvider(_), Provider::Fact { .. }]
    )
}

/// WI-842 (proposal 058 §4.9) — refuse two CARRIER-KEYED provisions of one spec that
/// bind one type parameter DIFFERENTLY, the ambiguity
/// [`provider_spec_view_bindings`] would otherwise decide by SOURCE ORDER.
///
/// The candidate set is exactly what that reader matches: provisions whose `sort_ref`
/// IS the carrier asked about, keyed canonically on (carrier, spec base) as the reader
/// keys them. A WITNESS provision therefore participates only under ITS OWN sort — two
/// witnesses of one spec are two carriers here, never a conflict — which is what keeps
/// this check clear of proposal 058 phase 3b: 3b lets NAMEABLE providers (witness
/// sorts) coexist and moves their refusal to the use site, while a carrier's own
/// provisions have no name to select and so stay refused at load.
///
/// SAME APPLICATION, not merely same spec — the distinction this check turns on, and
/// the one whose absence made a first cut refuse the STDLIB. A carrier may provide one
/// spec MANY times at different APPLICATIONS: `sort Console` holds
/// `provides Effect[T = ConsoleOutput]`, `[T = ConsoleError]` and `[T = ConsoleInput]`
/// (console.anthill:35-37), three genuine instances that differ in the spec's CARRIER
/// PARAM. So provisions are bucketed by their application first, and only a
/// disagreement WITHIN one bucket — same application, two answers for another param —
/// is a conflict.
///
/// WI-20261122-CXR5B — a WITNESS's provisions (decision 6: the provider heads none of the
/// bindings) are bucketed by their binding of EVERY type-var ([`SpecApplication`]), so within
/// a bucket only an operation binding can disagree. They were bucketed by the first type
/// parameter's binding, so `WB provides Coll[C = Foo, Elem = Int64, first = f1]` beside `Coll[C
/// = Foo, Elem = String, first = f2]` — two carriers, which a call tells apart by what it
/// fixes (decision 1 of `docs/design/spec-carrier-set.md`, d5) — was refused as binding `Elem`
/// and `first` two ways, and with `Elem` declared first it would have passed.
///
/// A provider's OWN provisions are bucketed by [`SpecApplication`] too. For a self-representing
/// spec that is one bucket: all are at the provider, so two that bind a type-var apart are two
/// readings of `Self.C` on one carrier (decision 7). For a spec with a dictionary, two that agree
/// where the provider heads a binding and bind another type-var apart — `C provides
/// Iter[Carrier = C, Element = Int64]` beside `[…, Element = String]` — are two carriers by the
/// model, and load (WI-20261122-CXR5B, the P readers): [`provider_spec_view_bindings`], the one
/// view per (provider, spec) its ~20 readers ask a value's own sort for, leaves out what they
/// bind apart ([`own_bindings_apart`]) where it kept the first written, and a projection off the
/// provider of such a member is refused naming both. Step 3 kept them one bucket, by the
/// bindings the provider heads (`SpecApplication::same_own_carrier`), until then. (The Console shape leaves this reader under-determined in a way
/// this ticket does not fix: asked for `Console`'s view of `Effect` it still answers
/// the first of three. That is not §4.9's defect — no op binding is being selected,
/// and MEASURED, no consumer asks — but it is the reason this reader cannot simply
/// be made loud on a second provision.)
///
/// AGREEMENT, not identity: two provisions binding a param to the same type are one
/// view (the reader merges them), so `provides Spec[T = C]` beside
/// `fact Spec[T = C, op = f]` is admitted — that PAIR is the shape whose second
/// binding used to hide behind the first. Comparison is deliberately CONSERVATIVE
/// (hash-consed identity, or two spellings of one sort): a structured binding written
/// two equivalent ways reads as a conflict rather than being waved through.
pub(super) fn check_provision_binding_agreement(
    kb: &KnowledgeBase,
    provisions: &[Provision],
) -> Vec<LoadError> {
    // (carrier, spec base) → the provisions' bindings, in source order so the
    // diagnostic lists the conflicting types the way the author wrote them.
    let mut groups: Vec<(
        (Symbol, Symbol),
        SmallVec<[(SpecApplication, SmallVec<[(Symbol, Value); 2]>); 2]>,
    )> = Vec::new();
    for p in provisions {
        let Some((base, bindings)) = unwrap_spec_view_value(kb, &p.spec_view) else {
            continue;
        };
        let key = (
            kb.canonical_sort_sym(p.carrier),
            kb.canonical_sort_sym(base),
        );
        let app = SpecApplication::of_view(kb, base, &p.spec_view);
        match groups.iter_mut().find(|(k, _)| *k == key) {
            Some((_, views)) => views.push((app, bindings)),
            None => groups.push((key, SmallVec::from_elem((app, bindings), 1))),
        }
    }
    let mut errors = Vec::new();
    for ((carrier, spec), views) in &groups {
        if views.len() < 2 {
            continue;
        }
        // One bucket per APPLICATION of a witness's provisions ([`SpecApplication`]), and per
        // carrier of the provider's own (`same_own_carrier`). A spec with no type params leaves
        // every provision in one bucket, which is right: they name one application by having no
        // application to differ in.
        let mut buckets: Vec<((bool, &SpecApplication), SmallVec<[&SmallVec<[(Symbol, Value); 2]>; 2]>)> =
            Vec::new();
        for (app, view) in views {
            let key = (app.is_own_of(kb, *carrier), app);
            let slot = buckets.iter_mut().find(|((own, a), _)| match (*own, key.0) {
                (false, false) => a.same(kb, app),
                (true, true) => a.same(kb, app),
                _ => false,
            });
            match slot {
                Some((_, vs)) => vs.push(view),
                None => buckets.push((key, SmallVec::from_elem(view, 1))),
            }
        }
        for (_, bucket) in &buckets {
            if bucket.len() < 2 {
                continue;
            }
            // Per PARAM SHORT NAME, because a param resolved in two import scopes can
            // carry two Symbols for one spec parameter — the same reason the readers
            // compare `short_name_of(local_name_of(param))`.
            let mut seen: Vec<(&str, SmallVec<[&Value; 2]>)> = Vec::new();
            for view in bucket {
                for (param, value) in view.iter() {
                    let short = short_name_of(kb.local_name_of(*param));
                    match seen.iter_mut().find(|(s, _)| *s == short) {
                        Some((_, vals)) => {
                            if !vals
                                .iter()
                                .any(|v| provision_bindings_agree(kb, *v, value))
                            {
                                vals.push(value);
                            }
                        }
                        None => seen.push((short, SmallVec::from_elem(value, 1))),
                    }
                }
            }
            for (param, vals) in seen {
                if vals.len() > 1 {
                    errors.push(LoadError::ConflictingProvisionBindings {
                        carrier: kb.qualified_name_of(*carrier).to_string(),
                        spec: kb.qualified_name_of(*spec).to_string(),
                        param: param.to_string(),
                        // Each as its clause wrote it, an alias leading the type.
                        values: vals
                            .iter()
                            .map(|v| declared_type_display(kb, v))
                            .collect(),
                    });
                }
            }
        }
    }
    errors
}

/// WI-842 — do two provision bindings name the SAME type? Hash-consed identity
/// first (structurally identical type views share one `TermId`), then the one
/// divergence that is not a real difference: a BARE sort name interned under two
/// Symbols. Anything else answers `false` — a parameterized type, an arrow, a row, a
/// tuple or a literal agrees by identity or not at all — see
/// [`check_provision_binding_agreement`] on why the conservative direction is the
/// safe one here.
///
/// The ONE owner of the question: [`subtype_provider_view`]'s route merge asks it too,
/// of two routes' values for one spec param — and that caller is why the bare-name arm
/// exists at all: a spec bound to one sort through two import scopes carries two
/// `TermId`s for one type, and reading those as a disagreement discards a legitimate
/// merged view (found by /code-review at the merge). So do the bare-spec sugar's two
/// readers of a carrier's bindings (WI-20260923-ZBWMC) — the loader's block pre-scan
/// and [`check_bare_spec_narrowings`] — which must agree on "one binding" or the check
/// would refuse a narrowing the block made.
///
/// WI-20260923-N3W68 (#3) — "bare" is the word that was missing. Both copies of this
/// predicate compared the HEAD sort of any sort-headed type (`sort_functor_of_view`
/// here, `load::sort_ref_functor` in the route merge — which also answers the functor of
/// ANY `Term::Fn`), so `List[T = Int64]` agreed with `List[T = String]`, and in the
/// route merge any two arrows agreed. MEASURED before the fix, both copies: one carrier
/// providing `Iter[Carrier = C, Element = List[T = Int64]]` and `[…, Element = List[T =
/// String]]` loaded clean or was refused depending only on which line came first, and so
/// did a carrier reaching one spec through two intermediates binding `P` to those two
/// types, or to `(Int64) -> Int64` and `(String) -> String`.
pub(crate) fn provision_bindings_agree<A: TermView, B: TermView>(
    kb: &KnowledgeBase,
    a: &A,
    b: &B,
) -> bool {
    // Hash-consed: one id is one type, and the pair a stored row gives is nearly always
    // that. Two carriers of one type are read structurally.
    if let (BindValue::Term(x), BindValue::Term(y)) = (a.as_bind_value(), b.as_bind_value()) {
        if x == y {
            return true;
        }
    } else if views_structurally_equal(kb, a, b) {
        return true;
    }
    match (type_head(kb, a), type_head(kb, b)) {
        (TypeHead::SortRef(x), TypeHead::SortRef(y)) => same_sort_canonical(kb, x, y),
        _ => false,
    }
}

/// One `anthill.reflect.SortProvidesInfo` fact, snapshotted before
/// [`check_provider_operations`]'s per-op walk (which interns short names,
/// mutating `kb` — it can't overlap the `rules_by_functor` borrow). `carrier` is
/// the provision's `sort_ref`: the PROVIDER sort for a `provides` block, and the
/// DERIVED carrier for a namespace-level instance fact. `spec_view` is the full
/// `SortView` as the fact holds it, on whichever carrier, kept so the op-coverage check
/// can read an INSTANCE FACT's op-valued bindings (`pure = optionPure`) — the dictionary
/// entries that back a spec op without the carrier owning it (WI-431).
pub(super) struct Provision {
    pub(super) carrier: Symbol,
    pub(super) spec: Symbol,
    pub(super) spec_view: Value,
    /// WI-1103 — the row's own fact, so the op-backing walk can ask whether it was
    /// DERIVED (`KnowledgeBase::is_unbacked_derived_provision`). Only that walk asks:
    /// coherence and binding agreement are about what the relation SAYS, and a
    /// derived row says it as loudly as a written one.
    pub(super) rid: RuleId,
}

/// What tells one instance of a spec from another in a coherence group.
#[derive(Clone, PartialEq, Debug)]
pub(super) enum InstanceIdentity {
    /// The application the instance is, read through the view: two provisions of one
    /// application share it whichever carrier each is held on — one written through a
    /// type alias and one written out are one instance — and only genuinely-differing
    /// ones collide.
    Application(crate::kb::term_view::GoalKey),
    /// The instance's own fact, for a view the fingerprint is no identity of
    /// ([`KnowledgeBase::value_fact_dedup_key`] says which): never another's, so two
    /// such instances are two candidates and are refused rather than taken for one.
    OwnFact(RuleId),
}

/// WI-838 / WI-859 — what supplies the dictionary for one `(spec, carrier)`. The
/// three kinds are compared by DIFFERENT identities, which is why the coherence
/// grouping holds this enum rather than a bare symbol.
#[derive(Clone, Debug)]
pub(super) enum Provider {
    /// WI-431 INSTANCE FACT — `fact Spec[T = Carrier, op = boundOp]`. It has NO
    /// NAME, so its identity is the full canonical application (the WI-419 / §5.4
    /// rule): see [`InstanceIdentity`].
    ///
    /// WI-20261122-CXR5B — `at` is the application of the spec it is, its binding of every
    /// type-var ([`SpecApplication`]): two facts of one provider are ambiguous only at ONE
    /// application, one carrier with two dictionaries. Not part of its identity, which the
    /// view already decides.
    Fact {
        identity: InstanceIdentity,
        at: SpecApplication,
    },
    /// WI-450 WITNESS SORT — `sort W provides Spec[T = Carrier]`, whose impls are
    /// W's own members. Two witnesses for one application share ONE hash-consed
    /// `spec_view` (the ops are not in the view), so identity is the provider SORT.
    Witness(Symbol),
    /// WI-859 SELF-PROVIDER — `sort C { provides Spec[T = C]; operation op … }`,
    /// whose impls are C's OWN members. The kind this grouping was one short of:
    /// it binds no op (so the [`Provider::Fact`] leg misses it) and its provider IS
    /// its carrier (so [`witness_dispatch_carrier`] returns `None` and the
    /// [`Provider::Witness`] leg misses it too), which is why a self-provider could
    /// never be one half of a refused pair whatever the other half was — MEASURED
    /// at WI-855, where a self-provider beside a rival loaded clean and tied only
    /// at dispatch.
    ///
    /// Identity is the carrier SORT — it is also the group's own carrier key, since
    /// the dictionary is the carrier's member set. Two self-provisions of one spec
    /// by one carrier are therefore ONE candidate, which is right: they name one
    /// member set, and a disagreement between their BINDINGS is
    /// [`LoadError::ConflictingProvisionBindings`]'s (WI-842), not a second
    /// dictionary.
    SelfProvider(Symbol),
}

/// A candidate is one candidate by its identity alone: a fact's application is read off the
/// view its identity is, so it adds nothing to the comparison.
impl PartialEq for Provider {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Provider::Fact { identity: a, .. }, Provider::Fact { identity: b, .. }) => a == b,
            (Provider::Witness(a), Provider::Witness(b)) => a == b,
            (Provider::SelfProvider(a), Provider::SelfProvider(b)) => a == b,
            _ => false,
        }
    }
}

impl Provider {
    /// WI-843 (058 §4.1 / §4.3) — can a use site SPELL this candidate?
    ///
    /// This is the coexistence rule itself, not a property of one diagnostic: a group
    /// whose every candidate is nameable may coexist and is refused only at a dispatch
    /// that selects none, because a tier-3 message can offer each of them; a group
    /// holding an unnameable one keeps the LOAD refusal, because a diagnostic listing
    /// a candidate the author cannot write is a dead end, not a fix.
    ///
    /// A `match` on purpose. Reading the rule off which of two per-kind COUNTERS
    /// happens to fire is how WI-838's blind spot was built — the grouping was
    /// generalised over kinds while the verdict stayed per-kind pair, so an
    /// unenumerated combination defaulted to ADMIT. §4.9 recorded that this grouping
    /// was one candidate kind short (the self-provider); WI-859 added it, and this
    /// match is where it had to answer.
    fn is_nameable(&self) -> bool {
        match self {
            // An instance fact has no name at all. Naming them (`fact AddM: Monoid[…]`)
            // is a possible later increment and explicitly out of scope (§4.3).
            Provider::Fact { .. } => false,
            // A witness sort's name IS the value a bracket binds.
            Provider::Witness(_) => true,
            // A self-provider is spelled by the CARRIER's own name — `[Spec = Leaf]`
            // is the bracket that selects it, the same channel §3.5 validates for a
            // witness (check 1 asks only that the named sort provides the spec at the
            // call's bindings, which a self-provider does by construction).
            Provider::SelfProvider(_) => true,
        }
    }
}

/// WI-450 — the canonical DISPATCH CARRIER a provision names when that provision
/// is a WITNESS, else `None`.
///
/// A provision is a WITNESS exactly when the spec's dispatch parameter
/// ([`spec_carrier_param`]) is bound to a sort DISTINCT from the provider — `sort TagCombiner
/// provides Combiner[T = Tag]` (carrier `Tag` ≠ provider `TagCombiner`). That
/// excludes (a) instance facts and normal self-providers, whose derived/own
/// carrier IS the provider, and (b) bare / carrier-less provisions (`provides
/// Store`), which name no dispatch carrier at all.
///
/// THE ONE OWNER of that criterion, which is why it is a free function rather
/// than inline at any caller: [`provision_supplier`] (dispatch, both the load-time
/// eq index and the per-call value-directed read), [`provision_binds_param_to_carrier`]
/// (the WI-424 carrier-param classification) and [`check_provider_operations`]'s
/// coherence grouping (load time) must agree about what a witness is. Before WI-838
/// each had its own copy of the two checks, which is the shape that produced the
/// cross-kind blind spot in the first place.
///
/// Carries NO policy: the coherence pass's two exemptions (an op-less spec, a
/// concrete provider) are applied at its own call site, where they are visible.
pub(super) fn witness_dispatch_carrier(
    kb: &KnowledgeBase,
    spec: Symbol,
    provider: Symbol,
    spec_view: &Value,
) -> Option<Symbol> {
    witness_dispatch_carrier_value(kb, spec, provider, spec_view).map(|(_, base)| base)
}

/// WI-860 — the base SORT of a spec view, carrier-neutrally: `crate::kb::load::
/// provides_spec_base_sym`'s answer for a `TermId`, and the same answer for the
/// OCCURRENCE carrier the resolver hands a matched `SortProvidesInfo.spec` back on.
///
/// A `pub(crate)` door onto [`unwrap_spec_view_value`] rather than a fifth decode of the
/// `SortView(base, …bindings)` shape — the builtin behind
/// `anthill.reflect.typing.provision_carrier_of` needs the spec sort to ask
/// [`provision_carrier`] anything, and deriving it any other way would be a second reading
/// of what a spec view is. (Only the BASE is taken here, which is the half `unwrap_spec_view_value` reads
/// identically on both carriers; the BINDINGS are not — see
/// [`provision_carrier_binding`].)
pub(crate) fn spec_view_base(kb: &KnowledgeBase, spec_view: &Value) -> Option<Symbol> {
    unwrap_spec_view_value(kb, spec_view).map(|(base, _)| base)
}

/// WI-860 — THE OWNER of the witness criterion, over any carrier.
///
/// [`witness_dispatch_carrier`] is its term-side entry point. It reads the single carrier
/// parameter, for dispatch, the coherence grouping and the supplier walk; where a provision
/// IS and whether it is its provider's own is [`provision_carrier`]'s, which 058 §3.6's
/// default rows and the reflect relations read (WI-20261122-CXR5B). A `SortProvidesInfo` fact's `spec` field reads as a
/// `TermId` through `fact_head_named_args` (the LOAD path) and as a `Value::Node`
/// OCCURRENCE when the resolver matches the same fact against a goal (the SLD path), so a
/// classifier reachable only from a `TermId` is reachable only from half its callers.
/// MEASURED: a first cut gated on `Value::Term` answered zero rows over 93 provisions,
/// and a second one that routed the SLD path through a decoder which DROPS non-term
/// bindings answered "self-provider" for every witness in the tree — both loading clean.
/// The agreement test in `wi860_default_provider_relations_test` is what showed each.
pub(crate) fn witness_dispatch_carrier_value(
    kb: &KnowledgeBase,
    spec: Symbol,
    provider: Symbol,
    spec_view: &Value,
) -> Option<(Value, Symbol)> {
    if !view_is_sort_view(kb, spec_view) {
        return None;
    }
    witness_at_param(kb, spec_carrier_param(kb, spec)?, provider, spec_view)
}

/// [`witness_dispatch_carrier_value`] once the carrier parameter is decided.
fn witness_at_param(
    kb: &KnowledgeBase,
    carrier_param: Symbol,
    provider: Symbol,
    spec_view: &Value,
) -> Option<(Value, Symbol)> {
    let (view, base) = provision_binding_at_param(kb, carrier_param, spec_view)?;
    let carrier_canon = kb.canonical_sort_sym(base);
    // Provider IS the carrier ⇒ a fact / normal self-provider, not a witness.
    (kb.canonical_sort_sym(provider) != carrier_canon).then_some((view, carrier_canon))
}

/// WI-860 — one `anthill.reflect.SortProvidesInfo` fact as 058 §3.6's defaults substrate
/// reads it. NAMED rather than a triple, because [`Provision`]'s own `carrier` field
/// holds the `sort_ref` — i.e. the PROVIDER — and handing that misnomer out, or handing
/// out an unlabelled `(Symbol, Symbol, TermId)`, would leave the pairing to a doc comment
/// (WI-869's lesson: type the pairing).
pub(crate) struct ProvisionRow {
    /// The `sort_ref`: the providing sort for a `provides` clause, the DERIVED carrier
    /// for a namespace-level instance fact.
    pub provider: Symbol,
    /// The spec's base sort.
    pub spec: Symbol,
    /// The full `SortView` the provision carries, on whichever carrier its fact holds it.
    pub spec_view: Value,
}

/// WI-860 (058 §3.6) — do two carrier views describe any carrier IN COMMON? The
/// `one_default` check's criterion: `List[T = E]` and `List[T = Int64]` overlap and are
/// two defaults for one family, while `List[T = Int64]` and `List[T = String]` are
/// disjoint and coexist.
///
/// NOT [`unify_types`], and not because of the carrier: a type PARAMETER is not a logic
/// var in this substrate — `List[T = E]` stores `E` as a `Ref` to the param symbol — so
/// the unifier reads `E` and `Int64` as different, which is the opposite of what a
/// default row means by it. [`is_type_param_value`] is the established "abstract here"
/// reading (the dispatch matcher's candidate leniency), applied at every level.
///
/// ENROLLED IN THE BINDING-KEY RULE (WI-726/764/768/769/825/826): the per-param lookup is
/// [`binding_for_param`] under [`BindingKeyMatch::for_bases`], not a hand-rolled
/// short-name `find`. Lives HERE rather than in `kb::defaults` for that reason — the rule
/// and its base gate are this module's, and the enrollment list in `binding_for_param`'s
/// doc is only honest if a new walk joins it instead of spelling a seventh copy. A
/// label-only spelling would also miss the WI-726 pair (canonical `Relation.T` vs a
/// written bare `T`), so two colliding defaults keyed by different producers would
/// silently coexist.
///
/// The two shapes a carrier view takes are MEASURED, not assumed: over the stdlib, the
/// Rust bindings and WI-860's fixtures every carrier is either a bare name (`Ref(S)` or
/// the nullary `Fn{S}` a minted name term is — both occur, which is why the base is
/// compared rather than the term id) or an application `Fn{S, named}` with no positional
/// args. No carrier arrives `SortView`-wrapped, so no wrapper is peeled here.
///
/// An omitted binding means ANY (058 §3.4's omission-means-any, the reading
/// `check_sort_type_args` enforces), so a view binding fewer parameters is the more
/// general one and overlaps the other.
///
/// Structural, and deliberately WITHOUT a shared binding environment: `List[T = Pair[A =
/// E, B = E]]` and `List[T = Pair[A = Int64, B = String]]` read as overlapping where a
/// real unifier refuses them (one `E`, two values). That errs toward REFUSING a pair of
/// default marks, so the cost is deleting one mark on a carrier that repeats a parameter
/// — never a silent wrong answer. Stated rather than discovered.
pub(crate) fn carrier_views_overlap<A: TermView, B: TermView>(
    kb: &KnowledgeBase,
    a: &A,
    b: &B,
) -> bool {
    if let (BindValue::Term(x), BindValue::Term(y)) = (a.as_bind_value(), b.as_bind_value()) {
        if x == y {
            // Hash-consed: identical structure is one id.
            return true;
        }
    }
    if is_type_param_view(kb, a) || is_type_param_view(kb, b) {
        return true;
    }
    let (Some((base_a, args_a)), Some((base_b, args_b))) =
        (carrier_view_parts(kb, a), carrier_view_parts(kb, b))
    else {
        return structural_views_overlap(kb, a, b);
    };
    // `for_bases` IS the base gate: `Label` exactly when the two bases are one canonical
    // sort, which is also the mode the per-param lookup must run in (two views of one
    // family may key one slot with the canonical param symbol and a bare last segment).
    let key_match = BindingKeyMatch::for_bases(kb, base_a, base_b);
    if !matches!(key_match, BindingKeyMatch::Label) {
        return false;
    }
    args_a.iter().all(
        |(param, va)| match binding_for_param(kb, &args_b, *param, key_match) {
            Some(vb) => carrier_views_overlap(kb, va, vb),
            None => true,
        },
    )
}

/// Two carrier views that are neither a parameter nor a carrier application — an arrow, a
/// tuple, a row, a value in a type position. Two ARROWS overlap where their parts pair as the
/// provision lookup pairs them ([`arrow_part_pairs`]: the parameters by position, the names
/// lining up or one list written without names, then the result) and each pair overlaps,
/// and where their rows can be one row ([`rows_overlap`]); two TUPLES where they align as unification aligns them ([`TupleAlign::EQUALITY`]:
/// one width, the labels one position by position) and each pair of components overlaps — a
/// named tuple is another type than the positional one. Anything else
/// overlaps exactly when it is one type: the id test where both are hash-consed, and the same
/// test read structurally where one rides another carrier (a default's stored row against a
/// goal's own argument).
///
/// The arrow pairing is no equivalence — `(Int64, Int64) -> Int64` pairs with `(p: Int64, q:
/// Int64) -> Int64` and with `(x: Int64, y: Int64) -> Int64`, which do not pair with each
/// other — and this relation is asked of two views at a time, so it needs none: two default
/// marks at the two named lists coexist, and a call at the unnamed one is served by both and
/// takes neither ([`crate::kb::defaults::default_provider_for`]'s exactly-one rule). Compared
/// structurally, an arrow written with names and one written without were two carriers to
/// this relation and one to the lookup: a default at one did not answer a call the lookup
/// served it at.
fn structural_views_overlap<A: TermView, B: TermView>(kb: &KnowledgeBase, a: &A, b: &B) -> bool {
    match (type_head(kb, a), type_head(kb, b)) {
        (TypeHead::Arrow, TypeHead::Arrow) => arrow_part_pairs(kb, a, b).is_some_and(|pairs| {
            let (row_a, row_b) = &pairs.rows;
            pairs.parts.iter().all(|(x, y)| carrier_views_overlap(kb, x, y))
                && rows_overlap(kb, row_a, row_b)
        }),
        (TypeHead::NamedTuple, TypeHead::NamedTuple) => {
            let (fields_a, fields_b) = (named_tuple_fields(kb, a), named_tuple_fields(kb, b));
            align_named_tuple_slots(kb, &fields_a, &fields_b, TupleAlign::EQUALITY).is_some_and(
                |slots| {
                    aligned_pairs(&slots, &fields_a, &fields_b)
                        .all(|(x, y)| carrier_views_overlap(kb, x, y))
                },
            )
        }
        _ => views_structurally_equal(kb, a, b),
    }
}

/// Can two arrows' rows be one row at some call? Two closed rows where their labels and their
/// absences pair one to one, each pair overlapping; a row open at a tail where its labels and
/// absences are among the other's — the tail takes the rest, which is what a call binds a
/// provider's row parameter to; two open rows always. A row not read as one ([`row_atoms`])
/// overlaps only what it is structurally equal to.
fn rows_overlap(kb: &KnowledgeBase, a: &Value, b: &Value) -> bool {
    let (Some(ra), Some(rb)) = (row_atoms(kb, a), row_atoms(kb, b)) else {
        return views_structurally_equal(kb, a, b);
    };
    // Each of `xs` paired with its own of `ys`, in order; `exact`, nothing of `ys` left over.
    let pair = |xs: &[Value], ys: &[Value], exact: bool| {
        if xs.len() > ys.len() || (exact && xs.len() != ys.len()) {
            return false;
        }
        let mut left = vec![true; ys.len()];
        xs.iter().all(|x| {
            let Some(i) = (0..ys.len()).find(|&i| left[i] && carrier_views_overlap(kb, x, &ys[i]))
            else {
                return false;
            };
            left[i] = false;
            true
        })
    };
    match (ra.open, rb.open) {
        (true, true) => true,
        (false, false) => pair(&ra.present, &rb.present, true) && pair(&ra.absent, &rb.absent, true),
        (true, false) => pair(&ra.present, &rb.present, false) && pair(&ra.absent, &rb.absent, false),
        (false, true) => pair(&rb.present, &ra.present, false) && pair(&rb.absent, &ra.absent, false),
    }
}

/// The bucket of a carrier view: its base sort, or — for a carrier that is no sort — its
/// structural head, a tuple or an arrow. 058 §3.6's default rows of a spec are partitioned by
/// it ([`default_row_key`]); within a bucket [`carrier_views_overlap`] decides, the bucket only
/// keeping it from comparing carriers of two families.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum CarrierBucket {
    Sort(Symbol),
    Tuple,
    Arrow,
}

/// The [`CarrierBucket`] of a carrier view, `None` for a view that is no carrier — a type
/// parameter, a row, a value.
pub(crate) fn carrier_view_bucket<V: TermView>(kb: &KnowledgeBase, view: &V) -> Option<CarrierBucket> {
    if let Some((base, _)) = carrier_view_parts(kb, view) {
        return Some(CarrierBucket::Sort(kb.canonical_sort_sym(base)));
    }
    structural_bucket(kb, view)
}

/// The bucket of a type that is no sort: a tuple's or an arrow's head, `None` for any other.
pub(super) fn structural_bucket<V: TermView>(kb: &KnowledgeBase, view: &V) -> Option<CarrierBucket> {
    match type_head(kb, view) {
        TypeHead::Arrow => Some(CarrierBucket::Arrow),
        TypeHead::NamedTuple => Some(CarrierBucket::Tuple),
        _ => None,
    }
}

/// A carrier view as `(base sort, named bindings)` — [`parameterized_parts`] widened by
/// the BARE case, which that function answers `None` for (it requires named args, and a
/// bare carrier has none). Positional args are dropped rather than compared because a
/// carrier view has none; measured over the whole corpus at WI-860.
pub(super) fn carrier_view_parts<V: TermView>(
    kb: &KnowledgeBase,
    t: &V,
) -> Option<(Symbol, SmallVec<[(Symbol, Value); 2]>)> {
    if let Some((base, _, named)) = parameterized_parts(kb, t) {
        return Some((base, named));
    }
    // A bare name, in any spelling of it.
    view_ref_symbol(kb, t).map(|s| (s, SmallVec::new()))
}

/// WI-20260823-TR8CF — the provisions OF `spec`, as `(provider, spec view)`, through the
/// keyed provider index ([`super::provides_index::provides_rows_of_spec`]) rather than a
/// walk of the whole relation: what `region::region_sorts` reads, one bucket per sort.
pub(crate) fn provisions_of_spec(kb: &KnowledgeBase, spec: Symbol) -> Vec<(Symbol, Value)> {
    super::provides_index::provides_rows_of_spec(kb, spec)
        .map(|row| (row.provider, row.spec_view))
        .collect()
}

/// WI-860 — every provision, as [`ProvisionRow`]s.
///
/// A thin wrapper over [`collect_provisions`] so the defaults pass walks the provision
/// relation through THIS module's decoder rather than spelling a fourth one.
pub(crate) fn all_provisions(kb: &KnowledgeBase) -> Vec<ProvisionRow> {
    collect_provisions(kb)
        .into_iter()
        .map(|p| ProvisionRow {
            provider: p.carrier,
            spec: p.spec,
            spec_view: p.spec_view,
        })
        .collect()
}
