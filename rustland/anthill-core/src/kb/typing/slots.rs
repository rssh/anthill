//! Seeding a call's type arguments and requirement slots: written brackets, slot
//! selections, named-slot binding and forwarding, and their validation.

use super::*;

/// Full operation info for type checking: params with types, return type, effects.
pub(super) struct OperationInfoFull {
    pub(super) params: Vec<(Symbol, Value)>, // (param_name, param_type); WI-341 carrier-agnostic
    pub(super) return_type: Value,           // WI-341 carrier-agnostic
    pub(super) effects: Vec<Value>,
    /// Operation-level type parameters in declaration order, as
    /// `(name, the parameter's own logical variable)` pairs. WI-849 — a `Var`,
    /// not a `Term::Var` TermId; see [`crate::kb::op_info::OpInfoRecord::type_params`].
    /// A reader that needs a term carrier (to unify against, or to walk with the
    /// term-typed `walk_type_deep`) allocs `Term::Var(v)`, which hash-conses to
    /// the identical TermId the loader built.
    pub(super) type_params: Vec<(Symbol, Var)>,
    /// WI-539: precondition (`requires`) clauses, for call-site contract checking
    /// (proposal 050 "operation call" rule). Carries the auto-inferred
    /// `EffectsRuntime[…]` and spec `Spec[C=T]` requires too; the call-site check
    /// filters to the VALUE goals (`is_value_precondition_clause`) — spec/typeclass
    /// requires are dispatched / coverage-checked elsewhere (WI-343 / WI-325).
    pub(super) requires: Vec<Value>,
}

/// WI-849 — an operation type parameter as the TERM carrier the term-typed APIs take
/// (`walk_type_deep`, `TermIdView`, `unify_types`). The table itself holds each
/// parameter's `Var`, which is its whole content; this is the one-line bridge for a
/// reader that needs it wrapped.
///
/// NOT a lossy re-materialization: the term is hash-consed, so this returns the
/// IDENTICAL `TermId` the loader built for that parameter. Two consequences the callers
/// depend on — `unify_types`' `Value::Term{x} == Value::Term{y}` identity fast-path
/// stays reachable, and the effect-row-parameter test in cpp-gen still sees one variable
/// in both the row and the table.
///
/// Looks the term up WITHOUT refcounting it (WI-849 review): every caller is a per-node
/// typer path that merely reads a parameter it already holds via the `OperationInfo`
/// record, and `alloc`'s increment-on-hit would inflate those refcounts monotonically
/// across a type-check, pinning the slots forever. The var term is alive for the same
/// reason it is readable — the fact this record was decoded from holds it — so the
/// `alloc` fallback is for a KB where that fact has since been retracted, not a case any
/// caller here is expected to hit.
/// WI-20260904-02ERR: interning a `Term::Var`. This used to be the ONLY way a variable
/// could reach a type slot, which is why it was reached unconditionally for brand-new
/// `VarId`s its own doc said no caller was expected to hit. A type slot now takes
/// `KnowledgeBase::type_var_child` instead, and this remains only for the callers that
/// genuinely want the INTERNED term (a stored/DeBruijn spine).
pub(super) fn type_param_var_term(kb: &mut KnowledgeBase, v: Var) -> TermId {
    kb.alloc_or_find_var_term(v)
}

/// Look up complete OperationInfo for a functor.
/// Thin wrapper over `kb::op_info::lookup_operation_info` for the
/// fields the typer cares about (params + return + effects, no body).
pub(super) fn lookup_operation_info_full(
    kb: &KnowledgeBase,
    functor: Symbol,
) -> Option<OperationInfoFull> {
    let rec = crate::kb::op_info::lookup_operation_info(kb, functor)?;
    Some(OperationInfoFull {
        params: rec.params,
        return_type: rec.return_type,
        effects: rec.effects,
        type_params: rec.type_params,
        requires: rec.requires,
    })
}

/// Seed `subst` from `op[bindings](args)` call sites: named bindings
/// match by name, positional by declaration order. Names that don't
/// match any declared type-param produce a `NoSuchTypeParam` error so
/// the user sees the typo rather than a silent return-type Var leaking
/// to the caller.
///
/// WI-839 — EVERY binding is now accounted for, and the two ways one used to
/// vanish were both "the callee has nothing to bind it to":
///   * `op.type_params.is_empty()` short-circuited the whole list, so a bracket on a
///     param-less callee (`plain[Bogus = Int64](n)`) — and on a callee whose params
///     are its enclosing SORT's rather than its own (`Box.mk[Bogus = Int64](5)`) —
///     loaded clean. Deleted: an unmatched NAMED key is `NoSuchTypeParam` whatever
///     the callee declares, which is exactly the diagnostic the non-empty case
///     already gave.
///   * an over-applied POSITIONAL `continue`d. It gets `ExcessCallTypeArgs` — its own
///     variant, because an unmatched positional has no key to put in a message.
///
/// A callee that is not an operation at all never gets here — `check_apply_iter`
/// refuses its bracket before classification (`TypeArgsOnNonOperation`).
///
/// WI-841 (058 §9 phase 2) added the other two things a key can name, so the bracket
/// is now a REQUIREMENT-SLOT channel as well as a type-argument one:
///   * rung (1) spans TWO SCOPES — the operation's declared parameters **and its
///     enclosing sort's**. Measured before: `Box.mk[T = String](5)` on `sort Box {
///     sort T = ? }` was `unknown type-param 'T'`, so §5.3's construction-site
///     selection had nothing to stand on. The two scopes never both answer: a
///     colliding pair is refused at the DECLARATION (`check_op_type_param_shadowing`,
///     WI-840), which is why appending one list to the other cannot capture silently.
///   * rung (2) is a spec SHORT NAME among the callee's anonymous requirement slots
///     ([`resolve_call_type_arg_targets`]).
/// A key that answers neither is `NoSuchTypeParam`, exactly as before.
///
/// The SELECTIONS a bracket makes are RETURNED, not applied here: their consumer is
/// [`resolve`]'s step 0 (§4.5), reached later in this same `check_apply_iter` through
/// the dispatch and dict-build paths. A named slot's binding does BOTH — it unifies
/// the parameter (so the witness is part of the type, §4.7) and selects the provider.
///
/// The binding itself — its discarded unify verdict, and the one fault that is read —
/// is [`seed_bracket_bindings`]', shared with a constructor's bracket.
pub(super) fn seed_op_type_args(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    env: &TypingEnv,
    op: &OperationInfoFull,
    occ: &Rc<NodeOccurrence>,
    fn_sym: Symbol,
    span: Option<Span>,
) -> Result<Vec<InstanceSelection>, TypeError> {
    let Some(type_args) = call_type_args_of(occ) else {
        return Ok(Vec::new());
    };
    // A POSITIONAL takes the next parameter no key took, in the one list a key names:
    // the operation's own, then its sort's. `TypeValue.type_value[Option[T = E]]()` binds
    // the spec's `T` as `type_value[T = Option[T = E]]()` does, and `Cell.empty[Int64]()`
    // the sort's `V`; it was refused as over-applied, the positional reaching the
    // operation's own parameters alone.
    let declared = call_bracket_scopes(kb, op, fn_sym);
    let slots = callee_requirement_slots(kb, fn_sym);
    let scope = BracketScope {
        declared: &declared,
        slots: &slots,
    };
    seed_bracket_bindings(kb, subst, env, type_args, &scope, fn_sym, span)
}

/// WHAT A CALL SITE'S OWN BRACKET AND RECEIVER BIND, for the hints its arguments are typed
/// from: `keep[V = (x: Int64) -> Int64](inc)` and `Hold[V = (x: Int64) -> Int64].keep(inc)`
/// over `keep(f: V)` say that `f` is an arrow, and a bare operation name there is lifted
/// against it. The call binds these before it reads any argument ([`check_apply_iter`]), so
/// the hint reads them first too.
///
/// `None` where the call writes neither, where they bind nothing, and where the call
/// refuses one of them — which its own check reports; a hint is not the place.
pub(super) fn call_site_bindings_for_hint(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    op: &OperationInfoFull,
    occ: &Rc<NodeOccurrence>,
    fn_sym: Symbol,
) -> Option<Substitution> {
    if call_type_args_of(occ).is_none() && call_recv_type_of(occ).is_none() {
        return None;
    }
    let mut subst = Substitution::new();
    seed_op_type_args(kb, &mut subst, env, op, occ, fn_sym, None).ok()?;
    let parent = impl_parent_sort_of_op(kb, fn_sym);
    seed_receiver_type_args(kb, &mut subst, env, occ, parent, fn_sym, None).ok()?;
    (!subst.is_empty()).then_some(subst)
}

/// The instances a CONSTRUCTION names for its fields' hints ([`constructor_instance_for_hint`]).
pub(super) struct ConstructionInstance {
    /// Its sort at what the node's own bracket and receiver bind: what the construction
    /// itself fixes (WI-20261013-M32C2 — a literal field's slot is read here).
    pub(super) fixed: Value,
    /// The same, then at what `expected` says of the rest.
    pub(super) expected: Value,
}

/// The instance a CONSTRUCTION names for its fields' hints: its sort at what the node's own
/// bracket and receiver bind, then at what `expected` says of the rest. `None` where the
/// node writes neither — its fields are then hinted from the expectation alone, as before
/// — and where the checker refuses what it writes, which hints nothing more than that.
///
/// `Hold.holdf[V = (x: Int64) -> Int64](inc)` over `entity holdf(f: V)` reads `f` as that
/// arrow, and `Box[V = Colour.red].mk(red(v: 1))` reads `v` as the variant.
///
/// Both instances come from one seeding of the bracket and the receiver: the
/// [`ConstructionInstance::fixed`] one before the expectation is read, the other after.
pub(super) fn constructor_instance_for_hint(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    ctor_sym: Symbol,
    expected: &Option<Value>,
) -> Option<ConstructionInstance> {
    if call_type_args_of(occ).is_none() && call_recv_type_of(occ).is_none() {
        return None;
    }
    let sort = kb.sort_of_constructor(ctor_sym)?;
    let mut subst = Substitution::new();
    seed_constructor_type_args(kb, &mut subst, env, occ, Some(sort), ctor_sym, None).ok()?;
    seed_receiver_type_args(kb, &mut subst, env, occ, Some(sort), ctor_sym, None).ok()?;
    let own = Value::term(own_application(kb, sort));
    let fixed = walk_type_deep_value(kb, &subst, &own);
    let expected = match expected {
        Some(exp) => {
            let mut probe = subst.clone();
            if unify_types(kb, &mut probe, &own, exp) {
                walk_type_deep_value(kb, &probe, &own)
            } else {
                fixed.clone()
            }
        }
        None => fixed.clone(),
    };
    Some(ConstructionInstance { fixed, expected })
}

/// 060.1 §2 — A CITATION'S BRACKET READS WHAT THE RULE DECLARES, as a call's reads what
/// the operation declares: `cmp[A = Int64](1, 5)` binds the parameter the head's introducer
/// names, and `cmp[WeakOrd = down](x, y)` hands the requirement its guard states the
/// caller's `down`, or a witness's dictionary. A key that names nothing the relation
/// declares is refused as on an operation.
///
/// `params` is each declaring clause's variable for each parameter, opened for this
/// citation ([`relation_columns_and_params`]): the bracket binds one variable per name, and
/// every clause's is met with it. Answers the selections, which the citation's routes pin
/// where they route a guard's read ([`citation_requirement_routes`]).
pub(super) fn seed_rule_citation_bracket(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    relation: Symbol,
    params: &[(Symbol, Value)],
    span: Option<Span>,
) -> Result<Vec<InstanceSelection>, TypeError> {
    let Some(type_args) = call_type_args_of(occ) else {
        return Ok(Vec::new());
    };
    let qn = kb.qualified_name_of(relation).to_string();
    let rids = kb.rule_ids_by_qn(&qn);
    // The relation's one list (§8.4), by bare name, each on a variable of its own.
    let names: Vec<Symbol> = rids
        .iter()
        .map(|&rid| kb.rule_type_params(rid))
        .find(|list| !list.is_empty())
        .map(|list| list.iter().map(|(n, _)| *n).collect())
        .unwrap_or_default();
    let declared: Vec<(Symbol, Var)> = names
        .iter()
        .map(|&name| (name, Var::Global(kb.fresh_var(name))))
        .collect();
    // Each spec the clauses' guards state, as many times as one clause states it: an unnamed
    // requirement, reached by its sort's short name, which names more than one where a clause
    // writes two (060.1 §8.5, as two of an operation's `requires` lines are two slots).
    let mut specs: Vec<(Symbol, usize)> = Vec::new();
    // A requirement written under a name (§8.6), by its name: `cmpN[up = down](…)`.
    let mut named: Vec<(Symbol, Symbol)> = Vec::new();
    for &rid in &rids {
        let mut here: Vec<(Symbol, usize)> = Vec::new();
        for r in kb.rule_provider_requirements(rid).to_vec() {
            let Some(spec) = sort_functor_of_view(kb, &TermIdView(r.instance)) else {
                continue;
            };
            if let Some(name) = r.name {
                if !named.iter().any(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(name)) {
                    named.push((name, spec));
                }
                continue;
            }
            match here.iter_mut().find(|(s, _)| same_sort_canonical(kb, *s, spec)) {
                Some((_, n)) => *n += 1,
                None => here.push((spec, 1)),
            }
        }
        for (spec, n) in here {
            match specs.iter_mut().find(|(s, _)| same_sort_canonical(kb, *s, spec)) {
                Some((_, most)) => *most = (*most).max(n),
                None => specs.push((spec, n)),
            }
        }
    }
    let slots: Vec<CalleeSlot> = specs
        .into_iter()
        .flat_map(|(spec, n)| std::iter::repeat_n(spec, n))
        .map(|spec| CalleeSlot {
            spec,
            named: false,
            key: SelectedSlot::Unnamed,
            source: CalleeSlotSource::RuleGuard,
        })
        .collect();
    let scope = BracketScope {
        declared: &declared,
        slots: &slots,
    };
    // An entry keyed by a named requirement selects its provider: a witness, or a requirement of
    // the citing declaration by its name, as a named slot of an operation is selected.
    let (by_name, rest): (Vec<(Option<Symbol>, Value)>, Vec<(Option<Symbol>, Value)>) =
        type_args.iter().cloned().partition(|(key, _)| {
            key.is_some_and(|k| named.iter().any(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(k)))
        });
    let mut selections = seed_bracket_bindings(kb, subst, env, &rest, &scope, relation, span)?;
    for (key, value) in by_name {
        let key = key.expect("partitioned on a key");
        let (binder, spec) = *named
            .iter()
            .find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(key))
            .expect("partitioned on a named requirement");
        let Some(provider) =
            validate_written_selection(kb, env, relation, spec, &value, false, span)?
        else {
            continue;
        };
        let (witness_slots, args) = match provider {
            SelectedProvider::Witness(witness) => (
                witness_value_slot_selections(kb, relation, witness, &value, span)?,
                witness_type_args(kb, witness, &value),
            ),
            SelectedProvider::Enclosing(_) => (Vec::new(), Vec::new()),
        };
        push_selection(
            kb,
            &mut selections,
            spec,
            SelectedSlot::Named(binder),
            provider,
            witness_slots,
            args,
            relation,
            span,
        )?;
    }
    for (name, var) in &declared {
        let bound = Value::Var(*var);
        let written = walk_type_deep_value(kb, subst, &bound);
        if resolved_var(kb, &written).is_some() {
            continue;
        }
        let name_text = kb.local_name_of(*name).to_string();
        let clause_params: Vec<Value> = params
            .iter()
            .filter(|(n, _)| kb.local_name_of(*n) == name_text)
            .map(|(_, p)| p.clone())
            .collect();
        for clause_param in &clause_params {
            if !unify_types(kb, subst, clause_param, &bound) {
                let fixed = walk_type_deep_value(kb, subst, clause_param);
                return Err(TypeError::Other {
                    site: TypeError::here(),
                    span,
                    context: TypeErrorContext::rule(relation, RuleField::Whole),
                    expected: format!("a binding of `{name_text}` that the relation's clauses admit"),
                    actual: format!(
                        "the bracket binds `{name_text}` to {}, and a clause of `{}` fixes it to {}",
                        type_display_name_value(kb, &written),
                        kb.qualified_name_of(relation),
                        type_display_name_value(kb, &fixed),
                    ),
                });
            }
        }
    }
    Ok(selections)
}

/// What the bracket written on a callee may bind: the parameters a key names or a
/// positional counts, and the requirement slots a key selects.
struct BracketScope<'a> {
    /// The declared type parameters, by bare name, in the order a positional counts.
    declared: &'a [(Symbol, Var)],
    /// The requirement slots a key may select by spec short name.
    slots: &'a [CalleeSlot],
}

/// A CONSTRUCTOR'S BRACKET BINDS ITS SORT'S PARAMETERS, as an operation's bracket binds
/// the operation's and its sort's: `Box.mk[V = Int64](5)` is the construction
/// `Box[V = Int64].mk(5)` is, the field checked at the binding and the value a
/// `Box[V = Int64]`. A constructor declares no type parameters, so the sort's are the
/// whole list, and a key naming none of them is refused as it is on an operation.
///
/// NO REQUIREMENT SLOT BY SPEC SHORT NAME. An anonymous requirement of the sort is no
/// parameter of the type and the built value carries no dictionary, so a selection made
/// at the construction would be held by nothing; such a key is refused with the rest. A
/// slot the sort NAMES is a parameter, and binding it here selects as it does in a type.
///
/// BEFORE THE RECEIVER'S ([`seed_receiver_type_args`]), as on an operation call, so a
/// parameter both write differently is reported as the two written sources.
pub(super) fn seed_constructor_type_args(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    parent: Option<Symbol>,
    ctor_sym: Symbol,
    span: Option<Span>,
) -> Result<(), TypeError> {
    let Some(type_args) = call_type_args_of(occ) else {
        return Ok(());
    };
    let declared = match parent {
        Some(sort) => sort_bracket_params(kb, sort),
        None => Vec::new(),
    };
    let scope = BracketScope {
        declared: &declared,
        slots: &[],
    };
    // A named slot's selection is read back out of σ where the requirement is asked
    // ([`selections_from_slot_bindings`]), as a receiver's binding of it is.
    seed_bracket_bindings(kb, subst, env, type_args, &scope, ctor_sym, span)?;
    Ok(())
}

/// WI-20261127-3R78F — what the bracket `type_args` on a call of a body-less operation of
/// `spec` binds and selects, read with no operation ([`dictionary_at_selection`]), and each
/// selection held to the goals it is for ([`check_selections_at_slots`]): the bracket's own
/// reading ([`seed_bracket_bindings`]) in the scope such a call's bracket has at the spec —
/// the spec's own type parameters, which a key or a positional binds; the spec's `requires`,
/// which a key of a required spec's short name selects; and the spec itself as the
/// requirement its dispatch fills ([`CalleeSlotSource::Dispatch`]). What an operation adds
/// to that scope — its own parameters and `requires` — is not there: a key naming one is
/// refused, as at a callee that declares none.
pub(super) fn spec_dispatch_bracket(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    spec: Symbol,
    type_args: &[(Option<Symbol>, Value)],
) -> Result<(Substitution, Vec<InstanceSelection>), TypeError> {
    let declared = sort_bracket_params(kb, spec);
    // The frame a body-less spec operation's call has, written outside any provision block
    // ([`op_dict_entries`]): the spec's own chain.
    let frame = CalleeFrame::of_sort(kb, spec, None);
    let mut slots: Vec<CalleeSlot> = Vec::new();
    push_sort_slots(kb, spec, &frame, true, &mut slots);
    let scope = BracketScope {
        declared: &declared,
        slots: &slots,
    };
    let mut subst = Substitution::new();
    let selections = seed_bracket_bindings(kb, &mut subst, env, type_args, &scope, spec, None)?;
    // The selection's binding-precise half, held to the goals the selections are for.
    check_selections_at_slots(kb, &subst, spec, &slots, &selections, None)?;
    Ok((subst, selections))
}

/// The type parameters `sort` declares, by bare name, with the variable each is
/// published under — what a bracket's key names and its positional counts.
fn sort_bracket_params(kb: &mut KnowledgeBase, sort: Symbol) -> Vec<(Symbol, Var)> {
    // Read out of the memo first: `kb.intern` below needs `&mut kb`, and the pairs are
    // an owned `Rc` snapshot, so nothing borrows `kb` across the loop.
    let pairs: Vec<(String, Var)> = sort_type_params_as_pairs(kb, sort)
        .iter()
        .filter_map(|(qualified, target)| match kb.get_term(*target) {
            Term::Var(v) => Some((
                short_name_of(kb.qualified_name_of(*qualified)).to_string(),
                *v,
            )),
            _ => None,
        })
        .collect();
    pairs
        .into_iter()
        .map(|(short, var)| (kb.intern(&short), var))
        .collect()
}

/// The shared body of [`seed_op_type_args`] and [`seed_constructor_type_args`]: resolve
/// each written binding to its target in `scope`, bind the parameters, and return the
/// selections the bindings make.
///
/// LIMIT, stated because the docs of the two callers would otherwise overclaim:
/// `unify_types`' verdict is discarded here, as it is at every seeding site (WI-367 /
/// WI-379 depend on a failed unify against an already-pinned slot being a no-op). What
/// [`resolve_call_type_arg_targets`] guarantees is that each written binding reaches a
/// DISTINCT declared parameter — so no binding is contradicted by a SIBLING binding.
/// A binding contradicted by an ARGUMENT or by the expected type is caught downstream,
/// by the WI-385/WI-836 conformance checks, not here.
///
/// WI-20260911-7TN1Q — ONE EXCEPTION, and it is narrow by construction: a value that
/// MENTIONS the parameter it binds. The occurs check refuses that binding, and a
/// discarded `false` made the refusal silent, so the leg below reads the verdict for
/// that one fault and reports it. The already-pinned case WI-367 / WI-379 rely on is
/// untouched — it is gated out by the `prior` read. See the comment at the site.
fn seed_bracket_bindings(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    env: &TypingEnv,
    type_args: &[(Option<Symbol>, Value)],
    scope: &BracketScope,
    fn_sym: Symbol,
    span: Option<Span>,
) -> Result<Vec<InstanceSelection>, TypeError> {
    let declared = scope.declared;
    let targets = resolve_call_type_arg_targets(
        kb,
        type_args,
        declared,
        scope.slots,
        fn_sym,
        span,
    )?;
    // One target per binding, in order — nothing is skipped now, which is what lets
    // this be a plain `zip` rather than an index carried back out of the resolver.
    let mut selections: Vec<InstanceSelection> = Vec::new();
    for (target, (key, value)) in targets.into_iter().zip(type_args) {
        if let Some(param_var) = target.param() {
            let param = type_param_var_term(kb, param_var);
            // WI-342 S4b: a type-arg is a carrier-agnostic `Value` (`Value: TermView`),
            // so unify it directly — a value-in-type arg (`Value::Node`) unifies
            // cross-carrier through the typer's view dispatch, no re-ground.
            //
            // WI-20260824-6RXGD — EXCEPT A CLOSED LITERAL, which is re-grounded first.
            // The unify succeeds either way; what fails is READING the binding back.
            // A callee whose RETURN type mentions the parameter
            // (`field_access[R, Name](…) -> FieldOf[T = R, Name = Name]`) is term-backed,
            // so the binding is resolved by the `TermId` deep σ-walk, and that walk STOPS
            // at a non-`Term` binding (WI-394) — leaving `Name` an unresolved var and the
            // return type a residual (`FieldOf[T = P, Name = ?Name]`) for every spelling a
            // caller can write. `synthesize_field_access` already grounds its own `Name`
            // argument for exactly this reason and says so at that site; this is the same
            // fix for the channel a PERSON writes, which had no route to it at all. (The
            // `Value`-level walk the apply resolves a return type through now SPLICES such a
            // binding back — `splice_non_term_bindings` — so that stop no longer strands it;
            // the re-grounding is kept, and dropping it is unmeasured.)
            //
            // ONLY A CLOSED LITERAL, and the narrowness is the point. The carrier rule
            // (`Loader::type_expr_to_value`) mints a denoted-bearing type as a
            // `Value::Node` because a denoted can carry POISON — a value occurrence
            // referring to a parameter, `Modify[c]`. A literal carries none, which is the
            // argument `synthesize_field_access` makes. Re-grounding at the LOADER instead
            // (`TypeExpr::Denoted`, which is emitted for literals ONLY) was measured and
            // REJECTED: it silently un-gates `wi366_value_in_type_facts_test::
            // provides_block_value_in_type_spec_loads_without_panic`, because
            // `lower_value_or_gate` decides by whether the value is term-representable —
            // so `provides Foo[Int64, 3]` would stop reporting the WI-366 "not yet
            // resolved" diagnostic and start silently accepting an unresolved clause.
            let grounded = ground_literal_denoted(kb, value);
            let written = grounded.as_ref().unwrap_or(value);
            // WI-20260911-RS2G4: a BARE parametric sort written as a bracket value
            // (`[T = List]`) erased whatever an argument said about its element. See
            // [`bracket_value_to_bind`]; the receiver spelling reads its value through the
            // same function at [`receiver_bracket_entries`], one rule at both writers.
            // Proposal 074 stage 8: a value at a higher-kinded parameter is a constructor,
            // bound as written (`[M = Option]`, `[M = Pair[A = Int64]]`).
            let at_param = target.param().and_then(|v| match v {
                Var::Global(vid) => kb.type_param_of_canonical_var(vid),
                _ => None,
            });
            let at_constructor = at_param.is_some_and(|p| is_higher_kinded_param(kb, p));
            let bound = &bracket_value_to_bind(
                kb,
                env,
                written,
                target.slot().is_some() || at_constructor,
            );
            if let Some(param) = at_param {
                if let Some(refused) = bracket_kind_refusal(kb, param, bound, fn_sym, span) {
                    return Err(refused);
                }
            }
            // WI-20260911-7TN1Q — THE ONE FAULT THE DISCARD BELOW MUST NOT SWALLOW. A
            // value that MENTIONS the parameter it binds (`Box.empty[T = Option[T = T]]()`
            // where `Box`'s `T` is named but is not the body's own parameter — see
            // [`bracket_binding_mentions_its_parameter`]) is refused by [`occurs_in`]'s
            // `Term::Ref` arm, and a discarded `false` would make that refusal SILENT: the
            // call would type at whatever the context wanted, which is the
            // WI-20260911-RS2G4 defect one channel over. It aborted before the arm existed,
            // so "loads clean" is not the behaviour being preserved here.
            //
            // THREE READS, and the order is the whole content. `prior` and `mentions` are
            // taken BEFORE the unify because the unify is what consumes them; the verdict
            // decides, and the other two say WHICH fault a `false` is:
            //   * `prior` SOME — the parameter was already pinned, so a `false` is a
            //     disagreement with that pin and the discard stands. WI-367 / WI-379
            //     depend on exactly that being a no-op (see the LIMIT in this function's
            //     doc), and this leg does not touch it.
            //   * `mentions` — asked as a FACT rather than inferred from `prior` alone,
            //     because `bind_resolved` also answers `false` on the STICKY contradiction
            //     flag, which an earlier binding in this same expression can have set. A
            //     `false` that is neither keeps today's discard rather than getting a
            //     message invented for a case nothing drives.
            // `mentions` is TRUE for the identity binding `[T = T]` too (the value IS the
            // var), and that is not a fault: `unify_types` walks both sides and returns on
            // its identity fast-path, so the verdict gate is what keeps the control
            // loading. That control is a row of `wi_7tn1q_occurs_check_sort_alias_test`.
            let (prior, mentions) = match param_var {
                Var::Global(vid) => (
                    subst.resolve_as_value(vid).is_some(),
                    occurs_in_view(kb, vid, bound),
                ),
                // `call_bracket_scopes` publishes a `Var::Global` per parameter; a
                // non-global would be a stored DeBruijn spine reaching a call site.
                _ => (false, false),
            };
            let agreed = unify_types(kb, subst, &TermIdView(param), bound);
            if !agreed && !prior && mentions {
                // BY THE DECLARED NAME, which is the bare spelling the author wrote
                // (`declared` is where every `Param` / `NamedSlot` target's var came
                // from, so the lookup is total); the written KEY is the fallback for a
                // positional binding whose var no scope claims — a shape
                // `resolve_call_type_arg_targets` does not produce.
                let param_name = declared
                    .iter()
                    .find(|(_, v)| *v == param_var)
                    .map(|(s, _)| *s)
                    .or(*key)
                    .map(|s| kb.local_name_of(s).to_string());
                // LOUD IN BOTH PROFILES (found by `/code-review`). The tripwire is a
                // `debug_assert`, but the REFUSAL is not: the binding has already been
                // rejected, so returning here would type the call at whatever the context
                // wants — the silent wrong answer this whole leg exists to stop. A name
                // that cannot be recovered degrades the message, never the verdict.
                debug_assert!(
                    param_name.is_some(),
                    "seed_op_type_args: bracket target {param_var:?} names no declared \
                     parameter and the binding wrote no key"
                );
                let name = param_name.unwrap_or_else(|| format!("{param_var:?}"));
                return Err(bracket_binding_mentions_its_parameter(
                    kb,
                    "a type argument",
                    &name,
                    value,
                    fn_sym,
                    span,
                ));
            }
        }
        let Some((spec_sort, slot)) = target.slot() else {
            continue;
        };
        // WI-20260911-TX0G6: the written binding's checks have ONE owner, shared with the
        // receiver spelling ([`seed_receiver_type_args`]). A NAMED slot's binding is also
        // a type argument (`target.param()` is its binder), which is what lets a value
        // naming an enclosing slot forward; an ANONYMOUS one binds no parameter and may
        // not.
        // A spec's default takes the selection as a body-less operation does
        // ([`CallTypeArgTarget::OwnBodyDispatch`]).
        let Some(provider) = validate_written_selection(
            kb,
            env,
            fn_sym,
            spec_sort,
            value,
            target.param().is_some(),
            span,
        )?
        else {
            continue;
        };
        // WI-870: and what the value's OWN bracket bound on that witness (§3.3). A
        // requirement of the enclosing declaration is a name and takes no bracket.
        let (slots, args) = match provider {
            SelectedProvider::Witness(witness) => (
                witness_value_slot_selections(kb, fn_sym, witness, value, span)?,
                witness_type_args(kb, witness, value),
            ),
            SelectedProvider::Enclosing(_) => (Vec::new(), Vec::new()),
        };
        push_selection(
            kb,
            &mut selections,
            spec_sort,
            slot,
            provider,
            slots,
            args,
            fn_sym,
            span,
        )?;
    }
    Ok(selections)
}

/// WI-20260911-7TN1Q — the refusal BOTH bracket channels render when a written binding
/// for a type parameter MENTIONS that parameter: `Box.empty[T = Option[T = T]]()` and
/// `Box[T = Option[T = T]].empty()`, each written where `Box`'s `T` is in scope by name
/// and is NOT a parameter of the body — an operation of a namespace or a sort nested in
/// `sort Box[T]`. σ would get `?T := Option[T = Ref(Box.T)]`, whose `Ref` the SortAlias
/// chain resolves back to `?T` itself — a cycle [`walk_type_deep`] chases until the stack
/// ends, which is what both spellings did before [`occurs_in`] gained its `Term::Ref` arm.
///
/// NOT IN ONE OF THE SORT'S OWN OPERATIONS (WI-20261001-89WZR). There the written `T` is
/// the body's RIGID for this instance's parameter ([`bracket_value_to_bind`]), not the
/// variable the bracket binds, so the same text is a call at ANOTHER instance and loads.
/// This refusal used to cover that case too, as a representation limit: the callee's `T`
/// and the enclosing instance's were one variable.
///
/// ONE MESSAGE, because it is one fault. `channel` is the only thing the two spellings do
/// not share — which bracket the author wrote — so the remaining bytes are identical, as
/// 035's interchangeable forms require. It names the PARAMETER and the VALUE because
/// "cannot unify" would name neither.
///
/// AND IT SAYS WHY AND WHERE THE SAME TEXT IS A CALL (the first found by `/code-review`):
/// a message asserting only "does not mention itself" sends the author looking for a
/// mistake in the value, when what is wrong is the place it is written.
///
/// `#[track_caller]` so WI-510's `site` keeps reporting the CALLING seeding site rather
/// than this builder; `here()` chains through.
#[track_caller]
fn bracket_binding_mentions_its_parameter(
    kb: &KnowledgeBase,
    channel: &str,
    param: &str,
    written: &Value,
    fn_sym: Symbol,
    span: Option<Span>,
) -> TypeError {
    TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::OperationTypeParams { op_name: fn_sym },
        expected: format!(
            "{channel} for '{param}' that does not mention '{param}' itself ('{param}' is \
             the ENCLOSING sort's own parameter and this body is not one of that sort's \
             operations, so the value names the very parameter the bracket binds, which \
             would be cyclic — in one of the sort's own operations '{param}' is that \
             instance's, and the same call is at another instance)"
        ),
        actual: type_display_name_value(kb, written),
    }
}

/// One entry of a RECEIVER BRACKET (`Sort[K = V, …]`): what it writes for one declared
/// parameter of the sort it names. See [`receiver_bracket_entries`].
pub(super) struct ReceiverBracketEntry {
    /// The declared parameter, qualified.
    pub(super) param: Symbol,
    /// Its canonical variable, as [`sort_type_params_as_pairs`] publishes it.
    pub(super) var_term: TermId,
    /// The value AS WRITTEN — what a diagnostic quotes.
    pub(super) written: Value,
    /// The value to BIND: `written` as [`bracket_value_to_bind`] reads it.
    pub(super) value: Value,
    /// The named requirement slot the key names, if it names one — read by NAME, because
    /// the declared list is qualified and a slot's binder is a bare intern. Its SPEC is the
    /// record the callee's `named_slot_spec` reads, so a validation failure names the spec
    /// the callee spelling would.
    pub(super) slot: Option<crate::kb::NamedRequirementSlot>,
}

/// THE ONE READER of what a receiver bracket binds, per declared parameter of `parent`,
/// in declaration order; a parameter the bracket does not write has no entry.
///
/// SHARED by an operation call's receiver ([`seed_receiver_type_args`]) and a RULE
/// CITATION's (WI-20260911-5G28A S1, [`seed_citation_params`]), so the two readers of one
/// bracket cannot come to read it two ways.
///
/// BY SHORT NAME. The bracket's keys are bare interns of the written spelling and the
/// declared list is qualified — the same split [`BindingKeyMatch`] closes for two WHOLE
/// types, asked here one key at a time exactly as [`expand_sort_application`]
/// asks it.
pub(super) fn receiver_bracket_entries(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    parent: Symbol,
    written: &[(Symbol, Value)],
) -> Vec<ReceiverBracketEntry> {
    let mut entries = Vec::new();
    for (param, var_term) in sort_type_params_as_pairs(kb, parent).iter() {
        let short = kb.local_name_of(*param).to_string();
        let Some((_, written_value)) = written.iter().find(|(k, _)| kb.local_name_of(*k) == short)
        else {
            continue;
        };
        let written_value = written_value.clone();
        // The receiver channel's own spelling of "does this key name a PROVIDER SLOT" —
        // see [`bracket_value_to_bind`] for the rule both channels obey.
        let slot = kb
            .named_requirement_slots(parent)
            .iter()
            .find(|slot| kb.local_name_of(slot.binder) == short)
            .copied();
        let value = bracket_value_to_bind(
            kb,
            env,
            &written_value,
            slot.is_some() || is_higher_kinded_param(kb, *param),
        );
        entries.push(ReceiverBracketEntry {
            param: *param,
            var_term: *var_term,
            written: written_value,
            value,
            slot,
        });
    }
    entries
}

/// WI-20260911-RS2G4 (058 rule 1, the SORT half of the binding) — a form-(3) COMPANION
/// RECEIVER's bracket BINDS the enclosing sort's type parameters for this call, exactly
/// as the callee's own bracket already does through [`call_bracket_scopes`].
///
/// ONE RULE, TWO SPELLINGS. `Map.size[K = Bool, V = Bool](m)` and
/// `Map[K = Bool, V = Bool].size(m)` write the same thing in the two places proposal 035
/// lists as interchangeable, and only the first was heard: `call_bracket_scopes` spans
/// the enclosing sort's params, [`seed_op_type_args`] binds the sort's CANONICAL var, and
/// the signature's `Option[T = T]` / `Map[K = K, V = V]` sees it. The receiver channel
/// (`recv_type`, WI-20260829-W6JH0) was read ONCE and LATE, and only when the declared
/// return was the receiver's own sort — so on every OTHER member the bracket was
/// validated for parameter NAMES and then dropped, which is a silent wrong answer rather
/// than a missing feature: with nothing else carrying `T`, `Box[T = Int64].empty()` in an
/// `Option[T = Letter]` position typed as whatever the context wanted.
///
/// EARLY — before the WI-367 carrier pass — for two reasons, in order of force:
///  * form (3) then reads EXACTLY as the callee bracket, including its diagnostics. The
///    rows `Box.empty[T = Int64]()`, `Map.size[…](…)`, `Map.put[…](…)` refuse at
///    `op-return` / `op-type-params` / `op-arg`; the receiver spelling now refuses at the
///    same site with the same bytes, which is what keeps 035's three forms one meaning.
///    (It also had to beat WI-424's implicit rigid fill of a same-sort sibling call,
///    which followed it; WI-20261001-80ZV8 moved what is left of that fill below the
///    arguments, where it yields to everything the call says.)
///  * the W6JH0 arm stays as the RESULT rule for a BARE self-sort return (`empty() ->
///    Map`, WI-1082's untied return). It now finds the receiver already agreeing, reports
///    nothing new, and its merge is untouched.
///
/// GATED ON THE RECEIVER'S HEAD BEING THE CALLEE'S PARENT SORT. A receiver naming some
/// other sort binds none of this callee's parameters and is left to the W6JH0 arm exactly
/// as before; its parameter NAMES were already checked at load (`build_recv_type` →
/// `type_expr_to_child_inner`, WI-709/WI-710).
///
/// THE VERDICT IS READ, and it can only mean one thing. `subst` is fresh and
/// [`seed_op_type_args`] is the only earlier writer, so a `false` here is two WRITTEN
/// brackets binding one parameter differently — [`TypeError::ReceiverBracketConflict`],
/// the sibling of WI-839's `DuplicateCallTypeArg` one spelling over. Before this, the
/// receiver silently won.
pub(super) fn seed_receiver_type_args(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    parent: Option<Symbol>,
    fn_sym: Symbol,
    span: Option<Span>,
) -> Result<(), TypeError> {
    let Some(rt) = call_recv_type_of(occ).cloned() else {
        return Ok(());
    };
    let Some(parent) = parent else {
        return Ok(());
    };
    // The receiver must name the callee's OWN sort. A bare `Map` (no bracket at all)
    // writes no bindings, so it drops out of the loop below with nothing done and needs
    // no arm of its own.
    let Some((recv_base, written)) = sort_application_parts(kb, &rt) else {
        return Ok(());
    };
    if !same_sort_canonical(kb, recv_base, parent) {
        return seed_provider_receiver(kb, subst, &rt, recv_base, parent, fn_sym, span);
    }
    // A BINDING THAT NAMES A REQUIREMENT SLOT IS VALIDATED HERE, by the callee leg's own
    // owner ([`validate_written_selection`]), so the two spellings refuse the same
    // bindings with the same bytes (WI-20260911-TX0G6). The σ-read producer
    // [`selections_from_slot_bindings`] still SELECTS the witness, reading the parameter
    // back out of σ, and re-runs check 1 on it. For a witness written here that second
    // check reads the same sort and agrees. It is the check an ARGUMENT's type reaches,
    // with no bracket written anywhere.
    //
    // THE HISTORY, one measured step at a time. RS2G4 left this leg with no checks at
    // all. WI-20260911-6B67S then refused two of the resulting silent shapes AT THE
    // PRODUCER: a value with no sort head (`[O = (Int64, Int64)]`, whose written `O` was
    // dropped and answered by a search) and a sort that provides nothing (`[O = NotOrd]`,
    // refused under a message claiming it provided). It left CHECK 3 open: `[O = ConcOrd]`,
    // a CONCRETE provider, loaded here and was refused by the callee. Its reason for not
    // closing that at the producer was that check 3 refuses a SPELLING, so it belongs to
    // the channel the author wrote. That reason holds, and this leg is such a channel. So
    // the checks now run here, in the callee's order. (Check 3 itself was removed by proposal
    // 074 stage 9, WI-20261113-0FTHQ: a bracket may name any provider.)
    for entry in receiver_bracket_entries(kb, env, parent, &written) {
        let ReceiverBracketEntry {
            param,
            var_term,
            written: written_value,
            value,
            slot,
        } = entry;
        if let Some(refused) = bracket_kind_refusal(kb, param, &value, fn_sym, span) {
            return Err(refused);
        }
        // READ BEFORE THE UNIFY, because it is what decides WHICH fault a `false` is.
        // [`seed_op_type_args`] is the only earlier writer, so a parameter that is
        // already BOUND can only have been bound by the callee's bracket — that is the
        // two-bracket contradiction. A parameter that is still FREE is the OCCURS check —
        // the receiver's own value mentions the parameter it is binding (`Box[T = Box[T =
        // T]]` written where `Box`'s `T` is named but is not the body's own parameter).
        // Reporting that as "the callee bracket says …" would name a bracket the author
        // never wrote.
        // `sort_type_params_as_pairs` publishes a `Var::Global` term per parameter
        // (`published_param_var`), so the match is total in practice; a non-var term
        // would answer `None` and take the occurs arm, which is the honest reading of
        // "nothing was bound here".
        //
        // WI-20260911-7TN1Q (found by `/code-review`): `mentions` is READ, not inferred
        // from `prior` being `None`. This leg used to conclude "the value mentions the
        // parameter" from the verdict alone, and that is one cause too few —
        // `bind_resolved` also answers `false` on σ's STICKY contradiction flag
        // (`!subst.is_contradiction()` is its last line), which [`seed_op_type_args`] runs
        // FIRST on this same σ and can have set. A correct receiver binding of a free
        // parameter then rendered the cyclic-value message, blaming the author for a value
        // they did not write. The callee leg asks the same question the same way, and says
        // so at its site.
        let (prior, mentions) = match kb.get_term(var_term) {
            Term::Var(Var::Global(vid)) => {
                let vid = *vid;
                (
                    subst.resolve_as_value(vid).cloned(),
                    occurs_in_view(kb, vid, &value),
                )
            }
            _ => (None, false),
        };
        if !unify_types(kb, subst, &TermIdView(var_term), &value) {
            // AS WRITTEN, not as expanded: `[T = List]` is what the author typed, and
            // telling them their `List` disagrees with `List[T = ?T]` names a variable
            // this pass minted.
            match prior {
                // FREE, refused, and the value does NOT mention the parameter: the sticky
                // flag above. This leg adds no cycle message — a second, wrong one — and
                // leaves the disagreement to the written binding's validation below and to
                // the argument checks, which name the real pair.
                //
                // It FALLS THROUGH to the written binding's validation below rather than
                // `continue`ing past it (WI-20260911-TX0G6, found by `/code-review`): that
                // validation reads only the WRITTEN value, never σ, and the callee leg runs
                // it on the same verdict. No known program reaches this state (see
                // `wi_7tn1q_occurs_check_sort_alias_test`'s header), so this is reasoned,
                // not measured.
                None if !mentions => {}
                None => {
                    // WI-20260911-7TN1Q: the same bytes as the callee bracket's, one noun
                    // over — [`bracket_binding_mentions_its_parameter`].
                    let param_name = kb.local_name_of(param).to_string();
                    return Err(bracket_binding_mentions_its_parameter(
                        kb,
                        "a receiver binding",
                        &param_name,
                        &written_value,
                        fn_sym,
                        span,
                    ));
                }
                Some(prior) => {
                    let callee = walk_type_deep_value(kb, subst, &prior);
                    return Err(TypeError::ReceiverBracketConflict {
                        span,
                        op: fn_sym,
                        param,
                        receiver: written_value,
                        callee,
                    });
                }
            }
        }
        // AFTER the unify, as at the callee leg, whatever its verdict when it did not
        // return above. A written slot binding is always a type argument here (a receiver
        // key names one of the sort's parameters), so a value naming an enclosing slot
        // forwards. The selection itself is the σ-read producer's to push; this only
        // refuses what the callee spelling refuses.
        if let Some(spec_sort) = slot.and_then(|s| s.spec_base) {
            validate_written_selection(
                kb,
                env,
                fn_sym,
                spec_sort,
                &written_value,
                true,
                span,
            )?;
        }
    }
    Ok(())
}

/// A RECEIVER THAT NAMES A PROVIDER of the callee's spec — `A` on `Mk.viaDefault` beside
/// `sort A { provides Mk[C = A] }`, `Numeric[T = Int64]` on `Additive.add` beside `Numeric
/// provides Additive[T = T]` — binds the spec's parameters as the provider's own provision
/// binds them, read at the receiver: `C = A`, `T = Int64`. The call is made at the
/// provider's instance, which is what the written `A.viaDefault()` and `Numeric[T =
/// Int64].add(…)` say. A spec the receiver reaches through another (`List` to `Iterable`
/// through `Stream`) has no provision of the receiver's own; there the receiver is its
/// carrier parameter, when the receiver is a carrier and not a spec over a parameter. A
/// spec the receiver is its own carrier of takes no binding for the receiver itself; its
/// arguments are held to it ([`pin_provider_receiver_arguments`]).
///
/// A receiver that provides nothing the callee's sort is binds nothing.
fn seed_provider_receiver(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    rt: &Value,
    provider: Symbol,
    spec: Symbol,
    fn_sym: Symbol,
    span: Option<Span>,
) -> Result<(), TypeError> {
    let (provider_canon, spec_canon) = (kb.canonical_sort_sym(provider), kb.canonical_sort_sym(spec));
    if !provides_reaches(kb, provider_canon, spec_canon) {
        return Ok(());
    }
    let at = expand_sort_application(kb, rt).unwrap_or_else(|| rt.clone());
    let bind = |kb: &mut KnowledgeBase,
                    subst: &mut Substitution,
                    param: Symbol,
                    vid: VarId,
                    value: Value|
     -> Result<(), TypeError> {
        match subst.resolve_as_value(vid).cloned() {
            None => {
                if !occurs_in_view(kb, vid, &value) {
                    subst.bind_value(kb, vid, value);
                }
                Ok(())
            }
            Some(prior) => {
                let var = kb.alloc(Term::Var(Var::Global(vid)));
                if unify_types(kb, subst, &TermIdView(var), &value) {
                    return Ok(());
                }
                let callee = walk_type_deep_value(kb, subst, &prior);
                Err(TypeError::ReceiverBracketConflict {
                    span,
                    op: fn_sym,
                    param,
                    receiver: value,
                    callee,
                })
            }
        }
    };
    if let Some(bindings) = provider_spec_view_bindings(kb, provider, spec) {
        for (param, written) in bindings {
            // An operation binding (`provides Monoid[T = E, combine = myCombine]`) names no
            // type parameter and binds nothing here.
            let Some(vid) = type_param_vid_in_sort(kb, spec, param) else {
                continue;
            };
            // `at` writes every parameter of the provider, so the binding reads at it.
            let value = binding_at_receiver(kb, provider, &at, &written).unwrap_or_else(|| {
                panic!(
                    "seed_provider_receiver: `{}`'s binding `{}` does not read at the expanded receiver",
                    kb.qualified_name_of(provider),
                    kb.local_name_of(param)
                )
            });
            let value = once_per_call(kb, &value);
            bind(kb, subst, param, vid, value)?;
        }
    } else if !spec_has_carrier_param(kb, provider) {
        if let Some(carrier) = spec_carrier_param(kb, spec) {
            if let Some(vid) = type_param_global_var(kb, carrier) {
                if subst.resolve_as_value(vid).is_none() {
                    bind(kb, subst, carrier, vid, at)?;
                }
            }
        }
    }
    Ok(())
}

/// The receiver type a call names a provider of its own spec by — the expanded `List[T = ?]`
/// of `Stream.isEmpty` written `List.isEmpty(xs)` — where `spec` is a sort its providers ARE
/// (`List provides Stream`, a list is a stream): each argument at a parameter the spec types
/// by itself (`s: Self`) is held to the receiver, so `List.isEmpty(v)` takes a list and the
/// call runs a list's instance. `None` where the receiver is the spec's own sort, or names
/// no provider of it ([`seed_provider_receiver`]'s population).
pub(super) fn pin_provider_receiver_arguments(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    occ: &Rc<NodeOccurrence>,
    spec: Symbol,
    op: &OperationInfoFull,
    fn_sym: Symbol,
    span: Option<Span>,
    supplied: &dyn Fn(&KnowledgeBase, usize) -> Option<Value>,
) -> Result<(), TypeError> {
    let Some(rt) = call_recv_type_of(occ).cloned() else {
        return Ok(());
    };
    let Some((provider, _)) = sort_application_parts(kb, &rt) else {
        return Ok(());
    };
    let (provider_canon, spec_canon) = (kb.canonical_sort_sym(provider), kb.canonical_sort_sym(spec));
    if provider_canon == spec_canon || !provides_reaches(kb, provider_canon, spec_canon) {
        return Ok(());
    }
    let at = expand_sort_application(kb, &rt).unwrap_or(rt);
    for (i, (param, pty)) in op.params.iter().enumerate() {
        if carrier_sort_of_value(kb, pty).map(|s| kb.canonical_sort_sym(s)) != Some(spec_canon) {
            continue;
        }
        let Some(actual) = supplied(kb, i) else {
            continue;
        };
        // Unified on a copy, so a unify that fails leaves the call's σ as it was for the
        // subtype check and for every reader after it.
        let mut tried = subst.clone();
        if unify_types(kb, &mut tried, &at, &actual) {
            *subst = tried;
            continue;
        }
        if types_compatible(kb, subst, &actual, &at) {
            continue;
        }
        return Err(TypeError::TypeMismatch {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::OperationArgument {
                op_name: fn_sym,
                param: *param,
            },
            expected: walk_type_deep_value(kb, subst, &at),
            quoted: None,
            actual: walk_type_deep_value(kb, subst, &actual),
        });
    }
    Ok(())
}

/// WI-20261124-H31PJ — a bracket's value at the parameter `param` that is not of its kind
/// ([`judge_at`], kernel-language §5.2), refused at the call as a written binding is where it
/// is written: at a higher-kinded parameter what is no constructor of its count (proposal 074
/// stage 8, H4's rule: `[M = Pair]` at `M[T]`, in the callee's bracket, `Mon.pure[M = Pair](7)`,
/// and in the receiver's, `Mon[M = Pair].pure(7)`; MEASURED before: refused at the dispatch,
/// "no impl matches"), and a row at a type parameter (`Box.box[V = {}](1)`; MEASURED before
/// H31PJ: refused only where the call's result met its use, "expected Int64, got Box[V = {}]").
/// `None` where it is of the kind, or where [`judge_at`] cannot tell.
fn bracket_kind_refusal(
    kb: &mut KnowledgeBase,
    param: Symbol,
    bound: &Value,
    fn_sym: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    let kind = param_kind(kb, param)?;
    let misfit = judge_at(kb, &kind, param, bound)?;
    let name = short_name_of(kb.local_name_of(param)).to_string();
    Some(TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::OperationTypeParams { op_name: fn_sym },
        expected: format!("`{name}` to take {}", kind.takes(kb, param)),
        actual: format!("`{}`, {}", type_display_name_value(kb, bound), misfit.is(kb)),
    })
}

/// WI-20260911-RS2G4 — a bracket VALUE with a BARE parametric sort in it
/// (`Box.mine[T = List](box(v: [1]))`) ERASES what an argument says about the inner
/// element, in BOTH spellings. `[T = List]` seeds `?T := Ref(List)`; the argument's
/// `List[T = Int64]` then unifies against that through
/// [`unify_parameterized_with_sort_ref`], whose expansion variable is transient, so the
/// `Int64` reaches nothing and the result carries a bare `List` the context completes.
/// MEASURED: with the declared return `Option[T = List[T = String]]`, the bare call
/// refuses (`got Option[T = List[T = Int64]]`) and the bracketed one loads clean.
///
/// This is WI-1082's width-ignoring exploit shape re-entered through a bracket value, and
/// the repair is the one WI-374 already applies to the callee's PARAMETERS: mint a fresh
/// FLEXIBLE variable per unwritten slot, so `[T = List]` seeds `?T := List[T = ?f]`, the
/// argument binds `?f`, and a contradiction is loud. A value nothing else determines —
/// `Box.empty[T = List]()` — keeps loading, because `?f` is then filled by the context;
/// that is the partial-annotation reading, and it is a control.
///
/// THE ENCLOSING SORT INCLUDED: `Box[T = Box]` inside `sort Box` says "a Box of Boxes",
/// whose inner parameter is unwritten and is fresh, not the enclosing instance's.
///
/// TOP LEVEL ONLY, the same depth WI-374 expands a CALL's signature position to, and stated
/// rather than assumed: a bare sort NESTED inside a written binding (`[T = Pair[A =
/// List]]`) is not expanded, so the erasure survives one level in. The every-depth walk
/// ([`expand_sorts_deep`]) serves the readers that compare two declarations; moving
/// the call to it would move this bracket with it, since this is a call to the top-level one.
///
/// NEVER A PROVIDER SELECTION, which is what `binds_a_provider_slot` gates and the one
/// place this differs from the parameter channel it copies. A NAMED REQUIREMENT SLOT is
/// an ordinary type parameter for TYPING (058 §3.4) and a provider choice for DISPATCH,
/// and its VALUE is a witness SORT — `SortedSet.empty[T = Pair[Int64, Int64], O =
/// BySnd]()`. There is no argument that could pin anything inside it: the witness's own
/// parameters are instantiated by `resolve_inner` at the GOAL's bindings, not by
/// unification against the slot's variable. Expanding it does two wrong things, both
/// MEASURED on `wi858_pair_orderings_test`: `BySnd` declares `requires OA: Ord[A]`, so
/// the expansion mints a FLEX variable for `OA` — "some provider", which no author
/// wrote — and [`witness_value_slot_selections`] reads that variable back as a slot
/// binding that is not a sort (5 rows refused with `SelectionValueNotASort`); and the
/// slot's type stops rendering as the provider's NAME (`O = BySnd` became
/// `O = BySnd[A = ?A, B = ?B]`), which is what the merge-safety diagnostic names.
///
/// EACH CHANNEL ANSWERS IN ITS OWN CURRENCY — the callee bracket has the resolved
/// [`CallTypeArgTarget`], the receiver has its sort's own [`KnowledgeBase::
/// named_requirement_slots`] list — and the RULE lives here, once, so a third writer
/// cannot forget it.
///
/// AND IT IS READ IN THE BODY'S OWN TERMS (WI-20261001-89WZR): a type parameter in scope
/// that the value names is the body's RIGID for it ([`written_type_at_body_rigids`]), as
/// a `let` annotation's is and as the argument types beside the bracket already are.
/// Bound as written it was the parameter's FLEXIBLE variable, so the bracket said nothing:
/// `id[A = U](y)` with `y: T` loaded, the argument pinning the `U` the author wrote; and
/// `each[EffP = {R}](s, pure1)` charged nothing where it was told to charge `R`. It is
/// also what lets a call be written at ANOTHER instance in terms of this one —
/// `Box.empty[T = Option[T = T]]()` inside `sort Box[T]` binds the callee's `T` to an
/// `Option` of this body's, where the two were one variable and the binding cyclic
/// (WI-20260911-7TN1Q's refusal, which a bracket still gets where the parameter it names
/// is not the body's own: [`bracket_binding_mentions_its_parameter`]).
///
/// NOR A CONSTRUCTOR (proposal 074 stage 8, H4's rule): a value at a HIGHER-KINDED parameter
/// (`[M = Option]` over `sort Monad[M[T]]`) is a constructor, its unwritten parameters the
/// slot's to fill by order ([`apply_constructor`]). Expanded, `[M = Option]` bound `M :=
/// Option[T = ?f]`, a type and no constructor, and `Monad.pure[M = Option](7)` was typed
/// `M[T = Int64]` (MEASURED). `as_written` covers both: a provider slot and a constructor.
fn bracket_value_to_bind(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    value: &Value,
    as_written: bool,
) -> Value {
    let expanded = if as_written {
        None
    } else {
        expand_sort_application(kb, value)
    };
    written_type_at_body_rigids(kb, env, expanded.as_ref().unwrap_or(value))
}

/// WI-870 (058 §3.3) — the SELECTIONS a bracket VALUE makes on the witness it names:
/// `[Ord = ListOrd[OE = LexFst]]`.
///
/// A value's bracket list has always been parsed and validated against the witness's
/// declared parameters (`check_sort_type_args` refuses an unknown name at load, naming
/// the real ones) — and then DISCARDED, which is the defect: `selection_witness_sym`
/// keeps the BASE, and the arguments reached the type-parameter half and became no
/// selection for any sub-goal. That is a silent drop of written text, and a defect
/// rather than a gap because `TieRepair::SubGoal` PRINTS this spelling as the repair.
///
/// **Only a NAMED REQUIREMENT SLOT becomes a selection.** §3.4 makes a named slot an
/// ordinary type parameter, so the witness's plain parameters share this bracket —
/// `LexFst[A = Int64]` binds a type and selects nothing, and reading every entry as a
/// selection would turn a type argument into a provider name.
/// [`named_requirement_slot_of`] is the discriminator — the WITNESS's own list, not
/// [`named_slot_spec`]'s callee ladder.
///
/// **A sub-slot takes check 1 alone, as every selection does**: a witness's requirement slot
/// is a dictionary slot the typer resolves, so naming the carrier's own provision there is
/// meaningful. Check 3, which refused naming a provider with constructors in the KEY's value
/// position, was removed by proposal 074 stage 9 (WI-20261113-0FTHQ).
///
/// Check 1 IS applied, through the shared owner: a value that provides the slot's spec
/// nowhere gets the site's own message. The binding-precise half ("provides it, but
/// not at THESE bindings") is [`resolve_inner`]'s, exactly as it is for the outer pin.
///
/// TWO PRODUCERS, one reader — the same discipline WI-844 gave the outer channel. A
/// named slot IS a type parameter (§3.4), so `SortedSet[T = List[P], O = ListOrd[OE =
/// LexFst]]` is a writable TYPE and the nested binding reaches
/// [`selections_from_slot_bindings`] as an ARGUMENT as well as reaching
/// [`seed_op_type_args`] as a bracket. Reading the base at one producer and the whole
/// application at the other would drop the nested pin on exactly 058 §5's second
/// `SortedSet` line.
pub(super) fn witness_value_slot_selections(
    kb: &mut KnowledgeBase,
    fn_sym: Symbol,
    witness: Symbol,
    value: &Value,
    span: Option<Span>,
) -> Result<Vec<SlotSelection>, TypeError> {
    let out = value_slot_selections(kb, witness, value, SlotPinSource::Bracket)
        .map_err(|r| r.into_type_error(fn_sym, span))?;
    // Check 1, as at every selection.
    check_slot_witnesses_provide(kb, fn_sym, &out, span)?;
    Ok(out)
}

/// §4.4 check 1 over every level of a slot-selection tree.
fn check_slot_witnesses_provide(
    kb: &KnowledgeBase,
    fn_sym: Symbol,
    slots: &[SlotSelection],
    span: Option<Span>,
) -> Result<(), TypeError> {
    for s in slots {
        // A slot of a witness is bound to a witness: its value is read as a sort
        // ([`slot_selection_of`]).
        if let Some(witness) = s.selection.witness() {
            check_witness_provides_spec(kb, fn_sym, s.selection.spec_sort, witness, span)?;
        }
        check_slot_witnesses_provide(kb, fn_sym, &s.selection.slots, span)?;
    }
    Ok(())
}

/// WI-456 — why a slot binding written in a TYPE makes no selection, with no call site in
/// it: [`witness_value_slot_selections`] reports it as a [`TypeError`] at the call's span,
/// and the carrier path ([`carried_slot`]) has no call site to name.
pub(super) enum SlotValueRefusal {
    NotASort { spec: Symbol },
    Unindexable { owner: Symbol, binder: Symbol },
}

impl SlotValueRefusal {
    fn into_type_error(self, fn_sym: Symbol, span: Option<Span>) -> TypeError {
        match self {
            SlotValueRefusal::NotASort { spec } => TypeError::SelectionValueNotASort {
                span,
                op: fn_sym,
                spec,
            },
            SlotValueRefusal::Unindexable { owner, binder } => {
                TypeError::SlotSelectionUnindexable {
                    span,
                    op: fn_sym,
                    owner,
                    binder,
                }
            }
        }
    }
}

/// The selections a type application `W[S = X, …]` makes on `witness`'s own NAMED
/// slots — [`witness_value_slot_selections`] without check 1, which is the caller's.
/// `source` says who wrote the application, which decides how an unwritten binding
/// reads ([`slot_selection_of`]).
fn value_slot_selections(
    kb: &mut KnowledgeBase,
    witness: Symbol,
    value: &Value,
    source: SlotPinSource,
) -> Result<Vec<SlotSelection>, SlotValueRefusal> {
    // The overwhelmingly common witness declares no named slot at all; a bare `[Spec =
    // W]` value has no named args either. Both are a read of an already-built list.
    if kb.named_requirement_slots(witness).is_empty() {
        return Ok(Vec::new());
    }
    let mut out: Vec<SlotSelection> = Vec::new();
    for key in value.named_keys(kb) {
        // POSITIONAL bindings arrive here too: the lowering maps each onto the next
        // free DECLARED parameter name before building the term (`type_expr_to_child`),
        // so `LexFst[Int64, Int64, Descending]` reaches this loop as named `A`, `B`,
        // `OA`. One reader for both spellings, which is what keeps the positional form
        // from being a second silent drop.
        let Some(slot) = named_requirement_slot_of(kb, witness, key) else {
            continue;
        };
        let Some(bound) = named_child_value(kb, value, key) else {
            continue;
        };
        out.extend(slot_selection_of(kb, witness, slot, &bound, source)?);
    }
    Ok(out)
}

/// Proposal 074 stage 4 (WI-20261113-5CZ9F) — what a witness value binds the witness's
/// PLAIN type parameters to (`ProjAdditive[X = Int64, Y = Meters]`; a positional arrives as
/// the next declared parameter's name, as [`value_slot_selections`] reads it), keyed by short
/// name, each the value it rides ([`InstanceSelection::args`]). A named slot is not a plain
/// parameter and is not here.
pub(super) fn witness_type_args(
    kb: &mut KnowledgeBase,
    witness: Symbol,
    value: &Value,
) -> Vec<(Symbol, WrittenTypeArg)> {
    let plain: Vec<String> = kb.type_params_of_sort(witness);
    if plain.is_empty() {
        return Vec::new();
    }
    let mut out: Vec<(Symbol, WrittenTypeArg)> = Vec::new();
    for key in value.named_keys(kb) {
        let short = short_name_of(kb.local_name_of(key)).to_string();
        if !plain.contains(&short) || named_requirement_slot_of(kb, witness, key).is_some() {
            continue;
        }
        let Some(bound) = named_child_value(kb, value, key) else {
            continue;
        };
        let arg = WrittenTypeArg::of(kb, bound);
        out.push((kb.intern(&short), arg));
    }
    out
}

/// One named slot of `owner` bound to `bound`, as a selection — or `None` when the
/// binding selects nothing.
pub(super) fn slot_selection_of(
    kb: &mut KnowledgeBase,
    owner: Symbol,
    slot: crate::kb::NamedRequirementSlot,
    bound: &Value,
    source: SlotPinSource,
) -> Result<Option<SlotSelection>, SlotValueRefusal> {
    let Some(spec) = slot.spec_base else {
        return Ok(None);
    };
    let decided = match source {
        // An ABSTRACT binding derives nothing — the same rule [`is_type_param_value`]
        // states for the outer channel, and for the same reason: inside `report[T,
        // O](s: SortedSet[T = T, O = O])` the slot names the caller's parameter, and
        // pinning it would turn universal polymorphism into a wrong answer. `W[OE = T]`
        // written in a bracket says the same thing one level in — resolve `OE` however
        // the enclosing scope resolves `T` — so it FORWARDS rather than pins. Anything
        // else that is not a sort is refused.
        SlotPinSource::Bracket => !view_is_abstract_type_param(kb, bound),
        // WI-456 — a CARRIER type spells "unwritten" in forms a bracket never does: a
        // nested omitted slot is a fresh `Var::Rigid` (`O = ListOrd` with `OE` left
        // out), which the bracket's test reads as "not a sort". So a carrier's nested
        // binding is classified by WI-1094's own reader, and only a DECIDED one pins;
        // the rest leave the nested sub-goal to the scope and the search. Only the TOP
        // level gets WI-1094's refusal of an erased slot ([`carried_slot`]) — a nested
        // erasure is NOT refused, a limit this records rather than closes.
        SlotPinSource::Carrier => matches!(slot_binder_state(kb, bound), SlotBinderState::Decided),
    };
    if !decided {
        return Ok(None);
    }
    let Some(sub_witness) = selection_witness_sym(kb, bound) else {
        return Err(SlotValueRefusal::NotASort { spec });
    };
    let chain_index = dict_chain_index(kb, owner, &slot).ok_or(SlotValueRefusal::Unindexable {
        owner,
        binder: slot.binder,
    })?;
    let nested = value_slot_selections(kb, sub_witness, bound, source)?;
    Ok(Some(SlotSelection {
        binder: slot.binder,
        owner,
        chain_index,
        selection: InstanceSelection {
            spec_sort: spec,
            slot: SelectedSlot::Named(slot.binder),
            provider: SelectedProvider::Witness(sub_witness),
            slots: nested,
            args: witness_type_args(kb, sub_witness, bound),
        },
    }))
}

/// WI-20260923-WN9P8 — the entries of a FRAME, in the one index space a
/// [`ResolvedRequiresNode::FromScope`] and a caller-chain projection both count in: a
/// [`ResolutionScope`]'s `available_requires` followed by its `sub_goal_requires`, or a
/// whole [`DictChain`] with an empty tail.
#[derive(Clone, Copy)]
pub(super) struct FrameEntries<'a> {
    pub(super) head: &'a [RequiresEntry],
    pub(super) tail: &'a [RequiresEntry],
}

impl<'a> FrameEntries<'a> {
    fn of_chain(chain: &'a DictChain) -> Self {
        FrameEntries {
            head: chain.entries(),
            tail: &[],
        }
    }

    pub(super) fn len(&self) -> usize {
        self.head.len() + self.tail.len()
    }

    pub(super) fn get(&self, i: usize) -> Option<&'a RequiresEntry> {
        match i.checked_sub(self.head.len()) {
            None => self.head.get(i),
            Some(j) => self.tail.get(j),
        }
    }
}

/// WI-20260923-WN9P8 — WHERE THE FRAME HOLDS THE DICTIONARY FOR ONE OF ITS OWN
/// PARAMETERS: the answer to a FORWARD.
///
/// A named requirement slot is a type parameter (058 §4.7). So a callee slot bound to a
/// parameter `X` the enclosing signature DECLARED says "the provider `X` stands for": the
/// value was built with it, and the dictionary the call needs is the one the enclosing
/// declaration's own caller supplied FOR `X`. The frame holds that dictionary in exactly
/// two places, and this finds it in one of them or answers `None`:
///
///  * `X`'s OWN named slot. `sort R { requires OE: WeakOrd[E] }` with `X = OE`, or the
///    operation-scoped `add[E, OE](…) requires OE: WeakOrd[E]`.
///  * a named slot of a CARRIER that one of the frame's requirements binds to `X`.
///    `requires PersistentCollection[C = SortedSet[T = E, O = OE], …]` holds
///    `SortedSet`'s own `O` dictionary in its provider half, at `O = OE`. That is the
///    shape Strategy 2b projects ([`provider_half_projection`]), under the same gates.
///
/// NOTHING ELSE IS `X`'s, however well it covers the goal, and that is the whole
/// ticket. The slot's goal is keyed by spec and bindings (`WeakOrd[T = E]`), and `X`
/// appears in neither. So a spec-keyed answer handed `s: SortedSet[T = E, O = P]` the
/// dictionary of `OE`, of an anonymous `requires WeakOrd[E]`, or of the provider half of
/// a requirement about some other parameter. Each was MEASURED loading clean and
/// inserting in the wrong order, on the direct call, through the spec
/// (`PersistentCollection.insert`), eta'd, and into a callee's op-scoped slot. Asking
/// "is this entry `X`'s" instead of "does it cover" is what tells those apart from the
/// sound shapes, which reach the same goal through `X` itself.
///
/// The OWN slot is found by `X`'s DECLARATION, not by searching the frame, because two
/// same-spec slots are otherwise indistinguishable (`requires A: WeakOrd[E]` and
/// `requires B: WeakOrd[E]` are equal entries). The binder's rigid gives its canonical
/// variable through `param_rigids`, that gives the parameter
/// ([`KnowledgeBase::type_param_of_canonical_var`]), and the parameter's declaring scope
/// gives the slot and its position in the frame. A frame that does not reach that
/// position holds no slot for `X` (`own_out_of_reach`): that happens when a route reads
/// only the sort half and `X` is an operation's slot, and it is a refusal, never a guess.
///
/// EVERY slot that is `X`'s, own first, and the caller takes the first that answers its
/// demand (found by `/code-review`). Each is `X`'s dictionary, so any of them is a sound
/// answer; stopping at the own slot would refuse a demand only a carrier's slot answers.
fn binder_frame_slots(
    kb: &mut KnowledgeBase,
    frame: FrameEntries<'_>,
    bound: TermId,
    ctx: &SigmaCtx,
) -> BinderSlots {
    let (own, own_out_of_reach) = match own_named_frame_slot(kb, frame, bound, ctx) {
        OwnSlot::Held(held) => (Some(held), false),
        OwnSlot::OutOfReach => (None, true),
        OwnSlot::NotASlot => (None, false),
    };
    let mut slots: Vec<BinderSlot> = own.into_iter().collect();
    for i in 0..frame.len() {
        slots.extend(carried_named_frame_slot(kb, frame, i, bound, ctx));
    }
    BinderSlots {
        slots,
        own_out_of_reach,
    }
}

/// [`binder_frame_slots`]' answer: the slots that hold `X`'s dictionary, and whether `X`
/// has a slot of its own that this frame does not reach.
#[derive(Clone, Debug)]
pub(super) struct BinderSlots {
    pub(super) slots: Vec<BinderSlot>,
    own_out_of_reach: bool,
}

impl BinderSlots {
    /// The first slot whose dictionary answers a demand of `demand_spec` that `covers`
    /// accepts, as `(scope_index, projection)`.
    pub(super) fn answer(
        &self,
        kb: &mut KnowledgeBase,
        demand_spec: Symbol,
        mut covers: impl FnMut(&mut KnowledgeBase, &RequiresEntry) -> bool,
    ) -> Option<(usize, SmallVec<[usize; 2]>)> {
        self.slots.iter().find_map(|b| {
            binder_slot_path(kb, b, demand_spec, &mut covers).map(|p| (b.scope_index, p))
        })
    }
}

/// [`own_named_frame_slot`]'s three answers. The middle one is its own because its repair
/// is different: the author declared the slot, and the route cannot read it.
enum OwnSlot {
    Held(BinderSlot),
    OutOfReach,
    NotASlot,
}

/// WI-20260923-WN9P8 — the parameter a body's rigid stands for: the rigid's canonical
/// variable through `param_rigids`, and the declaration that variable is canonical for.
/// `None` for a rigid that is none of this body's parameters.
fn param_of_rigid(kb: &KnowledgeBase, bound: TermId, ctx: &SigmaCtx) -> Option<Symbol> {
    let vid = ctx
        .param_rigids
        .iter()
        .find(|(_, rigid)| *rigid == bound)
        .map(|(vid, _)| *vid)?;
    kb.type_param_of_canonical_var(vid)
}

/// WI-20260923-WN9P8 — a frame slot that holds a parameter's dictionary, in
/// [`ResolvedRequiresNode::FromScope`]'s own shape, plus WHAT it holds.
#[derive(Clone, Debug)]
pub(super) struct BinderSlot {
    /// The frame entry, in [`FrameEntries`]' index space.
    pub(super) scope_index: usize,
    /// The path into that entry's dictionary. Empty for the parameter's own slot;
    /// `[provider-half offset]` for a slot a carrier holds.
    pub(super) projection: SmallVec<[usize; 2]>,
    /// The requirement the slot answers, in the ENCLOSING declaration's own parameters,
    /// which is what a cover is asked of. For a carrier's slot it is the carrier's entry
    /// composed through the carrier binding, as [`provider_half_projection`] composes it.
    pub(super) entry: RequiresEntry,
}

/// [`binder_frame_slot`]'s first place: `bound` is itself a named slot of the sort or the
/// operation that declared it.
fn own_named_frame_slot(
    kb: &mut KnowledgeBase,
    frame: FrameEntries<'_>,
    bound: TermId,
    ctx: &SigmaCtx,
) -> OwnSlot {
    let Some(param) = param_of_rigid(kb, bound, ctx) else {
        return OwnSlot::NotASlot;
    };
    let Some(owner) = kb.symbols.declaring_scope(param).map(|s| s.owner()) else {
        return OwnSlot::NotASlot;
    };
    let short = kb.local_name_of(param).to_string();
    let Some(slot) = kb
        .named_requirement_slots(owner)
        .iter()
        .find(|s| kb.local_name_of(s.binder) == short)
        .copied()
    else {
        return OwnSlot::NotASlot;
    };
    // WHERE the owner's slots sit in the frame. A sort's are the frame's prefix: its
    // declaration index IS its dictionary index ([`dict_chain_index_of_named_slot`]). An
    // operation's follow its sort's chain, at their position in the op-scoped chain.
    let index = if crate::kb::op_info::lookup_operation_info(kb, owner).is_some() {
        match op_named_slot_chain_index(kb, owner, &slot) {
            Some(j) => op_owner_dict_entries(kb, owner).len() + j,
            None => return OwnSlot::OutOfReach,
        }
    } else {
        slot.slot
    };
    let Some(entry) = frame.get(index) else {
        return OwnSlot::OutOfReach;
    };
    // VERIFIED, as `dict_chain_index` verifies: a frame whose entry there demands another
    // spec is not laid out the way the declaration says, and answering from it would be a
    // real dictionary from the wrong slot.
    if !slot
        .spec_base
        .is_some_and(|b| same_sort_canonical(kb, b, entry.required_sort))
    {
        return OwnSlot::OutOfReach;
    }
    OwnSlot::Held(BinderSlot {
        scope_index: index,
        projection: SmallVec::new(),
        entry: entry.clone(),
    })
}

/// [`binder_frame_slot`]'s second place: frame entry `i` requires a spec at a CARRIER
/// that binds one of its own named slots to `bound`, so the entry's dictionary holds that
/// slot's dictionary in its provider half.
///
/// The carrier and its gates are [`provider_half_carrier`]'s, the ones Strategy 2b
/// projects under: the provider half is the carrier's own chain only where the carrier
/// provides the spec itself and no witness rivals it.
pub(super) fn carried_named_frame_slot(
    kb: &mut KnowledgeBase,
    frame: FrameEntries<'_>,
    i: usize,
    bound: TermId,
    ctx: &SigmaCtx,
) -> Option<BinderSlot> {
    let entry = frame.get(i)?;
    let spec = entry.required_sort;
    let (carrier, carrier_value) = provider_half_carrier(kb, entry)?;
    let named = kb.named_requirement_slots(carrier).to_vec();
    if named.is_empty() {
        return None;
    }
    let args = view_named_children(kb, &carrier_value);
    let slot = named.into_iter().find(|ns| {
        let binder = kb.local_name_of(ns.binder).to_string();
        args.iter().any(|(k, v)| {
            kb.local_name_of(*k) == binder && sigma_same(kb, ctx, v, &TermIdView(bound))
        })
    })?;
    let entries = provider_dict_entries(kb, carrier, Some(spec)).entries_rc();
    let carried = entries.get(slot.slot)?;
    if !slot
        .spec_base
        .is_some_and(|b| same_sort_canonical(kb, b, carried.required_sort))
    {
        return None;
    }
    let base = dict_layout(kb, spec, carrier, None)
        .slots_for(kb, carrier)?
        .start;
    let carrier_params = impl_param_symbols(kb, carrier);
    let map: HashMap<Symbol, Value> = align_by_short_name(kb, &args, &carrier_params)
        .into_iter()
        .collect();
    Some(BinderSlot {
        scope_index: i,
        projection: SmallVec::from_elem(base + slot.slot, 1),
        entry: RequiresEntry {
            required_sort: carried.required_sort,
            spec: substitute_in_spec(kb, &carried.spec, &map),
            supply: carried.supply,
            binder: carried.binder,
        },
    })
}

/// WI-20260923-WN9P8 — the position of an OPERATION's named slot in its op-scoped chain.
///
/// Not `slot.slot`, which counts every `requires` goal the operation wrote, value
/// preconditions included, while the chain holds the spec goals only
/// ([`op_requires_chain_rc`]). So the position is the count of spec goals before it.
/// Verified against the goal it counts from, and `None` if that goal is not the slot's
/// spec, which a caller reads as "no slot here" and refuses.
fn op_named_slot_chain_index(
    kb: &mut KnowledgeBase,
    op: Symbol,
    slot: &crate::kb::NamedRequirementSlot,
) -> Option<usize> {
    let written = op_requires_entries(kb, op);
    let goal = written.get(slot.slot)?;
    if is_value_precondition_clause(kb, &goal.spec)
        || !slot
            .spec_base
            .is_some_and(|b| same_sort_canonical(kb, b, goal.required_sort))
    {
        return None;
    }
    Some(
        written[..slot.slot]
            .iter()
            .filter(|e| !is_value_precondition_clause(kb, &e.spec))
            .count(),
    )
}

/// WI-20260923-WN9P8 — the named slot of `owner`'s OWN chain at position `j`: a sort's
/// dictionary chain, or an operation's op-scoped chain. [`named_slot_at`] for the first,
/// [`op_named_slot_chain_index`] read backwards for the second.
pub(super) fn named_slot_of_chain(
    kb: &mut KnowledgeBase,
    owner: Symbol,
    j: usize,
) -> Option<crate::kb::NamedRequirementSlot> {
    // Asked for EVERY dep of every dictionary built, and nearly every owner names no slot.
    if kb.named_requirement_slots(owner).is_empty() {
        return None;
    }
    if crate::kb::op_info::lookup_operation_info(kb, owner).is_none() {
        return named_slot_at(kb, owner, j);
    }
    let slots = kb.named_requirement_slots(owner).to_vec();
    slots
        .into_iter()
        .find(|s| op_named_slot_chain_index(kb, owner, s) == Some(j))
}

/// WI-20261013-50ZMN — the named slot an entry of `op`'s FRAME is, with the declaration
/// that names it: the entry's own, or the one of its sort that it states again under no
/// name of its own — the entry a selection for it is kept under ([`slot_key_at`]).
/// `None` for an entry no declaration names.
pub(super) fn named_slot_of_frame_entry(
    kb: &mut KnowledgeBase,
    op: Symbol,
    i: usize,
) -> Option<(Symbol, crate::kb::NamedRequirementSlot)> {
    let frame = CalleeFrame::of_op(kb, op);
    let SelectedSlot::Named(binder) = slot_key_at(kb, &frame, i) else {
        return None;
    };
    [frame.op, frame.sort]
        .into_iter()
        .flatten()
        .find_map(|owner| Some((owner, named_requirement_slot_of(kb, owner, binder)?)))
}

/// WI-20260923-WN9P8 — is `owner`'s named slot `slot` a FORWARD at this call, and of
/// which parameter? `Some(bound)` exactly when the binder's value under `ctx` is one of
/// the enclosing signature's own declared parameters, the `Quantified` binding that
/// [`infer_named_slot_bindings`] and [`carried_slot`] accept as "declared here".
///
/// The binder is read through the callee's canonical parameter variable, walked and
/// surfaced as [`infer_named_slot_bindings`] reads it, so the two cannot see two values.
fn forwarded_binder(
    kb: &mut KnowledgeBase,
    owner: Symbol,
    slot: &crate::kb::NamedRequirementSlot,
    ctx: &SigmaCtx,
) -> Option<TermId> {
    let short = kb.local_name_of(slot.binder).to_string();
    // A named slot's binder IS a type parameter of its owner (the loader splices it and
    // publishes its variable), so a miss here is a loader invariant broken, and reading
    // it as "not a forward" would hand the dep to the spec-keyed search in silence
    // (found by `/code-review`). An operation's slot (no `of_base`) is its bracket's,
    // also where a sort shares its name.
    let declared = match slot.of_base {
        None => kb.operation_type_param_sym(owner, &short),
        Some(_) => kb.type_param_sym_of(owner, &short),
    };
    let var = declared
        .and_then(|param| kb.canonical_type_param_var(param))
        .unwrap_or_else(|| {
            panic!(
                "named slot `{short}` of `{}` has no canonical type-parameter variable — the \
                 loader publishes one for every slot binder",
                kb.qualified_name_of(owner)
            )
        });
    let walked = walk_type_deep(kb, ctx.subst, var);
    let bound = surface_node_binding_to_term(kb, ctx.subst, walked);
    let declared = matches!(
        slot_binder_state(kb, &TermIdView(bound)),
        SlotBinderState::Quantified
    ) && ctx.param_rigids.iter().any(|(_, rigid)| *rigid == bound);
    declared.then_some(bound)
}

/// WI-20261001-80ZV8 — WHERE A SAME-SORT CALL STANDS relative to the instance its caller
/// runs at: the sort's parameters NOTHING at the call fixed, each beside the caller's rigid
/// for it, or `None` when one of them places the call at ANOTHER instance.
///
/// Each parameter is read through the call's substitution exactly as [`forwarded_binder`]
/// reads a slot binder. Bound to the caller's OWN rigid for it, the call is here. Unbound,
/// it is open. Bound to anything else — another parameter's rigid, a concrete type, a
/// witness — the call is somewhere else, and one such parameter decides for the call.
/// `rigids` is the caller's bridge for the sort's parameters.
///
/// TWO PARAMETERS THE CALL MADE ONE ARE ELSEWHERE TOO. Open is not always independent:
/// the call may have unified two of the sort's parameters with each other and fixed
/// neither, and an instance whose `F` and `G` are one type is not the caller's, where they
/// are two rigids. Read one at a time each would look open, and placing the first would
/// bind the second to the wrong rigid. MEASURED where it arises without anyone writing it:
/// `sort Box[F[T], G[T]]`, `confused[A](a: A) -> F[T = A] = wrapG(a)` — the expected-type
/// unification of `G[T = ?]` with `F[T = A]` FAILS on the functors and still leaves `G`'s
/// variable bound to `F`'s (the relation does not roll back).
fn open_params_at_callers_instance(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    rigids: &[(VarId, TermId)],
) -> Option<SmallVec<[(TermId, TermId); 4]>> {
    let mut open: SmallVec<[(TermId, TermId); 4]> = SmallVec::new();
    for (vid, rigid) in rigids {
        let var = type_param_var_term(kb, Var::Global(*vid));
        let walked = walk_type_deep(kb, subst, var);
        let bound = surface_node_binding_to_term(kb, subst, walked);
        if bound == *rigid {
            continue;
        }
        if !matches!(kb.get_term(bound), Term::Var(Var::Global(_))) {
            return None;
        }
        if open.iter().any(|(other, _)| *other == bound) {
            return None;
        }
        open.push((bound, *rigid));
    }
    Some(open)
}

/// WI-20261001-80ZV8 — may a SAME-SORT call read its caller's frame as its own (WI-418's
/// inherit)? Only AT THE CALLER'S INSTANCE: the frame is the dictionaries of the instance
/// the caller runs at, and a call the bracket, an argument or the expected type placed at
/// another instance of the sort owes its callee THAT instance's.
///
/// The question had one answer while WI-424's fill pinned every sibling call to the
/// enclosing instance before its arguments were read; only a bracket could move a call, and
/// only for a named slot was that noticed (WI-20260923-WN9P8: `ins[OE = P](s, x)` inside the
/// sort that declares `OE` inherited `OE`'s dictionary and inserted in the wrong order). The
/// anonymous clause had the same hole — MEASURED on the parent commit, inside `sort Box
/// requires Tag[T = T]`: `tagIn[T = D](other)` and `Box[T = D].tagIn(other)` both ran the
/// CALLER's `Tag`, answering 1 for a value whose provider answers 2 — and with the fill gone
/// a plain argument reaches it too. So the test is of the INSTANCE, every parameter of the
/// sort, and a slot binder is one of them: where this answers `false` the caller builds a
/// dictionary at the call's own instance, exactly as a call from another sort does, and the
/// forward rule answers each named slot ([`project_forwarded_slot`]) or refuses it.
///
/// A parameter nothing fixed does not place the call anywhere, and reads as here: a direct
/// call has by then been placed ([`place_sibling_call_at_callers_instance`]), and an eta'd
/// reference the expected arrow says nothing about captures the frame it is minted in.
pub(super) fn call_is_at_callers_instance(
    kb: &mut KnowledgeBase,
    sort: Symbol,
    ctx: &SigmaCtx,
) -> bool {
    let params = sort_type_params_as_pairs(kb, sort);
    let rigids: SmallVec<[(VarId, TermId); 4]> = ctx
        .param_rigids
        .iter()
        .copied()
        .filter(|(vid, _)| {
            params
                .iter()
                .any(|(_, var)| matches!(kb.get_term(*var), Term::Var(Var::Global(v)) if v == vid))
        })
        .collect();
    open_params_at_callers_instance(kb, ctx.subst, &rigids).is_some()
}

/// Proposal 074 stage 8 part 2 (decided with the user 2026-11-25) — a call of a spec's own
/// body-less operation, in that spec's own body, placed at ANOTHER instance than the one the
/// body runs at: `Some` of the parameters it fixes elsewhere, each with the type it fixes it at
/// (`G = F` for `wrapG(a)` at `F[A]` in `Box[F[T], G[T]]`), `None` at the body's own instance.
///
/// Such a call is a self-recursive [`CallClass::UnresolvedSpecOp`], read at run time off the
/// body's own provider, which is at the body's instance: at another, it ran that provider's
/// member at the wrong types (MEASURED: `Box.confused[F = Option, G = List](7)` over `confused[A](a:
/// A) -> F[A] = wrapG(a)` answered `[7]` where `Option` is declared, and the two-plain-parameter
/// twin `"s"` where `Int64` is — WI-80ZV8's known issue (a)). A call at another instance owes its
/// callee that instance's provider, as a call from another sort does (§8.7).
pub(super) fn sibling_at_another_instance(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    env: &TypingEnv,
    spec_sort: Symbol,
) -> Option<Vec<(Symbol, Value)>> {
    let own = env.enclosing_sort()?;
    if !same_sort_canonical(kb, own, spec_sort) {
        return None;
    }
    let rigids: SmallVec<[(VarId, TermId); 4]> =
        env.enclosing_instance_param_rigids().iter().copied().collect();
    if open_params_at_callers_instance(kb, subst, &rigids).is_some() {
        return None;
    }
    let params = sort_type_params_as_pairs(kb, spec_sort);
    let mut elsewhere = Vec::new();
    for (param, var) in params.iter() {
        let Term::Var(Var::Global(vid)) = kb.get_term(*var).clone() else {
            continue;
        };
        let Some((_, rigid)) = rigids.iter().find(|(v, _)| *v == vid) else {
            continue;
        };
        let walked = walk_type_deep(kb, subst, *var);
        let bound = surface_node_binding_to_term(kb, subst, walked);
        if bound == *rigid {
            continue;
        }
        // Another parameter of the body, by its rigid or — a higher-kinded one, whose
        // variable a carrier is left at — by its variable: named as written.
        let named = rigids
            .iter()
            .find(|(_, r)| *r == bound)
            .map(|(v, _)| *v)
            .or_else(|| match kb.get_term(bound) {
                Term::Var(Var::Global(v)) => Some(*v),
                _ => None,
            })
            .and_then(|v| kb.type_param_of_canonical_var(v));
        match named {
            // At its own place, read through another spelling of its rigid.
            Some(other) if same_sort_canonical(kb, other, *param) || other == *param => {}
            Some(other) => {
                let r = kb.make_sort_ref(other);
                elsewhere.push((*param, Value::term(r)));
            }
            None if !matches!(kb.get_term(bound), Term::Var(Var::Global(_))) => {
                elsewhere.push((*param, Value::term(bound)));
            }
            None => {}
        }
    }
    Some(elsewhere)
}

/// WI-20261001-80ZV8 (proposal 070 §3, stage c) — A SIBLING CALL NOTHING PLACED ELSEWHERE IS
/// AT THE CALLER'S INSTANCE: whatever of the callee's sort parameters the bracket, the
/// arguments and the expected type left open is the enclosing instance's.
///
/// THIS IS WHAT IS LEFT OF WI-424'S FILL, and the difference is the order. The fill bound
/// the callee's sort parameters to the body's rigids BEFORE the arguments were read, which
/// made every sibling call a call at this instance and refused one at another — `List.
/// mapElems` calling `reverse(xs: Self)` at `Dst`: `expected List[T = ?T], got List[T =
/// ?Dst]` (MEASURED). Run AFTER them, it decides only what they did not: a call one
/// parameter of which stands elsewhere is a call at another instance and is left alone
/// (`None` above), every parameter of it fixed as any call fixes them (§1.1).
///
/// WHY NOT NOTHING AT ALL. A call that fixes no parameter — `step()` in a sort whose
/// operations take no receiver, `rest()` under a constructor the expected type does not
/// reach — would keep them open, and the evaluator hands such a call its caller's frame
/// (`kernel-language.md` §8.1: it "inherits the enclosing frame's"). Open in the typer and
/// this instance at run time is two answers: a later unification could place the result at
/// another instance than the one whose dictionaries ran. Placed here, the two agree.
pub(super) fn place_sibling_call_at_callers_instance(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    env: &TypingEnv,
    callee_parent_sort: Option<Symbol>,
) {
    let rigids = env.enclosing_instance_param_rigids();
    if rigids.is_empty() {
        return;
    }
    let same_sort = callee_parent_sort
        .zip(env.enclosing_sort())
        .is_some_and(|(callee, enclosing)| same_sort_canonical(kb, callee, enclosing));
    if !same_sort {
        return;
    }
    let Some(open) = open_params_at_callers_instance(kb, subst, rigids) else {
        return;
    };
    for (var, rigid) in open {
        let placed = unify_types(kb, subst, &TermIdView(var), &TermIdView(rigid));
        // An unbound variable and the rigid it stands for in this body: nothing known
        // refuses the pair. Were one refused the parameter would stay open here while
        // the callee still read its caller's frame — the disagreement this pass closes.
        debug_assert!(
            placed,
            "a sibling call's open parameter could not be placed at the enclosing instance"
        );
    }
}

/// WI-20261001-80ZV8 (user, 2026-10-03) — A PARAMETER THE CALL LEFT UNFIXED FILLS NO SLOT:
/// in the call's result, a slot of the callee's own sort that would hold such a parameter is
/// left unwritten.
///
/// `operation empty() -> Self` in `sort List` is `-> List[T = T]`, and a call fixes `T` by
/// its bracket, its arguments or the expected type (proposal 070 §1.1). Where none of them
/// does — `match xs  case nil() -> List.empty()  case cons(_, _) -> ys`, whose first arm has
/// no expected type — the resolved return still names the callee's parameter: its canonical
/// variable, unbound. A branch join has no variable arm, so that result met `List[T =
/// Int64]` as a mismatch, `expected List[T = ?_], got List[T = Int64]` (MEASURED: the
/// stdlib written with `Self` refused the anthill-todo program on that shape, 264 tests).
///
/// The same call types as it did while the declaration read `-> List`: the element is not
/// said, and whatever the value meets says it — the other arm of the join
/// ([`open_slots_said_by`]), an annotation, the parameter it is passed to. THE SLOT STAYS
/// OPEN, and that is all this decides. It is not an inference variable — nothing a later
/// use says reaches an earlier one — so a value bound to a NAME, which every use would
/// read as it liked, has the slot closed there ([`closed_where_named`], the user's
/// decision of 2026-10-04). Inferring it over the body is WI-20261004-KEGNC.
///
/// ONLY A SLOT OF THE CALLEE'S OWN SORT, which is the position a bare or part-written
/// reference to it left unwritten and `Self` now writes; a parameter standing anywhere else
/// in the result — `-> T`, `-> Option[T = T]` — is kept as the variable it was, unchanged.
/// And only a parameter NOTHING fixed: a slot the call bound is the call's, so `Map.empty[K
/// = String]()` is a `Map[K = String]`.
pub(super) fn leave_unfixed_slots_open(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    callee_parent_sort: Option<Symbol>,
    ty: Value,
) -> Value {
    let Some(sort) = callee_parent_sort else {
        return ty;
    };
    // UNFIXED IS "NOTHING BOUND IT", read off the parameter's own variable — not "what it
    // was bound to is still a variable". A receiver-less call given an argument whose type
    // is not known yet (`lambda (o) -> Pair.mk(o).l`) binds the callee's parameter TO the
    // caller's variable ([`unify_arg_with_param`]), and the result must go on naming that
    // variable: read by where the chain ends, the slot was dropped with it and `g(7)`
    // passed for a `String` (MEASURED: `wi_0rp29_review9_regressions_test`'s two
    // receiver-less rows loaded clean).
    let params = sort_type_params_as_pairs(kb, sort);
    let open: SmallVec<[VarId; 4]> = params
        .iter()
        .filter_map(|(_, var)| match kb.get_term(*var) {
            Term::Var(Var::Global(vid)) if subst.resolve_as_value(*vid).is_none() => Some(*vid),
            _ => None,
        })
        .collect();
    if open.is_empty() {
        return ty;
    }
    let canon = kb.canonical_sort_sym(sort);
    map_type_bottom_up(kb, &ty, &mut |kb, node| {
        let TypeExtractor::Parameterized { base, bindings } = extract_type(kb, node) else {
            return None;
        };
        if kb.canonical_sort_sym(base) != canon {
            return None;
        }
        let written = bindings.len();
        let kept: Vec<(Symbol, Value)> = bindings
            .into_iter()
            .filter(|(_, v)| !resolved_var(kb, v).is_some_and(|vid| open.contains(&vid)))
            .collect();
        if kept.len() == written {
            return None;
        }
        let base_ref = kb.make_sort_ref(base);
        Some(if kept.is_empty() {
            Value::term(base_ref)
        } else {
            let (span, owner) = site_of(node);
            parameterized_value(kb, base_ref, &kept, span, owner)
        })
    })
    .unwrap_or(ty)
}

/// WI-20260923-WN9P8 — the path into `slot` whose dictionary answers a demand of spec
/// `demand_spec` that `covers` accepts. The slot itself, or, for a parameter's OWN slot,
/// one level into it: `requires X: Ord[E]` answers `WeakOrd[T = E]` out of `X`'s own
/// dictionary, Strategy 2's composition over [`build_child_subst_map`]. That is still
/// `X`'s dictionary, which is what the forward asks for.
fn binder_slot_path(
    kb: &mut KnowledgeBase,
    slot: &BinderSlot,
    demand_spec: Symbol,
    covers: &mut impl FnMut(&mut KnowledgeBase, &RequiresEntry) -> bool,
) -> Option<SmallVec<[usize; 2]>> {
    // SPEC FIRST, as every caller of the two cover predicates filters: a cover compares
    // bindings key by key and assumes one spec on both sides.
    if same_sort_canonical(kb, slot.entry.required_sort, demand_spec) && covers(kb, &slot.entry) {
        return Some(slot.projection.clone());
    }
    if !slot.projection.is_empty() {
        return None;
    }
    let chain = direct_requires_chain_rc(kb, slot.entry.required_sort);
    let mut map: Option<HashMap<Symbol, Value>> = None;
    for (k, sub) in chain.iter().enumerate() {
        if !same_sort_canonical(kb, sub.required_sort, demand_spec) {
            continue;
        }
        let map = map.get_or_insert_with(|| build_child_subst_map(kb, &slot.entry));
        let composed = RequiresEntry {
            required_sort: sub.required_sort,
            spec: substitute_in_spec(kb, &sub.spec, map),
            supply: sub.supply,
            binder: sub.binder,
        };
        if covers(kb, &composed) {
            return Some(SmallVec::from_elem(k, 1));
        }
    }
    None
}

/// WI-20260923-WN9P8 — THE DIRECT ROUTE's forward, for both halves of a callee's
/// dictionary. `dep` fills `owner`'s named slot `slot`; when its binder is one of the
/// enclosing signature's parameters, the dep is projected out of the frame's dictionary
/// FOR that parameter ([`binder_frame_slot`]), or refused.
///
/// `None` when the dep is not a forward, and the ordinary strategies answer it. A
/// forward never reaches them. Strategy 1 is first-match by spec, and Strategy 3 would
/// construct a rival for a value that already chose.
///
/// REFUSED, not skipped, where the frame holds nothing for the parameter. A skipped dep
/// falls into the fall-backs of its caller, and the measured outcomes there were a wrong
/// order out of another slot's dictionary and an eval `Internal` out of none.
pub(super) fn project_forwarded_slot(
    kb: &mut KnowledgeBase,
    owner: Symbol,
    slot: &crate::kb::NamedRequirementSlot,
    dep: &RequiresEntry,
    caller_requires: &DictChain,
    ctx: &SigmaCtx,
    syms: &ProjectionSyms,
) -> Option<Result<TermId, Box<RequirementRefusal>>> {
    let bound = forwarded_binder(kb, owner, slot, ctx)?;
    let held = binder_frame_slots(kb, FrameEntries::of_chain(caller_requires), bound, ctx);
    let forward = forward_from(kb, &held, dep, caller_requires, ctx, syms);
    let untied = |kb: &mut KnowledgeBase| {
        Box::new(RequirementRefusal {
            untied: Some(UntiedForward::of(kb, owner, slot.binder, bound, ctx, &held)),
            ..RequirementRefusal::bare(render_requires_entry(kb, dep), String::new())
        })
    };
    // No slot of the frame answers, or the one that does has no NAME — a chain that
    // cannot name its slots ([`DictChain::unnamed`]), found by position, so the chain
    // disagreeing with itself. Falling through to the spec-keyed strategies is the one
    // thing a forward must not do.
    Some(forward.ok_or_else(|| untied(kb)))
}

/// The frame's dictionary for a parameter, as the projection that reads it: the first of
/// `held` that answers `dep`, under the name its frame slot has. `None` where none
/// answers, or the frame cannot name the slot.
fn forward_from(
    kb: &mut KnowledgeBase,
    held: &BinderSlots,
    dep: &RequiresEntry,
    caller_requires: &DictChain,
    ctx: &SigmaCtx,
    syms: &ProjectionSyms,
) -> Option<TermId> {
    let (index, path) = held.answer(kb, dep.required_sort, |kb, e| {
        entries_cover(kb, e, dep, Some(ctx))
    })?;
    let name = caller_requires.name_at(kb, index)?;
    let mut t = build_req_var_ref(kb, syms, name);
    for k in path {
        t = build_req_at_sort(kb, syms, t, k);
    }
    Some(t)
}

/// WI-20261013-50ZMN — the forward of a slot a PARAMETER'S ARGUMENT binds to one of the
/// caller's own parameters: `s: Via[T = E, M = A]`, handed to a callee whose parameter
/// leaves `M` unwritten ([`SupplySource::FromParam`]). The callee has no parameter of
/// its own for the slot, so [`project_forwarded_slot`] does not see the binding; it is
/// in the argument's type, and it says what a named slot bound at the call says — the
/// provider `A` stands for, whose dictionary the frame holds for `A`
/// ([`binder_frame_slots`]).
///
/// `None` where the argument's type binds the slot to nothing of the caller's, or the
/// frame holds no dictionary for what it binds; the dep is then decided as it was.
pub(super) fn project_param_forward(
    kb: &mut KnowledgeBase,
    param_arg_types: &HashMap<Symbol, Value>,
    param: Symbol,
    binder: Symbol,
    dep: &RequiresEntry,
    caller_requires: &DictChain,
    ctx: &SigmaCtx,
    syms: &ProjectionSyms,
) -> Option<TermId> {
    let arg_ty = param_arg_types.get(&param)?;
    let TypeExtractor::Parameterized { bindings, .. } = extract_type(kb, arg_ty) else {
        return None;
    };
    let bound = bindings.iter().find_map(|(key, value)| match value {
        Value::Term { id, .. } if *key == binder => Some(*id),
        _ => None,
    })?;
    if !ctx.param_rigids.iter().any(|(_, rigid)| *rigid == bound) {
        return None;
    }
    let held = binder_frame_slots(kb, FrameEntries::of_chain(caller_requires), bound, ctx);
    forward_from(kb, &held, dep, caller_requires, ctx, syms)
}

/// WI-20260923-WN9P8 — a FORWARD the frame cannot answer: `owner`'s named slot `binder`
/// is bound to `param`, one of the enclosing signature's own parameters, and nothing in
/// the frame holds a dictionary for it.
#[derive(Clone, Debug)]
pub struct UntiedForward {
    pub(super) owner: Symbol,
    pub(super) binder: Symbol,
    /// The enclosing parameter, rendered (`probe.R3.P`).
    pub(super) param: String,
    /// The same, as the advice calls it: the last segment of a declared parameter's
    /// qualified name (`P`), or the rendering itself where the parameter has none.
    short: String,
    /// The parameter's own name and what it stands for, where the name was minted for it
    /// ([`KnowledgeBase::minted_param`]): a member's parameter (`Tagger.C`,
    /// WI-20261006-XQGEW) or a variable the signature writes inline (`?p`,
    /// WI-20260911-VNQTR). Neither has a declaration to put a slot on, and the advice for
    /// each is another.
    minted: Option<(Symbol, MintedParam)>,
    /// The requirement the frame DOES hold for the parameter, rendered, when there is one
    /// and it does not answer this goal (`requires OE: WeakOrd[E]` asked for
    /// `WeakOrd[T = F]`). `None` is the frame holding nothing for it at all.
    pub(super) held: Option<String>,
    /// The parameter HAS a slot of its own, and this route does not read the half of the
    /// frame it sits in: an operation's own slot, reached by a route that reads the sort's
    /// slots only (an operation used as a function value). Found by `/code-review`: the
    /// "nothing holds a dictionary for it" sentence was false there.
    out_of_reach: bool,
}

impl UntiedForward {
    fn of(
        kb: &KnowledgeBase,
        owner: Symbol,
        binder: Symbol,
        bound: TermId,
        ctx: &SigmaCtx,
        held: &BinderSlots,
    ) -> Self {
        // The parameter's own qualified name where the rigid maps back to one, which is
        // every declared rigid; the rigid itself otherwise, which still names it — and
        // is then its own short form too: a member's rigid renders `Tagger.C`, which is
        // no qualified name to take the last segment of (WI-20261006-XQGEW).
        let (param, short) = match param_of_rigid(kb, bound, ctx) {
            Some(p) => {
                let qualified = kb.qualified_name_of(p).to_string();
                let short = short_name_of(&qualified).to_string();
                (qualified, short)
            }
            None => {
                let rendered = format_term_for_goal(kb, bound);
                (rendered.clone(), rendered)
            }
        };
        let minted = match kb.get_term(bound) {
            Term::Var(Var::Rigid(vid) | Var::Global(vid)) => {
                kb.minted_param(vid.name()).map(|what| (vid.name(), what))
            }
            _ => None,
        };
        UntiedForward {
            owner,
            binder,
            param,
            short,
            minted,
            held: held
                .slots
                .first()
                .map(|b| render_requires_entry(kb, &b.entry)),
            out_of_reach: held.own_out_of_reach,
        }
    }

    /// The sentence every channel says it in: the dictionary build's refusal, and
    /// [`resolve_inner`]'s for the spec route, so the two read alike.
    pub(super) fn render(&self, kb: &KnowledgeBase) -> String {
        let short = &self.short;
        if self.out_of_reach {
            return format!(
                "named slot `{b}` of `{o}` is bound to `{p}`, whose dictionary is the enclosing \
                 OPERATION's own requirement slot, and this route reads only the enclosing \
                 SORT's slots — declare the slot for `{short}` on the enclosing SORT instead",
                b = kb.local_name_of(self.binder),
                o = kb.qualified_name_of(self.owner),
                p = self.param,
            );
        }
        if let Some(held) = &self.held {
            return format!(
                "named slot `{b}` of `{o}` is bound to `{p}`, and the enclosing scope's \
                 dictionary for `{short}` (`requires {held}`) does not answer it — a \
                 requirement answers for the parameter it is declared for, so nothing else \
                 in the scope is forwarded in its place",
                b = kb.local_name_of(self.binder),
                o = kb.qualified_name_of(self.owner),
                p = self.param,
            );
        }
        // A MEMBER'S PARAMETER HAS NO DECLARATION TO PUT A SLOT ON (WI-20261006-XQGEW): the
        // clause this advises for a declared one, `requires Tagger.C: …`, is not a binder
        // a program can write. What can be written is the parameter itself, in the
        // operation's bracket ([`member_param_bracket_spelling`]), and the slot on that.
        let bracket = self.minted.and_then(|(name, _)| member_param_bracket_spelling(kb, name));
        let repair = match (bracket, self.minted) {
            (Some(bracket), _) => format!(
                "`{short}` is a member's parameter and has no declaration to put a slot on: \
                 write it in the enclosing operation's bracket — {bracket} — and declare the \
                 slot on it (`requires P: <the spec above>`)",
            ),
            (None, Some((_, MintedParam::Inline))) => format!(
                "`{short}` is a variable the signature writes and has no declaration to put a \
                 slot on: write it in the enclosing operation's bracket instead — a parameter \
                 `P` where the signature has `{short}` — and declare the slot on it (`requires \
                 P: <the spec above>`)",
            ),
            _ => format!(
                "declare a requirement slot for `{short}` on the enclosing SORT or OPERATION, \
                 wherever `{short}` is declared (`requires {short}: <the spec above>`)"
            ),
        };
        format!(
            "named slot `{b}` of `{o}` is bound to `{p}`, a type parameter of the enclosing \
             declaration, and nothing in the enclosing scope holds a dictionary FOR `{short}` \
             (a requirement answers for the parameter it is declared for, so a same-spec \
             requirement of another parameter, or an anonymous one, is not `{short}`'s) — \
             {repair}, or bind `{b}` to a parameter that already is one",
            b = kb.local_name_of(self.binder),
            o = kb.qualified_name_of(self.owner),
            p = self.param,
        )
    }
}

/// WI-870 — [`is_type_param_value`] read through a view, so a `Value::Node`-carried
/// binding answers rather than falling into "not a sort" and being refused. The two
/// spellings an abstract binding takes are a `TypeVar` head (the occurrence carrier's)
/// and a bare reference to a `sort P = ?` symbol (the term carrier's).
fn view_is_abstract_type_param<V: TermView>(kb: &KnowledgeBase, v: &V) -> bool {
    match type_head(kb, v) {
        TypeHead::TypeVar(_) => true,
        TypeHead::SortRef(s) => is_sort_param_symbol(kb, s),
        _ => false,
    }
}

/// WI-456 — what the goal's CARRIER type says about one named slot of the chosen
/// provider, read out of the provision match.
///
/// A named slot is a type parameter (§4.7), so `provides PersistentCollection[C =
/// SortedSet[T = T, O = O], …]` matched against `C = SortedSet[T = String, O =
/// ByLength]` has already decided the provider's `O` — and before this, the sub-goal for
/// `requires O: WeakOrd[T]` searched `WeakOrd[String]` anyway and tied among every
/// provider of it. [`selections_from_slot_bindings`] reads the same binding at a DIRECT
/// call (`SortedSet.insert(s, x)`); a call through the spec
/// (`PersistentCollection.insert(s, x)`) never reaches it, because the callee is the
/// spec's and names no slot, and a provider chosen deeper in a resolution tree has no
/// call site at all. The provision match is where both learn the binding.
pub(super) enum CarriedSlot {
    /// A witness: the sub-goal is pinned to it.
    Pinned(SlotSelection),
    /// The binder is one of the enclosing signature's own declared parameters (058 §7.1,
    /// `first(s: SortedSet[T = E, O = OE])` under `requires OE: …`): the caller's slot
    /// supplies the value's own dictionary.
    ///
    /// WI-20260923-WN9P8 — and it carries WHICH slot: the one [`binder_frame_slot`] finds
    /// for that parameter, which answers the sub-goal. It used to carry nothing, and the
    /// scope then answered the sub-goal by its SPEC, which any same-spec entry of the
    /// frame covers. `None` only without a σ (the eval bridge, the diagnostic
    /// re-resolution), where there is no frame to ask and the sub-goal keeps its search.
    Forwarded(Option<BinderSlots>),
    /// WI-20260923-WN9P8 — declared by the enclosing signature, and the frame holds no
    /// dictionary for it, so nothing may answer the sub-goal. What does cover it by spec
    /// is some other parameter's.
    Untied(UntiedForward),
    /// Quantified by a signature that never declared it (`s: SortedSet[T = String]`):
    /// WI-1094's erasure. The value chose at its construction and its choice is not
    /// recoverable, so the sub-goal must be REFUSED, not searched — whatever the
    /// provider count, because even a sole provider answers for the signature and not
    /// for the value.
    Erased,
    /// A flex variable nothing has said anything about: the search is the ladder, as at
    /// a construction site (WI-1094's `Unspoken`).
    Unspoken,
    /// No witness reading at all (an arrow, a tuple): the requirement's own route
    /// reports it, as [`selections_from_slot_bindings`] leaves it.
    NoWitness,
    /// The provision the dispatch took does not bind the slot in its head. Legitimate
    /// for a WITNESS sort, whose head is about some other carrier (`LexFst provides
    /// Ord[T = Pair[…]]`) and whose slots a bracket value or an enclosing selection
    /// writes; for a CONCRETE provider it is a head that forgot `O = O`.
    NotInHead,
    /// WI-20261001-80ZV8 — the GOAL's carrier is this provider's own sort and its type
    /// does not write the slot: `Keyed[T = E]` in `provides Top[T = Keyed[T = E]]`, where
    /// `Keyed requires O: WeakOrd[T]`. [`Self::Erased`] one position over — a declaration
    /// head has no σ to quantify the slot in, so it is simply absent there — and whatever
    /// the provision's own head says about the slot is beside the point: no head can
    /// forward what the goal never wrote.
    Unwritten,
}

/// Classify `slot` of `owner` from the provision match `impl_subst`. See [`CarriedSlot`].
///
/// `impl_subst` records the per-call value as the match found it, so it is WALKED through
/// the call-site σ and surfaced first — the pair [`slot_binder_state`]'s own doc requires
/// of its input: a `Var::Global` the call-site σ binds to `ByLength` would otherwise read
/// as a flex variable.
pub(super) fn carried_slot(
    kb: &mut KnowledgeBase,
    owner: Symbol,
    slot: crate::kb::NamedRequirementSlot,
    impl_subst: &[(Symbol, Value)],
    // WI-20261001-80ZV8 — the goal's value at each spec parameter the provision's head
    // binds (`Candidate::resolved_head_bindings`): where the carrier's type is read when
    // the match recorded nothing for the slot.
    goal_values: &[(Symbol, Value)],
    sigma: Option<&SigmaCtx>,
    // WI-20260923-WN9P8 — the frame the resolution's `FromScope` indices count in, where a
    // forwarded binder's own dictionary is looked for.
    frame: FrameEntries<'_>,
) -> CarriedSlot {
    // `impl_subst` is keyed by the owner's QUALIFIED parameter symbols
    // ([`impl_param_symbols`]) and the binder is a bare intern of the written name; within
    // one sort the short name joins them exactly ([`carrier_arg_impl_subst`]).
    let binder = kb.local_name_of(slot.binder);
    let Some(raw) = impl_subst
        .iter()
        .find(|(k, _)| kb.local_name_of(*k) == binder)
        .map(|(_, v)| v.clone())
    else {
        return if goal_carrier_leaves_slot_unwritten(kb, owner, slot, goal_values) {
            CarriedSlot::Unwritten
        } else {
            CarriedSlot::NotInHead
        };
    };
    // What the match recorded, resolved through σ on the carrier it rides; a leaf — the
    // caller's own binder, a rigid — held as the term the frame's rigids are compared by.
    let bound = match sigma {
        Some(s) => {
            let walked = walk_type_deep_value(kb, s.subst, &raw);
            leaf_held_as_term(kb, walked)
        }
        None => raw,
    };
    match slot_binder_state(kb, &bound) {
        SlotBinderState::Decided => {
            match slot_selection_of(kb, owner, slot, &bound, SlotPinSource::Carrier) {
                Ok(Some(sel)) => CarriedSlot::Pinned(sel),
                // A DECIDED top level always has a sort head; `None` would mean the two
                // classifiers disagree about one binding.
                Ok(None) | Err(SlotValueRefusal::NotASort { .. }) => {
                    unreachable!("a Decided slot binding reads as a witness")
                }
                // [`dict_chain_index_of_named_slot`]'s invariant: the declaration order and
                // the dictionary order have drifted, and pinning by either would resolve a
                // real goal with the wrong provider. Not a verdict about the program.
                Err(SlotValueRefusal::Unindexable { owner, binder }) => panic!(
                    "named slot `{}` of `{}` has no dictionary position demanding its spec \
                     — declaration and dictionary-chain order have drifted",
                    kb.local_name_of(binder),
                    kb.qualified_name_of(owner),
                ),
            }
        }
        // The same test WI-1094's direct route makes ([`infer_named_slot_bindings`]): only
        // a binder the SIGNATURE declared forwards. Without a σ there are no declarations
        // to ask — the eval bridge and the diagnostic re-resolution, where a runtime value
        // never carries a quantified binder — and the sub-goal keeps its search.
        //
        // WI-20260923-WN9P8 — and it forwards ITS OWN dictionary or nothing. "Declared here"
        // admits a plain parameter as well as a slot's binder, and the scope used to answer
        // either by spec. MEASURED: `PersistentCollection.insert(s, x)` with `s:
        // SortedSet[T = E, O = P]`, inside a sort that also `requires OE: WeakOrd[E]`,
        // inserted in `OE`'s order.
        SlotBinderState::Quantified => match (sigma, &bound) {
            (Some(s), Value::Term { id: rigid, .. })
                if s.param_rigids.iter().any(|(_, held)| held == rigid) =>
            {
                let bound = *rigid;
                let held = binder_frame_slots(kb, frame, bound, s);
                if held.slots.is_empty() {
                    CarriedSlot::Untied(UntiedForward::of(kb, owner, slot.binder, bound, s, &held))
                } else {
                    CarriedSlot::Forwarded(Some(held))
                }
            }
            (Some(_), _) => CarriedSlot::Erased,
            (None, _) => CarriedSlot::Forwarded(None),
        },
        SlotBinderState::Unspoken(_) => CarriedSlot::Unspoken,
        SlotBinderState::NoWitnessReading => CarriedSlot::NoWitness,
    }
}

/// WI-20261001-80ZV8 — one of the goal's values is an instance of `owner` itself and
/// writes no binding for `slot`: [`CarriedSlot::Unwritten`]'s test. A value of any other
/// sort says nothing about `owner`'s slots (a witness's head is about some other carrier),
/// and neither does one that writes the slot — the match would then have recorded it,
/// unless the head left it out.
fn goal_carrier_leaves_slot_unwritten(
    kb: &KnowledgeBase,
    owner: Symbol,
    slot: crate::kb::NamedRequirementSlot,
    goal_values: &[(Symbol, Value)],
) -> bool {
    goal_values.iter().any(|(_, value)| {
        sort_instance_parts(kb, value).is_some_and(|(sort, bindings)| {
            same_sort_canonical(kb, sort, owner)
                && binding_for_param(kb, &bindings, slot.binder, BindingKeyMatch::Label).is_none()
        })
    })
}

/// The named slot of `owner` sitting at position `j` of its dictionary chain, if any —
/// [`dict_chain_index_of_named_slot`]'s identity (`slot` IS the chain index) read the
/// other way round.
pub(super) fn named_slot_at(
    kb: &KnowledgeBase,
    owner: Symbol,
    j: usize,
) -> Option<crate::kb::NamedRequirementSlot> {
    kb.named_requirement_slots(owner)
        .iter()
        .find(|s| s.slot == j)
        .copied()
}

/// WI-456 — two slot selections name the same instance: the same witness, and the same
/// selections on every one of its slots, recursively. The base alone is not enough —
/// `ListOrd[OE = LexFst]` and `ListOrd[OE = LexSnd]` are two orderings.
pub(super) fn same_selection(
    kb: &KnowledgeBase,
    a: &InstanceSelection,
    b: &InstanceSelection,
) -> bool {
    a.provider.same(kb, b.provider)
        && a.slots.len() == b.slots.len()
        && a.slots.iter().all(|sa| {
            b.slots.iter().any(|sb| {
                sa.chain_index == sb.chain_index && same_selection(kb, &sa.selection, &sb.selection)
            })
        })
}

/// WI-870 — `owner`'s NAMED requirement slot whose binder is `key`, or `None` when
/// `key` is one of its ordinary type parameters.
///
/// A SORT's own list, deliberately not [`named_slot_spec`]'s two-scope ladder: that
/// one answers for a CALLEE, whose slots may be its enclosing sort's, and a witness
/// named in a bracket value is neither a callee nor inside one. Matching is by symbol
/// identity, which holds because both sides are BARE interns of the written name — the
/// binder from `join_segments` at the declaration, the key from `reintern(p.last())`
/// at the type application.
fn named_requirement_slot_of(
    kb: &KnowledgeBase,
    owner: Symbol,
    key: Symbol,
) -> Option<crate::kb::NamedRequirementSlot> {
    kb.named_requirement_slots(owner)
        .iter()
        .find(|s| s.binder == key)
        .copied()
}

/// WI-870 — where `slot` sits in `owner`'s DICTIONARY chain, which is the coordinate a
/// sub-goal pin is keyed by.
///
/// The two indexings coincide and the identity is stated once, here, per WI-857's dual
/// lesson: `NamedRequirementSlot.slot` is the position of the slot's requirement among
/// the sort's `SortRequiresInfo` facts, settled once those are final
/// (`KnowledgeBase::settle_named_requirement_slots`, WI-20261013-0K8WD — the facts are
/// not in source order, and since WI-20261013-50ZMN one fact is an entry for each name
/// its lines gave it, so the place is the entry that carries the slot's name);
/// `direct_requires` reads the chain in that order, and [`provider_dict_chain`] PREFIXES
/// that chain with itself before appending any provision conditions. So the dictionary
/// index IS the recorded one.
///
/// VERIFIED rather than trusted: the entry found there must demand the very spec the
/// slot was recorded for. A disagreement means the two orders have drifted, and pinning
/// the wrong slot is silent — it resolves a real goal with a real provider and computes
/// the wrong answer. So it is an error, not a `debug_assert` and not a skip.
pub(super) fn dict_chain_index_of_named_slot(
    kb: &mut KnowledgeBase,
    owner: Symbol,
    slot: &crate::kb::NamedRequirementSlot,
    fn_sym: Symbol,
    span: Option<Span>,
) -> Result<usize, TypeError> {
    dict_chain_index(kb, owner, slot).ok_or(TypeError::SlotSelectionUnindexable {
        span,
        op: fn_sym,
        owner,
        binder: slot.binder,
    })
}

/// [`dict_chain_index_of_named_slot`]'s verified index, `None` on drift — for the
/// callers with no call site to report it at.
pub(super) fn dict_chain_index(
    kb: &mut KnowledgeBase,
    owner: Symbol,
    slot: &crate::kb::NamedRequirementSlot,
) -> Option<usize> {
    // Named slots are sort-level `requires`, the prefix every chain of `owner` shares.
    let chain = provider_dict_entries(kb, owner, None);
    let demanded = chain.entries().get(slot.slot).map(|e| e.required_sort);
    match (demanded, slot.spec_base) {
        (Some(d), Some(s)) if same_sort_canonical(kb, d, s) => Some(slot.slot),
        _ => None,
    }
}

/// The entry of `chain`, `owner`'s dictionary chain, that named slot `slot` sits at
/// ([`dict_chain_index`]). [`carried_slot`]'s invariant: the declaration order and the chain's
/// agree, and pinning by either where they do not would answer a real goal with a wrong
/// provider — a panic, not a verdict about the program.
pub(super) fn named_slot_chain_entry(
    kb: &mut KnowledgeBase,
    owner: Symbol,
    slot: &crate::kb::NamedRequirementSlot,
    chain: &DictChain,
) -> RequiresEntry {
    dict_chain_index(kb, owner, slot)
        .and_then(|i| chain.entries().get(i).cloned())
        .unwrap_or_else(|| {
            panic!(
                "named slot `{}` of `{}` has no dictionary position demanding its spec — \
                 declaration and dictionary-chain order have drifted",
                kb.local_name_of(slot.binder),
                kb.qualified_name_of(owner),
            )
        })
}

/// WI-841/WI-844 — add one selection, upholding the invariant EVERY producer shares: at
/// most one [`InstanceSelection`] per REQUIREMENT, and a second, DIFFERENT witness for a
/// requirement already selected is [`TypeError::ConflictingSelection`], never a first
/// match.
///
/// One owner because the invariant is one statement and there are two producers — the
/// call BRACKET ([`seed_op_type_args`]) and the argument TYPES
/// ([`selections_from_slot_bindings`]). A selection is read back by its requirement
/// ([`selection_for_slot`]), so two witnesses under one key have no meaning to give,
/// wherever they were written.
///
/// WI-20261013-0K8WD — the key was the required SORT until this ticket, which refused
/// every call that selected for two requirements on one sort: `Entry.cmp[K = String, V =
/// Int64, OK = ByLength, OV = Descending](…)` over `requires OK: WeakOrd[T = K]`,
/// `requires OV: WeakOrd[T = V]`.
///
/// **The producers are NOT ranked.** For one requirement the bracket and the argument's
/// type write one variable, so they agree and the second push is a no-op; where they do
/// not, the comparison is unconditional — witnesses agree or the call is refused,
/// whoever wrote them.
///
/// WI-870 — `slots` is what the value bound on the witness's OWN named slots, and BOTH
/// producers supply it (a named slot is a type parameter, so the σ-read producer sees
/// the same application the bracket wrote). A second push for an already-selected
/// requirement therefore keeps the FIRST entry's slots.
pub(super) fn push_selection(
    kb: &KnowledgeBase,
    selections: &mut Vec<InstanceSelection>,
    spec_sort: Symbol,
    slot: SelectedSlot,
    provider: SelectedProvider,
    slots: Vec<SlotSelection>,
    args: Vec<(Symbol, WrittenTypeArg)>,
    fn_sym: Symbol,
    span: Option<Span>,
) -> Result<(), TypeError> {
    if let Some(prev) = selection_for_slot(kb, selections, spec_sort, slot) {
        if !prev.provider.same(kb, provider) {
            return Err(TypeError::ConflictingSelection {
                span,
                op: fn_sym,
                spec: spec_sort,
                first: prev.provider.symbol(),
                second: provider.symbol(),
            });
        }
        return Ok(());
    }
    selections.push(InstanceSelection {
        spec_sort,
        slot,
        provider,
        slots,
        args,
    });
    Ok(())
}

/// WI-844 (058 §5.3, §4.7) — the selections this call's TYPES make, appended to the
/// ones its BRACKET made.
///
/// §4.7's rule is that a NAMED requirement slot **is a type parameter**, so the chosen
/// provider is part of the type identity and every value of that type carries it:
/// `SortedSet[T = String, O = ByLength]`. WI-841 implemented the WRITE half — a
/// bracket key binds the slot's parameter AND records an [`InstanceSelection`] — and
/// left the type carrying a choice nothing read back. MEASURED at HEAD before this
/// ticket, on §5.3's driver: two `Ord[String]` witnesses coexist and
/// `SortedSet.empty[T = String, O = ByLength]()` selects, but the very next line,
/// `SortedSet.insert(a, "zz")`, refused with *"constructing `Ord[T = String]` is
/// ambiguous among providers: String, ByLength, Alphabetical"* — the argument's
/// `O = ByLength` notwithstanding. The driver was writable only by repeating
/// `[T = String, O = ByLength]` at every call, which is the type parameter doing none
/// of the work §4.7 gives it.
///
/// So this READS the slot's parameter back out of σ. The bracket and the argument
/// write the SAME variable (`seed_op_type_args` unifies it, argument conformance then
/// checks it — WI-836), so this is one channel with two producers, not a second
/// mechanism: what the bracket returns eagerly, an argument leaves in σ for this to
/// pick up.
///
/// Three properties, each load-bearing:
///
///  * **Appended, never overwriting — and never FIRST-MATCHING.** Both producers go
///    through [`push_selection`], which refuses a second, DIFFERENT witness for one
///    spec whoever wrote it. That matters because an `InstanceSelection` is keyed by
///    the SPEC: a sort with two same-spec named slots carries two witnesses in one type
///    (`Both[T = String, A = ByLength, B = Alphabetical]` — which the bracket cannot
///    spell but a parameter ANNOTATION reaches, measured), and first-matching would pin
///    one onto both deps. For ONE slot the bracket and the argument write the same
///    variable, so they agree and the second push is a no-op.
///  * **An ABSTRACT slot derives nothing.** Inside `report[T, O](s: SortedSet[T = T,
///    O = O])` (§7.1) the slot is bound to a type PARAMETER, not a witness, and must
///    stay a FORWARD of the caller's dictionary. [`is_type_param_value`] is that test,
///    and it is the reason this cannot turn universal polymorphism into a wrong pin.
///  * **Check 1 YES**: the witness provides the spec at all, inline below. (Check 3 refused a
///    WRITTEN witness with constructors and never ran here; proposal 074 stage 9 removed it.)
///
///    DECIDED, NOT LEFT OVER (WI-20260911-TX0G6): a TYPE legitimately carries a
///    concrete witness. WI-1094's inference WRITES one:
///    `SortedSet.empty[T = Pair[Int64, Int64]]()` types as `O = Pair`, the prelude's own
///    pair order, and every later call reads that back here. A result, a parameter, a
///    `let` and an eta arrow typed `O = ConcOrd` all load and RUN in `ConcOrd`'s order.
///    Check 3 here would refuse the compiler's own inference. MEASURED by moving it
///    here: exactly three pre-existing tests fail. They are wi858's and wi869's
///    bracket-less `SortedSet`s of pairs, which carry the inferred `O = Pair`, and
///    wi_r10kc's consumer typed with a concrete `MySet`. The only other failure is
///    TX0G6's own boundary row. The three corpora read no concrete witness here at all.
///
///    WI-20260911-6B67S added CHECK 1 here, and the shape of the bug is why it belongs
///    here. This producer already ran check 1 on every NESTED slot witness
///    ([`check_slot_witnesses_provide`]) and on no top-level one, and the gap was
///    covered by a claim that [`check_selection_bindings`] "decides it more precisely,
///    at this call's own bindings". It does not: it asks the NARROWER question, renders
///    "provides the spec, but not at these bindings" from an invariant only the BRACKET
///    producer establishes, and `continue`s entirely when the goal has no candidates.
///    So a witness providing NOTHING was described as providing it — and on this
///    function's OTHER caller (the eta path, `eta.rs`' `no check_selection_bindings
///    here, unlike the direct call`) nothing asked at all. Running check 1 at the
///    producer makes the consumer's assumption TRUE instead of making the consumer ask.
pub(super) fn selections_from_slot_bindings(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    op: &OperationInfoFull,
    fn_sym: Symbol,
    mut selected: Vec<InstanceSelection>,
    span: Option<Span>,
) -> Result<Vec<InstanceSelection>, TypeError> {
    // The overwhelmingly common callee names no slot in EITHER scope, and
    // `call_bracket_scopes` is a memo read plus a per-param intern. Skip both.
    if !names_any_requirement_slot(kb, fn_sym) {
        return Ok(selected);
    }
    // The SAME two scopes rule (1) binds, read through the same owner — a slot
    // reachable by a bracket key and a slot readable from σ are one list, so a scope
    // added there cannot be forgotten here.
    for (name, var) in call_bracket_scopes(kb, op, fn_sym) {
        let Some(spec_sort) = named_slot_spec(kb, fn_sym, name) else {
            continue;
        };
        let var_term = type_param_var_term(kb, var);
        // WALKED THEN SURFACED, the pairing `check_apply_iter`'s sibling σ-read of these
        // very vars used (WI-394): the deep walk STOPS at a
        // non-`Term` (`Value::Node`) binding and leaves a bare var behind, which
        // `is_type_param_value` then reads as ABSTRACT — so a `Value::Node`-carried
        // witness would derive no selection and say nothing about it. Walking without
        // surfacing is the silent skip, not a shortcut.
        let walked = walk_type_deep(kb, subst, var_term);
        let bound = surface_node_binding_to_term(kb, subst, walked);
        if is_type_param_value(kb, bound) {
            continue;
        }
        // `sort_functor_of_view`'s `TermId` face — the SAME head read
        // `selection_witness_sym` gives a bracket value, and for the same reason: a
        // witness may carry type arguments (§4.5) and its BASE is what identifies it.
        // `None` here is a slot bound to something with no sort head at all — an arrow,
        // a tuple, an effect row.
        //
        // WI-20260911-6B67S — LOUD for ONE of the two carriers that land here, where
        // this used to `continue` for both. The skip was argued as "no witness to name,
        // and `check_selection_bindings` has no goal to judge it against; the
        // requirement's own route reports it", and the last clause was MEASURED FALSE:
        // `SortedSet[T = Int64, O = (Int64, Int64)].empty()` LOADED CLEAN, the written
        // `O` dropped and the requirement answered by an ordinary search. It only looks
        // reported when two providers happen to tie, and then it is reported as an
        // AMBIGUITY — never as the malformed binding it is. With one provider the
        // author's text is silently replaced by the search's answer, which is the silent
        // wrong answer the callee bracket has always refused (`SelectionValueNotASort`,
        // [`seed_op_type_args`]).
        //
        // WHICH CARRIER IT IS, ASKED OF [`slot_binder_state`] AND NOT OF THE `None`.
        // `sort_functor_of` answering `None` is TWO situations, and `is_type_param_value`
        // one line up separates only part of them — it reads a flex var and a sort
        // PARAMETER as abstract, and says nothing about a SKOLEM or the `s.O`
        // [`UnwrittenFill::Projection`] an UNWRITTEN slot is filled with. Those are
        // `Quantified`: the enclosing signature said "any", the dictionary must arrive
        // from the caller's frame, and refusing them breaks §7.1 forwarding outright —
        // MEASURED, 11 rows across `wi1094`, `wi844`, `wi_ee0ep` and `wi_r10kc`, every
        // one of them an unwritten slot taking its argument's own comparator. Only
        // [`SlotBinderState::NoWitnessReading`] — an arrow, a tuple, an effect row, a
        // denoted value — is a carrier no `provides` can ever answer, and it alone is
        // refused. That is also the enum's own reason for existing separately from
        // `Decided`, now load-bearing rather than documentary.
        let Some(witness) = sort_functor_of(kb, bound) else {
            if matches!(
                slot_binder_state(kb, &TermIdView(bound)),
                SlotBinderState::NoWitnessReading
            ) {
                return Err(TypeError::SelectionValueNotASort {
                    span,
                    op: fn_sym,
                    spec: spec_sort,
                });
            }
            continue;
        };
        // §4.4 CHECK 1, which this producer ran on a witness's NESTED slots
        // (`witness_value_slot_selections` → `check_slot_witnesses_provide`, one line
        // down) and on none of its TOP-LEVEL ones — inconsistent by exactly one level,
        // and the whole of WI-20260911-6B67S. A nested `ListOrd[OE = NotOrd]` was
        // refused by name while the `O = NotOrd` carrying it was passed on to be guessed
        // about downstream.
        //
        // HERE RATHER THAN AT THE CONSUMER, because this is what makes
        // [`check_selection_bindings`]' `at_bindings: true` TRUE rather than merely
        // rendered: both of this function's callers now hand on a checked selection,
        // including the eta one that runs no `check_selection_bindings` at all. The
        // shared owner is what keeps the two producers' answer to "does it provide" one
        // answer — [`seed_op_type_args`] reaches the same check through
        // [`validate_instance_selection`].
        check_witness_provides_spec(kb, fn_sym, spec_sort, witness, span)?;
        // WI-870: and the witness's OWN slot bindings, read out of the same type. A
        // named slot IS a type parameter (§4.7), so `SortedSet[T = List[P], O =
        // ListOrd[OE = LexFst]]` carries the nested selection in the ARGUMENT exactly
        // as the bracket carries it — reading only the base here would drop it on
        // every call after the construction site, which is the very asymmetry WI-844
        // built this producer to close.
        let slots = witness_value_slot_selections(kb, fn_sym, witness, &Value::term(bound), span)?;
        let args = witness_type_args(kb, witness, &Value::term(bound));
        let slot = named_slot_key(kb, fn_sym, name, span)?;
        push_selection(
            kb,
            &mut selected,
            spec_sort,
            slot,
            SelectedProvider::Witness(witness),
            slots,
            args,
            fn_sym,
            span,
        )?;
    }
    Ok(selected)
}

/// WI-1094 — what a callee's NAMED requirement slot's binder resolves to AT THIS CALL,
/// which is the question 058 §3.4's two halves are told apart by.
///
/// A named slot IS a type parameter, so the binder's binding is a THREE-way question
/// and every previous reader asked a two-way one. [`is_type_param_value`] answers
/// "abstract", collapsing a still-FLEX variable with a skolem — and those are the two
/// cases that must diverge here: a flex var is *nobody has said*, which §3.4 leaves "to
/// inference"; a skolem is *the enclosing signature said ANY*, which is a universally
/// quantified parameter whose dictionary must arrive from the caller's frame, never be
/// constructed here.
enum SlotBinderState {
    /// A still-FLEX variable — the slot is unwritten at every site that could have
    /// written it. `SortedSet.empty[T = Pair[…]]()`: `O` appears only in the RESULT, so
    /// this call CONSTRUCTS the value and choosing its order is this call's to make.
    Unspoken(VarId),
    /// A skolem: a `Var::Rigid`, or the `s.O` projection [`UnwrittenFill::Projection`]
    /// mints for a parameter's unwritten slot. `size(s: SortedSet[T = String])` means
    /// "any order" — the value flowing in already chose, and its choice is not
    /// recoverable here.
    Quantified,
    /// A witness sort. Already decided — [`selections_from_slot_bindings`] reads it back
    /// as a tier-1 pin, and this mechanism has nothing to add.
    Decided,
    /// A carrier with NO witness reading at all — an arrow, a tuple, an effect row, a
    /// denoted value. Split from [`Self::Decided`] rather than folded into it (code
    /// review) because the two skip for OPPOSITE reasons and calling this one "decided"
    /// asserts a witness that is not there.
    ///
    /// Skipped all the same, and the sibling reader is STILL why — but for the opposite
    /// reason to the one recorded here until WI-20260911-6B67S. This used to cite
    /// [`selections_from_slot_bindings`]' own skip and its claim that *"the requirement's
    /// own route reports it"*, concluding that refusing here "would take that report away
    /// from the route that can render it". MEASURED: no route reported it —
    /// `SortedSet[T = Int64, O = (Int64, Int64)].empty()` loaded clean and the search
    /// silently supplied a provider the author had not written.
    ///
    /// So the sibling now REFUSES (`SelectionValueNotASort`, at the producer, for both
    /// the bracket and the type channel), and this arm skips because that refusal has
    /// already happened upstream — there is nothing left here to report. The dependency
    /// runs the other way now, and is load-bearing in that direction: if the producer's
    /// refusal is ever relaxed, this arm silently goes back to dropping the binding.
    NoWitnessReading,
}

/// WI-1094 — classify one named slot's binder. See [`SlotBinderState`].
///
/// NO `subst` PARAMETER, and the absence is a claim rather than an omission: `bound` is
/// what `surface_node_binding_to_term(walk_type_deep(subst, …))` returned, and that PAIR
/// is the substitution read — the walk resolves every binding, the surfacing recovers
/// the `Value::Node`-carried ones the walk stops at. A variable surviving both is
/// therefore unbound, and re-probing `subst` here would be a second reading of one fact
/// that can only disagree with the first. [`selections_from_slot_bindings`] and
/// WI-272's type-arg stamp read these very variables through the same pair and called a
/// surviving var abstract on the same grounds.
///
/// ASKED THROUGH [`type_head`], NOT BY MATCHING CARRIERS — WI-1079's lesson, and here it
/// is load-bearing rather than tidy: the erased slot arrives in TWO forms and a
/// hand-rolled `Term::Var` test sees only one. A slot omitted at the TOP LEVEL of a
/// parameter's type is filled with the `s.O` PROJECTION ([`UnwrittenFill::Projection`]),
/// a `TypeHead::ExprCarried`; one omitted in a NESTED binding is filled with a fresh
/// `Var::Rigid`, a `TypeHead::Skolem`. Both say the same thing — the caller quantified
/// it — and `erase3`, the shape this ticket exists for, is the projection one.
fn slot_binder_state<V: TermView>(kb: &KnowledgeBase, bound: &V) -> SlotBinderState {
    match type_head(kb, bound) {
        // The only "nobody has said" carrier: an engine flex variable no seeding, no
        // argument and no expected type bound.
        TypeHead::FlexVar(vid) => SlotBinderState::Unspoken(vid),
        // Every spelling of "the enclosing signature quantified this". A skolem and the
        // two projection neutrals are WI-400 ζ's rigid types; a reflect-minted
        // `TypeVar` carries a name and nothing else, so it can decide nothing either.
        TypeHead::Skolem(_)
        | TypeHead::ExprCarried
        | TypeHead::RigidProjection
        | TypeHead::TypeVar(_) => SlotBinderState::Quantified,
        // A bare or applied SORT reference — a witness, unless the "sort" is one of the
        // enclosing declaration's own parameters, which is abstract for the same reason
        // a skolem is ([`is_type_param_value`] reads these two shapes as abstract too).
        TypeHead::SortRef(s) | TypeHead::Parameterized { base: s } => {
            if is_sort_param_symbol(kb, s) {
                SlotBinderState::Quantified
            } else {
                SlotBinderState::Decided
            }
        }
        // Everything else is a carrier with no witness reading. ENUMERATED as its own
        // answer rather than swept into `Decided` — see [`SlotBinderState::NoWitnessReading`].
        _ => SlotBinderState::NoWitnessReading,
    }
}

/// WI-1094 — the `requires` entry a named slot `binder` of the CALLEE's ENCLOSING SORT
/// demands, decoded into the goal it states at this call's bindings.
///
/// THE SORT LEVEL ONLY, which is why there is no second decoder here. An OP-scoped named
/// slot is skipped by the caller (see [`infer_named_slot_bindings`]), and writing its
/// branch anyway was measured to be actively wrong: `op_dict_entries` yields the
/// NORMALIZED `SortView` shape while [`goal_from_op_requires_entry`] decodes the BARE
/// application on purpose, so pairing them yields a binding-free goal that every provider
/// matches — the exact vacuous-check shape that function's own doc warns about.
///
/// BY SLOT INDEX, verified — [`dict_chain_index_of_named_slot`] owns the claim that
/// `NamedRequirementSlot::slot` IS the dictionary-chain index and refuses when the entry
/// found there demands another spec. Not by SPEC: two slots on one spec are two
/// PARAMETERS with two bindings, and answering one slot's goal into the other's binder
/// is a wrong dictionary that loads clean.
fn named_slot_goal(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    fn_sym: Symbol,
    owner: Symbol,
    binder: Symbol,
    span: Option<Span>,
) -> Result<Option<(RequiresEntry, SortGoal)>, TypeError> {
    // `owner` came from [`named_slot_owner`], which found the slot there, so this and the
    // index below are total. `SlotSelectionUnindexable` is still an ERROR rather than a
    // `None`: it means the declaration order and the dictionary order have drifted, and
    // pinning the wrong slot resolves a real goal with a real provider and computes a
    // wrong answer ([`dict_chain_index_of_named_slot`] argues it).
    let Some(slot) = named_requirement_slot_of(kb, owner, binder) else {
        return Ok(None);
    };
    let idx = dict_chain_index_of_named_slot(kb, owner, &slot, fn_sym, span)?;
    let Some(entry) = provider_dict_entries(kb, owner, None)
        .entries()
        .get(idx)
        .cloned()
    else {
        return Ok(None);
    };
    let concrete = substituted_entry(kb, &entry, subst);
    let goal = goal_from_requires_entry(kb, &concrete);
    Ok(goal.map(|g| (concrete, g)))
}

/// WI-1094 — WHICH DECLARATION owns the named slot `binder` of `fn_sym`, and what spec it
/// demands: the operation's own scope, else its enclosing SORT's.
///
/// [`named_slot_spec`]'s ladder with the OWNER kept, and it exists because dropping the
/// owner is what let two readers disagree about it. That function answers a `Symbol` for
/// four callers who only need the spec; this walk needs to know *whose* slot it found —
/// to skip the op-scoped case (058 §3.9) and to index the right chain — and re-deriving
/// the owner from a second ladder is how the legs drift (`impl_parent_of_op` against the
/// kind-gated `impl_parent_sort_of_op`; see [`names_any_requirement_slot`]).
///
/// The SORT-kind gate is this ladder's, deliberately: a FREE operation's "parent" is its
/// NAMESPACE, which has no dictionary chain to index, so a namespace-level slot answers
/// `None` here and the call keeps its pre-existing reading rather than being classified
/// against a chain that does not exist.
fn named_slot_owner(
    kb: &KnowledgeBase,
    fn_sym: Symbol,
    binder: Symbol,
) -> Option<(Symbol, Symbol)> {
    if let Some(slot) = named_requirement_slot_of(kb, fn_sym, binder) {
        return slot.spec_base.map(|spec| (fn_sym, spec));
    }
    let parent = impl_parent_sort_of_op(kb, fn_sym)?;
    let slot = named_requirement_slot_of(kb, parent, binder)?;
    slot.spec_base.map(|spec| (parent, spec))
}

/// WI-1094 (058 §3.4, second half) — **INFER AN OMITTED NAMED SLOT INTO THE TYPE**, and
/// REFUSE the erasure §3.9 cannot serve. Both halves are one walk because they are one
/// question asked of one binding, and splitting them is how the second gets forgotten.
///
/// §3.4: *"Omitting a named slot in type position means ANY … Omitting it at a call
/// leaves it to inference (the ladder, §3.2)."* WI-861 delivered the ladder for a
/// DISPATCH and deliberately withheld it at a named slot ([`DefaultRung`]), because a
/// dictionary-only answer writes nothing into the TYPE: `empty` would pick an order, and
/// the very next `insert(s, x)` would see an unbound `O` and pick again, independently.
/// So the answer goes into the BINDER's variable. Everything downstream is already
/// built: `resolved_ret` walks it, so the choice rides in the constructed value's type;
/// [`selections_from_slot_bindings`] reads it back at every later bracket-less call as
/// an ordinary tier-1 pin; and THIS call's own dictionary build sees the same pin,
/// because this runs before both.
///
/// **THE LADDER'S OWN ORDER IS WHAT MAKES IT SAFE, and it is not re-implemented here.**
/// [`resolve`] answers `FromScope` when the caller's frame already carries a dictionary
/// for the goal, and `FromScope` pins no impl ([`ResolvedRequiresNode::impl_sort`] is
/// `None`) — so a slot the caller supplies is left alone and keeps forwarding. Only a
/// CONSTRUCTION (`Leaf`/`Conditional`) names a provider, and only then is there anything
/// to write into the type. A tie or a miss binds nothing: the existing refusal at the
/// dictionary build is the better diagnostic, and it still fires.
///
/// **AND THE ERASURE, which is the second face of the same measurement.** Where the
/// binder is [`SlotBinderState::Quantified`] — a signature wrote `SortedSet[T = Int64]`
/// and left `O` universally quantified — a construction is not inference, it is a rival
/// dictionary for a value that already chose. MEASURED (WI-861, `erase3`): a
/// `SortedSet[T = Int64, O = Descending]` inserted into through such a signature read
/// back **3** where the slot-keeping route read **7**, the erased route having built its
/// dictionary from `Int64`'s own ascending `Ord`. §3.9 leaves two repairs — forward the
/// value's own dictionary, or refuse — and forwarding is unavailable BY CONSTRUCTION: a
/// dictionary is never carried by a value, only by a frame, so a signature that declares
/// no slot for it has nothing to forward. Hence the refusal, and hence it is
/// COUNT-INDEPENDENT: before this ticket the two-provider spelling was loud only by
/// accident of the tier-3 tie, while the one-provider spelling loaded clean and
/// constructed silently.
///
/// `Ok(())` with nothing bound is the overwhelmingly common answer — the gate is one
/// `is_empty()` on the callee's own slot index.
#[allow(clippy::too_many_arguments)]
pub(super) fn infer_named_slot_bindings(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    op: &OperationInfoFull,
    fn_sym: Symbol,
    caller_requires: &DictChain,
    param_rigids: &[(VarId, TermId)],
    selected: &[InstanceSelection],
    // WI-20260921-EE0EP — the operation whose BODY holds this call. Its chain is what
    // says whether an unwritten slot now has a channel; see the `Quantified` arm.
    enclosing_op: Option<Symbol>,
    span: Option<Span>,
) -> Result<(), TypeError> {
    if !names_any_requirement_slot(kb, fn_sym) {
        return Ok(());
    }
    // The SAME two scopes rule (1) binds and `selections_from_slot_bindings` reads, so
    // a slot reachable by a bracket key is a slot this can infer, with no third list.
    for (name, var) in call_bracket_scopes(kb, op, fn_sym) {
        // ONE LADDER, WALKED ONCE, and the owner it lands on is carried to every reader
        // below. The first cut asked twice — `named_slot_spec` here (whose parent leg is
        // `impl_parent_of_op`) and [`named_slot_goal`] again (whose leg was the
        // kind-gated `impl_parent_sort_of_op`) — which is precisely the drift
        // [`names_any_requirement_slot`]'s doc names: a free operation's "parent" is its
        // NAMESPACE, so the two legs answer differently for one, and the disagreement
        // showed up as this walk classifying a slot and then finding no goal for it —
        // i.e. SILENTLY ACCEPTING an erasure. Resolving the owner once makes the two
        // unable to disagree.
        let Some((owner, spec_sort)) = named_slot_owner(kb, fn_sym, name) else {
            continue;
        };
        // AN OP-SCOPED NAMED SLOT IS OUT OF SCOPE FOR THIS MECHANISM, and the reason is
        // the mechanism's own definition rather than caution. The answer here is written
        // into a TYPE PARAMETER so that it rides in a VALUE's type; 058 §3.9 says an
        // op-scoped requirement is "evidence about THIS CALL of THIS OPERATION, belonging
        // to no instance", so there is no value to carry it and nothing for the write to
        // buy. Such a call keeps its pre-existing reading — `[d = W]`, or
        // `UnconstrainedTypeParam` if omitted.
        //
        // WI-1091 REMOVED THE SECOND HALF of this reason, and it is worth saying that it
        // is gone rather than leaving the narrower claim looking co-signed. The half was:
        // "WI-841 says the same thing from the other side: that route is served by
        // value-directed dispatch at eval, which never sees a selection, so a bracket
        // there is refused outright once two providers answer". It no longer is — a
        // written `[d = W]` on an op-scoped slot now DECIDES
        // (`wi1094_named_slot_inference_test::an_op_scoped_named_slot_keeps_its_own_
        // reading` drives it to `LoudDesc`'s 99). Declining to INFER one is still right,
        // for the first reason alone.
        if owner == fn_sym {
            continue;
        }
        let var_term = type_param_var_term(kb, var);
        let walked = walk_type_deep(kb, subst, var_term);
        let bound = surface_node_binding_to_term(kb, subst, walked);
        let state = slot_binder_state(kb, &TermIdView(bound));
        match state {
            // Already decided by a bracket or by an argument's type — WI-844's σ read
            // pins it, and this has nothing to add. `NoWitnessReading` skips too, for the
            // OTHER reason its doc gives: the requirement's own route owns that report.
            SlotBinderState::Decided | SlotBinderState::NoWitnessReading => continue,
            // 058 §7.1's abstract form, and the ONE shape a quantified slot may take:
            // the parameter's TYPE writes the binder as one of THIS signature's own
            // declared parameters (`first(s: SortedSet[T = T, O = O])` on a sort that
            // declares `requires O: Ord[T]`). Then the caller's matching slot supplies
            // the dictionary FOR THAT PARAMETER, so what arrives is the value's own —
            // §3.9's "run time copies it along", spelled in the type.
            //
            // ASKED OF `param_rigids` — the body's parameter→skolem map — because
            // "declared here" is exactly what that map records, and no weaker test does.
            // In particular "the frame supplies SOMETHING for this spec" does NOT: a sort
            // with an ANONYMOUS `requires Ord[LT]` covers the goal and forwards, but its
            // dictionary answers a constraint of ITS OWN and is not the order the argument
            // was built with — the erase3 wrong answer, reached through a forward instead
            // of a construction. The binder having no declaration is precisely what says
            // the signature left the slot out.
            //
            // ABOVE the goal decode, for cost and for one correctness reason: this is the
            // common path in any program using §7.1's form, and `named_slot_goal` can
            // raise `SlotSelectionUnindexable`, which must not reach a call this arm
            // accepts.
            //
            // **IT MATCHES ONE OF THE THREE CARRIERS `Quantified` ADMITS, and that bound
            // is recorded rather than closed** (code review). `param_rigids` holds
            // `Var::Rigid` terms, so a binder reaching the typer as `TypeHead::TypeVar` or
            // as a `SortRef` to a sort parameter — `slot_binder_state`'s other
            // two `Quantified` carriers for the same abstract binding — can never equal an entry here
            // and would be REFUSED where a rigid forwards. Left as is on measurement, not
            // on faith: neither the suite, the corpus, nor a review probe could construct
            // a program reaching either carrier in this position, and widening the match
            // blind would add a second, undriven reading of "declared here". The failure
            // direction is also the safe one — a spurious `ErasedRequirementSlot` is loud
            // and names its repair, where the alternative is the silent wrong order this
            // whole arm exists to stop. If one ever surfaces, the fix is to ask the
            // question carrier-neutrally (resolve the binder to its canonical `VarId` and
            // match `param_rigids`' KEY), not to add a second carrier test.
            //
            // "DECLARED HERE" ADMITS A FORWARD, AND WHETHER IT IS SOUND IS DECIDED WHERE IT
            // IS ANSWERED (WI-20260923-WN9P8). It admits a PLAIN parameter as well as a
            // named slot's binder, and the dictionary build used to answer both by the
            // slot's GOAL, keyed by spec. So in `sort R3 { sort P = ?; requires OE:
            // WeakOrd[E] }` a parameter typed `SortedSet[T = E, O = P]` took `OE`'s
            // dictionary, and a set typed `ByLength` was inserted into in `RevLen`'s order.
            // The build now answers a forward out of the frame's dictionary FOR the
            // parameter ([`project_forwarded_slot`] → [`binder_frame_slot`]), or refuses it.
            // Asking "is the binder a slot" HERE instead was built at TX0G6 and reverted:
            // it also refused a plain parameter that a requirement binds a carrier's slot
            // to, which the frame does hold a dictionary for (`wi456_no_scope_route_test`'s
            // Strategy-2b rows).
            SlotBinderState::Quantified
                if param_rigids.iter().any(|(_, rigid)| *rigid == bound) =>
            {
                continue
            }
            // WI-20260921-EE0EP — SUPPLIED AFTER ALL: the binder is the WI-1059 projection
            // `p.<slot>` off a PARAMETER, and the enclosing operation's chain carries a
            // `FromParam` slot for exactly that pair. The caller fills it from the
            // ARGUMENT's own type, so this is a forward and not the rival construction
            // WI-1094 refused — the same `continue` §7.1's declared form takes above.
            //
            // ASKED OF THE CHAIN, NOT OF THE SHAPE, and the difference is the whole
            // safety of this arm. The projection's shape and the synthesized entry are
            // derived from one condition, so testing the shape alone would USUALLY agree
            // — and on the day it did not, the refusal would stand down with no slot to
            // read and the program would load clean and die at eval reading an unbound
            // `__req_*`. That is the failure the typer refuses everywhere else; so the
            // question asked here is the one that matters, "is there a slot", and the
            // shape is only how the slot is found.
            SlotBinderState::Quantified if param_supplied_slot(kb, enclosing_op, bound) => continue,
            SlotBinderState::Unspoken(_) | SlotBinderState::Quantified => {}
        }
        // BEST-EFFORT, AND NOTHING BELOW MAY BE GATED ON IT. `goal_from_requires_entry`
        // answers `None` for a spec it cannot decode, and making the REFUSAL conditional
        // on a successful decode would turn "I could not read this requirement" into "this
        // erasure is fine" — a silent accept of the one thing this function exists to
        // refuse. The `Unspoken` arm may skip on `None` (not binding is the conservative
        // direction, and the dictionary build then reports whatever it finds); the
        // `Quantified` arm uses the goal only to NAME a provider in its message.
        let decoded = named_slot_goal(kb, subst, fn_sym, owner, name, span)?;
        // WI-20261013-0K8WD — what the call selected FOR THIS REQUIREMENT, and nothing it
        // selected for another on the same sort. A slot nobody wrote has a selection all
        // the same where an operation states the requirement again under no name and the
        // call wrote that line's key (`requires m: Mon[T = HT]` on the sort, `requires
        // Mon[T = HT]` on the operation, `[Mon = Sum]`): the two are one requirement, and
        // `m` is `Sum`.
        let pin = if selected.is_empty() {
            None
        } else {
            let key = named_slot_key(kb, fn_sym, name, span)?;
            selection_for_slot(kb, selected, spec_sort, key)
        };
        // WI-20261013-50ZMN — THE CALL NAMED A REQUIREMENT OF THE ENCLOSING DECLARATION
        // FOR THIS ONE, through the key of a line that states it again: `[Mon = Plus]`
        // over `requires m: Mon[T = HT]` and an operation's `requires Mon[T = HT]`.
        // Nothing is searched for it. The slot's parameter IS that parameter, as `[m =
        // Plus]` would have bound it, so that is what is written into it — and the
        // dictionary is the frame's own, forwarded where it is built
        // ([`project_forwarded_slot`]).
        if let Some(enclosing) = pin.and_then(InstanceSelection::enclosing) {
            if let SlotBinderState::Unspoken(vid) = state {
                let rigid = param_rigids.iter().find_map(|(canonical, rigid)| {
                    let declared = kb.type_param_of_canonical_var(*canonical)?;
                    (kb.local_name_of(declared) == kb.local_name_of(enclosing)).then_some(*rigid)
                });
                if let Some(rigid) = rigid {
                    subst.bind_term(kb, vid, rigid);
                }
            }
            continue;
        }
        match state {
            SlotBinderState::Unspoken(vid) => {
                let Some((_, goal)) = decoded else {
                    continue;
                };
                // THE LADDER, WITH THE CALLER'S FRAME IN SCOPE — which is what keeps the
                // inference a rung and not an override. `resolve` answers `FromScope`
                // when the frame already carries this goal's dictionary, and `FromScope`
                // pins no impl, so nothing is written and the forward stands. Only a
                // CONSTRUCTION names a provider, and only then is there anything to put
                // in the type.
                let scope = ResolutionScope {
                    available_requires: caller_requires,
                    sigma: Some(&SigmaCtx {
                        subst,
                        param_rigids,
                    }),
                    pin,
                    sub_goal_requires: &[],
                };
                // ASKED AS THE DICTIONARY BUILD ASKS IT: a carrier written as its bare sort is
                // read at its open slots by both (the provision matcher reads it so), or this
                // binds nothing where the build then constructs.
                let asked = resolve_with_rung(kb, &goal, &scope, DefaultRung::Consult);
                let Some(provider) = (match asked {
                    ResolutionResult::Resolved(tree) => tree.impl_sort(),
                    // A tie or a miss binds nothing: the dictionary build's own refusal
                    // names the candidates and the bracket to write, which is the better
                    // diagnostic, and it still fires.
                    _ => None,
                }) else {
                    continue;
                };
                // The witness as a TYPE. A bare sort reference is what a written
                // `[O = ByFst]` lowers to and what `sort_functor_of` reads back, so the
                // inferred binding and the written one are one spelling.
                let witness_term = kb.alloc(Term::Ref(provider));
                subst.bind_term(kb, vid, witness_term);
            }
            SlotBinderState::Quantified => {
                // Past the skip above, so the binder is one the signature never declared.
                //
                // What a construction WOULD have taken, which is what makes the message
                // actionable. Deliberately resolved with an EMPTY scope: a frame entry
                // that merely covers the goal is the case being refused, so consulting the
                // frame here would answer `FromScope`, pin no impl, and say nothing.
                //
                // `None` DOES NOT EXCUSE THE CALL, and gating on it was a first cut that
                // MEASURED WRONG. Where the element is abstract (`Loose requires Ord[LT]`
                // over its own `LT`) no construction is possible at all, so the gate
                // declined — and the dictionary build then FORWARDED the caller's own
                // anonymous `Ord[LT]`, which is a constraint of `Loose`'s and not the
                // order the argument was built with. Driven: a `Descending` set inserted
                // into through such a body read back **3** where its own order says 7.
                // The refusal is about the slot being unsupplied, not about what a rival
                // would have been, so the provider is a detail of the MESSAGE.
                let provider = decoded.and_then(|(_, goal)| {
                    let scope = ResolutionScope {
                        available_requires: &[],
                        sigma: Some(&SigmaCtx {
                            subst,
                            param_rigids,
                        }),
                        pin,
                        sub_goal_requires: &[],
                    };
                    match resolve_with_rung(kb, &goal, &scope, DefaultRung::Consult) {
                        ResolutionResult::Resolved(tree) => tree.impl_sort(),
                        _ => None,
                    }
                });
                // WI-20260921-EE0EP — WHICH RESIDUE, read off the binder itself. A
                // projection means the parameter channel APPLIES and was declined, which
                // only the collision screen does ([`param_derived_requires`]); anything
                // else is a skolem nothing spells, so no argument could have named a
                // provider. `param_supplied_slot` has already answered `false` above, so a
                // projection reaching here had no chain entry.
                //
                // THE COLLISION SCREEN IS THE COMMON WAY THERE, NOT THE ONLY ONE, and the
                // message says "already answers" of all of them. `param_derived_requires`
                // also declines a slot whose binding does not lower, one whose
                // `dict_chain_index` drifts, and one whose goal cannot be decoded — each
                // rare, each reported here as a collision that did not happen. Recorded
                // rather than split: every one of them is a decline the author cannot act
                // on differently, and inventing a fourth message for a path no fixture
                // reaches is the undriven arm the typer has already deleted once.
                // A THIRD ARM WAS HERE AND IS GONE. `ChannelClosedByOwnRequires` reported
                // an operation that wrote its own `requires` and so got no channel — a
                // restriction that existed only while `whole_frame` was CONDITIONAL, and
                // that WI-20260921-3G1YT's unconditional form dissolved (see
                // [`op_has_param_derived_slot`]). Such an operation now TAKES the channel,
                // measured at both rival orderings, so the arm became unreachable and an
                // unreachable arm is a message nobody can check.
                let reason = if matches!(
                    extract_type(kb, &Value::term(bound)),
                    TypeExtractor::ExprCarried { .. }
                ) {
                    ErasedSlotReason::AmbiguousWithFrame
                } else {
                    ErasedSlotReason::NoReceiver
                };
                return Err(TypeError::ErasedRequirementSlot {
                    span,
                    op: fn_sym,
                    binder: name,
                    reason,
                    // The slot's spec off the ONE ladder above, not off the decoded entry:
                    // the message must not go missing with the decode.
                    spec: spec_sort,
                    provider,
                });
            }
            SlotBinderState::Decided | SlotBinderState::NoWitnessReading => {
                unreachable!("filtered above")
            }
        }
    }
    Ok(())
}

/// WI-844 — does `fn_sym` or its enclosing SORT name any requirement slot (§4.7)?
///
/// The cheap gate on [`selections_from_slot_bindings`], and its own function because
/// "the operation's scope, else its enclosing sort's" already has three askers
/// ([`call_bracket_scopes`], [`callee_requirement_slots`], [`named_slot_spec`]) and a
/// fourth spelling of it is how the parent's KIND GATE goes missing: the other two
/// that resolve a parent require it to be a `Sort`, because a FREE operation's "parent"
/// is its NAMESPACE. That changes nothing today — a namespace's slot index is empty —
/// which is exactly why the drift would be silent. WI-956 made the gate itself one
/// function ([`impl_parent_sort_of_op`]), so there is no longer a spelling to drift.
pub(super) fn names_any_requirement_slot(kb: &KnowledgeBase, fn_sym: Symbol) -> bool {
    let owns = |owner: Symbol| !kb.named_requirement_slots(owner).is_empty();
    owns(fn_sym) || impl_parent_sort_of_op(kb, fn_sym).is_some_and(owns)
}

/// WI-841 (058 §4.1 tier 1) — the witness the CALL SITE selected for its UNNAMED
/// requirement of `spec`, if any: the callee's one anonymous `requires` of that sort, or
/// a spec operation's own dispatch. A requirement the callee names is asked for by its
/// name ([`selection_for_chain_entry`]).
///
/// One owner for the pin criterion, because the dispatch-level sites ask it and each is a
/// place where explicit selection must outrank a FORWARD: the WI-239 defer pre-check and
/// `dispatch_spec_op_cached`'s defer trigger (both "the enclosing frame answers this"),
/// and the callee's sibling-inherit test. "Forwarding" has no single owner in the typer
/// (the cover predicates `entries_cover` / `requires_entry_covers_goal` /
/// `find_requires_slot` / `find_requires_location` are four askers sharing only their
/// inner pair verdict, WI-826), and folding the pin into them would push a PER-CALL
/// policy into predicates the req-insertion pass and the eval bridge also call.
pub(super) fn pinned_witness_for(
    kb: &KnowledgeBase,
    selected: &[InstanceSelection],
    spec: Symbol,
) -> Option<Symbol> {
    pinned_selection_for(kb, selected, spec).and_then(InstanceSelection::witness)
}

/// WI-870 — the WHOLE selection [`pinned_witness_for`] reads its witness out of, for a
/// caller that also needs the witness's own slot bindings ([`resolve_inner`]'s step 0,
/// through [`ResolutionScope::pin`]).
pub(super) fn pinned_selection_for<'a>(
    kb: &KnowledgeBase,
    selected: &'a [InstanceSelection],
    spec: Symbol,
) -> Option<&'a InstanceSelection> {
    selection_for_slot(kb, selected, spec, SelectedSlot::Unnamed)
        .filter(|s| s.witness().is_some())
}

/// WI-20261013-50ZMN — the requirement of the ENCLOSING declaration the call site named
/// for its unnamed requirement of `spec`, by its name ([`SelectedProvider::Enclosing`]):
/// `Mon.combine[Mon = Plus](a, b)`. The other answer [`pinned_selection_for`]'s question
/// has; a call writes one of the two or neither.
pub(super) fn enclosing_selection_for(
    kb: &KnowledgeBase,
    selected: &[InstanceSelection],
    spec: Symbol,
) -> Option<Symbol> {
    selection_for_slot(kb, selected, spec, SelectedSlot::Unnamed)
        .and_then(InstanceSelection::enclosing)
}

/// WI-20261013-0K8WD — the selection the call made for ONE requirement: `slot` of the
/// callee, which requires `spec`.
///
/// The sort is compared as well as the key. For an unnamed requirement it is the key;
/// for a named one it holds a selection to the requirement it was validated against,
/// where a dispatch has redirected the call to a declaration that gives the name to
/// something else.
pub(super) fn selection_for_slot<'a>(
    kb: &KnowledgeBase,
    selected: &'a [InstanceSelection],
    spec: Symbol,
    slot: SelectedSlot,
) -> Option<&'a InstanceSelection> {
    selected
        .iter()
        .find(|s| s.slot == slot && same_sort_canonical(kb, s.spec_sort, spec))
}

/// WI-20261013-0K8WD — the selection for the requirement at position `j` of the SORT
/// `owner`'s dictionary chain under `provision` ([`slot_key_at`]). `spec` is what that
/// entry requires. The walk that fills a callee's sort half entry by entry asks here;
/// the one that fills an operation's own entries asks [`selection_for_frame_entry`].
pub(super) fn selection_for_chain_entry<'a>(
    kb: &mut KnowledgeBase,
    selected: &'a [InstanceSelection],
    owner: Symbol,
    provision: Option<Symbol>,
    j: usize,
    spec: Symbol,
) -> Option<&'a InstanceSelection> {
    // Nearly every call selects nothing, and the frame lookup interns.
    if selected.is_empty() {
        return None;
    }
    let frame = CalleeFrame::of_sort(kb, owner, provision);
    let slot = slot_key_at(kb, &frame, j);
    selection_for_slot(kb, selected, spec, slot)
}

/// WI-20261130-C77F3 — the selection a provision's slot condition (`O: Ord[T]`) is asked
/// under: the witness sort the call holds for the named slot `slot` (the provider's parameter,
/// `SortedSet.O`), asked for `spec` instead of the slot's own spec. `None` where the call holds
/// no witness sort there — the slot bound to a requirement of the enclosing declaration, or to
/// nothing the call fixed — which the caller refuses: a search would answer by any provider.
pub(super) fn slot_condition_selection(
    kb: &KnowledgeBase,
    selected: &[InstanceSelection],
    slot: Symbol,
    spec: Symbol,
) -> Option<InstanceSelection> {
    let short = short_name_of(kb.local_name_of(slot));
    let named = selected.iter().find(|s| {
        matches!(s.slot, SelectedSlot::Named(b) if short_name_of(kb.local_name_of(b)) == short)
    })?;
    Some(InstanceSelection {
        spec_sort: spec,
        slot: SelectedSlot::Unnamed,
        provider: SelectedProvider::Witness(named.witness()?),
        // The witness's own slots were bound for the slot's spec, whose chain is not this
        // one's; its plain parameters are the witness's whatever it is asked.
        slots: Vec::new(),
        args: named.args.clone(),
    })
}

/// WI-20261013-0K8WD — the selection for the requirement at position `i` of `op`'s
/// frame chain ([`slot_key_at`]). `spec` is what that entry requires.
pub(super) fn selection_for_frame_entry<'a>(
    kb: &mut KnowledgeBase,
    selected: &'a [InstanceSelection],
    op: Symbol,
    i: usize,
    spec: Symbol,
) -> Option<&'a InstanceSelection> {
    if selected.is_empty() {
        return None;
    }
    let frame = CalleeFrame::of_op(kb, op);
    let slot = slot_key_at(kb, &frame, i);
    selection_for_slot(kb, selected, spec, slot)
}

/// WI-870 — the slot binding, if any, that `pin` wrote for dictionary sub-goal `i`.
///
/// The SPEC half is never reachable: those slots are the SPEC's own `requires`, which
/// the provider does not declare and whose names no author can write. `checked_sub`
/// says exactly that, and says it once.
///
/// **EVERY nameable slot is one this dispatch answers**, which is why there is no
/// "this binding steers nothing" arm here — the shape that would need one does not
/// exist. A binder is minted only for a SORT-LEVEL `requires O: Spec[…]` (058 §4's
/// `:- goals` tail mints none: a slot condition `O: Ord[T]`, WI-20261130-C77F3, names an
/// existing slot's provider and is no slot of its own), and since
/// proposal 066 §7 a dispatch's provider half holds exactly the provision it took — no
/// slot of it is one the dispatch declines to answer. If a condition ever gains a
/// binder, it is named here like any other.
///
/// WI-456: `slots` is either producer's list — the bracket pin's `slots`, or
/// a [`CarriedSlot::Pinned`] selection's — since both are keyed by the same chain index.
pub(super) fn slot_pin_at(
    slots: &[SlotSelection],
    i: usize,
    // WI-866: [`DictSubGoals::provider_half_start`], the PRODUCER's split point, not
    // `DictLayout::spec_len` — `chain_index` counts from where the provider walk's
    // output begins, which in the self case is 0 while the layout says `n`.
    provider_half_start: usize,
) -> Option<&SlotSelection> {
    let j = i.checked_sub(provider_half_start)?;
    slots.iter().find(|s| s.chain_index == j)
}

/// WI-456 — who wrote a slot selection: it decides how an unwritten nested binding reads
/// ([`slot_selection_of`]) and how a refusal names its source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SlotPinSource {
    /// A call bracket's value, `[Ord = ListOrd[OE = LexFst]]` (WI-870) — and the same
    /// application read off an ARGUMENT's type at a direct call
    /// ([`selections_from_slot_bindings`]), which shares that reader unchanged.
    Bracket,
    /// The goal's carrier type, through the provision match: `C = SortedSet[T =
    /// String, O = ByLength]` ([`carried_slot`]).
    Carrier,
}

/// WI-20261013-0K8WD — WHICH REQUIREMENT of the callee an [`InstanceSelection`] is for.
///
/// A requirement its declaration NAMES is told from every other by that name, which is
/// also the bracket key and the type parameter that carries the choice (058 §3.4). One
/// with no name is reached by its sort's short name, and only where that picks out one
/// requirement of the callee ([`resolve_call_type_arg_targets`]' rung 2), so the sort is
/// its whole key.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SelectedSlot {
    /// `requires O: WeakOrd[T]`, by its binder — the bare name the declaration wrote,
    /// which is how [`NamedRequirementSlot::binder`](crate::kb::NamedRequirementSlot) and
    /// a bracket key both spell it. An entry that states a named requirement again
    /// under no name is kept under that name too ([`slot_key_at`]).
    ///
    /// NO OWNER BESIDE IT. One call's selections are made against one callee, whose own
    /// parameters and its sort's are disjoint by name (refused at the declaration). A
    /// member a dispatch hands the call to is read by the names IT gives its
    /// requirements, so one that names a requirement otherwise than the operation called
    /// reads no selection for it. No row drives that: a call dispatched by its
    /// receiver's value hands the member no selection at all.
    Named(Symbol),
    /// A requirement with no name — the callee's one unnamed requirement of the sort, or
    /// a spec operation's own dispatch (`Desc.describe[Desc = W](x)`).
    Unnamed,
}

/// WI-841 (058 §4.2) — one explicit provider selection a call site wrote:
/// `f[Spec = W](…)`, or `f[O = W](…)` for a requirement the callee names.
///
/// WI-20261013-0K8WD — KEYED BY THE REQUIREMENT ([`SelectedSlot`]), not by the sort it
/// requires. A callee may declare two requirements on one sort (`requires OK: WeakOrd[T =
/// K]`, `requires OV: WeakOrd[T = V]`) and a call selects a provider for each, so the
/// required sort alone does not say which requirement a selection is for. Two DIFFERENT
/// witnesses for ONE requirement are still refused at the site
/// ([`TypeError::ConflictingSelection`]) rather than first-matched.
///
/// `spec_sort` stays beside the key: it is what [`resolve`]'s goal carries
/// (`SortGoal::spec_sort`), what an unnamed requirement is told by, and what the
/// diagnostics name.
///
/// `Hash` is load-bearing, not derived out of habit: a selection rides in
/// `resolve_cache`'s KEY (`dispatch_spec_op_cached`), and WI-870's `slots` decide the
/// answer exactly as `witness` does — two sites pinning one witness's slot differently
/// resolve differently and must not share an entry.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InstanceSelection {
    /// The spec sort of the selected requirement slot.
    pub spec_sort: Symbol,
    /// Which of the callee's requirements on that sort the selection is for.
    pub slot: SelectedSlot,
    /// What answers it: the witness sort the call named, or a requirement of the
    /// declaration the call is written in.
    pub provider: SelectedProvider,
    /// WI-870 (058 §3.3) — what the witness's OWN named slots were bound to, written
    /// in the key's VALUE position: `fold[Monoid = ListM[O = MyEq]]`. Empty for the
    /// overwhelmingly common bare witness.
    ///
    /// This is a SEPARATE channel from `witness`, not a refinement of it, and §3.3
    /// says why: *pinning does not reach into the resolution tree*. `spec_sort` keys
    /// the goal the CALL made; these key sub-goals of the chosen provider's own
    /// dictionary, which no spec key could reach — two same-spec slots of one witness
    /// (`requires OA: Ord[A]`, `requires OB: Ord[B]`) are one spec and two
    /// answers.
    pub slots: Vec<SlotSelection>,
    /// Proposal 074 stage 4 (WI-20261113-5CZ9F) — what the witness's own PLAIN type
    /// parameters were bound to where the bracket wrote them (`ProjAdditive[X = Int64, Y =
    /// Meters]`), keyed by the parameter's short name, each as its term. A named slot is
    /// [`Self::slots`]' and not here. They fix what the goal does not: `ProjAdditive`'s
    /// `provides Additive[T = Y]` binds `Y` from the goal and leaves `X`, which its `requires
    /// Additive[T = X]` reads, to the bracket. Part of the key `resolve_cache` is read by, as
    /// `slots` are: two sites naming `ProjAdditive` at two `X` are two dictionaries.
    pub args: Vec<(Symbol, WrittenTypeArg)>,
}

/// Proposal 074 stage 4 — a type argument a bracket wrote on a witness, as the value it rides
/// (a term, or an occurrence a type alias rides), compared and hashed by its carrier-agnostic
/// structural fingerprint ([`crate::kb::term_view::GoalKey`]): one type on two carriers is one
/// key, and nothing is lowered to a term to make one.
#[derive(Clone, Debug)]
pub struct WrittenTypeArg {
    pub value: Value,
    key: crate::kb::term_view::GoalKey,
}

impl WrittenTypeArg {
    pub(super) fn of(kb: &KnowledgeBase, value: Value) -> Self {
        let key = crate::kb::term_view::goal_fingerprint(kb, &value, &Substitution::new());
        WrittenTypeArg { value, key }
    }
}

impl PartialEq for WrittenTypeArg {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

impl Eq for WrittenTypeArg {}

impl std::hash::Hash for WrittenTypeArg {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.key.hash(state);
    }
}

impl InstanceSelection {
    /// The witness sort the call named, where it named one.
    pub fn witness(&self) -> Option<Symbol> {
        match self.provider {
            SelectedProvider::Witness(sort) => Some(sort),
            SelectedProvider::Enclosing(_) => None,
        }
    }

    /// The requirement of the enclosing declaration the call named, by its name.
    pub fn enclosing(&self) -> Option<Symbol> {
        match self.provider {
            SelectedProvider::Enclosing(binder) => Some(binder),
            SelectedProvider::Witness(_) => None,
        }
    }
}

/// WI-20261013-50ZMN — WHAT A SELECTION ANSWERS ITS REQUIREMENT WITH.
///
/// A dictionary a call hands a callee is built for a WITNESS the call names, or is one
/// the calling declaration already HOLDS. The second had no spelling for a requirement
/// without a name: `Via.via[M = Plus](…)` hands the caller's `Plus` on through the
/// callee's parameter `M` (058 §7.1, [`forwarded_binder`]), and a callee's unnamed
/// `requires Mon[T]`, or a spec operation's own dispatch, has no parameter to carry it.
/// Until a declaration could hold two requirements of one sort at one type that cost
/// nothing — the frame held one dictionary a goal could mean, and the forward found it
/// by the goal. Where it holds `Plus` and `Times`, the goal names neither.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SelectedProvider {
    /// A witness sort: `[Monoid = AddM]`.
    Witness(Symbol),
    /// A requirement of the ENCLOSING declaration, by the name that declaration gives
    /// it ([`RequiresEntry::binder`]): `[Mon = Plus]` written where `requires Plus:
    /// Mon[T]` is in scope. The frame's own dictionary for it is what the callee is
    /// handed, and what a spec operation called so is dispatched through.
    Enclosing(Symbol),
}

impl SelectedProvider {
    /// The name a diagnostic gives it: the witness sort, or the requirement's name.
    pub fn symbol(self) -> Symbol {
        match self {
            SelectedProvider::Witness(sym) | SelectedProvider::Enclosing(sym) => sym,
        }
    }

    /// Do two name one provider? Two witnesses by their canonical sort.
    fn same(self, kb: &KnowledgeBase, other: SelectedProvider) -> bool {
        match (self, other) {
            (SelectedProvider::Witness(a), SelectedProvider::Witness(b)) => {
                same_sort_canonical(kb, a, b)
            }
            (SelectedProvider::Enclosing(a), SelectedProvider::Enclosing(b)) => a == b,
            _ => false,
        }
    }
}

/// WI-870 (058 §3.3) — one named slot of a WITNESS, bound in a bracket value.
///
/// Keyed POSITIONALLY (`chain_index`), because the spec cannot key it: a witness may
/// declare two slots of one spec, and that is the shape 058's own example has
/// (`requires OA: Ord[A]`, `requires OB: Ord[B]`). The index is into the
/// witness's DICTIONARY CHAIN — i.e. into the PROVIDER half of the dictionary
/// [`dict_sub_goals`] lays out — and it has one owner,
/// [`dict_chain_index_of_named_slot`], per WI-857's standing lesson about positional
/// channels.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SlotSelection {
    /// The slot's binder as the author wrote it (`OA`) — for the diagnostic, which
    /// must name the slot and not merely the sub-goal.
    pub binder: Symbol,
    /// The witness that DECLARES the slot — likewise for the diagnostic, and the sort
    /// `chain_index` indexes.
    pub owner: Symbol,
    /// The slot's position in `owner`'s dictionary chain.
    pub chain_index: usize,
    /// What the value selected for the slot — recursively, since the bound witness may
    /// carry value-position bindings of its own (`W[S = X[Inner = Y]]`).
    pub selection: InstanceSelection,
}

/// WI-841 (058 §4.2 rule 1) — the type parameters a call bracket on `fn_sym` may bind:
/// the operation's own, then its ENCLOSING SORT's. Concatenated rather than laddered:
/// a name declared in both scopes is refused AT THE DECLARATION (WI-840's
/// `check_op_type_param_shadowing`), so the two lists are disjoint by construction and
/// no key can hit two targets. Were they not, an ordered ladder here would be a
/// capture the reader cannot see, which is exactly why that guard exists.
///
/// A sort parameter's `Var` is read through [`sort_type_params_as_pairs`] — whose own
/// doc calls it *"the same shape an operation's own `type_params` take"*, which is
/// exactly the splice this function performs. Reusing it also inherits its SortAlias
/// route (the one `sort_goal_from_subst` and `resolve_param_value_via_subst` read a
/// sort param by, so seeding binds the very variable the callee's signature and its
/// `requires` chain mention) and its memo. WI-954: that route is now the loader's
/// published parameter→variable map, and the `type_params_of_sort` walk the memo used
/// to shield is an owner-scope read.
///
/// KIND-GATED, for the reason the same pairing at [`rigidify_op_type_params`]'s call
/// site is: `impl_parent_of_op` strips the last segment and resolves, so a FREE
/// operation's "parent" is its NAMESPACE, which declares no type parameters and has
/// nothing to contribute.
///
/// The key is the BARE short name — the cached pairs are keyed by the QUALIFIED param
/// symbol, while a bracket key lowers to a bare interned `Symbol`
/// (`build_call_type_args`) and `op.type_params` is keyed the same way (WI-708), and
/// rung (1) matches by identity.
///
/// WI-20261006-XQGEW — THE OPERATION'S OWN ARE THE ONES ITS BRACKET DECLARES
/// (`op_info::bracket_type_params`), and not the ones the member sugar minted for
/// `Spec.Member` in its signature. A member's parameter has no name a caller could write;
/// named after the bare member and listed with the rest, it was a target all the same —
/// AHEAD of the enclosing sort's, which is what "disjoint by construction" above rests on
/// and the sugar was no party to. MEASURED, `Holder` declaring `sort E = ?` and
/// `pick(self: Self, x: X.C) -> X.E`: `Holder.pick[E = String](hold(v: "s"), b(n: 7))`
/// bound `X.E`, and was refused as returning a `String`; `Holder.pick[E = Int64](…)` over
/// the same holder of a `String` loaded, the bracket having been held against `X.E`; and
/// the receiver spelling `Holder[E = …].pick(…)`, which reads the sort's parameters
/// alone, gave the other verdict both times. A positional landed on one as well, in the
/// order the loader minted them — the return type's first — which no reader of the
/// signature can count.
///
/// So a member's parameter is bound by the requirement that names it and by nothing a
/// bracket writes: a key of its name reaches a parameter the operation or its sort
/// declares under that name where there is one, and a positional counts the written
/// parameters only. Its name is no other symbol's equal, so the key could not match it
/// here even listed; it is left out so that the list is what the doc above says it is.
pub(super) fn call_bracket_scopes(
    kb: &mut KnowledgeBase,
    op: &OperationInfoFull,
    fn_sym: Symbol,
) -> Vec<(Symbol, Var)> {
    let mut declared: Vec<(Symbol, Var)> =
        crate::kb::op_info::bracket_type_params(kb, &op.type_params).collect();
    // WI-956: the kind gate is `impl_parent_sort_of_op`'s — under `kind_of` a sort
    // whose Entity role registered first lost its params here, silently.
    let Some(parent) = impl_parent_sort_of_op(kb, fn_sym) else {
        return declared;
    };
    declared.extend(sort_bracket_params(kb, parent));
    declared
}

/// WI-841 (058 §4.2 rule 2) — one requirement slot a call bracket on `fn_sym` may
/// select, carrying everything either consumer needs: which SPEC it demands, whether
/// the author NAMED it, and how its goal is formed at the call's own bindings.
pub(super) struct CalleeSlot {
    /// The slot's spec base.
    pub(super) spec: Symbol,
    /// Named at the declaration? A named slot is reached by its BINDER under rule (1),
    /// so it is not its own rule-(2) candidate — but it is still SUBTRACTED from its
    /// spec's anonymous population, else `requires plus: Monoid[T]` would answer
    /// `[Monoid = …]` too and one slot would take two contradicting bindings.
    pub(super) named: bool,
    /// Which requirement the slot is, as a selection keys it ([`slot_key_at`]). Not
    /// `named` read again: an unnamed `requires Monoid[T = HT]` of an operation whose
    /// sort states `requires m: Monoid[T = HT]` is that requirement, and is kept under
    /// `m`.
    pub(super) key: SelectedSlot,
    /// Where the goal comes from. The two `requires` levels store their spec in
    /// different SHAPES (see [`goal_from_op_requires_entry`]) and the dispatch slot has
    /// no entry at all, so the decoder rides with the slot rather than being re-chosen.
    pub(super) source: CalleeSlotSource,
}

pub(super) enum CalleeSlotSource {
    /// An OP-scoped `requires` clause — a bare application.
    OpRequires(RequiresEntry),
    /// The enclosing sort's `requires` — a `SortView`.
    SortRequires(RequiresEntry),
    /// A body-less spec op's own dispatch target; its goal comes from the subst.
    Dispatch,
    /// A rule's guard (060.1 §2). Its goal is formed where the citation routes the guard's
    /// read, which pins the selection there ([`seed_rule_citation_bracket`]).
    RuleGuard,
}

/// WI-841 — the requirement slots a call bracket on `fn_sym` may select. THREE
/// sources, matching where a requirement a call must answer can be declared:
///
///  * the OPERATION's own `requires` (WI-448) — spec goals only; a VALUE precondition
///    (`requires neq(b, 0)`, WI-539) shares the clause list and is no slot, and its
///    owner is [`is_value_precondition_clause`], CALLED rather than re-derived;
///  * its ENCLOSING SORT's `requires`, which is the channel a Direct call's dictionary
///    is actually built from (`build_concrete_dispatch_dict`) and what §5.3's
///    construction-site selection binds;
///  * for a body-less SPEC op, the spec ITSELF — `Desc.describe[Desc = W](x)` has no
///    `requires` of its own, and the thing selected is the dispatching dictionary,
///    `requirements[0]` (§4.2, "a direct spec-op call is the same case").
///
/// ONE walk, because BOTH consumers need it — rung (2)'s candidate set
/// ([`resolve_call_type_arg_targets`]) and the binding-precise validation
/// ([`selection_goals`]). They were two walks, and had already drifted: only one
/// filtered value preconditions, while a doc comment asserted they could not disagree.
pub(super) fn callee_requirement_slots(kb: &mut KnowledgeBase, fn_sym: Symbol) -> Vec<CalleeSlot> {
    let mut out: Vec<CalleeSlot> = Vec::new();
    let op_entries: Vec<RequiresEntry> = op_requires_entries(kb, fn_sym)
        .into_iter()
        .filter(|e| !is_value_precondition_clause(kb, &e.spec))
        .collect();
    // The operation's own entries follow its sort's in its frame, in this order.
    let frame = CalleeFrame::of_op(kb, fn_sym);
    push_slots(
        kb,
        fn_sym,
        op_entries,
        |kb, j| slot_key_at(kb, &frame, frame.sort_len + j),
        CalleeSlotSource::OpRequires,
        &mut out,
    );
    // Same kind gate as `call_bracket_scopes`: a FREE operation's "parent" is its
    // NAMESPACE. Its requires/named-slot indexes happen to be empty today, so the gate
    // changes nothing — but two functions written against the SAME call disagreeing
    // about what that symbol is, is how a later index turns into a silent wrong list.
    // WI-956: it is now literally the same gate, `impl_parent_sort_of_op`.
    if let Some(parent) = impl_parent_sort_of_op(kb, fn_sym) {
        // The spec-op's own dispatch target. Only for a BODY-LESS spec op: a member
        // with a body is called directly and dispatches nothing.
        let dispatches = lookup_spec_op_dispatch(kb, fn_sym).is_some();
        push_sort_slots(kb, parent, &frame, dispatches, &mut out);
    }
    out
}

/// The slots of [`callee_requirement_slots`] that the callee's sort `parent` declares, in
/// `frame`: its `requires`, and — for a call that `dispatches`, a body-less spec operation's —
/// the spec itself, the requirement its dispatch fills. Its own function because a host asks
/// what a bracket at a spec's dispatch selects with no operation ([`spec_dispatch_bracket`]).
fn push_sort_slots(
    kb: &mut KnowledgeBase,
    parent: Symbol,
    frame: &CalleeFrame,
    dispatches: bool,
    out: &mut Vec<CalleeSlot>,
) {
    // WI-869: the DECLARED `requires` chain, deliberately NOT the dictionary chain
    // (`provider_dict_chain`) the layout readers use. This list is the set of slots
    // a CALL-SITE BRACKET can name (058 §4.5/§4.7), and a provision's `:- goals`
    // condition has no binder syntax and so no name — the tail is a bare list of
    // spec instantiations. Nothing positional rides on this list either: it feeds
    // selection validation, never a dictionary index, so the two chains disagreeing
    // here cannot shift a slot. Pinning a provider for a provision's condition from
    // a call site is a further increment, not a silent omission.
    let sort_entries = direct_requires_chain(kb, parent);
    push_slots(
        kb,
        parent,
        sort_entries,
        |kb, j| slot_key_at(kb, frame, j),
        CalleeSlotSource::SortRequires,
        out,
    );
    if dispatches {
        out.push(CalleeSlot {
            spec: parent,
            named: false,
            key: SelectedSlot::Unnamed,
            source: CalleeSlotSource::Dispatch,
        });
    }
}

/// WI-841 — tag `entries` (all of ONE owner's own chain, in its order) with whether
/// each is NAMED and with the requirement it is (`key_at`, by its position), and append.
///
/// WI-20261013-0K8WD — BY POSITION, through [`named_slot_of_chain`], the reader the
/// dictionary walks ask which requirement an entry is. It was a multiset match by spec,
/// under which the entry of a same-spec pair that got the tag was arbitrary; that was
/// sound while a selection was kept by the spec and only the COUNT was read off the tag.
/// A selection is kept by the requirement now, and [`selection_goals`] reads the key to
/// hold a witness to its own requirement's goal and not to its neighbour's.
fn push_slots(
    kb: &mut KnowledgeBase,
    owner: Symbol,
    entries: Vec<RequiresEntry>,
    key_at: impl Fn(&mut KnowledgeBase, usize) -> SelectedSlot,
    wrap: fn(RequiresEntry) -> CalleeSlotSource,
    out: &mut Vec<CalleeSlot>,
) {
    // A recorded slot whose `spec_base` failed to decode would be unreachable through
    // `named_slot_spec` — so its binder would bind as a plain parameter selecting
    // nothing. The converter already refuses a binder whose type is no spec, so this is
    // an internal inconsistency rather than a user error.
    debug_assert!(
        kb.named_requirement_slots(owner)
            .iter()
            .all(|s| s.spec_base.is_some()),
        "WI-841: a named requirement slot of {} has no decoded spec base",
        kb.qualified_name_of(owner),
    );
    for (j, entry) in entries.into_iter().enumerate() {
        let named = named_slot_of_chain(kb, owner, j).is_some();
        let key = key_at(kb, j);
        out.push(CalleeSlot {
            spec: entry.required_sort,
            named,
            key,
            source: wrap(entry),
        });
    }
}

/// WI-20260911-TX0G6 — validate ONE WRITTEN requirement-slot binding at the site that
/// wrote it: 058 §3.5's call-site checks, with one owner for BOTH of proposal 035's
/// bracket spellings — the callee's (`SortedSet.empty[O = W]()`, [`seed_op_type_args`])
/// and the companion receiver's (`SortedSet[O = W].empty()`, [`seed_receiver_type_args`]).
///
/// ONE OWNER, because the two spellings are one call and were given two verdicts.
/// Only the callee leg ran these checks; the receiver leg left check 1 and the
/// no-sort-head refusal to the σ-read producer (WI-20260911-6B67S) and had no check 3
/// anywhere. MEASURED before this: `SortedSet[T = String, O = ConcOrd].empty()` loaded
/// where `SortedSet.empty[T = String, O = ConcOrd]()` was refused. Both legs now call
/// this, so they agree by construction, not because two mechanisms happen to render
/// the same bytes.
///
/// Returns the witness the binding SELECTS, or `None` when it selects nothing:
///  * A VALUE NAMING ONE OF THE ENCLOSING DECLARATION'S PARAMETERS FORWARDS (`None`).
///    `[O = OE]` written inside a sort declaring `requires OE: WeakOrd[E]` says "whatever
///    my caller's `OE` is", §7.1's form. The binding is also a TYPE ARGUMENT
///    (`binds_a_parameter`), so the σ-read producer reads that same variable back and
///    forwards it ([`is_type_param_value`]). MEASURED before TX0G6: the callee spelling
///    refused it with "R.OE does not provide WeakOrd", while the receiver spelling loaded
///    and ran the caller's `ByLength` order.
///    WHETHER THE FORWARD IS SOUND IS DECIDED WHERE IT IS ANSWERED, not here
///    (WI-20260923-WN9P8). A forward is answered by the frame's dictionary FOR that
///    parameter ([`binder_frame_slot`]): its own named slot, or a requirement that binds a
///    carrier's slot to it. A parameter with neither is refused there, with the message the
///    type channel gives for the same binding. TX0G6 gated this on "is the value a named
///    slot", which was conservative in one direction. It also refused
///    `SortedSet[T = E, O = OE]` inside a sort that `requires PersistentCollection[C =
///    SortedSet[T = E, O = OE], …]`, a sound forward the bare spelling ran. An ANONYMOUS
///    slot (rung 2) binds no parameter, so nothing downstream reads its value. Forwarding
///    there would DROP the written text and let the ordinary route answer, so it keeps
///    check 1's refusal.
///  * A value with NO SORT HEAD (a literal, an arrow, a tuple) names no provider, so it
///    is refused (`SelectionValueNotASort`) rather than dropped into the type-parameter
///    half with the slot called bound.
///  * A WITNESS gets [`validate_instance_selection`].
///
/// NOT THE TYPE CHANNEL. A slot bound in a parameter's, a result's or a `let`'s TYPE
/// reaches [`selections_from_slot_bindings`] with no spelling here, and runs check 1.
fn validate_written_selection(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    fn_sym: Symbol,
    spec_sort: Symbol,
    value: &Value,
    binds_a_parameter: bool,
    span: Option<Span>,
) -> Result<Option<SelectedProvider>, TypeError> {
    if binds_a_parameter && view_is_abstract_type_param(kb, value) {
        return Ok(None);
    }
    // WI-20261013-50ZMN — an UNNAMED requirement answered by a requirement the
    // enclosing declaration names: `[Mon = Plus]` under `requires Plus: Mon[T]`. There
    // is no parameter for the name to ride in, so it is a selection. A sort's NAMED slot
    // forwarded the same way, `Ranked[T = A, O = up]` under `requires up: WeakOrd[T = A]`,
    // is the caller's dictionary too (060.1 §8.2).
    if let Some(binder) = enclosing_requirement_named(kb, env, value, spec_sort) {
        return Ok(Some(SelectedProvider::Enclosing(binder)));
    }
    let witness = selection_witness_sym(kb, value).ok_or(TypeError::SelectionValueNotASort {
        span,
        op: fn_sym,
        spec: spec_sort,
    })?;
    validate_instance_selection(kb, fn_sym, spec_sort, witness, span)?;
    Ok(Some(SelectedProvider::Witness(witness)))
}

/// WI-20261013-50ZMN — the requirement of the ENCLOSING declaration that the written
/// type `value` names, where it names one on `spec_sort`: the name of a `requires Plus:
/// Mon[T]` of the operation being typed or of its sort, as [`RequiresEntry::binder`]
/// holds it.
///
/// A named requirement is a type parameter of its declarer (058 §3.4), so the name is
/// read as a type, and the requirement is found by the parameter's DECLARATION, as a
/// forward of a named slot is ([`own_named_frame_slot`]) — the frame's entries on one
/// sort at one type are what the name tells apart.
///
/// ON `spec_sort` OR ON A SORT WHOSE DICTIONARY HOLDS ONE: `requires O: Ord[T]` names a
/// requirement a call of `WeakOrd`'s `compare` is read through, `Ord` providing
/// `WeakOrd` — the chain the walks by the goal descend
/// ([`find_requires_location`]'s projection path), read here off the named entry.
///
/// `None` for a parameter that names no requirement, one of another declaration, and
/// one whose requirement reaches no dictionary of `spec_sort`: the value then names no
/// provider of it, and is refused as any other that does not.
fn enclosing_requirement_named(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    value: &Value,
    spec_sort: Symbol,
) -> Option<Symbol> {
    // A sort's parameter is written as its name ([`view_is_abstract_type_param`]'s two
    // spellings); an operation's own as its variable, which the body knows by its rigid.
    let param = match type_head(kb, value) {
        TypeHead::SortRef(sym) | TypeHead::TypeVar(sym) if is_sort_param_symbol(kb, sym) => sym,
        TypeHead::FlexVar(vid) => kb.type_param_of_canonical_var(vid)?,
        TypeHead::Skolem(vid) => {
            let (canonical, _) = env.param_rigids().iter().find(|(_, rigid)| {
                matches!(kb.get_term(*rigid), Term::Var(Var::Rigid(r)) if *r == vid)
            })?;
            kb.type_param_of_canonical_var(*canonical)?
        }
        _ => return None,
    };
    let owner = kb.symbols.declaring_scope(param)?.owner();
    let encloses = [env.enclosing_op(), env.enclosing_sort()]
        .into_iter()
        .flatten()
        .any(|decl| decl == owner || same_sort_canonical(kb, decl, owner));
    if !encloses {
        return None;
    }
    let short = kb.local_name_of(param);
    let slot = kb
        .named_requirement_slots(owner)
        .iter()
        .find(|slot| kb.local_name_of(slot.binder) == short)
        .copied()?;
    let base = slot.spec_base?;
    let reaches = same_sort_canonical(kb, base, spec_sort)
        || requires_chain(kb, base)
            .iter()
            .any(|held| same_sort_canonical(kb, held.required_sort, spec_sort));
    reaches.then_some(slot.binder)
}

/// WI-20261013-50ZMN — where the frame `chain` holds the requirement its declaration
/// names `binder`: the entry that carries the name. One entry at most — a name is one
/// type parameter, and the operation's own and its sort's are disjoint by name.
pub(super) fn enclosing_requirement_index(chain: &DictChain, binder: Symbol) -> Option<usize> {
    chain
        .entries()
        .iter()
        .position(|entry| entry.binder == Some(binder))
}

/// WI-841 (058 §4.4) — validate one explicit selection at the site that wrote it.
///
/// Check 1 is BASE-level here: does `witness` provide `spec` at all. The
/// BINDING-precise half — "whose spec view unifies with the goal" — is [`resolve`]'s
/// step 0, which filters the goal's own candidate set to the pinned impl and so
/// answers it exactly, at the one place the goal exists. The split is deliberate:
/// this rung owns the message for the two typos worth naming both halves for (a
/// non-provider, and a provider of a DIFFERENT spec); step 0 owns the case where the
/// witness provides the spec but not at these bindings, where the goal must be
/// rendered to say anything useful.
///
/// Check 2 ("the slot exists on the callee") is [`resolve_call_type_arg_targets`] —
/// a key that names no slot never becomes a selection.
///
/// CHECK 3 IS GONE (proposal 074 stage 9, WI-20261113-0FTHQ, decided with the user
/// 2026-11-24): a bracket may name any provider of the spec, with constructors or not.
/// WI-20260911-TX0G6 refused a witness with constructors, its values said to direct the
/// dispatch already; WI-20261122-CXR5B admitted one where no value at the call decides. Once
/// a call uses the dictionary its operation is handed before the value's own provision
/// (kernel-language §8.2), the value directs nothing a handed dictionary does not outrank, and
/// a bracket naming the value's own provider is how a call says it means that one:
/// `Tag.tag[Tag = Leaf](leaf(k: 0))` inside an operation handed `Alt`'s dictionary answers
/// `Leaf`'s 1. Where nothing is handed, it names what the bare call would choose.
pub(super) fn validate_instance_selection(
    kb: &mut KnowledgeBase,
    fn_sym: Symbol,
    spec_sort: Symbol,
    witness: Symbol,
    span: Option<Span>,
) -> Result<(), TypeError> {
    check_witness_provides_spec(kb, fn_sym, spec_sort, witness, span)
}

/// §4.4 CHECK 1 ALONE — does `witness` provide `spec_sort` anywhere at all.
///
/// Its own function because WI-870 gave it a second caller, a slot of a witness
/// ([`witness_value_slot_selections`]). Sharing it means a change to check 1's criterion
/// cannot reach one caller and miss the other, which is how the two would drift about what
/// "provides" means.
fn check_witness_provides_spec(
    kb: &KnowledgeBase,
    fn_sym: Symbol,
    spec_sort: Symbol,
    witness: Symbol,
    span: Option<Span>,
) -> Result<(), TypeError> {
    if impl_sorts_providing_spec(kb, spec_sort)
        .iter()
        .any(|s| same_sort_canonical(kb, *s, witness))
    {
        return Ok(());
    }
    Err(TypeError::WitnessDoesNotProvide {
        span,
        op: fn_sym,
        witness,
        spec: spec_sort,
        at_bindings: false,
    })
}

/// WI-839: the call-site bracket bindings this application or construction wrote
/// (`f[T = Int64](x)`, `Box.mk[V = Int64](5)`), or `None` when it wrote none (and for
/// any other occurrence, which carries no such channel).
pub(super) fn call_type_args_of(
    occ: &Rc<NodeOccurrence>,
) -> Option<&[(Option<Symbol>, crate::eval::value::Value)]> {
    match &occ.kind {
        NodeKind::Expr {
            expr: Expr::Apply { type_args, .. } | Expr::Constructor { type_args, .. },
            ..
        } if !type_args.is_empty() => Some(type_args),
        _ => None,
    }
}

/// WI-20260829-W6JH0 — the form-(3) COMPANION RECEIVER's type on this call, if it wrote
/// one (`Map[K = String, V = Int64].empty()`). The twin of [`call_type_args_of`] on the
/// channel beside it. A construction's receiver (`Box[V = Int64].mk(5)`) is read here too.
pub(super) fn call_recv_type_of(occ: &Rc<NodeOccurrence>) -> Option<&crate::eval::value::Value> {
    match &occ.kind {
        NodeKind::Expr {
            expr: Expr::Apply { recv_type, .. } | Expr::Constructor { recv_type, .. },
            ..
        } => recv_type.as_ref(),
        _ => None,
    }
}

/// WI-841 (058 §4.2) — what ONE call-site bracket binding names.
#[derive(Clone, Copy, Debug)]
enum CallTypeArgTarget {
    /// Rule (1) landed on an ordinary declared type parameter — the operation's or
    /// its enclosing sort's. Today's meaning, unchanged.
    Param(Var),
    /// Rule (1) landed on a parameter that is a NAMED REQUIREMENT SLOT's binder. Its
    /// value is a WITNESS, so the binding does both jobs: it pins the parameter (the
    /// witness becomes part of the type — §4.7's `SortedSet[T = String, O = ByLength]`)
    /// and it selects the provider for that slot. Carries the selection's key
    /// ([`named_slot_key`]) beside the spec.
    NamedSlot(Var, SelectedSlot, Symbol),
    /// Rule (2) — a spec SHORT NAME, unambiguous among the callee's anonymous slots.
    /// A gated shorthand for the same selection; there is no parameter to pin. Carries
    /// the selection's key ([`CalleeSlot::key`]) beside the spec.
    AnonSlot(SelectedSlot, Symbol),
    /// WI-20261013-50ZMN — the short name of the callee's OWN spec, on a member that
    /// has a body there (a spec's default). The call may say which REQUIREMENT of the
    /// enclosing declaration it is read through ([`SelectedProvider::Enclosing`]):
    /// `Mon.twice[Mon = Plus](a)`, which is what `Plus.twice(a)` writes; and, since
    /// WI-20261003-FFY4R, which WITNESS's instance it runs: `Mon.twice[Mon = Sum](a)` runs
    /// `Sum`'s member for `twice`, or the body at `Sum`'s instance, whose own calls read it.
    /// A witness was refused here as a key that names nothing until a default body took
    /// its call's instance (proposal 073 §3). Carries the spec.
    OwnBodyDispatch(Symbol),
}

impl CallTypeArgTarget {
    /// The type-parameter variable to unify the written value into, if any.
    pub(super) fn param(self) -> Option<Var> {
        match self {
            CallTypeArgTarget::Param(v) | CallTypeArgTarget::NamedSlot(v, _, _) => Some(v),
            CallTypeArgTarget::AnonSlot(..) | CallTypeArgTarget::OwnBodyDispatch(_) => None,
        }
    }

    /// The requirement slot this binding selects a provider for, if any: the SPEC it
    /// requires, and which of the callee's requirements on that spec it is.
    fn slot(self) -> Option<(Symbol, SelectedSlot)> {
        match self {
            CallTypeArgTarget::NamedSlot(_, key, s) => Some((s, key)),
            CallTypeArgTarget::AnonSlot(key, s) => Some((s, key)),
            CallTypeArgTarget::OwnBodyDispatch(s) => Some((s, SelectedSlot::Unnamed)),
            CallTypeArgTarget::Param(_) => None,
        }
    }
}

/// WI-839/WI-841: match each call-site bracket binding to what it names — returning
/// one target per binding, PARALLEL TO `type_args`. Every binding lands on a target of
/// its OWN or the call is refused; nothing is skipped, which is why the result can be
/// zipped positionally, and NO SLOT IS BOUND TWICE.
///
/// Named keys resolve in the §4.2 order:
///   1. a declared TYPE PARAMETER — matched by SYMBOL IDENTITY (`n == name_sym`),
///      because both sides are the bare spelling: a key lowers to a bare interned
///      `Symbol` ("the param label … NOT a caller-scope value", `build_call_type_args`)
///      and `op.type_params` holds `kb.intern("T")` (WI-708). `declared` spans the
///      operation's scope and its enclosing sort's ([`call_bracket_scopes`]).
///   2. a requirement's SPEC SHORT NAME among the callee's remaining ANONYMOUS slots.
///      This one cannot match by identity — its candidates are the slots' CANONICAL,
///      qualified spec symbols — so it is a NAME LOOKUP, `same_label`'s sanctioned
///      family 2, and **the "unambiguous" clause IS the gate that makes it sound**:
///      without it this is the short-name identity comparison WI-672 deleted.
///
/// A QUALIFIED key never reaches rung 2 and is not resolved: it is refused with the
/// rung-1 diagnostic, exactly as it is today (measured — `idy[Id.T = Int64]` is
/// `unknown type-param 'Id.T'`). Three reasons, in §4.2's order of force: rule (1)'s
/// key is unresolvable IN PRINCIPLE (`T` is a binder of the callee, visible in no
/// scope), so a ladder mixing them would rank a label against a reference and
/// resolve-then-fall-back is a fallback; a resolved key would make selection depend on
/// the CALLER's imports, while the supply path takes no scope at all; and it buys no
/// expressiveness, since every selection a short name cannot express is written with
/// the §4.7 named slot, which puts it under rule (1). Gating rung 2 on a bare key also
/// keeps `same_label`'s own `debug_assert` — which fires on a partially-qualified pair
/// — out of reach.
///
/// Every one of the four refusals is a binding the author WROTE that would otherwise
/// have meant nothing:
///   * a named key matching no parameter and no slot — `NoSuchTypeParam`;
///   * a key matching two or more slots — `AmbiguousRequirementKey` (rung 2's gate);
///   * the same key twice — `DuplicateCallTypeArg`. Both copies resolve to one var, so
///     the second unification contradicts the first and `unify_types`' verdict is
///     discarded at the caller. The guard WI-805 / WI-808 / WI-809 already put on tuple
///     labels, entity fields and named ARGUMENT lists; this list had none;
///   * a positional with no slot LEFT — `ExcessCallTypeArgs`. "Left", not "declared":
///     `idy[T = Int64, String]` over-applies a one-param callee, and measuring the
///     positionals against `declared.len()` called that within budget while the
///     positional silently re-targeted the slot the named key had taken.
///
/// POSITIONAL bindings stay rung (1) only. A requirement slot has no position a caller
/// could count to — the two lists it might index (`op_requires_entries` and the
/// enclosing sort's) are separate, and the sort-level one is the FACT order at every
/// typer-side reader — so a positional selection would be a coordinate nobody can
/// read off the source. Selection is written by NAME or not at all.
/// The target a bracket entry has when it lands on the declared parameter `param` — by
/// its name or by position.
///
/// A parameter that IS a named slot's binder selects as well as pins. Read off the slot
/// record by BINDER, so the two facts about the name — that it is a parameter and which
/// requirement it names — come from the two places that own them. A positional that
/// reaches such a parameter writes a witness as the key does, and is held to the same
/// checks: `SortedSet.tip[String, W]()` is `SortedSet.tip[T = String, O = W]()`.
fn declared_param_target(
    kb: &mut KnowledgeBase,
    fn_sym: Symbol,
    (name, var): (Symbol, Var),
    span: Option<Span>,
) -> Result<CallTypeArgTarget, TypeError> {
    Ok(match named_slot_spec(kb, fn_sym, name) {
        Some(spec) => {
            let key = named_slot_key(kb, fn_sym, name, span)?;
            CallTypeArgTarget::NamedSlot(var, key, spec)
        }
        None => CallTypeArgTarget::Param(var),
    })
}

fn resolve_call_type_arg_targets(
    kb: &mut KnowledgeBase,
    type_args: &[(Option<Symbol>, crate::eval::value::Value)],
    declared: &[(Symbol, Var)],
    slots: &[CalleeSlot],
    fn_sym: Symbol,
    span: Option<Span>,
) -> Result<Vec<CallTypeArgTarget>, TypeError> {
    // Which declared slots a NAMED key claims. Collected up front because a positional
    // must skip them wherever it sits in the list — the surface convention is
    // positional-first, but nothing in the grammar enforces it.
    let mut taken = vec![false; declared.len()];
    let mut named_targets: Vec<(Symbol, CallTypeArgTarget)> = Vec::new();
    for (name_opt, _) in type_args.iter() {
        let Some(name_sym) = name_opt else { continue };
        if let Some(idx) = declared.iter().position(|(n, _)| n == name_sym) {
            if std::mem::replace(&mut taken[idx], true) {
                return Err(TypeError::DuplicateCallTypeArg {
                    span,
                    op: fn_sym,
                    name: *name_sym,
                });
            }
            let target = declared_param_target(kb, fn_sym, declared[idx], span)?;
            named_targets.push((*name_sym, target));
            continue;
        }
        // Rung 2. A QUALIFIED key is not a slot name — it is refused below with the
        // rung-1 message, which is what it already gets today.
        let written = kb.local_name_of(*name_sym);
        let matched: Vec<(SelectedSlot, Symbol)> = if written.contains('.') {
            Vec::new()
        } else {
            slots
                .iter()
                .filter(|s| !s.named && same_label(kb, *name_sym, s.spec))
                .map(|s| (s.key, s.spec))
                .collect()
        };
        match matched.len() {
            0 => {
                // The callee's own spec, on a member with a body: no slot of it, and a
                // target all the same, for a requirement's name or a witness
                // ([`CallTypeArgTarget::OwnBodyDispatch`]).
                let own_spec = (!written.contains('.'))
                    .then(|| defaulted_spec_op_parent(kb, fn_sym))
                    .flatten()
                    .filter(|spec| same_label(kb, *name_sym, *spec));
                let Some(spec) = own_spec else {
                    return Err(TypeError::NoSuchTypeParam {
                        span,
                        op: fn_sym,
                        name: *name_sym,
                    });
                };
                if named_targets.iter().any(|(n, _)| n == name_sym) {
                    return Err(TypeError::DuplicateCallTypeArg {
                        span,
                        op: fn_sym,
                        name: *name_sym,
                    });
                }
                named_targets.push((*name_sym, CallTypeArgTarget::OwnBodyDispatch(spec)));
            }
            1 => {
                if named_targets.iter().any(|(n, _)| n == name_sym) {
                    return Err(TypeError::DuplicateCallTypeArg {
                        span,
                        op: fn_sym,
                        name: *name_sym,
                    });
                }
                let (key, spec) = matched[0];
                named_targets.push((*name_sym, CallTypeArgTarget::AnonSlot(key, spec)));
            }
            _ => {
                return Err(TypeError::AmbiguousRequirementKey {
                    span,
                    op: fn_sym,
                    name: *name_sym,
                    slots: matched
                        .iter()
                        .map(|(_, s)| kb.qualified_name_of(*s).to_string())
                        .collect(),
                })
            }
        }
    }
    let free = taken.iter().filter(|t| !**t).count();

    let mut targets = Vec::with_capacity(type_args.len());
    let mut next_free = 0;
    for (name_opt, _) in type_args.iter() {
        let target = match name_opt {
            // Re-found rather than carried over as an index: the pass above records
            // slot OCCUPANCY, and threading indices out of it would be a second list to
            // keep aligned with this one for no gain — a bracket is a handful of keys.
            Some(name_sym) => named_targets
                .iter()
                .find(|(n, _)| n == name_sym)
                .map(|(_, t)| *t)
                .expect("named key resolved in the pass above"),
            None => {
                while next_free < declared.len() && taken[next_free] {
                    next_free += 1;
                }
                match declared.get(next_free) {
                    Some(param) => {
                        taken[next_free] = true;
                        declared_param_target(kb, fn_sym, *param, span)?
                    }
                    None => {
                        return Err(TypeError::ExcessCallTypeArgs {
                            span,
                            op: fn_sym,
                            given: type_args.iter().filter(|(n, _)| n.is_none()).count(),
                            free,
                        })
                    }
                }
            }
        };
        targets.push(target);
    }
    Ok(targets)
}

/// WI-841 (058 §4.4 check 1) — the BINDING-PRECISE half of witness validation, run at
/// the call site once `subst` is complete: for each goal this call's selections will
/// be applied to, the pinned witness must be among the goal's own candidates.
///
/// AT THE SITE, not at each consumer, and that is the point. A requirement slot is
/// served by one of three routes — the parent sort's dictionary build, the spec-op
/// dispatch, or (for an OP-SCOPED `requires`) the operation's own slot
/// ([`op_scoped_defer_location`]); from a host entry or a rule body, value-direction at
/// eval, which does not read the call's selections (proposal 073 §6.1). Measured: without this
/// check, a witness that provides the spec at OTHER bindings was refused by the
/// spec-op route, loaded clean and died `Internal` on the dictionary route, and was
/// silently IGNORED on the value-directed one. One site, one verdict.
///
/// Refuses only when the goal HAS candidates and none is the pinned witness. A goal
/// with no candidates at all is under-determined here (an abstract element inside a
/// generic body) and says nothing about the pin — its own route reports it. That
/// asymmetry is what keeps this from false-refusing a correct polymorphic call.
///
/// TWO LIMITS, stated here rather than left to a test comment:
///
///  * this is the COARSE σ mode (`collect_provides_candidates(.., None)`), while
///    `resolve`'s step 0 filters under the call's own σ. Coarse admits a superset, so
///    this rung can only ever under-refuse — never refuse a call step 0 would accept —
///    which is the safe direction for a check whose job is to catch what the other
///    routes cannot report at all.
///  * on the VALUE-DIRECTED route — a host's or a rule body's call, no typed caller's —
///    a selection is **not honoured at all**: `selections`
///    never reach eval, so `requirements_for_value_directed_impl` resolves with an
///    empty scope and no pin. This was first written here as "unobservable before 058
///    phase 3b, since with one provider the searched answer IS the pinned one" — which
///    was FALSE and never measured. Driven: with `AddM` and `AnyM` both answering,
///    `probe[Monoid = AddM](2, 3)` computed **99**, `AnyM`'s answer, in a program that
///    loaded. So it is refused above whenever two or more providers answer, and
///    accepted only where the pin provably cannot differ. WI-822 LEG 1 gave the
///    op-scoped chain a dictionary channel and this stayed: the channel exists and its
///    call-site supply honours the pin (see [`op_scoped_defer_location`]).
pub(super) fn check_selection_bindings(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    fn_sym: Symbol,
    selections: &[InstanceSelection],
    span: Option<Span>,
) -> Result<(), TypeError> {
    if selections.is_empty() {
        return Ok(());
    }
    let slots = callee_requirement_slots(kb, fn_sym);
    check_selections_at_slots(kb, subst, fn_sym, &slots, selections, span)
}

/// [`check_selection_bindings`] at the requirement slots `slots` of the call's callee. Its own
/// function because a host asks it with no call ([`dictionary_at_selection`],
/// WI-20261127-3R78F), at the slots a bracket at a spec's dispatch has
/// ([`spec_dispatch_bracket`]).
pub(super) fn check_selections_at_slots(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    fn_sym: Symbol,
    slots: &[CalleeSlot],
    selections: &[InstanceSelection],
    span: Option<Span>,
) -> Result<(), TypeError> {
    for sel in selections {
        // A requirement of the enclosing declaration is held to the goal where it is
        // handed on ([`enclosing_requirement_index`]): no provision is searched for it.
        let Some(witness) = sel.witness() else {
            continue;
        };
        for goal in selection_goals(kb, subst, slots, sel) {
            let candidates = collect_provides_candidates(kb, &goal, None);
            if candidates.is_empty() {
                continue;
            }
            if !candidates
                .iter()
                .any(|c| same_sort_canonical(kb, c.impl_sort, witness))
            {
                return Err(TypeError::WitnessDoesNotProvide {
                    span,
                    op: fn_sym,
                    witness,
                    spec: sel.spec_sort,
                    // EVERY producer establishes this now, which is what makes the
                    // literal honest. It used to read "reached only past
                    // `validate_instance_selection`" and name that one caller — true of
                    // the BRACKET producer and FALSE of the σ-READ one
                    // ([`selections_from_slot_bindings`]), which ran check 1 on a
                    // witness's NESTED slots and on none of its top-level ones.
                    // WI-20260911-6B67S: a witness providing NOTHING was therefore told
                    // it "provides WeakOrd, but not at the bindings this call needs",
                    // through the RECEIVER bracket and — with no bracket written anywhere
                    // — through an ARGUMENT whose type carries the slot.
                    //
                    // FIXED AT THE PRODUCER, not here. Making this rung ASK was tried and
                    // is the worse shape: it leaves the invariant false and buys one
                    // consumer a true message, while `selections_from_slot_bindings`'
                    // OTHER caller (the eta path, which runs no `check_selection_bindings`
                    // at all) keeps an unchecked selection. The producer now runs check 1
                    // itself, so every selection reaching this loop has passed it and
                    // `true` is the only thing this branch can mean.
                    at_bindings: true,
                });
            }
        }
    }
    Ok(())
}

/// WI-841 — the goals the selection `sel` at a call will be applied to, at the call's own
/// bindings: the goal of the requirement it is for among the callee's `slots`
/// (WI-20261013-0K8WD — a witness selected for `OK: WeakOrd[T = K]` is not held to
/// `OV: WeakOrd[T = V]`'s).
///
/// Reads the slots [`callee_requirement_slots`] gives — the SAME enumeration rung (2)'s
/// candidate set reads — rather than re-walking the three sources. It was a second walk, and the two
/// had already drifted (only one filtered value preconditions) while a doc comment
/// asserted they could not disagree. One walk is the enforcement; a comment was not.
fn selection_goals(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    slots: &[CalleeSlot],
    sel: &InstanceSelection,
) -> Vec<SortGoal> {
    let spec_sort = sel.spec_sort;
    let slots: Vec<&CalleeSlot> = slots
        .iter()
        .filter(|s| s.key == sel.slot && same_sort_canonical(kb, s.spec, spec_sort))
        .collect();
    let mut goals: Vec<SortGoal> = Vec::new();
    for slot in slots {
        // WI-1091 — EVERY SLOT'S ROUTE CAN NOW THREAD A SELECTION, so this walk no
        // longer answers a second question alongside the goal.
        //
        // It used to carry a `threaded` flag, false for `CalleeSlotSource::OpRequires`,
        // and `check_selection_bindings` turned that into `TypeError::
        // UnthreadableSelection` wherever two providers answered. The claim behind it was
        // measured and was true: an op-scoped requirement was served by value-directed
        // dispatch, which never sees `selections`, so `probe[Monoid = AddM](2, 3)`
        // computed 99 — the provider the author did not name — and refusing beat
        // computing that. WI-1091 changed the placement rather than the claim: a body
        // call licensed by its enclosing operation's own `requires` now READS that slot,
        // and the call-site supply has honoured the bracket since WI-822 LEG 1
        // ([`build_op_scoped_dicts`] threads `selected` into [`build_dep_projection`]).
        // The refusal and its `TypeError` variant went with the flag rather than being
        // left as a condition that can no longer hold — `wi841_call_site_selection_test::
        // an_op_scoped_selection_decides_and_the_value_shows_it` drives the 5/5/99 that
        // replaced it.
        let goal = match &slot.source {
            // Formed as `dispatch_spec_op_cached` forms it. No carrier: the
            // receiver-carrier classification runs further down, and this check only
            // asks whether the witness is AMONG the candidates — a carrier can only
            // narrow that set, never admit a witness it excludes.
            CalleeSlotSource::Dispatch => Some(sort_goal_from_subst(kb, subst, spec_sort, None)),
            // The two levels are decoded by DIFFERENT readers because they are stored
            // in different SHAPES — see [`goal_from_op_requires_entry`].
            CalleeSlotSource::SortRequires(entry) => {
                let concrete = substituted_entry(kb, entry, subst);
                goal_from_requires_entry(kb, &concrete)
            }
            CalleeSlotSource::OpRequires(entry) => {
                let concrete = substituted_entry(kb, entry, subst);
                goal_from_op_requires_entry(kb, &concrete)
            }
            CalleeSlotSource::RuleGuard => {
                unreachable!("a rule's guard is no slot of an operation's call")
            }
        };
        goals.extend(goal);
    }
    goals
}

/// WI-841 — a `requires` entry with the call-site bindings substituted in, so its
/// goal is the one THIS call must answer.
fn substituted_entry(
    kb: &mut KnowledgeBase,
    entry: &RequiresEntry,
    subst: &Substitution,
) -> RequiresEntry {
    RequiresEntry {
        required_sort: entry.required_sort,
        spec: substitute_spec_via_subst(kb, &entry.spec, subst),
        supply: entry.supply,
        binder: entry.binder,
    }
}

/// WI-841 — the goal an OP-SCOPED `requires Monoid[T = HT]` clause states.
///
/// Deliberately NOT [`goal_from_requires_entry`], and the difference is not
/// cosmetic: that one decodes a `SortView`, which is the shape a SORT-level
/// requirement's `spec` FIELD carries, and for the BARE APPLICATION an op-scoped
/// clause is (`push_op_requires_clause_term` reads the clause's own head functor AS
/// the spec base — which a `SortView`'s head never is) it falls into the
/// "nullary sort" arm and returns NO bindings at all. A goal with no bindings is
/// matched by EVERY provider, so routing an op-scoped clause through it would make
/// the selection check pass vacuously — worse than not running it, because it reads
/// as covered. Measured: a witness providing the spec at other bindings was accepted
/// at an op-scoped call and silently ignored.
///
/// The binding FILTER is the same one — `is_type_param_binding` — so the two readers
/// agree on which named arguments are type parameters and which are op bindings.
///
/// **POSITIONALS COUNT, and reading only named args made this vacuous for the
/// stdlib's own spelling.** `requires Eq[T]` (`prelude/list.anthill:58`) and
/// `requires Ring[F]` (`algebra.anthill`) bind POSITIONALLY; measured, the named
/// spelling `requires Monoid[T = HT]` refused a wrong-bindings pin while the
/// positional twin `requires Monoid[HT]` loaded clean — the exact failure mode this
/// reader exists to close, on the more common spelling. Positionals fill the params
/// no named binding took, in declaration order, which is the idiom
/// `check_provider_operations` and `requirement_ranges_over_owner_tparams` already
/// use for the same bare-application shape.
///
/// THE FORK IS DOCUMENTED HERE, NOT OWNED. `RequiresEntry.spec` has two shapes and
/// FOUR readers that disagree about the bare one: `unwrap_spec_view` drops its
/// bindings, `entry_type_param_bindings` rejects it structurally, and
/// `requirement_ranges_over_owner_tparams` reads it fully. The deeper fixes are to
/// normalize at the producer (`push_op_requires_clause_term` emitting the `SortView`
/// shape the sort path emits) or to make `unwrap_spec_view`'s bare arm return its
/// named args — the latter is one line and would incidentally fix `entries_cover`,
/// where an op-scoped `requires Monoid[T = HT]` currently decodes to empty bindings
/// and so vacuously covers ANY `Monoid[…]` dep. Both are wider than this ticket and
/// carry real regression surface across the requires-forwarding predicates.
pub(super) fn goal_from_op_requires_entry(
    kb: &mut KnowledgeBase,
    entry: &RequiresEntry,
) -> Option<SortGoal> {
    let (mut bindings, positional) = op_requires_application_bindings(kb, entry)?;
    for (name, val) in positional {
        // The BARE short name: `goal_binding_value` matches a goal key against a
        // candidate's by RESOLVED SHORT NAME (with a symbol-identity fast path),
        // so the two need only render alike.
        let key = kb.intern(&name);
        bindings.push((key, val));
    }
    // WI-20261020-DNX0E — what the clause leaves unwritten is open, as a sort's is.
    let left_open = unwritten_requires_slots(kb, entry.required_sort, &bindings);
    Some(SortGoal {
        spec_sort: entry.required_sort,
        bindings,
        carrier: None,
        left_open,
    })
}

/// WI-841 — the SPEC of the requirement slot named `binder` on `fn_sym` or on its
/// enclosing sort, or `None` when `binder` is an ordinary type parameter. Both scopes,
/// for the same reason rule (1) spans both: a sort's named slot is bindable at a call
/// on its member (§5.3's construction site) as well as in a type application.
fn named_slot_spec(kb: &KnowledgeBase, fn_sym: Symbol, binder: Symbol) -> Option<Symbol> {
    // WI-870 gave "the slot named `binder` on `owner`" its own reader; this is that
    // reader over the callee's two scopes, so the two cannot disagree about which
    // declaration a binder names.
    let find = |owner: Symbol| named_requirement_slot_of(kb, owner, binder)?.spec_base;
    find(fn_sym).or_else(|| impl_parent_of_op(kb, fn_sym).and_then(find))
}

/// WI-20261013-0K8WD — the key a selection for the callee's slot named `binder` is kept
/// under, over [`named_slot_spec`]'s two scopes: the key of the frame entry the name is
/// recorded at ([`slot_key_at`]). `binder` is one that function answered for.
///
/// A slot whose entry cannot be located is an ERROR, as it is for the readers that index
/// a slot ([`dict_chain_index_of_named_slot`]): kept under its own name it would be a
/// selection no walk of the frame asks for, and the requirement would be answered by the
/// search with nothing said.
fn named_slot_key(
    kb: &mut KnowledgeBase,
    fn_sym: Symbol,
    binder: Symbol,
    span: Option<Span>,
) -> Result<SelectedSlot, TypeError> {
    let unlocatable = |owner: Symbol| TypeError::SlotSelectionUnindexable {
        span,
        op: fn_sym,
        owner,
        binder,
    };
    if let Some(slot) = named_requirement_slot_of(kb, fn_sym, binder) {
        let frame = CalleeFrame::of_op(kb, fn_sym);
        let j = op_named_slot_chain_index(kb, fn_sym, &slot).ok_or_else(|| unlocatable(fn_sym))?;
        return Ok(slot_key_at(kb, &frame, frame.sort_len + j));
    }
    let parent = impl_parent_of_op(kb, fn_sym).ok_or_else(|| unlocatable(fn_sym))?;
    let slot = named_requirement_slot_of(kb, parent, binder).ok_or_else(|| unlocatable(parent))?;
    let j = dict_chain_index_of_named_slot(kb, parent, &slot, fn_sym, span)?;
    let provision = op_owner_provision(kb, fn_sym);
    let frame = CalleeFrame::of_sort(kb, parent, provision);
    Ok(slot_key_at(kb, &frame, j))
}

/// WI-20261013-0K8WD — the entries a callee's frame holds, and whose they are: the first
/// `sort_len` its sort's dictionary chain, the rest the operation's own. What
/// [`slot_key_at`] keys a position of.
///
/// A walk that fills a callee's sort half has the sort and no operation
/// ([`Self::of_sort`]); it sees the prefix of the frame an operation of that sort has
/// ([`Self::of_op`]), so a position of the sort half is keyed alike from either.
struct CalleeFrame {
    entries: Rc<Vec<RequiresEntry>>,
    sort: Option<Symbol>,
    sort_len: usize,
    op: Option<Symbol>,
}

impl CalleeFrame {
    /// `op`'s frame chain ([`op_dict_entries`]).
    fn of_op(kb: &mut KnowledgeBase, op: Symbol) -> Self {
        let chain = op_dict_entries(kb, op);
        CalleeFrame {
            entries: chain.entries_rc(),
            sort: chain.owner(),
            sort_len: chain.sort_len(),
            op: Some(op),
        }
    }

    /// `sort`'s dictionary chain under `provision` ([`provider_dict_entries`]).
    fn of_sort(kb: &mut KnowledgeBase, sort: Symbol, provision: Option<Symbol>) -> Self {
        let entries = provider_dict_entries(kb, sort, provision).entries_rc();
        CalleeFrame {
            sort_len: entries.len(),
            entries,
            sort: Some(sort),
            op: None,
        }
    }

    /// Neither the sort nor the operation names a requirement, so no entry has a name.
    fn names_no_slot(&self, kb: &KnowledgeBase) -> bool {
        [self.sort, self.op]
            .into_iter()
            .flatten()
            .all(|owner| kb.named_requirement_slots(owner).is_empty())
    }
}

/// WI-20261013-0K8WD — do two entries of one frame state ONE requirement: the same sort,
/// and no parameter that both write differently?
///
/// A REQUIREMENT IS READ BY ITS GOAL. A body asks for `Monoid[T = HT]`, and every entry
/// of its frame that covers the goal is the same requirement to it. So the test is that
/// no goal tells the two apart, which is weaker than their being written alike: a sort's
/// entry carries a default for each parameter its `requires` left unbound
/// (`resolve_requires_bindings`) and an operation's own does not, and a parameter one of
/// them leaves open is no difference between them. `WeakOrd[T = K]` and `WeakOrd[T = V]`
/// both write `T`, differently, and are two.
///
/// As GOALS and not as entries: a sort's entry and an operation's own are stored in two
/// shapes, and a sort's carries the operation bindings its `requires` completed.
fn state_one_requirement(kb: &KnowledgeBase, a: &RequiresEntry, b: &RequiresEntry) -> bool {
    !requirements_are_named_apart(a, b) && state_one_goal(kb, a, b)
}

/// WI-20261013-50ZMN — two entries of one frame that are TWO requirements and that no
/// goal tells apart: each has a name of its own, and they require one sort at bindings
/// nothing both write differently. `requires Plus: Mon[T]` beside `requires Times:
/// Mon[T]`. A read by the goal has nothing to choose between them by, so it is refused
/// where it is made ([`TypeError::RequirementReadTie`]) and a read by the name is what
/// reaches one ([`SelectedProvider::Enclosing`]).
pub(super) fn named_apart_at_one_goal(
    kb: &KnowledgeBase,
    a: &RequiresEntry,
    b: &RequiresEntry,
) -> bool {
    requirements_are_named_apart(a, b) && state_one_goal(kb, a, b)
}

/// WI-20261013-50ZMN — every `requires` line of an OPERATION that has no name and that
/// two requirements of the operation's frame, under two names, could each be: refused
/// ([`TypeError::UnnamedRequirementBesideTwo`]).
///
/// A LINE WITH NO NAME STATES THE REQUIREMENT THE LINE BESIDE IT NAMES
/// ([`state_one_requirement`]), which is one requirement while a sort at one type is
/// held once. Beside `requires Plus: Mon[T]` and `requires Times: Mon[T]` it is either of
/// two, and [`slot_key_at`] would key it as the first written: a selection for it, and
/// the dictionary it is filled with, would follow the order of two lines.
///
/// An operation's OWN lines, against its whole frame — its sort's requirements and its
/// own — and a sort's own entries against its chain. A sort's line that states the very
/// fact a named line states is no entry of any chain, so the loader refuses that one
/// where it reads the lines (`Loader::note_requires_line`), in the same words; one that
/// leaves a parameter unbound is a fact and an entry of its own, and is found here.
///
/// ONLY THE DECLARATIONS THAT COULD MEET TWO NAMES, found from the slot record and not
/// by a walk of every operation: an operation that names a requirement itself, a sort
/// that names two, and that sort's operations. In a program that names no two
/// requirements on one declaration this reads the record's keys and nothing else.
pub(super) fn check_unnamed_requirement_lines(kb: &mut KnowledgeBase) -> Vec<TypeError> {
    let mut sorts: Vec<Symbol> = Vec::new();
    let mut ops: Vec<Symbol> = Vec::new();
    for (owner, slots) in &kb.named_requirement_slots {
        let owner = owner.sym();
        if crate::kb::op_info::lookup_operation_info(kb, owner).is_some() {
            ops.push(owner);
        } else if slots.len() >= 2 {
            sorts.push(owner);
        }
    }
    if !sorts.is_empty() {
        ops.extend(
            kb.op_records
                .keys()
                .copied()
                .filter(|op| impl_parent_of_op(kb, *op).is_some_and(|parent| sorts.contains(&parent))),
        );
    }
    // In symbol order: the record is a hash map, and a refusal's place among the load's
    // errors should not follow its iteration.
    sorts.sort_by_key(|sym| sym.to_bits());
    ops.sort_by_key(|sym| sym.to_bits());
    ops.dedup();
    let mut errors: Vec<TypeError> = Vec::new();
    for sort in sorts {
        let chain = provider_dict_entries(kb, sort, None);
        unnamed_beside_two(kb, sort, chain.entries(), chain.entries(), &mut errors);
    }
    for op in ops {
        let frame = op_dict_entries(kb, op);
        unnamed_beside_two(kb, op, frame.op_entries(), frame.entries(), &mut errors);
    }
    errors
}

/// [`check_unnamed_requirement_lines`] for one declaration: each of its `own` entries
/// with no name, against the entries of its `frame` under two names it could be.
fn unnamed_beside_two(
    kb: &KnowledgeBase,
    declaration: Symbol,
    own: &[RequiresEntry],
    frame: &[RequiresEntry],
    errors: &mut Vec<TypeError>,
) {
    for unnamed in own {
        if unnamed.binder.is_some() || unnamed.supply != SupplySource::Required {
            continue;
        }
        let mut named = frame
            .iter()
            .filter(|entry| entry.binder.is_some() && state_one_goal(kb, entry, unnamed));
        let Some(first) = named.next() else {
            continue;
        };
        let Some(second) = named.find(|entry| requirements_are_named_apart(first, entry)) else {
            continue;
        };
        if let (Some(first), Some(second)) = (first.binder, second.binder) {
            errors.push(TypeError::UnnamedRequirementBesideTwo {
                span: kb.functor_span(declaration).map(|s| s.span),
                owner: declaration,
                spec: render_requires_entry(kb, unnamed),
                first,
                second,
            });
        }
    }
}

/// Do two entries require one sort, with no parameter that both write differently?
/// [`state_one_requirement`]'s test of the GOALS, which the names then decide.
fn state_one_goal(kb: &KnowledgeBase, a: &RequiresEntry, b: &RequiresEntry) -> bool {
    if !same_sort_canonical(kb, a.required_sort, b.required_sort) {
        return false;
    }
    let (Some(ga), Some(gb)) = (
        goal_from_requires_entry(kb, a),
        goal_from_requires_entry(kb, b),
    ) else {
        return false;
    };
    // A parameter the `requires` left open is no binding of its goal (WI-20261020-DNX0E).
    ga.bindings.iter().all(|(key, av)| {
        gb.bindings
            .iter()
            .find(|(other, _)| same_label(kb, *other, *key))
            .is_none_or(|(_, bv)| values_structurally_equal(kb, av, bv))
    })
}

/// WI-20261013-0K8WD — the key of position `i` of a callee's frame: the key a selection
/// for the requirement there is kept and read back under.
///
/// A REQUIREMENT IS THE SORT IT REQUIRES AT ITS BINDINGS, UNDER ITS NAME, and a callee
/// that states one again under NO name holds one requirement in two entries
/// ([`state_one_requirement`]). A sort's own such line is no entry at all
/// (`collect_sort_requires`). An operation's own `requires` may restate the sort's
/// (`requires m: Monoid[T = HT]` on the sort, `requires Monoid[T = HT]` on the
/// operation), and those are kept apart in the chain. So an entry takes the key of
/// the FIRST entry of the frame that states its requirement: a selection written under
/// the requirement's name, or under the sort's short name for the line that has none,
/// is the one selection for it, a second with a different provider is refused
/// ([`push_selection`]), and every entry that is the requirement reads the same one.
/// Two entries that each have a name are two requirements and two keys
/// (WI-20261013-50ZMN): `requires plus: Mon[T], times: Mon[T]`.
///
/// Compared as DECLARED, before a call's bindings are put in: `requires OK: WeakOrd[T =
/// K]` and `requires OV: WeakOrd[T = V]` are two requirements at a call where `K` and
/// `V` are both `Int64`, and the body tells them apart there as it does anywhere.
///
/// The key is the name recorded at that entry ([`named_slot_at`]), and unnamed where
/// none is, or where the slot recorded there is for another spec than the entry
/// requires.
fn slot_key_at(kb: &mut KnowledgeBase, frame: &CalleeFrame, i: usize) -> SelectedSlot {
    if frame.names_no_slot(kb) {
        return SelectedSlot::Unnamed;
    }
    let Some(entry) = frame.entries.get(i) else {
        return SelectedSlot::Unnamed;
    };
    let first = (0..i)
        .find(|p| state_one_requirement(kb, &frame.entries[*p], entry))
        .unwrap_or(i);
    let (owner, j) = match first.checked_sub(frame.sort_len) {
        Some(j) => (frame.op, j),
        None => (frame.sort, first),
    };
    let required = frame.entries[first].required_sort;
    owner
        .and_then(|owner| named_slot_of_chain(kb, owner, j))
        .filter(|named| {
            named
                .spec_base
                .is_some_and(|base| same_sort_canonical(kb, base, required))
        })
        .map_or(SelectedSlot::Unnamed, |named| SelectedSlot::Named(named.binder))
}

/// The requirements a MEMBER states on itself, each beside the spec operation's that is
/// the same requirement. What a call written for the spec operation is read through
/// where a member answers it: [`call_at_member`] where the member is known as the call
/// is typed, [`member_slots_at_spec_op`] where it is chosen as the call runs.
///
/// The two operations are one signature. A member's type parameters are the spec
/// operation's paired with them ([`paired_type_params`]: a declared one by position, a
/// variable the signature writes by where it stands) — the names it gives its requirements
/// among them, a name being a type parameter — and a requirement it states is one the spec
/// operation states: `check_override_refinement` holds it to both, and admits a member's
/// `requires` only as the spec operation wrote it.
///
/// AN ENTRY IS PAIRED THROUGH ITS REQUIREMENT, and not by its place in the frame or by
/// its name, which is the member's own. The requirements are compared as declared
/// ([`state_one_requirement`]), each over the spec operation's parameter variables, so
/// two that a call puts at one type stay two.
struct MemberEntries {
    member_frame: CalleeFrame,
    spec_frame: CalleeFrame,
    /// The member's type-parameter variables, each beside the spec operation's.
    params: Vec<(VarId, VarId)>,
    /// For each entry of the member's own, in frame order: where the spec operation's
    /// frame states the same requirement. `None` for an entry that pairs with none — the
    /// override check refuses a member that states a requirement the spec operation does
    /// not, so what is left is a member it cannot compare.
    at_spec: Vec<Option<usize>>,
}

impl MemberEntries {
    /// `None` where the member states no requirement of its own.
    fn of(kb: &mut KnowledgeBase, spec_op: Symbol, member: Symbol) -> Option<Self> {
        let member_frame = CalleeFrame::of_op(kb, member);
        if member_frame.entries.len() == member_frame.sort_len {
            return None;
        }
        // Both were read as operations to get here: the member's frame holds entries of
        // its own, and the call was typed against the spec operation's signature.
        let record = |kb: &KnowledgeBase, op: Symbol| {
            crate::kb::op_info::lookup_operation_info(kb, op).unwrap_or_else(|| {
                panic!(
                    "`{}` is dispatched as an operation and has no operation record",
                    kb.qualified_name_of(op)
                )
            })
        };
        let (member_info, spec_info) = (record(kb, member), record(kb, spec_op));
        let pairs = paired_type_params(
            kb,
            TypeParamSignature::of(&member_info),
            TypeParamSignature::of(&spec_info),
        );
        let spec_params = &spec_info.type_params;
        let global = |v: &Var| match v {
            Var::Global(vid) => Some(*vid),
            _ => None,
        };
        let params: Vec<(VarId, VarId)> = pairs
            .iter()
            .filter_map(|((_, m), (_, s))| Some((global(m)?, global(s)?)))
            .collect();
        // An entry over the spec operation's parameter variables: the member's parameters
        // as the ones they are paired with, the spec operation's as themselves, in the one
        // spelling ([`clause_named_type_param`] reads both). Nothing else in it is touched.
        let to_spec: Vec<(VarId, VarId)> = params
            .iter()
            .copied()
            .chain(spec_params.iter().filter_map(|(_, s)| global(s)).map(|s| (s, s)))
            .collect();
        // WI-20261013-50ZMN — AND UNDER THE SPEC OPERATION'S NAME FOR IT. An entry's name
        // is part of which requirement it is ([`state_one_requirement`]), and the name is
        // the member's own: a type parameter, paired by position with the rest. So a
        // member's `mine` is read as the spec operation's `other` where the two stand at
        // one position; a name with no pair is left as written, and pairs with nothing.
        let names_at_spec: Vec<(Symbol, Symbol)> =
            pairs.iter().map(|((m, _), (s, _))| (*m, *s)).collect();
        let over_spec_vars = |kb: &mut KnowledgeBase, entry: &RequiresEntry, of_member: bool| {
            let spec = rewrite_type_leaves(kb, &entry.spec, &|kb, leaf| {
                let vid = clause_named_type_param(kb, leaf)?;
                let (_, at_spec) = to_spec.iter().find(|(of, _)| *of == vid)?;
                Some(Value::term(type_param_var_term(kb, Var::Global(*at_spec))))
            });
            let binder = entry.binder.map(|name| {
                names_at_spec
                    .iter()
                    .find(|(m, _)| of_member && *m == name)
                    .map_or(name, |(_, s)| *s)
            });
            RequiresEntry {
                required_sort: entry.required_sort,
                spec: spec.unwrap_or_else(|| entry.spec.clone()),
                supply: entry.supply,
                binder,
            }
        };
        let spec_frame = CalleeFrame::of_op(kb, spec_op);
        let spec_entries: Vec<RequiresEntry> = spec_frame
            .entries
            .iter()
            .map(|e| over_spec_vars(kb, e, false))
            .collect();
        let at_spec = (member_frame.sort_len..member_frame.entries.len())
            .map(|i| {
                let entry = over_spec_vars(kb, &member_frame.entries[i], true);
                spec_entries
                    .iter()
                    .position(|e| state_one_requirement(kb, e, &entry))
            })
            .collect();
        Some(MemberEntries {
            member_frame,
            spec_frame,
            params,
            at_spec,
        })
    }

    /// The member's own entries: each one's place in its frame, and where the spec
    /// operation's frame states its requirement.
    fn own(&self) -> impl Iterator<Item = (usize, Option<usize>)> + '_ {
        (self.member_frame.sort_len..).zip(self.at_spec.iter().copied())
    }
}

/// A call written for a spec operation, as the MEMBER it is dispatched to reads it: the
/// call's substitution and its selections for the requirements the member states on
/// itself ([`MemberEntries`]). `None` where the member states none.
///
/// The call's substitution binds the spec operation's type parameters, and a selection
/// is kept under the name the spec operation gives its requirement ([`slot_key_at`]). The
/// member's own entries are written over ITS parameters and read back under ITS names,
/// so neither reaches them as it stands: the entry stays unpinned, no dictionary is
/// built for it at the call, and the member resolves the requirement from its argument
/// values when it runs — where a provider the call selected is not known, and two
/// providers the call chose between tie.
///
/// So each parameter of the member is bound to what the call bound the spec operation's,
/// and each entry of the member's own takes the selection the call made for the entry of
/// the spec operation that states the same requirement, under the member's key. An entry
/// that pairs with none is read as the call wrote it, under the entry's own key.
pub(super) fn call_at_member(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    selected: &[InstanceSelection],
    spec_op: Symbol,
    member: Symbol,
) -> Option<(Substitution, Vec<InstanceSelection>)> {
    let entries = MemberEntries::of(kb, spec_op, member)?;
    // Each of the member's bound to what the call holds for the spec operation's, where
    // it holds something. One the call has already bound is the caller's own, and stays.
    let mut at_member = subst.clone();
    for (to, from) in &entries.params {
        if to == from || at_member.resolve_as_value(*to).is_some() {
            continue;
        }
        if let Some(value) = spec_param_binding(kb, subst, *from) {
            at_member.bind_value(kb, *to, value);
        }
    }
    let mut for_member: Vec<InstanceSelection> = Vec::new();
    for (i, at_spec) in entries.own() {
        let ours = slot_key_at(kb, &entries.member_frame, i);
        let theirs = match at_spec {
            Some(at_spec) => slot_key_at(kb, &entries.spec_frame, at_spec),
            None => ours,
        };
        let required = entries.member_frame.entries[i].required_sort;
        if let Some(sel) = selection_for_slot(kb, selected, required, theirs) {
            let sel = InstanceSelection {
                slot: ours,
                ..sel.clone()
            };
            if !for_member.contains(&sel) {
                for_member.push(sel);
            }
        }
    }
    Some((at_member, for_member))
}

/// The frame slots a MEMBER reads its own requirements from, each beside the slot a call
/// of the spec operation fills for the same requirement: `(the member's, the spec
/// operation's)`. Where the member is chosen as the call runs, the call was stamped for
/// the spec operation ([`stamp_spec_op_supply`]) and its slots are under that
/// operation's names; this is the reading of them the member has
/// ([`MemberEntries`]), the run-time twin of [`call_at_member`].
///
/// Only the spec operation's OWN slots are a call's to fill — a requirement the spec
/// states on its sort arrives in the dictionary the call is dispatched through. A slot of
/// the member that pairs with none reads the spec operation's slot of its own name, where
/// there is one: the call as it was written.
///
/// Read at every dispatch that lands on a member with a requirement of its own, so it
/// is kept ([`KnowledgeBase::invalidate_requires_chain_cache`] forgets it with the
/// chains it is read off).
pub fn member_slots_at_spec_op(
    kb: &mut KnowledgeBase,
    spec_op: Symbol,
    member: Symbol,
) -> Rc<Vec<(Symbol, Symbol)>> {
    if let Some(kept) = kb.member_slots_at_spec_op_cache.borrow().get(&(spec_op, member)) {
        return kept.clone();
    }
    let slots: Vec<(Symbol, Symbol)> = match MemberEntries::of(kb, spec_op, member) {
        None => Vec::new(),
        Some(entries) => {
            let ours = op_dict_entries(kb, member).names(kb);
            let theirs = op_dict_entries(kb, spec_op).names(kb);
            let their_own = &theirs[entries.spec_frame.sort_len.min(theirs.len())..];
            entries
                .own()
                .filter_map(|(i, at_spec)| {
                    let our_name = *ours.get(i)?;
                    let their_name = match at_spec {
                        Some(at_spec) => *theirs.get(at_spec).filter(|_| at_spec >= entries.spec_frame.sort_len)?,
                        None => *their_own.iter().find(|n| **n == our_name)?,
                    };
                    Some((our_name, their_name))
                })
                .collect()
        }
    };
    let slots = Rc::new(slots);
    kb.member_slots_at_spec_op_cache
        .borrow_mut()
        .insert((spec_op, member), slots.clone());
    slots
}

/// WI-841 — the WITNESS SORT a bracket binding's value names, or `None` when the value
/// is not a sort at all. A witness may be written with type arguments
/// (`[Monoid = ListM[O = MyEq]]`, §4.5), so the HEAD is what identifies it.
fn selection_witness_sym(kb: &KnowledgeBase, value: &Value) -> Option<Symbol> {
    // `sort_functor_of_view` IS the two admissible cases — a bare sort, or a
    // parameterized one whose BASE identifies the witness (a witness may carry type
    // arguments, §4.5). Every other `TypeHead` is not a sort, and saying so here is
    // the point: a second, coarser head read would hand the diagnostic an internal
    // wrapper name as though it were the witness. MEASURED for one of them — `[Monoid
    // = 42]` lowers to a WI-302 denoted value, which reported
    // `TypeExtractor.Denoted does not provide Monoid`.
    sort_functor_of_view(kb, value)
}

/// WI-329 (proposal 045 §5.6), WI-20260820-RDNS4 — A CALLBACK SLOT'S ROW TAIL IS SOLVED HERE,
/// from every argument naming it at once: each flexible row tail of the callee's callback slots
/// is bound to the UNION of what the arguments passed there raise beyond their slots' labels —
/// the least row each of them is a subset of. The verdict of a callback against its slot is
/// SUBTYPING (`validate_arg_against_param`), which reads the row bound here.
///
/// The argument loops leave such a row alone ([`slot_at_argument_row`]): they relate a
/// callback's parameters and result to its slot's, and nothing in the row. A unification of the
/// two rows bound the tail to the least row ONE argument needs, CLOSED, and the loops unify in
/// parameter order, so the first argument decided the tail and a later one was refused:
/// `two[Rho](a: () -> Int64 @ {Rho}, b: () -> Int64 @ {Rho})` at a pure `a` and a `{Clock}` `b`
/// was refused at `b`, and loaded with the two arguments the other way round (MEASURED); so was
/// the same `two` with `a` at `@ {Error[Int64], Rho}` raising `Error[Int64]`.
///
/// A HANDLER needs no second argument to go wrong: `(body: () -> X @ {K, ρ}) -> X @ {ρ}`, so the
/// call's row IS `ρ` and `ρ` must come out as `body`'s row minus `K`. A body that does NOT perform
/// `K` — a pure body, or the outer of two handlers for the same label — has no counterpart for the
/// declared `K`, which is no equality, and unification refused without binding.
///
/// A type parameter several slots' LABELS name (`Error[E]` in two of them) is fixed first, by
/// the arguments together ([`fix_label_type_params`]): pairing one argument after another, the
/// first fixed it and the other's label went to the row. A boundary's pattern variable one
/// label names is fixed before that, at the least pattern of what the argument raises
/// ([`fix_boundary_patterns`]), and an `Error` label of an argument is discharged where the
/// pattern admits it ([`error_labels_discharged`]).
///
/// Which pairs are solved here, [`slot_row`] says; the loops' unification relates every other
/// pair's rows as before. The pass solves in ROUNDS: a slot whose row holds TWO flexible tails
/// (`{E, EffP}`) is solved once the rounds before it have bound all but one — `two2[E, EffP](a:
/// () -> Int64 @ {E, EffP}, b: () -> Int64 @ {EffP})` at a pure `a` and a writing `b` binds
/// `EffP` from `b`, and then `E` to what `a` raises beyond it, `{}`. Read in one round, `a`'s
/// slot was skipped and `E` left unconstrained (MEASURED; the program ran while the loops bound
/// `EffP` from `b`). A slot whose two tails no other slot decides is the call's to state, by a
/// bracket (`[E = …]`): which lower bound belongs to which tail is not decided by the arguments;
/// it is unified as written after the rounds, as the loops unified it before they left its row
/// here. A tail left unbound — rigid (a forall-Skolem is not ours to solve, WI-336), bound
/// already, or one whose binding is refused below — is the pre-existing behavior
/// (`first_unconstrained_type_param` then reports it), never a wrong binding.
///
/// The residual is [`pair_present_labels`]' `only_a`: the actual's present labels that pair
/// with no declared present label, one to one — "the body's row minus the handled labels", as
/// the call's unification of the two rows paired them. Not the subtype path's covering
/// ([`cover_present_labels`]), which lets one declared label take several actual ones by
/// unifying them: `{Error[P], Error[Other]}` under `@ {Error[T1], Rho}` made a rule variable's
/// type `P` be `Other` and left `Rho` empty, so `Error.reify` caught a payload it was not
/// typed at (MEASURED, `wi_9wvt7_reify_rule_body_test`). What pairs is covered, so the
/// conformance check after the pass admits each callback against the row bound here.
///
/// AND THE ACTUAL'S RIGID ROWS the declared row does not hold. A row whose every tail is
/// rigid — the caller's own row parameter, `h(5)` inside `use[R](h: (n: Int64) -> Int64 @
/// {R})` — is not open: it is what the callback raises beside its labels, and the residual
/// holds it (WI-20261014-6MPN2: against `@ {Error[String], EffP}` unification asked the rigid
/// tail to take `Error[String]` and refused, leaving `EffP` unconstrained, MEASURED). Two
/// callbacks raising two of the caller's rows give their union. A residual the declared
/// row's own absences deny is no lower bound, and a declared row is read as the call reads it
/// (`read`, by parameter, where the call made it so): `@ {EffP, -s.E}` over `s.E = {Error[Foo],
/// R}` lacks `R`. The absences are those of every slot naming the tail, read against the union.
pub(super) fn infer_discharged_row_tails(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    op: &OperationInfoFull,
    pairs: &[(Symbol, Value, Value)],
    read: &HashMap<Symbol, Value>,
) -> Result<(), NoCommonPayload> {
    if op.type_params.is_empty() || pairs.is_empty() {
        return Ok(());
    }
    // Each callback the arguments hold, beside the arrow its parameter holds at its position —
    // the parameter itself, or an arrow inside it ([`map_held_arrows`]).
    let mut arrows: Vec<(Symbol, Value, Value)> = Vec::new();
    for (param, written, actual) in pairs {
        let declared = read.get(param).unwrap_or(written);
        let mut held: Vec<(Value, Value)> = Vec::new();
        nested_callable_pairs(kb, subst, declared, actual, true, &mut held);
        arrows.extend(held.into_iter().map(|(d, a)| (*param, d, a)));
    }
    let pairs = arrows;
    let declared_at = |i: usize| -> &Value { &pairs[i].1 };
    // The pairs the pass reads, each beside its slot row: their labels first, all together.
    let mut unread: Vec<usize> = Vec::new();
    let mut label_rows: Vec<(Symbol, SlotRow)> = Vec::new();
    for (i, (param, _, actual)) in pairs.iter().enumerate() {
        if let Some(row) = slot_row(kb, subst, op, declared_at(i), actual) {
            unread.push(i);
            label_rows.push((*param, row));
        }
    }
    fix_boundary_patterns(kb, subst, op, &label_rows)?;
    fix_label_type_params(kb, subst, op, &label_rows)?;
    // Each round solves the slot rows left one flexible tail by the rounds before it.
    loop {
        let mut slot_rows: Vec<(Symbol, SlotRow)> = Vec::new();
        unread.retain(|&i| match slot_row(kb, subst, op, declared_at(i), &pairs[i].2) {
            Some(row) if row.tails.len() == 1 => {
                slot_rows.push((pairs[i].0, row));
                false
            }
            _ => true,
        });
        if slot_rows.is_empty() {
            break;
        }
        solve_slot_rows(kb, subst, slot_rows);
    }
    // A slot no round solved — two tails no other slot decides, or each tail bound by other
    // slots — is unified as written, as the argument loops unified it before they left its row
    // here: its labels pair with the argument's, and a type parameter only they name is bound
    // there (`Error[P]` in `three_p`'s two-tail slot, both tails the other slots'). The verdict
    // is DISCARDED, as the loops discard theirs: the conformance check after this pass judges
    // the callback against the row as it stands.
    for i in unread {
        let declared = declared_at(i).clone();
        unify_types(kb, subst, &pairs[i].2, &declared);
    }
    Ok(())
}

/// One round of [`infer_discharged_row_tails`]: each slot row's one flexible tail bound to the
/// union of its lower bounds.
fn solve_slot_rows(kb: &mut KnowledgeBase, subst: &mut Substitution, slot_rows: Vec<(Symbol, SlotRow)>) {

    // Lower bounds per tail, accumulated across every callback parameter naming it: the
    // labels no declared label covers, the caller's rigid rows, and what the slots deny.
    struct Lower {
        tail: TermId,
        labels: Vec<Value>,
        rows: SmallVec<[TermId; 2]>,
        denied: Vec<Value>,
    }
    let mut lower: Vec<Lower> = Vec::new();
    for (
        _,
        SlotRow {
            tails,
            present: d_present,
            absent: d_absent,
            rigid: d_rigid,
            actual_present: a_present,
            actual_rigid: a_rigid,
            ..
        },
    ) in slot_rows
    {
        let tail = tails[0];
        let rows: SmallVec<[TermId; 2]> = a_rigid
            .into_iter()
            .filter(|r| !d_rigid.contains(r))
            .collect();
        let (only_a, _) = pair_actual_present_labels(kb, subst, &a_present, &d_present);
        match lower.iter().position(|l| l.tail == tail) {
            Some(i) => {
                for l in only_a {
                    let dup = lower[i]
                        .labels
                        .iter()
                        .any(|x| resolved_labels_equal(kb, subst, x, &l));
                    if !dup {
                        lower[i].labels.push(l);
                    }
                }
                for r in rows {
                    if !lower[i].rows.contains(&r) {
                        lower[i].rows.push(r);
                    }
                }
                lower[i].denied.extend(d_absent);
            }
            None => lower.push(Lower {
                tail,
                labels: only_a,
                rows,
                denied: d_absent,
            }),
        }
    }

    for Lower {
        tail,
        labels,
        rows,
        denied,
    } in lower
    {
        // Re-read: `pair_present_labels` unifies as it pairs, so an earlier iteration
        // may already have bound this tail. Binding a second time would contradict.
        let t = walk_type(kb, subst, tail);
        if !matches!(kb.get_term(t), Term::Var(Var::Global(_))) {
            continue;
        }
        // A residual a slot naming the tail denies is no lower bound: the callback is refused
        // at its slot, by the check that names the absence. The slots' absences are read here,
        // not off the tail: no unification of these rows registered them there.
        if row_violates_lacks(kb, subst, &labels, &rows, &denied) {
            continue;
        }
        // The verdict is DISCARDED, and these are the refusals it can carry — `t` is a
        // `Var::Global` by the gate above, so the not-bindable and non-Var arms cannot fire,
        // leaving: a `lacks` violation (WI-328) — a label over the callback's own parameter
        // is one ([`callback_at_slot`]), a rigid row the tail lacks another — a prelude-less
        // KB, the occurs check, and a σ contradiction. Each
        // leaves `tail` unbound, and the symptom the user then sees is
        // `first_unconstrained_type_param`' "type parameter 'Rho' is unconstrained" —
        // accurate about the state, silent about the cause. Conservative rather than
        // wrong: the pass never claims a residual it could not bind.
        bind_row_tail(kb, subst, t, &labels, &rows);
    }
}

/// Proposal 071 §1.6, §7 Q1 (decided with the user 2026-10-27) — A BOUNDARY'S PATTERN IS THE
/// LEAST PATTERN THAT ADMITS WHAT ITS ARGUMENT RAISES. A boundary catches by `X` ([`pattern_vars`]:
/// its `requires TypeValue[T = X]`), and an `Error` label of a callback slot naming a variable of
/// `X` is what it catches there — `Error.reify`'s `@ {Error[T1], Rho}`. Each such variable the call
/// leaves free is fixed here, before the slot's row is solved, at the least pattern
/// ([`least_pattern`]) of what the argument's `Error` labels that the slot admits give it:
/// every label where the variable is the whole payload (`T1` unwritten), and those of the
/// written sort where a bracket wrote one with a slot left open (`[T1 = Boom]`, the slot a
/// variable). So over `Boom[Reason = String]` and `Boom[Reason = Int64]` the pattern is
/// `Boom`, its open slot a [`KnowledgeBase::pattern_slot`]: unified one label after another,
/// the first fixed `T1` and the second went to the caller's row (MEASURED, `caughtWide`). Over
/// one label it is that label; over a payload the argument raises at a type not known — a
/// bare `Error` — alone, the pattern `?`; a slot of a written bracket nothing gives a value is
/// open. Labels of sorts no one sort heads (`String`, `DivisionByZero`) are refused, the call
/// asked to say which it catches: pairing in row order, the verdict followed the order of an
/// `if`'s branches (WI-20261015-D2KZ5). A variable nothing gives a value where it is the whole
/// payload is left as it was, and refused as unconstrained.
///
/// A slot whose row holds two such labels is left to the pairing: which label catches which
/// payload is not one pattern's to say.
fn fix_boundary_patterns(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    op: &OperationInfoFull,
    slot_rows: &[(Symbol, SlotRow)],
) -> Result<(), NoCommonPayload> {
    let Some(error) = kb.error_sort_sym else {
        return Ok(());
    };
    // The pattern's free variables: those its parameters stand for under σ — the parameter
    // itself where it is free, the slot a bracket left open where it bound one.
    let pattern_free: SmallVec<[(VarId, Symbol); 2]> = pattern_vars(kb, subst, op)
        .into_iter()
        .flat_map(|(name, walked)| {
            kb.collect_vars(&walked).into_iter().map(move |v| (v, name))
        })
        .collect();
    if pattern_free.is_empty() {
        return Ok(());
    }
    // Each slot's `Error` labels at the pattern, and how many labels of every slot name each
    // of the pattern's variables.
    let mut at_pattern: Vec<Vec<Value>> = Vec::with_capacity(slot_rows.len());
    let mut naming: Vec<(VarId, usize)> = Vec::new();
    for (_, row) in slot_rows {
        let mut labels: Vec<Value> = Vec::new();
        for d in &row.present {
            let walked = walk_type_deep_value(kb, subst, d);
            for v in kb.collect_vars(&walked) {
                match naming.iter_mut().find(|(w, _)| *w == v) {
                    Some((_, n)) => *n += 1,
                    None => naming.push((v, 1)),
                }
            }
            let Some(Some(payload)) = error_payload(kb, d, error) else {
                continue;
            };
            let x = walk_type_deep_value(kb, subst, &payload);
            if kb.collect_vars(&x).iter().any(|v| pattern_free.iter().any(|(p, _)| p == v)) {
                labels.push(x);
            }
        }
        at_pattern.push(labels);
    }
    for (i, (_, row)) in slot_rows.iter().enumerate() {
        let [x] = at_pattern[i].as_slice() else {
            continue;
        };
        // A variable another label names too — of another slot, or another label of this one
        // (`Log[E]` beside `Error[E]`) — is fixed by the arguments together, at §8.1's join
        // ([`fix_label_type_params`]), as any parameter several arguments bind.
        let shared = kb
            .collect_vars(x)
            .into_iter()
            .any(|v| naming.iter().any(|(w, n)| *w == v && *n > 1));
        if shared {
            continue;
        }
        let free = kb.collect_vars(x);
        let whole = matches!(type_head(kb, x), TypeHead::FlexVar(_));
        // `x` with every free variable open: what the slot admits.
        let open_x = {
            let mut open = subst.clone();
            for v in &free {
                let slot = kb.pattern_slot();
                open.bind_term(kb, *v, slot);
            }
            walk_type_deep_value(kb, &open, x)
        };
        // Each label the slot admits, as an instance of the written head; `None` for a payload
        // of a type not known.
        let mut views: Vec<Option<Value>> = Vec::new();
        let mut raised: Vec<Value> = Vec::new();
        for a in &row.actual_present {
            let Some(payload) = error_payload(kb, a, error) else {
                continue;
            };
            // A label another label of the slot takes is that label's (`guard[P](body: … @
            // {Error[P], Error[Other]})` over a `body` raising `Boom` and `Other`). The
            // pattern's own label holds a free variable, and is asked nothing here.
            if row
                .present
                .iter()
                .any(|d| error_labels_discharged(kb, subst, a, d) == Some(true))
            {
                continue;
            }
            let Some(y) = payload else {
                if whole {
                    views.push(None);
                    raised.push(a.clone());
                }
                continue;
            };
            let y = walk_type_deep_value(kb, subst, &y);
            if !pattern_discharges(kb, &open_x, &y) {
                continue;
            }
            raised.push(a.clone());
            // A label of a sort refining the written one is read as the one instance its
            // clauses give it; with none or several, no one pattern heads it.
            let view = match sort_functor_of_view(kb, x) {
                Some(head) if !whole => instance_of_sort(kb, &y, head),
                _ => Some(y),
            };
            let Some(view) = view else {
                let type_param = free
                    .first()
                    .and_then(|v| pattern_free.iter().find(|(p, _)| p == v))
                    .map(|(_, name)| *name);
                return Err(NoCommonPayload::Pattern { type_param, raised });
            };
            views.push(Some(view));
        }
        // Nothing raised at the pattern: a written slot is opened with the others
        // ([`open_pattern_slots`]), and `T1` itself is left unconstrained.
        if raised.is_empty() {
            continue;
        }
        let Some(least) = least_of(kb, &views) else {
            let type_param = free
                .first()
                .and_then(|v| pattern_free.iter().find(|(p, _)| p == v))
                .map(|(_, name)| *name);
            return Err(NoCommonPayload::Pattern { type_param, raised });
        };
        let least = fill_open_slots(kb, &least);
        let mut at: Vec<(VarId, Value)> = Vec::new();
        read_at_variables(kb, x, &least, &mut at, 0);
        for v in &free {
            let value = match at.iter().find(|(w, _)| w == v) {
                Some((_, value)) => value.clone(),
                None => Value::term(kb.pattern_slot()),
            };
            let bound = bind_resolved(kb, subst, *v, value);
            debug_assert!(bound, "a boundary's pattern variable binds its least pattern");
        }
    }
    Ok(())
}

/// What each variable of `x` stands for in `least`, a pattern of `x`'s shape read off the
/// labels ([`fix_boundary_patterns`]): the part of `least` at its position; an open slot where
/// `least` is open above it, or where a variable occurs twice and the two disagree. A variable
/// `least` does not reach is not listed.
fn read_at_variables(kb: &mut KnowledgeBase, x: &Value, least: &Value, at: &mut Vec<(VarId, Value)>, depth: usize) {
    let put = |kb: &mut KnowledgeBase, at: &mut Vec<(VarId, Value)>, v: VarId, value: Value| {
        match at.iter().position(|(w, _)| *w == v) {
            Some(i) if !views_structurally_equal(kb, &at[i].1, &value) => {
                at[i].1 = Value::term(kb.pattern_slot());
            }
            Some(_) => {}
            None => at.push((v, value)),
        }
    };
    if let TypeHead::FlexVar(v) = type_head(kb, x) {
        put(kb, at, v, least.clone());
        return;
    }
    let vars = kb.collect_vars(x);
    if vars.is_empty() {
        return;
    }
    let open = |kb: &mut KnowledgeBase, at: &mut Vec<(VarId, Value)>| {
        for v in &vars {
            let slot = Value::term(kb.pattern_slot());
            put(kb, at, *v, slot);
        }
    };
    let same_head = matches!(
        (sort_functor_of_view(kb, x), sort_functor_of_view(kb, least)),
        (Some(a), Some(b)) if same_sort_canonical(kb, a, b)
    );
    if depth > TYPE_NESTING_LIMIT || !same_head {
        open(kb, at);
        return;
    }
    let (TypeExtractor::Parameterized { bindings: xb, .. }, least_args) =
        (extract_type(kb, x), extract_type(kb, least))
    else {
        open(kb, at);
        return;
    };
    let lb = match least_args {
        TypeExtractor::Parameterized { bindings, .. } => bindings,
        _ => Vec::new(),
    };
    for (key, xv) in &xb {
        match lb.iter().find(|(k, _)| kb.local_name_of(*k) == kb.local_name_of(*key)) {
            Some((_, lv)) => read_at_variables(kb, xv, lv, at, depth + 1),
            None => {
                for v in kb.collect_vars(xv) {
                    let slot = Value::term(kb.pattern_slot());
                    put(kb, at, v, slot);
                }
            }
        }
    }
}

/// Is `op` a boundary — does it catch by a type ([`pattern_vars`])?
fn is_a_boundary(kb: &mut KnowledgeBase, subst: &Substitution, op: &OperationInfoFull) -> bool {
    !pattern_vars(kb, subst, op).is_empty()
}

/// Each parameter of `op` the op CATCHES BY, beside what it stands for under σ (proposal 071
/// §1.4; 077 S3b, one `TypeValue`). Told by the DECLARED signature alone, whatever the call
/// bound: a parameter a `requires TypeValue[T = X]` clause names inside `X`, which the payload
/// of an `Error` label of a callback's declared row names too, and no `Error` label of the
/// op's own row names — the op takes the label off the callback's row, by the type its
/// `TypeValue` evidence names. `Error.reify[Rho, X, T1](body: () -> X @ {Error[T1], Rho}) …
/// effects {Rho} requires TypeValue[T = T1]` catches by `T1`; a generic boundary `catchAt[P](f:
/// () -> Int64 @ {Error[P]}) … requires TypeValue[T = P]` by `P`. An operation that raises the
/// label on (`effects {Error[P]}`) catches nothing, and `tyOf[B](x: B) requires TypeValue[T =
/// B]` has no callback. Until `TypePattern` went, the spec required was what told a boundary.
fn pattern_vars(kb: &mut KnowledgeBase, subst: &Substitution, op: &OperationInfoFull) -> Vec<(Symbol, Value)> {
    let Some(type_value) = type_value_spec_sym(kb) else {
        return Vec::new();
    };
    // Either spelling of the clause, `[T = P]` or `[P]` ([`type_value_clause_binding`]). MEASURED,
    // the named one alone read: `catchAt[P](f: () -> Int64 @ {Error[P]}) … requires TypeValue[P]`
    // was no boundary, and its call over two `Boom` labels was refused where `[T = P]` caught at
    // `Boom`.
    let named: Vec<Value> = op
        .requires
        .iter()
        .filter_map(|r| type_value_clause_binding(kb, r, type_value))
        .collect();
    if named.is_empty() {
        return Vec::new();
    }
    let Some(error) = kb.error_sort_sym else {
        return Vec::new();
    };
    let caught = callback_error_payloads(kb, op, error);
    if caught.is_empty() {
        return Vec::new();
    }
    let raised_on: Vec<Value> = op
        .effects
        .iter()
        .filter_map(|label| error_payload(kb, label, error).flatten())
        .collect();
    let mut out: Vec<(Symbol, Value)> = Vec::new();
    for (name, var) in &op.type_params {
        let Var::Global(vid) = var else {
            continue;
        };
        let tp = [*vid];
        if out.iter().any(|(n, _)| n == name)
            || !named.iter().any(|b| type_mentions_op_tp(kb, b, &tp))
            || !caught.iter().any(|p| type_mentions_op_tp(kb, p, &tp))
            || raised_on.iter().any(|p| type_mentions_op_tp(kb, p, &tp))
        {
            continue;
        }
        let var_term = Value::term(type_param_var_term(kb, *var));
        let walked = walk_type_deep_value(kb, subst, &var_term);
        out.push((*name, walked));
    }
    out
}

/// The payload of each `Error` label a callback of `op` declares in its row — a parameter that
/// is an arrow, or holds one ([`map_held_arrows`]) — read as declared, through no σ. The bare
/// `Error` names no payload.
fn callback_error_payloads(kb: &mut KnowledgeBase, op: &OperationInfoFull, error: Symbol) -> Vec<Value> {
    let declared = Substitution::new();
    let mut out: Vec<Value> = Vec::new();
    for (_, ty) in &op.params {
        map_held_arrows(kb, &declared, ty, None, true, &mut |kb, d, _| {
            if let Some((_, _, Some(eff))) = arrow_parts(kb, d) {
                let row = canonical_effects_row(kb, &eff);
                if let Some((present, _, _)) = decompose_effect_row(kb, &declared, &row) {
                    out.extend(present.iter().filter_map(|label| error_payload(kb, label, error).flatten()));
                }
            }
            None
        });
    }
    out
}

/// Proposal 071 §1.6 — A SLOT A BOUNDARY LEAVES OPEN IS OPEN. A variable that a parameter the
/// boundary catches by ([`pattern_vars`]) holds once the call's arguments are typed — a
/// bracket's slot nothing binds, `Error.reify[T1 = Boom](lambda () -> 0)` — is bound to an open
/// slot ([`KnowledgeBase::pattern_slot`]), the type not known: the call's evidence is built
/// there, admitting every type at the slot, and no later use narrows the type the call was
/// typed at (`wi_bdvyw::a_brackets_open_slot_is_closed_at_the_call`). A parameter that is
/// itself free is left to the rule for a type nothing says ([`open_types_a_type_value_needs`]).
/// Only at a boundary: elsewhere a slot left free is unwritten, as `TypeValue` reads it (074
/// H5), and a later use may narrow it.
pub(super) fn open_pattern_slots(kb: &mut KnowledgeBase, subst: &mut Substitution, op: &OperationInfoFull) {
    for (_, walked) in pattern_vars(kb, subst, op) {
        if matches!(type_head(kb, &walked), TypeHead::FlexVar(_)) {
            continue;
        }
        for v in kb.collect_vars(&walked) {
            let slot = kb.pattern_slot();
            subst.bind_term(kb, v, slot);
        }
    }
}

/// The payload of an `Error` label — `Some(None)` for the bare `Error`, raised at a type not
/// known — or `None` where `label` is no `Error` label. A guarded label is its label.
fn error_payload(kb: &KnowledgeBase, label: &Value, error: Symbol) -> Option<Option<Value>> {
    let guarded = guarded_effect_label(kb, label);
    let label = guarded.as_ref().unwrap_or(label);
    effect_label_names_sort(kb, label, error).then(|| extract_type_param(kb, label, "T"))
}

/// The least pattern of the values a boundary's variable is given ([`fix_boundary_patterns`]):
/// a payload of a type not known (`None`) beside no other, the pattern `?`; `None` where no
/// one pattern heads them, a type not known beside a known one included.
fn least_of(kb: &mut KnowledgeBase, values: &[Option<Value>]) -> Option<Value> {
    let known: Vec<&Value> = values.iter().flatten().collect();
    if known.is_empty() {
        return Some(Value::term(kb.pattern_slot()));
    }
    if known.len() < values.len() {
        return None;
    }
    let mut least = known[0].clone();
    for v in &known[1..] {
        least = least_pattern(kb, &least, v)?;
    }
    Some(least)
}

/// A TYPE PARAMETER OF THE CALLEE THAT SEVERAL CALLBACK SLOTS' LABELS NAME is fixed by the
/// arguments together, before [`infer_discharged_row_tails`] pairs any of them, as §8.1 fixes a
/// parameter several arguments bind: at the JOIN of what they give it where it occurs covariantly
/// in the labels — `Error[E]`, `Error`'s payload declared `Covariant` — and at the one value they
/// all give it where it occurs invariantly (a label sort of no declared variance), and where there
/// is none the call is refused naming each contribution ([`payload_every_argument_fits`]).
/// `two_e[E, Rho](a: () -> Int64 @ {Error[E], Rho}, b: () -> Int64 @ {Error[E], Rho})` at an `a`
/// raising `Error[Int64]` and a `b` raising `Error[String]` loaded with `a` first (`E = Int64`,
/// `b`'s label to `Rho`) and was refused with `b` first (MEASURED): the first pair the pass met
/// fixed `E`. At an `a` raising `Error[Circle]` and a `b` raising `Error[Shape]`, `Circle
/// requires Shape`, `E = Shape` in either order — an equal payload asked of both refused it.
///
/// What an argument offers: what a label of its row gives the parameter where it unifies with a
/// label of its slot, read as the join reads an argument ([`contributions_to`]) — each label tried
/// alone. A parameter one argument alone offers values for is the pairing's to fix, as it was.
fn fix_label_type_params(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    op: &OperationInfoFull,
    slot_rows: &[(Symbol, SlotRow)],
) -> Result<(), NoCommonPayload> {
    if slot_rows.len() < 2 {
        return Ok(());
    }
    let free: SmallVec<[(Symbol, VarId); 2]> = op
        .type_params
        .iter()
        .filter_map(|(name, var)| match var {
            Var::Global(vid)
                if resolved_var(kb, &walk_view(kb, subst, &Value::Var(*var))) == Some(*vid) =>
            {
                Some((*name, *vid))
            }
            _ => None,
        })
        .collect();
    if free.is_empty() {
        return Ok(());
    }
    // Per free parameter: each argument that offers it a value, with the values it offers, each
    // beside whether a label holds the parameter there at an invariant occurrence.
    let mut offers: Vec<(VarId, Symbol, Vec<(Value, bool)>)> = Vec::new();
    for (param, row) in slot_rows {
        for d in &row.present {
            let d_deep = walk_type_deep_value(kb, subst, d);
            if !kb.mentions_var(&d_deep, &|v| free.iter().any(|(_, f)| v == Var::Global(*f))) {
                continue;
            }
            for a in &row.actual_present {
                if !unify_types(kb, &mut subst.clone(), a, d) {
                    continue;
                }
                for (vid, at_invariant, value) in contributions_to(kb, subst, &free, *param, d, a) {
                    let i = match offers.iter().position(|(v, p, _)| *v == vid && p == param) {
                        Some(i) => i,
                        None => {
                            offers.push((vid, *param, Vec::new()));
                            offers.len() - 1
                        }
                    };
                    let known = offers[i].2.iter().any(|(w, inv)| *inv == at_invariant && types_equivalent(kb, w, &value));
                    if !known {
                        offers[i].2.push((value, at_invariant));
                    }
                }
            }
        }
    }
    for (name, vid) in free {
        let by_arg: Vec<&(VarId, Symbol, Vec<(Value, bool)>)> =
            offers.iter().filter(|(v, _, _)| *v == vid).collect();
        if by_arg.len() < 2 {
            continue;
        }
        // An invariant occurrence fixes the parameter, and the arguments that offer it only at
        // covariant ones are judged against it afterwards, as §8.1 has it.
        let invariant = by_arg.iter().any(|(_, _, values)| values.iter().any(|(_, inv)| *inv));
        let offered: Vec<(Symbol, Vec<Value>)> = by_arg
            .iter()
            .map(|(_, param, values)| {
                let at = values.iter().filter(|(_, inv)| *inv || !invariant);
                (*param, at.map(|(v, _)| v.clone()).collect::<Vec<Value>>())
            })
            .filter(|(_, values)| !values.is_empty())
            .collect();
        let slices: Vec<&[Value]> = offered.iter().map(|(_, values)| values.as_slice()).collect();
        let Some(value) = payload_every_argument_fits(kb, &slices, invariant) else {
            return Err(NoCommonPayload::Join(NoJoin {
                type_param: Some(name),
                contributions: offered
                    .iter()
                    .flat_map(|(param, values)| values.iter().map(|v| (*param, v.clone())))
                    .collect(),
            }));
        };
        let bound = bind_resolved(kb, subst, vid, value);
        debug_assert!(bound, "a payload every argument fits under binds its parameter");
    }
    Ok(())
}

/// The value a label's parameter takes from the values each argument `offered` it: the JOIN of
/// one value of each argument ([`join_types`], the `if`/`match` arm join), or at an `invariant`
/// occurrence a value every argument offers. Where several choices give several values, the
/// least of them, else the first in the canonical label order — the one the pairing takes for
/// one argument alone — so that no argument's order decides it. `None`: no choice has a value.
fn payload_every_argument_fits(kb: &mut KnowledgeBase, offered: &[&[Value]], invariant: bool) -> Option<Value> {
    let (first, rest) = offered.split_first()?;
    let mut values: Vec<Value> = first.to_vec();
    for offer in rest {
        let mut next: Vec<Value> = Vec::new();
        for acc in &values {
            for value in offer.iter() {
                let joined = if invariant {
                    types_equivalent(kb, acc, value).then(|| acc.clone())
                } else {
                    join_types(kb, acc.clone(), value.clone())
                };
                if let Some(joined) = joined {
                    if !next.iter().any(|n| types_equivalent(kb, n, &joined)) {
                        next.push(joined);
                    }
                }
            }
        }
        values = next;
    }
    values.sort_by_cached_key(|v| {
        let head = sort_functor_of_view(kb, v).map(|s| kb.qualified_name_of(s).to_string());
        (type_display_name_value(kb, v), head)
    });
    let below = |kb: &mut KnowledgeBase, sub: &Value, sup: &Value| {
        types_compatible(kb, &mut Substitution::new(), sub, sup)
    };
    let least = (0..values.len())
        .find(|&i| (0..values.len()).all(|j| below(kb, &values[i], &values[j])))
        .unwrap_or(0);
    (!values.is_empty()).then(|| values.swap_remove(least))
}

/// A callee's type parameter that the callback slots' labels name has no value the arguments
/// agree on.
pub(super) enum NoCommonPayload {
    /// Several slots' labels name it, and no value fits what every argument offers
    /// ([`fix_label_type_params`]): `Int64 (a), String (b)`.
    Join(NoJoin),
    /// A boundary's argument raises `Error` labels that no one pattern heads
    /// ([`fix_boundary_patterns`]): the labels, beside the boundary's parameter.
    Pattern {
        type_param: Option<Symbol>,
        raised: Vec<Value>,
    },
}

impl NoCommonPayload {
    /// The refusal of the call, at its span, in the context §8.1's disagreeing parameter takes.
    /// `bracket_written_here`: the call is written where a bracket may be, which a rule's own
    /// term is not yet (WI-20261024-TC54R).
    pub(super) fn into_call_error(
        self,
        kb: &KnowledgeBase,
        op: Symbol,
        span: Option<Span>,
        bracket_written_here: bool,
    ) -> TypeError {
        let join = match self {
            NoCommonPayload::Join(join) => join,
            NoCommonPayload::Pattern { type_param, raised } => {
                let name = type_param
                    .map(|s| type_param_display_name(kb, s))
                    .unwrap_or_else(|| "T1".to_owned());
                let op_short = short_name_of(kb.qualified_name_of(op));
                let labels: Vec<String> = raised
                    .iter()
                    .map(|l| format!("`{}`", type_display_name_value(kb, l)))
                    .collect();
                let repair = if bracket_written_here {
                    format!("say which `{op_short}` catches, `{op_short}[{name} = …](…)`")
                } else {
                    format!(
                        "say which `{op_short}` catches, `{op_short}[{name} = …](…)`, in an \
                         operation the rule calls: a rule's own term writes no bracket"
                    )
                };
                return TypeError::Other {
                    site: TypeError::here(),
                    span,
                    context: TypeErrorContext::OperationTypeParams { op_name: op },
                    expected: format!(
                        "one pattern for `{name}` that admits every `Error` label the argument \
                         raises"
                    ),
                    actual: format!(
                        "the argument raises {}, which no one sort heads: {repair}; the others \
                         stay in the caller's row",
                        labels.join(" and ")
                    ),
                };
            }
        };
        let name = join
            .type_param
            .map(|s| type_param_display_name(kb, s))
            .unwrap_or_default();
        TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::OperationTypeParams { op_name: op },
            expected: format!("one type for `{name}` that every argument's labels give it"),
            actual: format!(
                "no type every argument's labels give type parameter `{name}` of `{}`: {}",
                kb.local_name_of(op),
                join.listed(kb)
            ),
        }
    }
}

/// A callback slot's row beside the row of the argument passed there, as
/// [`infer_discharged_row_tails`] reads the two: the slot's flexible tails, which that pass
/// binds once one of them is left, and the parts of both rows it binds it from.
struct SlotRow {
    tails: SmallVec<[TermId; 2]>,
    present: Vec<Value>,
    absent: Vec<Value>,
    /// The slot's rigid tails — the caller's own rows, which hold themselves and take nothing.
    rigid: SmallVec<[TermId; 2]>,
    actual_present: Vec<Value>,
    actual_rigid: SmallVec<[TermId; 2]>,
    /// The argument's row, canonical.
    actual_row: Value,
}

/// The pair `declared` (a slot) and `actual` (its argument's type) whose row
/// [`infer_discharged_row_tails`] solves — `None` where it solves none: the slot is no callable
/// or states no row (`Function[A, B]`); its row has no flexible tail (closed, or holding the
/// caller's own rows alone: nothing to infer); or the argument's row is OPEN — a tail of it a
/// flexible variable — or states an absence: those are the shapes the unify and subtype arms
/// reason about with their own tail machinery. A row with TWO flexible tails (a row UNION,
/// `{E, EffP}`) is read too, and solved once the other slots leave it one.
fn slot_row(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    op: &OperationInfoFull,
    declared: &Value,
    actual: &Value,
) -> Option<SlotRow> {
    if !type_head_is_callable(kb, declared) {
        return None;
    }
    let (_, _, Some(d_eff)) = arrow_parts(kb, declared)? else {
        return None;
    };
    let d_row = canonical_effects_row(kb, &d_eff);
    let (present, d_tails, absent) = decompose_effect_row(kb, subst, &d_row)?;
    let rigid = rigid_row_tails(kb, subst, &d_tails);
    let mut tails: SmallVec<[TermId; 2]> = SmallVec::new();
    for t in &d_tails {
        let t = walk_type(kb, subst, *t);
        if rigid.contains(&t) || tails.contains(&t) {
            continue;
        }
        if !matches!(kb.get_term(t), Term::Var(Var::Global(_))) {
            return None;
        }
        tails.push(t);
    }
    // A boundary's closed row is solved here too where a label of it holds a variable the call
    // binds — `catchAt[P](f: () -> Int64 @ {Error[P]})`, its pattern read off what `f` raises
    // ([`fix_boundary_patterns`]): unified by the argument loops, one label after another fixed
    // `P` and the next was refused at the slot. Another callee's closed row is the loops' still.
    if tails.is_empty() && !is_a_boundary(kb, subst, op) {
        return None;
    }
    if tails.is_empty() {
        let mut holds_a_variable = false;
        for d in &present {
            let d = walk_type_deep_value(kb, subst, d);
            holds_a_variable |= !kb.collect_vars(&d).is_empty();
        }
        if !holds_a_variable {
            return None;
        }
    }
    let (_, _, Some(a_eff)) = arrow_parts(kb, actual)? else {
        return None;
    };
    let a_row = canonical_effects_row(kb, &a_eff);
    let (actual_present, a_tails, a_absent) = decompose_effect_row(kb, subst, &a_row)?;
    let actual_rigid = rigid_row_tails(kb, subst, &a_tails);
    let all_rigid = a_tails
        .iter()
        .all(|t| actual_rigid.contains(&walk_type(kb, subst, *t)));
    if !all_rigid || !a_absent.is_empty() {
        return None;
    }
    Some(SlotRow {
        tails,
        present,
        absent,
        rigid,
        actual_present,
        actual_rigid,
        actual_row: a_row,
    })
}

/// Does a call record its argument at a parameter of type `param_type` for
/// [`infer_discharged_row_tails`] — a parameter that is or holds a CALLABLE, of an operation that
/// declares type parameters, the population a row tail can live in? So an ordinary call
/// allocates nothing.
pub(super) fn callback_pair_recorded(kb: &KnowledgeBase, op: &OperationInfoFull, param_type: &Value) -> bool {
    !op.type_params.is_empty() && type_contains_callable(kb, param_type)
}

/// The slot a call's argument loops unify the argument `actual` with, at `op`'s parameter
/// `param`: `declared` with each callback it holds — itself, or an arrow inside it
/// ([`map_held_arrows`]) — at `actual`'s own row in place of its row, where
/// [`infer_discharged_row_tails`] solves that row ([`slot_row`]) — so the unification relates the
/// two functions' parameters and results and leaves the row to the pass, which reads every
/// argument naming the tail. A unification of the rows closed the tail at the first argument's
/// least row ([`infer_discharged_row_tails`] has the measurement), for a callback in an option
/// as for one passed bare: `opt2[Rho](a: Option[T = () -> Int64 @ {Rho}], b: Option[T = () ->
/// Int64 @ {Rho}])` at `some` of a pure callback and `some` of a writing one was refused with
/// the pure one first (MEASURED, once the row of a callback in an option was read at all). `None`:
/// the slot as written.
///
/// Only where the pass reads every place the tail is named: the rows of the callbacks the call's
/// parameters hold. A tail a parameter names anywhere else — a callback's own parameter, a type
/// argument no callback holds — is met there by unification as the arguments are, which closes
/// it, so a slot left to the pass beside it would be judged against a row its own argument never
/// took part in.
pub(super) fn slot_at_argument_row(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    op: &OperationInfoFull,
    param: Symbol,
    declared: &Value,
    actual: &Value,
) -> Option<Value> {
    if !callback_pair_recorded(kb, op, declared) {
        return None;
    }
    // What the parameters name outside the callbacks' rows, read once a row the pass solves asks.
    let mut outside: Option<Option<Vec<Value>>> = None;
    map_held_arrows(kb, subst, declared, Some(actual), true, &mut |kb, d, a| {
        let SlotRow { tails, actual_row, .. } = slot_row(kb, subst, op, d, a?)?;
        let outside = outside
            .get_or_insert_with(|| outside_callback_rows(kb, subst, op, param, declared))
            .as_ref()?;
        let named_outside = tails.iter().any(|t| match *kb.get_term(*t) {
            Term::Var(tail_var) => outside.iter().any(|ty| kb.mentions_var(ty, &|v| v == tail_var)),
            _ => false,
        });
        if named_outside {
            return None;
        }
        callable_with_row(kb, d, &actual_row)
    })
}

/// Each of `op`'s parameter types — `param`'s as `declared` at this call — with the row of every
/// callback it holds emptied ([`map_held_arrows`]), read through σ: where a tail is named in
/// them, it is named outside the callbacks' rows. A callback's own parameters count as outside.
/// Read through σ, so a tail that is a row variable's continuation (`Rho := {| ?f}`) is found
/// where `Rho` is written. `None` in a KB with no empty row to empty them with.
fn outside_callback_rows(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    op: &OperationInfoFull,
    param: Symbol,
    declared: &Value,
) -> Option<Vec<Value>> {
    let empty = Value::term(kb.try_make_empty_effects_rows()?);
    let mut out = Vec::with_capacity(op.params.len());
    for (p, written) in &op.params {
        let ty = if *p == param { declared } else { written };
        let emptied = map_held_arrows(kb, subst, ty, None, true, &mut |kb, d, _| callable_with_row(kb, d, &empty))
            .unwrap_or_else(|| ty.clone());
        out.push(walk_type_deep_value(kb, subst, &emptied));
    }
    Some(out)
}

/// The refusal of a call that leaves `open`, a type parameter of `fn_sym`, unfixed: the
/// provision its clause wants at the carrier the call names, where that is what is missing
/// ([`unconstrained_for_want_of_a_provision`]), else the parameter unconstrained.
pub(super) fn unconstrained_type_param_error(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    fn_sym: Symbol,
    open: (Symbol, Var),
    span: Option<Span>,
) -> TypeError {
    unconstrained_for_want_of_a_provision(kb, subst, fn_sym, open, span).unwrap_or(
        TypeError::UnconstrainedTypeParam {
            span,
            op: fn_sym,
            type_param: open.0,
        },
    )
}

/// Proposal 069 §2 steps 4–5 (stage 2, WI-20261023-GBH5F) — bind each of `op`'s type
/// parameters this call's inference left unbound to its declared default
/// ([`KnowledgeBase::op_type_param_defaults`]), in declaration order, under the call's
/// substitution: a default naming an earlier parameter reads what the call has there,
/// its default included, being installed after it. Called where the call's inference is
/// done — its bracket, its arguments, its expected result, its receiver — so a default
/// fills silence and never overrides evidence (`identity[T = String](42)` is `Int64`); the
/// return type, the effect row and every check below read the parameter through σ, which
/// is the second solving phase. [`first_unconstrained_type_param`] then finds a defaulted
/// parameter bound, and refuses only one with no default.
///
/// In a RULE BODY too (user, 2026-10-24): a type default is context-free (069 §2). The
/// clause types a variable from all of its goals before its calls, so the clause's other
/// goals are evidence read before the default, which reaches only a call nothing in the
/// clause fixes. NO VERDICT READS IT THERE TODAY (MEASURED 2026-10-24, so no row drives it):
/// a rule body judges no call's row and refuses no open parameter (WI-622), and a callee's
/// requirement there is woven from the argument values, not from σ — `?t <=> which(none())`
/// over `which[T = String]` aborts at the bridge for want of the dictionary exactly as over
/// `which[T]` (WI-20261013-RYDNV).
///
/// A default that does not unify with the parameter's variable under the call's σ — one
/// naming an earlier parameter the call made share a variable with this one, so that the
/// binding would hold itself — is not installed: the parameter stays unbound, and WI-270's
/// refusal names it.
pub(super) fn install_type_param_defaults(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    op: &OperationInfoFull,
) {
    install_type_param_defaults_of(kb, subst, &op.type_params);
}

/// Kernel-language §5.4 (the user, 2026-12-30) — a type parameter that the call leaves free, and
/// that stands only where an argument has no value, is `Nothing`: `bags([])` over `bags[T](bs:
/// List[Bag[T]])` is `bags[Nothing]([])`. The argument is read as the value a name is bound to
/// ([`closed_where_named`]): `[]` and `nil` are a `List[Nothing]`, `none()` an `Option[Nothing]`.
/// A row that stands so is the empty row: `row([])` over `row[E](ss: List[Stream[Int64, E]])`.
///
/// First what a provider says ([`bind_what_a_provider_says`]).
///
/// ONLY WHERE NO VALUE STANDS. A parameter that another argument names too, at a value whose type
/// leaves it open, stays free and is refused as before.
pub(super) fn fix_params_left_free(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    op: &OperationInfoFull,
    supplied: &[(Symbol, Value, Value)],
    span: crate::span::SourceSpan,
) {
    if first_unconstrained_type_param(kb, subst, op).is_none() {
        return;
    }
    for (_, declared, actual) in supplied {
        bind_what_a_provider_says(kb, subst, declared, actual);
    }
    let mut read = NoValueStands::default();
    for (_, declared, actual) in supplied {
        let declared = walk_type_deep_value(kb, subst, declared);
        let actual = closed_where_named(kb, actual.clone(), None, BinderOf::Value, span, None);
        read.argument(kb, &declared, &actual);
    }
    // A default is typed where it is declared, at a parameter's type as no call has fixed it, so
    // it is a value of that type at every instance: `bs: List[Bag] = []`.
    for (param, declared) in &op.params {
        if supplied.iter().all(|(p, _, _)| p != param) {
            let declared = walk_type_deep_value(kb, subst, declared);
            read.no_value(kb, &declared);
        }
    }
    for (_, var) in &op.type_params {
        let whole = TermIdView(type_param_var_term(kb, *var));
        let walked = walk_view(kb, subst, &whole);
        let Some(vid) = resolved_var(kb, &walked) else {
            continue;
        };
        if read.may_stand.contains(&vid) {
            continue;
        }
        let least = if read.rows.contains(&vid) {
            let empty = kb.make_effect_expression_empty_row();
            kb.make_effects_rows_type(empty)
        } else if read.none_stands.contains(&vid) {
            kb.make_nothing_type()
        } else {
            continue;
        };
        subst.bind_term(kb, vid, least);
    }
}

/// The type arguments of a spec that `declared` leaves free, from the provision of the sort that
/// `actual` has there: `count(cs)` over `count(xs: List[Sp])` and `cs: List[Car]` is at `Sp[Int64]`
/// where `Car provides Sp[Int64]`. The argument check, which follows, compares the whole types.
fn bind_what_a_provider_says(kb: &mut KnowledgeBase, subst: &mut Substitution, declared: &Value, actual: &Value) {
    let declared = walk_type_deep_value(kb, subst, declared);
    if type_vars_of(kb, &declared).is_empty() {
        return;
    }
    let actual = walk_type_deep_value(kb, subst, actual);
    let (Some((d_base, d_slots)), Some((a_base, a_slots))) =
        (sort_application_parts(kb, &declared), sort_application_parts(kb, &actual))
    else {
        return;
    };
    let same = same_sort_canonical(kb, d_base, a_base);
    let said = if same {
        a_slots
    } else {
        match subtype_provider_view(kb, a_base, d_base) {
            Some((view, _)) => provider_view_at_instance(kb, subst, a_base, &a_slots, view).0.into_vec(),
            None => return,
        }
    };
    for (label, declared) in d_slots {
        let short = short_name_of(kb.local_name_of(label)).to_owned();
        let Some((_, actual)) = said.iter().find(|(k, _)| short_name_of(kb.local_name_of(*k)) == short) else {
            continue;
        };
        if same {
            bind_what_a_provider_says(kb, subst, &declared, actual);
        } else {
            unify_types(kb, subst, &declared, actual);
        }
    }
}

/// The variables of a call's parameter types, by where its arguments have a value
/// ([`fix_params_left_free`]).
#[derive(Default)]
struct NoValueStands {
    /// Met where the argument's type is `Nothing`, below a sort: a list with no element.
    none_stands: Vec<VarId>,
    /// Met there, in a row.
    rows: Vec<VarId>,
    /// Met anywhere else.
    may_stand: Vec<VarId>,
}

impl NoValueStands {
    /// `declared`, the type of a part that no value stands at, or of a default that a call takes.
    fn no_value(&mut self, kb: &mut KnowledgeBase, declared: &Value) {
        if let Some((base, slots)) = sort_application_parts(kb, declared) {
            for (label, ty) in slots {
                let short = short_name_of(kb.local_name_of(label)).to_owned();
                if sort_param_is_effect_row(kb, base, &short) {
                    self.rows.extend(type_vars_of(kb, &ty));
                } else {
                    self.no_value(kb, &ty);
                }
            }
        } else if let Some((param, result, row)) = arrow_parts(kb, declared) {
            for ty in param.iter().chain(std::iter::once(&result)) {
                self.no_value(kb, ty);
            }
            if let Some(row) = row {
                self.rows.extend(type_vars_of(kb, &row));
            }
        } else {
            self.none_stands.extend(type_vars_of(kb, declared));
        }
    }

    /// `declared`, a parameter's type or a part of it, met by an argument of type `actual`.
    fn argument(&mut self, kb: &mut KnowledgeBase, declared: &Value, actual: &Value) {
        if let (Some((d_base, d_slots)), Some((a_base, a_slots))) =
            (sort_application_parts(kb, declared), sort_application_parts(kb, actual))
        {
            if same_sort_canonical(kb, d_base, a_base) {
                for (label, declared) in d_slots {
                    let short = short_name_of(kb.local_name_of(label)).to_owned();
                    let actual = a_slots
                        .iter()
                        .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == short)
                        .map(|(_, v)| v.clone());
                    match actual {
                        Some(a) if matches!(extract_type(kb, &a), TypeExtractor::Nothing) => {
                            self.no_value(kb, &declared);
                        }
                        Some(a) => self.argument(kb, &declared, &a),
                        None => self.may_stand.extend(type_vars_of(kb, &declared)),
                    }
                }
                return;
            }
        }
        if both_named_tuples(kb, declared, actual) {
            let d_fields = named_tuple_fields(kb, declared);
            let a_fields = named_tuple_fields(kb, actual);
            if let Some(slots) = align_named_tuple_slots(kb, &d_fields, &a_fields, TupleAlign::PARAM_LIST) {
                let pairs: Vec<(Value, Value)> = aligned_pairs(&slots, &d_fields, &a_fields)
                    .map(|(d, a)| (d.clone(), a.clone()))
                    .collect();
                for (d, a) in pairs {
                    self.argument(kb, &d, &a);
                }
                return;
            }
        }
        self.may_stand.extend(type_vars_of(kb, declared));
    }
}

/// The variables that the type `ty` holds.
fn type_vars_of(kb: &KnowledgeBase, ty: &Value) -> Vec<VarId> {
    let mut vars = Vec::new();
    crate::kb::node_occurrence::collect_value_type(kb, ty, &mut vars, &mut std::collections::HashSet::new());
    vars
}

/// 077 S3b, one `TypeValue` (decided with the user, 2026-12-18: "All answer ?") — A TYPE NOTHING
/// SAYS IS `?` WHERE ITS `TypeValue` IS NEEDED. A type the call needs the `TypeValue` of as a
/// whole — a type parameter of `op` that a `requires TypeValue[T = B]` clause names, and the
/// carrier `T` of a call of `TypeValue`'s own member — and that the bracket, the arguments, the
/// expected result and a default all left free, is bound to the type not known
/// ([`KnowledgeBase::pattern_slot`]). So `tvr[B = ?]()` and `tvr()` answer `?`, as
/// `TypeValue.type_value[?]()` does, and `Error.reify(lambda () -> 0)` is typed at `T1 = ?`: it
/// catches nothing, since nothing is raised. The typer cannot tell a written `?` from a type
/// left unwritten, so the two spellings get one rule.
///
/// Called after [`install_type_param_defaults`]: a default fills silence first. Where no
/// `TypeValue` is needed, a parameter nothing says is refused as before (WI-270,
/// [`first_unconstrained_type_param`]). A parameter a clause names only inside a type
/// (`requires TypeValue[T = Option[T = B]]`) is not this rule's: it is refused there too.
///
/// NOTHING SAYS IT: the type is free after the call's own inference, and the call's result does
/// not hold it as a parameter of the callee's sort. Such a call waits for what its value meets
/// ([`HeldCall`]): `Bx.mk()` in `if c then Bx.mk() else fill(Bx.mk())` is at `Int64`, the type the
/// other arm says. MEASURED, with the result not read: the join was refused, "expected Bx[T = ?],
/// got Bx[T = Int64]"
/// (`held_call_slot_said_test::a_type_value_an_arm_leaves_open_is_answered_at_the_join`).
///
/// AN OPERATION BODY'S RULE, NOT A RULE BODY'S: [`check_apply_call`] does not call this in a rule
/// body. A clause's calls take their dictionaries from the clause's values when it runs, and a
/// type nothing in the clause says has no value to take one from: there the rule-body gate refuses
/// it at load, as before (WI-20260922-0DK3H). MEASURED with the rule in rule bodies too:
/// `?x <=> Holder.tv(0)` over a `Holder.tv` that requires `TypeValue` at its sort's `V` loaded,
/// and the query panicked, "requirement param `__req_typevalue` not bound in caller frame"; `rule
/// pureThunk(?r) :- Error.reify(lambda () -> pure(1), ?r)` loaded and its column was refused where
/// a goal cites it, "nothing fixes its `E`", the clause's typing reading a `?` the call's typing
/// minted as an unknown of its own ([`opened_for_the_clause`]); and `raiseEither(?p, ?n)`, whose
/// `P` a rule variable's value says, was bound to `?`, a generic catcher cited from a rule loading
/// with its pattern `?` (`wi_9wvt7_reify_rule_body_test`; each row
/// `wi_v69ps_s3b_type_not_known_test::a_rule_body_says_its_types_itself` names).
///
/// A BOUNDARY'S PATTERN IS `?` ONLY OVER CLOSED ROWS. A boundary ([`pattern_vars`]) catches at
/// run time what its pattern admits, and `?` admits every type. Where each callback it is handed
/// has a closed row, every `Error` label the callback can raise is in that row, the pattern was
/// inferred from them ([`fix_boundary_patterns`]), and a pattern still free means the callback
/// raises none: the boundary at `?` catches nothing. A row with a tail can carry labels the load
/// never sees, and the boundary at `?` would catch them where the caller's row says they pass:
/// there the pattern is left free, and the call is refused as before (WI-270). MEASURED: `g[R](f:
/// () -> Int64 @ {R}) -> Int64 effects {R}` reifying `f` loaded, its boundary at `?`, without
/// this; it was refused at e3415920c, "expected a type for 'T1', got unconstrained", and is
/// refused so again.
pub(super) fn open_types_a_type_value_needs(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    op: &OperationInfoFull,
    callee_parent_sort: Option<Symbol>,
    return_type: &Value,
    supplied: &[(Symbol, Value, Value)],
) {
    let Some(type_value) = type_value_spec_sym(kb) else {
        return;
    };
    let mut needed: SmallVec<[Value; 2]> = op
        .requires
        .iter()
        .filter_map(|r| type_value_clause_binding(kb, r, type_value))
        .collect();
    if callee_parent_sort.is_some_and(|p| same_sort_canonical(kb, p, type_value)) {
        for (_, vid) in spec_param_vars(kb, type_value) {
            needed.push(Value::term(type_param_var_term(kb, Var::Global(vid))));
        }
    }
    let resolved_result = resolve_type_deep_value(kb, subst, return_type);
    let in_result = kb.collect_vars(&resolved_result);
    let catches_by: Vec<Var> = pattern_vars(kb, subst, op)
        .iter()
        .filter_map(|(name, _)| op.type_params.iter().find(|(n, _)| n == name).map(|(_, v)| *v))
        .collect();
    // Only a callback whose declared row holds a label the boundary catches by can raise what the
    // pattern would take: another callback's open row is not the boundary's.
    let caught_vids: Vec<VarId> = catches_by
        .iter()
        .filter_map(|v| match v {
            Var::Global(vid) => Some(*vid),
            _ => None,
        })
        .collect();
    let mut a_callback_row_is_open = false;
    if let (false, Some(error)) = (caught_vids.is_empty(), kb.error_sort_sym) {
        for (_, declared, actual) in supplied {
            let mut held: Vec<(Value, Value)> = Vec::new();
            nested_callable_pairs(kb, subst, declared, actual, true, &mut held);
            for (declared_arrow, callback) in &held {
                if !declared_row_names_a_caught_label(kb, declared_arrow, error, &caught_vids) {
                    continue;
                }
                let open = match arrow_parts(kb, callback) {
                    Some((_, _, Some(row))) => {
                        decompose_effect_row(kb, subst, &row).is_none_or(|(_, tails, _)| !tails.is_empty())
                    }
                    Some((_, _, None)) => false,
                    None => true,
                };
                a_callback_row_is_open |= open;
            }
        }
    }
    for whole in needed {
        // A parameter as a clause spells it — its variable, or its name ([`elem_var_step`]),
        // which no walk through σ reaches — read as its variable, through σ.
        let Some((vid, false)) = elem_var_step(kb, &whole) else {
            continue;
        };
        let own = op.type_params.iter().any(|(_, v)| *v == Var::Global(vid));
        let var_term = Value::term(type_param_var_term(kb, Var::Global(vid)));
        let walked = walk_type_deep_value(kb, subst, &var_term);
        if let TypeHead::FlexVar(v) = type_head(kb, &walked) {
            if (!own && in_result.contains(&v)) || (a_callback_row_is_open && catches_by.contains(&Var::Global(vid))) {
                continue;
            }
            let slot = kb.pattern_slot();
            subst.bind_term(kb, v, slot);
        }
    }
}

/// Does the declared arrow `declared` hold, in its row, an `Error` label whose payload names one of
/// `by` — a parameter a boundary catches by ([`pattern_vars`])? Read as declared, through no σ.
fn declared_row_names_a_caught_label(kb: &mut KnowledgeBase, declared: &Value, error: Symbol, by: &[VarId]) -> bool {
    let Some((_, _, Some(eff))) = arrow_parts(kb, declared) else {
        return false;
    };
    let row = canonical_effects_row(kb, &eff);
    let Some((present, _, _)) = decompose_effect_row(kb, &Substitution::new(), &row) else {
        return false;
    };
    present
        .iter()
        .filter_map(|label| error_payload(kb, label, error).flatten())
        .any(|payload| type_mentions_op_tp(kb, &payload, by))
}

/// The type a `requires TypeValue[…]` clause of an operation's signature names, as the clause is
/// held there: `TypeValue(T: B)` where it was written `[T = B]`, `TypeValue(B)` where it was
/// written positionally (`[B]`, the spec's one parameter). `None` for a clause of another spec.
/// Read through the view, on every carrier.
fn type_value_clause_binding(kb: &KnowledgeBase, clause: &Value, type_value: Symbol) -> Option<Value> {
    let ViewHead::Functor { functor, pos_arity, .. } = clause.head(kb) else {
        return None;
    };
    if !same_sort_canonical(kb, functor, type_value) {
        return None;
    }
    if pos_arity == 1 {
        return clause.pos_arg(kb, 0).map(|item| item.to_value());
    }
    extract_type_param(kb, clause, "T")
}

/// [`install_type_param_defaults`] for the parameters `params` alone, in their order — the
/// ones a reading of the call found open where the rest of the call is still to be read
/// (`concrete_override_threaded`).
pub(super) fn install_type_param_defaults_of(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    params: &[(Symbol, Var)],
) {
    if kb.op_type_param_defaults.is_empty() {
        return;
    }
    for (_, var) in params {
        let Var::Global(vid) = var else {
            continue;
        };
        let Some(&default) = kb.op_type_param_defaults.get(vid) else {
            continue;
        };
        let var_term = type_param_var_term(kb, *var);
        let resolved = walk_view(kb, subst, &TermIdView(var_term));
        if resolved_var(kb, &resolved).is_none() {
            continue;
        }
        let _ = unify_types(kb, subst, &Value::term(var_term), &Value::term(default));
    }
}

/// Proposal 069 §2 steps 4–5 (stage 2, moved from stage 1) — `ty`, an INFERRED type a `let`
/// binds with no annotation, with each slot of a sort that declares a default for it filled
/// where the inference left it — left out, or a variable nothing bound: under `sort Tag[T =
/// Int64]`, `let t = tag(n: 1)` binds a `Tag[T = Int64]`. Read through stage 1's
/// [`crate::kb::load::parameter_default_fills`], the one reading of a default at a use, so a
/// default naming an earlier parameter (`T2 = T1`) is that slot as the type has it.
///
/// AT THE `let`, AND NOT AT THE CONSTRUCTION. A construction's parameter flows out of it
/// free, to whatever consumes the value — a call's parameter, a field, an annotation, a
/// coerced slot, a generic slot a sibling argument fixes — and each of those is evidence the
/// default must not come before (069 §2). MEASURED with the default installed at the
/// construction: `some(tag(n: 1))` under `Option[T = Tag[T = String]]`, `holder(t: tag(n:
/// 1))` over `entity holder(t: Tag[T = String])`, `wantO(tag(n: 1))` over an `Option` slot
/// and `both(tag(n: 1), "s")` over `both[X](t: Tag[T = X], x: X)` were all refused (found by
/// /code-review). A `let` with no annotation is where the inferred type is finalized for
/// every later read — the binding's slot would otherwise open as its projection (`t.T`).
///
/// Read through the term carrier, where the filled type is built: a type on the occurrence
/// carrier (a construction's argument types often ride it, a denoted-bearing one included) is
/// filled as its term. A type nothing is filled in keeps the carrier it came on. An inferred
/// type is built of written ones, each with a term form; one with none is a defect of the
/// reader that built it, and panics naming it.
pub(super) fn fill_inferred_defaults(kb: &mut KnowledgeBase, ty: &Value) -> Value {
    if kb.sort_param_defaults.is_empty() {
        return ty.clone();
    }
    let id = match ty {
        Value::Term { id } => *id,
        other => crate::kb::node_occurrence::value_to_term(kb, other)
            .expect("an inferred type is a type, which has a term"),
    };
    let filled = fill_term_defaults(kb, id);
    if filled == id {
        ty.clone()
    } else {
        Value::term(filled)
    }
}

fn fill_term_defaults(kb: &mut KnowledgeBase, t: TermId) -> TermId {
    let (head, named): (Symbol, Vec<(Symbol, TermId)>) = match kb.get_term(t).clone() {
        Term::Ref(s) => (s, Vec::new()),
        Term::Fn {
            functor,
            pos_args,
            named_args,
        } if pos_args.is_empty() && kb.type_arg_owner(functor).is_some() => {
            (functor, named_args.to_vec())
        }
        _ => return t,
    };
    if kb.type_arg_owner(head).is_none() {
        return t;
    }
    // The arguments' own slots first, then this application's: a slot holding a variable
    // nothing bound is left out for the fill, as one the type does not write.
    let mut written: Vec<(Symbol, Value)> = Vec::with_capacity(named.len());
    let mut kept: Vec<(Symbol, TermId)> = Vec::with_capacity(named.len());
    for (key, arg) in named {
        let arg = fill_term_defaults(kb, arg);
        // An inference variable is a slot nothing bound; a skolem is the body's own
        // parameter, written, and keeps its place.
        if matches!(
            type_head(kb, &Value::term(arg)),
            TypeHead::TypeVar(_) | TypeHead::FlexVar(_)
        ) {
            continue;
        }
        written.push((key, Value::term(arg)));
        kept.push((key, arg));
    }
    let fills = crate::kb::load::parameter_default_fills(kb, head, &written);
    if fills.is_empty() {
        return t;
    }
    // A default is a type its sort writes, which has a term form.
    for fill in fills {
        let term = crate::kb::node_occurrence::value_to_term(kb, &fill.value)
            .expect("a parameter's default is a type, which has a term");
        kept.push((fill.key, term));
    }
    let base = kb.make_sort_ref(head);
    kb.make_parameterized_type(base, &kept)
}

/// WI-270 — after seeding from `[bindings]`, expected, and arg
/// unification, every declared type-param must resolve to a non-Var
/// term. An unresolved Var means the caller can't recover the return
/// type's concrete shape; the caller surfaces `UnconstrainedTypeParam` with the
/// param's name so the user can pin it via `op[T = …](…)` — a parameter written in the
/// bracket, that is; one the member sugar minted is named by its spelling and told what
/// fixes it, there being no bracket for it.
///
/// Answers with the first such parameter, by name AND variable: two of an operation's
/// parameters may READ alike (the member sugar mints one per member, and two specs may
/// each have an `E`). Each such name is a symbol of its own, so the name does say which
/// is open; the variable is what `unconstrained_for_want_of_a_provision` asks its
/// clause about.
pub(super) fn first_unconstrained_type_param(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    op: &OperationInfoFull,
) -> Option<(Symbol, Var)> {
    for (name, var) in &op.type_params {
        let var_term = type_param_var_term(kb, *var);
        // Carrier-agnostic resolve over [`TermView`]: `walk_view` returns a
        // `Value`, so a var bound to a `Value::Node` (a WRITTEN effect row
        // `E = {Modify[p]}` threaded into an op's `Eff` param by the same-sort
        // arg-unification, WI-393) is SURFACED, not lost. The term-only
        // `walk_type`/`walk_type_deep` cannot: their `TermId` return has nowhere
        // to put a non-`Term` carrier, so they keep the var and a row-bound
        // effect param was falsely flagged unconstrained. A genuinely unbound
        // param still resolves to a bare var.
        let resolved = walk_view(kb, subst, &TermIdView(var_term));
        if resolved_var(kb, &resolved).is_some() {
            return Some((*name, *var));
        }
    }
    None
}
