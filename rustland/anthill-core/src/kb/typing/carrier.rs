//! Receiver carriers and binding a spec's parameters from carriers, witnesses,
//! enclosing requirements and providers; dispatched implementation effects.

use super::*;

/// WI-20260929-WBHTM — the binding σ holds for a spec parameter at a call, as the dispatch
/// readers compare a provision's against; `None` when σ leaves it unbound.
///
/// THE BINDING IS RESOLVED THROUGH σ, AND THE SAME WAY ON EVERY CARRIER (WI-20260929-020TH).
/// It is read at the END of σ's chain of variable links ([`sigma_chain_end`]) — `S ↦ U`,
/// `U ↦ Buf[…]` binds `S` to `Buf[…]` — and the variables INSIDE what the chain ends at are
/// resolved too ([`walk_type_deep_value`]), which a call-site bracket leaves to the argument
/// (`[State = Buf[T = ?, N = 4]]`): left as variables, a specific provider is refused on them
/// and a generic one answers. An end that is still a variable — the chain ended unbound, or
/// came back on itself — is that variable: nothing lies beneath it.
///
/// Each half was once decided by the carrier the first link happened to ride. A TERM link
/// was returned as σ stored it: bound to a variable it read as that variable, so a
/// requirement over the parameter stayed abstract and unbuilt while eval ran a provider at
/// another binding (MEASURED, `wi_020th_two_hop_chain_test`); bound to a type it kept that
/// type's inner variables, and `Store.peek[State = Buf[T = ?, N = Bool]](s)` ran the generic
/// provider where its value-in-type twin reached the specific one. A variable link riding an
/// OCCURRENCE read as that variable too. A link on the value carrier, and a type on any
/// carrier but a term, were resolved in full. One binding, two answers.
///
/// THE RESULT RIDES THE CARRIER THE TYPE DOES. A type that holds a VALUE (`Buf[T = Int64, N
/// = 3]`, `MappedStream[…, TransformEffects = {Modify[k]}]`) is an occurrence, or the entity
/// spine `fn_value` rebuilt around one, and is handed over as that: a goal's bindings are
/// values, and every matcher reads them through the view, where such a type presents what
/// its term twin does — the twin its provision was filed as (`lower_value_or_gate`). It used
/// to be LOWERED to that twin here, because a goal's bindings were `TermId`s. A LEAF is
/// held as its term — a variable is one variable whichever carrier a link left it on.
///
/// Before either, such a binding was DROPPED by every one of these readers (a WI-348
/// "Phase C" `debug_assert` in the dispatch goal, the defer-match and the op-scoped licence;
/// a silent `None` in a callee requirement's substitution) — a debug panic, and in release a
/// wrong provider RUN: MEASURED, a call on a `Buf` deferred to `requires Store[State =
/// Other]`, and another licensed "blind" by an op-scoped `requires Store[State = S]`, each
/// ran `Other`'s provider on the `Buf`.
pub(super) fn spec_param_binding(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    vid: VarId,
) -> Option<Value> {
    let end = sigma_chain_end(kb, subst, vid)?;
    if kb.value_global_var(end).is_some() {
        return Some(leaf_held_as_term(kb, end.clone()));
    }
    // A ground term is what the walk below would hand back.
    if let Value::Term { id, .. } = end {
        if type_value_is_ground(kb, *id) {
            return Some(end.clone());
        }
    }
    let resolved = walk_type_deep_value(kb, subst, end);
    Some(leaf_held_as_term(kb, resolved))
}

/// A type that is a LEAF on another carrier — a variable on the value carrier or as an
/// occurrence, a bare symbol — held as the term it is, so one leaf has one spelling
/// wherever a binding is compared; anything else as it stands.
pub(super) fn leaf_held_as_term(kb: &mut KnowledgeBase, ty: Value) -> Value {
    let var = match &ty {
        Value::Term { .. } => return ty,
        Value::Node(occ) => match occ.as_type() {
            Some(TypeNode::Var(var)) => Some(*var),
            _ => return ty,
        },
        Value::Var(var) => Some(*var),
        _ => None,
    };
    match var {
        // Found before it is interned ([`type_param_var_term`] says why): this is read per
        // call, and interning takes a reference count nothing gives back.
        Some(var) => Value::term(type_param_var_term(kb, var)),
        None if ty.lowers_to_leaf_term() => Value::term(
            kb.alloc_from_value(&ty)
                .expect("lowers_to_leaf_term admits only infallible leaves"),
        ),
        None => ty,
    }
}

/// What σ binds `vid` to, read at the END of its chain of variable links; `None` when
/// `vid` is unbound.
///
/// [`Substitution::resolve_as_value`] is ONE link, and a call's σ routinely binds one
/// variable to another before either reaches a type (`?param := ?T_callee`, `?T_callee :=
/// Int64`): a variable bound to another BOUND variable is an alias, not a binding. The link
/// is followed on every carrier a variable rides ([`KnowledgeBase::value_global_var`]). A
/// chain that ends at an unbound variable ends there, and so does one that comes back to a
/// variable it has passed — a σ is not guaranteed acyclic here, `bind_value` raw-inserts on
/// the unbound path (see [`report_call_solutions`], which performs its own occurs-check for
/// the same reason), which is why this is not [`KnowledgeBase::chase_var`].
///
/// ONLY a variable is a link: a binding to a sort parameter's NAME (`Ref(User.S)`) ends this
/// walk. What a caller makes of the end is its own — [`spec_param_binding`] resolves it
/// through σ, a name through its alias variable included.
pub(super) fn sigma_chain_end<'s>(
    kb: &KnowledgeBase,
    subst: &'s Substitution,
    vid: VarId,
) -> Option<&'s Value> {
    let mut end = subst.resolve_as_value(vid)?;
    let mut passed: SmallVec<[VarId; 4]> = SmallVec::from_elem(vid, 1);
    while let Some(next) = kb.value_global_var(end) {
        if passed.contains(&next) {
            break;
        }
        let Some(bound) = subst.resolve_as_value(next) else {
            break;
        };
        passed.push(next);
        end = bound;
    }
    Some(end)
}

/// WI-20260929-WBHTM — every parameter of `spec_sort` σ binds at a call, keyed by the
/// parameter's declared (qualified) symbol and read through [`spec_param_binding`].
/// The one walk the dispatch goal ([`sort_goal_from_subst`], which re-keys it) and the
/// op-scoped licence's carriers ([`op_requires_covers_call`]) share, so the two cannot
/// disagree about which parameters a call pinned.
pub(super) fn spec_param_bindings(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
) -> SmallVec<[(Symbol, Value); 2]> {
    let mut out: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    for (param, vid) in spec_param_vars(kb, spec_sort) {
        if let Some(value) = spec_param_binding(kb, subst, vid) {
            out.push((param, value));
        }
    }
    out
}

/// Every parameter of `spec_sort`, by its declared (qualified) symbol, with the variable
/// its alias stands at — the variable a call's σ binds it through.
pub(super) fn spec_param_vars(
    kb: &mut KnowledgeBase,
    spec_sort: Symbol,
) -> SmallVec<[(Symbol, VarId); 2]> {
    let spec_qn = kb.qualified_name_of(spec_sort).to_string();
    let mut out: SmallVec<[(Symbol, VarId); 2]> = SmallVec::new();
    for short in kb.type_params_of_sort(spec_sort) {
        let Some(param) = kb.try_resolve_symbol(&format!("{spec_qn}.{short}")) else {
            continue;
        };
        let Some(alias_target) = resolve_sort_alias(kb, param) else {
            continue;
        };
        if let Term::Var(Var::Global(vid)) = kb.get_term(alias_target) {
            out.push((param, *vid));
        }
    }
    out
}

/// Build a `SortGoal` from a per-call substitution at a spec sort,
/// reading each declared spec param via its SortAlias-to-Var. Used by
/// `find_unique_impl_op` (compat wrapper) and by external callers
/// constructing a goal from typer state.
pub fn sort_goal_from_subst(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
    carrier: Option<GoalCarrier>,
) -> SortGoal {
    let spec_qn = kb.qualified_name_of(spec_sort).to_string();
    // WI-361: a binding value is already canonical (`Ref(S)` / `Fn{S, named}`) — no
    // `parameterized(base, bindings)` wrapper left to unwrap. Keyed by the parameter's short
    // name where that is registered, else its qualified form — [`spec_param_key`], the one
    // owner of the key spelling every goal producer uses.
    let bindings: SmallVec<[(Symbol, Value); 2]> = spec_param_bindings(kb, subst, spec_sort)
        .into_iter()
        .map(|(param, value)| {
            let key = spec_param_key(kb, &spec_qn, kb.local_name_of(param), param);
            (key, value)
        })
        .collect();
    // WI-20260828-EKWDC — THE CARRIER'S ARGUMENTS ARE RESOLVED HERE, WITH THE BINDINGS,
    // and that is the whole reason this walk is not left at the capture site. A binding
    // above is read out of σ at THIS moment; a carrier argument was read off the receiver
    // argument's `TypeResult.ty` back in [`receiver_carrier`], some 250 lines and one
    // `bind_spec_params_from_carrier` earlier, so a parameter σ pinned in between would
    // reach the provider's sub-goals as a bare variable. An under-constrained sub-goal
    // does not build a WRONG dictionary — `dispatch_values_match` refuses a variable
    // against a concrete candidate (WI-824) — but it does turn a resolvable goal into a
    // refusal, which is the defect this ticket is about, one substitution later.
    //
    // `ground = true`, matching [`resolve_type_deep_value`]: this is a call-site resolve
    // point, the same one `resolved_ret` is walked at.
    let carrier = carrier.map(|c| GoalCarrier {
        sort: c.sort,
        args: c
            .args
            .iter()
            .map(|(k, v)| (*k, resolve_type_deep_value(kb, subst, v)))
            .collect(),
        at_slot: c.at_slot,
    });
    SortGoal {
        spec_sort,
        bindings,
        carrier,
        left_open: SmallVec::new(),
    }
}

/// WI-350 — classify a spec op's receiver at a call site to drive
/// carrier-aware dispatch. Finds the op's *self-receiver* parameter — the
/// first one declared with the spec sort itself (`head(s: Stream)`; vs
/// `PartialEq.eq(a: T, b: T)`, whose params are typed with the spec's type-
/// parameter `T`) — and reads that argument's inferred base sort.
///
/// - No self-receiver parameter ⇒ [`ReceiverCarrier::NotApplicable`]: the
///   carrier is a type-parameter binding, already pinned by the subst.
/// - Receiver's base sort is the spec sort (`s : Stream[T]`), or is ITSELF an
///   abstract-interface spec (WI-601 — a `FiniteStream`-typed value against a
///   bare `Stream` op: no own constructors, but provided), or its type is
///   unresolved ⇒ [`ReceiverCarrier::Abstract`]: no concrete impl is pinnable.
/// - Receiver's base sort is a concrete carrier (`s : List[Int]` → `List`)
///   ⇒ [`ReceiverCarrier::Concrete`].
pub(super) fn receiver_carrier(
    kb: &mut KnowledgeBase,
    op: &OperationInfoFull,
    spec_sort: Symbol,
    pos_params: &[Option<usize>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
) -> ReceiverCarrier {
    let Some(idx) = self_receiver_param_index(kb, &op.params, spec_sort) else {
        return ReceiverCarrier::NotApplicable;
    };
    // The argument the call binds to it, positional or named ([`bound_arg`]).
    let arg_ty: Option<Value> = supplied_arg_type(
        kb,
        &op.params,
        pos_params,
        idx,
        pos_results,
        named_args,
        named_results,
    );
    // WI-20260828-EKWDC: the receiver's TYPE rides beside its carrier, because the `Concrete`
    // arm needs both — its own type ARGUMENTS read off the very value the carrier was read from.
    match arg_ty {
        Some(ty) => match concrete_receiver_carrier(kb, spec_sort, &ty) {
            Some(sort) => ReceiverCarrier::Concrete(GoalCarrier {
                sort,
                args: receiver_type_args(kb, &ty),
                at_slot: false,
            }),
            None => ReceiverCarrier::Abstract,
        },
        None => ReceiverCarrier::Abstract,
    }
}

/// The CONCRETE carrier a self-receiver spec operation's receiver of type `recv_ty` pins — its
/// canonical base sort — or `None` where no concrete impl is pinnable: the base is the spec sort
/// itself (an abstract spec value), an abstract-interface spec, or no sort. The one
/// classification of a receiver, read by the call ([`receiver_carrier`]) and by its callback
/// hints ([`bind_self_receiver_params_for_hint`]) alike, so the two cannot disagree about
/// whether a receiver binds the spec's parameters.
///
/// Canonical, so the candidate filter (which canonicalizes `impl_sort`) compares like-for-like.
///
/// WI-601: a receiver whose static carrier is ANOTHER abstract spec — a `FiniteStream`-typed
/// value against a bare `Stream` op (`FiniteStream` provides `Stream` yet has no representation
/// of its own) — is NOT a pinnable concrete impl. Resolving it concretely picks `FiniteStream`'s
/// `provides Stream → Stream requires EffectsRuntime[E]`, unsatisfiable at the abstract access
/// row `E` → a spurious `DispatchNoMatch` / `MissingRequiresForSpecOp`. It classifies
/// abstract, and the call runs on the instance the value is (proposal 073 §2), as the
/// carrier-param path does via `carrier_is_abstract_spec` (WI-598) — funnelling both
/// dispatch shapes through the one notion.
/// Concrete carriers (`List`/`Map` — they HAVE constructors, so `carrier_is_abstract_spec` is
/// false) dispatch as before.
pub(super) fn concrete_receiver_carrier(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    recv_ty: &Value,
) -> Option<Symbol> {
    let base = carrier_sort_of_value(kb, recv_ty)?;
    // A VARIANT'S CARRIER IS ITS SORT: a receiver typed `Box.mk[V = Int64]` is a `Box`, and
    // a call of `Box`'s own operation on it is a call at `Box` — not at a carrier `mk` that
    // would have to provide `Box`. Read as the constructor, `Box.unbox(x)` over
    // `unbox(b: Self)` was refused, "Box.unbox.dispatch: … no impl provides Box" (MEASURED).
    let base = kb.type_arg_owner(base).unwrap_or(base);
    (kb.canonical_sort_sym(base) != kb.canonical_sort_sym(spec_sort)
        && !carrier_is_abstract_spec(kb, base))
    .then(|| kb.canonical_sort_sym(base))
}

/// WI-20260828-EKWDC — the type ARGUMENTS a receiver's own type writes at its carrier
/// sort, each on the carrier it rides, as a [`GoalCarrier`] carries them.
///
/// [`parametric_view_parts`] AND NOT [`extract_type`], for the reason
/// [`carrier_arg_impl_subst`] gives about the rule itself: that is the reader the provider
/// matcher asks this same question through ([`parametric_view_parts`]), so "what are this
/// instance's type arguments" has one owner across the routes to a receiver.
///
/// AND IT IS NOT A HOT PATH, which a review raised as a cost and a measurement settled
/// the other way: **4 calls per full stdlib load** (counted, plus a source making one
/// such call of its own). `receiver_carrier` reaches here only from its `Concrete` arm,
/// and a self-receiver spec op on a STATICALLY CONCRETE carrier is the rare shape — every
/// `Stream.splitFirst` over a `Stream`-typed value classifies `Abstract` first and never
/// arrives. Timed as well, paired and alternating both arms in ONE process (min of 9,
/// warmup dropped, debug): the distributions overlap completely and the arm that BUILDS
/// the arguments had the lower minimum, i.e. the difference is under this box's noise
/// floor for one unchanged binary. Two of the four `receiver_carrier` call sites keep
/// only `.sort`; deferring the walk for them would buy 2 SmallVec clones per load and
/// cost a second spelling of this question. (That count and timing were taken while the
/// arguments were read as terms.)
///
/// EMPTY for a bare sort reference (`s : List`, nothing written) and for any type that is
/// not an application, which is the honest answer: the receiver said nothing about the
/// carrier's parameters, so nothing is added to what the provision head already pinned.
///
/// A TYPE ON ANOTHER CARRIER — an occurrence (a receiver whose type holds a value,
/// `Pairer[Src = Heavy, Out = Int64, N = 3]`, WI-477) or the entity spine `fn_value` builds
/// when a return type is instantiated around one (`mkp[S](s: S) -> Pairer[Src = S, …]` at an
/// `S` holding a value) — is read through the view like any other, each argument on the
/// carrier it rides, as the goal's own bindings are ([`spec_param_binding`]). It was EMPTY
/// once, which asked the carrier's `requires` in its declaration scope and refused the call
/// naming `Tagger[T = Pairer.Src]` where the ground twin ran (MEASURED on both carriers; on
/// the entity, even an argument that was a plain term was lost with the rest), and then
/// read LOWERED to a term while a goal's carrier held `TermId`s.
pub(super) fn receiver_type_args(
    kb: &mut KnowledgeBase,
    ty: &Value,
) -> SmallVec<[(Symbol, Value); 2]> {
    parametric_view_parts(kb, ty)
        .map(|(_, args)| args)
        .unwrap_or_default()
}

/// WI-350 — index of a spec op's *self-receiver* parameter: the first one
/// declared with the spec sort itself (`head(s: Stream)`), as opposed to a
/// type-parameter-carrier parameter (`PartialEq.eq(a: T, b: T)`, whose type is the
/// spec's own type-parameter). `None` when the op has no self-receiver
/// parameter. Shared by the typer's [`receiver_carrier`] and the
/// interpreter's value-directed dispatch so the two never disagree about
/// which argument names the carrier. Compares canonical sort symbols (the
/// same logical sort may be interned under several `Symbol`s).
pub(crate) fn self_receiver_param_index(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    spec_sort: Symbol,
) -> Option<usize> {
    let spec_canon = kb.canonical_sort_sym(spec_sort);
    params.iter().position(|(_, pty)| {
        // WI-341 Stage A: carrier-agnostic. A `Value::Node` (denoted-bearing
        // callback) param type is never a spec carrier sort → `None`.
        carrier_sort_of_value(kb, pty).map(|s| kb.canonical_sort_sym(s)) == Some(spec_canon)
    })
}

/// WI-350 — the base sort symbol of a value standing in *type* position
/// (an argument's inferred `TypeResult.ty`). WI-477: read carrier-agnostically
/// through `sort_functor_of_view` — an occurrence-primary type result is a
/// `Value::Node`, and `.as_term()` would drop it; a structural carrier (arrow /
/// effect-row / denoted) has no sort head and yields `None` here, as before.
pub(super) fn carrier_sort_of_value(kb: &KnowledgeBase, v: &Value) -> Option<Symbol> {
    sort_functor_of_view(kb, v)
}

/// WI-424 — the canonical param `VarId` a declared parameter type stands for:
/// either the alias var directly (`Term::Var(Global)`) or a `Ref`/`Ident` to a
/// sort type-param resolved through its `SortAlias` — the form a signature
/// stores (`c: C` is `Ref(S.C)`, exactly as `effects E` is `Ref(S.E)`).
///
/// The carrier-grounding dual of [`sigma_class`]: both name a type-param's
/// canonical VarId, but this stays structural (no substitution chase, no rigid
/// bridge — its callers compare against static `Var::Global` spec-params) and is
/// carrier-agnostic over `&Value` (a `Value::Node` param type, WI-477), where
/// σ-class chases a `TermId` under σ. The shared alias resolution is
/// [`type_param_global_var`].
pub(super) fn declared_type_param_vid(kb: &KnowledgeBase, pty: &Value) -> Option<VarId> {
    if let Some(v) = resolved_var(kb, pty) {
        return Some(v);
    }
    // WI-477: read the head carrier-agnostically — a sort type-param ref (`c: C`
    // ⇒ `Ref(S.C)`) reads as a NULLARY head whether the param type rides as a
    // `TermId` or a `Value::Node`; a structural carrier (arrow/row) has arguments,
    // so the arity pin keeps it at `None`, as before.
    //
    // WI-20260902-CZJ2N: `pos_arity: 0, named_arity: 0` is what the retired
    // `ViewHead::Ref` variant used to carry. Without the pin this would read the
    // BASE of `List[T = Int]` as a type param.
    match pty.head(kb) {
        ViewHead::Ident(s) => type_param_global_var(kb, s),
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        } => type_param_global_var(kb, s),
        _ => None,
    }
}

/// WI-20261122-CXR5B — the type-var a declared parameter type TAKES A VALUE OF: a bare one
/// ([`declared_type_param_vid`], `c: C`), or one heading an application (`m: M[A]`, a
/// higher-kinded type-var). What [`spec_carrier_param`] asks of each operation's parameters
/// (the operation carrier of `docs/design/spec-carrier-set.md` §1 mentions a type-var
/// "directly or inside an application").
///
/// [`declared_type_param_vid`] keeps its arity pin for its other readers, which ask whether a
/// parameter IS a type-var (the receiver at it, a field's shape). Read through it here, `Monad`
/// (`flatMap(m: M[A], …)`) took no type-var, so a provision binding `M` to another sort was no
/// witness, and `BoxM provides Monad[M = Box]` was refused at its call (c1, MEASURED).
pub(super) fn declared_type_param_head_vid(kb: &KnowledgeBase, pty: &Value) -> Option<VarId> {
    declared_type_param_vid(kb, pty).or_else(|| match pty.head(kb) {
        ViewHead::Functor { functor: s, .. } => type_param_global_var(kb, s),
        _ => None,
    })
}

/// WI-424 — the gate distinguishing a spec's CARRIER param from an
/// element-like param: does `carrier_sym`'s provision of `spec_sort` bind the
/// spec param whose canonical var is `pvid` to an application of the carrier
/// itself (`provides Iterable[C = List[T], …]` ⇒ true for `C`'s vid with
/// carrier `List`; false for `Element`'s)? Shared by the typer's
/// [`carrier_param_receiver`] and eval's [`carrier_param_receiver_for_values`]
/// so the two classifications cannot disagree about which argument names the
/// carrier. The binding value is the plain application (`List[T = T]`, WI-600) or a
/// bare `Ref(List)`; `provides_spec_base_sym` reads its head either way (its `SortView`
/// unwrap serves the OUTER spec — no binding rides one, WI-20260929-AAQT5).
pub(super) fn provision_binds_param_to_carrier(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    pvid: VarId,
    carrier_sym: Symbol,
) -> Option<SmallVec<[(Symbol, Value); 2]>> {
    provision_binds_param_to_carrier_read(kb, spec_sort, pvid, carrier_sym, WitnessRead::AtDispatchParam)
}

/// Where [`provision_binds_param_to_carrier_read`] reads whether a provision is a WITNESS at the
/// carrier.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum WitnessRead {
    /// At the spec's single carrier parameter ([`witness_dispatch_carrier`]), as dispatch reads
    /// it: what every call taking a value there classifies by.
    AtDispatchParam,
    /// At the parameter asked about: the provider is not the carrier, and the provision binds
    /// that parameter to it. WI-20261122-CXR5B — for an operation that takes NO value at the
    /// dispatch parameter (`get(c: A) -> B` beside `op(c: A, x: B)`, with `B` declared first),
    /// so the type-var it does take is what the call fixes (decision 1).
    AtAskedParam,
}

/// [`provision_binds_param_to_carrier`], reading the witness where `read` says.
pub(super) fn provision_binds_param_to_carrier_read(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    pvid: VarId,
    carrier_sym: Symbol,
    read: WitnessRead,
) -> Option<SmallVec<[(Symbol, Value); 2]>> {
    let carrier_canon = kb.canonical_sort_sym(carrier_sym);
    let binds_pvid_to_carrier = |view: &SmallVec<[(Symbol, Value); 2]>| {
        view_binds_param_to_sort(kb, spec_sort, pvid, carrier_sym, view)
    };
    // Primary: the carrier-keyed provision (`sort_ref == carrier`) — a fact whose
    // derived carrier IS the value's sort, or a normal provider whose own sort IS
    // the carrier. Unchanged hot path (Iterable.iterator on a List, Eq on Int64).
    if let Some(view) = provider_spec_view_bindings(kb, carrier_sym, spec_sort) {
        if binds_pvid_to_carrier(&view) {
            return Some(view);
        }
    }
    // WI-450: a WITNESS provision (`sort_ref != carrier`) of `spec_sort` that binds
    // this param to the carrier — `sort TagCombiner provides Combiner[T = Tag]`
    // classifies a `T`-typed arg valued `Tag` as the carrier param even though the
    // provider sort is `TagCombiner`, not `Tag`.
    //
    // WI-842 (058 §4.9): ANY witnessing provision answers, so this SEARCHES the
    // witnesses rather than taking the first one. The question here is EXISTENCE —
    // does this argument position name the carrier? — and an existence read stays
    // boolean under coexistence: every provision of `spec_sort` AT this carrier binds
    // the carrier param to it identically, that being what makes it a provision for
    // this carrier at all. Taking "the first witness" also answered `None` when the
    // first bound no matching param and a second did.
    provides_rows_of_spec(kb, spec_sort)
        .filter(|row| match read {
            WitnessRead::AtDispatchParam => {
                witness_dispatch_carrier(kb, spec_sort, row.provider, &row.spec_view) == Some(carrier_canon)
            }
            WitnessRead::AtAskedParam => kb.canonical_sort_sym(row.provider) != carrier_canon,
        })
        .map(|row| row.bindings(kb))
        .find(|view| binds_pvid_to_carrier(view))
}

/// The provisions of `spec_sort` at `carrier_sym` — those that bind the carrier parameter
/// `pvid` to it, the carrier's own and a witness's — each with its provider and bindings.
pub(super) fn provisions_at_carrier(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    pvid: VarId,
    carrier_sym: Symbol,
) -> Vec<(Symbol, SmallVec<[(Symbol, Value); 2]>)> {
    let carrier_canon = kb.canonical_sort_sym(carrier_sym);
    // WI-20261122-CXR5B — a witness read where the classification read it
    // ([`carrier_param_receiver`]'s `WitnessRead`): at the dispatch parameter where the asked
    // parameter is it, and otherwise at the asked one. Read at the dispatch parameter alone, two
    // witnesses at `A = Foo` that bind `B` apart, asked at `A` with `B` declared first, were no
    // provisions here, and the call took the one the classification found: `Sp.get(foo)`
    // answered `W1`'s 5 where it leaves `B` open (MEASURED, the step's order-swap sweep).
    let at_dispatch = spec_carrier_param(kb, spec_sort)
        .and_then(|p| type_param_vid_in_sort(kb, spec_sort, p))
        .is_some_and(|v| v == pvid);
    provides_rows_of_spec(kb, spec_sort)
        .filter(|row| {
            kb.canonical_sort_sym(row.provider) == carrier_canon
                || if at_dispatch {
                    witness_dispatch_carrier(kb, spec_sort, row.provider, &row.spec_view) == Some(carrier_canon)
                } else {
                    true
                }
        })
        .map(|row| (row.provider, row.bindings(kb)))
        .filter(|(_, view)| view_binds_param_to_sort(kb, spec_sort, pvid, carrier_sym, view))
        .collect()
}

/// The providers of `at_carrier` ([`provisions_at_carrier`]) that bind some parameter other
/// than the carrier `pvid`, one `open_at` admits, to different types. `open_at` is the call's question: a
/// parameter it leaves open with nothing at the call to fix it. Empty where fewer than two
/// such provisions disagree.
///
/// The requested instance holds such a parameter as a rigid variable (it must conform to a
/// provision for every type the parameter could be), so two provisions that fix it apart
/// leave the call naming neither. Read from the first, `Conv.tag("km")` over `Conv`'s
/// carrier `B` took `Meters`' `A` beside `Feet`'s, both at `B = String`, and answered
/// `Meters`' member.
pub(super) fn providers_apart_at_carrier(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    pvid: VarId,
    at_carrier: &[(Symbol, SmallVec<[(Symbol, Value); 2]>)],
    open_at: &dyn Fn(Symbol) -> bool,
) -> SmallVec<[Symbol; 2]> {
    let binding_of = |view: &SmallVec<[(Symbol, Value); 2]>, param: Symbol| {
        view.iter()
            .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == short_name_of(kb.local_name_of(param)))
            .map(|(_, v)| v.clone())
    };
    let apart = sort_type_params_as_pairs(kb, spec_sort)
        .iter()
        .map(|(param, _)| *param)
        .filter(|param| type_param_vid_in_sort(kb, spec_sort, *param) != Some(pvid) && open_at(*param))
        .any(|param| {
            let mut bindings = at_carrier.iter().map(|(_, view)| binding_of(view, param));
            let Some(first) = bindings.next() else {
                return false;
            };
            bindings.any(|b| match (&first, &b) {
                (Some(a), Some(b)) => !views_structurally_equal(kb, a, b),
                (None, None) => false,
                _ => true,
            })
        });
    if !apart {
        return SmallVec::new();
    }
    let mut providers: SmallVec<[Symbol; 2]> = SmallVec::new();
    for (provider, _) in at_carrier {
        if !providers.iter().any(|p| same_sort_canonical(kb, *p, *provider)) {
            providers.push(*provider);
        }
    }
    providers
}

/// WI-20261122-CXR5B (decision 1 of `docs/design/spec-carrier-set.md`, §5.4) — which
/// provision at the receiver's carrier a call reads what it leaves free off, once its
/// arguments are unified.
///
/// [`carrier_param_receiver`] classifies the receiver by the FIRST provision at its carrier,
/// in declaration order, and the late ground bind read that provision's bindings into every
/// type-var still free. With two provisions at `C = Foo` that differ in `Elem` (`first(c: C)
/// -> Elem`), the one declared first answered, whatever the call wrote: MEASURED, b5–b8 —
/// `to_string(Coll.first(foo))` answered `W1`'s 1 or was refused "expected Int64, got String"
/// by which witness was declared first, a bracket naming `W1` was refused against `W2`'s
/// bindings (d7), and `let x = Coll.first(foo)` ran with `W1`'s `Elem`.
///
/// What the call fixes chooses among them, in order, each narrowing only where it leaves a
/// provision standing (where it would leave none, a later check refuses the call with its own
/// message): a bracket naming a provider (`Coll.first[Coll = W1](foo)`); what `σ` already
/// holds — the arguments, and a bracket on the receiver (`Coll[Elem = Int64].first(foo)`);
/// and the type expected AT the call, read off the operation's result in a scratch `σ`, so a
/// single provision's binding still wins over the caller's claim, as the late bind's own note
/// requires. What the call still leaves free is read off the provisions standing, and where
/// two give it different types the call is refused, as `Conv.tag("km")` is for a type-var its
/// signature does not mention ([`providers_apart_at_carrier`]) — unless the bracket names the
/// provider or a `requires` in scope supplies the instance.
///
/// Compared where both bindings are GROUND: a provision binding a type-var to a type
/// parameter of its provider (`AnyC provides Coll[C = Foo, Elem = E]`) is at every type there,
/// and is neither narrowed away nor counted as disagreeing.
pub(super) fn select_provision_at_carrier(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    call: &CarrierCall<'_>,
) -> Result<SmallVec<[(Symbol, Value); 2]>, TypeError> {
    let (spec_sort, pvid, carrier_sym) = (call.spec_sort, call.carrier_pvid, call.carrier_sym);
    let mut standing = call.at_carrier.to_vec();
    if standing.len() < 2 {
        return Ok(call.view.clone());
    }
    let mut withheld: SmallVec<[Symbol; 2]> = SmallVec::new();
    let narrow = |standing: &mut Vec<(Symbol, SmallVec<[(Symbol, Value); 2]>)>,
                  keep: &dyn Fn(&(Symbol, SmallVec<[(Symbol, Value); 2]>)) -> bool| {
        if standing.iter().any(keep) {
            standing.retain(|row| keep(row));
        }
    };
    let named = pinned_witness_for(kb, call.selections, spec_sort).map(|w| kb.canonical_sort_sym(w));
    if let Some(w) = named {
        narrow(&mut standing, &|(p, _)| kb.canonical_sort_sym(*p) == w);
    }
    // The spec's type-vars other than the carrier's, each with its variable in `σ`.
    let params: SmallVec<[(Symbol, VarId); 2]> = sort_type_params_as_pairs(kb, spec_sort)
        .iter()
        .filter_map(|(p, _)| Some((*p, type_param_vid_in_sort(kb, spec_sort, *p)?)))
        .filter(|(_, vid)| *vid != pvid)
        .collect();
    let ground_in = |kb: &mut KnowledgeBase, s: &Substitution, vid: VarId| {
        spec_param_binding(kb, s, vid).filter(|b| type_is_ground(kb, b))
    };
    let mut fixed: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    for &(p, vid) in &params {
        if let Some(b) = ground_in(kb, subst, vid) {
            fixed.push((p, b));
        }
    }
    let agrees = |kb: &mut KnowledgeBase, view: &SmallVec<[(Symbol, Value); 2]>, at: &[(Symbol, Value)]| {
        at.iter().all(|(p, b)| match binding_named(kb, view, *p) {
            Some(v) if type_is_ground(kb, &v) => ground_types_equal(kb, &v, b),
            _ => true,
        })
    };
    let keep: Vec<bool> = standing.iter().map(|(_, view)| agrees(kb, view, &fixed)).collect();
    narrow_by(&mut standing, keep);
    if let Some(exp) = call.expected {
        let exp = expand_sorts_deep(kb, exp, SlotVar::Flexible);
        let mut scratch = subst.clone();
        unify_types(kb, &mut scratch, call.result, &exp);
        let mut expected_fixes: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
        for &(p, vid) in &params {
            if fixed.iter().any(|(q, _)| *q == p) {
                continue;
            }
            if let Some(b) = ground_in(kb, &scratch, vid) {
                expected_fixes.push((p, b));
            }
        }
        let keep: Vec<bool> = standing.iter().map(|(_, view)| agrees(kb, view, &expected_fixes)).collect();
        // Where the type expected contradicts every provision standing — a bracket naming a
        // provider at `T = String` in a call expected at `Int64` — it still fixes what it
        // fixes: those type-vars are not read off a provision, the expected type binds them,
        // and the selection's own check refuses the call AT the call, naming the pin
        // (WI-20261003-FFY4R). Read off the named provider, the call was refused at its
        // caller's return instead.
        if !keep.iter().any(|k| *k) {
            withheld.extend(expected_fixes.iter().map(|(p, _)| *p));
        }
        narrow_by(&mut standing, keep);
        fixed.extend(expected_fixes);
    }
    // What the call leaves free, and the provisions standing give different ground types.
    let mut open: SmallVec<[Symbol; 2]> = SmallVec::new();
    for &(p, _) in &params {
        if fixed.iter().any(|(q, _)| *q == p) {
            continue;
        }
        let grounds: Vec<Value> = standing
            .iter()
            .filter_map(|(_, view)| binding_named(kb, view, p).filter(|v| type_is_ground(kb, v)))
            .collect();
        if grounds.windows(2).any(|w| !ground_types_equal(kb, &w[0], &w[1])) {
            open.push(p);
        }
    }
    // A bracket naming a provider fixes its provisions (§5.4), and covers the call when they
    // agree on what it leaves free. Two of its own that disagree there are refused as two
    // providers' are: one provider writing `Coll[C = Foo, Elem = Int64]` and `Coll[C = Foo,
    // Elem = String]`, named by `Coll.first[Coll = WB](foo)` with nothing expected
    // (WI-20261122-CXR5B, d5 of `docs/design/spec-carrier-set.md`) — it ran the first written.
    // A named provider that is not among them is the pin's own refusal, which names it.
    let named_stands = named.is_some_and(|w| standing.iter().any(|(p, _)| kb.canonical_sort_sym(*p) == w));
    let covered = (named.is_some() && !named_stands)
        || env.enclosing_requires().iter().any(|r| {
            same_sort_canonical(kb, r.required_sort, spec_sort)
                && view_binds_param_to_sort(kb, spec_sort, pvid, carrier_sym, &spec_view_bindings_value(kb, &r.spec))
        })
        || op_requires_covers_call(kb, env, subst, spec_sort);
    if !open.is_empty() && !covered {
        let mut providers: SmallVec<[Symbol; 2]> = SmallVec::new();
        for (provider, _) in &standing {
            if !providers.iter().any(|p| same_sort_canonical(kb, *p, *provider)) {
                providers.push(*provider);
            }
        }
        return Err(parameter_named_apart(kb, env, call, &open, providers));
    }
    // One provision standing is read whole. Several are read for every type-var any of them
    // writes ground — which, past the refusal above, they write alike — whether the call
    // excluded some or none. Read off one of them alone, what it left out stayed out of the
    // goal, and a goal that leaves a type-var out answers no row writing it
    // ([`candidates_at`]'s omission rule): the first declared answered where it left it out,
    // the other where it wrote it. Read as the union, two provisions of one provider writing
    // different type-vars (`Desc[T = Leaf, A = Int64]` beside `Desc[T = Leaf, B = Int64]`) stay
    // the tie they are, as the carrier's own view of them read them (MEASURED: read where they
    // all write alike, the goal left both out and no row answered).
    let unwithheld = |kb: &KnowledgeBase, view: SmallVec<[(Symbol, Value); 2]>| -> SmallVec<[(Symbol, Value); 2]> {
        view.into_iter()
            .filter(|(k, _)| {
                !withheld.iter().any(|p| short_name_of(kb.local_name_of(*p)) == short_name_of(kb.local_name_of(*k)))
            })
            .collect()
    };
    if standing.len() == 1 {
        let view = standing.swap_remove(0).1;
        return Ok(unwithheld(kb, view));
    }
    let mut written: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    for (_, view) in &standing {
        for (key, value) in view {
            let label = short_name_of(kb.local_name_of(*key)).to_owned();
            if !type_is_ground(kb, value)
                || written.iter().any(|(k, _)| short_name_of(kb.local_name_of(*k)) == label)
            {
                continue;
            }
            written.push((*key, value.clone()));
        }
    }
    Ok(unwithheld(kb, written))
}

/// WI-20261122-CXR5B — `view`, the provision the receiver's classification read, without each
/// type-var other than the carrier's that the provisions standing at the carrier (`at_carrier`)
/// write apart: ground in two of them, and not one type. What the call leaves for the
/// provisions to say is read off the one the selection keeps ([`select_provision_at_carrier`]),
/// once the arguments have fixed what they fix. With one provision standing, `view` whole.
pub(super) fn written_alike_at_carrier(
    kb: &mut KnowledgeBase,
    spec_sort: Symbol,
    carrier_pvid: VarId,
    view: &SmallVec<[(Symbol, Value); 2]>,
    at_carrier: &[(Symbol, SmallVec<[(Symbol, Value); 2]>)],
) -> SmallVec<[(Symbol, Value); 2]> {
    if at_carrier.len() < 2 {
        return view.clone();
    }
    let mut kept: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    for (param, value) in view {
        if type_param_vid_in_sort(kb, spec_sort, *param) != Some(carrier_pvid) {
            let grounds: Vec<Value> = at_carrier
                .iter()
                .filter_map(|(_, other)| binding_named(kb, other, *param).filter(|v| type_is_ground(kb, v)))
                .collect();
            if grounds.windows(2).any(|w| !ground_types_equal(kb, &w[0], &w[1])) {
                continue;
            }
        }
        kept.push((*param, value.clone()));
    }
    kept
}

/// WI-20261122-CXR5B (decision 1 of `docs/design/spec-carrier-set.md`) — a call of `spec_sort`'s
/// operation whose type-vars it holds no SORT carrier at, and one of them a tuple or an arrow:
/// what it leaves free is read off the provisions at what it fixes. The sort readers do this at
/// the carrier ([`select_provision_at_carrier`] over [`provisions_at_carrier`]); a carrier that is
/// no sort has no provisions filed at it, so `Ap.only(lambda (x: Int64) -> x + 1)` beside `W
/// provides Ap[F = (Int64) -> Int64, R = Foo]` left `R` out of its goal and answered no
/// provision, and `Ap.run(lambda x -> 1, foo)` was refused with `F` declared first and answered
/// with `R` first. A provision stands where every type-var the call holds unifies with its
/// binding there; the type-vars the call leaves unground are bound from it where every one
/// standing writes them alike, and refused (`ParameterNamedApart`) where they do not. A spec
/// with no provision standing, or one whose binding is no ground type, is left to the readers
/// after (the former's own refusal names it).
pub(super) fn read_provisions_at_former_call(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    spec_sort: Symbol,
    fn_sym: Symbol,
    span: Option<Span>,
) -> Result<(), TypeError> {
    let tvs: SmallVec<[(Symbol, VarId); 2]> = sort_type_params_as_pairs(kb, spec_sort)
        .iter()
        .filter_map(|(p, _)| Some((*p, type_param_vid_in_sort(kb, spec_sort, *p)?)))
        .collect();
    let held: SmallVec<[(Symbol, VarId, Option<Value>); 2]> =
        tvs.iter().map(|&(p, vid)| (p, vid, spec_param_binding(kb, subst, vid))).collect();
    if !held.iter().any(|(_, _, b)| b.as_ref().is_some_and(|b| is_structural_former(kb, b))) {
        return Ok(());
    }
    let mut standing: Vec<(Symbol, SmallVec<[(Symbol, Value); 2]>)> = Vec::new();
    let rows: Vec<ProvidesRow> = provides_rows_of_spec(kb, spec_sort).collect();
    for row in rows {
        if is_conversion_row(kb, &row) {
            continue;
        }
        let view = row.bindings(kb);
        let mut scratch = subst.clone();
        let meets = held.iter().all(|(p, _, b)| match (b, binding_named(kb, &view, *p)) {
            (Some(b), Some(v)) => unify_types(kb, &mut scratch, b, &v),
            _ => true,
        });
        if meets {
            standing.push((row.provider, view));
        }
    }
    if standing.is_empty() {
        return Ok(());
    }
    let mut open: Vec<String> = Vec::new();
    let mut reads: SmallVec<[(VarId, Option<Value>, Value); 2]> = SmallVec::new();
    for (p, vid, b) in &held {
        if b.as_ref().is_some_and(|b| type_is_ground(kb, b)) {
            continue;
        }
        let written: Vec<Value> = standing.iter().filter_map(|(_, view)| binding_named(kb, view, *p)).collect();
        let Some(first) = written.first().cloned() else {
            continue;
        };
        // A binding over its provider's own parameters is that provider's instance, which this
        // reading does not open: a type-var it would have to bind from one is left to the
        // readers after. (A generic provision that does not meet the call is no candidate, and
        // one that meets it at ground bindings is read as any other — found by /code-review: a
        // generic provision of the spec anywhere gave the reading up.)
        if written.iter().any(|w| !type_is_ground(kb, w)) {
            return Ok(());
        }
        if written.len() < standing.len() || written.iter().any(|w| !ground_types_equal(kb, w, &first)) {
            open.push(short_name_of(kb.local_name_of(*p)).to_owned());
            continue;
        }
        reads.push((*vid, b.clone(), first));
    }
    if !open.is_empty() {
        let mut providers: SmallVec<[Symbol; 2]> = SmallVec::new();
        for (provider, _) in &standing {
            if !providers.iter().any(|q| same_sort_canonical(kb, *q, *provider)) {
                providers.push(*provider);
            }
        }
        let suggestion = format!(
            "{}[{}].{}(…)",
            kb.qualified_name_of(spec_sort),
            open.iter().map(|p| format!("{p} = …")).collect::<Vec<_>>().join(", "),
            kb.local_name_of(fn_sym)
        );
        return Err(TypeError::ParameterNamedApart { span, op: fn_sym, spec: spec_sort, open, providers, suggestion });
    }
    for (vid, held, value) in reads {
        match held {
            Some(held) => {
                unify_types(kb, subst, &held, &value);
            }
            None if !occurs_in_view(kb, vid, &value) => subst.bind_value(kb, vid, value),
            None => {}
        }
    }
    Ok(())
}

/// A call [`select_provision_at_carrier`] is asked about: the receiver's classification
/// ([`carrier_param_receiver`]), what the call wrote, and its result.
pub(super) struct CarrierCall<'a> {
    pub(super) spec_sort: Symbol,
    pub(super) carrier_sym: Symbol,
    pub(super) carrier_pvid: VarId,
    /// The provision the classification read.
    pub(super) view: &'a SmallVec<[(Symbol, Value); 2]>,
    /// Every provision at the carrier ([`provisions_at_carrier`]), as the call already read
    /// them for its first check — asked once per call, on the per-call path.
    pub(super) at_carrier: &'a [(Symbol, SmallVec<[(Symbol, Value); 2]>)],
    pub(super) selections: &'a [InstanceSelection],
    pub(super) expected: Option<&'a Value>,
    /// The operation's result type, in this call's `σ`.
    pub(super) result: &'a Value,
    pub(super) fn_sym: Symbol,
    pub(super) span: Option<Span>,
}

/// WI-20261122-CXR5B (§5.4's second amendment) — does the call's own reading of `spec_sort`
/// contradict the type expected at its `Self` result, read at `provider`? The call's bindings
/// of the spec are read through the provider's provision (`Ones provides Src[T = T]`: `Src.T`
/// is `Ones.T`), and each provider type-var the expected type writes must be the type the call
/// fixed there. `Some(the call's result)` where one is not — `let o: Ones[T = String] =
/// Src.make[T = Int64]()` — so the call is refused at its return rather than typed as the
/// expected type it contradicts.
pub(super) fn self_result_contradicts_expected(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
    provider: Symbol,
    expected: &Value,
    result: &Value,
) -> Option<Value> {
    let mut visited: SmallVec<[Symbol; 8]> = SmallVec::new();
    let view = transitive_provider_spec_view_bindings(kb, provider, spec_sort, &mut visited)?;
    let written = receiver_type_args(kb, expected);
    for (spec_param, bound) in &view {
        let Some(param) = view_ref_symbol(kb, bound) else {
            continue;
        };
        if type_param_vid_in_sort(kb, provider, param).is_none() {
            continue;
        }
        let Some(spec_vid) = type_param_vid_in_sort(kb, spec_sort, *spec_param) else {
            continue;
        };
        let Some(called) = spec_param_binding(kb, subst, spec_vid).filter(|b| type_is_ground(kb, b)) else {
            continue;
        };
        let Some(expected_at) = binding_named(kb, &written, param).filter(|b| type_is_ground(kb, b)) else {
            continue;
        };
        if !ground_types_equal(kb, &called, &expected_at) {
            return Some(walk_type_deep_value(kb, subst, result));
        }
    }
    None
}

/// `standing` without the rows `keep` marks false, where that leaves one.
fn narrow_by(standing: &mut Vec<(Symbol, SmallVec<[(Symbol, Value); 2]>)>, keep: Vec<bool>) {
    if keep.iter().any(|k| *k) {
        let mut at = keep.into_iter();
        standing.retain(|_| at.next().unwrap_or(false));
    }
}

/// A provision view's binding of the spec's type-var `param`, by its label.
pub(super) fn binding_named(kb: &KnowledgeBase, view: &SmallVec<[(Symbol, Value); 2]>, param: Symbol) -> Option<Value> {
    view.iter()
        .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == short_name_of(kb.local_name_of(param)))
        .map(|(_, v)| v.clone())
}

/// Are two ground types one type? Unified in a scratch `σ`: a ground type has no variable for
/// the unifier to bind, so this is equality read through the unifier's own spelling rules (an
/// alias, a nullary name).
fn ground_types_equal(kb: &mut KnowledgeBase, a: &Value, b: &Value) -> bool {
    unify_types(kb, &mut Substitution::new(), a, b)
}

/// [`TypeError::ParameterNamedApart`] for a call that leaves `open` free over providers that
/// fix it apart, with the instance as the author writes it: the substituted sort at the call,
/// `Coll[Elem = …].first(…)` (WI-20261122-CXR5B; kernel-language §5.4, the substituted sort is
/// written at the call), or — in a rule's own term — on the call's receiver (`Conv[A = Meters,
/// B = …].tag(…)`), the carrier parameter at the receiver's sort. It was the operation's own
/// bracket, `Coll.first[Elem = …](…)`.
pub(super) fn parameter_named_apart(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    call: &CarrierCall<'_>,
    open: &[Symbol],
    providers: SmallVec<[Symbol; 2]>,
) -> TypeError {
    let (spec_sort, fn_sym) = (call.spec_sort, call.fn_sym);
    let suggestion = if env.in_rule_own_term() {
        let bindings: Vec<String> = sort_type_params_as_pairs(kb, spec_sort)
            .iter()
            .map(|(param, _)| {
                let name = short_name_of(kb.local_name_of(*param)).to_owned();
                if type_param_vid_in_sort(kb, spec_sort, *param) == Some(call.carrier_pvid) {
                    format!("{name} = {}", short_name_of(kb.qualified_name_of(call.carrier_sym)))
                } else {
                    format!("{name} = …")
                }
            })
            .collect();
        format!(
            "{}[{}].{}(…)",
            short_name_of(kb.qualified_name_of(spec_sort)),
            bindings.join(", "),
            kb.local_name_of(fn_sym)
        )
    } else {
        let open_only: Vec<String> =
            open.iter().map(|p| format!("{} = …", short_name_of(kb.local_name_of(*p)))).collect();
        format!(
            "{}[{}].{}(…)",
            kb.qualified_name_of(spec_sort),
            open_only.join(", "),
            kb.local_name_of(fn_sym)
        )
    };
    TypeError::ParameterNamedApart {
        span: call.span,
        op: fn_sym,
        spec: spec_sort,
        open: open.iter().map(|p| short_name_of(kb.local_name_of(*p)).to_owned()).collect(),
        providers,
        suggestion,
    }
}

/// WI-20260828-57MRM — the WITNESS sort whose provision of `spec_sort` dispatches at
/// `carrier_sym`, if the provision comes from a witness rather than from the carrier's own
/// `provides`. The same scan [`provision_binds_param_to_carrier`]'s witness arm makes,
/// asked for the PROVIDER instead of the view — [`bind_spec_params_from_carrier_param`]
/// needs it to know whose binder the view's variables belong to.
fn witness_provider_for(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    pvid: VarId,
    carrier_sym: Symbol,
) -> Option<Symbol> {
    let carrier_canon = kb.canonical_sort_sym(carrier_sym);
    // The SAME iterator, filter and find-predicate `provision_binds_param_to_carrier`'s
    // witness arm uses, so the two cannot select different witnesses when several provide
    // `spec_sort` at this carrier — σ must come from the binder the VIEW came from.
    // `provider != carrier` is the additivity guard: a provider that IS the carrier is the
    // case that function's FIRST arm already answered, so reaching here means it declined.
    provides_rows_of_spec(kb, spec_sort)
        .filter(|row| {
            kb.canonical_sort_sym(row.provider) != carrier_canon
                && witness_dispatch_carrier(kb, spec_sort, row.provider, &row.spec_view)
                    == Some(carrier_canon)
        })
        .find(|row| {
            view_binds_param_to_sort(kb, spec_sort, pvid, carrier_sym, &row.bindings(kb))
        })
        .map(|row| row.provider)
}

/// Does `view` — a provision's bindings of `spec_sort` — bind the spec parameter whose
/// canonical variable is `pvid` to `sort` itself: a bare reference to it or an application
/// of it ([`composed_self_reference`])? The one statement of "this provision is AT this
/// carrier", for the readers that pick a provision by it.
pub(super) fn view_binds_param_to_sort<V: TermView>(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    pvid: VarId,
    sort: Symbol,
    view: &[(Symbol, V)],
) -> bool {
    view.iter().any(|(param, bound)| {
        type_param_vid_in_sort(kb, spec_sort, *param) == Some(pvid)
            && composed_self_reference(kb, sort, bound)
    })
}

/// Does the carrier's OWN `provides` of `spec_sort` bind the parameter `carrier_pvid` to the
/// carrier — [`provision_binds_param_to_carrier`]'s first arm, which that function prefers
/// over any witness? Then the view a carrier-param call reads was written INSIDE the carrier,
/// in the carrier's own parameters; otherwise it is a witness's, written in another binder.
pub(super) fn carriers_own_provision_qualifies(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    carrier_pvid: VarId,
    carrier_sym: Symbol,
) -> bool {
    provider_spec_view_bindings(kb, carrier_sym, spec_sort).is_some_and(|view| {
        view_binds_param_to_sort(kb, spec_sort, carrier_pvid, carrier_sym, &view)
    })
}

/// WI-20260828-57MRM — instantiate a WITNESS provision against the receiver: the σ that
/// takes the witness sort's OWN parameters to the receiver's type-args.
///
/// A witness `fact` is a TEMPLATE over its own binder —
/// `fact Box[C = Wrap[Source = S, T = T, ES = ES, EF = EF], Element = T, E = {ES, EF}]` —
/// and the head's other bindings (`Element`, `E`) are written in THAT binder's variables,
/// not the carrier's. Reading them leaf-by-leaf against the CARRIER, as
/// [`substitute_carrier_params`] does, is the wrong namespace; it only ever appeared to work
/// when witness and carrier happened to spell a parameter the same way (MEASURED: rename the
/// witness's row parameter and the binding leaks, with no other change).
///
/// The fact's CARRIER BINDING is the equation relating the two — match it against the
/// receiver's type and every witness variable gets its value. This builds that σ.
///
/// TWO OCCURRENCE FORMS, and both must be recognized, because one parameter is spelled
/// differently by position: in a type-argument slot it is a `Ref(parameter symbol)`
/// (`Wrap[ES = ES]`), inside an effect ROW it is the bare `Var(Global(parameter vid))` the
/// row's tail carries (`{ES, EF}` ⟹ `merge[open[tail = Var], open[tail = Var]]`). Keying σ
/// on the witness's VarId covers both: a `Ref` is resolved to its parameter's vid first.
///
/// Returns EMPTY for an ordinary `provides`, whose carrier binding is a bare reference
/// rather than an application — so the non-witness path is untouched.
pub(super) fn witness_instantiation(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    carrier_sym: Symbol,
    carrier_pvid: VarId,
    view_bindings: &[(Symbol, Value)],
    recv_bindings: &[(VarId, Value)],
) -> Option<(Vec<(Symbol, TermId)>, Vec<(VarId, Value)>)> {
    // CHEAP GATE FIRST — the carrier binding being an APPLICATION of the carrier is the
    // witness signature (an ordinary `provides` writes a bare reference). Every ordinary
    // dispatch answers here, before the provider scan below runs at all.
    let (_, carrier_val) = view_bindings
        .iter()
        .find(|(p, _)| type_param_vid_in_sort(kb, spec_sort, *p) == Some(carrier_pvid))?;
    let ViewHead::Functor {
        functor,
        named_arity,
        ..
    } = carrier_val.head(kb)
    else {
        return None;
    };
    if named_arity == 0 || kb.canonical_sort_sym(functor) != kb.canonical_sort_sym(carrier_sym) {
        return None;
    }
    // …but the APPLICATION shape does NOT by itself mean a witness: an ordinary `provides`
    // may write its carrier applied too (`List provides FiniteCollection[C = List[T], …]`,
    // `MutableStack[T]`). `provision_binds_param_to_carrier` PREFERS the carrier's own
    // provides when it qualifies, and that head is written in the CARRIER's parameters, so
    // building σ from a witness's binder and applying it there would substitute across two
    // different binders — the very defect this function exists to prevent. Mirror that
    // function's arm order: if the carrier's own provides qualifies, the view came from it.
    if carriers_own_provision_qualifies(kb, spec_sort, carrier_pvid, carrier_sym) {
        return None;
    }
    let witness = witness_provider_for(kb, spec_sort, carrier_pvid, carrier_sym)?;
    // Read the witness's parameter table ONCE — the walk below visits every leaf of every
    // head binding, and rebuilding it per leaf is the difference between one read and one
    // per node.
    let witness_params = sort_type_params_as_pairs(kb, witness).to_vec();
    let subst: Vec<(VarId, Value)> = carrier_val
        .named_keys(kb)
        .into_iter()
        .filter_map(|carrier_param| {
            let witness_occ = carrier_val.named_arg(kb, carrier_param)?;
            let wvid = witness_param_vid_of_occurrence(kb, &witness_occ, &witness_params)?;
            let cvid = type_param_vid_in_sort(kb, carrier_sym, carrier_param)?;
            let arg = recv_bindings.iter().find(|e| e.0 == cvid)?.1.clone();
            Some((wvid, arg))
        })
        .collect();
    (!subst.is_empty()).then_some((witness_params, subst))
}

/// WI-20260828-57MRM — the WITNESS parameter a head occurrence denotes, in either spelling:
/// the `Var(Global(vid))` a row tail carries, or the bare reference a type-argument slot
/// writes. `None` for anything that is not one of `witness`'s own parameters (a concrete
/// leaf such as `Int64`, or another sort's parameter), which therefore substitutes nothing.
/// Read through the view, so an occurrence answers as the term it stands for.
fn witness_param_vid_of_occurrence<V: TermView>(
    kb: &KnowledgeBase,
    occ: &V,
    // WI-20260921-3G1YT — the `witness: Symbol` parameter was dropped as unused (it
    // warned). Both arms below match against `witness_params`, which already IS that
    // witness's declared parameter list, so the symbol added nothing; passing it
    // suggested a second identity check that was never performed.
    witness_params: &[(Symbol, TermId)],
) -> Option<VarId> {
    let vid_of = |t: TermId| match kb.get_term(t) {
        Term::Var(Var::Global(v)) => Some(*v),
        _ => None,
    };
    match occ.head(kb) {
        // A ROW tail: the parameter's own var, so membership is EXACT — no name involved.
        ViewHead::Var(Var::Global(v)) => witness_params
            .iter()
            .any(|(_, t)| vid_of(*t) == Some(v))
            .then_some(v),
        // A TYPE-ARGUMENT slot: the parameter's symbol, matched against the witness's own
        // declared parameters by SYMBOL IDENTITY. Deliberately NOT `type_param_vid_in_sort`,
        // which resolves a symbol by its LOCAL NAME in the owner's scope — that is a name
        // join, and it is exactly the hazard this paragraph excludes; using it here would
        // make the guarantee below asserted rather than true (caught by review). A head may write
        // ANOTHER sort's parameters into the slots, and may PERMUTE them
        // (`SomeAlgebra[T = X.S, S = X.T]`); joining on last segments would pair `X.S` with
        // the witness's `S` and silently invert exactly that permutation, which is the
        // cross-sort `T` collapse identity-keyed matching exists to prevent. A value that is
        // not one of this witness's own parameters resolves to `None` and substitutes
        // nothing, which is the correct answer for it.
        ViewHead::Functor {
            functor: sym,
            pos_arity: 0,
            named_arity: 0,
        } => witness_params
            .iter()
            .find(|(p, _)| *p == sym)
            .and_then(|(_, t)| vid_of(*t)),
        _ => None,
    }
}

/// WI-20260828-57MRM — apply [`witness_instantiation`]'s σ to one head binding, replacing
/// each witness-parameter occurrence (in either spelling) by the receiver's type-arg:
/// `None` where the binding names none of them. The result rides the carrier its form
/// takes ([`rewrite_binding_leaves`]) — an argument that holds a value (`{Modify[k]}`)
/// puts the row around it on the occurrence carrier, where a term-only rewrite had no
/// place for it.
///
/// The `witness: Symbol` parameter is gone for the reason WI-20260921-3G1YT dropped it from
/// [`witness_param_vid_of_occurrence`]: it was only ever passed down the recursion, and
/// `witness_params` already IS that witness's parameter list.
fn apply_witness_instantiation(
    kb: &mut KnowledgeBase,
    binding: &Value,
    witness_params: &[(Symbol, TermId)],
    subst: &[(VarId, Value)],
) -> Option<Value> {
    rewrite_binding_leaves(kb, binding, &|kb, leaf| {
        let v = witness_param_vid_of_occurrence(kb, leaf, witness_params)?;
        subst
            .iter()
            .find(|(w, _)| *w == v)
            .map(|(_, bound)| bound.clone())
    })
}

/// A provision's binding with some of its leaves replaced ([`rewrite_type_leaves`]), on the
/// carrier its form takes: `None` where no leaf was replaced.
///
/// A spine the rewrite put on the value carrier — one above a replacement that is no term —
/// is rebuilt through the type builders ([`type_child_value`]), so what the binding becomes
/// at a receiver is the type a reader would have built for it: a row around a label that
/// holds a value is the row occurrence, an application over one the application occurrence.
/// Left as the entity the rewrite made, a row was one more carrier for every reader of rows
/// to meet.
pub(super) fn rewrite_binding_leaves(
    kb: &mut KnowledgeBase,
    binding: &Value,
    leaf: &impl Fn(&mut KnowledgeBase, &Value) -> Option<Value>,
) -> Option<Value> {
    let rewritten = rewrite_type_leaves(kb, binding, leaf)?;
    // A binding is a type, and so is the spine above a parameter of it. One the builders have
    // no form for is a reader's error and not a program's, and panics naming it.
    match type_child_value(kb, rewritten.clone()) {
        Ok(on_builders) => Some(on_builders),
        Err(why) => panic!(
            "rewrite_binding_leaves: no type form for the rewritten binding ({why}) {rewritten:?}"
        ),
    }
}

/// WI-492 — the specs a carrier sort DIRECTLY provides (base symbols), read
/// from its carrier-keyed `SortProvidesInfo` facts. The transitive-provision
/// hop set for [`transitive_carrier_for_param`] (a single carrier-keyed scan,
/// mirroring the edge extraction in [`sort_provides`]).
///
/// DIRECT rows only, and its second reader — WI-879's
/// [`crate::kb::load::derive_carrier_builtin_tags`] — is why that word now matters to
/// somebody. A `provides` TOWER (`Int64 provides EuclideanDomain`, `EuclideanDomain
/// provides Divisible[T = T]`) reaches this set only once WI-1109's
/// [`derive_forwarded_provisions`] has materialized the forwarded row, so a caller that
/// needs the closure must run below that pass rather than reach for a transitive walk
/// here.
pub(crate) fn directly_provided_specs(
    kb: &KnowledgeBase,
    carrier_sym: Symbol,
) -> SmallVec<[Symbol; 4]> {
    let mut out: SmallVec<[Symbol; 4]> = SmallVec::new();
    for row in provides_rows_of_provider(kb, carrier_sym) {
        if !out
            .iter()
            .any(|&s| same_sort_canonical(kb, s, row.spec_base))
        {
            out.push(row.spec_base);
        }
    }
    out
}

/// WI-492 — the EFFECTIVE carrier sort that owns `spec_sort`'s implementation
/// for a runtime value of sort `value_sort`, following TRANSITIVE provision.
/// Provision is NOT transitive in the stored `SortProvidesInfo` facts: a
/// `MappedStream provides Stream` fact and a `Stream provides Iterable[C =
/// Stream]` fact both exist, but no `MappedStream provides Iterable` fact does
/// — yet a `MappedStream` value must dispatch the Iterable ops (`iterator`, and
/// the inherited `find`/`map`/`filter`), since its Iterable-ness rides through
/// Stream. (The TYPER never hits this — `xs.map(f)` has the declared return
/// type `Stream`, so the static receiver of a downstream `.filter` is already
/// `Stream`, which directly provides Iterable; the gap is only the RUNTIME
/// value, a `mapped(…)` entity of sort `MappedStream`.)
///
/// Resolve to the INTERMEDIATE spec that DIRECTLY binds the carrier param
/// `pvid` to itself — `Stream`, whose `iterator(s) = s` is the genuine impl —
/// so the value-directed op resolution reads `Stream`'s own `iterator`
/// instead of dying `UnknownOperation`. A DIRECT
/// provider wins unchanged (returns `value_sort` itself — the `iterator`-on-a-
/// `List`, `Eq`-on-`Int64` hot path). Otherwise walk the specs `value_sort`
/// provides, depth-first, first match wins; `visited` guards a cyclic
/// `provides` chain (cf. [`provides_reach_walk`]).
fn transitive_carrier_for_param(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    pvid: VarId,
    value_sort: Symbol,
) -> Option<Symbol> {
    fn walk(
        kb: &KnowledgeBase,
        spec_sort: Symbol,
        pvid: VarId,
        sort: Symbol,
        visited: &mut SmallVec<[Symbol; 8]>,
    ) -> Option<Symbol> {
        if visited.iter().any(|&v| same_sort_canonical(kb, v, sort)) {
            return None;
        }
        visited.push(sort);
        // This sort directly binds the carrier param to itself — it owns the impl.
        if provision_binds_param_to_carrier(kb, spec_sort, pvid, sort).is_some() {
            return Some(sort);
        }
        // Otherwise descend through the specs this sort itself provides.
        for intermediate in directly_provided_specs(kb, sort) {
            if let Some(found) = walk(kb, spec_sort, pvid, intermediate, visited) {
                return Some(found);
            }
        }
        None
    }
    let mut visited: SmallVec<[Symbol; 8]> = SmallVec::new();
    walk(kb, spec_sort, pvid, value_sort, &mut visited)
}

/// WI-495 — compose two provision views, eliminating the intermediate spec.
/// `outer_view` maps `spec_sort`'s params to values written in terms of the
/// INTERMEDIATE spec's params (`Stream provides Iterable[Element = T, E = E]` ⇒
/// `{Element ↦ Stream.T, E ↦ Stream.E}`); `inner_view` maps the intermediate
/// spec's params to CARRIER-relative values (`List provides Stream[T = T, E = {}]`
/// ⇒ `{Stream.T ↦ List.T, Stream.E ↦ {}}`). The result maps `spec_sort`'s params
/// to carrier-relative values (`{Element ↦ List.T, E ↦ {}}`) — exactly the shape
/// the carrier's DIRECT provision of `spec_sort` would have, so the existing
/// [`bind_spec_params_from_carrier_param`] grounds them against the receiver's
/// type args / a written row with no further change.
///
/// An outer value that is a bare type-param ref of the intermediate (`Stream.T`)
/// is substituted by the inner binding for that param (WI-600: matched by the
/// intermediate sort's canonical `Var::Global` param VarId, not the short name); a
/// ground value (a written `{}` row) or a value not referencing an intermediate
/// param (the carrier application `C ↦ Stream`) is kept verbatim. A COMPOUND that
/// merely MENTIONS an intermediate param (`Element = Pair[A = Stream.T]`) is kept
/// verbatim un-substituted — `bind_spec_params_from_carrier_param` then skips it
/// as non-ground non-ref and the param surfaces a LOUD `?_` rather than a
/// silently-wrong bind (deep compound substitution is follow-up, cf. WI-380).
///
/// WI-20260829-XZMGC — THE VERBATIM CARRIER APPLICATION IS WRONG FOR ANYONE WHO READS IT,
/// and this function keeps it anyway because its three consumers do not. `C ↦ Stream` is
/// the INTERMEDIATE naming itself; the carrier of a composed view is the sort at the far
/// end of the chain. CENSUSED: [`bind_spec_params_from_carrier`] drops it (a bare `Stream`
/// takes the `ref_shape` arm and names no parameter of the carrier, so `concrete` is
/// `None` — and it would drop a correct `List` too), [`bind_spec_params_from_carrier_param`]
/// skips the carrier param by VarId (WI-593: it binds by argument unification), and
/// [`bare_spec_arg_provision_projection`] skips it by VarId and substitutes the receiver's
/// own type — its comment is a MEASUREMENT of this artifact escaping into
/// `MappedStream[Source = Stream, …]`. The fourth reader, the SUBTYPE relation, is the one
/// that compares it, and it excludes the parameter itself: see [`subtype_provider_view`].
/// Emitting the right value here would need `kb.alloc` and therefore `&mut KnowledgeBase`
/// through two read paths that discard the value.
fn compose_provision_views(
    kb: &KnowledgeBase,
    intermediate: Symbol,
    outer_view: &SmallVec<[(Symbol, Value); 2]>,
    inner_view: &SmallVec<[(Symbol, Value); 2]>,
) -> SmallVec<[(Symbol, Value); 2]> {
    outer_view
        .iter()
        .map(|(spec_param, val)| {
            if let Some(inter_vid) = typaram_ref_vid(kb, val, intermediate) {
                if let Some((_, inner_val)) = inner_view
                    .iter()
                    .find(|(p, _)| type_param_vid_in_sort(kb, intermediate, *p) == Some(inter_vid))
                {
                    return (*spec_param, inner_val.clone());
                }
            }
            (*spec_param, val.clone())
        })
        .collect()
}

/// WI-495 — the provision view of `carrier_sym` for `spec_sort` (binding the
/// carrier param `pvid`), DIRECT or composed through TRANSITIVE provision. The
/// typer-side companion to [`transitive_carrier_for_param`] (the eval path): a
/// `List` value's STATIC type is the concrete `List`, so the typer classifies it
/// as the Iterable carrier directly and must GROUND `Iterable`'s `Element` / `E`
/// from `List`'s provision of `Stream` — `List provides Stream` + `Stream
/// provides Iterable`, with no direct `List provides Iterable` fact. Direct
/// provision wins (returns the carrier's own view unchanged — the explicit-
/// `provides Iterable` hot path). Otherwise descend the specs `carrier_sym`
/// provides, find the one that (transitively) owns `spec_sort` with `pvid`
/// bound, and compose its view back through each hop's carrier→intermediate
/// bindings via [`compose_provision_views`]. `visited` guards a cyclic chain.
///
/// A call whose view came through a chain is dispatched like any other (proposal 073 §1,
/// `iterator(xs: List)` runs `Stream.iterator` within `List`'s `Stream` dictionary), and
/// one the dispatch finds nothing for is refused as any other is.
pub(super) fn transitive_provision_view(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    pvid: VarId,
    carrier_sym: Symbol,
    visited: &mut SmallVec<[Symbol; 8]>,
) -> Option<SmallVec<[(Symbol, Value); 2]>> {
    transitive_provision_view_read(kb, spec_sort, pvid, carrier_sym, visited, WitnessRead::AtDispatchParam)
}

/// [`transitive_provision_view`], reading a witness where `read` says.
pub(super) fn transitive_provision_view_read(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    pvid: VarId,
    carrier_sym: Symbol,
    visited: &mut SmallVec<[Symbol; 8]>,
    read: WitnessRead,
) -> Option<SmallVec<[(Symbol, Value); 2]>> {
    // Direct: the carrier itself provides spec_sort binding the carrier param.
    compose_through_provision_chain(kb, carrier_sym, visited, VisitOrder::VisitedFirst, &|c| {
        provision_binds_param_to_carrier_read(kb, spec_sort, pvid, c, read)
    })
}

/// WI-20260923-32XFQ — where the chain walk marks a carrier visited, relative to asking
/// the direct question of it. The ONE thing the two chain walks did differently, kept as
/// they had it.
///
/// It is not a formality, though every current answer agrees. A carrier is pushed only
/// after its direct question failed under `DirectFirst`, so a revisit fails the same way
/// either order; but under `VisitedFirst` a carrier whose direct question SUCCEEDED is in
/// `visited` too, and if the hop above it then cannot compose (no carrier→intermediate
/// view) a sibling path reaching the same carrier answers `None` where `DirectFirst`
/// answers its view. Choosing one order for both is an answer changing, not a merge.
#[derive(Clone, Copy)]
enum VisitOrder {
    /// Mark the carrier visited, then ask the direct question — [`transitive_provision_view`].
    VisitedFirst,
    /// Ask the direct question, then mark — [`transitive_provider_spec_view_bindings`].
    DirectFirst,
}

/// WI-20260923-32XFQ — a provision view of `carrier_sym`: `direct`'s own answer for it,
/// else an intermediate spec it DIRECTLY provides that (transitively) answers, composed
/// back through the carrier→intermediate hop via [`compose_provision_views`]. `visited`
/// guards a cyclic `provides` chain, placed per `order`.
///
/// The one recursion under the two transitive readers, which spelled it twice with
/// different direct questions and different visit orders.
fn compose_through_provision_chain(
    kb: &KnowledgeBase,
    carrier_sym: Symbol,
    visited: &mut SmallVec<[Symbol; 8]>,
    order: VisitOrder,
    direct: &impl Fn(Symbol) -> Option<SmallVec<[(Symbol, Value); 2]>>,
) -> Option<SmallVec<[(Symbol, Value); 2]>> {
    let seen = |visited: &SmallVec<[Symbol; 8]>| {
        visited
            .iter()
            .any(|&v| same_sort_canonical(kb, v, carrier_sym))
    };
    if matches!(order, VisitOrder::VisitedFirst) {
        if seen(visited) {
            return None;
        }
        visited.push(carrier_sym);
    }
    if let Some(view) = direct(carrier_sym) {
        return Some(view);
    }
    if matches!(order, VisitOrder::DirectFirst) {
        if seen(visited) {
            return None;
        }
        visited.push(carrier_sym);
    }
    // Transitive: an intermediate spec the carrier provides answers.
    for intermediate in directly_provided_specs(kb, carrier_sym) {
        let Some(outer_view) =
            compose_through_provision_chain(kb, intermediate, visited, order, direct)
        else {
            continue;
        };
        // The carrier→intermediate bindings, to eliminate the intermediate's params.
        let Some(inner_view) = provider_spec_view_bindings(kb, carrier_sym, intermediate) else {
            continue;
        };
        return Some(compose_provision_views(
            kb,
            intermediate,
            &outer_view,
            &inner_view,
        ));
    }
    None
}

/// WI-424 — eval-side CARRIER-PARAM receiver: among the params typed as one of
/// `spec_sort`'s own type-param vars (`Iterable.iterator(c: C)`), the first
/// whose RUNTIME value's carrier sort (`carrier_of(i)`) provides the spec WITH
/// that param bound to the carrier application — the same
/// [`provision_binds_param_to_carrier`] gate the typer applies, so an
/// element-typed param never dispatches (the value-directed dual of
/// [`self_receiver_param_index`]'s deliberate type-param-carrier exclusion).
/// Returns the param index and the value's carrier sort.
pub(crate) fn carrier_param_receiver_for_values(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    spec_sort: Symbol,
    carrier_of: &dyn Fn(usize) -> Option<Symbol>,
) -> Option<(usize, Symbol)> {
    for (i, _, pvid) in spec_param_typed_params(kb, params, spec_sort)? {
        let Some(carrier_sym) = carrier_of(i) else {
            continue;
        };
        // WI-492: a value whose sort provides `spec_sort` only TRANSITIVELY
        // (a `MappedStream` value of `Iterable`, via `MappedStream provides
        // Stream provides Iterable`) dispatches through the intermediate
        // spec that owns the impl — `transitive_carrier_for_param` returns
        // `carrier_sym` unchanged for a direct provider.
        if let Some(eff_carrier) = transitive_carrier_for_param(kb, spec_sort, pvid, carrier_sym) {
            return Some((i, eff_carrier));
        }
    }
    None
}

/// WI-365 — the sort a self-receiver op belongs to, where the sort may be provided (it
/// has no constructor), whether or not the op has a default body. [`lookup_spec_op_dispatch`] returns the parent only
/// for body-LESS spec ops (the dispatch candidates); a default-bodied spec op
/// (`Stream.collect`) is a normal op for dispatch but still carries the sort's
/// element / effect parameters, which must be grounded from the carrier when
/// the op is consumed on a concrete provider. `None` unless the parent is such a
/// sort AND the op has a self-receiver parameter (one typed as the
/// sort itself, e.g. `s: Stream`) — the same shape [`receiver_carrier`] keys on.
///
/// WI-958 — "the sort that declares `fn_sym`, where a sort may be provided" is [`spec_op_parent_sort`]'s
/// question, so this asks it rather than re-deriving it; the self-receiver gate is
/// the ONLY thing this adds, and the callers that consult both readers in one pass
/// (`check_apply`'s WI-357 and WI-444 blocks) now agree on the spec sort by
/// construction. That merge also ADDS the `has_kind(Sort)` gate here, which this copy
/// lacked. Behaviour-identical, and MEASURED twice over: the only non-`Sort` scope
/// that can carry type params is an OPERATION (`add_type_param`'s sites are sort
/// scopes and op scopes), and across stdlib + anthill-stl every one of the 373
/// operations has a `Namespace` (70) or `Sort` (303) parent — none has an operation
/// for a parent, and `fn_sym` here is always an operation, since the caller holds its
/// `OperationInfoFull`. Added anyway: a reader should not owe its correctness to the
/// NEXT gate catching what its own is missing.
pub(super) fn self_receiver_spec_sort(
    kb: &KnowledgeBase,
    op: &OperationInfoFull,
    fn_sym: Symbol,
) -> Option<Symbol> {
    let parent_sym = spec_op_parent_sort(kb, fn_sym)?;
    self_receiver_param_index(kb, &op.params, parent_sym)?;
    Some(parent_sym)
}

/// The spec parameters `carrier_sym`'s OWN provision of `spec_sort` binds to THIS instance, read at
/// a receiver of type `recv_ty` ([`this_instance_binding_at`], [`once_per_call`]): what a call holds
/// the arguments typed by them to ([`bind_spec_params_from_carrier`]) and what a lambda's hint reads
/// them as ([`bind_self_receiver_params_for_hint`]), so the two cannot disagree. A parameter σ binds
/// already is left as it is. `true` when one was bound.
pub(super) fn bind_this_instance_params(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    spec_sort: Symbol,
    carrier_sym: Symbol,
    recv_ty: &Value,
) -> bool {
    // WI-20260929-0RP29 — a spec parameter the carrier's OWN provision binds to the carrier
    // at its own parameters (`Car provides Sp[T = Self]`) is THIS instance: the receiver's
    // type, as the declaration rule reads the binding — so `Sp.both(k1, k2)` holds `k2` to
    // `k1`'s instance. Skipped below as "no parameter of the carrier", the call held it to
    // nothing and a member written tied crashed on a second instance, or on a `5` (MEASURED).
    // The carrier's BARE name is not such a binding: it is any instance (proposal 070 §1.3).
    // The rest of what a call owes its provision's bindings is WI-20260929-05ZQE's.
    let mut any = false;
    if let Some(own_view) = provider_spec_view_bindings(kb, carrier_sym, spec_sort) {
        for (spec_param_sym, carrier_value) in own_view {
            let Some(spec_vid) = type_param_vid_in_sort(kb, spec_sort, spec_param_sym) else {
                continue;
            };
            if subst.resolve_as_value(spec_vid).is_some() {
                continue;
            }
            // At any depth and part-written too ([`this_instance_binding_at`]), as the rule
            // reads it: `T = List[T = Car]` holds `o` to a list of the RECEIVER's instance.
            let choice = ProviderChoice::at_slots(recv_ty);
            let Some(instance) = this_instance_binding_at(kb, carrier_sym, &carrier_value, &choice)
            else {
                continue;
            };
            let instance = once_per_call(kb, &instance);
            if occurs_in_view(kb, spec_vid, &instance) {
                continue;
            }
            subst.bind_value(kb, spec_vid, instance);
            any = true;
        }
    }
    any
}

/// THIS instance as a call binds it ([`this_instance_binding_at`]), each slot a FOREIGN sort in it
/// leaves unwritten one fresh variable for the whole call — the reading the ground arm of
/// [`bind_spec_params_from_carrier_param`] gives a provider value, and the declaration rule
/// gives the binding: every parameter typed by the spec parameter reads that one type. Bound as
/// written, `T = Box[C = Car]` was expanded per occurrence, so `x: T, y: T` took two boxes of
/// different element types and a member tying them failed at run time (MEASURED: review 9).
pub(super) fn once_per_call(kb: &mut KnowledgeBase, instance: &Value) -> Value {
    expand_sorts_deep(kb, instance, SlotVar::Flexible)
}

/// WI-357 — bind a self-receiver spec op's own type parameters from the
/// concrete receiver carrier, so a dispatched call threads the element
/// type. `Stream.splitFirst(s: Stream) -> Option[T = Pair[A = T, …]]`
/// invoked on `s : List[Int]` unifies the argument against the *bare*
/// `Stream` parameter, which binds none of the spec's own type
/// parameters (`Stream.T`). The unbound `Stream.T` then both (a) leaves
/// the return `Option[T = Pair[A = ?_, …]]` — a destructured `pair(h, _)`
/// gets `h : ?_` — and (b) makes the dispatch goal abstract, so no impl
/// matches and the typer demands a `requires Stream[…]` on the caller.
///
/// Recover the spec params from the carrier's provider fact: `List`
/// provides `fact Stream[T = T]`, so a `List[Int]` viewed as a `Stream`
/// has `Stream.T = List.T = Int`. The element value is read from the
/// receiver's own type arguments by the carrier parameter's canonical
/// variable ([`parameterized_vid_bindings`]) — robust to whether the
/// provider fact stores the carrier param as a `Var` / `Ref` / nullary
/// `Fn` — and each argument on the carrier it rides: one that holds a
/// value (`T = Buf[T = Int64, N = 3]`) is read as one that is a plain
/// type is. Returns true iff at least one spec parameter was bound (the
/// caller then re-walks the return type through the updated subst).
pub(super) fn bind_spec_params_from_carrier(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    op: &OperationInfoFull,
    spec_sort: Symbol,
    carrier_sym: Symbol,
    pos_params: &[Option<usize>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
) -> bool {
    // The self-receiver argument's inferred type (e.g. `List[T = Int]`).
    let Some(idx) = self_receiver_param_index(kb, &op.params, spec_sort) else {
        return false;
    };
    // WI-470: read the receiver's inferred type as a carrier-agnostic `Value`, NOT via
    // `.as_term()` — an occurrence-primary `List[T = Int]` is a `Value::Node`, and
    // `.as_term()` would return `None` and drop the carrier (erasing its `T`/`Eff`
    // bindings → a spurious `Eff unconstrained`). The binding is read below through
    // `parameterized_vid_bindings` (carrier-agnostic), so it is preserved. The argument
    // is the one the call binds to the receiver ([`bound_arg`]).
    let recv_ty: Option<Value> = supplied_arg_type(
        kb,
        &op.params,
        pos_params,
        idx,
        pos_results,
        named_args,
        named_results,
    );
    let Some(recv_ty) = recv_ty else {
        return false;
    };
    bind_spec_params_from_provision(
        kb,
        subst,
        spec_sort,
        carrier_sym,
        &recv_ty,
        Some(&op.params[idx].1),
    )
}

/// What a self-receiver spec operation's receiver binds through its carrier's provision of
/// `spec_sort`, read at a receiver of type `recv_ty`: the spec's own parameters, and the
/// operation's where its receiver parameter (`recv_param_ty`, `s: Stream[T = Elem]`) names
/// them. The one reading of a provision at a receiver, asked by the call once its
/// arguments are typed ([`bind_spec_params_from_carrier`]), by a lambda's hint before
/// they are ([`bind_self_receiver_params_for_hint`]), so a callback's parameter is hinted
/// with the type the call will hold it to, and by a rule body's requirement read at run
/// time ([`self_represented_elements`]), which has no operation's parameter to pass
/// (`recv_param_ty` is `None`).
///
/// The hint used to read only the parameters the provision binds to THIS instance
/// ([`bind_this_instance_params`]): over `Wrap[A] provides Sp[T = A]`, `Sp.each(w, lambda q
/// -> q.n)` hinted `q` with the spec's own `T` and the body's `q.n` found no member.
pub(super) fn bind_spec_params_from_provision(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    spec_sort: Symbol,
    carrier_sym: Symbol,
    recv_ty: &Value,
    recv_param_ty: Option<&Value>,
) -> bool {
    let mut any = bind_this_instance_params(kb, subst, spec_sort, carrier_sym, recv_ty);

    // The receiver's own type arguments, keyed by the carrier sort's canonical
    // param VarId (WI-600 — the identity key carrier grounding joins on). Empty for a
    // carrier that takes none, or a receiver that writes none: what the provision binds
    // to a type of its own (`T = Rec`, `E = {}`) is read all the same.
    let recv_bindings = parameterized_vid_bindings(kb, recv_ty, carrier_sym);

    // The carrier's provider fact maps each spec parameter to a carrier-side value
    // (`fact Stream[T = T]` ⇒ spec `T` ↦ carrier `T`). WI-714: TRANSITIVE — a
    // `Relation[T, E]` receiver grounds `Stream`'s params through the chain
    // `Relation provides LogicalStream provides Stream` (no direct fact), so the
    // self-receiver spec-op-on-a-2-hop-carrier case (`takeN`/`find` on a
    // relation) threads `Stream.T ↦ Relation.T`, `Stream.E ↦ Relation.E`.
    let mut visited: SmallVec<[Symbol; 8]> = SmallVec::new();
    let Some(view_bindings) =
        transitive_provider_spec_view_bindings(kb, carrier_sym, spec_sort, &mut visited)
    else {
        return any;
    };

    // WI-393: the CONSUMING op's self-receiver param type maps each spec
    // parameter to the op's OWN type-param var — `collect[Elem, Eff](s: Stream[T =
    // Elem, E = Eff])` gives {T ↦ Elem, E ↦ Eff}. An op rewritten to explicit
    // `[Elem, Eff]` params (042) no longer uses the spec sort's own `Stream.T` /
    // `Stream.E`, so binding only those (below) leaves the op's `Elem` / `Eff` free
    // → element `?_` / `Eff unconstrained` at a cross-sort consumption site. Bind
    // the op's params from the same carrier view. Empty for a bare-`Stream` param
    // (the pre-rewrite ops) — then only the spec sort's params bind, exactly as
    // before. WI-600: keyed by the SPEC sort's canonical param VarId (the op's
    // self-receiver `Stream[T = Elem]` binds the spec's `T`), matched by identity.
    let op_param_map: Vec<(VarId, Value)> = match recv_param_ty.map(|t| extract_type(kb, t)) {
        Some(TypeExtractor::Parameterized { bindings, .. }) => bindings
            .into_iter()
            .filter_map(|(p, v)| type_param_vid_in_sort(kb, spec_sort, p).map(|vid| (vid, v)))
            .collect(),
        _ => Vec::new(),
    };

    for (spec_param_sym, carrier_value) in view_bindings {
        let spec_vid = type_param_vid_in_sort(kb, spec_sort, spec_param_sym);
        let Some(concrete) =
            provision_binding_at_receiver(kb, &carrier_value, carrier_sym, &recv_bindings)
        else {
            continue;
        };

        // (a) The spec sort's own alias, used by dispatch and by an operation
        // whose row is the enclosing sort's E. Compound rows must bind this
        // alias too: otherwise E stays unresolved and effect closing drops it.
        // The value above is already instantiated and opened for this call.
        if let Some(spec_vid) = spec_vid {
            if subst.resolve_as_value(spec_vid).is_none()
                && !occurs_in_view(kb, spec_vid, &concrete)
            {
                subst.bind_value(kb, spec_vid, concrete.clone());
                any = true;
            }
        }

        // (b) The consuming op's OWN type-param var (WI-393), matched by the SPEC
        //     param's canonical VarId through `op_param_map`. `concrete` is the
        //     receiver's element, or a ground provider row like `{}`; bind it
        //     occurs-checked into the op's own `Elem` / `Eff`.
        //     Same empty-slot guard as (a).
        if let Some((_, op_param_val)) =
            spec_vid.and_then(|sv| op_param_map.iter().find(|(v, _)| *v == sv))
        {
            if let Some(op_vid) = resolved_var(kb, op_param_val) {
                if subst.resolve_as_value(op_vid).is_none()
                    && !occurs_in_view(kb, op_vid, &concrete)
                {
                    subst.bind_value(kb, op_vid, concrete);
                    any = true;
                }
            }
        }
    }
    any
}

/// What a provision's binding `carrier_value` of a spec parameter is at a receiver of
/// `carrier_sym` whose type arguments are `recv_bindings` ([`parameterized_vid_bindings`]): the
/// receiver's argument where the binding is one of the carrier's parameters, the binding
/// where it is a type of the provision's own, and the binding at the receiver's arguments
/// where it is a compound over them — `None` where none of these determines it. The one
/// reading of a provision's binding at a receiver: a call's ([`bind_spec_params_from_provision`])
/// and a host's question before the call ([`dictionary_at_selection`]).
pub(super) fn provision_binding_at_receiver(
    kb: &mut KnowledgeBase,
    carrier_value: &Value,
    carrier_sym: Symbol,
    recv_bindings: &[(VarId, Value)],
) -> Option<Value> {
    // WI-600: a type-param REF SHAPE (bare `Ref`/`Ident`/nullary `Fn`/`Var`) —
    // distinct from a written row / compound. The distinction (not "does it
    // resolve to a carrier param") drives the branch: a ref shape that names a
    // NON-carrier-param (a concrete leaf `Int64`) resolves to no VarId and finds
    // no receiver arg: it is a type of the provision's own, bound as the ground
    // row below is.
    let ref_shape = typaram_occurrence_sym(kb, carrier_value).is_some();
    // The carrier-side CONCRETE value for this spec parameter, on the carrier it
    // rides:
    //  - a type-param ref (`Stream.T` ↦ `List.T`): the receiver's binding for
    //    that carrier param (`List[T = Int]` ⇒ `Int`), looked up by the carrier
    //    sort's canonical param VarId. Threaded even if itself a var (an unbound
    //    receiver element legitimately aliases the op param).
    //  - a GROUND provider row (`Stream.E` ↦ `{}`, the WRITTEN pure row of
    //    `List provides Stream[E = {}]`): the value itself. The pre-WI-393
    //    code `continue`-skipped this (only a ref mapped), dropping the `{}`
    //    so a cross-sort `collect`'s `Eff` never grounded.
    // S7YF5: a compound provision is relative to the carrier, just like a
    // bare parameter. Substitute the receiver's arguments before binding it;
    // `{BE}` at `Box[BE = {Modify[k]}]` denotes `{Modify[k]}`, not an empty
    // effect row. Share the carrier-param path's structural substitution.
    // Only bind a determined result here, so an unresolved carrier-relative
    // parameter cannot escape into the consuming operation's types.
    //  - a PLAIN type of the provision's own (`Sp.T` ↦ `Rec` at `Cg provides Sp[T
    //    = Rec]`): that type. It was skipped here and read nowhere: a callback
    //    parameter typed `T` was hinted with the spec's own `T` (`Sp.each(b, lambda q
    //    -> q.n)` found no `n`), and a result typed `T` took the caller's expected
    //    type — `operation go() -> String = Feed.next(gf)` over `GF provides Feed[T =
    //    Int64]` loaded, and answered 5.
    let carrier_param = if ref_shape {
        typaram_ref_vid(kb, carrier_value, carrier_sym)
    } else {
        None
    };
    if let Some(vid) = carrier_param {
        recv_bindings
            .iter()
            .find(|e| e.0 == vid)
            .map(|e| e.1.clone())
    } else if type_is_ground(kb, carrier_value) {
        // A partial sort application leaves its missing slots for the
        // arguments to infer. Open them once, shared by alias and op param,
        // rather than pinning the alias to an unexpanded declaration.
        Some(once_per_call(kb, carrier_value))
    } else if ref_shape {
        // A leaf that is neither: another sort's parameter, a variable.
        None
    } else {
        let at_receiver =
            substitute_carrier_params(kb, carrier_value, carrier_sym, recv_bindings);
        type_is_determined(kb, &at_receiver).then(|| once_per_call(kb, &at_receiver))
    }
}

/// WI-20260828-N2FHM — the parameters of `fn_sym` that could be its CARRIER-PARAM
/// receiver: those declared as one of the enclosing spec sort's own type params
/// (`Iterable.find(c: C, …)`, `sort C = ?` on Iterable), with that param's canonical
/// `VarId`. `None` when `fn_sym` is not a member of a parametric sort at all.
///
/// The first two gates of [`carrier_param_receiver`], lifted out because a SECOND reader
/// needs exactly them and nothing else: [`known_arg_types_and_staged`] decides which
/// arguments to type FIRST, and it must reach that decision before any receiver type
/// exists — which is the one input the rest of `carrier_param_receiver` is about. Sharing
/// the recognizer is what keeps "which parameter is the carrier" a single answer; a
/// staging predicate that drifted from the classification would stage the wrong argument
/// and the hint would go quietly un-grounded again.
pub(super) fn spec_carrier_param_candidates(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    fn_sym: Symbol,
) -> Option<(Symbol, SmallVec<[(usize, Symbol, VarId); 2]>)> {
    let spec_sort = impl_parent_of_op(kb, fn_sym)?;
    Some((spec_sort, spec_param_typed_params(kb, params, spec_sort)?))
}

/// WI-20260923-32XFQ — the operation parameters DECLARED at one of `spec_sort`'s own type
/// parameters (`c: C` in `Iterable.iterator(c: C)`): `(index, name, the parameter's
/// VarId)`, in declaration order; `None` when the spec declares no type parameter at all.
/// The recognizer [`spec_carrier_param_candidates`] (the typer's staging question) and
/// [`carrier_param_receiver_for_values`] (eval's value-directed dual) shared verbatim —
/// sharing it is what keeps "which parameter is the carrier" a single answer.
fn spec_param_typed_params(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    spec_sort: Symbol,
) -> Option<SmallVec<[(usize, Symbol, VarId); 2]>> {
    let spec_params = sort_type_params_as_pairs(kb, spec_sort);
    if spec_params.is_empty() {
        return None;
    }
    let mut out: SmallVec<[(usize, Symbol, VarId); 2]> = SmallVec::new();
    for (i, (pname, pty)) in params.iter().enumerate() {
        let Some(pvid) = declared_type_param_vid(kb, pty) else {
            continue;
        };
        if !spec_params
            .iter()
            .any(|(_, t)| matches!(kb.get_term(*t), Term::Var(Var::Global(v)) if *v == pvid))
        {
            continue;
        }
        out.push((i, *pname, pvid));
    }
    Some(out)
}

/// The INFERRED TYPE of the argument the call binds to the parameter at index `i` — the
/// argument [`bound_arg`] names, `pos_params` being the call's [`positional_param_indices`].
/// The one spelling every reader of an argument's type by parameter uses (the receiver's
/// carrier, the spec parameters it binds, a carrier-param receiver, the enclosing licence).
///
/// WI-477: a carrier-agnostic `Value`, never `.as_term()` — an occurrence-primary
/// `List[T = …]` is a `Value::Node` whose `T`/`E` bindings live in the node, and dropping the
/// carrier leaks `Eff unconstrained`.
pub(super) fn supplied_arg_type(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    pos_params: &[Option<usize>],
    i: usize,
    pos_results: &[Result<TypeResult, TypeError>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    named_results: &[Result<TypeResult, TypeError>],
) -> Option<Value> {
    bound_arg_result(
        kb,
        params,
        pos_params,
        i,
        pos_results,
        named_args,
        named_results,
    )
    .map(|r| r.ty.clone())
}

/// WI-424 — classify a CARRIER-PARAM receiver: a spec op that takes its carrier
/// through a parameter typed as the spec's own carrier type-param
/// (`Iterable.find(c: C, …)`, `sort C = ?` on Iterable) rather than as the spec
/// sort itself (`Stream.find(s: Stream, …)`). [`self_receiver_param_index`]
/// deliberately skips such params (a type-param-typed param is not a
/// self-receiver for value dispatch), so the WI-357/393 carrier grounding never
/// engages and the spec's OTHER params (`Element`, the written `E` row) stay
/// unbound at a concrete consumption site — `find(xs, pred)` on a `List[Int64]`
/// leaks `?_` for the effect row.
///
/// A param classifies when: its declared type IS one of the spec's own
/// type-param vars; its argument's inferred type names a sort that PROVIDES the
/// spec; and the provision binds THAT spec param to an application of the
/// carrier itself ([`provision_binds_param_to_carrier`] — distinguishing the
/// carrier param from an element-like param). First match wins. Returns
/// `(spec sort, carrier sort, receiver's inferred type, the provision's view
/// bindings, carrier-param vid, receiver-arg var-sym)` — the view
/// rides along so the binder does not re-scan the provider facts; the carrier-param
/// vid (WI-593) lets the binder skip the carrier param `C` (bound by argument
/// unification, not the provision); and the receiver-arg
/// var-sym (WI-612) is the projection subject for threading an abstract carrier param.
///
/// WI-20260828-N2FHM — the receiver's TYPE arrives through `recv_ty_of`, not off the
/// typed argument results, because this classification now has TWO readers that learn a
/// receiver's type at different moments. `check_apply` reads it from the argument
/// results, as it always did. [`bind_spec_params_for_hint`] runs BEFORE any argument is
/// typed, off the WI-793 `known` map, so a callback param naming a spec param
/// (`Iterable.find`'s `pred: (x: Element) -> Bool`) can be grounded in time to hint the
/// lambda. Everything else about the classification — which parameter is the carrier,
/// which provision view licenses it — is ONE decision procedure, deliberately: a second
/// copy keyed on hint-time inputs is exactly the desync the carrier-param path has been
/// repaired for three times (WI-495/608/609).
pub(super) fn carrier_param_receiver(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    fn_sym: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    pos_params: &[Option<usize>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    recv_ty_of: &dyn Fn(usize, Symbol) -> Option<Value>,
) -> Option<(
    Symbol,
    Symbol,
    Value,
    SmallVec<[(Symbol, Value); 2]>,
    VarId,
    Option<Symbol>,
)> {
    let (spec_sort, candidates) = spec_carrier_param_candidates(kb, params, fn_sym)?;
    // WI-20261122-CXR5B (decision 1 of `docs/design/spec-carrier-set.md`) — an operation that
    // takes NO value at the spec's dispatch parameter fixes the type-vars it does take, and a
    // witness is read at them. Over `Sp { op(c: A, x: B); get(c: A) -> B }` with `B` declared
    // first, `B` is that parameter, and `Sp.get(foo)` beside `W provides Sp[A = Foo, B = Int64]`
    // was read as fixing no carrier and refused "missing `requires Sp`" — answering 6 with `A`
    // first (MEASURED, the step's order-swap sweep). A call taking a value there classifies as
    // before: an element-typed parameter declared before it (`has(e: Element, c: C)`) is no
    // receiver.
    let dispatch_vid = spec_carrier_param(kb, spec_sort).and_then(|p| type_param_vid_in_sort(kb, spec_sort, p));
    let read = if candidates.iter().any(|(_, _, v)| Some(*v) == dispatch_vid) {
        WitnessRead::AtDispatchParam
    } else {
        WitnessRead::AtAskedParam
    };
    for (i, pname, pvid) in candidates {
        let Some(recv_ty) = recv_ty_of(i, pname) else {
            continue;
        };
        // A tuple is at `NamedTuple`'s instance, built from its components' (proposal 004).
        let carrier_sym = match type_head(kb, &recv_ty) {
            TypeHead::NamedTuple => kb.named_tuple_sort(),
            _ => sort_functor_of_view(kb, &recv_ty),
        };
        let Some(carrier_sym) = carrier_sym else {
            continue;
        };
        // WI-495: DIRECT provision (the explicit `provides Iterable` hot path) or a
        // view COMPOSED through transitive provision (a `List` carrier whose
        // Iterable-ness rides through `Stream`), so `Element`/`E` still ground.
        let mut visited: SmallVec<[Symbol; 8]> = SmallVec::new();
        let Some(view) = transitive_provision_view_read(kb, spec_sort, pvid, carrier_sym, &mut visited, read)
        else {
            continue;
        };
        // WI-612: the receiver argument's value-reference symbol (`Iterable.isEmpty(s)`
        // ⇒ `s`), when it is a simple `var_ref` — the subject a path-dependent projection
        // is keyed off. `bind_spec_params_from_carrier_param` uses it to thread an ABSTRACT
        // (unwritten) carrier param as the receiver's own projection `s.<member>` instead
        // of leaking `?_`. `None` for a non-var receiver (a compound expression) → that
        // param stays unbound and surfaces the usual loud `undeclared`/`unconstrained`.
        // WI-20260929-0RP29: the argument BOUND to the receiver's parameter ([`bound_arg`]),
        // as its type is — in a mixed call not the one at index `i`: read by index, the row
        // was threaded as another argument's (`Ctr.run(x, c: b)` incurred `x.EC` and loaded).
        let recv_arg_sym = match bound_arg(kb, params, pos_params, i, named_args) {
            Some(BoundArg::Pos(j)) => extract_var_ref_sym_node(&pos_args[j]),
            Some(BoundArg::Named(j)) => extract_var_ref_sym_node(&named_args[j].1),
            None => None,
        };
        return Some((
            spec_sort,
            carrier_sym,
            recv_ty,
            view,
            pvid,
            recv_arg_sym,
        ));
    }
    None
}

/// WI-590 — the `requires` clause of the ENCLOSING SCOPE — its sort's, or its operation's
/// own ([`scope_clause_at_carrier`]) — that licenses this spec-op call, with the spec
/// params it supplies ALREADY RESOLVED to the terms to bind (carrier param excluded — that
/// one binds by ordinary argument unification against the receiver).
///
/// The carrier-param path ([`carrier_param_receiver`] → [`bind_spec_params_from_carrier_param`])
/// reads a spec's params off the RECEIVER's carrier: its `provides` fact (WI-424/492), the
/// spec that carrier itself `requires` (WI-608), or its own type-args when carrier and spec
/// coincide (WI-609). All three need a carrier SORT to read from. A receiver typed by an
/// abstract sort PARAMETER has none — inside a sort body the param is rigidified to a
/// Skolem, `sort_functor_of_view` answers `None`, and the parameter is skipped entirely — so
/// every spec param but the carrier leaks `?_`. The information is one level out: the
/// enclosing sort's own `requires Spec[C = P, …]` IS the statement "P provides Spec, with
/// these params".
///
/// `Some(vec![])` means LICENSED but with nothing left to bind, and is NOT the same as
/// `None` — the two refusal arms read exactly that distinction.
///
/// STRICTLY ADDITIVE: the caller runs it only where `carrier_param_receiver` already
/// declined, so it can bind only params that would otherwise have leaked and cannot
/// redirect a dispatch that resolves today.
///
/// THREE GATES, each load-bearing for soundness:
///
///  1. THE RECEIVER IS THE CARRIER SLOT. Only the op parameter typed as the spec's own
///     CARRIER param counts. Otherwise any spec-param-typed parameter would do —
///     `Bag.put(other, x)` with `x : Src` would match the clause's `Elem = Src` on parameter
///     1 and license a call nothing licenses. ([`carrier_param_receiver`] gets the same
///     guarantee from `provision_binds_param_to_carrier`, which has no analogue for a
///     `requires` clause.) NO TEST DRIVES THIS ONE, and the reason is worth recording: the
///     wrong licence does not produce a wrong TYPE, because the carrier param is already
///     bound by ordinary argument unification against the receiver and the binder's
///     `resolve_as_value(...).is_none()` guard will not overwrite it — so the declared
///     return is still checked against the real receiver and the program is still refused,
///     one diagnostic later. MEASURED: a fixture built to the shape above passes with this
///     gate and with it backed out to the earlier scan-every-parameter form. The gate stays
///     because granting a licence on a basis that does not hold is a fail-open waiting for
///     its first reader; it is not, today, a wrong answer.
///
///     WHICH PARAMETER THAT IS: the one the spec's operations receive on, wherever it is
///     declared ([`clause_carrier_param`]) — the reader every reading of a clause at a
///     carrier shares.
///
///  2. THE RECEIVER IS THE PARAMETER ITSELF. A type that merely holds the parameter (`xs :
///     Option[T = S]`) is not a value of it, and a value typed at a spec over it (`src :
///     Iterable[C = S, …]`) is not one either: a spec with a carrier parameter is no type
///     of its providers' values ([`spec_has_carrier_param`]).
///
///  3. THE CLAUSE MUST BE ABOUT THIS RECEIVER. `requires Spec[C = P]` says nothing about a
///     receiver typed by a DIFFERENT param `Q`, so the clause's own carrier binding is
///     resolved and compared against the receiver's; a mismatch skips the clause rather than
///     borrowing its `Element`/`E`. This gate and the resolution are
///     [`scope_clause_at_carrier`]'s.
///
/// A clause value is resolved as a `Ref`/`Var` naming a parameter in scope (to that param's
/// BODY RIGID — a `requires` clause is stored against the pre-rigidify forms while the body
/// references the rigids) or as an already-GROUND type (`requires Eq[T = Int64]`), bound
/// verbatim. Anything else leaves that param unbound and so still LOUD downstream; it does
/// not silently pass, because the licence and the resolution are decided together there
/// rather than in two places that can disagree.
pub(super) fn enclosing_requires_licensing_clause(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    op: &OperationInfoFull,
    fn_sym: Symbol,
    pos_params: &[Option<usize>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
) -> Option<LicensingClause> {
    // Cheapest gate first — this runs on every call whose carrier-param classification
    // declined, and most of those are free ops with no type parameter in scope at all.
    if env.param_rigids().is_empty() {
        return None;
    }
    let spec_sort = impl_parent_of_op(kb, fn_sym)?;
    let carrier_pvid =
        clause_carrier_param(kb, spec_sort).and_then(|p| type_param_global_var(kb, p))?;

    // GATE 1 — the receiver is the parameter typed as the spec's CARRIER param.
    let i = op
        .params
        .iter()
        .position(|(_, pty)| declared_type_param_vid(kb, pty) == Some(carrier_pvid))?;
    let recv_ty = supplied_arg_type(
        kb,
        &op.params,
        pos_params,
        i,
        pos_results,
        named_args,
        named_results,
    )?;
    // GATE 2 — the receiver is the parameter itself: a Skolem, which has no carrier sort.
    let Value::Term {
        id: recv_carrier, ..
    } = recv_ty
    else {
        return None;
    };
    scope_clause_at_carrier(
        kb,
        env,
        spec_sort,
        carrier_pvid,
        recv_carrier,
        OmittedMembers::OfTheInstance,
    )
}

/// THE SCOPE'S OWN SORT AT ITS OWN CARRIER (WI-20261005-KSSA4): where the scope is a member of
/// `spec_sort` itself and `recv_carrier` is that sort's carrier parameter as the body sees
/// it, the spec's other parameters as the body sees them.
///
/// A spec's default body runs at one instance of the spec, and at the body's own carrier
/// that instance is the spec at the body's own parameters — the dictionary the body was
/// dispatched through (`__req_self`, [`dep_is_owner_self_instance`]). A sort does not
/// `requires` itself, so no clause says it, and read from the clauses alone the body knew
/// nothing of its own instance: `Coll.wrap(c: C) = hold(c)` over `Holder requires Coll[C =
/// X, E = XE]` left `XE` to nobody, and the construction was refused over the very
/// requirement the frame holds (MEASURED).
///
/// READ ONLY WHERE ANOTHER DECLARATION'S CLAUSE ASKS WHAT THE SPEC IS AT THE CARRIER
/// ([`bind_clause_params_at_carrier`]) — not by [`scope_clause_at_carrier`], which also
/// licenses a call of the spec's own operation. Such a call inside the spec is a sibling
/// call and dispatches through `__req_self`; licensed as though a clause covered it, it
/// was sent to value-directed dispatch instead, and `FiniteCollection.size`'s `collect(c)`
/// over a mapped stream entered `MappedStreamFinite.collect` without the dictionary the
/// witness is conditioned on (MEASURED: "`__req_finitecollection` not bound in caller
/// frame", three rows of two modules).
fn scope_own_instance_at_carrier(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    spec_sort: Symbol,
    carrier_pvid: VarId,
    recv_carrier: TermId,
) -> Option<LicensingClause> {
    let rigids = env.param_rigids();
    let spec_canon = kb.canonical_sort_sym(spec_sort);
    let own = env
        .enclosing_sort()
        .is_some_and(|e| kb.canonical_sort_sym(e) == spec_canon)
        && rigids
            .iter()
            .any(|(pv, r)| *pv == carrier_pvid && *r == recv_carrier);
    if !own {
        return None;
    }
    let bindings = sort_type_params_as_pairs(kb, spec_sort)
        .iter()
        .filter_map(|(_, var)| match kb.get_term(*var) {
            Term::Var(Var::Global(v)) if *v != carrier_pvid => rigids
                .iter()
                .find(|(pv, _)| pv == v)
                .map(|(pv, r)| (*pv, Value::term(*r))),
            _ => None,
        })
        .collect();
    Some(LicensingClause {
        carrier: recv_carrier,
        bindings,
    })
}

/// What [`scope_clause_at_carrier`] reads a member its clause leaves unwritten as.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum OmittedMembers {
    /// A call of the spec's own operation, which the clause's dictionary answers: the member
    /// is that instance's unknown (GVGSQ).
    OfTheInstance,
    /// Another declaration's clause, asked what the spec is at the carrier
    /// ([`bind_clause_params_at_carrier`]): its requirement is an instance of its own, which a
    /// provision may answer at any member (`AnyPebble provides Pair[P = X, Q = Pebble]` for
    /// `Callee`'s `Pair[P = CP, Q = CQ]` inside `requires Pair[P = MT]`), so nothing is read
    /// for one. WI-20261020-DNX0E — read as the instance's, `Callee.c(x, pebble())` was refused
    /// "expected Pair[P = MT].Q, got Pebble": for an operation's clause on the parent, and for
    /// a sort's once its unwritten slot was left out as an operation's is (MEASURED).
    Unread,
}

/// The `requires` clause of the scope being checked that says `spec_sort` AT `recv_carrier`
/// — a type parameter of the scope, as the body sees it — with what it binds the spec's
/// other parameters to. `None` where no clause of the scope binds the spec's carrier
/// parameter to that very parameter.
///
/// BOTH HALVES OF THE SCOPE: the enclosing sort's clauses, then the operation's own. The
/// clause on the operation says the same thing about ITS parameter — `total[P, El, R](c: P)
/// requires FiniteCollection[C = P, Element = El, E = R]` — and read from the sort half
/// alone it licensed nothing: `size(c)` fixed `C` from its argument and left `Element` and
/// `E` to nobody (MEASURED: refused "element … is unconstrained at this call site; the
/// enclosing scope's `requires …` covers only as a wildcard", where the same clause on an
/// enclosing sort loaded).
///
/// Asked by a call of one of the spec's own operations on a value of that parameter
/// ([`enclosing_requires_licensing_clause`]) and by a call of an operation whose own clause
/// requires the spec at it ([`bind_op_type_params_from_op_requires`]): one reading of what
/// the scope knows of the spec at its parameter.
///
/// A clause value is resolved to the BODY RIGID of the parameter it names — one of the
/// enclosing sort's, or one of the operation's own. SYMBOL IDENTITY ONLY, never a
/// short-name join: [`clause_named_type_param`] reads the variable the loader published for
/// that very symbol, and the scope's rigids hold the parameters in scope and no others. A
/// clause may write ANOTHER sort's parameters into the slots, and may PERMUTE them
/// (`requires Alg[T = X.S, S = X.T]`); comparing last segments would pair `X.S` with the
/// enclosing `S` and invert exactly that permutation. It matters twice over here: this same
/// resolution decides BOTH whether the clause is about the carrier and what each spec
/// parameter binds to, so one false match would grant a licence and bind a wrong rigid
/// together.
///
/// `omitted` — what a member the clause leaves unwritten is read as ([`OmittedMembers`]).
pub(super) fn scope_clause_at_carrier(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    spec_sort: Symbol,
    carrier_pvid: VarId,
    recv_carrier: TermId,
    omitted: OmittedMembers,
) -> Option<LicensingClause> {
    let rigids = env.param_rigids();
    if rigids.is_empty() {
        return None;
    }
    let rigid_of = |kb: &KnowledgeBase, t: &Value| -> Option<TermId> {
        let vid = clause_named_type_param(kb, t)?;
        rigids.iter().find(|(pv, _)| *pv == vid).map(|(_, r)| *r)
    };
    // The sort's clauses, then the operation's — the order the frame holds their slots in.
    let mut clauses = env
        .enclosing_sort()
        .map(|e| direct_requires(kb, e))
        .unwrap_or_default();
    clauses.extend(env.sub_goal_requires().iter().cloned());
    // TWO WRITTEN WITH NO NAME about this carrier, binding the spec's other parameters apart
    // (`requires Conv[A = T, B = Int64]` beside `requires Conv[A = T, B = Bool]`), say two
    // instances, and neither is the call's (the user, 2026-11-19; kernel-language §5.2): the
    // first written is no answer, so no clause licenses the call's other parameters, and the
    // call that leaves them unwritten is refused where its requirement is read
    // ([`read_requirement_by_name`]). A bracket that writes them binds them before this.
    let spec_canon_written = kb.canonical_sort_sym(spec_sort);
    let unnamed_here: Vec<Value> = clauses
        .iter()
        .filter(|e| e.binder.is_none() && kb.canonical_sort_sym(e.required_sort) == spec_canon_written)
        .filter(|e| {
            unwrap_spec_view_value(kb, &e.spec).is_some_and(|(_, bindings)| {
                bindings.iter().any(|(p, t)| {
                    type_param_vid_in_sort(kb, spec_sort, *p) == Some(carrier_pvid) && rigid_of(kb, t) == Some(recv_carrier)
                })
            })
        })
        .map(|e| e.spec.clone())
        .collect();
    if unnamed_here
        .iter()
        .enumerate()
        .any(|(i, a)| {
            unnamed_here[i + 1..]
                .iter()
                .any(|b| !requirement_bindings_apart(kb, spec_sort, a, b).is_empty())
        })
    {
        return None;
    }
    // …AND WHAT EACH OF THEM IMPLIES (WI-20261005-KSSA4). `requires FiniteCollection[C = P,
    // Element = El, E = R]` says `P` is iterable too, at that element and effect —
    // `FiniteCollection` requires `Iterable` of its carrier, and a dictionary of the first
    // holds one of the second. The call was licensed through that chain already; read from
    // the written clauses alone, what `Iterable.iterator(src)` returns was not, and its
    // `c.Element` was refused as off "an abstract receiver with no concrete sort"
    // (MEASURED, once the source is a value of `P` and not one typed at the spec).
    //
    // AFTER EVERY WRITTEN CLAUSE, so a clause that says the spec at this carrier is the one
    // read; and asked of each clause over ANOTHER spec whatever else is written. Held back
    // wherever some written clause named the spec, a `requires Iterable[C = Q, …]` about
    // another parameter hid what `FiniteCollection[C = P, …]` implies of `P` (MEASURED:
    // refused with the second clause, loaded without it).
    let spec_canon = kb.canonical_sort_sym(spec_sort);
    let implied: Vec<RequiresEntry> = clauses
        .iter()
        .filter(|e| kb.canonical_sort_sym(e.required_sort) != spec_canon)
        .cloned()
        .collect::<Vec<_>>()
        .iter()
        .flat_map(|clause| requirements_implied_by(kb, clause))
        .collect();
    clauses.extend(implied);
    for entry in clauses {
        if kb.canonical_sort_sym(entry.required_sort) != spec_canon {
            continue;
        }
        let Some((_base, bindings)) = unwrap_spec_view_value(kb, &entry.spec) else {
            continue;
        };
        // The clause must be about THIS carrier.
        let Some(carrier_binding) = bindings
            .iter()
            .find(|(p, t)| {
                type_param_vid_in_sort(kb, spec_sort, *p) == Some(carrier_pvid)
                    && rigid_of(kb, t) == Some(recv_carrier)
            })
            .map(|(_, t)| t.clone())
        else {
            continue;
        };
        let mut out: Vec<(VarId, Value)> = Vec::new();
        for (p, t) in &bindings {
            let Some(spec_vid) = type_param_vid_in_sort(kb, spec_sort, *p) else {
                continue;
            };
            if spec_vid == carrier_pvid {
                continue;
            }
            // A value NAMING a parameter of the scope is its rigid; one holding parameters
            // (`Option[T = Other]`) is crossed whole. What cannot be crossed — another
            // sort's parameter, at the top or inside — is not a type this scope knows, and
            // the clause binds nothing there.
            // On whichever carrier the clause's value rides: every hash-consed part of it is
            // crossed by the one rule ([`try_rewrite_type_terms`]).
            if let Some(r) =
                try_rewrite_type_terms(kb, t, &|kb, part| substitute_body_rigids(kb, part, &rigids))
                    .filter(|r| type_is_determined(kb, r))
            {
                out.push((spec_vid, r));
            }
        }
        // GVGSQ / §5.4: a member left out of the clause is still this
        // instance's. A fresh call variable would let the declared return type
        // choose it (an Int64 operation returning a provider's String).
        // Only OMITTED slots are completed here: an explicitly written value
        // that failed the crossing above must retain its existing refusal.
        let completed = match omitted {
            OmittedMembers::OfTheInstance => sort_type_params_as_pairs(kb, spec_sort).to_vec(),
            OmittedMembers::Unread => Vec::new(),
        };
        for (param, _) in completed.iter() {
            let vid = type_param_global_var(kb, *param)
                .expect("a declared spec parameter has a canonical variable");
            if vid == carrier_pvid
                || bindings
                    .iter()
                    .any(|(key, _)| type_param_vid_in_sort(kb, spec_sort, *key) == Some(vid))
            {
                continue;
            }
            let key = (spec_canon, recv_carrier, vid);
            let cached = env.instance_member_rigids.borrow().get(&key).copied();
            let rigid = cached.unwrap_or_else(|| {
                let head = match kb.get_term(recv_carrier) {
                    Term::Var(Var::Rigid(v)) => kb.member_param_head(v.name()).filter(|head| {
                        let base = match alias_expansion(kb, *head) {
                            Some(AliasExpansion::Sort { base, .. }) => base,
                            None => *head,
                            Some(_) => return false,
                        };
                        kb.canonical_sort_sym(base) == spec_canon
                    }),
                    _ => None,
                }
                .unwrap_or_else(|| {
                    let carrier_param = kb
                        .type_param_of_canonical_var(carrier_pvid)
                        .expect("a declared spec carrier has a canonical parameter");
                    let carrier_name = match kb.get_term(recv_carrier) {
                        Term::Var(Var::Rigid(v)) => type_param_display_name(kb, v.name()),
                        _ => type_display_name(kb, recv_carrier),
                    };
                    let label = format!(
                        "{}[{} = {}]",
                        kb.local_name_of(spec_sort),
                        type_param_display_name(kb, carrier_param),
                        carrier_name
                    );
                    kb.intern(&label)
                });
                let member = kb
                    .local_name_of(*param)
                    .rsplit('.')
                    .next()
                    .unwrap()
                    .to_owned();
                let at = declared_carrier_param(
                    kb,
                    env,
                    &rigids,
                    spec_canon,
                    recv_carrier,
                    &carrier_binding,
                    &member,
                );
                let name = kb.mint_instance_member_name(head, &member, at);
                let rigid = fresh_rigid_named(kb, name);
                env.instance_member_rigids.borrow_mut().insert(key, rigid);
                rigid
            });
            out.push((vid, Value::term(rigid)));
        }
        return Some(LicensingClause {
            carrier: recv_carrier,
            bindings: out,
        });
    }
    None
}

/// WI-20261020-DNX0E — the canonical variable of the type parameter `P` the scope declares whose
/// body rigid `recv_carrier` is, where the member `member` of the instance of `spec` (canonical)
/// that a clause binding `P` (`carrier_binding`) leaves unwritten is the projection `P.member` a
/// signature writes ([`MintedParam::Member`]'s `at`, which the ζ arm reads as that projection).
/// Minted apart from it, a body returning `Storage.get(x, k)` under `requires Storage[C = P]`
/// was refused "expected P.Val, got Storage[C = P].Val" (MEASURED: for an operation's clause on
/// the parent, and for a sort's once its unwritten slot was left out as an operation's is).
///
/// An effect row is such a member too (WI-20261103-JGW88): `effects {P.E}` is the row the
/// instance's `E` raises, which the row checks read as one atom with it
/// ([`atom_is_projected_instance_member`]). Minted apart, a body calling `Strm.step(x)` under
/// `requires Strm[C = P]` was refused "expected declared: [P.E], got undeclared effect: Strm[C =
/// P].E" (MEASURED: for an operation's clause and for a sort's).
///
/// ONLY THE SPEC `P.member` IS READ THROUGH ([`rigid_projection_lender`], in the declaration
/// that declares `P`). Another clause at `P` leaving a member of that name unwritten is another
/// instance's: with `A` requiring `B[C = C]`, `g[P](x: P) -> P.Val requires A[C = P] =
/// B.get(x)` returned `B`'s `Int64` as `A`'s `String`, and `effects {P.E}` covered `B.op(x)`'s
/// `Error` where callers read `A`'s `{}` (MEASURED, /code-review; the type half since DNX0E).
///
/// `None` at a minted parameter — no signature projects off one: the member sugar's (`x:
/// Tagger.C`) names its member by writing it into the clause, and an inline `?t` or an unwritten
/// slot has no projection (`t.Key` resolves to nothing).
fn declared_carrier_param(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    rigids: &[(VarId, TermId)],
    spec: Symbol,
    recv_carrier: TermId,
    carrier_binding: &Value,
    member: &str,
) -> Option<VarId> {
    let Term::Var(Var::Rigid(v)) = kb.get_term(recv_carrier) else {
        return None;
    };
    if kb.minted_param(v.name()).is_some() {
        return None;
    }
    let param = rigids
        .iter()
        .find(|(_, r)| *r == recv_carrier)
        .map(|(pv, _)| *pv)?;
    let key = subject_key_of(kb, carrier_binding)?;
    let decl = match env.enclosing_op() {
        Some(op) if op_bracket_declares(kb, op, key) => op,
        _ => env.enclosing_sort()?,
    };
    let lender = rigid_projection_lender(kb, decl, key, member)?;
    (kb.canonical_sort_sym(lender) == spec).then_some(param)
}

/// What a `requires` clause over a spec says through that spec's OWN requirements, each
/// written at the clause's bindings: `requires FiniteCollection[C = P, Element = El, E = R]`
/// implies `Iterable[C = P, Element = El, E = R]`, `FiniteCollection` requiring
/// `Iterable[C = C, Element = Element, E = E]`. Transitive, as the spec's chain is.
fn requirements_implied_by(kb: &mut KnowledgeBase, clause: &RequiresEntry) -> Vec<RequiresEntry> {
    let Some((base, bindings)) = unwrap_spec_view_value(kb, &clause.spec) else {
        return Vec::new();
    };
    let base_qn = kb.qualified_name_of(base).to_owned();
    let at: HashMap<Symbol, Value> = bindings
        .iter()
        .filter_map(|(key, value)| {
            let param = format!("{base_qn}.{}", short_name_of(kb.local_name_of(*key)));
            Some((kb.try_resolve_symbol(&param)?, value.clone()))
        })
        .collect();
    requires_chain(kb, base)
        .into_iter()
        .map(|mut implied| {
            implied.spec = substitute_in_spec(kb, &implied.spec, &at);
            implied
        })
        .collect()
}

/// Every TYPE PARAMETER inside a stored `requires` value, crossed to the BODY RIGID the
/// scope is being checked at. `None` when one of them is a parameter this body does not
/// hold.
///
/// IDENTITY-KEYED: the join is the leaf's own canonical variable ([`type_param_global_var`])
/// against `rigids`, which IS the list of parameters in scope for this body — a foreign
/// sort's parameter is simply absent from it, whatever its short name, so "is this ours"
/// and "what is its rigid" have ONE answer and cannot disagree (WI-20260829-70XVH).
///
/// Fail-CLOSED: a value this cannot cross whole is one the scope does not determine, and
/// the clause binds nothing there. Half-crossed, it would leave the parameters inside it
/// free for whatever is unified with it next to bind — a clause saying `Element =
/// Option[T = Other]` agreeing with a callback over `Option[T = Element]`.
fn substitute_body_rigids(
    kb: &mut KnowledgeBase,
    tid: TermId,
    rigids: &[(VarId, TermId)],
) -> Option<TermId> {
    // The PRE-RIGIDIFY parameter VARIABLE a row tail carries (`{ES}` lowers to
    // `open[tail = Var]`, the tail anonymous — cf. `substitute_carrier_params` (1b)).
    // A `Rigid` is accepted only when it is one THIS body holds, by the same identity test
    // as every other join here: a stored `requires` is built at LOAD time and rigids are
    // minted at CHECK time, so nothing can reach that arm today — but "already this body's
    // own skolem" is an assumption, and left unenforced a FOREIGN body's skolem would pass
    // the caller's `rigid_ok` groundness gate and be threaded into the field type, which is
    // the granting-a-licence-and-binding-a-wrong-rigid hazard the sibling's doc names.
    // (`/code-review`.) Any other var is undetermined and this clause does not decide it.
    if let Term::Var(v) = kb.get_term(tid) {
        return match v {
            Var::Global(g) => {
                let g = *g;
                rigids.iter().find(|(rv, _)| *rv == g).map(|(_, r)| *r)
            }
            Var::Rigid(_) => rigids.iter().any(|(_, r)| *r == tid).then_some(tid),
            _ => None,
        };
    }
    if let Term::Ref(sym) | Term::Ident(sym) = kb.get_term(tid) {
        let sym = *sym;
        return match type_param_global_var(kb, sym) {
            Some(vid) => rigids.iter().find(|(rv, _)| *rv == vid).map(|(_, r)| *r),
            // Not a type parameter at all (`Int64`, a concrete sort): binds verbatim.
            None => Some(tid),
        };
    }
    // Any other compound: recurse into children, preserving the functor. A functor that is
    // ITSELF a parameter is left alone and refused downstream by the caller's groundness
    // gate (`type_value_is_ground_g` tests the functor), so nothing is claimed silently.
    //
    // CROSS EVERY CHILD FIRST, and only then rebuild. `map_fn_children` allocates as soon as
    // any child changed, and `TermStore::alloc` increments the refcount ON A HIT — so
    // rebuilding at a level this reader is about to DECLINE would pin a term nobody holds,
    // once per call, on a store that has a free list (`/code-review`). The `?` here returns
    // before any allocation at this level.
    if let Term::Fn {
        functor,
        pos_args,
        named_args,
    } = kb.get_term(tid).clone()
    {
        let mut new_pos: SmallVec<[TermId; 4]> = SmallVec::with_capacity(pos_args.len());
        for a in &pos_args {
            new_pos.push(substitute_body_rigids(kb, *a, rigids)?);
        }
        let mut new_named: SmallVec<[(Symbol, TermId); 2]> =
            SmallVec::with_capacity(named_args.len());
        for (k, a) in &named_args {
            new_named.push((*k, substitute_body_rigids(kb, *a, rigids)?));
        }
        if new_pos[..] == pos_args[..] && new_named[..] == named_args[..] {
            return Some(tid);
        }
        return Some(kb.alloc(Term::Fn {
            functor,
            pos_args: new_pos,
            named_args: new_named,
        }));
    }
    Some(tid)
}

/// The enclosing sort's `requires Spec[C = P, …]` clause that licenses a call on its
/// parameter `P` ([`enclosing_requires_licensing_clause`]).
pub(super) struct LicensingClause {
    /// The receiver's carrier — `P`'s body rigid, which the clause's own carrier binding
    /// resolved to.
    pub(super) carrier: TermId,
    /// What the clause binds the spec's OTHER parameters to, each by its canonical
    /// variable: an enclosing parameter's body rigid, or a ground type — on the carrier
    /// the clause's value rides.
    pub(super) bindings: Vec<(VarId, Value)>,
}

/// THE SOLE `requires` ENTRY OVER `spec` in the enclosing scope's COMPOSED chain (its sort's
/// slots, then its operation's), or `None` when the chain holds none — or more than one.
///
/// Read for ADVICE only: the bracket a call that names no instance is told to write
/// ([`receiver_less_call_names_no_instance`]) is the one clause's, the instance that clause
/// holds evidence for. It decided the call's instance until 2026-10-17, when a clause in
/// scope stopped standing in for the bracket. With two clauses no one is advised: nothing
/// picks between `requires TypeTerm[T = P], TypeTerm[T = Q]`.
///
/// DIRECT ENTRIES ONLY: a spec required by a direct requirement in turn has no entry here,
/// so a counted clause is one the author wrote.
///
/// ONE PARAMETER IS ONE ENTRY: a parameter typed at the spec stands for an entry at its members
/// and, where its type writes them, one at those types (proposal 074 stage 9,
/// `param_instance_requires`), and the first, `Hold[C = h.C]`, is the one advised.
pub(super) fn sole_chain_entry_over_spec(
    kb: &KnowledgeBase,
    chain: &DictChain,
    spec: Symbol,
) -> Option<RequiresEntry> {
    let spec_canon = kb.canonical_sort_sym(spec);
    let mut over_spec: Vec<&RequiresEntry> = Vec::new();
    for e in chain.entries() {
        if kb.canonical_sort_sym(e.required_sort) != spec_canon {
            continue;
        }
        let same_parameter = |o: &&RequiresEntry| {
            matches!((o.supply, e.supply), (SupplySource::Instance { param: a }, SupplySource::Instance { param: b }) if a == b)
        };
        if !over_spec.iter().any(same_parameter) {
            over_spec.push(e);
        }
    }
    match over_spec.as_slice() {
        [entry] => Some((*entry).clone()),
        _ => None,
    }
}

/// WI-590 — bind what [`enclosing_requires_licensing_clause`] resolved. Split from the
/// finder only so the LICENCE and the BINDING cannot disagree: both read one clause,
/// resolved once.
pub(super) fn bind_spec_params_from_enclosing_requires(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    clause: Option<&[(VarId, Value)]>,
) -> bool {
    let mut any = false;
    for (spec_vid, concrete) in clause.unwrap_or(&[]) {
        if subst.resolve_as_value(*spec_vid).is_none()
            && !occurs_in_view(kb, *spec_vid, concrete)
        {
            subst.bind_value(kb, *spec_vid, concrete.clone());
            any = true;
        }
    }
    any
}

/// WI-20260829-70XVH — the TYPE PARAMETER a `requires` clause value NAMES, of EITHER scope.
/// `None` for anything that is not one — a concrete leaf, a compound, an anonymous `?`.
///
/// Two value shapes: a clause names a parameter as a `Ref` to its symbol, and a row TAIL
/// arrives as the bare canonical `Var::Global`.
///
/// The reading of a declared parameter type ([`declared_type_param_vid`]), asked of a
/// clause's value: one reader, with one answer on every carrier and for either spelling of
/// a bare name.
pub(super) fn clause_named_type_param(kb: &KnowledgeBase, t: &Value) -> Option<VarId> {
    declared_type_param_vid(kb, t)
}

/// The same, narrowed to the operation's OWN parameters — the ones a CALL may bind. An
/// enclosing SORT's parameter belongs to the sort INSTANCE and not to this call, so it may
/// be READ (as the clause's carrier, below) but never WRITTEN.
///
/// `own` is the CLASSIFICATION's own list ([`OperationInfoFull::type_params`]), not a
/// name-scoped test: §5.3 says a clause names parameters of two scopes in ONE list, and only
/// membership here separates them.
fn clause_named_op_type_param(kb: &KnowledgeBase, t: &Value, own: &[VarId]) -> Option<VarId> {
    clause_named_type_param(kb, t).filter(|v| own.contains(v))
}

/// WI-20260829-70XVH — ground the CALLEE's OWN type parameters from the CALLEE's op-level
/// `requires`, at a call that pinned the clause's carrier.
///
/// `gmap[Sc, S, Dst, EffS, EffP](s: Sc, f: (x: S) -> Dst @ …) requires Walk[C = Sc,
/// Element = S, E = EffS]` is the general free combinator — it takes ANY carrier that walks,
/// and the clause says which element and which access effect that walk has. Called as
/// `gmap(xs, f)` over a `List[T = Int64]` only `Sc` is determined by an argument: `S` and
/// `EffS` appear nowhere a value flows through, so the call is refused `type parameter 'S'
/// is unconstrained` and the author must write a bracket that repeats what the source
/// already says. The clause IS the determination — `List provides Walk[Element = T, E = {}]`
/// at `T = Int64` says `S = Int64` and `EffS = {}`.
///
/// It reads the provision exactly the way [`carrier_param_receiver`] does —
/// [`transitive_provision_view`], then the receiver's own type-args — because the question
/// is the same one: what does THIS carrier bind that spec's parameters to. The same clause
/// read where one of a sort's entities is constructed is
/// [`bind_sort_params_from_sort_requires_at_construction`]. What differs is only WHICH variables the answer lands on.
/// The carrier-param path binds the SPEC's parameters, because there the spec op's signature
/// is written in them; here the spec is named by a clause, and the clause says which of the
/// OPERATION's parameters each spec parameter is.
///
/// RETURNS NOTHING, unlike every `bind_spec_params_from_*` sibling: their booleans gate the
/// WI-357 effect-close and the `expected` seeding, and nothing downstream is gated on whether
/// a clause supplied anything here — the parameters it leaves free reach
/// [`first_unconstrained_type_param`] exactly as they did before.
///
/// FOUR THINGS IT WILL NOT DO, each leaving the loud `unconstrained` rather than a guess:
///   * bind a parameter the call already pinned. A written bracket ([`seed_op_type_args`],
///     which runs above) outranks a clause, and the requirement is asked at what it wrote.
///     This sits beside the WI-367/424 carrier grounding, above the `expected` seeding, for
///     the reason WI-367 states — a caller's return claim is not evidence about the carrier.
///   * bind anything but one of the OPERATION's own type parameters
///     ([`clause_named_op_type_param`]).
///   * bind the CARRIER parameter itself: ordinary argument unification against the receiver
///     binds it, and the provision's value for it is the carrier APPLICATION — the artifact
///     [`compose_provision_views`] documents, which would pin `Sc` to the intermediate sort.
///   * bind a value the receiver does not fully determine. A provision binding still
///     carrier-relative after the receiver's type-args are substituted in (an unwritten row,
///     a witness template) is not an answer this reader has; [`bind_spec_params_from_carrier_param`]
///     recovers some of those for the SPEC's own parameters and none of that is reused here,
///     deliberately — a projection `s.E` is a path this call's parameter has no name for.
///
/// The carrier parameter is the one the spec's operations receive on
/// ([`clause_carrier_param`]).
///
/// A CARRIER WITH TWO WITNESSES THAT DISAGREE IS **NOT** REFUSED HERE, and that was measured
/// before it was decided. [`transitive_provision_view`] takes the FIRST provision at the
/// carrier, so with `First provides Pair[E = Tag, F = Int64]` beside `Second provides
/// Pair[E = Tag, F = Tag]` this binds `F := Int64`. WI-1091 states the opposite rule —
/// "neither may be picked for the author" — but about the HOST-ENTRY dictionary completion,
/// a channel with no static receiver type to read. The typer's read of the same pair already
/// picks: MEASURED on the delivered tree with this pass neutralized, the spec-op call
/// `Pair.combine(t)` grounds its `F` to `Int64` and REFUSES a `-> Tag` return, through
/// [`bind_spec_params_from_carrier_param`]. Adding a stricter rule HERE would make two
/// readers of one question — "what does this carrier bind this spec's parameters to" —
/// disagree by which declaration named the spec. Coherence at a carrier is that other
/// reader's to settle, for both of them.
pub(super) fn bind_op_type_params_from_op_requires(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    env: &TypingEnv,
    op: &OperationInfoFull,
    fn_sym: Symbol,
    arg_tys: &[Option<Value>],
    call_vars: &[VarId],
) {
    let own: Vec<VarId> = op
        .type_params
        .iter()
        .filter_map(|(_, v)| match v {
            Var::Global(g) => Some(*g),
            _ => None,
        })
        .collect();
    if own.is_empty() {
        return;
    }
    // The RAW entries, the shape [`op_requires_entry_carrier_map`] decodes — not
    // `op_requires_chain_rc`, whose `SortView`-normalized spec that decoder would read
    // positionally against the spec's own parameters. Value preconditions are filtered for
    // the reason `op_requires_chain_rc` states: one keyword writes two things, and only a
    // SPEC requirement can say a carrier provides anything.
    for entry in op_requires_entries(kb, fn_sym) {
        if is_value_precondition_clause(kb, &entry.spec) {
            continue;
        }
        let clause = op_requires_entry_carrier_map(kb, &entry);
        // READ EITHER SCOPE, WRITE ONLY THE OPERATION'S — the asymmetry §5.3's "one list"
        // makes, and getting it wrong here is silent. The CARRIER only has to say WHICH
        // ARGUMENT the clause is about, and an operation on a parametric sort routinely
        // takes it through its sort's parameter (`each[El](x: C) … requires Iterable[C = C,
        // Element = El]`); requiring the carrier to be the operation's own made that whole
        // clause unreadable and left `El` unconstrained, with nothing saying why. The TARGET
        // is a different question and keeps the narrow test: a sort parameter is fixed by
        // its sort's own clause ([`bind_sort_params_from_sort_requires`]), not by this
        // one. Found by `/code-review`; driven by
        // `a_clause_whose_carrier_is_the_enclosing_sorts_parameter_still_grounds`.
        let recv_ty = |kb: &KnowledgeBase, carrier_tp: VarId| {
            argument_typed_by_param(kb, &op.params, arg_tys, carrier_tp)
        };
        bind_clause_params_at_carrier(
            kb,
            subst,
            Some(env),
            entry.required_sort,
            &clause,
            &own,
            &recv_ty,
            call_vars,
        );
    }
}

/// The type of the ARGUMENT that carries a clause's carrier — the parameter whose DECLARED
/// TYPE is the type parameter `carrier_tp`, the same recognizer
/// [`spec_carrier_param_candidates`] uses one scope over. An operation may take the carrier
/// in any position, so this is a search and not an index.
/// WI-20261005-KSSA4 — the clause of `fn_sym` that binds a parameter of its spec to the
/// operation's type parameter `open`, read at what the call made of its carrier: the spec,
/// the spec's carrier parameter ([`clause_carrier_param`]), and the carrier's type under
/// `subst`. `None`
/// where no clause binds `open` as another element than its carrier, or the call has not
/// fixed that carrier to a type.
pub(super) fn clause_binding_param_at_carrier(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    fn_sym: Symbol,
    open: Var,
) -> Option<(Symbol, Symbol, Value)> {
    let Var::Global(open) = open else {
        return None;
    };
    for entry in op_requires_entries(kb, fn_sym) {
        if is_value_precondition_clause(kb, &entry.spec) {
            continue;
        }
        let spec = entry.required_sort;
        let clause = op_requires_entry_carrier_map(kb, &entry);
        let Some(carrier_param) = clause_carrier_param(kb, spec) else {
            continue;
        };
        let carrier_pvid = type_param_global_var(kb, carrier_param);
        let names_open = |kb: &KnowledgeBase, t: &Value| clause_named_type_param(kb, t) == Some(open);
        let binds_open = clause.iter().any(|(p, t)| {
            type_param_vid_in_sort(kb, spec, *p) != carrier_pvid && names_open(kb, t)
        });
        if !binds_open {
            continue;
        }
        let Some(carrier_at) = clause
            .iter()
            .find(|(p, _)| type_param_vid_in_sort(kb, spec, *p) == carrier_pvid)
            .map(|(_, t)| t.clone())
        else {
            continue;
        };
        // The parameter the clause NAMES, as the variable the call binds: a written clause
        // names it by symbol (`requires FiniteCollection[C = P, …]`), a minted one by its
        // variable (`c: FiniteCollection.C`), and read as written the first resolved to
        // itself — the bound spelling kept "unconstrained — use `total[El = …](…)`" where
        // its member twin named the missing provision (MEASURED).
        let carrier_at = match clause_named_type_param(kb, &carrier_at) {
            Some(vid) => Value::term(type_param_var_term(kb, Var::Global(vid))),
            None => carrier_at,
        };
        let carrier_ty = resolve_type_deep_value(kb, subst, &carrier_at);
        if view_contains_type_param(kb, &carrier_ty) {
            continue;
        }
        return Some((spec, carrier_param, carrier_ty));
    }
    None
}

fn argument_typed_by_param(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    arg_tys: &[Option<Value>],
    carrier_tp: VarId,
) -> Option<Value> {
    params.iter().enumerate().find_map(|(i, (_, pty))| {
        (declared_type_param_vid(kb, pty) == Some(carrier_tp))
            .then(|| arg_tys.get(i).cloned().flatten())
            .flatten()
    })
}

/// WI-20261005-KSSA4 — the SORT's own `requires` clauses read as
/// [`bind_op_type_params_from_op_requires`] reads an operation's: where a call of one of
/// the sort's operations pins a clause's carrier, the spec at that carrier answers the
/// clause's other elements, and each naming a parameter OF THE SORT is bound from it.
///
/// `MappedStream requires Iterable[C = Source, Element = SourceElement, E = SourceEffects]`
/// and `map[Dst, EffP](s: Source, f: (x: SourceElement) -> Dst @ …)`: a call fixes a sort's
/// parameters afresh (proposal 070 §1.1), `s` says `Source`, and nothing the call passes
/// says the access effect of that source's walk — the clause does. Left open, the
/// requirement the call owes names an element nothing fixed and the call is refused
/// (§5.2), with the source's own provision saying which it is.
///
/// ONLY WHERE NO RECEIVER OF THE CALL READ A PROVISION OF THE CALLEE'S OWN SORT
/// (`carrier_bound`): a spec's operation called on a carrier takes the spec's parameters
/// from that carrier's provision of the spec ([`bind_spec_params_from_carrier`],
/// [`bind_spec_params_from_carrier_param`]) or from the caller's clause over it, and those
/// readers own their order against the argument loops.
pub(super) fn bind_sort_params_from_sort_requires(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    env: &TypingEnv,
    op: &OperationInfoFull,
    sort: Symbol,
    arg_tys: &dyn Fn(&KnowledgeBase, usize) -> Option<Value>,
    call_vars: &[VarId],
) {
    let mut own: Option<Vec<VarId>> = None;
    let mut tys: Option<Vec<Option<Value>>> = None;
    for entry in direct_requires_chain_rc(kb, sort).iter() {
        let Some((_, clause)) = unwrap_spec_view_value(kb, &entry.spec) else {
            continue;
        };
        if !clause_says_more_than_its_carrier(kb, entry.required_sort, &clause) {
            continue;
        }
        let own = own.get_or_insert_with(|| sort_param_vids(kb, sort));
        // MATERIALIZED on the first clause that could say anything, so a sort whose
        // clauses are all over a single parameter (`requires Eq[T = K]`) builds no table.
        let tys = tys.get_or_insert_with(|| {
            (0..op.params.len()).map(|i| arg_tys(kb, i)).collect()
        });
        let recv_ty = |kb: &KnowledgeBase, carrier_tp: VarId| {
            argument_typed_by_param(kb, &op.params, tys, carrier_tp)
        };
        bind_clause_params_at_carrier(
            kb,
            subst,
            Some(env),
            entry.required_sort,
            &clause,
            own,
            &recv_ty,
            call_vars,
        );
    }
}

/// [`bind_sort_params_from_sort_requires`] at a CONSTRUCTION of one of the sort's
/// entities, after its fields have bound what they say: `mapped(rest, fn)` over a `rest:
/// Stream[T = X, E = R]` fixes `Source` and `SourceElement`, no field is typed by the
/// source's access effect, and the sort's clause over `Source` says it is `R`. The carrier
/// is read off the substitution the fields filled.
///
/// NOTHING IS JUDGED HERE. A parameter a field fixed to another type than the clause says
/// is left as the field fixed it, and the instance built is then asked for the sort's
/// requirement ([`construction_meets_sort_requires`]): a `Mapped` over a source that walks
/// `Int64`s with a callback over `String`s owes `Walk` at that element, which nothing
/// provides.
pub(super) fn bind_sort_params_from_sort_requires_at_construction(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    env: Option<&TypingEnv>,
    sort: Symbol,
) {
    let mut own: Option<Vec<VarId>> = None;
    for entry in direct_requires_chain_rc(kb, sort).iter() {
        let Some((_, clause)) = unwrap_spec_view_value(kb, &entry.spec) else {
            continue;
        };
        if !clause_says_more_than_its_carrier(kb, entry.required_sort, &clause) {
            continue;
        }
        let own = own.get_or_insert_with(|| sort_param_vids(kb, sort));
        // What the fields — and an earlier clause — have said of each parameter so far.
        let said: Vec<(VarId, Value)> = own
            .iter()
            .filter_map(|v| {
                let bound = subst.resolve_as_value(*v)?;
                Some((*v, resolve_type_deep_value(kb, subst, &bound)))
            })
            .collect();
        let recv_ty = |_: &KnowledgeBase, carrier_tp: VarId| {
            said.iter()
                .find(|(v, _)| *v == carrier_tp)
                .map(|(_, ty)| ty.clone())
        };
        bind_clause_params_at_carrier(kb, subst, env, entry.required_sort, &clause, own, &recv_ty, &[]);
    }
}

/// Does `clause` bind more than one type parameter of `spec` — its carrier, and something
/// the carrier could determine? A clause over a single parameter (`requires Eq[T = K]`)
/// says nothing else, and an operation binding beside it is not an element.
fn clause_says_more_than_its_carrier(
    kb: &KnowledgeBase,
    spec: Symbol,
    clause: &[(Symbol, Value)],
) -> bool {
    clause
        .iter()
        .filter(|(key, _)| type_param_vid_in_sort(kb, spec, *key).is_some())
        .nth(1)
        .is_some()
}

/// The canonical variables of `sort`'s own type parameters. Asked only of a sort one of
/// whose own `requires` clauses could say a parameter — the readers above look at the
/// clauses first.
fn sort_param_vids(kb: &KnowledgeBase, sort: Symbol) -> Vec<VarId> {
    sort_type_params_as_pairs(kb, sort)
        .iter()
        .filter_map(|(_, t)| match kb.get_term(*t) {
            Term::Var(Var::Global(v)) => Some(*v),
            _ => None,
        })
        .collect()
}

/// ONE `requires` clause over `spec`, read at the carrier a call or a construction fixed:
/// each of the clause's other elements that names one of `bindable` — a type parameter of
/// the declaration that wrote the clause — is what the spec is at that carrier.
///
/// WHAT THE SPEC IS AT A CARRIER, from whichever of the two says it: the carrier's
/// provision, where its type is a sort ([`spec_instance_at_receiver`]); the caller's own
/// `requires` clause, where it is one of the caller's type parameters
/// ([`scope_clause_at_carrier`]). The second is what lets a bound be passed on —
/// `outer[Q, E2, R2](c: Q) requires FiniteCollection[C = Q, Element = E2, E = R2] =
/// total(c)` fixes `total`'s `El` and `R` at `E2` and `R2` (MEASURED without it: "expected
/// a type for 'El', got unconstrained", with the caller's clause saying which).
///
/// ONLY A PARAMETER STILL FREE IS BOUND, AND NOTHING IS JUDGED. One an argument has fixed —
/// a written bracket, a callback's parameter, a field's value — stays as fixed, whatever
/// the spec is at the carrier, and the requirement is then asked at that instance: by the
/// call's dictionary, or by the construction's own check
/// ([`construction_meets_sort_requires`]). That is the one judge of whether an instance has
/// its requirement. Held against the clause here as well, by identity of the two types, a
/// field value that conforms was refused: `seeded(source: opts(), seed: none)` fixes `El`
/// at an `Option` of nothing yet where the source's provision says `Option[T = Int64]`
/// (MEASURED).
///
/// `clause`: the clause's bindings, keyed by the spec parameter each is for, whichever
/// scope resolved the key ([`type_param_vid_in_sort`] reads both). `recv_ty`: the type the
/// call or the construction gave the type parameter the clause names as its carrier
/// ([`clause_carrier_param`]). `call_vars`: the variables the call minted for what its
/// constructed arguments leave free (WI-20261130-PNDTK, `CallOpening`) — at the carrier, a
/// member the clause binds may be one of them, which is a type of the call and is bound as a
/// determined one is.
#[allow(clippy::too_many_arguments)]
fn bind_clause_params_at_carrier(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    env: Option<&TypingEnv>,
    spec: Symbol,
    clause: &[(Symbol, Value)],
    bindable: &[VarId],
    recv_ty: &dyn Fn(&KnowledgeBase, VarId) -> Option<Value>,
    call_vars: &[VarId],
) {
    let Some(carrier_pvid) =
        clause_carrier_param(kb, spec).and_then(|p| type_param_vid_in_sort(kb, spec, p))
    else {
        return;
    };
    // Clause binding ↦ the spec parameter it is FOR, by VarId identity (the clause's
    // keys and the spec's declared parameters are resolved in two scopes).
    let clause_value = |kb: &KnowledgeBase, want: VarId| -> Option<&Value> {
        clause
            .iter()
            .find(|(p, _)| type_param_vid_in_sort(kb, spec, *p) == Some(want))
            .map(|(_, v)| v)
    };
    let Some(carrier_tp) =
        clause_value(kb, carrier_pvid).and_then(|t| clause_named_type_param(kb, t))
    else {
        return;
    };
    let Some(recv_ty) = recv_ty(kb, carrier_tp) else {
        return;
    };
    // A carrier typed by a parametric variant is its sort, and the sort's provision is
    // what says the spec's other elements ([`variant_type_at_its_sort`]).
    let recv_ty = variant_type_at_its_sort(kb, &recv_ty).unwrap_or(recv_ty);
    let instance = match spec_instance_at_receiver(kb, spec, carrier_pvid, &recv_ty) {
        Some(at) => at,
        None => {
            // A carrier that is no sort is a type parameter of the scope, and the scope's
            // own clause says what the spec is there. A value has no scope.
            let (Some(env), Value::Term { id: carrier, .. }) = (env, &recv_ty) else {
                return;
            };
            let own = scope_own_instance_at_carrier(kb, env, spec, carrier_pvid, *carrier);
            let Some(scope) =
                own.or_else(|| {
                    scope_clause_at_carrier(
                        kb,
                        env,
                        spec,
                        carrier_pvid,
                        *carrier,
                        OmittedMembers::Unread,
                    )
                })
            else {
                return;
            };
            let mut at = Substitution::new();
            for (pvid, value) in scope.bindings {
                at.bind_value(kb, pvid, value);
            }
            at
        }
    };
    for (spec_param, _) in sort_type_params_as_pairs(kb, spec).to_vec() {
        let Some(pvid) = type_param_vid_in_sort(kb, spec, spec_param) else {
            continue;
        };
        if pvid == carrier_pvid {
            continue;
        }
        let Some(target) = clause_value(kb, pvid)
            .and_then(|t| clause_named_op_type_param(kb, t, bindable))
            .filter(|target| subst.resolve_as_value(*target).is_none())
        else {
            continue;
        };
        let member = short_name_of(kb.local_name_of(spec_param)).to_owned();
        // A ROW PARAMETER OF THE SPEC IS READ AS A ROW ([`effect_row_param_value`]): over a
        // bare receiver `s: Stream` the access effect is the projection `s.E`, which in a
        // row is an atom, and the parameter it lands on is a row's tail.
        //
        // ONLY A TYPE THE CARRIER DETERMINES. A parameter of the carrier the call left
        // open, another sort's parameter a provision names: nothing to bind to. A variable
        // the call minted for a slot its construction left free is a type of the call
        // (`call_vars`): `requires Store2[C = P, Val = E]` over `addP(qnil, 5, [])` binds `E`
        // to `qnil`'s opened `T`, which `5` then fixes. Skipped, `E` was fixed apart from the
        // slot, the slot closed to `[]`'s placeholder, and a stack holding `5` left the call
        // as a stack of every element (MEASURED, review of WI-20261130-PNDTK).
        //
        // DETERMINED AS THE TYPE READS, WHICHEVER CARRIER IT RIDES ([`type_is_determined`]):
        // nothing in it is a variable or a parameter. A row that names a place — `{Modify[k]}`,
        // the transform of a mapped stream that writes a cell — is as determined as `{}`, and
        // rides an occurrence. Asked the argument check's question instead (is the value it
        // holds CLOSED), such a row was no answer, and the parameter it fixes was reported as
        // fixed by nothing.
        let Some(said) = instance
            .resolve_as_value(pvid)
            .map(|bound| {
                let bound = resolve_type_deep_value(kb, &instance, &bound);
                effect_row_param_value(kb, spec, &member, bound)
            })
            .filter(|said| {
                type_is_determined(kb, said)
                    || resolved_var(kb, said).is_some_and(|v| call_vars.contains(&v))
            })
        else {
            continue;
        };
        if !occurs_in_view(kb, target, &said) {
            subst.bind_value(kb, target, said);
        }
    }
}

/// The parameter of `spec` a `requires` clause's CARRIER goes in: the one its operations
/// receive on ([`spec_carrier_param`]), wherever it is declared; for a spec none of whose
/// operations receives on a parameter, its first.
///
/// ONE READER for everything that reads a clause at a carrier — the binder above, the
/// licence of a call on a parameter ([`enclosing_requires_licensing_clause`]), the
/// completion of a requirement the clause leaves elements of unwritten, and the diagnostic
/// that names a missing provision — so they cannot take two parameters for it. Read as the
/// FIRST parameter, as each of them once did, a spec declaring its carrier second was
/// answered about another parameter: `f(foo(), bar())` under `requires Sp3[A = X, C = P, B
/// = El]` was told "`Foo` provides no `Sp3`", `Foo` being the `A` (MEASURED).
pub(super) fn clause_carrier_param(kb: &KnowledgeBase, spec: Symbol) -> Option<Symbol> {
    spec_carrier_param(kb, spec)
        .or_else(|| sort_type_params_as_pairs(kb, spec).first().map(|(p, _)| *p))
}

/// What the provision of `spec` at a receiver of type `recv_ty` binds the spec's parameters
/// to, as a substitution over the spec's own parameter variables — `None` where the
/// receiver's sort provides no `spec`, by its own provision, through a chain, or by a
/// witness.
///
/// It is the reading a call of one of `spec`'s own operations on that receiver makes
/// ([`bind_spec_params_from_carrier_param`], then the late ground values of
/// [`bind_ground_value_params_from_provider`]), taken into a substitution of its own, so a
/// requirement over `spec` is read at a carrier as the spec's own call is: a witness's
/// bindings at the receiver's arguments, a binding naming this instance as the receiver's
/// type, a slot the receiver leaves out as a variable of the call. The carrier parameter
/// is left unbound — the receiver's type is its value.
pub(super) fn spec_instance_at_receiver(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    carrier_pvid: VarId,
    recv_ty: &Value,
) -> Option<Substitution> {
    let carrier_sym = sort_functor_of_view(kb, recv_ty)?;
    let mut visited: SmallVec<[Symbol; 8]> = SmallVec::new();
    let view = transitive_provision_view(kb, spec, carrier_pvid, carrier_sym, &mut visited)?;
    let mut at = Substitution::new();
    bind_spec_params_from_carrier_param(
        kb,
        &mut at,
        spec,
        carrier_sym,
        carrier_pvid,
        recv_ty,
        view.clone(),
        None,
    );
    bind_ground_value_params_from_provider(kb, &mut at, spec, &view);
    Some(agreed_by_every_provision(kb, spec, carrier_pvid, carrier_sym, recv_ty, at))
}

/// [`spec_instance_at_receiver`]'s reading with every parameter left out that the
/// provisions covering the receiver do NOT AGREE ON.
///
/// The view the reading takes is one provision's: the carrier's own where it has one,
/// else the first witness found ([`provision_binds_param_to_carrier`]). Two witnesses may
/// provide one spec at one carrier (§8.7 — the call selects), and they may bind another
/// parameter differently: `ScaleF provides Scale[V = Vec3, F = Float]` beside `ScaleI
/// provides Scale[V = Vec3, F = Int64]`. A requirement over that carrier names neither, so
/// which `F` it is at is not said by the first of them written — taken from it, the
/// parameter was fixed and the dictionary then built at that witness, the choice made by
/// declaration order. A parameter they disagree on is left for the call to say, and
/// unsaid it is the unconstrained element of §5.2. One covering provision is the common
/// case and costs the scan that finds no second.
fn agreed_by_every_provision(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    carrier_pvid: VarId,
    carrier_sym: Symbol,
    recv_ty: &Value,
    at: Substitution,
) -> Substitution {
    let covering = witnesses_covering(kb, recv_ty, carrier_sym, spec);
    let own = carriers_own_provision_qualifies(kb, spec, carrier_pvid, carrier_sym);
    if covering.len() + usize::from(own) < 2 {
        return at;
    }
    // Each covering row's bindings, decoded once for every parameter asked of them.
    let rows: Vec<SmallVec<[(Symbol, Value); 2]>> =
        covering.iter().map(|(row, _)| row.bindings(kb)).collect();
    let mut agreed = Substitution::new();
    for (param, _) in sort_type_params_as_pairs(kb, spec).to_vec() {
        let Some(pvid) = type_param_vid_in_sort(kb, spec, param) else {
            continue;
        };
        let Some(said) = at.resolve_as_value(pvid) else {
            continue;
        };
        let said = resolve_type_deep_value(kb, &at, &said);
        let mut all = true;
        for ((_, instantiated), bindings) in covering.iter().zip(&rows) {
            let written = bindings
                .iter()
                .find(|(key, _)| type_param_vid_in_sort(kb, spec, *key) == Some(pvid))
                .map(|(_, v)| v.clone());
            let same = match written {
                Some(written) => {
                    let theirs = resolve_type_deep_value(kb, instantiated, &written);
                    types_agree(kb, &said, &theirs)
                }
                None => false,
            };
            if !same {
                all = false;
                break;
            }
        }
        if all {
            agreed.bind_value(kb, pvid, said);
        }
    }
    agreed
}

/// WI-424 — ground a spec's sort params from the carrier's provision for a
/// CARRIER-PARAM receiver call (`find(xs, pred)` on a `List[Int64]` via
/// `provides Iterable[C = List[T], Element = T, E = {}]`): a provision binding
/// that is a carrier-param REF reads the receiver's own type-arg
/// (`Element ↦ T ↦ Int64`); a GROUND binding (the written `{}` row) binds
/// verbatim. Unlike [`bind_spec_params_from_carrier`] part (a), a ground row
/// DOES bind onto the spec's own param var here: for the carrier-param shape
/// the spec's `E` IS the op's declared effect row (`find … effects E`), and
/// leaving it unbound is exactly the `?_` leak this closes. A non-ground
/// non-ref binding (the carrier application `C ↦ List[T]` itself, or a
/// compound still mentioning carrier params) is skipped — `C` binds from
/// ordinary argument unification.
pub(super) fn bind_spec_params_from_carrier_param(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    spec_sort: Symbol,
    carrier_sym: Symbol,
    carrier_pvid: VarId,
    recv_ty: &Value,
    view_bindings: SmallVec<[(Symbol, Value); 2]>,
    recv_arg_sym: Option<Symbol>,
) -> bool {
    let recv_bindings = parameterized_vid_bindings(kb, recv_ty, carrier_sym);
    // WI-20260828-57MRM — a WITNESS provision's head is a TEMPLATE over the witness sort's
    // own binder, so INSTANTIATE it against the receiver before reading any binding. Empty
    // for an ordinary `provides` (bare carrier reference, nothing to instantiate), so the
    // non-witness path is unchanged.
    let instantiation = witness_instantiation(
        kb,
        spec_sort,
        carrier_sym,
        carrier_pvid,
        &view_bindings,
        &recv_bindings,
    );
    // WI-20261215-AEZR4 — THE PROVIDER'S TYPE-VARS AT THIS CALL ARE THE CHOICE THE RECEIVER IS
    // ([`ProviderChoice`]): the carrier binding matched against the receiver's type. Read at the
    // receiver's slots by name, `Swap.unswap(q)` behind `To = Pair[A = B, B = A]` took `From` as
    // `q`'s own type, where at the choice `q` is it is `q`'s two arguments swapped, and was
    // refused, "requirement … cannot be supplied" (MEASURED); and `Rel.op(car(v: 1, w: "s"),
    // "t")` behind `C = Car[V = Int64, W = V], D = V` held `d` to the `V` slot's `Int64`. A
    // carrier binding that writes the carrier at its own parameters is the slots as before, and
    // so is a witness's, instantiated at them above. One that is no application of the carrier —
    // a composed self-reference by an intermediate's name (`C = Stream`, read from `List`) — is
    // the carrier at its own parameters too ([`composed_self_reference`]).
    let own_binding =
        carrier_binding_of_own(kb, spec_sort, carrier_pvid, carrier_sym, &view_bindings);
    let choice = match (&instantiation, own_binding.as_ref()) {
        (None, Some(carrier_binding)) => {
            match ProviderChoice::matched(kb, carrier_sym, carrier_binding, recv_ty) {
                Some(choice) => choice,
                // The receiver is no instance of the carrier binding: the provision does not
                // answer it, and binds nothing for it — the provider matcher refuses the goal.
                None => return false,
            }
        }
        _ => ProviderChoice::at_slots(recv_ty),
    };
    let recv_bindings = choice.bindings(kb, carrier_sym);
    let mut any = false;
    // Whether the view is the carrier's OWN provision — written inside the carrier — or a
    // witness's (computed on demand).
    let mut own_provision: Option<bool> = None;
    // WI-20261001-80ZV8 — WHAT A COMPOUND BINDING STILL HOLDS OF ITS DECLARATION IS OPENED FOR
    // THIS CALL (user, 2026-10-04: "now we open variables, so it should be fresh variables").
    // Two things can be left once the receiver's type arguments are in: a parameter of the
    // carrier the receiver does not write, and a variable the provision itself wrote (`?`).
    // Both belong to the declaration, which every call shares, so neither may be bound as it
    // stands — and each is ONE fresh variable for the call, shared by every binding of this
    // provision that names it (`call_bindings` for the first, `opening` for the second).
    let opening = ProvisionOpening::of(kb, view_bindings.iter().map(|(_, v)| v));
    let mut call_bindings: Option<Vec<(VarId, Value)>> = None;
    for (spec_param_sym, carrier_value) in view_bindings {
        let spec_vid = type_param_vid_in_sort(kb, spec_sort, spec_param_sym);
        // (the carrier-param skip below runs BEFORE any instantiation: for a witness that
        // binding is the largest term in the head, and rewriting it would hash-cons a copy
        // that is discarded on the very next line.)
        // The CARRIER param itself (`FiniteCollection.C`) is bound by ordinary
        // argument unification against the receiver, NOT from the provision: its
        // provider binding is the carrier-sort application (`C ↦ Map`, or the
        // transitive `C ↦ List[T = T]` for a List), and grounding+binding that
        // would pin `C` to the wrong sort and conflict with the receiver arg. Skip
        // it. (Pre-WI-593 a non-ground, non-ref `C` binding fell through the `None`
        // arm; the explicit skip preserves that intent now that the WI-593 compound
        // arm below would otherwise ground it.)
        if spec_vid == Some(carrier_pvid) {
            continue;
        }
        // WI-20260828-57MRM — INSTANTIATE the witness's head binding against the receiver.
        //
        // The result is the receiver's own type-arg, so it must NOT then be run through the
        // carrier-keyed classification below: that asks `typaram_ref_vid(value, carrier_sym)`,
        // and a rewritten `Int64` is ref-shaped but is not a param OF THE CARRIER, so it
        // would answer `None` and the binding would be DROPPED. MEASURED — a `String` was
        // accepted where the witness pins `Element = Int64`, which the un-instantiated read
        // had refused. A rewritten value that is GROUND is already the answer; bind it.
        //
        // FROM HERE THE BINDING IS READ ON WHATEVER CARRIER IT RIDES. As stored it is a
        // term; with a receiver's argument in it, it is what that argument makes it — a row
        // around `Modify[k]` is an occurrence — and every reading below answers for it as
        // for the term.
        let stored = carrier_value;
        let binding: Value = match &instantiation {
            Some((witness_params, wsubst)) => {
                match apply_witness_instantiation(kb, &stored, witness_params, wsubst) {
                    Some(rewritten) => {
                        let unchanged =
                            value_identity_key(&rewritten) == value_identity_key(&stored);
                        if !unchanged && type_is_ground(kb, &rewritten) {
                            if let Some(spec_vid) = spec_vid {
                                if subst.resolve_as_value(spec_vid).is_none()
                                    && !occurs_in_view(kb, spec_vid, &rewritten)
                                {
                                    subst.bind_value(kb, spec_vid, rewritten);
                                    any = true;
                                }
                            }
                            continue;
                        }
                        rewritten
                    }
                    None => stored,
                }
            }
            None => stored,
        };
        // WI-600: match the carrier-side value's type-param leaves by the CARRIER
        // sort's canonical `Var::Global` VarId (identity), not short name. The
        // ref-SHAPE gate (not "resolves to a carrier param") drives the branch: a
        // ref shape naming a concrete leaf (`Int64`) resolves to no VarId, finds no
        // receiver arg, and is skipped — it must NOT fall to the ground-verbatim arm
        // (WI-383 reserves ground value-params to the late pass).
        // WI-20260929-0RP29 — a binding naming the CARRIER ITSELF for another spec parameter
        // (`B ↦ Car` beside the receiver's `A ↦ Car`): ref-shaped when bare, yet no parameter
        // OF the carrier, so the arm below dropped it and the call held `b` to nothing —
        // `Rel.mix(k1, k2)` over two instances, even `Rel.mix(k1, 5)`, loaded and crashed
        // (MEASURED). Where the provision is the carrier's OWN — written inside the carrier —
        // the carrier at its own parameters (`B = Self`) is THIS instance: the receiver's type,
        // whichever parameter it binds. The carrier's BARE name is an instance of its own,
        // which the argument fills — in a WITNESS's provision, written in another sort, and
        // since proposal 070's stage (e) in the carrier's own (until then the bare name there
        // was this instance too: §3's tie, on the `provides` side).
        // AT ANY DEPTH, as the rule reads the binding ([`this_instance_binding_at`]): `B =
        // List[T = Self]` is a list of THIS instance and `B = Car[V = V]` this instance
        // whatever the receiver's argument is — held to a top-level binding, the first was
        // expanded below as an independent instance and the second bound only where the
        // receiver's arguments were ground (MEASURED: `Rel.mix(k1, k2)` over `k1: Car[V = W]`
        // passed a second instance to the member the rule admits as tied).
        if let Some(spec_vid) = spec_vid.filter(|v| subst.resolve_as_value(*v).is_none()) {
            let carrier_canon = kb.canonical_sort_sym(carrier_sym);
            let instance = if !holds_carrier(kb, &binding, carrier_canon) {
                None
            } else if let Some(this) = (*own_provision.get_or_insert_with(|| {
                carriers_own_provision_qualifies(kb, spec_sort, carrier_pvid, carrier_sym)
            }))
            .then(|| this_instance_binding_at(kb, carrier_sym, &binding, &choice))
            .flatten()
            {
                Some(once_per_call(kb, &this))
            } else if extract_sort_ref_sym(kb, &binding).is_some()
                && sort_application_parts(kb, &binding)
                    .is_some_and(|(s, _)| kb.canonical_sort_sym(s) == carrier_canon)
            {
                // THE CARRIER'S NAME ALONE — or an alias of it — is the carrier at slots of its
                // own (proposal 070 §1.3), in its own provision as in a witness's: an instance
                // the argument fills. Bound here, expanded, because the arm below reads a bare
                // name as a ref-shaped leaf and leaves it for the late pass — by which time the
                // argument has bound the parameter, and `Rel.mix(x, 5)` loaded behind `B = Car`
                // (MEASURED, with the loader no longer writing the `?` into such a reference).
                Some(expand_sort_application(kb, &binding).unwrap_or_else(|| binding.clone()))
            } else {
                None
            };
            if let Some(instance) = instance {
                if !occurs_in_view(kb, spec_vid, &instance) {
                    subst.bind_value(kb, spec_vid, instance);
                    any = true;
                }
                continue;
            }
        }
        let concrete: Option<Value> = if typaram_occurrence_sym(kb, &binding).is_some() {
            // A ref SHAPE (`Element ↦ T`, `E ↦ Stream.E`, or a concrete leaf `Int64`).
            match typaram_ref_vid(kb, &binding, carrier_sym) {
                // A genuine carrier param (`Stream.T` / `Stream.E`): read the receiver's
                // written type-arg, on the carrier it rides.
                Some(vid) => recv_bindings
                    .iter()
                    .find(|e| e.0 == vid)
                    .map(|e| e.1.clone())
                    // WI-612: the receiver left this carrier param ABSTRACT (unwritten —
                    // `s : Stream[T = Int64]` writes no `E`), so there is no type-arg to
                    // read and the param would leak `?_`. For an EFFECT-ROW param (the only
                    // one with no other binder — `sort_param_is_effect_row`) whose receiver
                    // is a stable value reference, that param's value IS the receiver's own
                    // projection `s.<member>` (path-dependent: `s`'s abstract `Stream.E`,
                    // viewed from outside, is definitionally `s.E`). Bind it to that
                    // projection — built exactly as the WI-459 call-site re-key does
                    // (`ExprCarried{Ref(arg), member}`) — so an abstract access row
                    // `Iterable.E` threads as `s.E` and matches a declared `effects s.E`.
                    // A non-var receiver (`recv_arg_sym` None) or a non-effect param stays
                    // unbound and surfaces the usual loud `undeclared`/`unconstrained`.
                    //
                    // The receiver's own `s.E` is the parameter's value only where the carrier
                    // binding writes the parameter at its own slot (`ES = {ES}`, as `Self` writes
                    // every one): elsewhere the projection by the parameter's name would read
                    // another slot's row (WI-20261215-AEZR4; gated on the choice being the
                    // receiver's slots alone, an own-slotted row of a binding matched otherwise
                    // lost it — found by /code-review).
                    .or_else(|| {
                        let own_slot = choice.reads_slots()
                            || own_binding
                                .as_ref()
                                .is_some_and(|b| writes_at_own_slot(kb, b, carrier_sym, vid));
                        let arg_sym = recv_arg_sym.filter(|_| own_slot)?;
                        let param_sym = typaram_occurrence_sym(kb, &binding)?;
                        let member_name = short_name_of(kb.local_name_of(param_sym)).to_owned();
                        // Positively verify the row is UNWRITTEN on the receiver, by the
                        // member's name as well as by its variable: a row the receiver wrote
                        // under a key `recv_bindings` could not resolve to a parameter is
                        // still written, and a projection `s.E` over it would be spurious.
                        if extract_type_param(kb, recv_ty, &member_name).is_some()
                            || !sort_param_is_effect_row(kb, carrier_sym, &member_name)
                        {
                            return None;
                        }
                        let member = kb.intern(&member_name);
                        let recv_term = kb.alloc(Term::Ref(arg_sym));
                        Some(Value::term(kb.make_expr_carried(recv_term, member)))
                    }),
                // A sort that leaves a slot open (`B = Other`, which `Other[W = ?]` is) is an
                // instance the argument fills, bound expanded as a ground binding is below.
                // Left to the late pass, the argument had bound the parameter first and was
                // compared with nothing: `Rel.mix(c, 5)` loaded behind `B = Other`.
                None if !slot_is_higher_kinded(kb, spec_sort, spec_param_sym)
                    && leaves_a_slot_open(kb, &binding) =>
                {
                    Some(expand_sorts_deep(kb, &binding, SlotVar::Flexible))
                }
                // WI-20261024-XGRKZ — A HIGHER-KINDED SLOT TAKES THE CONSTRUCTOR UNAPPLIED
                // (`F = Option` of `Car provides Lift[C = Self, F = Option]`): bound as written,
                // the bare sort, which is what unification binds `F` to from an argument
                // `Option[T = Int64]` at `F[T = Int64]`. So an argument typed by `F[T = …]` is
                // checked at the constructor's application (`validate_arg_against_param`).
                // Left to the late pass, an argument that does not itself name the constructor
                // was typed with `F` free and compared with nothing: the bare `5` of
                // `Lift.lift(car(n: 1), 5)` reached `Car`'s member unwrapped, where `Option[T =
                // Int64]` wraps it (MEASURED). A sort that is no constructor of the slot's kind
                // (`F = Int64`, declaring no parameter) is not bound here: applied, it would be
                // the malformed `Int64[T = Int64]` an argument is checked against.
                None if extract_sort_ref_sym(kb, &binding)
                    .is_some_and(|s| constructor_fits_slot(kb, spec_sort, spec_param_sym, s)) =>
                {
                    Some(binding.clone())
                }
                // A ref-shaped CONCRETE leaf (`Int64`) that is not one of the carrier's
                // params: skip here — WI-383 reserves ground value-params to the late pass.
                None => None,
            }
        } else if type_is_ground(kb, &binding) {
            // A ground provider value, bound ONCE per call with each unwritten slot a fresh
            // variable — every parameter typed by it reads that one type (`x: T, y: T` at `T =
            // Pair[A = Box, B = Int64]` take one `Box`, as the self-receiver path and the
            // declaration rule tie them). Bound as written and expanded per occurrence it
            // admitted two, and a member tying them crashed (WI-20260929-0RP29, MEASURED). A
            // written row (`{}`) has no slot and is bound as written.
            Some(expand_sorts_deep(kb, &binding, SlotVar::Flexible))
        } else {
            // WI-593: a COMPOUND provider binding still mentioning the carrier's own
            // params (`Map provides FiniteCollection[Element = Pair[A = K, B = V]]`).
            // Substitute the receiver's type-args (`K ↦ Int64, V ↦ Int64`) into it.
            let at_receiver = substitute_carrier_params(kb, &binding, carrier_sym, &recv_bindings);
            // DETERMINED, not concrete ([`type_value_is_ground_g`], WI-1059): a slot the
            // receiver fills with the CALLER's own type parameter (`m: MapLike[K = Int64, V
            // = W]`) is a rigid, which nothing later can decide — the binding is as known as
            // it will ever be, and is the common case, bound as it stands.
            if type_is_determined(kb, &at_receiver) {
                Some(at_receiver)
            } else {
                // NOT DETERMINED — AND BOUND ALL THE SAME. It used to be skipped here: "a
                // carrier param left unresolved means the receiver did not pin it, so skip
                // (the spec param stays unbound → a LOUD `unconstrained`, never a
                // silently-wrong carrier-relative `?_`)". The loud error never came where
                // an ARGUMENT is typed by the spec parameter: the argument bound it instead,
                // and was then compared with nothing — `Rel.mix(x, 5)` loaded behind `B =
                // Car[V = ?]`, and `Coll.has(m, 5)` behind `Element = Pair[A = K, B = V]`
                // inside an operation generic in `V` (MEASURED; the second older than this
                // ticket, and read as open only because a rigid counted as a variable).
                //
                // The skip's worry was the DECLARATION's variable reaching one call's types.
                // Opened, it does not: each carrier parameter the receiver leaves out and
                // each variable the provision wrote is a fresh variable of this call. What
                // is then still open in the binding is the call's own — a type the receiver
                // has not inferred yet — and binding it is how the argument gets to say it.
                let bindings = match &mut call_bindings {
                    Some(bindings) => bindings,
                    unset => {
                        let mut all = recv_bindings.clone();
                        for (_, canonical) in sort_type_params_as_pairs(kb, carrier_sym).iter() {
                            let Term::Var(Var::Global(vid)) = kb.get_term(*canonical) else {
                                continue;
                            };
                            let vid = *vid;
                            if !all.iter().any(|(written, _)| *written == vid) {
                                let fresh = kb.fresh_var(vid.name());
                                all.push((
                                    vid,
                                    Value::term(kb.alloc(Term::Var(Var::Global(fresh)))),
                                ));
                            }
                        }
                        unset.insert(all)
                    }
                };
                let at_call = substitute_carrier_params(kb, &binding, carrier_sym, bindings);
                Some(match &opening {
                    Some(opening) => opening.open_value(kb, &at_call, None),
                    None => at_call,
                })
            }
        };
        let Some(concrete) = concrete else { continue };
        if let Some(spec_vid) = spec_vid {
            if subst.resolve_as_value(spec_vid).is_none()
                && !occurs_in_view(kb, spec_vid, &concrete)
            {
                subst.bind_value(kb, spec_vid, concrete);
                any = true;
            }
        }
    }
    any
}

/// WI-20261215-AEZR4 — does the carrier binding `binding`, an application of `carrier`, write the
/// carrier's parameter `vid` at its own slot — `T = T`, a row's `R = {R}`, as `Self` writes every
/// one — so that a receiver's argument there is the parameter's value?
fn writes_at_own_slot(kb: &mut KnowledgeBase, binding: &Value, carrier: Symbol, vid: VarId) -> bool {
    let Some((_, written)) = sort_application_parts(kb, binding) else {
        return false;
    };
    own_params_of(kb, carrier).into_iter().any(|(q, own)| {
        own == vid
            && written.iter().any(|(k, v)| {
                short_name_of(kb.local_name_of(*k)) == short_name_of(kb.local_name_of(q))
                    && (declared_type_param_vid(kb, v) == Some(vid) || braced_row_var(kb, v) == Some(vid))
            })
    })
}

/// WI-20261215-AEZR4 — the CARRIER BINDING of a provision view `view` of `spec_sort` at
/// `carrier_sym`: its binding of the spec parameter the receiver is typed by (`carrier_pvid`),
/// where that is an application of the carrier itself by its own name, bare or written — the
/// binding a receiver is matched against for the choice of the carrier's type-vars it is
/// ([`ProviderChoice`]). `None` for any other binding: a self-reference by an intermediate's
/// name, an alias of the carrier — read at the receiver's slots, as the member rule's reader
/// ([`composed_self_reference`], `ProjectionReader::declared_view`) reads it: the two must name
/// the same bindings, or the rule admits a member against a reading the call does not make.
pub(super) fn carrier_binding_of_own(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    carrier_pvid: VarId,
    carrier_sym: Symbol,
    view: &[(Symbol, Value)],
) -> Option<Value> {
    let (_, binding) = view
        .iter()
        .find(|(p, _)| type_param_vid_in_sort(kb, spec_sort, *p) == Some(carrier_pvid))?;
    composed_self_reference(kb, carrier_sym, binding).then(|| binding.clone())
}

/// WI-20261024-XGRKZ — is `ctor` a constructor of the kind of `spec_sort`'s parameter `slot`:
/// a higher-kinded slot (`F` of `Lift[C, F[T]]`), and a concrete sort declaring as many
/// parameters as it does — the kind kernel-language §5.2 asks of a higher-kinded parameter's
/// default, "a sort declaring as many parameters, written bare"?
fn constructor_fits_slot(kb: &KnowledgeBase, spec_sort: Symbol, slot: Symbol, ctor: Symbol) -> bool {
    !is_sort_param_symbol(kb, ctor)
        && kb.has_kind(ctor, crate::intern::SymbolKind::Sort)
        && kb
            .type_arg_owner(spec_sort)
            .and_then(|sort| kb.type_param_sym_of(sort, short_name_of(kb.local_name_of(slot))))
            .is_some_and(|param| {
                let arity = kb.type_param_syms_of(param).len();
                arity > 0 && arity == kb.type_param_syms_of(ctor).len()
            })
}

/// WI-593 — substitute a carrier's receiver-side type-args into a COMPOUND
/// provider-view binding, producing the PLAIN type the rest of the typer
/// compares against. A provision can map a spec parameter to a term that still
/// mentions the carrier's OWN params (`Map provides FiniteCollection[Element =
/// Pair[A = K, B = V]]`); to ground `Element` at a concrete `Map[K = Int64, V =
/// Int64]` call, each carrier-param leaf (`K` / `V`) is replaced by the receiver's
/// type-arg. WI-600: leaves are matched by the carrier sort's canonical
/// `Var::Global` VarId (identity via [`typaram_ref_vid`]), not by short name, and
/// `recv_bindings` is keyed by that same VarId. A leaf absent from `recv_bindings`
/// is left intact, so the caller's groundness check rejects a partially-
/// substituted result rather than binding a carrier-relative var.
///
/// THE RECEIVER'S ARGUMENT GOES IN ON THE CARRIER IT RIDES, and the binding comes out on
/// the carrier its form then takes ([`rewrite_binding_leaves`]): `Wrap provides Walk[E =
/// {A, B}]` at a receiver `Wrap[A = {Modify[k]}, B = {}]` is the row `{Modify[k]}`, on the
/// occurrence carrier the argument rides. Where every argument is a term the result is the
/// hash-consed term it always was.
///
/// WI-600: the provider fact now stores a compound binding as the PLAIN
/// parameterized term `Fn{Pair, A = K, B = V}` (the loader no longer wraps a nested
/// binding value in a `reflect.SortView`; see `sort_binding_to_value`) — a value-in-type
/// one too since WI-20260924-F3FYJ, whose provision `lower_value_or_gate` files as a term
/// fact like any other. So a compound reaching here is always this plain `Fn` (an
/// over-applied one included: the argument no parameter took is refused where it is
/// written and not built, WI-20260929-AAQT5) — the generic recursion below handles it
/// with no `SortView` unwrap / rebuild.
pub(super) fn substitute_carrier_params(
    kb: &mut KnowledgeBase,
    binding: &Value,
    carrier_sym: Symbol,
    recv_bindings: &[(VarId, Value)],
) -> Value {
    rewrite_binding_leaves(kb, binding, &|kb, leaf| {
        carrier_param_leaf_binding(kb, leaf, carrier_sym, recv_bindings)
    })
    .unwrap_or_else(|| binding.clone())
}

/// [`substitute_carrier_params`]' leaf set: the receiver's type-arg for a carrier-parameter
/// occurrence, in either of its two spellings; `None` for anything else, which the walk
/// descends ([`rewrite_type_leaves`]) — any other compound keeps its functor.
fn carrier_param_leaf_binding<V: TermView>(
    kb: &KnowledgeBase,
    leaf: &V,
    carrier_sym: Symbol,
    recv_bindings: &[(VarId, Value)],
) -> Option<Value> {
    // (1) A carrier-param leaf (`K`) → the receiver's type-arg, keyed by the
    //     carrier sort's canonical param VarId.
    if let Some(vid) = typaram_ref_vid(kb, leaf, carrier_sym) {
        if let Some((_, bound)) = recv_bindings.iter().find(|e| e.0 == vid) {
            return Some(bound.clone());
        }
    }
    // (1b) WI-590 — the same leaf in its OTHER SPELLING. A carrier parameter is a
    //      `Ref(symbol)` in a type-argument slot but the bare `Var(Global(vid))` a row TAIL
    //      carries (`{ES}` lowers to `open[tail = Var]`, the tail anonymous — its name is
    //      `_`). `typaram_ref_vid` reads only the first, so a row-valued provision binding
    //      walked to its leaves and substituted NOTHING, stayed non-ground, and the spec's
    //      row leaked `?_`.
    //
    //      No name is involved here and none should be: `recv_bindings` is keyed by the
    //      carrier's own param VarIds and VarIds are unique, so matching the tail's vid
    //      against them is exact.
    //
    //      MEASURED on a two-hop provision (`Wrap provides Str`, `Str provides Iter`, call
    //      `Iter.iter(w)`): composition already produced the right thing — the view's
    //      `Element` came out as `Wrap.T` and the row's tails as Wrap's OWN param vars — and
    //      only this read was missing. It went unnoticed while every route to such a call
    //      arrived with the intermediate's static type, which is a ONE-hop provision whose
    //      binding is a plain `Ref`.
    match leaf.head(kb) {
        ViewHead::Var(Var::Global(v)) => recv_bindings
            .iter()
            .find(|e| e.0 == v)
            .map(|e| e.1.clone()),
        _ => None,
    }
}

/// WI-20261104-G36KK — `member` of `spec` at a receiver of type `recv` whose sort is `carrier`, read
/// off the carrier's OWN provisions of `spec` as the spec's own call on that receiver reads them:
/// each own provision whose carrier binding the receiver's type meets — the carrier bare (an
/// instance of its own), at its own parameters (`Self`), or at an application the receiver is,
/// met as [`witnesses_covering`] meets a witness's — at the receiver's type arguments
/// ([`binding_at_receiver_arguments`]), where they say one type.
///
/// `None`, and the caller reads the provisions that answer the instance at the receiver
/// ([`member_through_lending_requirement`]), which weighs every one of them: where a WITNESS
/// provides `spec` at the receiver too — which provision the call's dictionary comes from is the
/// call's to say, by a selection or a requirement of the caller's, and two naming the member
/// apart leave it unread there; where no own provision meets the receiver; and where what they
/// say is no one type. Read off the carrier's merged own view, as a bare sort's member was, a
/// provision written at `Wrap[T = Int64]` was read at `Wrap[T = String]`, and one about every
/// `Wrap` where the call's dictionary was a witness's at `Wrap[T = Int64]` (MEASURED: `g(mks()) +
/// 1` and `g[Storage = W2](mkw()) + 1` loaded and failed at run time, and a pure `g(…)` raised
/// the witness's `Error`).
pub(super) fn own_provision_member_at(
    kb: &mut KnowledgeBase,
    carrier: Symbol,
    recv: &Value,
    spec: Symbol,
    member: &str,
) -> Option<Value> {
    let carrier_param = clause_carrier_param(kb, spec)?;
    let spec_canon = kb.canonical_sort_sym(spec);
    let carrier_canon = kb.canonical_sort_sym(carrier);
    let views: Vec<Value> = provides_rows_of_provider(kb, carrier)
        .filter(|row| kb.canonical_sort_sym(row.spec_base) == spec_canon)
        .map(|row| row.spec_view)
        .collect();
    let mut read: Option<Value> = None;
    for view in &views {
        // A provision names its carrier (WI-20260913-KXNEX). One this sort writes for another
        // sort's values is not about the receiver, and one at an application the receiver is not
        // does not answer it.
        let at = provision_binding_value_at_param(kb, carrier_param, view)?;
        if sort_functor_of_view(kb, &at).map(|s| kb.canonical_sort_sym(s)) != Some(carrier_canon) {
            continue;
        }
        // A parameter of the carrier is what the choice the receiver is fixes it to: a provision
        // holds at every choice of its provider's type-vars (kernel-language §8.7), and the
        // carrier binding matched against the receiver says which ([`ProviderChoice`],
        // WI-20261215-AEZR4) — under `C = Car[V = Int64, W = V]` the receiver's `W` is `V`, and
        // under `C = Wrap`, any `Wrap`, `Val = T` is no one type at a `Wrap[T = Int64]`. Read at
        // the receiver's slots, `P.Val` was the receiver's `T` there (the tie proposal 070
        // removed, WI-20260929-05ZQE). A receiver no instance of the binding is not answered.
        let Some(choice) = ProviderChoice::matched(kb, carrier, &at, recv) else {
            continue;
        };
        let (_, said) = spec_view_bindings_value(kb, view)
            .into_iter()
            .find(|(k, _)| kb.local_name_of(*k) == member)?;
        let fixed = choice.bindings(kb, carrier);
        let said = binding_at_receiver_arguments(kb, &said, carrier, &fixed)?;
        match &read {
            None => read = Some(said),
            Some(first) if views_structurally_equal(kb, first, &said) => {}
            Some(_) => return None,
        }
    }
    let read = read?;
    witnesses_covering(kb, recv, carrier, spec).is_empty().then_some(read)
}

/// WI-20261104-G36KK — a provision's binding of one of its spec's parameters, read at the choice of
/// `carrier_sym`'s type-vars a call's receiver is (`fixed`, [`ProviderChoice::bindings`]), as a
/// call of the spec's own operation on that receiver reads it (WI-593,
/// [`substitute_carrier_params`]): each parameter of `carrier_sym`'s own that the binding names is
/// what the choice fixes it to, as the receiver writes it — a type, the caller's own parameter or a
/// projection off one (`Wrap[T = Q.Val]`), the unknown a value's type opened for it (a bare `Wrap`
/// is `Wrap[T = ?T]`), or a variable the call fixes later (`nil` of a `Stk[T = ?]`). `Wrap provides
/// Storage[C = Self, Val = T]` read at `Wrap[T = Int64]` says `Val = Int64`, and the row `E = R` of
/// `provides Strm[C = Self, E = R]` at `Wrap[R = {Error}]` says `{Error}`.
///
/// `None` where the binding says no one type at this call: it names a parameter of the carrier
/// the choice does not fix — a bare carrier binding fixes none (`C = Wrap` is any `Wrap`) — or
/// one the receiver writes as a placeholder, which fixes nothing
/// (`box(v: "a")`'s unwritten `F`, a type compatible with anything); it holds a variable of its
/// own (`Val = ?e`, a `?T` named like a parameter) or another declaration's parameter, one for
/// every call. A higher-kinded parameter of the carrier applied (`Val = G[T = Int64]`) is the
/// receiver's constructor for it at those arguments ([`higher_kinded_at_receiver`]): `Option[T =
/// Int64]` at `Wrap[G = Option]` — kept as written it was the declaration's `G`, and checked
/// inside the sort declaring `G` the typer recursed without end (MEASURED). A binding naming none
/// of these is the binding as written. Read on the receiver as it stands: a caller walks it
/// through the call's substitution first.
///
/// THE READING OF A WALK, NOT OF A BINDER. [`provision_binding_at_receiver`] is what a call BINDS
/// a spec parameter to: it opens what the binding leaves of its declaration as fresh variables of
/// that one call ([`once_per_call`]). A projection is read by the grounding walk
/// ([`walk_type_deep_g`]), asked of one type as often as a call reads it: it mints nothing, so
/// two reads are one type, and what would need a fresh variable is a member it cannot read. A
/// call mints one where it binds a type parameter to a CONSTRUCTED argument (WI-20261130-PNDTK,
/// `CallOpening`): `nil`'s `Stk` binds `P` to `Stk[T = ?t]`, read here as `?t`. What the call
/// leaves unfixed closes back to a placeholder once its arguments are read, and is unread here: the
/// call reads its projections again then, and refuses a member that reads it.
pub(super) fn binding_at_receiver_arguments(
    kb: &mut KnowledgeBase,
    binding: &Value,
    carrier_sym: Symbol,
    fixed: &[(VarId, Value)],
) -> Option<Value> {
    let own = own_params_of(kb, carrier_sym);
    let unread = std::cell::Cell::new(false);
    let at = rewrite_binding_leaves(kb, binding, &|kb, leaf| {
        let vid = match leaf.head(kb) {
            // A variable is the carrier's parameter by IDENTITY only — a row's tail carries its
            // row parameter so; one the provision wrote is the provision's.
            ViewHead::Var(Var::Global(v)) if own.iter().any(|(_, o)| *o == v) => v,
            ViewHead::Var(_) => {
                unread.set(true);
                return None;
            }
            ViewHead::Functor {
                functor,
                pos_arity,
                named_arity,
            } if pos_arity + named_arity > 0 && is_sort_param_symbol(kb, functor) => {
                let applied =
                    higher_kinded_at_receiver(kb, leaf, functor, pos_arity, carrier_sym, fixed);
                if applied.is_none() {
                    unread.set(true);
                }
                return applied;
            }
            // `Ref(T)` in a type-argument slot ([`carrier_param_leaf_binding`]'s other spelling).
            _ => match typaram_ref_vid(kb, leaf, carrier_sym) {
                Some(vid) => vid,
                None => {
                    if is_type_param_view(kb, leaf) {
                        unread.set(true);
                    }
                    return None;
                }
            },
        };
        let arg = fixed
            .iter()
            .find(|(v, _)| *v == vid)
            .map(|(_, arg)| arg.clone())
            .filter(|arg| !type_mentions_type_var(kb, arg));
        if arg.is_none() {
            unread.set(true);
        }
        arg
    });
    (!unread.get()).then(|| at.unwrap_or_else(|| binding.clone()))
}

/// [`binding_at_receiver_arguments`] of an application `app` headed by a higher-kinded parameter
/// `head`: the constructor the choice `fixed` fixes `head` to, applied at `app`'s arguments, each
/// read at the choice too, as the grounding walk fills a marked carrier ([`walk_type_deep_g`],
/// WI-453, [`apply_constructor`]). `None` where `head` is no parameter of the carrier, the choice
/// fixes no constructor for it, or an argument is no type at this call.
fn higher_kinded_at_receiver(
    kb: &mut KnowledgeBase,
    app: &Value,
    head: Symbol,
    pos_arity: usize,
    carrier_sym: Symbol,
    fixed: &[(VarId, Value)],
) -> Option<Value> {
    if pos_arity > 0 {
        return None;
    }
    let head_ref = kb.alloc(Term::Ref(head));
    let vid = typaram_ref_vid(kb, &TermIdView(head_ref), carrier_sym)?;
    let (_, arg) = fixed.iter().find(|(v, _)| *v == vid)?;
    let ctor = constructor_of(kb, arg)?;
    let mut args: Vec<(Symbol, Value)> = Vec::new();
    for (k, child) in view_named_children(kb, app) {
        args.push((k, binding_at_receiver_arguments(kb, &child, carrier_sym, fixed)?));
    }
    apply_constructor(kb, &ctor, head, &args, crate::kb::node_occurrence::empty_span(), None)
}

/// WI-383 B — the LATE, GROUND-valued companion to [`bind_spec_params_from_carrier_param`].
/// Binds a spec value-param that is STILL FREE after the argument loops to its GROUND
/// provider-fact value (`fact Box[T = IntCell, V = Int64]` ⟹ `Box.V := Int64`). This is the
/// carrier-param read tie: a spec's `rd(target: T) -> V` consumed on a carrier whose provider
/// fact pins `V` to a concrete sort (`wi383_op_type_param_projection_test`). `V` appears only
/// in the RETURN, so no argument ever threads it; left free, the value-untied return is filled
/// from the caller's `expected`, accepting ANY declared return.
///
/// Why it is a SEPARATE late pass, not folded into the early
/// [`bind_spec_params_from_carrier_param`]:
///  - a leaf sort ref (`Int64`) is ref-SHAPED like a type-param ref
///    ([`typaram_occurrence_sym`] `Some`), so it takes the receiver-type-arg lookup path and
///    misses (it resolves to no carrier-param VarId, and a bare entity carrier has no type
///    args) — never reaching that fn's ground arm;
///  - binding such a ground value EARLY (before the argument loops) pre-empts the WI-424/441
///    carrier threading — an Iterable's GROUND `Element` would bind before the predicate's
///    effect row threads, leaving the effect param unconstrained.
///
/// The STILL-FREE gate is the discriminator: a param an argument pinned (Iterable's
/// `Element` via the callback, the carrier param via the receiver arg) is bound by now and
/// skipped; only a never-threaded return-only value-param (`V`) is free. WI-391: the
/// provider binding is the canonical `Ref(S)` shape (a bare sort lowers to `Ref(S)` at the
/// producer, `sort_binding_to_value`), so the bound `Ref(Int64)` unifies with the declared
/// return's `Ref(Int64)` directly — no late leaf normalization.
pub(super) fn bind_ground_value_params_from_provider(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    spec_sort: Symbol,
    view_bindings: &SmallVec<[(Symbol, Value); 2]>,
) -> bool {
    let mut any = false;
    for (spec_param_sym, carrier_value) in view_bindings {
        // GROUND value only (a concrete sort `Int64`): a type-param ref (`V ↦ Cell.V`) is
        // threaded by the early `bind_spec_params_from_carrier_param`, and the carrier
        // application / a still-abstract binding is filled by argument unification.
        if !type_is_ground(kb, carrier_value) {
            continue;
        }
        let Some(spec_vid) = type_param_vid_in_sort(kb, spec_sort, *spec_param_sym) else {
            continue;
        };
        // STILL-FREE gate (see the fn doc): only a never-threaded value-param is bound; a
        // param an argument already pinned (the carrier param, an Iterable `Element`) is
        // left untouched.
        if subst.resolve_as_value(spec_vid).is_some() {
            continue;
        }
        // WI-391: the producer emits the canonical `Ref(S)` binding shape (a bare sort is
        // `Ref(S)`, never the former nullary `Fn{S}` that extracted as `Error`), so the
        // carrier value binds directly — no late `Fn{S}→Ref(S)` normalization needed.
        if !occurs_in_view(kb, spec_vid, carrier_value) {
            subst.bind_value(kb, spec_vid, carrier_value.clone());
            any = true;
        }
    }
    any
}

/// A `parameterized` type's bindings as `(carrier-param canonical VarId, value)`
/// pairs — the receiver-side reader for [`bind_spec_params_from_carrier`] and
/// [`bind_spec_params_from_carrier_param`]. Reads via [`extract_type`] and re-keys
/// each binding by the `owner_sort`'s canonical `Var::Global` param VarId (WI-600:
/// the identity key carrier grounding joins on, replacing the non-hygienic short
/// name), keeping those whose param resolves to one of `owner_sort`'s declared params.
///
/// EACH VALUE ON THE CARRIER IT RIDES. A type argument is a hash-consed term unless it
/// holds a value (`TransformEffects = {Modify[k]}`, `N = 3`), and then it is an
/// occurrence: the same argument, read the same way through [`TermView`]. Kept only where
/// it was a term, such an argument read as one the receiver had not written — the
/// provision's binding over it stayed open, and what the spec is at that receiver was not
/// read at all (`FiniteCollection.size(m)` over a mapped stream whose transform writes a
/// cell leaked its row; MEASURED).
///
/// `owner_sort` is the carrier the receiver type applies (`List` for a `List[T =
/// Int]` receiver): its declared params own these binding keys, so resolving each
/// through [`type_param_vid_in_sort`] anchored to it yields the same canonical
/// VarId the provider view's carrier-side leaves resolve to — an identity match
/// that cannot cross-collide with an unrelated sort's like-named param.
pub(super) fn parameterized_vid_bindings(
    kb: &KnowledgeBase,
    ty: &impl TermView,
    owner_sort: Symbol,
) -> Vec<(VarId, Value)> {
    // WI-361: a parameterized type's bindings (`List[T = Int]` ⇒ `[(T, Int)]`), read
    // carrier-agnostically through `extract_type` (WI-470: the receiver type is now a
    // `Value::Node` for an occurrence-primary `List[T = …]`, but its binding `T = Int`
    // is CARRIED in the node — never erased; `extract_type` reads it the same as the
    // hash-consed `Fn{S, named}` twin, so the spec-param grounding stays sound).
    let TypeExtractor::Parameterized { bindings, .. } = extract_type(kb, ty) else {
        return Vec::new();
    };
    bindings
        .into_iter()
        .filter_map(|(param, value)| {
            type_param_vid_in_sort(kb, owner_sort, param).map(|vid| (vid, value))
        })
        .collect()
}

/// WI-714 (proposal 052) — the FULL provider view of `carrier_sym` for `spec_sort`
/// (every spec param ↦ a carrier-side value), DIRECT or composed through TRANSITIVE
/// provision. The self-receiver companion to [`transitive_provision_view`] (which
/// returns a single carrier-`pvid` view for the carrier-param shape): here the
/// receiver is typed by the spec sort itself (`headOption(s: Stream)` with `s :
/// Relation[T, E]`), so ALL of the spec's params must ground off the carrier — and
/// `Relation` provides `Stream` only through the chain `Relation provides
/// LogicalStream provides Stream`, with no direct `Relation provides Stream` fact.
/// Direct provision wins (the hot path — `List provides Stream` etc.). Otherwise
/// descend the specs `carrier_sym` provides, find one that (transitively) provides
/// `spec_sort`, and compose its view back through the carrier→intermediate hop via
/// [`compose_provision_views`]. `visited` guards a cyclic `provides` chain.
pub(super) fn transitive_provider_spec_view_bindings(
    kb: &KnowledgeBase,
    carrier_sym: Symbol,
    spec_sort: Symbol,
    visited: &mut SmallVec<[Symbol; 8]>,
) -> Option<SmallVec<[(Symbol, Value); 2]>> {
    compose_through_provision_chain(kb, carrier_sym, visited, VisitOrder::DirectFirst, &|c| {
        provider_spec_view_bindings(kb, c, spec_sort)
    })
}

/// WI-20260829-GNPG7 — the provider view for the SUBTYPE relation: direct, else composed
/// through the provision chain, but only once a chain is known to exist.
///
/// THE PRE-FILTER IS A PERFORMANCE GUARD AND NOTHING ELSE, and it is here rather than
/// inside [`transitive_provider_spec_view_bindings`] because the two consumers have
/// different traffic. The receiver-grounding callers (WI-495/WI-714) ask about a carrier
/// they already know provides the spec; the subtype relation asks about EVERY pair of
/// parameterized types whose bases differ, and the overwhelmingly common answer is "no
/// relation at all". Answering that with the composing walk means reading provider facts
/// and allocating a view per node of the actual's whole provision closure, on a relation
/// that runs per type comparison.
///
/// MEASURED, in-process and paired, min of K full stdlib loads (72 files) in ONE process —
/// which is the instrument, because the test suite's wall clock is dominated by other work
/// and showed the ungated regression below as noise:
///
/// ```text
/// single-hop (pre-ticket)   release  71.9 ms    debug  552.4 ms
/// transitive, UNGATED       release 127.7 ms    debug  732.6 ms    (1.78x / 1.33x)
/// transitive, gated (this)  release  69.0 ms    debug  544.6 ms    (no difference)
/// ```
///
/// THE THIRD ROW IS "NO DIFFERENCE", NOT "4% FASTER". This machine's samples spread ~2x
/// under contention, so single runs are worthless here: interleaved min-of-25 rounds put
/// baseline at 72.0 / 82.0 ms and the gated version at 85.2 / 70.1 ms — the two rounds
/// DISAGREE about which is faster, which is the honest way to say the difference is inside
/// the noise. The ungated 127.7 ms is outside that band and reproduced on every sample,
/// which is why it is reported as a real regression and this row is not reported as a win.
///
/// SEMANTICS-PRESERVING, not a heuristic: [`sort_provides`] walks `provides_out_edges` and
/// the composer walks `directly_provided_specs`, and both read the same provider-index
/// carrier buckets under the same filters — so the walk can only ever succeed where
/// `sort_provides` is already true, and gating it skips exactly the calls that would have
/// returned `None`. The one asymmetry runs the safe way: `provides_out_edges` also drops a
/// non-live rule, so the filter is if anything the stricter of the two, and a provision
/// from a dead rule is not one this relation should honour.
///
/// WI-20260829-XZMGC — THE RETURNED FLAG IS `true` WHEN THE SPEC'S CARRIER PARAMETER WAS
/// TAKEN OUT OF A COMPOSED VIEW, and it means "that parameter is not in this view; the
/// caller owns it". A composed view cannot state it: `Stream provides Iterable[C = Stream,
/// …]` binds `C` to STREAM ITSELF, and [`compose_provision_views`] substitutes the
/// intermediate's PARAMS and keeps everything else verbatim (its own doc names `C ↦ Stream`
/// as exactly that case), so the composed view for `List` would say the carrier is a
/// `Stream`. It is not: `C` is the value `Iterable.iterator(c: C)` receives, and `iterator`
/// on a `List` receives the LIST. So the carrier param is EXCLUDED here (below) and each
/// caller supplies THE ACTUAL'S OWN TYPE for it, which is the same rule
/// [`bare_spec_arg_provision_projection`] already states and works around at its own site
/// ("the spec's CARRIER parameter is the receiver's own type, by definition, and must not
/// be read off the provision").
///
/// THE FLAG IS "WAS DROPPED", NOT "WAS COMPOSED", so the override replaces a mangled
/// binding and never invents an absent one. A chain whose provisions bind no carrier
/// parameter at all leaves the flag `false` and the expected binding refuses, exactly as
/// before — silence is not the same claim as a wrong value, and reading it as one would
/// widen a case this ticket measured nothing about.
///
/// EXCLUDED RATHER THAN REWRITTEN HERE, for two reasons. (1) The right value differs per
/// caller — [`parameterized_compatible_view`] has the actual's full type
/// (`List[T = Row]`), [`bare_provider_binding_precise`] has a bare sort — and emitting the
/// weaker bare `Ref(carrier)` for both would open a hole the DIRECT case does not have:
/// MEASURED, `MutableStack[T = Row]` is refused at `Iterable[C = MutableStack[T = Bool]]`,
/// and a bare `C ↦ List` would ACCEPT `Iterable[C = List[T = Bool]]` for a `List[T = Row]`
/// ((sort_ref, parameterized) on one base is compatible both directions). (2) The
/// per-route value is meaningless, so it must not reach the merge below: two routes
/// through two intermediates would each name THEMSELVES and be read as a disagreement.
///
/// THE DIRECT BRANCH IS UNTOUCHED (flag `false`, carrier param kept): a direct provision
/// names its own carrier truthfully, and this is where the ticket's alternative route —
/// recognizing the self-reference at the subtype site, from the composed view alone — was
/// rejected. That reading is "an actual-side value that is a bare ref to a sort the actual
/// provides", and it cannot tell the artifact from a provision that legitimately binds a
/// param to a spec sort the carrier also provides. Splitting on the BRANCH needs no such
/// recognition: only composition manufactures the self-reference.
pub(super) fn subtype_provider_view(
    kb: &KnowledgeBase,
    carrier: Symbol,
    spec: Symbol,
) -> Option<(SmallVec<[(Symbol, Value); 2]>, bool)> {
    // The direct fact first — the hot path, and the answer for every carrier that
    // declares the spec itself. Reached before the reachability walk so a one-hop
    // provider pays nothing for the chain machinery.
    if let Some(view) = provider_spec_view_bindings(kb, carrier, spec) {
        return Some((view, false));
    }
    if !sort_provides(kb, carrier, spec) {
        return None;
    }
    // AMBIGUITY IS ANSWERED `None`, NOT BY SOURCE ORDER.
    // [`transitive_provider_spec_view_bindings`] returns the FIRST intermediate whose
    // subtree reaches `spec` — fine for the receiver-grounding callers, which ask about a
    // carrier already known to provide the spec through one route, and NOT fine here.
    // DRIVEN: a `Carrier` providing two intermediates that bind one spec param differently
    // (`MidA provides Spec[P = Int64]`, `MidB provides Spec[P = Bool]`) was accepted at
    // `Spec[P = Bool]` or refused depending ONLY on which `provides` line came first —
    // swapping the two lines and changing nothing else flipped the verdict. Before this
    // ticket the shape was refused BOTH ways, since the subtype relation had no transitive
    // route at all, so shipping first-match here would trade a uniform refusal for one
    // decided by declaration order.
    //
    // WHY `None` AND NOT A LOUD REFUSAL, which is what the house style otherwise asks: this
    // function returns `Option` into a `bool` subtype predicate and has no error channel —
    // the same constraint [`provider_spec_view_bindings`] records for its own ~12 consumers
    // ("whose 'loud' would read as an ordinary type mismatch"). `None` yields exactly that
    // ordinary, LOCATED type mismatch at the argument, deterministically, and it is the
    // conservative direction: this arm can only ever refuse more than first-match, never
    // accept more.
    //
    // WHY NOT MERGE, the way the DIRECT reader does (WI-842 §4.9): merging is licensed
    // there by `check_provision_binding_agreement`, which refuses a param bound two ways at
    // LOAD — a guarantee that holds for one carrier's own provisions and NOT across two
    // independent intermediate sorts, each of which is individually well-formed. Merging
    // here would re-introduce the same silent per-param first-wins in different clothes.
    // Whether such a carrier should instead be a load error, and whether an author should
    // be able to select the route, is a design question: WI-20260829-GNPG7's delivery
    // note names it.
    // MERGED, NOT PICKED. Every reachable route contributes its bindings; a param two
    // routes bind DIFFERENTLY answers `None`. Picking one route and only checking the
    // others for conflicts was the first cut and it was NOT order-independent — found by
    // /code-review, then DRIVEN: with `MidA provides Spec[P = Int64]` and `MidB provides
    // Spec[Q = Bool]` the two views have DISJOINT labels, so they trivially "agreed" and
    // the answer was whichever route came last. `Spec[Q = Bool]` loaded under one ordering
    // of `Carrier`'s two `provides` lines and was refused under the other, and
    // `Spec[P = Int64]` did the reverse — the exact defect that cut was written to remove.
    // Merging is order-independent by construction: consumers look the view up by param
    // SHORT NAME, so only the set matters, and the set is the same whichever route is
    // walked first.
    //
    // This is the DIRECT reader's rule (`provider_spec_view_bindings`, WI-842 §4.9) applied
    // one level up, and it needs its own licence because that one's does not reach here:
    // there, merging is safe because `check_provision_binding_agreement` refuses a
    // doubly-bound param at LOAD, a guarantee that holds for ONE carrier's own provisions
    // and not across two independent intermediate sorts. So the conflict case cannot be
    // assumed away and is answered `None` instead — the conservative direction, and the
    // only one available to a `bool` predicate with no error channel.
    let views = provision_route_views(kb, carrier, spec)?;
    // WI-20260829-XZMGC — the spec's CARRIER parameter is dropped from a route whose value
    // for it is the SELF-REFERENCE composition manufactured (see the header). `None` when
    // the spec has no identifiable carrier param — then nothing is dropped and nothing is
    // overridden downstream, which is the pre-ticket reading for that spec.
    let carrier_vid =
        spec_carrier_param(kb, spec).and_then(|p| type_param_vid_in_sort(kb, spec, p));
    // THE ONE SORT ON THIS CHAIN THAT NAMES ITSELF as `spec`'s carrier — `Stream`, read
    // from `List`. [`transitive_carrier_for_param`] is the existing owner of that walk (the
    // eval path's "who owns the impl" question), and it is the whole of the value gate:
    // the artifact is the composed view repeating THAT sort's self-naming, so the value
    // must BE it. Hoisted out of the loop — one walk per composed lookup.
    let self_naming = carrier_vid
        .and_then(|cvid| transitive_carrier_for_param(kb, spec, cvid, carrier))
        .filter(|owner| !same_sort_canonical(kb, *owner, carrier));
    let mut merged: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    let mut dropped_carrier = false;
    for view in &views {
        for (param, value) in view {
            // `Some(cvid)` on both sides, never `None == None`: a param whose vid does not
            // resolve is not the carrier param, and a spec with no carrier param excludes
            // nothing.
            if let (Some(cvid), Some(owner)) = (carrier_vid, self_naming) {
                if type_param_vid_in_sort(kb, spec, *param) == Some(cvid)
                    && composed_self_reference(kb, owner, value)
                {
                    dropped_carrier = true;
                    continue;
                }
            }
            match merged.iter().find(|(mp, _)| same_label(kb, *mp, *param)) {
                Some((_, seen)) if !provision_bindings_agree(kb, seen, value) => return None,
                Some(_) => {}
                None => merged.push((*param, value.clone())),
            }
        }
    }
    // A ROUTE THAT KEPT THE PARAM WINS OVER ONE THAT DROPPED IT. Two routes can disagree
    // about whether their carrier value is a manufactured self-reference; if any of them
    // stated a real one it is in `merged`, and the caller must read that rather than
    // substitute the actual over it.
    let dropped_carrier = dropped_carrier
        && !merged.iter().any(|(p, _)| {
            carrier_vid.is_some() && type_param_vid_in_sort(kb, spec, *p) == carrier_vid
        });
    // AN EMPTY MERGE IS AN ANSWER WHEN THE CARRIER PARAM IS WHAT EMPTIED IT — for a spec
    // whose only parameter is its carrier, the composed chain has said everything it can
    // and the caller supplies that one binding itself. Keeping the flat `is_empty()`
    // refusal here would have made THAT spec the one shape this ticket does not fix.
    // Without a dropped carrier param an empty merge is the pre-ticket `None`.
    (dropped_carrier || !merged.is_empty()).then_some((merged, dropped_carrier))
}

/// WI-20260829-XZMGC — is `value`, a COMPOSED view's binding for the spec's carrier param,
/// the self-reference the composition manufactured rather than a claim anyone made?
///
/// It is when the value names `owner`: the sort on THIS carrier's provision chain that
/// binds the carrier param to ITSELF (`Stream provides Iterable[C = Stream, …]`, read from
/// `List`), which the caller resolves once through [`transitive_carrier_for_param`]. That
/// is precisely `C = Self` spelled with the intermediate's name, and it is what
/// [`compose_provision_views`] cannot substitute — it maps the intermediate's PARAMS, and
/// this is not one.
///
/// THE VALUE GATE IS LOAD-BEARING, because the PARAMETER gate cannot carry the question
/// alone: [`spec_carrier_param`] answers "the first declared type parameter some declared
/// operation TAKES", which by design (WI-1077) reads an ACCEPTED ARGUMENT as the carrier —
/// `operation touch(c: Spec, x: P)` files at `P`, the element. For such a spec the composed
/// view's `P` is an ordinary composed binding and correct, and dropping it substituted the
/// actual's whole type for the element type. MEASURED, found by /code-review:
/// `Carrier[T = Int64]` was REFUSED at `Spec[P = Int64, Q = Int64]`, a program that loads
/// on the pre-ticket tree.
///
/// AND "THE VALUE'S SORT SELF-PROVIDES THE SPEC" IS NOT THE GATE, which was the SECOND cut
/// and the second review's finding. That property holds of any self-providing sort —
/// `Int64 provides Combiner[T = Int64]` is the ordinary shape — so a mis-identified ELEMENT
/// param whose value is such a sort was still dropped. DRIVEN, both signs, on a chain
/// `Carrier provides Mid provides Spec[P = Elem]` with `Elem provides Spec[P = Elem]`:
/// `Spec[P = Elem]` was REFUSED for a `Carrier` and `Spec[P = Carrier]` ACCEPTED, while the
/// one-hop `Mid` answered the opposite to both — the composed path contradicting the direct
/// path, which is the defect this ticket removes, relocated. Identity against the chain's
/// OWN self-naming sort is the exact question: for that fixture there is none (no sort on
/// `Carrier`'s chain binds `P` to itself), so nothing is dropped.
pub(super) fn composed_self_reference<V: TermView>(
    kb: &KnowledgeBase,
    owner: Symbol,
    value: &V,
) -> bool {
    crate::kb::load::provides_spec_base_sym_view(kb, value)
        .is_some_and(|base| same_sort_canonical(kb, base, owner))
}

/// Every composed provider view of `spec` reachable from `carrier`, one per DIRECT
/// intermediate that reaches it. Used only by [`subtype_provider_view`] to tell one route
/// from several; the ordinary readers take the first and are documented for it.
fn provision_route_views(
    kb: &KnowledgeBase,
    carrier: Symbol,
    spec: Symbol,
) -> Option<SmallVec<[SmallVec<[(Symbol, Value); 2]>; 2]>> {
    // REACHABILITY FIRST, COMPOSITION ONLY FOR THE ROUTES THAT REACH. The naive form —
    // ask `transitive_provider_spec_view_bindings` per intermediate and keep the `Some`s —
    // pays a composing walk for every spec the carrier declares, which for a carrier like
    // `List` (six direct provisions) is six of them where first-match stopped at one.
    // MEASURED: that cost 103.2 ms against a 71.9 ms baseline on the min-of-7 stdlib load;
    // splitting the cheap question from the expensive one brings it back (see
    // [`subtype_provider_view`]'s table). `sort_provides` is the same indexed edge walk the
    // pre-filter uses, with no fact reads or view allocation per node.
    let reaching: SmallVec<[Symbol; 2]> = directly_provided_specs(kb, carrier)
        .into_iter()
        .filter(|&intermediate| sort_provides(kb, intermediate, spec))
        .collect();
    // A REACHING ROUTE THAT CANNOT BE COMPOSED POISONS THE ANSWER, it does not vanish.
    // `sort_provides` said this intermediate reaches the spec, so a `None` from either
    // composition step is a route whose bindings are UNKNOWN, not a route that is absent —
    // and dropping it would let the caller see "one route, nothing to disagree with" and
    // accept a binding the unrepresentable route might contradict. Returning `None` for the
    // whole lookup is the conservative reading (the caller then refuses the comparison),
    // and it keeps this loop from being the silent `continue` the repo's principles warn
    // about (found by /code-review).
    let mut out: SmallVec<[SmallVec<[(Symbol, Value); 2]>; 2]> = SmallVec::new();
    for intermediate in reaching {
        let mut visited: SmallVec<[Symbol; 8]> = SmallVec::new();
        let outer = transitive_provider_spec_view_bindings(kb, intermediate, spec, &mut visited)?;
        let inner = provider_spec_view_bindings(kb, carrier, intermediate)?;
        out.push(compose_provision_views(kb, intermediate, &outer, &inner));
    }
    Some(out)
}

/// The spec-view bindings of the `SortProvidesInfo` facts recording that
/// `carrier_sym` provides `spec_sort` — `(spec param symbol, carrier-side
/// value)` pairs (`fact Stream[T = T]` on `List` ⇒ `[(Stream.T, List.T)]`).
/// `None` when the carrier declares no such provision.
///
/// WI-842 (proposal 058 §4.9) — every carrier-keyed provision of `spec_sort` for
/// `carrier_sym` is read, and their bindings MERGED, rather than returning the first
/// provision's view.
///
/// Both halves of that matter, and neither is the §4.9 "loud at the read" rule —
/// which this reader cannot obey and does not need to:
///
///   * a param bound TWO WAYS by two provisions is refused at LOAD
///     ([`check_provision_binding_agreement`]), because a carrier's own provision has
///     no NAME for any call site to select (§4.3) and this reader's ~12 consumers are
///     `bool`/`Option` type predicates whose "loud" would read as an ordinary type
///     mismatch. That refusal is also the one phase 3b does NOT delete — 3b relaxes
///     coexistence for NAMEABLE providers (witness sorts), whose `sort_ref` is the
///     witness, so they never appear here as the carrier's own provision. First-match
///     was licensed by a refusal that is about to disappear; merging is licensed by
///     one that stays.
///   * with conflicts refused, merging is total and strictly more complete than
///     first-match: a provision binding a param that an earlier one omits is no
///     longer INVISIBLE behind it (§4.9's recorded blind spot — "a first
///     `SortProvidesInfo` fact that binds no `eq` hides a second that does").
///
/// The first match is returned unchanged when it is the only one, which MEASURED is
/// every (carrier, spec) this reader is ever ASKED for across the stdlib and the whole
/// test corpus; the merge path allocates only for a carrier that declares one spec more
/// than once. That measurement is about the reads, NOT about the KB: multi-provision
/// carriers do exist (`Console` provides `Effect` three times, at three different
/// applications — see [`check_provision_binding_agreement`]), and asked for such a
/// carrier's view this reader still answers the first application of several. That
/// under-determination is not §4.9's defect — no op binding is selected by it — and
/// fixing it means giving the reader the APPLICATION as an input, which is a design
/// increment of its own.
pub(super) fn provider_spec_view_bindings(
    kb: &KnowledgeBase,
    carrier_sym: Symbol,
    spec_sort: Symbol,
) -> Option<SmallVec<[(Symbol, Value); 2]>> {
    // (An unresolved `SortProvidesInfo` symbol yields no rows, and the tail returns
    // `None` — identical to the old `?` early return.)
    let mut merged: Option<SmallVec<[(Symbol, Value); 2]>> = None;
    let mut rows_read = 0usize;
    for row in provides_rows_of_provider(kb, carrier_sym) {
        // Canonicalize both sides — the spec base in the provider fact's
        // `SortView` is resolved in the carrier's import scope and may be a
        // different `Symbol` id than `spec_sort` (resolved in the caller's
        // scope) even for the same logical sort. Matches the carrier compare
        // inside `provides_rows_of_provider`; a raw `==` would silently no-op
        // this binding.
        if kb.canonical_sort_sym(row.spec_base) != kb.canonical_sort_sym(spec_sort) {
            continue;
        }
        let bindings = row.bindings(kb);
        rows_read += 1;
        match &mut merged {
            // The overwhelmingly common case: one provision, returned as it was
            // read, with no merge allocation.
            None => merged = Some(bindings),
            // A SECOND provision for this (carrier, spec). Its params are folded in
            // by SHORT NAME (a param resolved in two import scopes carries two
            // Symbols for one spec parameter). A param already present is left as
            // read: the two agree, because a disagreement is a load error
            // ([`check_provision_binding_agreement`]) — and during the very load
            // that reports it, keeping the first is the pre-WI-842 answer rather
            // than a new third one.
            Some(view) => {
                for (param, value) in bindings {
                    let short = short_name_of(kb.local_name_of(param));
                    if !view
                        .iter()
                        .any(|(p, _)| short_name_of(kb.local_name_of(*p)) == short)
                    {
                        view.push((param, value));
                    }
                }
            }
        }
    }
    // WI-20261122-CXR5B — the provider's OWN provisions at two applications of one carrier of
    // its own (`P provides Sp[C = Self, Elem = Int64]` beside `[C = Self, Elem = String]`) agree
    // on what the provider fixes and not on the rest: the view keeps what they agree on and
    // leaves out each binding they write apart ([`own_bindings_apart`]), which the call then
    // reads off the provision at what it fixes (decision 1 of `docs/design/spec-carrier-set.md`).
    // Keeping the first written made every reader of the view mean that provision.
    if rows_read > 1 {
        if let Some(view) = &mut merged {
            let apart = own_bindings_apart(kb, carrier_sym, spec_sort);
            if !apart.is_empty() {
                view.retain(|(p, _)| {
                    let short = short_name_of(kb.local_name_of(*p));
                    !apart.iter().any(|(q, _)| short_name_of(kb.local_name_of(*q)) == short)
                });
            }
        }
    }
    // 077 S3b, the `SortDomain` step — a sort's `SortDomain` made at the call stands as no row:
    // its binding is the one the stored row had ([`made_domain_view`]).
    merged.or_else(|| made_domain_view(kb, carrier_sym, spec_sort))
}

/// WI-20261122-CXR5B — the bindings `provider`'s OWN provisions of `spec` write apart where they
/// are at two applications of one carrier of the provider's own ([`SpecApplication::
/// same_own_carrier`], not [`SpecApplication::same`]): each parameter, with every value written
/// for it, in the order written. `P provides Sp[C = Self, Elem = Int64, first = P.m1]` beside
/// `[C = Self, Elem = String, first = P.m2]` write `Elem` and `first` apart. Empty for a provider
/// with one provision of the spec, for a witness's provisions (each is its own application,
/// and its provider's view of the spec is none of theirs), for a self-representing spec (every
/// provision is at its provider, one application: two that disagree are refused at load,
/// decision 7), and for own provisions the provider heads apart (`Box provides Show[T = Box[E =
/// Int64]]` beside `[T = Box[E = String]]`, two carriers of its own).
pub(super) fn own_bindings_apart(
    kb: &KnowledgeBase,
    provider: Symbol,
    spec: Symbol,
) -> SmallVec<[(Symbol, SmallVec<[Value; 2]>); 1]> {
    let spec_canon = kb.canonical_sort_sym(spec);
    let rows: SmallVec<[(SpecApplication, SmallVec<[(Symbol, Value); 2]>); 2]> = provides_rows_of_provider(kb, provider)
        .filter(|row| kb.canonical_sort_sym(row.spec_base) == spec_canon)
        .map(|row| (SpecApplication::of_view(kb, spec, &row.spec_view), row.bindings(kb)))
        .collect();
    let mut apart: SmallVec<[(Symbol, SmallVec<[Value; 2]>); 1]> = SmallVec::new();
    for (i, (a, a_binds)) in rows.iter().enumerate() {
        for (b, b_binds) in &rows[i + 1..] {
            if !(a.is_own_of(kb, provider)
                && b.is_own_of(kb, provider)
                && a.same_own_carrier(kb, b, provider)
                && !a.same(kb, b))
            {
                continue;
            }
            for (param, x) in a_binds {
                let short = short_name_of(kb.local_name_of(*param));
                let Some((_, y)) = b_binds.iter().find(|(q, _)| short_name_of(kb.local_name_of(*q)) == short) else {
                    continue;
                };
                if provision_bindings_agree(kb, x, y) {
                    continue;
                }
                let values = match apart.iter_mut().find(|(q, _)| short_name_of(kb.local_name_of(*q)) == short) {
                    Some((_, values)) => values,
                    None => {
                        apart.push((*param, SmallVec::new()));
                        &mut apart.last_mut().expect("just pushed").1
                    }
                };
                for v in [x, y] {
                    if !values.iter().any(|w| provision_bindings_agree(kb, w, v)) {
                        values.push(v.clone());
                    }
                }
            }
        }
    }
    apart
}

/// WI-357 — true iff an effect label is still an unresolved type/row
/// variable (a bare `?_`). Used to close a spec op's polymorphic effect
/// row when it dispatches to a concrete carrier whose provider fact does
/// not (yet) bind the effect parameter.
///
/// WI-20260930-GJW9Z — NOT A RIGID THE BODY HOLDS. The rigid of one of the body's own type
/// parameters (`held`, [`TypingEnv::param_rigids`]: its sort's and its operation's, skolemized
/// by `check_operation_bodies`) is not unresolved: it is a row the CALLER holds abstractly, and
/// a call that incurs it is charged it. Answering `true` for one, the close dropped it with the
/// spec op's `?_`: `use[R](x: Car2[V = Int64, EC = R]) effects {}` loaded calling
/// `Sp2.touch(x)`, where `Car2.touch(x)`, which takes no close, is refused "undeclared effect:
/// ?R". A rigid the body does NOT hold — an existential opened at a call (WI-1063: `once(r) ->
/// Relation` leaves the result's row unwritten), a const's unwritten slot — names a row no
/// caller can declare, and is closed as before: read as held, `let r = once(has_zed)` then
/// `r.isEmpty` was refused "undeclared effect: ?E" (`wi728`, `wi_2qz3f`, MEASURED). Whether a
/// consumer of such a row should be charged it is WI-1063's question, not changed here. A
/// flexible variable and a stored `DeBruijn` index answer `true` as before.
///
/// ON EVERY CARRIER ([`TermView::index_var`]): a variable riding an occurrence or a
/// `Value::Var` is the same variable, and read on the term carrier alone it was kept where its
/// term twin was closed.
pub(super) fn effect_is_unresolved_var(
    kb: &KnowledgeBase,
    held: &[(VarId, TermId)],
    e: &Value,
) -> bool {
    match e.index_var(kb) {
        Some(Var::Rigid(r)) => !held
            .iter()
            .any(|(_, rigid)| matches!(kb.get_term(*rigid), Term::Var(Var::Rigid(h)) if *h == r)),
        Some(_) => true,
        None => false,
    }
}

/// WI-357 / WI-365 — the row a spec-op call at a concrete carrier is charged before any pin: the
/// spec op's own effects with its unresolved row variables closed (a provision that leaves the
/// row unwritten is pure there), beside the arguments' effects. The spec op's own effects, not
/// the merged row, are closed: a polymorphic effect an ARGUMENT contributes is never the close's
/// to erase.
pub(super) fn closed_op_row(
    kb: &KnowledgeBase,
    held: &[(VarId, TermId)],
    op_effects: &[Value],
    arg_effects: &[Value],
) -> Vec<Value> {
    let closed: Vec<Value> = op_effects
        .iter()
        .filter(|e| !effect_is_unresolved_var(kb, held, e))
        .cloned()
        .collect();
    merge_effects(kb, &closed, arg_effects)
}

/// What a call was charged when one of its pins is reached: the arguments' effects, the row the
/// call held so far, and what that row would refuse.
pub(super) struct RowAtPin<'a> {
    pub(super) arg_effects: &'a [Value],
    pub(super) before: Vec<Value>,
    pub(super) spec_row: &'a mut SpecRowVerdict,
}

/// WI-20260825-SKWTH — WHAT THE SPEC OPERATION'S OWN ROW REFUSES AT A CALL, held until the call
/// is known to be charged that row: a guarded atom the caller's guarded row does not admit
/// ([`hold_call_to_guarded_row`]), a `Modify` over an argument that names no place
/// ([`placeless_modify_refusal`]). A call pinned to an override read whole is charged the
/// override's row instead ([`effects_of_pinned_call`]), whose atoms [`dispatched_impl_effects_of`]
/// holds to the same two checks, and the spec's verdict goes with the spec's row. Raised
/// immediate, the spec spelling was refused where the qualified one loads: `a / b` over `Float`
/// held to a caller's `Error[DivisionByZero] :- eq(d, 0)` by `Divisible.div`'s `eq(b, 0)` (its
/// guard then; its row is unconditional since WI-20261109-5VM2G), and
/// `Sp.touch(car(…))` refused as a placeless `Modify[x]` its pure override does not incur
/// (MEASURED).
///
/// Only a call some site may pin holds anything — a member of a sort that may be provided
/// ([`spec_op_parent_sort`]); every other call is refused where the check is made. What is held
/// is raised by [`check_apply_iter`] wherever no pin replaced the row, the way it was raised when
/// it was immediate: a guarded-row refusal through the body's precondition sink where one is
/// installed ([`TypingEnv::defer_precondition`]), as an error ahead of any made after it where
/// none is; a placeless one as an error.
pub(super) struct SpecRowVerdict {
    pinnable: bool,
    guarded: Vec<TypeError>,
    placeless: Option<TypeError>,
    replaced: bool,
}

impl SpecRowVerdict {
    pub(super) fn new(pinnable: bool) -> Self {
        SpecRowVerdict {
            pinnable,
            guarded: Vec::new(),
            placeless: None,
            replaced: false,
        }
    }

    /// Where a pin may yet replace the row, where its guarded-row refusals are held; `None`
    /// where none can, and [`hold_call_to_guarded_row`] makes them itself.
    pub(super) fn guarded_refusals(&mut self) -> Option<&mut Vec<TypeError>> {
        self.pinnable.then_some(&mut self.guarded)
    }

    /// Hold a placeless-`Modify` refusal where a pin may replace the row; raise it where none can.
    pub(super) fn hold_placeless(&mut self, refusal: TypeError) -> Result<(), TypeError> {
        if self.pinnable {
            self.placeless.get_or_insert(refusal);
            Ok(())
        } else {
            Err(refusal)
        }
    }

    /// The call's verdict: what was held, unless a pin replaced the row it was made of.
    pub(super) fn settle<T>(
        self,
        env: &TypingEnv,
        result: Result<T, TypeError>,
    ) -> Result<T, TypeError> {
        if self.replaced {
            return result;
        }
        for refusal in self.guarded {
            if let Some(err) = env.defer_precondition(refusal) {
                return Err(err);
            }
        }
        match self.placeless {
            Some(refusal) => Err(refusal),
            None => result,
        }
    }
}

/// WI-20260930-GJW9Z (user decision 2026-10-20), WI-20260825-SKWTH (user decision 2026-11-05) —
/// THE EFFECTS OF A CALL PINNED TO AN OVERRIDE: what the override declares, read at the call
/// ([`dispatched_impl_effects_of`]), in place of the spec operation's own row — its variables,
/// flexible or rigid, and its labels — beside the arguments' effects. So `Sp.op(x)` is charged
/// what the qualified `Car.op(x)` is.
///
/// The override is what runs, and its body is checked against its own declaration, so its
/// effects at the call are what the call incurs whether or not they refine the spec's (the
/// declaration check fails open where it cannot decide, [`check_override_refinement`]). A rigid
/// is dropped with the rest because a sibling call nothing else placed is placed at the caller's
/// instance (§8.1), and the spec op's row then reads as the caller's: `peek(m)` in a member of
/// `Box` declaring `effects Effect` was charged the caller's `Effect` beside `MutBox.peek`'s
/// `Modify[m]`, where `MutBox.peek(m)` is charged `Modify[m]` alone. A row the caller holds and
/// the override incurs comes back through the override: its `EC`, read at the receiver, is `R`.
/// A LABEL goes with the rest (SKWTH): the spec's row is the widest an override may declare, and
/// the override's narrowing is what the call incurs. Kept, `Divisible.div`'s
/// `Error[DivisionByZero]` (guarded then, unconditional since WI-20261109-5VM2G) charged every
/// bare `a / b` over `Float` — whose `div` declares no
/// effect, IEEE division raising none — where `Float.div(a, b)` was pure; and a receiver's row the
/// spec reads (`s.E`) was charged where it was ground and not where it was a row variable.
///
/// ONLY AN OVERRIDE READ WHOLE REPLACES ANYTHING — the row and what it refuses
/// ([`SpecRowVerdict`]). Where the override's own row does not resolve at the call (a parameter
/// nothing there fixes), or its declaration is not found, the row the call held is kept and the
/// override's added to it, as before the pin: the call may be charged more than it incurs, never
/// less.
///
/// The spec's row is no longer the bound when it is replaced, so the pin must be what runs. An
/// override this runtime can run — a body, or a host implementation it registers
/// ([`op_is_interpretable`]) — is: the call is rewritten to it. One with neither stays the spec
/// operation, dispatched by the value — whose carrier is the one pinned: a value of a concrete
/// sort is one of its constructors, and a constructor carries no provision of its own (a
/// `namespace` at one is refused, MEASURED), while a later load may not provide a spec at a
/// standard-library type (§8.3).
#[allow(clippy::too_many_arguments)]
pub(super) fn effects_of_pinned_call(
    kb: &mut KnowledgeBase,
    flow: &FlowEnv,
    impl_op_sym: Symbol,
    impl_op: Option<&OperationInfoFull>,
    spec_op: &OperationInfoFull,
    call: &CallToOverride,
    subst: &Substitution,
    span: Option<Span>,
    row: RowAtPin,
) -> Result<Vec<Value>, TypeError> {
    let looked_up;
    let impl_op = match impl_op {
        Some(info) => Some(info),
        None => {
            looked_up = lookup_operation_info_full(kb, impl_op_sym);
            looked_up.as_ref()
        }
    };
    let derived = match impl_op {
        Some(info) => {
            dispatched_impl_effects_of(kb, flow, impl_op_sym, info, spec_op, call, subst, span)?
        }
        None => DerivedRow::unread(),
    };
    let RowAtPin {
        arg_effects,
        before,
        spec_row,
    } = row;
    let mut out: Vec<Value> = if derived.whole {
        spec_row.replaced = true;
        Vec::new()
    } else {
        before
    };
    merge_effects_into(kb, &mut out, &derived.effects);
    merge_effects_into(kb, &mut out, arg_effects);
    Ok(out)
}

/// The override's effects at a call ([`dispatched_impl_effects_of`]), and whether they were read
/// WHOLE — every one resolved at the call. One that walked to an unbound variable is dropped from
/// `effects` (an unresolved row is pure there, as at the close) and makes the reading partial.
pub(super) struct DerivedRow {
    effects: Vec<Value>,
    whole: bool,
}

impl DerivedRow {
    fn unread() -> Self {
        DerivedRow {
            effects: Vec::new(),
            whole: false,
        }
    }
}

/// WI-067 / WI-478 — flatten one callee effect expression into `out`, DROPPING any
/// guarded atom whose σ(guard) refutes from Γ. The one owner of that decision.
///
/// IT HAS TWO CALLERS AND USED TO HAVE ONE, which is the whole reason it is a function.
/// The op's-own-effect loop in [`check_apply_iter`] discharged; [`dispatched_impl_effects_of`]
/// — the row a DISPATCHED spec-op call takes instead — did not, so an impl's guarded
/// effect came back conservatively present after the spec op's identical one had just
/// been discharged. Invisible while `/` resolved to `Int64.div` (a concrete op, no
/// dispatch); WI-20260824-VT8CF made `/` a spec operation and MEASURED it at once —
/// `Int64.div(n, 2)` loaded pure while `n / 2` and `Divisible.div(n, 2)` both demanded a
/// declared `Error[DivisionByZero]`, for a divisor literal `2` that refutes `eq(b, 0)`
/// by ground evaluation.
///
/// `has_guarded` is the caller's own "this op declares a guarded atom at all" answer,
/// kept as a parameter rather than recomputed: both callers have already paid for it,
/// and the guard-σ they pass is built only when it is true.
///
/// Returns whether the call INCURS the element — whether anything of it was kept — which is
/// what a caller judging an incurred atom asks ([`placeless_modify`]).
pub(super) fn push_effect_with_guard_discharge(
    kb: &mut KnowledgeBase,
    flow: &FlowEnv,
    subst: &Substitution,
    op: Symbol,
    guard_sigma: &CallSigma,
    has_guarded: bool,
    walked: Value,
    out: &mut Vec<Value>,
) -> bool {
    if value_is_bare_row_expr(kb, &walked) || matches!(type_head(kb, &walked), TypeHead::EffectsRows) {
        // A ROW — a written wrapper, or the bare expression a bound row variable walks to,
        // read as it stands on whatever carrier the walk left it: flatten to its present
        // labels, then — WI-067 — drop the label of any guarded atom inside whose σ(guard)
        // refutes from Γ. The flatten leaves a guarded atom's label conservatively present
        // (WI-478); discharge removes only the proven-dropped ones.
        let mut present = effect_row_present_values(kb, &walked);
        if has_guarded {
            drop_refuted_guarded_labels(kb, flow, subst, op, guard_sigma, &walked, &mut present);
        }
        let kept = !present.is_empty();
        out.extend(present);
        kept
    } else if has_guarded && kb.effect_ctor_of(&walked) == Some(EffectCtor::Guarded) {
        // A STANDALONE guarded atom (how a partial primitive declares its single effect:
        // `div … effects { Error[…] :- eq(b, 0) }`). Refute σ(guard) from Γ; drop the
        // atom on a positive proof of ¬guard, else keep it conservatively present
        // (unchanged from WI-478).
        let kept = !guarded_atom_value_refuted(kb, flow, subst, op, guard_sigma, &walked);
        if kept {
            out.push(walked);
        }
        kept
    } else {
        out.push(walked);
        true
    }
}

/// WI-365 — the EFFECT dual of WI-357's element threading. When a body-less
/// self-receiver spec op (`Box.peek`, polymorphic `effects Effect`) dispatches
/// to a concrete impl that OVERRIDES it with a genuine effect
/// (`MutBox.peek effects Modify[b]`), the spec op's effect ROW must be GROUNDED
/// to the impl's real effects at the consumption site — not dropped as if the
/// carrier were pure. The pre-dispatch effect-close drops the still-unresolved
/// row var (correct for a pure provider / host builtin — a provider fact cannot
/// bind an effect parameter, WI-301); once dispatch resolves the concrete impl,
/// this re-derives its effects so a pure consumer is rejected exactly as a
/// DIRECT call to the impl op is.
///
/// Each impl effect is param-substituted (the IMPL op's params → the call's
/// argument vars) so `Modify[b]` re-keys to the caller's actual argument — the
/// same rewrite the spec op's own effects get at the call site
/// (`substitute_ref_syms_value`, WI-342 E2 re-keys a `Value::Node` label's
/// `Ref` spine). WI-604: a projection-BEARING impl effect (`Stream.isEmpty
/// effects s.E`) is instead δ-reduced against the receiver argument's concrete
/// type via `eliminate_type_projections` — a blanket re-key cannot reduce
/// `s.E` off a `Stream[E = {}]` to `{}`, so the pre-WI-604 path leaked it as a
/// spurious `undeclared effect: s.E`. It is then walked through the per-call subst and filtered to
/// CONCRETE effects: an impl whose own effect row is itself an unbound var is
/// effectively pure here, so it contributes nothing — keeping the
/// `List`-as-`Stream` pure path unchanged. Returns `[]` for a pure override
/// (empty or wholly-unresolved effects). WI-20260930-GJW9Z: and says whether every effect
/// resolved ([`DerivedRow`]) — a pinned call replaces the spec op's row only with a whole one
/// ([`effects_of_pinned_call`]).
///
/// The map keys on the IMPL op's parameter names (the impl's effects reference
/// the impl's own params, which may be renamed vs the spec op's). Parameters
/// align positionally across a spec op and its override (the override-refinement
/// check enforces this) and the call was matched against the SPEC op, so the
/// arg for impl param `i` is the one the call binds to the SPEC op's param[i]: the
/// positional arg that fills it by the call's ranking (`pos_params`,
/// [`positional_param_indices`] — in a MIXED call not the arg at index `i`), else the
/// arg named with its label. The override's OWN type parameters are bound as the call binds
/// them ([`override_at_call`]), and so are its declaring sort's (WI-20260930-GJW9Z: `effects
/// {EC}` is the receiver's row).
#[allow(clippy::too_many_arguments)]
pub(super) fn dispatched_impl_effects_of(
    kb: &mut KnowledgeBase,
    flow: &FlowEnv,
    impl_op_sym: Symbol,
    impl_op: &OperationInfoFull,
    spec_op: &OperationInfoFull,
    call: &CallToOverride,
    subst: &Substitution,
    span: Option<Span>,
) -> Result<DerivedRow, TypeError> {
    if impl_op.effects.is_empty() {
        return Ok(DerivedRow {
            effects: Vec::new(),
            whole: true,
        });
    }
    let spec_params = &spec_op.params;
    // WI-20260824-VT8CF — the impl's own guarded atoms, and the call σ to refute them
    // with. `collect_guarded_atoms` walks each effect, so it is asked once and the σ
    // below is filled only when the answer is yes — the common effect-bearing op that
    // declares no guard pays nothing.
    let impl_has_guarded = impl_op
        .effects
        .iter()
        .any(|e| !collect_guarded_atoms(kb, subst, e).is_empty());
    let mut guard_sigma = CallSigma::default();
    let mut places = ArgPlaces::default();
    // WI-604: the IMPL op's parameter TYPES, keyed by impl-param symbol, so a
    // projection-bearing impl effect (`Stream.isEmpty effects s.E`) is δ-reduced
    // against the receiver argument's concrete type in the loop below.
    let mut param_to_arg_type: HashMap<Symbol, Value> = HashMap::new();
    for (i, (impl_param_sym, _)) in impl_op.params.iter().enumerate() {
        // The arg bound to the spec op's param[i] (the caller names and orders spec-op
        // params, not impl params): the positional one that fills it by the call's
        // WI-20260827-1F0QP ranking, else the one named with its label.
        let Some((u, arg_occ)) = call.arg(kb, spec_params, i) else {
            continue;
        };
        let passed = call.passed(kb, spec_params, i);
        // The call site's classification ([`ArgPlaces`]): a VARIABLE argument re-keys a
        // projection's receiver and a `denoted` (the elimination's `arg_syms`, and the receiver
        // of a projection effect below); a LABEL's re-key also takes a field path's HEAD
        // (WI-506: `Modify[c.rep]` is covered by `Modify[c]`) and skips an argument that names
        // no place (WI-20260823-4GBQV), which is refused where its `Modify` is incurred, as the
        // call's own. Keyed on variables alone, an override's `Modify[<its own param>]` leaked
        // to the caller of a spec operation called on `h.cell` (MEASURED). The argument as the call's
        // typing left it, as at the call's own site ([`typed_arg`]).
        places.record(kb, *impl_param_sym, typed_arg(arg_occ, call.result(u)));
        // The type the override RECEIVES — a `some(…)`-wrapped argument's option — as
        // [`override_at_call`] and the fallback read it.
        if let Some(t) = passed {
            param_to_arg_type.insert(*impl_param_sym, t);
        }
        // WI-20260824-VT8CF — σ for the guard, paired THE WAY THIS FUNCTION'S DOC
        // PRESCRIBES: with the arg bound to the SPEC op's `param[i]`, because that is what a
        // caller writes and orders.
        //
        // NOT `build_call_guard_sigma(kb, &impl_op.params, …)`, which is what this did
        // first and which is wrong in both directions. That helper matches a named arg's
        // LABEL against the params it is handed — correct where the call was matched
        // against those very params, and not here, where the call was matched against the
        // SPEC op. An override may rename or permute its parameters (`align_effect_label`
        // exists for exactly that), so with impl params: a RENAMED one leaves σ empty, the
        // guard cannot ground, and a literal divisor that refutes it keeps a spurious
        // `undeclared effect` — the very false positive this discharge exists to remove,
        // reintroduced for named calls; a PERMUTED one binds the guard to the WRONG
        // OPERAND, which drops an effect that is really incurred. The second direction is
        // unsound, not merely imprecise. Found by `/code-review`, which also found that
        // the paragraph stating this rule had been displaced off this function. Pairing a
        // MIXED call's positional arg by its index is the same wrong operand again.
        if impl_has_guarded {
            guard_sigma.bind(kb, *impl_param_sym, arg_occ, call.result(u));
        }
    }
    let eff_rekey = places.eff_rekey();
    let ctx = TypeErrorContext::OperationReturn {
        op_name: impl_op_sym,
        surface: None,
    };
    // WI-20260929-0RP29 — THE OVERRIDE'S OWN TYPE PARAMETERS, as this call binds them. The
    // call's σ binds the SPEC op's; an override's `[W]` is its own, so `effects {EC, Error[W]}`
    // reached the caller as `Error[?W]` (refused where `Car.op(x, "str")` loads, MEASURED).
    let reading = OverrideReading::at_call(
        kb,
        call,
        spec_params,
        &impl_op.params,
        &param_to_arg_type,
        &places.vars,
        &eff_rekey,
    );
    let own_sigma =
        override_at_call(kb, impl_op_sym, &impl_op, spec_op, call, subst, &reading, span)?;
    let mut out: Vec<Value> = Vec::new();
    let mut whole = true;
    // The first `Modify` the call incurs over a parameter whose argument names no place, read
    // off the override's own atom as the call's own is ([`placeless_modify`]).
    let mut leak: Option<PlacelessModify> = None;
    let keys = if places.placeless.is_empty() { None } else { ModifyKeys::new(kb) };
    for e in &impl_op.effects {
        // WI-604: an override's effect can carry a self-receiver PROJECTION
        // (`Stream.isEmpty effects s.E`) that a blanket ref-substitution leaves
        // un-reduced — the exact gap the op's-own-effect loop avoids via
        // `eliminate_type_projections` (the `op_has_projection` path). Ground it
        // here too: project the effect member off the receiver argument's
        // concrete type (`s.E` off `Stream[E = {}]` → `{}`), so a defaulted spec
        // op dispatched to a carrier's `s.E`-effect override (`Iterable.isEmpty`
        // → `Stream.isEmpty` on a pure Stream value) is PURE, not a spurious
        // `undeclared effect: s.E`. Use the reduction ONLY when it GROUNDS to a
        // concrete row; on an ABSTRACT receiver (a `Stream` param whose `E` is
        // unwritten or a bare row variable) elimination instead leaves an unbound
        // row var, a projection identical to the fallback, or errors — none of
        // which a caller can match against a written `E = {}`, so fall back to the
        // blanket re-key (`s.E` → the caller's receiver projection), the pre-WI-604
        // behavior, correct there (the caller declares/threads the abstract row).
        // A projection-free effect (`Modify[b]`) skips elimination and takes the
        // plain re-key, unchanged.
        let sub = if value_contains_projection(kb, e) {
            // The `!effect_is_unresolved_var` guard is load-bearing: when `E` is a
            // bare row var the reduction returns that raw var, which a later
            // `walk_type_deep_value` + concrete-filter would SILENTLY DROP — the
            // guard routes it to the fallback re-key instead so the row survives.
            //
            // The fallback re-key reads VARIABLES only (`ArgPlaces::vars`), as the call site's own
            // projection-bearing effects are left to the variable re-key: a field path's HEAD
            // names the holder, not the field, so `k.E` with `k` bound to `h.s` became `h.E` —
            // the HOLDER's row — and a caller declaring `h.E` loaded with `h.s`'s row undeclared
            // (MEASURED). A path through an argument the call wrapped in `some(…)` reads the
            // argument at the payload, as the call's own effects do (`o.value.s.E` over `some(k)`
            // is `k.s.E`): read as the call's argument itself, `Sp.touch(x, k)` was charged
            // `k.value.s.E`, which no caller can declare, where `Car.touch(x, k)` is charged
            // `k.s.E` (MEASURED).
            match override_declared_at_call(kb, e, &reading, &places.vars, &ctx, None) {
                Some(reduced) if !effect_is_unresolved_var(kb, call.env.param_rigids(), &reduced) => {
                    reduced
                }
                _ => substitute_ref_syms_value(kb, e, &places.vars),
            }
        } else if eff_rekey.is_empty() {
            e.clone()
        } else {
            substitute_ref_syms_value(kb, e, &eff_rekey)
        };
        let sub = if own_sigma.is_empty() {
            sub
        } else {
            walk_type_deep_value(kb, &own_sigma, &sub)
        };
        let walked = walk_type_deep_value(kb, subst, &sub);
        if effect_is_unresolved_var(kb, call.env.param_rigids(), &walked) {
            whole = false;
        } else {
            // WI-20260824-VT8CF — DISCHARGE HERE TOO, through the same owner the
            // op's-own-effect loop uses. σ is built over the IMPL's parameters, because
            // it is the impl's guard (`Int64.div`'s `eq(b, 0)`) being refuted and its
            // `b` that the call's argument must be bound to; the caller names and orders the
            // SPEC op's params, which the loop above pairs through [`bound_arg`] — the
            // ranking ([`positional_param_indices`]) `build_call_guard_sigma` reads too.
            let before = out.len();
            let incurred = push_effect_with_guard_discharge(
                kb,
                flow,
                subst,
                impl_op_sym,
                &guard_sigma,
                impl_has_guarded,
                walked,
                &mut out,
            );
            hold_call_to_guarded_row(
                kb,
                call.env,
                flow,
                &guard_sigma,
                &out[before..],
                impl_op_sym,
                span,
                None,
            )?;
            if let (true, None, Some(keys)) = (incurred, &leak, &keys) {
                leak = placeless_modify(kb, keys, &impl_op.params, e, &places.placeless);
            }
        }
    }
    // WI-20260929-0RP29: a `Modify` over a parameter whose argument names no place is refused
    // here as the call's own is ([`placeless_modify_refusal`]), not left naming the override's
    // parameter in the caller's row (`Modify[T = b]`, which no caller can declare).
    if let Some(leak) = leak {
        return Err(placeless_modify_refusal(kb, impl_op_sym, &leak, span));
    }
    Ok(DerivedRow {
        effects: out,
        whole,
    })
}

/// WI-20260929-0RP29 — a call as the override it dispatches to receives it, by the SPEC
/// operation's parameters: each argument and the type the override gets for it (the call's
/// `some(…)` wrap applied, WI-408 — the call was elaborated against the spec's parameter), and
/// the spec operation's type parameters the call's BRACKET wrote. One view for both paths that
/// type an override at a call ([`dispatched_impl_effects_of`], the WI-606 fallback), so they read
/// one call alike.
pub(super) struct CallToOverride<'a> {
    /// The environment the call is written in — what is in scope at it.
    pub(super) env: &'a TypingEnv,
    pub(super) pos_args: &'a [Rc<NodeOccurrence>],
    pub(super) named_args: &'a [(Symbol, Rc<NodeOccurrence>)],
    /// The parameter each positional argument fills (WI-20260827-1F0QP's ranking).
    pub(super) pos_params: &'a [Option<usize>],
    pub(super) pos_results: &'a [Result<TypeResult, TypeError>],
    pub(super) named_results: &'a [Result<TypeResult, TypeError>],
    /// The arguments the call wrapped in `some(…)`, by unified index (`pos_args ++
    /// named_args`), each with the option type it was validated against.
    pub(super) some_wraps: &'a [(usize, Value)],
    /// The spec operation's type parameters the call's bracket bound (`Sp.op[U = String](…)`).
    pub(super) bracket: &'a [VarId],
    /// The type the call's context expects of its result (a `let` annotation), when it has one.
    pub(super) expected: Option<&'a Value>,
    /// The call's own record of field-path openings ([`CallRecords`]).
    pub(super) openings: &'a PathOpenings,
}

impl CallToOverride<'_> {
    /// The argument bound to spec parameter `i` — the positional one that fills it, else the one
    /// named with its label ([`bound_arg`]) — with its unified index.
    pub(super) fn arg(
        &self,
        kb: &KnowledgeBase,
        spec_params: &[(Symbol, Value)],
        i: usize,
    ) -> Option<(usize, &Rc<NodeOccurrence>)> {
        match bound_arg(kb, spec_params, self.pos_params, i, self.named_args)? {
            BoundArg::Pos(j) => Some((j, &self.pos_args[j])),
            BoundArg::Named(k) => Some((self.pos_args.len() + k, &self.named_args[k].1)),
        }
    }

    /// The synthesized argument at unified index `u`, when it synthesized.
    pub(super) fn result(&self, u: usize) -> Option<&TypeResult> {
        let r = match u.checked_sub(self.pos_args.len()) {
            None => self.pos_results.get(u),
            Some(k) => self.named_results.get(k),
        };
        r.and_then(|r| r.as_ref().ok())
    }

    /// The type the override receives at spec parameter `i`: the argument's own type, or — for
    /// one the call wrapped in `some(…)` — the option OF that type. The option the call
    /// validated against is the spec's DECLARATION, which may write no payload at all: read as
    /// what the override receives, a bare `Option` passed an override's `Option[T = String]`
    /// whatever the argument was, and `Sp.put(x, y, 5)` reached it with `some(5)` (MEASURED).
    pub(super) fn passed(
        &self,
        kb: &mut KnowledgeBase,
        spec_params: &[(Symbol, Value)],
        i: usize,
    ) -> Option<Value> {
        let (u, _) = self.arg(kb, spec_params, i)?;
        let arg_ty = self.result(u)?.ty.clone();
        match self.some_wraps.iter().find(|(w, _)| *w == u) {
            Some((_, declared)) => Some(option_of(kb, declared, arg_ty)),
            None => Some(arg_ty),
        }
    }

    /// The records the call's own readings keep a field path's opening in: an override read at
    /// the call reads the caller's opening of `k.s` where the call does.
    fn records(&self) -> CallRecords<'_> {
        CallRecords {
            caller: self.env,
            call: self.openings,
        }
    }

    /// Each argument that is a value path, by `params` — the override's, aligned with the spec's
    /// by position — as the call's own readings take it ([`call_arg_paths`]): `h.s.T` given
    /// `ww.k` is `ww.k.s.T`.
    fn arg_paths(
        &self,
        kb: &mut KnowledgeBase,
        spec_params: &[(Symbol, Value)],
        params: &[(Symbol, Value)],
    ) -> HashMap<Symbol, Vec<Symbol>> {
        let by_spec = call_arg_paths(
            kb,
            self.env.receiver_aliases(),
            spec_params,
            self.pos_params,
            self.pos_args,
            self.named_args,
        );
        spec_params
            .iter()
            .zip(params)
            .filter_map(|((spec_p, _), (p, _))| by_spec.get(spec_p).map(|path| (*p, path.clone())))
            .collect()
    }

    /// Each of `params` — the override's, aligned with the spec's by position — whose argument
    /// the call wrapped in `some(…)`, with the payload field a path through it reads the
    /// argument at, as the call's own readings take it ([`wrapped_arg_params`]): `o.value.s`
    /// over `some(k)` is `k.s`.
    fn wrapped(
        &self,
        kb: &mut KnowledgeBase,
        spec_params: &[(Symbol, Value)],
        params: &[(Symbol, Value)],
    ) -> HashMap<Symbol, Symbol> {
        if self.some_wraps.is_empty() {
            return HashMap::new();
        }
        let payload = some_payload_label(kb);
        params
            .iter()
            .enumerate()
            .filter(|(i, _)| {
                self.arg(kb, spec_params, *i)
                    .is_some_and(|(u, _)| self.some_wraps.iter().any(|(w, _)| *w == u))
            })
            .map(|(_, (p, _))| (*p, payload))
            .collect()
    }
}

/// What an option-typed parameter receives, as a projection over it reads it, where that is not
/// the argument's own type — or `None` where it is. THE WRAP IS THE VALIDATION'S VERDICT
/// ([`validate_arg_against_param`]), asked on a scratch substitution for a reader that needs the
/// receiver before the arguments are validated:
///
///  * WRAPPED: the option of the argument's type. Decided by the argument's HEAD instead, an
///    argument typed by an ALIAS of an option — which conforms as it is, and is not wrapped —
///    was read as wrapped (MEASURED: `get(m)` over `m: MaybeInt` was typed `MaybeInt`, and the
///    bare `Int64` it returns failed a `match` at run time), and an `Option[T]` passed for an
///    `Option[Option[T]]` — which the call does wrap — as not.
///    The check wraps a value that is decidedly no option even where the option still holds a
///    variable a later argument binds (`k: Option[T = A]` beside `w: Pair[L = h.T, R = A]`,
///    whose unification waits for these receivers), so `pick(box(v: 1), 41, pair(l: 1, r: 0))`
///    receives `Option[T = Int64]` here and at run time alike.
///  * CONFORMS AS IT IS, or not decidable yet (an option or an open variable against an option
///    still holding a variable): `None`, the argument's own type.
///  * REFUSED: the declared option itself, so every projection over it agrees with the argument
///    check, which refuses the call in its own words ("put.k: expected Option[T = Int64], got
///    String") rather than a projection in its ("'String' has no member 'T'", MEASURED: review 9).
pub(super) fn some_wrapped_arg_type(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    arg_ty: &Value,
    param_ty: &Value,
    op: Symbol,
) -> Option<Value> {
    if !is_option_type(kb, param_ty) {
        return None;
    }
    // Only a refusal reads the context, and none is kept.
    let ctx = TypeErrorContext::OperationReturn {
        op_name: op,
        surface: None,
    };
    let mut scratch = subst.clone();
    match validate_arg_against_param(kb, &mut scratch, arg_ty, param_ty, None, ctx, None) {
        ArgValidation::WrapSome { declared } => Some(option_of(kb, &declared, arg_ty.clone())),
        ArgValidation::Ok => None,
        ArgValidation::Fail(_) => Some(walk_type_deep_value(kb, subst, param_ty)),
    }
}

/// THE RECEIVERS A PROJECTION OVER A CALL'S PARAMETERS READS: each parameter's argument type
/// (`arg_types`), or — for an argument the call wraps in `some(…)` — the option the parameter
/// receives ([`some_wrapped_arg_type`]): `k.T` over `k: Option[T = Int64]` given a bare `5` is
/// `Int64`. ONE map for every projection reader of the call — its parameter types, return and
/// effects, an operation-level `requires`, a lambda's hint. Given to three of them only, the
/// others read the raw `Int64`, which has no member `T` since a spec's carrier parameter lends
/// none: `pick(5)` behind `requires Desc[T = k.T]` and `app(5, lambda (x) -> x + 1)` behind `f:
/// (x: k.T) -> Int64` were refused (MEASURED: programs that ran), and a payload with a `T` of
/// its own picked another dictionary in silence.
///
/// TO A FIXPOINT, NOT IN DECLARATION ORDER: an option parameter's own type may project another
/// parameter (`k: Option[T = h.T]`), read at the receivers as they stand — and the receiver it
/// projects may be an option declared AFTER it. Read once in order, `pick(k: Option[T = h.T], h:
/// Option[T = List[T = Int64]])` given two bare lists read `h.T` off the raw list (`Int64`), and
/// a wrong call loaded and failed at run time, a right one was refused (MEASURED: review 9).
/// The passes stop where projections between parameters are acyclic; a cycle is refused at load,
/// and bounded here (see the end).
pub(super) fn projection_receivers<'a>(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    params: &[(Symbol, Value)],
    arg_types: &'a HashMap<Symbol, Value>,
    op: Symbol,
) -> std::borrow::Cow<'a, HashMap<Symbol, Value>> {
    // Each option parameter given an argument, and whether its own type projects another
    // parameter — the only kind whose reading a later pass can change.
    let options: Vec<(Symbol, &Value, &Value, bool)> = params
        .iter()
        .filter(|(_, param_type)| is_option_type(kb, param_type))
        .filter_map(|(param_sym, param_type)| {
            arg_types.get(param_sym).map(|arg_ty| {
                let projects = value_contains_projection(kb, param_type);
                (*param_sym, param_type, arg_ty, projects)
            })
        })
        .collect();
    let mut out = std::borrow::Cow::Borrowed(arg_types);
    if options.is_empty() {
        return out;
    }
    let ctx = TypeErrorContext::OperationReturn {
        op_name: op,
        surface: None,
    };
    // The first pass reads every option; a later one only those whose type projects, at the
    // receivers as the pass before left them.
    let mut pass: Vec<usize> = (0..options.len()).collect();
    for _ in 0..=options.len() {
        let mut changed = false;
        for &i in &pass {
            let (param_sym, param_type, arg_ty, projects) = options[i];
            let read = if projects {
                eliminate_type_projections(kb, param_type, &out, Receivers::Call(None), None, &ctx, None)
                    .unwrap_or_else(|_| param_type.clone())
            } else {
                param_type.clone()
            };
            // `None`: the argument as it stands.
            let received = some_wrapped_arg_type(kb, subst, arg_ty, &read, op);
            let now = received.as_ref().unwrap_or(arg_ty);
            if !out
                .get(&param_sym)
                .is_some_and(|was| views_structurally_equal(kb, was, now))
            {
                let now = received.unwrap_or_else(|| arg_ty.clone());
                out.to_mut().insert(param_sym, now);
                changed = true;
            }
        }
        pass.retain(|&i| options[i].3);
        if !changed || pass.is_empty() {
            return out;
        }
    }
    // REACHED BY A CYCLIC SIGNATURE ONLY (`f(a: Option[T = b.T], b: Option[T = a.T])`), whose
    // readings need not settle. Such a signature is refused loudly at load ("cyclic
    // cross-parameter type projection") and its calls still pass through here; the bound stops
    // them, and the refusal is that check's. MEASURED: an assertion here panicked the loader on
    // four corpus programs of that shape.
    out
}

/// `declared`'s option sort at the payload `payload` — the type of `some(v)` for a `v` of that
/// type, on whichever carrier the payload rides.
pub(super) fn option_of(kb: &mut KnowledgeBase, declared: &Value, payload: Value) -> Value {
    let (base, written) = sort_application_parts(kb, declared)
        .expect("a `some(…)` wrap is validated against an option sort");
    let label = match written.first() {
        Some((k, _)) => *k,
        None => {
            let canon = kb.canonical_sort_sym(base);
            let param = sort_type_params_as_pairs(kb, canon)
                .first()
                .map(|(p, _)| *p)
                .expect("an option sort declares its payload parameter");
            let short = short_name_of(kb.local_name_of(param)).to_owned();
            kb.intern(&short)
        }
    };
    let base_ref = kb.make_sort_ref(base);
    parameterized_value(
        kb,
        base_ref,
        &[(label, payload)],
        crate::kb::node_occurrence::empty_span(),
        None,
    )
}

/// `ty` with each INERT type variable — the element an empty literal leaves undetermined
/// (`[]` is `List[T = ??T]`) — a fresh flexible one, so the type the argument was checked
/// against can decide it.
pub(super) fn open_literal_type_vars(kb: &mut KnowledgeBase, ty: &Value) -> Value {
    map_type_bottom_up(kb, ty, &mut |kb, node| match extract_type(kb, node) {
        TypeExtractor::TypeVar(name) => {
            let vid = kb.fresh_var(name);
            Some(Value::term(kb.alloc(Term::Var(Var::Global(vid)))))
        }
        _ => None,
    })
    .unwrap_or_else(|| ty.clone())
}

/// WI-20260930-JPSDH — a spec operation's declaration and its override's, related position by
/// position: each parameter pair and the two returns, each projection of the spec's masked
/// ([`mask_projections`]: a return holding `s.E` still relates `B = W`). Never by name — an
/// override may declare parameters the spec does not, and name its own as it likes.
///
/// ONE RELATION PER POSITION. Unified into one, a position where the spec writes a type and
/// the override its own parameter (`k: Int64` behind `k: W`) bound that parameter, and the
/// position that relates it to the spec's (`B = W` behind `B = W`) then related two types:
/// the bracket `Sp.pick2[W = String](a, b, 5)` reached nothing, and the call loaded where
/// `Car.pick2[W = String](a, b, 5)` is refused (MEASURED).
pub(super) struct DeclarationsRelated {
    positions: Vec<Substitution>,
}

impl DeclarationsRelated {
    pub(super) fn new(
        kb: &mut KnowledgeBase,
        spec_op: &OperationInfoFull,
        impl_op: &OperationInfoFull,
    ) -> Self {
        let positions = declared_positions(spec_op, impl_op)
            .map(|(spec_ty, impl_ty)| {
                let spec_ty = mask_projections(kb, spec_ty);
                let spec_ty = expand_sorts_deep(kb, &spec_ty, SlotVar::Flexible);
                let impl_ty = expand_sorts_deep(kb, impl_ty, SlotVar::Flexible);
                let mut rel = Substitution::new();
                unify_types(kb, &mut rel, &spec_ty, &impl_ty);
                rel
            })
            .collect();
        Self { positions }
    }

    /// Does the override's own type parameter `own` stand, at some position, where the spec
    /// writes its type parameter `spec`?
    pub(super) fn stands_at(&self, kb: &KnowledgeBase, own: VarId, spec: VarId) -> bool {
        let rep = |rel: &Substitution, vid: VarId| {
            resolved_var(kb, &walk_view(kb, rel, &Value::Var(Var::Global(vid))))
        };
        self.positions.iter().any(|rel| {
            let at = rep(rel, own);
            at.is_some() && at == rep(rel, spec)
        })
    }
}

/// A spec operation's declared types with its override's at the same position: each parameter
/// pair, then the two returns.
fn declared_positions<'a>(
    spec_op: &'a OperationInfoFull,
    impl_op: &'a OperationInfoFull,
) -> impl Iterator<Item = (&'a Value, &'a Value)> {
    spec_op
        .params
        .iter()
        .zip(impl_op.params.iter())
        .map(|((_, spec_ty), (_, impl_ty))| (spec_ty, impl_ty))
        .chain(std::iter::once((
            &spec_op.return_type,
            &impl_op.return_type,
        )))
}

/// How a path that types an override at a call reads the override's DECLARED types there, by
/// the override's own parameters: the type each receives, the caller's variable a projection's
/// receiver is re-keyed to, the one a `denoted` is, and — as the call's own readings take them —
/// the path each argument is, the parameters a path reaches its argument through the payload of,
/// and the records an opening is kept in ([`override_declared_at_call`]). Read without the paths
/// and the records, `Sp.pick(x, ww.k, ww.k.s.t)` over `pick(…, h: Hold, d: h.s.T)` was refused
/// ("expected ?T, got ww.k.s.T") and a slot nested in `h.s.T` was a second unknown, where
/// `Car.pick(…)` loads (MEASURED).
pub(super) struct OverrideReading<'a> {
    pub(super) arg_types: &'a HashMap<Symbol, Value>,
    pub(super) receivers: &'a HashMap<Symbol, Symbol>,
    pub(super) denoted: &'a HashMap<Symbol, Symbol>,
    paths: HashMap<Symbol, Vec<Symbol>>,
    wrapped: HashMap<Symbol, Symbol>,
    records: CallRecords<'a>,
}

impl<'a> OverrideReading<'a> {
    /// The reading of `call` by `params` — the override's, aligned with the spec's by position —
    /// over the types, receivers and denoteds its reader keyed so; what the call's own readings
    /// take besides, it takes from the call.
    pub(super) fn at_call(
        kb: &mut KnowledgeBase,
        call: &'a CallToOverride,
        spec_params: &[(Symbol, Value)],
        params: &[(Symbol, Value)],
        arg_types: &'a HashMap<Symbol, Value>,
        receivers: &'a HashMap<Symbol, Symbol>,
        denoted: &'a HashMap<Symbol, Symbol>,
    ) -> Self {
        OverrideReading {
            arg_types,
            receivers,
            denoted,
            paths: call.arg_paths(kb, spec_params, params),
            wrapped: call.wrapped(kb, spec_params, params),
            records: call.records(),
        }
    }
}

/// A type an override declares, as the call reads it: δ over its projections against the
/// arguments, a projection's receiver re-keyed to the caller's variables and a `denoted`
/// through `denoted` in the same pass — or, for a type holding no projection, the `denoted`
/// re-key alone. `None` when a projection does not eliminate.
pub(super) fn override_declared_at_call(
    kb: &mut KnowledgeBase,
    ty: &Value,
    reading: &OverrideReading,
    denoted: &HashMap<Symbol, Symbol>,
    ctx: &TypeErrorContext,
    span: Option<Span>,
) -> Option<Value> {
    let denoted = (!denoted.is_empty()).then_some(denoted);
    if value_contains_projection(kb, ty) {
        let receivers = (!reading.receivers.is_empty()).then_some(reading.receivers);
        Discharge {
            arg_syms: receivers,
            denoted_syms: denoted,
            arg_paths: Some(&reading.paths),
            wrapped: Some(&reading.wrapped),
            ..Discharge::new(reading.arg_types, Receivers::Call(Some(reading.records)), ctx, span)
        }
        .eliminate(kb, ty)
        .ok()
    } else {
        Some(match denoted {
            Some(map) => substitute_ref_syms_value(kb, ty, map),
            None => ty.clone(),
        })
    }
}

/// WI-20260929-0RP29 — the override's OWN type parameters as this call binds them, the way the
/// qualified call `Car.op(…)` binds them — and, WI-20260930-GJW9Z, those of the sort that
/// declares it which its effects name, as the arguments bind them. One function for both paths
/// that type an override at a call ([`dispatched_impl_effects_of`], the WI-606 fallback,
/// [`concrete_override_threaded`]), so they read one override at one call alike. In order:
///
/// 1. THE BRACKET. The two declarations are related position by position, return included
///    ([`DeclarationsRelated`]); an override parameter standing where the spec writes a type
///    parameter the call's bracket wrote takes it (`Sp.pick2[W = Int64](a, b)`,
///    WI-20260930-JPSDH). A concrete spec type seeds nothing here: the arguments decide first
///    (`a: Animal` given a `cat` is `W = cat`).
/// 2. THE ARGUMENTS' JOIN over the parameters still free, as the qualified call's
///    WI-20260926-NEKR0 step joins them (`a: W, b: W` given a cat and a dog is `W = Animal`).
/// 3. THE ARGUMENTS, each met with the override's parameter at its position — its receiver
///    included (`c: Car[V = W]` given a `Car[V = Int64]`) — a foreign sort's unwritten slot
///    fresh per occurrence on both sides (WI-374: two `nil`s are two lists). What an argument
///    leaves OPEN (a `none`'s payload, `[]`'s element, an unannotated lambda's parameter) is
///    the spec's parameter as the call bound it — the type the call checked it against. A
///    parameter the bracket fixed JUDGES the arguments it types, as the qualified call's
///    bracket does (`Sp.op[U = String](x, 5, "s")` over `k: W, u: W` is refused at `k`).
/// 4. THE CALLER'S EXPECTED TYPE, through the return, for a parameter the arguments left free —
///    the qualified call's WI-270 fill (`let r: Option[T = Pair[A = Int64, B = String]] =
///    Sp.pick2(a, b)`), so the two calls agree on an annotated result.
/// 5. WHAT IS STILL FREE takes the spec's side as the call bound it: the override's parameters
///    and return met with the spec's at this call, each projection reduced against the
///    arguments where it reduces (`-> Option[T = W]` behind `-> Option[T = s.T]`).
/// 6. A parameter two of these bind two ways is the call's error, worded as the qualified
///    call's ([`conflicting_bindings_error`]).
///
/// THE DECLARING SORT'S PARAMETERS ITS EFFECTS NAME are kept from step 3: an override's
/// `effects {EC}` names its carrier's row, which its receiver
/// binds (`Car2.touch(c: Self)` given `x: Car2[V = Int64, EC = R]` incurs `R`). Answered with its
/// own parameters only — and nothing for an override declaring none — a call through the spec
/// op was charged nothing of `EC`, which walked to an unbound variable and was dropped as one,
/// where `Car2.touch(x)` is charged `R`. In step 3 every argument is met with the override's
/// parameter at ITS position, so the receiver binds where the spec's receiver stands, not the
/// first parameter the carrier types; a callback is read at the override's slot, never through
/// the lambda's own binder (`wi_1tjqh`: met as passed, a `@ {EffQ}` slot took a lambda's write
/// to its `k`, a label no caller can declare). Two arguments binding one such parameter two
/// ways do not reach here: a member typing two parameters at one instance where its spec does
/// not is refused where it is declared, and, under a defaulted spec op, at the call's argument
/// check (`pick.s (op-arg)`, MEASURED both spellings). One the effects do not name is not asked
/// for — nothing here would read it.
///
/// Read off the spec's parameters alone, a parameter only the receiver binds stayed free — an
/// unbound row dropped, and a pure caller raised the override's error at run time (unsound,
/// MEASURED) — and `a: Animal` widened `W` past its `cat`; read off the raw arguments alone, the
/// first argument decided a joined parameter, two `nil`s shared `List`'s one `T`, and a bracket
/// reached nothing.
pub(super) fn override_at_call(
    kb: &mut KnowledgeBase,
    impl_op_sym: Symbol,
    impl_op: &OperationInfoFull,
    spec_op: &OperationInfoFull,
    call: &CallToOverride,
    call_subst: &Substitution,
    reading: &OverrideReading,
    span: Option<Span>,
) -> Result<Substitution, TypeError> {
    let own: SmallVec<[VarId; 2]> = impl_op
        .type_params
        .iter()
        .filter_map(|(_, v)| match v {
            Var::Global(vid) => Some(*vid),
            _ => None,
        })
        .collect();
    let declaring: SmallVec<[VarId; 4]> = match impl_parent_sort_of_op(kb, impl_op_sym) {
        Some(sort) if !impl_op.effects.is_empty() => sort_type_params_as_pairs(kb, sort)
            .iter()
            .filter_map(|(_, var)| match kb.get_term(*var) {
                Term::Var(Var::Global(vid)) => Some(*vid),
                _ => None,
            })
            .filter(|&vid| impl_op.effects.iter().any(|e| occurs_in_view(kb, vid, e)))
            .collect(),
        _ => SmallVec::new(),
    };
    if own.is_empty() && declaring.is_empty() {
        return Ok(Substitution::new());
    }
    let n = spec_op.params.len().min(impl_op.params.len());
    let var = |vid: VarId| Value::Var(Var::Global(vid));
    // 1. The declarations related, and the bracket.
    let mut sigma = Substitution::new();
    let mut by_bracket: SmallVec<[VarId; 2]> = SmallVec::new();
    if !call.bracket.is_empty() {
        let related = DeclarationsRelated::new(kb, spec_op, impl_op);
        for &w in &own {
            if let Some(&u) = call.bracket.iter().find(|&&u| related.stands_at(kb, w, u)) {
                let written = walk_type_deep_value(kb, call_subst, &var(u));
                sigma.bind_value(kb, w, written);
                by_bracket.push(w);
            }
        }
    }
    // The SPEC's parameter and return types as the call bound them: each projection eliminated
    // against the arguments where it reduces there (masked where it does not), then the call's
    // σ — the type the call checked each argument against.
    let ctx = TypeErrorContext::OperationReturn {
        op_name: impl_op_sym,
        surface: None,
    };
    let mut spec_args: HashMap<Symbol, Value> = HashMap::new();
    for (i, (spec_p, _)) in spec_op.params.iter().enumerate() {
        if let Some(t) = call.passed(kb, &spec_op.params, i) {
            spec_args.insert(*spec_p, t);
        }
    }
    let spec_at_call = |kb: &mut KnowledgeBase, spec_ty: &Value| {
        let reduced = eliminate_type_projections(kb, spec_ty, &spec_args, Receivers::Call(None), None, &ctx, span)
            .unwrap_or_else(|_| mask_projections(kb, spec_ty));
        let bound = walk_type_deep_value(kb, call_subst, &reduced);
        expand_sorts_deep(kb, &bound, SlotVar::Flexible)
    };
    // 2. The arguments' join, then 3. the arguments themselves. An argument's own type decides
    //    where it is determined (`a: Animal` given a `cat` is `W = cat`); what it leaves OPEN —
    //    a `none`'s payload, an empty literal's element, an unannotated lambda's parameter — is
    //    what the call checked it against, the spec's parameter as the call bound it. Read
    //    alone, `Sp.op(c, none)` bound `W` to a bare `Option` and `Sp.op(c, [])` to a list of
    //    nothing, and the override's `Error[W]` was undeclared in a caller declaring the right
    //    row (MEASURED).
    let passed: Vec<(usize, Symbol, Value, Value)> = (0..n)
        .filter_map(|i| {
            let p = call.passed(kb, &spec_op.params, i)?;
            let p = walk_type_deep_value(kb, call_subst, &p);
            let p = open_literal_type_vars(kb, &p);
            let p = expand_sorts_deep(kb, &p, SlotVar::Flexible);
            let at_call = spec_at_call(kb, &spec_op.params[i].1);
            let mut probe = Substitution::new();
            let p = if unify_types(kb, &mut probe, &p, &at_call)
                && !genuine_contradiction_since(kb, &probe, 0)
            {
                walk_type_deep_value(kb, &probe, &p)
            } else {
                p
            };
            let (impl_p, impl_ty) = &impl_op.params[i];
            Some((i, *impl_p, impl_ty.clone(), p))
        })
        .collect();
    let refs: Vec<(Symbol, &Value, &Value)> =
        passed.iter().map(|(_, p, d, a)| (*p, d, a)).collect();
    join_repeated_type_params(
        kb,
        &mut sigma,
        JoinCandidates::TypeParams(&impl_op.type_params),
        &refs,
    )
    .map_err(|no_join| no_join.into_call_error(kb, impl_op_sym, span))?;
    for (i, impl_p, impl_ty, passed_ty) in &passed {
        let impl_ty = expand_sorts_deep(kb, impl_ty, SlotVar::Flexible);
        // A callback as the override's slot reads it, as the qualified call reads it at the
        // spec's ([`callback_at_slot`]).
        let at_slot = call.arg(kb, &spec_op.params, *i).and_then(|_| {
            callback_at_slot(kb, call.env, &mut sigma, *impl_p, &impl_ty, passed_ty)
        });
        unify_types(kb, &mut sigma, at_slot.as_ref().unwrap_or(passed_ty), &impl_ty);
    }
    //    A parameter the bracket fixed judges the arguments it types, as the qualified call's
    //    bracket does: the join leaves a fixed parameter alone, and the unification above
    //    answers `false` for an argument of another type and records nothing. Unjudged,
    //    `Sp.op[U = String](x, 5, "s")` over `Car.op[W](c, k: W, u: W) effects {Error[W]}`
    //    charged `Error[String]` and raised the `5` (MEASURED). The parameter is read as the
    //    caller's path reads the override's declarations ([`override_declared_at_call`], the
    //    call's effect re-key for a `denoted`: read as written, `st: Strm[T = W, E =
    //    {Modify[hh]}]` refused a stream writing the cell the call passes for `hh`, MEASURED),
    //    against the argument as the override receives it. One whose projection does not
    //    eliminate here is left unjudged, as every argument of the effects path is without a
    //    bracket (WI-20260930-FB53M); the fallback declines at the same parameter.
    for (impl_p, impl_ty) in impl_op.params.iter().take(n) {
        if !by_bracket.iter().any(|&w| occurs_in_view(kb, w, impl_ty)) {
            continue;
        }
        let Some(passed_ty) = reading.arg_types.get(impl_p).cloned() else {
            continue;
        };
        let Some(written) =
            override_declared_at_call(kb, impl_ty, reading, reading.denoted, &ctx, span)
        else {
            continue;
        };
        let context = TypeErrorContext::OperationArgument {
            op_name: impl_op_sym,
            param: *impl_p,
        };
        let mut judged = sigma.clone();
        if let ArgValidation::Fail(err) =
            validate_arg_against_param(kb, &mut judged, &passed_ty, &written, span, context, None)
        {
            return Err(err);
        }
    }
    // 4. What is still free after the arguments, from the caller's expected type — as the
    //    qualified call fills it (WI-270: only a parameter the arguments left free, through the
    //    return; a contradicting claim is the use site's to refuse, so this binds nothing it
    //    disagrees with). A declaring sort's parameter too (WI-20260930-GJW9Z): a result
    //    carrier's `make() -> Self effects {EC}` has no argument to bind `EC`, and `let c:
    //    Car[EC = R] = Mk.make()` is charged `R`, as `Car.make()` there is.
    if let Some(exp) = call.expected.filter(|_| !own.is_empty() || !declaring.is_empty()) {
        let ret = mask_projections(kb, &impl_op.return_type);
        let ret = expand_sorts_deep(kb, &ret, SlotVar::Flexible);
        let mut probe = sigma.clone();
        unify_types(kb, &mut probe, &ret, exp);
        for &w in own.iter().chain(declaring.iter()) {
            if sigma.resolve_as_value(w).is_some() {
                continue;
            }
            if let Some(v) = probe.resolve_as_value(w).cloned() {
                let v = walk_type_deep_value(kb, &probe, &v);
                if kb.collect_vars(&v).is_empty() {
                    sigma.bind_value(kb, w, v);
                }
            }
        }
    }
    // 5. What is still free, from the spec's side as the call bound it: the override's
    //    parameters and return met with the spec's at this call — a parameter only the return
    //    names (`-> Option[T = W]` behind `-> Option[T = s.T]`), or one no argument reaches.
    //    Walked through the relation of step 1 instead, the override's variable led nowhere —
    //    unification had bound the SPEC's variable to it — and a return projection that
    //    reduces here was masked away (MEASURED: `Error[?W]` undeclared).
    if own.iter().any(|&w| sigma.resolve_as_value(w).is_none()) {
        let mut probe = sigma.clone();
        for (spec_ty, impl_ty) in declared_positions(spec_op, impl_op) {
            let at_call = spec_at_call(kb, spec_ty);
            let impl_ty = mask_projections(kb, impl_ty);
            let impl_ty = expand_sorts_deep(kb, &impl_ty, SlotVar::Flexible);
            unify_types(kb, &mut probe, &at_call, &impl_ty);
        }
        for &w in &own {
            if sigma.resolve_as_value(w).is_some() {
                continue;
            }
            if let Some(v) = probe.resolve_as_value(w).cloned() {
                let v = walk_type_deep_value(kb, &probe, &v);
                if kb.collect_vars(&v).is_empty() {
                    sigma.bind_value(kb, w, v);
                }
            }
        }
    }
    // 6. A conflict on an own parameter.
    if let Some((vid, prior, attempted)) = first_genuine_conflict_on(kb, &sigma, &own) {
        let what = override_variable_name(kb, impl_op_sym, impl_op, vid);
        return Err(conflicting_bindings_error(
            kb,
            &sigma,
            &prior,
            &attempted,
            &what,
            impl_op_sym,
            span,
        ));
    }
    let mut kept = Substitution::new();
    for vid in own.into_iter().chain(declaring) {
        if let Some(v) = sigma.resolve_as_value(vid).cloned() {
            let v = walk_type_deep_value(kb, &sigma, &v);
            kept.bind_value(kb, vid, v);
        }
    }
    Ok(kept)
}

/// The name symbol carried by a type-parameter reference in any of the shapes a
/// provider fact / receiver type stores it in — a bare sort, `Ref(p)` or the nullary
/// `Fn{p}` (the `make_name_term` shape), both through [`extract_sort_ref_sym`]; an
/// `Ident`; or a `Var::Global`/`Var::Rigid` (`v.name()`). `None` for anything else.
///
/// WI-20260923-N3W68 (#12) — the nullary-`Fn` arm this function also had is gone. It could
/// fire only where [`extract_sort_ref_sym`] had already declined — on a meta-constructor
/// [`type_head`] classifies apart, `Nothing` — and there it answered `Some` for the `Fn`
/// spelling while the `Ref` spelling answered `None`: one nullary term, two answers
/// (WI-20260902-CZJ2N). Neither spelling names a type parameter. A probe on the arm fired
/// zero times across the workspace suite, so no answer any corpus reads changes.
///
/// WI-599: a `Var::Rigid` counts too — an op's own type params are Skolemized while
/// its body is checked, so a bare carrier argument `c : C` arrives as a rigid var
/// carrying the param's name.
///
/// Read through the view, so on any carrier: a binding a receiver's argument was
/// substituted into need not be a term.
pub(super) fn typaram_occurrence_sym<V: TermView>(kb: &KnowledgeBase, v: &V) -> Option<Symbol> {
    if let Some(s) = extract_sort_ref_sym(kb, v) {
        return Some(s);
    }
    match v.head(kb) {
        // A bare sort is answered above via `extract_sort_ref_sym` (WI-361); `Ident` here.
        ViewHead::Ident(s) => Some(s),
        ViewHead::Var(Var::Global(x)) | ViewHead::Var(Var::Rigid(x)) => Some(x.name()),
        _ => None,
    }
}

/// WI-600 — the `owner_sort`'s canonical `Var::Global` param VarId that a type-param
/// occurrence denotes: the hygienic, identity-keyed replacement for the short-name
/// collapse carrier grounding used to join on. Reads the occurrence's name symbol
/// ([`typaram_occurrence_sym`]) and resolves `owner_sort.<param>` to that sort's
/// canonical param var ([`type_param_vid_in_sort`]). Anchoring to `owner_sort` is
/// what makes the key hygienic — two unrelated sorts' `T` resolve to DISTINCT
/// VarIds, so the match cannot cross-collide (the fragility the retired short-name
/// compare papered over: "safe today only because the compare is scoped per
/// spec↔carrier triad"). `None` when `v` is not a type-param occurrence, or names
/// a parameter `owner_sort` does not declare (a concrete leaf sort like `Int64`).
///
/// ANOTHER SORT'S PARAMETER OF THE SAME NAME IS NOT THIS SORT'S. The resolution below is by
/// the occurrence's LOCAL name, which is what lets a short spelling of the owner's own
/// parameter through; an occurrence that IS a declared parameter says whose it is, and one
/// declared by another sort is refused here. Without it `Seq provides Walk[C = Self,
/// Element = Foreign.Elem]` read `Foreign.Elem` as `Seq`'s own `Elem`, and a construction
/// over a `Seq[Elem = Bool]` was held to an element of `Bool` the provision never named,
/// where the twin written `Foreign.X` was not (MEASURED).
///
/// NOR IS A DECLARATION THAT ONLY SHARES ITS NAME (WI-20261104-G36KK): a sort `Key` declared beside
/// a carrier whose parameter is `Key` is that sort. Taken for the parameter, `Wrap provides
/// Storage[C = Wrap, Val = ns.Key]` at `Wrap[Key = Int64]` read `Val` as `Int64`: `let a: Int64 =
/// g(mkw()); a + 1` loaded and failed at run time, and the spec's own call was refused (MEASURED).
pub(super) fn typaram_ref_vid<V: TermView>(
    kb: &KnowledgeBase,
    v: &V,
    owner_sort: Symbol,
) -> Option<VarId> {
    let name_sym = typaram_occurrence_sym(kb, v)?;
    let local = kb.local_name_of(name_sym);
    let declared = kb.type_param_sym_of(owner_sort, local)?;
    if name_sym != declared {
        let another = kb.symbols.declaring_scope(name_sym).is_some_and(|scope| {
            !kb.symbols.is_type_param(scope, local)
                || kb.canonical_sort_sym(scope.owner()) != kb.canonical_sort_sym(owner_sort)
        });
        if another {
            return None;
        }
    }
    let vid = type_param_global_var(kb, declared)?;
    // A variable is the parameter by IDENTITY, not by its name: a `?T` a provision writes is a
    // variable of the provision's (WI-20261104-G36KK: `provides Storage[C = Wrap[T = Box[V =
    // ?T]], Val = ?T]` read `Val` as the receiver's `T`, and a program typed by it failed at run
    // time).
    if let ViewHead::Var(Var::Global(x)) = v.head(kb) {
        if x != vid {
            return None;
        }
    }
    Some(vid)
}

/// WI-210/WI-224 — find the unique impl operation symbol for a spec-op
/// call. Thin wrapper over `dispatch_spec_op_with_tree` that drops the
/// `ResolvedRequiresNode`. Callers that need the tree (WI-228: requirement
/// projection for Pin-now) call `dispatch_spec_op_with_tree` directly.
pub fn find_unique_impl_op(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
    op_short_sym: Symbol,
    enclosing_requires: &[RequiresEntry],
) -> DispatchOutcome {
    dispatch_spec_op_with_tree(kb, subst, spec_sort, op_short_sym, enclosing_requires).0
}

/// WI-228 — same as `find_unique_impl_op` but also returns the full
/// `ResolvedRequiresNode` (when one was produced). The tree carries the impl's
/// sub_resolutions for conditional instances, which the requirement-
/// insertion pass turns into nested `Dictionary` IR.
///
/// Delegates to `dispatch_spec_op_cached` — the legacy compat path
/// (`find_unique_impl_op`) thus also benefits from WI-226 Cache B.
pub fn dispatch_spec_op_with_tree(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
    op_short_sym: Symbol,
    enclosing_requires: &[RequiresEntry],
) -> (DispatchOutcome, Option<ResolvedRequiresNode>) {
    // Compat entry — no call-site receiver, so no carrier discrimination, no
    // call-site σ context (WI-829 gate off — keeps the coarse defer trigger), and no
    // call-site bracket, hence no selection (WI-841).
    dispatch_spec_op_cached(
        kb,
        subst,
        spec_sort,
        op_short_sym,
        enclosing_requires,
        None,
        None,
        &[],
        &[],
    )
}

/// WI-226 — cached variant of `dispatch_spec_op_with_tree`. Repeated
/// spec-op calls at the same `(SortGoal, scope)` hit the per-KB memo
/// (`kb.resolve_cache`) and skip the SLD walk. The defer-trigger
/// check (which depends on `subst` via `find_requires_slot`) runs
/// uncached because it reads typer-side vars; the rest is keyed on the
/// canonicalized goal + scope.
///
/// WI-829: `disambig` is the call-site σ context (present on the classification
/// path, `None` on the compat wrapper). It σ-gates ONLY the direct defer trigger
/// below — a sole coarse cover whose compound element σ-DISAGREES no longer
/// short-circuits to `Deferred`, so control falls through to `resolve_at_goal` and
/// the deeper dictionary is constructed. The gate runs BEFORE the memo, and only
/// the (σ-independent) `resolve_at_goal` result is cached, so σ never taints the
/// cache key.
/// WI-869 — what a dispatch search failed on, carried out of the resolution that saw
/// it. Pre-rendered rather than kept as a `SortGoal` for the reason
/// `RequirementRefusal` gives: a goal's `TermId`s are arena-refcounted and a
/// diagnostic outlives the resolution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DispatchFailure {
    /// The goal, as `format_goal` rendered it — a CONDITION when a conditional
    /// provision is what declined.
    pub goal_text: String,
    /// The repair the search itself proposed. Empty when it had none.
    pub hint: String,
    /// The sort with abstract values whose instance at the carrier the call's goal was, where
    /// that is where it failed ([`FailedAt::AtCarrier`]): the refusal is a call of its
    /// member's.
    pub through: Option<Symbol>,
}

/// WI-869 — render a [`TypeError::DispatchNoMatch`]'s failure as a trailing clause, or
/// nothing. One owner because two renderers use it — the `TypeError` message and the
/// `LoadError` lowering — and a check whose two texts disagree is worse than one that
/// says less (WI-886). A host's question before the call ([`dictionary_at_selection`])
/// renders its failure through the same clause ([`unmet_clause`]).
pub(super) fn render_unmet(unmet: &Option<Box<DispatchFailure>>) -> String {
    match unmet {
        Some(f) => format!(" \u{2014} {}", unmet_clause(f)),
        None => String::new(),
    }
}

/// [`render_unmet`]'s clause: the goal the search failed at, and its hint where it has one.
pub(super) fn unmet_clause(f: &DispatchFailure) -> String {
    if f.hint.is_empty() {
        format!("unresolved: {}", f.goal_text)
    } else {
        format!("unresolved: {} ({})", f.goal_text, f.hint)
    }
}

pub fn dispatch_spec_op_cached(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
    op_short_sym: Symbol,
    enclosing_requires: &[RequiresEntry],
    carrier: Option<GoalCarrier>,
    disambig: Option<&SigmaCtx>,
    // WI-841 (058 §4.5): the call's explicit provider selections. Rides in the memo
    // KEY as well as into the resolution — a pin changes which impl a goal resolves
    // to, so two calls on one goal that pin differently must not share an entry.
    selected: &[InstanceSelection],
    // WI-20260918-CKD4J — the enclosing operation's own `requires`, for SUB-goals only
    // ([`ResolutionScope::sub_goal_requires`]). In the memo key: it changes the answer.
    sub_goal_requires: &[RequiresEntry],
) -> (DispatchOutcome, Option<ResolvedRequiresNode>) {
    // Direct defer trigger: a spec that is a *direct* `requires` of the
    // enclosing sort (i.e. present in `enclosing_requires`) is dispatched
    // at runtime from the threaded requirement value. The typer arm
    // (WI-239) handles transitive (nested) reachability separately via
    // `find_requires_location` before reaching here, so this trigger only
    // needs the direct chain. The compat API (`find_unique_impl_op`,
    // exercised by the WI-221 tests with synthetic chains) relies on it.
    // WI-829: `disambig` σ-gates the sole cover here exactly as
    // `find_requires_location` did on the classification path — otherwise the
    // shallow-vs-deep compound cover would re-defer here after the tree walk
    // refused it, and construction would never run.
    // WI-841: a spec the CALL SITE pinned does not defer. `Deferred` means "the
    // enclosing frame's dictionary answers this", which is the same forward
    // `resolve_inner`'s `FromScope` step makes and which explicit selection outranks
    // for the same reason (§4.1 tier 1). Without this the pin would be swallowed
    // before any resolution ran, and `f[Spec = W](…)` inside a sort that itself
    // `requires Spec` would mean nothing — the one place selection is most wanted.
    // WI-20261013-0K8WD: the DISPATCH's own selection, out of the call's list — what the
    // call selected for a requirement the callee names is that requirement's, and is
    // read where the callee's frame is filled.
    let pin = pinned_selection_for(kb, selected, spec_sort);
    let pinned_here = pin.is_some();
    if !pinned_here
        && !enclosing_requires.is_empty()
        && find_requires_slot(kb, subst, spec_sort, enclosing_requires, disambig).is_some()
    {
        return (DispatchOutcome::Deferred, None);
    }
    // WI-350: `carrier` rides inside the goal so it participates in the
    // resolve-cache key (a `List` call and a `LogicalStream` call on the
    // same `Stream[T = Int]` goal must not share a memo entry) and reaches
    // `collect_provides_candidates`' impl-sort filter.
    let goal = sort_goal_from_subst(kb, subst, spec_sort, carrier);
    // WI-507: `op_short_sym` is part of the key — `resolve_at_goal`'s outcome
    // reads the spec operation of that short name out of the spec's scope, so
    // two carrier-only ops on the same carrier (`clear(s)` / `insert(s, x)` on
    // a `MutableStack`) share a goal but must NOT share a memo entry.
    // WI-829: the σ-present and σ-less regimes can resolve the same (op, goal,
    // scope) differently (the σ-precise scope cover), so `disambig.is_some()`
    // rides in the key to keep their memo entries apart.
    //
    // But the key is NOT sufficient on the σ-present path when the goal is
    // NON-GROUND: `resolve_at_goal` now reads `ctx.subst` (via `sigma_class`,
    // which chases vars NESTED inside a goal binding, through the rigid bridge
    // too), and what `sort_goal_from_subst` stores is each binding as σ resolved
    // it when the goal was built — a variable still inside it is one that walk
    // could not close. So two σ-present dispatches sharing this goal whose
    // σ classes that variable differently would resolve differently yet collide on
    // the key. A FULLY-GROUND goal has nothing for σ to chase, so its result is
    // determined by the key and stays cacheable; a non-ground σ-present goal
    // bypasses the memo (recomputed, always sound). Every σ-less caller (the
    // compat wrapper, the pre-WI-829 behaviour) keeps the cache unconditionally.
    //
    // WI-841: the SELECTIONS ride in the key. A pin changes which impl the very same
    // goal resolves to, so two sites that pin differently — or one that pins and one
    // that does not — must not share an entry. Whole list, not `is_some()`: unlike
    // `disambig`, its CONTENT decides the answer.
    // WI-20260828-EKWDC: the CARRIER'S ARGUMENTS are held to the same test, because they
    // are now part of what makes a goal ground. `carrier` used to be a `Symbol` — ground
    // by construction — so `bindings` alone answered "has this goal anything for σ to
    // chase"; an argument is read off the receiver's inferred type and can be an
    // unresolved var, which the paragraph above is precisely about. Reading only the
    // bindings would leave a goal the memo treats as determined while its resolution
    // still depends on σ.
    //
    // A BINDING THAT IS NOT HASH-CONSED HAS NO IDENTITY THAT RECURS, so a goal that holds
    // one is resolved each time, as a goal σ can still change is. The key compares such a
    // binding by its allocation ([`value_identity_key`]) — sound: a miss is a recompute —
    // and two dispatches of one goal hold two allocations of it, so its entry would be
    // written and never read. MEASURED over the rows that drive such goals (`wi_2nmxa`,
    // `wi_wbhtm`, `wi_0rp29_nested`, `wi_j38ve`, `wi_020th`, `wi_jn09w`, `wi_kssa4`): 38
    // entries written, none read, two of them a goal the same load had resolved before.
    let parts = || {
        goal.bindings
            .iter()
            .chain(goal.carrier.iter().flat_map(|c| c.args.iter()))
            .map(|(_, v)| v)
    };
    // A dispatch made for a call that runs for an argument may answer what another call of the
    // same goal is refused ([`typing_a_call_for_an_argument`]): it is neither read from the memo
    // nor kept in it.
    let cacheable = parts().all(|v| matches!(v, Value::Term { .. }))
        && (disambig.is_none() || parts().all(|v| type_is_ground(kb, v)))
        && !typing_a_call_for_an_argument();
    let key = cacheable.then(|| {
        (
            op_short_sym,
            goal.clone(),
            enclosing_requires.to_vec(),
            disambig.is_some(),
            pin.cloned(),
            sub_goal_requires.to_vec(),
        )
    });
    if let Some(key) = &key {
        if let Some(cached) = kb.resolve_cache.borrow().get(key) {
            return cached.clone();
        }
    }
    let result = resolve_at_goal(
        kb,
        &goal,
        op_short_sym,
        enclosing_requires,
        disambig,
        pin,
        sub_goal_requires,
    );
    if let Some(key) = key {
        kb.resolve_cache.borrow_mut().insert(key, result.clone());
    }
    result
}

/// Resolve a pre-built `SortGoal` to a `(DispatchOutcome, Option<ResolvedRequiresNode>)`.
/// Shared body of `dispatch_spec_op_with_tree` and `dispatch_spec_op_cached`
/// — they differ only in pre-check (defer trigger) and memoization.
///
/// WI-829: `disambig` is the call-site σ context (`Some` on the classification
/// path, `None` on the compat wrapper). When present it makes the scope
/// `FromScope` check σ-precise, so a shallow-vs-deep compound frame entry no
/// longer coarse-covers a DEEPER goal and re-defers it — the outer goal
/// constructs its deeper dictionary while a sub-goal that σ-AGREES with the
/// frame entry still resolves `FromScope`. Without it (`None`) elements are classified
/// by head only (WI-827's dispatch path) — a bare element still matches an
/// impl-parameter head as a wildcard, though no longer a structured one
/// (WI-20260925-4ZZKZ).
pub(super) fn resolve_at_goal(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    op_short_sym: Symbol,
    enclosing_requires: &[RequiresEntry],
    disambig: Option<&SigmaCtx>,
    // WI-841 (058 §4.5): the call site's explicit selection for THIS goal, for
    // `resolve`'s step 0.
    pin: Option<&InstanceSelection>,
    // WI-20260918-CKD4J — [`ResolutionScope::sub_goal_requires`].
    sub_goal_requires: &[RequiresEntry],
) -> (DispatchOutcome, Option<ResolvedRequiresNode>) {
    let scope = ResolutionScope {
        available_requires: enclosing_requires,
        sigma: disambig,
        pin,
        sub_goal_requires,
    };

    // No matching candidate ⇒ NoCandidates (permissive fall-through), where the call names no
    // witness for the goal (below).
    // An unrelated `SortProvidesInfo` record for the same spec — e.g.
    // `Eq[T = Type]` when the goal is `Eq[T = Int]` — must not gate
    // dispatch: those are distinct specifications about distinct
    // sorts. Per-binding matching in `collect_provides_candidates` is
    // the only mechanism that decides relevance.
    // WI-827/WI-829: `disambig` (the call-site σ, `None` on the compat path)
    // rides into candidate matching and the scope cover check so the whole
    // dispatch resolution is σ-consistent — a σ-disagreeing frame entry does not
    // coarse-cover an empty-candidate goal, and the compound sole-cover gate the
    // caller applied is not re-widened here.
    let candidates = collect_provides_candidates(kb, goal, disambig);
    // A CALL THAT NAMES ITS WITNESS is never `NoCandidates`, the fall-through that left a pinned
    // call to the run time, whose dispatch reads no bracket: where the receiver, as it stands,
    // matches no provision, the resolution reads the goal at the instance the witness provides
    // ([`resolve_inner`]'s step 0, [`goal_at_named_witness`]) or refuses the selection there. Nor
    // is it `Deferred`: a pinned goal consults no scope entry.
    let pinned_witness = pin.and_then(InstanceSelection::witness);
    // A tuple's instance, and a `TypeValue` made from the type, have no provision row: the
    // resolver builds them.
    if candidates.is_empty() && pinned_witness.is_none() && !instance_built_by_the_resolver(kb, goal) {
        for ar in scope.available_requires {
            if ar.required_sort == goal.spec_sort
                && requires_entry_covers_goal(kb, ar, &goal, disambig)
            {
                return (DispatchOutcome::Deferred, None);
            }
        }
        return (DispatchOutcome::NoCandidates, None);
    }

    match dispatch_dictionary(kb, goal, &scope) {
        Ok(tree) => match &tree {
            ResolvedRequiresNode::Leaf { impl_sort, .. }
            | ResolvedRequiresNode::Conditional { impl_sort, .. } => {
                // WI-20261025-7K84M — WHAT THE PROVIDER SUPPLIES FOR THE OPERATION, by the
                // one reader a dictionary of it is dispatched through ([`resolve_op_target_at`],
                // told the application the instance is for). It was the provider's table row
                // for the short name (WI-240), which reads no provision's binding: a body-less
                // `Desc.name[T = Leaf]()` over `Leaf provides Desc[T = Leaf, name = other]` was
                // left the spec operation and died "operation has no body", and with `Leaf`'s
                // own `name` beside the binding it ran the member where the tie is due.
                //
                // An operation that answers from its dictionary
                // ([`answered_by_its_dictionary`]) is the spec's own at every provider, which
                // that reader answers first. Through the table, `sort Door { … operation
                // type_value(n: Int64) -> String }` pinned `TypeValue.type_value[T = Door]()` to
                // `Door`'s member, which died at the call "expected 1 args, got 0" (MEASURED).
                // The spec's operation of the call's short name, read from the spec's scope.
                let Some(spec_op) = kb.operation_declared_in(goal.spec_sort, kb.local_name_of(op_short_sym))
                else {
                    return (DispatchOutcome::NoMatch { unmet: None }, None);
                };
                // Semantic equality is no exception: a carrier's `eq` supplied by a binding
                // (`provides PartialEq[T = Tagged, eq = taggedEq]`) is the call's member as
                // its own member is (decided with the user 2026-11-08). A circular binding,
                // `loopEq(x, y) = eq(x, y)`, then calls itself, as a circular member does.
                // What the provider supplies is the walk's answer (WI-20261216-70TBJ), read by
                // the spec operation's symbol, never a row of a short-name table.
                let application = tree_application(kb, &tree);
                match resolve_op_target_at(kb, *impl_sort, spec_op, application.as_ref()) {
                    // The walk answers the spec operation itself, which runs nothing of its own,
                    // at a provider with no provision of the spec — an instance the resolver
                    // builds, a carrier matched through a chain of provisions: no provision
                    // check owed it the operation, and no instance the dictionary carries reads
                    // it again ([`dispatch_entry`]), so a call has nothing to reach. No match,
                    // as the short-name table answered a provider with no row of the name.
                    Ok(target)
                        if kb.canonical_sym(target) == kb.canonical_sym(spec_op)
                            && !op_is_executable(kb, spec_op)
                            && !provides_rows_of_provider(kb, *impl_sort).any(|row| {
                                same_sort_canonical(kb, row.spec_base, goal.spec_sort)
                            }) =>
                    {
                        (DispatchOutcome::NoMatch { unmet: None }, None)
                    }
                    Ok(target) => (DispatchOutcome::Unique(target), Some(tree)),
                    Err(refusal) => (
                        DispatchOutcome::Unsupplied(refusal.rendered(kb, spec_op)),
                        None,
                    ),
                }
            }
            ResolvedRequiresNode::FromScope { .. } => (DispatchOutcome::Deferred, None),
        },
        Err(DictionaryRefusal::Unresolved(failure)) => (
            DispatchOutcome::NoMatch {
                unmet: Some(Box::new(failure)),
            },
            None,
        ),
        Err(DictionaryRefusal::Ambiguous(tie)) => (DispatchOutcome::Ambiguous(tie), None),
    }
}

/// WI-20261127-3R78F — why the dictionary a dispatch's goal is answered with cannot be built:
/// [`dispatch_dictionary`]'s refusal, before any operation is read out of a provider.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DictionaryRefusal {
    /// A goal of the dictionary resolves to no provider: the goal the search failed at, as
    /// the typer writes it — the call's own goal, a CONDITION of the provision chosen for
    /// it, or a requirement of that provider's frame — with the search's hint.
    Unresolved(DispatchFailure),
    /// Two providers answer a goal of the dictionary and nothing says which — 058 §4.1 tier
    /// 3, forwarded from the level that observed it.
    Ambiguous(InstanceTie),
}

/// The dictionary a dispatch's `goal` is answered with in `scope` — the search a call's
/// dispatch runs ([`resolve_at_goal`]) before it reads the operation out of the provider —
/// or why none is. A tree that answers from `scope` (`FromScope`) is a dictionary too: the
/// dispatch defers to it.
///
/// Its own function because a host asks it with no call ([`dictionary_at_selection`]): one
/// search, so the question cannot come to answer otherwise than the call does.
pub(super) fn dispatch_dictionary(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope,
) -> Result<ResolvedRequiresNode, DictionaryRefusal> {
    let mut stack = GoalStack::default();
    let mut top: Option<TopFailure> = None;
    // Two `None`s: this IS the goal the call made, so there is no enclosing provider
    // whose locality could narrow it (WI-857) and no slot of one to pin (WI-870) —
    // `scope.selected` is the only pin that reaches this level.
    // WI-861: and [`DefaultRung::Consult`], because this IS the unselected DISPATCH 058
    // §3.2's ladder is about — no named slot, so silence here is silence.
    let result = resolve_inner(
        kb,
        goal,
        scope,
        &mut stack,
        None,
        None,
        DefaultRung::Consult,
        &mut top,
    );
    let through = match top {
        Some(TopFailure {
            provider,
            at: FailedAt::AtCarrier,
        }) => Some(provider),
        _ => None,
    };
    match result {
        ResolutionResult::Resolved(tree) => Ok(tree),
        // WI-869: the failure rides out with the verdict — for a conditional provision
        // the goal it names is the unmet CONDITION, which is the only thing that
        // explains the refusal. WHOLE, hint included: the hint is the repair.
        ResolutionResult::NoMatch {
            goal_text, hint, ..
        }
        | ResolutionResult::Undecided {
            goal_text, hint, ..
        } => Err(DictionaryRefusal::Unresolved(DispatchFailure {
            goal_text,
            hint,
            through,
        })),
        // WI-843: the tie is FORWARDED, not restamped. Tier 3's diagnostic is the
        // only one the author now gets, and only `resolve_inner` knows which level
        // tied — substituting `goal.spec_sort` here is exactly the bug that made a
        // conditional witness's subgoal tie report the outer spec.
        ResolutionResult::Ambiguous { tie, .. } => Err(DictionaryRefusal::Ambiguous(tie)),
        // A CYCLE has its own account, and `describe_resolution_failure` is its owner —
        // "construction is cyclic: a -> b -> c" instead of a bare "no impl matches".
        cyclic @ ResolutionResult::Cyclic { .. } => {
            let goal_text = format_goal(kb, goal);
            let hint = describe_resolution_failure(kb, &cyclic);
            Err(DictionaryRefusal::Unresolved(DispatchFailure {
                goal_text,
                hint,
                through,
            }))
        }
    }
}

/// WI-210 — does a per-call binding value match a candidate's binding value, for
/// DISPATCH? [`types_compatible`] first; failing that, a coarse HEAD match through
/// [`sort_sym_of_view`] — two bare sorts by symbol, and two STRUCTURED values by their
/// functor ALONE: `List[T = Int64]` matches `List[T = String]`, and any two effect rows
/// match whatever their labels.
///
/// COARSE BY DESIGN, and load-bearing (WI-20260923-N3W68 #7, which found this doc
/// describing only the bare-sort case, as two spellings of one nominal sort — the deep
/// `sort_ref(name: …)` wrapper it named is retired, WI-361). MEASURED with a probe on the
/// structured case of the fallback: it answered `true` 337 times across the workspace
/// suite, in about fifty tests — effect rows (`{{}} vs {?_, ?_}`) in the stream-combinator
/// dispatch, and same-base applications whose bindings differ by a flex vs a rigid
/// variable (`Wrap[A = ?DT] vs Wrap[A = DT]`) in the σ deferral cover. The finer verdicts
/// are layered ON TOP where they matter — [`entry_sigma_verdict`] for the deferral cover
/// (WI-613), [`match_impl_param`] for slot reconciliation (WI-827), and a PARAMETERIZED
/// candidate never reaches this match from [`match_candidate_against_goal`], whose arm (2)
/// recurses into its bindings — so a `true` here is not binding-level agreement, and a
/// caller that needs that must not read it as such. Tightening the structured arm is a
/// design change with that census as its blast radius, not a correction of this one.
///
/// THE REQUIREMENT COVERS NO LONGER ASK IT OF A COMPOUND (WI-20260929-12NKG): two
/// applications of one sort, two arrows and two tuples are compared part by part before
/// this match is reached ([`concrete_pair_verdict`]), in the σ mode and the coarse one, so
/// the second half of that census — the deferral cover — arrives here as leaves. Read as
/// agreement there, the one head every arrow has let a requirement at one arrow cover a
/// call at any other.
///
/// TWO EXCEPTIONS, and neither is a tightening of the structured arm: a VALUE in a type
/// position (`denoted(value: 3)`) is related by value alone — `types_compatible` decides it and
/// the coarse head never does, because every value-in-type shares the one head `Denoted`
/// (WI-20260924-F3FYJ); and a PROJECTION by its path alone, every projection sharing the one
/// head `expr_carried` (WI-20260911-VNQTR).
///
/// ON ANY CARRIER, read through the view: a per-call value that holds a value in a type
/// position (`MappedStream[…, TransformEffects = {Modify[k]}]`) rides an occurrence, and is
/// matched as its term twin would be.
pub(super) fn dispatch_values_match<P: TermView, C: TermView>(
    kb: &mut KnowledgeBase,
    per_call_value: &P,
    candidate_value: &C,
) -> bool {
    // A universally-quantified candidate matches any per-call value. The
    // fact-loading path stores type-params as `Term::Ref`, the op-signature
    // path as `Term::Var`; both shapes mean "for any T."
    //
    // Reached from [`match_candidate_against_goal`], this is never the PROVIDER'S OWN
    // parameter: that one is bound by its arm (1) ([`impl_param_ref`]) and held to one
    // type. What arrives here from a provision is a parameter of another
    // scope.
    //
    // The CANDIDATE side only. This function also owns half of WI-824's rule —
    // a per-call RIGID does not match a CONCRETE candidate — but owns it
    // EMERGENTLY, via `types_compatible` refusing a var against a sort and
    // `sort_sym_of_view` finding no symbol for a var; nothing below states it.
    // A var-tolerant widening of either would silently re-open that half (the
    // `Leaf` candidate would start matching an abstract `Desc[T = FT]` goal),
    // which the sibling guard in `match_candidate_against_goal` arm (2) cannot
    // catch — it sees only parameterized candidate heads.
    if is_type_param_view(kb, candidate_value) {
        return true;
    }
    // WI-335: dispatch decisions are independent of each other (dispatch
    // values are typically nominal sort_refs; row reasoning is rare).
    // Each call gets a fresh scratch substitution.
    let mut subst = Substitution::new();
    if types_compatible(kb, &mut subst, per_call_value, candidate_value) {
        return true;
    }
    // A VALUE in a type position is related by VALUE, which `types_compatible` has just
    // decided — never by the coarse head below, where every value-in-type has the one
    // head `Denoted` and `N = 4` would match `N = 3` (WI-20260924-F3FYJ, beside the
    // leaf arm it serves in `match_candidate_against_goal`).
    if is_denoted_type(kb, per_call_value) || is_denoted_type(kb, candidate_value) {
        return false;
    }
    // Nor is a PROJECTION, which `types_compatible` relates by its path (WI-400's ζ: equal
    // only to an identical neutral): every projection has the one head `expr_carried`, so the
    // head below read `xs.T` as `ys.T`, and under `m(xs: List, ys: List) requires Big[T =
    // xs.T]` a call at an element of `ys` was handed `xs`'s provider (MEASURED,
    // WI-20260911-VNQTR: two parameters at two providers, the answer the first's).
    if is_projection_type(kb, per_call_value) || is_projection_type(kb, candidate_value) {
        return false;
    }
    let per_call_sym = sort_sym_of_view(kb, per_call_value);
    let candidate_sym = sort_sym_of_view(kb, candidate_value);
    match (per_call_sym, candidate_sym) {
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}
