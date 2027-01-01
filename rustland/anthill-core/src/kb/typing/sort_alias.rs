//! Sort aliases: resolution, the alias index, and well-foundedness of alias shapes.

use super::*;

/// True iff `sym` is a sort-level type parameter — i.e., its short
/// name is registered in the type_params set of its defining scope's
/// parent sort. Distinguishes `sort T = ?` inside `sort Stream { … }`
/// (which IS a type-param) from `sort Term = ?` at namespace level
/// (which is a top-level abstract sort, not a type parameter).
pub(crate) fn is_sort_param_symbol(kb: &KnowledgeBase, sym: Symbol) -> bool {
    let Some(scope) = kb.symbols.declaring_scope(sym) else {
        return false;
    };
    let short_name = kb.local_name_of(sym);
    kb.symbols.is_type_param(scope, short_name)
}

/// The alias target of `SortAlias(<sym>, target)`, matched on EXACT symbol identity.
/// An IDENTITY — it answers "what does THIS declaration alias to" — and, since WI-956,
/// the ONLY thing it answers.
///
/// IT USED TO GUESS. A second pass keyed on the source's LOCAL NAME ran whenever the
/// exact one missed, "for legacy callers that pass a short-name symbol against a
/// qualified pos-arg". A local name means nothing outside the scope that declares it —
/// 37 `SortAlias` sources are named `T` after a stdlib load — so that pass answered
/// with whichever alias came first in `rules_by_functor` order, i.e. an unrelated
/// sort's variable. It had already caused one measured bug: WI-943 found a BRACKET
/// parameter reaching it and being answered `anthill.kernel.T`, so `cmp[T]` and
/// `cmp2[T]` shared one var. WI-943 fixed the caller and left the guess in place.
///
/// WI-956 removed it instead of re-keying it on `(parent, local name)` — MEASURED, with
/// the pass forced to `None` the FULL WORKSPACE ran 4091 tests, 0 failures. Nothing
/// wanted it. A caller that reached it now gets `None`, i.e. "not an alias", which its
/// own diagnostic can say; before, it got a plausible wrong variable.
///
/// A `sym` whose alias is genuinely wanted must therefore BE the declaration's symbol.
/// The three readers that used to lean on the guess build a qualified symbol first;
/// [`type_param_global_var`] reaches an operation's BRACKET parameter through the op's
/// own record, which is where a bracket parameter's variable actually lives.
pub(crate) fn resolve_sort_alias(kb: &KnowledgeBase, sym: Symbol) -> Option<TermId> {
    // The DECLARATION's: a type face is the type reading of its declaration, and an alias
    // that shares its name with an operation has one (WI-20261022-7EXEY) — `-> Money` over
    // `sort Money = Int64` beside `operation Money(c)` is `Money†`, and stood for nothing.
    let sym = sym.plain();
    // WI-659 fast path: the SortAlias index (built once at type-check start by
    // `build_sort_alias_index`) answers in O(1). A built index is COMPLETE, so a miss
    // is a genuine "not a SortAlias" and returns `None` with NO fallback re-scan:
    // unlike a rare `op_info` miss, this is called on MANY non-alias syms, so a
    // fallback-on-miss would re-introduce the very scan the index removes.
    if let Some(index) = &kb.sort_alias_index {
        return index.by_sym.get(&sym).copied();
    }
    scan_sort_aliases(kb, |functor| functor == sym)
}

/// The pre-index scan behind both passes, for calls BEFORE `build_sort_alias_index`
/// (load-time value-typing / alias resolution). Behaviour-identical to pre-WI-659:
/// first `SortAlias` fact in `rules_by_functor` order whose source functor `matches`.
///
/// `rules_by_functor_iter`, not `rules_by_functor`: this loop only `continue`s and
/// `return`s under `&KnowledgeBase`, so it needs no snapshot — and it runs in exactly
/// the window WI-659 measured as `type_check_sorts`' #1 hotspot, where a
/// `Vec<RuleId>` sized to every `SortAlias` fact was being allocated per call, twice
/// per miss.
///
/// WI-956 made it `pub(crate)` for `load`'s
/// [`crate::kb::load::Loader::find_sort_alias_var`], which carried a verbatim copy of this
/// walk. That caller keeps only a `Var` target, and the first cut widened `matches` to
/// `(functor, target)` so the rejection could happen per fact and let the scan CONTINUE
/// — which it had to, while a by-name pass could still be looking at several same-named
/// candidates. With that pass deleted the predicate is an EXACT symbol match, one
/// source has at most one alias (`load`'s `sort_alias_exists` dedup guard; MEASURED,
/// 103 facts over 103 distinct sources in a stdlib load), so there is never a second
/// candidate to continue to and the caller post-filters instead.
pub(crate) fn scan_sort_aliases(
    kb: &KnowledgeBase,
    matches: impl Fn(Symbol) -> bool,
) -> Option<TermId> {
    let alias_sym = kb.try_resolve_symbol("SortAlias")?;
    for rid in kb.rules_by_functor_iter(alias_sym) {
        // WI-955: the SAME per-fact read as `build_sort_alias_index` — this scan is
        // that index's own pre-build fallback for `by_sym`/`by_name`, so a second
        // decoding rule here is exactly the two-readers-two-rules divergence the
        // ticket removed one map over. A denoted-bearing target carries no ground
        // `TermId` and is skipped, as callers want a ground `Var`/alias term.
        let Some((functor, target)) = sort_alias_head_slots(kb, rid) else {
            continue;
        };
        if matches(functor) {
            return Some(target);
        }
    }
    None
}

/// WI-659 — the SortAlias resolution index built once by [`build_sort_alias_index`]
/// so [`resolve_sort_alias`] is O(1) instead of a linear scan of every SortAlias fact
/// per call — the #1 `type_check_sorts` hotspot after WI-656. (It was a DOUBLE scan
/// until WI-956 deleted the by-name pass.)
#[derive(Debug, Default, Clone)]
pub(crate) struct SortAliasIndex {
    /// Source functor Symbol → alias target. Exact identity, and since WI-956 the only
    /// keying: a companion `by_name` map keyed on the source's LOCAL name was deleted
    /// with the pass that read it (see [`resolve_sort_alias`] — a local name does not
    /// identify a declaration outside its own scope).
    ///
    /// WI-954 removed a companion `by_parent` map (parent sort → its declared type
    /// params and their backing vars) that existed solely so
    /// [`reconstruct_sort_params`] could recover a sort's parameter SET from the alias
    /// facts. A parameter's declaration is published now, so that reconstruction reads
    /// it directly and this index is back to answering exactly one question.
    pub(super) by_sym: HashMap<Symbol, TermId>,
}

/// WI-955 — what every reader of a `SortAlias` FACT wants from it: the SOURCE's
/// functor `Symbol` and the TARGET as a ground `TermId`. `None` for a non-fact, a
/// missing slot, a source with no functor head, or a target that is not term-carried.
///
/// Each slot comes back in the form its consumers use, so no caller unwraps a carrier:
/// the source is only ever keyed by identity (`by_sym`), and the target is a `TermId`
/// because that is the type
/// `resolve_sort_alias` answers with. Taking the `RuleId` — not a head — means a caller
/// cannot forget the `is_fact` test and read a RULE's head as a fact.
///
/// Read through [`KnowledgeBase::rule_head_value`] + `TermView` — the CARRIER-NEUTRAL
/// surface `load`'s `sort_alias_exists` already uses — rather than `fact_head_term`,
/// which answers `None` for a head carried as a `Value::Node` and so skips the fact
/// WHOLE on a property no consumer above depends on. `ViewHead::Ref` and `Functor` are
/// both accepted for the source: a nullary sort-ref surfaces as `Ref` through the view
/// (`view_head_for`) and as `Term::Fn` in the store, and means the same either way.
///
/// Not a behaviour change. `assert_sort_alias` builds the head as
/// `[Value::term(sort_ref), target]`, so for a loader-produced alias a value-carried
/// head and a non-term target are the SAME condition and both readings skip it — a
/// stdlib + host-bindings load has 0 value-carried heads among its 107 `SortAlias`
/// facts (measured; `lower_value_or_gate` lowers a denoted target, WI-390). It is here
/// so that BOTH readers of this relation — [`build_sort_alias_index`] and
/// [`scan_sort_aliases`] — decode a fact one way.
fn sort_alias_head_slots(kb: &KnowledgeBase, rid: RuleId) -> Option<(Symbol, TermId)> {
    if !kb.is_fact(rid) {
        return None;
    }
    let head = kb.rule_head_value(rid);
    let src_functor = match head.pos_arg(kb, 0)?.head(kb) {
        ViewHead::Functor {
            functor: s, ..
        } => s,
        _ => return None,
    };
    let target = head.pos_arg(kb, 1)?.as_term_id()?;
    Some((src_functor, target))
}

/// WI-659 — build the SortAlias index in ONE pass. Mirrors [`resolve_sort_alias`]'s
/// scan EXACTLY: each source is filed under its Symbol, insert-if-absent so the FIRST
/// fact per key wins (matching the scan's first-match in `rules_by_functor` order).
/// Value-fact SortAliases (no ground term head) are skipped, as the scan skips them.
/// Run at type-check start, when every SortAlias fact is asserted; SortAlias is
/// load-stable (the typer rewrites bodies, never aliases), so the built index never
/// goes stale within a load.
pub(crate) fn build_sort_alias_index(kb: &mut KnowledgeBase) {
    let Some(alias_sym) = kb.try_resolve_symbol("SortAlias") else {
        return;
    };
    let mut by_sym: HashMap<Symbol, TermId> = HashMap::new();
    for rid in kb.rules_by_functor(alias_sym) {
        let Some((functor, target)) = sort_alias_head_slots(kb, rid) else {
            continue;
        };
        by_sym.entry(functor).or_insert(target);
    }
    kb.sort_alias_index = Some(SortAliasIndex { by_sym });
}

/// WI-374 (§8.1, site-scoped): expand a bare/partial parametric sort
/// application in a callee-signature position to its full application form,
/// minting a FRESH logic var per unwritten declared parameter (type params
/// and effect-row params alike — an unbound plain var IS a row var). Runs
/// per call, so freshness is per application — two occurrences never alias
/// and the sort's canonical vars stay untouched.
///
/// Returns `None` (keep the form as written) when:
/// - the type is `Value::Node`-carried (rebuilding needs occurrence span
///   plumbing),
/// - it is not a sort application, or the sort declares no parameters,
/// - every declared parameter is already written.
///
/// EVERY SORT, the callee's own included (WI-20261001-80ZV8, proposal 070 stage (e)): a
/// reference to the callee's sort that leaves a slot out is any instance of it, as it is of
/// any other sort. It used to be kept bare — this function and its `_deep` sibling were
/// `expand_foreign_…` and took the callee's sort to skip — so that the slot rode the
/// unifier's canonical channel as THIS call's instance (§3's member tie).
///
/// Scope: the TOP-LEVEL form of a param/return position only — the call's own
/// expansion; a bare ref NESTED inside a written binding (`Pair[B = List]`) is
/// expanded by [`expand_sorts_deep`] where a reader needs every depth (the
/// member rule, the WI-606 fallback). An alias resolves to its shape first
/// (WI-381), so only genuinely-open positions get fresh vars.
pub(super) fn expand_sort_application(kb: &mut KnowledgeBase, ty: &Value) -> Option<Value> {
    expand_sort_application_as(kb, ty, SlotVar::Flexible)
}

/// What an unwritten slot becomes in [`expand_sort_application_as`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SlotVar {
    /// A logic variable the call solves — the slot of a parameter an argument will fill.
    Flexible,
    /// A rigid — ANY type, fixed but unknown: the slot of a type something else chooses
    /// (the spec's side of a member comparison, WI-20260929-0RP29).
    Rigid,
}

/// [`expand_sort_application`] with the unwritten slots minted as `slot`.
pub(super) fn expand_sort_application_as(
    kb: &mut KnowledgeBase,
    ty: &Value,
    slot: SlotVar,
) -> Option<Value> {
    let (base, written) = sort_application_parts(kb, ty)?;
    let bindings = mint_unwritten_slots(kb, base, &written, slot)?;
    // On the carrier the written arguments need: the hash-consed application where each
    // is a term, the occurrence where one holds a value (`Buf[N = 3]` opens its `T` as
    // `Buf[T = Int64]` opens nothing).
    let (sp, owner) = site_of(ty);
    let base_ref = kb.make_sort_ref(base);
    Some(parameterized_value(kb, base_ref, &bindings, sp, owner))
}

/// WI-20260929-0RP29 — a type rebuilt from its leaves up, on any carrier: each node's children
/// first — an application's bindings, a named tuple's fields, an arrow's parameter and result —
/// then `f` asked of the node so rebuilt, answering its replacement or `None` to keep it. A spec
/// view, an effect-expression node, an effect row and a ∀ are leaves, and so is a binding in an
/// EFFECT-ROW slot: `E = Error` is a row whose labels are compared as written, not a type whose
/// slots a walk may open (the gate [`rigidify_unwritten_sort_params`] keeps for the same reason —
/// opened, the one label read two ways). Read through [`extract_type`]; a rebuilt form takes the
/// carrier its builder chooses. `None` when nothing changed, so an unchanged subtree keeps its
/// carrier.
pub(super) fn map_type_bottom_up(
    kb: &mut KnowledgeBase,
    ty: &Value,
    f: &mut dyn FnMut(&mut KnowledgeBase, &Value) -> Option<Value>,
) -> Option<Value> {
    let (sp, owner) = site_of(ty);
    let rebuilt: Option<Value> = match extract_type(kb, ty) {
        TypeExtractor::Parameterized { base, bindings }
            if !is_sort_view_functor(kb, base) && kb.effect_ctor(base).is_none() =>
        {
            let mut changed = false;
            let mut out: Vec<(Symbol, Value)> = Vec::with_capacity(bindings.len());
            for (k, v) in bindings {
                let short = short_name_of(kb.local_name_of(k)).to_owned();
                let mapped = if sort_param_is_effect_row(kb, base, &short) {
                    None
                } else {
                    map_type_bottom_up(kb, &v, f)
                };
                changed |= mapped.is_some();
                out.push((k, mapped.unwrap_or(v)));
            }
            changed.then(|| {
                let base_ref = kb.make_sort_ref(base);
                parameterized_value(kb, base_ref, &out, sp, owner)
            })
        }
        TypeExtractor::NamedTuple(fields) => {
            let mut changed = false;
            let mut out: Vec<(Symbol, Value)> = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                let mapped = map_type_bottom_up(kb, &v, f);
                changed |= mapped.is_some();
                out.push((k, mapped.unwrap_or(v)));
            }
            changed.then(|| named_tuple_value(kb, &out, sp, owner))
        }
        TypeExtractor::Arrow {
            param,
            result,
            effects,
            binders,
        } => {
            let p = map_type_bottom_up(kb, &param, f);
            let r = map_type_bottom_up(kb, &result, f);
            (p.is_some() || r.is_some()).then(|| {
                let (p, r) = (p.unwrap_or(param), r.unwrap_or(result));
                arrow_value(kb, &p, &r, &effects, binders, sp, owner)
            })
        }
        _ => None,
    };
    let replaced = f(kb, rebuilt.as_ref().unwrap_or(ty));
    replaced.or(rebuilt)
}

/// An arrow rebuilt around its children — an occurrence, as every arrow the typer builds is
/// (WI-470: an arrow is a binder, and is not hash-consed). Its own `binders` are handed on
/// as the arrow being rebuilt had them.
pub(super) fn arrow_value(
    kb: &mut KnowledgeBase,
    param: &Value,
    result: &Value,
    effects: &Value,
    binders: Option<Value>,
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> Value {
    let p = value_to_type_child_at(kb, param, span, owner);
    let r = value_to_type_child_at(kb, result, span, owner);
    let e = value_to_type_child_at(kb, effects, span, owner);
    Value::Node(kb.make_arrow_occ(p, r, e, binders, span, owner))
}

/// WI-20260929-0RP29 — [`expand_sort_application_as`] at EVERY depth, on any carrier:
/// each bare or partial sort application in `ty` — the top form, or one nested in a
/// written binding, a named tuple's field, an arrow's parameter or result — gets its unwritten
/// slots as `slot`, fresh per occurrence, so `Pair[A = List, B = List]` is two lists of their
/// own element types and `List[T = Option]` an option of any element; an occurrence-carried
/// type (`Buf[N = 3]`, a type holding a value) is expanded as its `N = Bool` twin is. An
/// effect row's labels are kept as written. `ty` itself when nothing changed.
pub(super) fn expand_sorts_deep(kb: &mut KnowledgeBase, ty: &Value, slot: SlotVar) -> Value {
    let how = SlotExpansion {
        slot: Some(slot),
        under_param: Some(slot),
        rows: false,
    };
    expand_slots(kb, ty, how).unwrap_or_else(|| ty.clone())
}

/// WI-20261130-PNDTK — the type of a CONSTRUCTED argument as the call binds its callee's type
/// parameters to it: each slot the construction leaves free a fresh variable of this call
/// (kernel-language §8.1: "a construction leaves its sort's parameter free, for whatever consumes
/// the value to fix — … a generic slot a sibling argument fixes"). Two slots are free there:
///
/// - a parameter the construction's own sort leaves unwritten at the TOP (`nil` is a bare `Stk`),
///   but not a named requirement slot: its value names the provider the construction chose, which
///   no variable of the call stands for, and the requirement's refusal names the slot unwritten;
/// - a placeholder, at any depth (`[]` is `List[T = ?T]`, and `box(v: "a")` leaves `Box`'s `F` as
///   `?_`): a value of every instance there, which no join leaves where a type was said.
///
/// NOT a sort left bare BELOW the top: a field's join can leave one that holds a value
/// (`cons(h: cons(h: 1, t: nil), t: cons(h: nil, t: nil))` is a `Stk[T = Stk]` whose `Stk` holds an
/// `Int64`), and opened, a sibling argument chose its type (MEASURED, review of a first version).
/// Nor a HIGHER-KINDED slot, unwritten or a placeholder: a constructor goes there, which no
/// variable of the call stands for — opened, `Hk3[G[T]]`'s unwritten `G` took the `Int64` a sibling
/// gave `P.Val = G`, and the call ran (MEASURED, review of this change).
///
/// With each variable minted, what it closes back to where the call fixes nothing — the
/// placeholder the construction wrote, an unwritten slot's being the anonymous `?_` — so what
/// leaves the call is what the construction said (`CallOpening::close_unfixed`). `None` where
/// nothing is free.
pub(super) fn open_argument_slots(
    kb: &mut KnowledgeBase,
    ty: &Value,
) -> Option<(Value, Vec<OpenedSlot>)> {
    let mut minted: Vec<OpenedSlot> = Vec::new();
    let top = open_top_level_slots(kb, ty, &mut minted);
    let at = top.as_ref().unwrap_or(ty);
    let placeholders = open_placeholders(kb, at, "T", &mut minted);
    let opened = placeholders.or(top)?;
    Some((opened, minted))
}

/// WI-20261130-PNDTK — a variable a call minted for a slot its constructed argument leaves free
/// ([`open_argument_slots`]).
pub(super) struct OpenedSlot {
    pub(super) vid: VarId,
    /// What it closes back to where the call fixes nothing: the placeholder the construction
    /// wrote there, or the anonymous `?_` for a slot it left unwritten.
    pub(super) closes_to: Value,
    /// Did the construction WRITE a placeholder there (`[]`'s element, `box(v: "a")`'s `F`)? The
    /// parent bound what met it to that placeholder, a callee's own parameter included; at an
    /// unwritten slot (`nil`'s `T`) it bound nothing.
    pub(super) written: bool,
}

/// [`open_argument_slots`]' top-level half: `ty`, a sort application, with each slot it leaves
/// unwritten — not a named requirement slot, not a higher-kinded one — a fresh variable named
/// after the slot, pushed to `minted` closing to the anonymous `?_`. `None` where it leaves none.
fn open_top_level_slots(
    kb: &mut KnowledgeBase,
    ty: &Value,
    minted: &mut Vec<OpenedSlot>,
) -> Option<Value> {
    let (base, written) = sort_application_parts(kb, ty)?;
    if is_sort_view_functor(kb, base) || kb.effect_ctor(base).is_some() {
        return None;
    }
    let declared: SmallVec<[Symbol; 4]> = sort_type_params_as_pairs(kb, base)
        .iter()
        .map(|(q, _)| *q)
        .collect();
    let provider_slots: SmallVec<[Symbol; 2]> = kb
        .named_requirement_slots(kb.canonical_sort_sym(base))
        .iter()
        .map(|s| s.binder)
        .collect();
    let mut out: Vec<(Symbol, Value)> = written.clone();
    let before = out.len();
    for q in declared {
        let short = short_name_of(kb.local_name_of(q)).to_owned();
        let is_written = written
            .iter()
            .any(|(k, _)| short_name_of(kb.local_name_of(*k)) == short);
        let names_a_provider = provider_slots.iter().any(|b| kb.local_name_of(*b) == short);
        if is_written || names_a_provider || slot_is_higher_kinded(kb, base, q) {
            continue;
        }
        let short_sym = kb.intern(&short);
        let vid = kb.fresh_var(short_sym);
        let anonymous = kb.intern("?_");
        let closes_to = Value::term(kb.make_type_var(anonymous));
        minted.push(OpenedSlot { vid, closes_to, written: false });
        out.push((short_sym, Value::term(kb.alloc(Term::Var(Var::Global(vid))))));
    }
    if out.len() == before {
        return None;
    }
    let (sp, owner) = site_of(ty);
    let base_ref = kb.make_sort_ref(base);
    Some(parameterized_value(kb, base_ref, &out, sp, owner))
}

/// [`open_argument_slots`]' placeholder half: `ty` with each placeholder in it a fresh variable
/// named after the slot it stands in (`slot` at the top), pushed to `minted` closing back to that
/// very placeholder. Walked as [`map_type_bottom_up`] walks a type — an effect-row slot a leaf — but
/// for a higher-kinded slot, also a leaf, and an arrow, which no argument opened holds (a call
/// with a callable opens nothing). `None` where it opens none.
fn open_placeholders(
    kb: &mut KnowledgeBase,
    ty: &Value,
    slot: &str,
    minted: &mut Vec<OpenedSlot>,
) -> Option<Value> {
    if let TypeHead::TypeVar(_) = type_head(kb, ty) {
        let name = kb.intern(slot);
        let vid = kb.fresh_var(name);
        minted.push(OpenedSlot { vid, closes_to: ty.clone(), written: true });
        return Some(Value::term(kb.alloc(Term::Var(Var::Global(vid)))));
    }
    let (sp, owner) = site_of(ty);
    match extract_type(kb, ty) {
        TypeExtractor::Parameterized { base, bindings }
            if !is_sort_view_functor(kb, base) && kb.effect_ctor(base).is_none() =>
        {
            let mut changed = false;
            let mut out: Vec<(Symbol, Value)> = Vec::with_capacity(bindings.len());
            for (k, v) in bindings {
                let short = short_name_of(kb.local_name_of(k)).to_owned();
                let leaf = sort_param_is_effect_row(kb, base, &short) || slot_is_higher_kinded(kb, base, k);
                let mapped = if leaf { None } else { open_placeholders(kb, &v, &short, minted) };
                changed |= mapped.is_some();
                out.push((k, mapped.unwrap_or(v)));
            }
            changed.then(|| {
                let base_ref = kb.make_sort_ref(base);
                parameterized_value(kb, base_ref, &out, sp, owner)
            })
        }
        TypeExtractor::NamedTuple(fields) => {
            let mut changed = false;
            let mut out: Vec<(Symbol, Value)> = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                let mapped = open_placeholders(kb, &v, slot, minted);
                changed |= mapped.is_some();
                out.push((k, mapped.unwrap_or(v)));
            }
            changed.then(|| named_tuple_value(kb, &out, sp, owner))
        }
        _ => None,
    }
}

/// Is `key` a HIGHER-KINDED parameter of `head`'s sort — one declaring parameters of its own
/// (`F` of `sort Tagged[F[T], A]`), whose binding is a constructor unapplied?
pub(crate) fn slot_is_higher_kinded(kb: &KnowledgeBase, head: Symbol, key: Symbol) -> bool {
    let Some(sort) = kb.type_arg_owner(head) else {
        return false;
    };
    kb.type_param_sym_of(sort, short_name_of(kb.local_name_of(key)))
        .is_some_and(|param| !kb.type_param_syms_of(param).is_empty())
}

/// Proposal 074 stage 8 (§6, G1; decided with the user 2026-11-13) — the members of the
/// higher-kinded parameter `param` that are ROWS, by use: written as a row in an operation's
/// signature or an entity's field type ([`KnowledgeBase::hk_row_member_written`], `M[E =
/// {}]`), or named as a row of the
/// spec's own higher-kinded slot a clause binds `param` to (`greet[M[E, T]] …
/// requires GradedMonad[M = M]`: `E`, because `GradedMonad`'s `M` has a row there; a minted
/// carrier, `m: GradedMonad[M = P]` or the member sugar's, likewise). Empty for any other sort.
/// [`sort_param_is_effect_row`] reads it beside the `effects E = ?` anchor.
pub(crate) fn hk_row_members(kb: &KnowledgeBase, param: Symbol) -> Vec<Symbol> {
    hk_row_members_seen(kb, param, &mut Vec::new())
}

fn hk_row_members_seen(kb: &KnowledgeBase, param: Symbol, seen: &mut Vec<Symbol>) -> Vec<Symbol> {
    if seen.contains(&param) || !is_sort_param_symbol(kb, param) {
        return Vec::new();
    }
    let members: Vec<Symbol> = kb.type_param_syms_of(param).to_vec();
    if members.is_empty() {
        return Vec::new();
    }
    seen.push(param);
    let mut rows: Vec<Symbol> = members
        .iter()
        .copied()
        .filter(|m| kb.hk_row_member_written(*m))
        .collect();
    // BY NAME, as a constructor fills the slot (WI-20261124-H31PJ): `F`'s `E` is a row where the
    // slot it is bound to has a row named `E`.
    for slot in clause_slots_binding(kb, param) {
        let their_rows = hk_row_members_seen(kb, slot, seen);
        for mine in &members {
            let name = short_name_of(kb.local_name_of(*mine));
            let theirs = their_rows.iter().any(|t| short_name_of(kb.local_name_of(*t)) == name);
            if theirs && !rows.contains(mine) {
                rows.push(*mine);
            }
        }
    }
    rows
}

/// The higher-kinded slots of specs a clause binds `param` to: `GradedMonad`'s `M` for
/// `requires GradedMonad[M = M]` and for a parameter typed `GradedMonad[M = P]`, read off the
/// declaration `param` belongs to — the operation's `requires` and parameter types, or the
/// sort's own `requires`, or the clause the member sugar wrote for its carrier.
fn clause_slots_binding(kb: &KnowledgeBase, param: Symbol) -> Vec<Symbol> {
    let Some(scope) = kb.symbols.declaring_scope(param) else {
        return Vec::new();
    };
    let owner = scope.owner();
    // Each clause as the spec it names and its bindings: an operation's `requires` and
    // parameter types are types (`GradedMonad[M = M]`), a sort's `requires` a spec view.
    let clauses: Vec<(Symbol, Vec<(Symbol, Value)>)> = if scope.is_operation() {
        match crate::kb::op_info::lookup_operation_info(kb, owner) {
            Some(rec) => rec
                .requires
                .iter()
                .chain(rec.params.iter().map(|(_, t)| t))
                .filter_map(|t| match extract_type(kb, t) {
                    TypeExtractor::Parameterized { base, bindings } => {
                        Some((base, bindings.into_iter().collect()))
                    }
                    _ => None,
                })
                .collect(),
            None => Vec::new(),
        }
    } else {
        direct_requires(kb, owner)
            .into_iter()
            .filter_map(|e| {
                unwrap_spec_view_value(kb, &e.spec)
                    .map(|(_, bindings)| (e.required_sort, bindings.into_iter().collect()))
            })
            .collect()
    };
    let mut out = Vec::new();
    for (base, bindings) in clauses {
        for (key, v) in bindings {
            let names_param = match extract_type(kb, &v) {
                TypeExtractor::SortRef(s) => kb.canonical_sym(s) == kb.canonical_sym(param),
                TypeExtractor::FlexVar { .. } => kb
                    .value_global_var(&v)
                    .and_then(|vid| kb.type_param_of_canonical_var(vid))
                    .is_some_and(|p| kb.canonical_sym(p) == kb.canonical_sym(param)),
                _ => false,
            };
            if !names_param {
                continue;
            }
            if let Some(slot) = kb.type_param_sym_of(base, short_name_of(kb.local_name_of(key))) {
                if !kb.type_param_syms_of(slot).is_empty() {
                    out.push(slot);
                }
            }
        }
    }
    out
}

/// Proposal 074 stage 8 (§6; kernel-language §5.2) — a CONSTRUCTOR, the value a higher-kinded
/// slot takes: a sort with the parameters it writes (`Option`, `Box`, `Pair[A = Int64]`,
/// `OptionT[F = F]`), and the ones it leaves OPEN — declared and unwritten, a defaulted one too
/// (§8.1: no default at such a slot) — in declaration order: `[T]`, `[V]`, `[B]`, `[T]`. It fits
/// a slot whose parameters are its open ones BY NAME ([`constructor_fits_slot_names`],
/// WI-20261124-H31PJ).
#[derive(Clone, Debug)]
pub(crate) struct Constructor {
    pub(crate) base: Symbol,
    pub(crate) written: Vec<(Symbol, Value)>,
    pub(crate) open: Vec<Symbol>,
}

/// The constructor `v` is, where it is a concrete sort, bare or applied, or a HIGHER-KINDED
/// parameter (`F` of `sort UseM[F[T]]`, over its own parameters); `None` for anything else (a
/// type parameter of another kind, a variable, a tuple, an arrow).
///
/// A higher-kinded parameter is one (proposal 074 stage 8, part 2): under `requires Monad[M =
/// F]`, `M[T = Int64]` is `F[T = Int64]`. MEASURED before: `UseM`'s `lift(x: Int64) -> F[T =
/// Int64] = Monad.pure(x)` was refused, "expected F[T = Int64], got M[T = Int64]".
pub(crate) fn constructor_of(kb: &mut KnowledgeBase, v: &Value) -> Option<Constructor> {
    // A higher-kinded parameter's own variable, where a binding left a carrier at it (`M :=
    // ?F` under `requires Monad[M = F]`), or the skolem a body reads it at: that parameter,
    // over its own parameters.
    let skolem = match v {
        Value::Term { id, .. } => match kb.get_term(*id) {
            Term::Var(Var::Rigid(rv)) => kb.rigid_carrier(*rv),
            _ => None,
        },
        _ => None,
    };
    if let Some(param) = skolem.or_else(|| {
        kb.value_global_var(v)
            .and_then(|vid| kb.type_param_of_canonical_var(vid))
            .filter(|p| is_higher_kinded_param(kb, *p))
    }) {
        let open = kb.type_param_syms_of(param).to_vec();
        return Some(Constructor {
            base: param,
            written: Vec::new(),
            open,
        });
    }
    let (base, written) = sort_application_parts(kb, v)?;
    if genuine_concrete_sort(kb, base).is_none() && !is_higher_kinded_param(kb, base) {
        return None;
    }
    // EVERY parameter it does not write is open, one with a default too: a sort written into a
    // higher-kinded slot is the unapplied constructor, and takes no default (kernel-language
    // §8.1) — `Seq` under `sort Seq[T = Int64]` is the constructor over `T` at `F[T]`.
    // WI-20261124-H31PJ: proposal 074 stage 8 left a defaulted one out, which no check read
    // until the binding of a written type was judged, and then refused `Holder[F = Seq, …]`.
    let open = kb
        .type_param_syms_of(base)
        .iter()
        .copied()
        .filter(|q| {
            let short = kb.local_name_of(*q);
            !written.iter().any(|(k, _)| kb.local_name_of(*k) == short)
        })
        .collect();
    Some(Constructor { base, written, open })
}

/// Does `ctor` leave open exactly the parameters the higher-kinded parameter `carrier` declares,
/// BY NAME — `Option` (`T`) and `Result[E = E]` (`T`) at `M[T]`, `Delay` (`T`, `E`) at `M[T,
/// E]`? A constructor slot is applied as any sort is, by its parameters' names, so a constructor
/// it takes is one an application of the slot's names is an application of (kernel-language
/// §5.2; WI-20261124-H31PJ, decided with the user 2026-12-19, superseding proposal 074's H4,
/// which lined them up by order: `Box` over `V` and `Pair[A = Int64]` over `B` no longer fit
/// `M[T]`).
pub(crate) fn constructor_fits_slot_names(kb: &KnowledgeBase, ctor: &Constructor, carrier: Symbol) -> bool {
    let slots = kb.type_param_syms_of(carrier);
    slots.len() == ctor.open.len()
        && slots.iter().all(|slot| {
            let want = short_name_of(kb.local_name_of(*slot));
            ctor.open.iter().any(|o| short_name_of(kb.local_name_of(*o)) == want)
        })
}

/// `ctor` applied at the arguments `args` of an application headed by the higher-kinded
/// parameter `carrier` (`M[T = A]`'s `[(T, A)]`): each argument binds the constructor's open
/// parameter OF ITS NAME, as an application of any sort binds by name, so `M[T = A]` with `M =
/// Option` is `Option[T = A]` and with `M = Result[E = E]` is `Result[E = E, T = A]`. `None`
/// where the constructor does not leave open the slot's names ([`constructor_fits_slot_names`]:
/// `Box` over `V`, `Pair`, `Option[T = Int64]` at `M[T]`), which a provision, a written binding
/// and a bracket refuse where they are written. An argument the application leaves out stays
/// open.
pub(crate) fn apply_constructor(
    kb: &mut KnowledgeBase,
    ctor: &Constructor,
    carrier: Symbol,
    args: &[(Symbol, Value)],
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> Option<Value> {
    if kb.type_param_syms_of(carrier).is_empty() || !constructor_fits_slot_names(kb, ctor, carrier) {
        return None;
    }
    // Every key bare, as a written type keys its bindings: a written one may come back keyed by
    // the parameter's qualified symbol, and one application with two spellings of its keys is a
    // second term for one type.
    let mut bindings: Vec<(Symbol, Value)> = Vec::with_capacity(ctor.written.len() + args.len());
    for (k, v) in ctor.written.iter().chain(args) {
        let bare = short_name_of(kb.local_name_of(*k)).to_string();
        bindings.push((kb.intern(&bare), v.clone()));
    }
    let base = kb.make_sort_ref(ctor.base);
    Some(parameterized_value(kb, base, &bindings, span, owner))
}

/// Is `param` a higher-kinded type parameter — a MARKED one, backed by a variable (WI-452),
/// that declares parameters of its own, `M` of `sort Monad[M[T]]`? A parametric sort declares
/// parameters too, and is none (`List`).
pub(crate) fn is_higher_kinded_param(kb: &KnowledgeBase, param: Symbol) -> bool {
    !kb.type_param_syms_of(param).is_empty()
        && resolve_sort_alias(kb, param)
            .is_some_and(|t| matches!(kb.get_term(t), Term::Var(Var::Global(_))))
}

/// Proposal 077.1 §5 — `ty`, the type of an operation's parameter, with a variable written into
/// each slot it leaves out BELOW ITS TOP: `List[Bag]` over `sort Bag[T]` is `List[Bag[T = ?T]]`. A
/// type argument left out in a parameter's type, at any level of the type, is a type parameter of
/// the operation (kernel-language §8.1: the four ways of leaving one out "all mean the same
/// thing"), so the loader lists each variable with those the signature writes (`minted`). MEASURED
/// before (2026-12-30): `bags(bs: List[Bag])` took `[bag([true]), bag([3])]`, which `bags[T](bs:
/// List[Bag[T]])` refuses, and its body joined the two lists into one.
///
/// ITS TOP IS LEFT AS WRITTEN: a call opens it ([`expand_sort_application`]), and the body names the
/// slot by the parameter (`l.T`). An anonymous `?` below the top is a slot left out.
///
/// NOT OPENED, as [`super::rigidify_unwritten_sort_params`] does not: what stands in an effect-row
/// slot, whose labels are compared as written; a named requirement slot, which the requirement
/// answers; a higher-kinded slot, which holds a constructor; a function type. A slot with a default takes it
/// (proposal 069). `None` when nothing is left out.
pub(crate) fn open_slots_below_the_top(
    kb: &mut KnowledgeBase,
    ty: &Value,
    minted: &mut Vec<TermId>,
) -> Option<Value> {
    open_slots_at(kb, ty, true, None, minted)
}

/// Does `ty` leave a type argument out that [`open_slots_below_the_top`] opens where `ty` stands
/// below the top — `Bag`, `Bag[T = ?]`, `Option[Bag]`?
pub(super) fn leaves_an_argument_out(kb: &mut KnowledgeBase, ty: &Value) -> bool {
    open_slots_at(kb, ty, false, None, &mut Vec::new()).is_some()
}

/// [`leaves_an_argument_out`] for the type of a field of `own`'s constructor: the sort's own bare
/// name, `Self`, is the sort at its parameters there, and leaves nothing out (`tail: Self`).
pub(super) fn field_leaves_an_argument_out(kb: &mut KnowledgeBase, own: Option<Symbol>, ty: &Value) -> bool {
    open_slots_at(kb, ty, false, own, &mut Vec::new()).is_some()
}

fn open_slots_at(
    kb: &mut KnowledgeBase,
    ty: &Value,
    top: bool,
    own: Option<Symbol>,
    minted: &mut Vec<TermId>,
) -> Option<Value> {
    fn mint(kb: &mut KnowledgeBase, param: Symbol, minted: &mut Vec<TermId>) -> Value {
        let name = kb.mint_unwritten_slot_param_name(param);
        let vid = kb.fresh_var(name);
        let var = kb.alloc(Term::Var(Var::Global(vid)));
        minted.push(var);
        Value::term(var)
    }
    let (sp, owner) = site_of(ty);
    let (base, written) = match extract_type(kb, ty) {
        TypeExtractor::SortRef(base) if own.is_some_and(|o| kb.canonical_sort_sym(o) == kb.canonical_sort_sym(base)) => return None,
        TypeExtractor::SortRef(base) => (base, Vec::new()),
        TypeExtractor::Parameterized { base, bindings } => (base, bindings),
        TypeExtractor::NamedTuple(fields) => {
            let mut changed = false;
            let mut out: Vec<(Symbol, Value)> = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                let opened = open_slots_at(kb, &v, false, own, minted);
                changed |= opened.is_some();
                out.push((k, opened.unwrap_or(v)));
            }
            return changed.then(|| named_tuple_value(kb, &out, sp, owner));
        }
        // A FUNCTION TYPE HAS PARAMETERS OF ITS OWN: what one of them leaves out is the
        // function type's (`f: (b: Bag) -> Int64` takes every `Bag`), and what its result
        // leaves out the function chooses. `Function[…]` is the same type (`of_a_function`, below).
        _ => return None,
    };
    if is_sort_view_functor(kb, base) || kb.effect_ctor(base).is_some() {
        return None;
    }
    let requirement_slots: Vec<String> = kb
        .named_requirement_slots(kb.canonical_sort_sym(base))
        .iter()
        .map(|s| kb.local_name_of(s.binder).to_owned())
        .collect();
    // What a written `A` or `B` of `Function[A = Bag, B = Int64]` leaves out is the function type's,
    // as in `(b: Bag) -> Int64` (kernel-language §4.4). An argument that `Function` itself leaves out
    // is an argument left out as any sort's is.
    let of_a_function = is_function_spec(kb, base);
    let mut changed = false;
    let mut out: Vec<(Symbol, Value)> = Vec::new();
    let mut rest = written;
    for param in kb.type_param_syms_of(base).to_vec() {
        let short = short_name_of(kb.local_name_of(param)).to_owned();
        let kept = requirement_slots.contains(&short) || !kb.type_param_syms_of(param).is_empty();
        match rest.iter().position(|(k, _)| short_name_of(kb.local_name_of(*k)) == short) {
            Some(i) => {
                let (k, v) = rest.remove(i);
                let anonymous = matches!(
                    v.head(kb),
                    // The variable of a parameter declared `sort T = ?` has that spelling too, and is the
                    // parameter.
                    ViewHead::Var(Var::Global(g)) if crate::kb::term::is_anonymous_var_spelling(kb.local_name_of(g.name()))
                        && kb.type_param_of_canonical_var(g).is_none()
                );
                let opened = if kept || of_a_function || sort_param_is_effect_row(kb, base, &short) {
                    None
                } else if anonymous && !top {
                    Some(mint(kb, param, minted))
                } else {
                    open_slots_at(kb, &v, false, own, minted)
                };
                changed |= opened.is_some();
                out.push((k, opened.unwrap_or(v)));
            }
            None if top || kept || kb.sort_param_defaults.contains_key(&param) => {}
            None => {
                let key = kb.intern(&short);
                let var = mint(kb, param, minted);
                out.push((key, var));
                changed = true;
            }
        }
    }
    // An argument of no declared parameter is carried, for the check that refuses it.
    out.extend(rest);
    let base_ref = kb.make_sort_ref(base);
    changed.then(|| parameterized_value(kb, base_ref, &out, sp, owner))
}

/// Does `ty` leave a slot of a sort application open — a declared slot it does not write,
/// which [`expand_sorts_deep`] mints a variable for — at any depth that expansion reaches?
/// `List`, `Pair[A = Int64]` and `Option[T = List]` do; `List[T = Int64]` does not, and
/// neither does an effect row's label, which is compared as written (§8.1). The slots are
/// matched as [`mint_unwritten_slots`] matches them.
pub(crate) fn leaves_a_slot_open(kb: &mut KnowledgeBase, ty: &Value) -> bool {
    if value_is_bare_effect_expr(kb, ty) {
        return false;
    }
    match extract_type(kb, ty) {
        TypeExtractor::SortRef(_) | TypeExtractor::Parameterized { .. } => {
            let Some((base, written)) = sort_application_parts(kb, ty) else {
                return false;
            };
            if is_sort_view_functor(kb, base) || kb.effect_ctor(base).is_some() {
                return false;
            }
            // The declaration's names, which the loader may ask before a refused one's
            // variables are published. A slot that declares a default takes it, and is not
            // open (proposal 069).
            let unwritten = kb.type_param_syms_of(base).iter().any(|q| {
                let short = kb.local_name_of(*q);
                !written.iter().any(|(k, _)| kb.local_name_of(*k) == short)
                    && !kb.sort_param_defaults.contains_key(q)
            });
            if unwritten {
                return true;
            }
            // The rows the sort declares, read without filling the requirement-chain cache:
            // the loader asks this while a load's requirement facts are still arriving.
            let rows = declared_effect_row_params(kb, base);
            for (k, v) in &written {
                // A higher-kinded slot takes a constructor unapplied (`F = List`); a row
                // slot's labels are compared as written.
                let short = short_name_of(kb.local_name_of(*k));
                let row_slot = rows.iter().any(|r| short_name_of(kb.local_name_of(*r)) == short);
                if row_slot || slot_is_higher_kinded(kb, base, *k) {
                    continue;
                }
                if leaves_a_slot_open(kb, v) {
                    return true;
                }
            }
            false
        }
        TypeExtractor::NamedTuple(fields) => fields.iter().any(|(_, v)| leaves_a_slot_open(kb, v)),
        TypeExtractor::Arrow { param, result, .. } => {
            leaves_a_slot_open(kb, &param) || leaves_a_slot_open(kb, &result)
        }
        _ => false,
    }
}

/// [`expand_sorts_deep`] reaching the LABELS of the effect rows a type holds — a row
/// slot's (`x: Strm[E = Error]`, `x: Strm[E = {Error}]`), an arrow's own (`f: (x: Int64) -> Int64
/// @ {Error}`), a row that IS the type (a row parameter's binding), and those an ALIAS's shape
/// writes: a label is a sort application, and its unwritten slot reads as every other unwritten
/// slot does, so `Error` is `Error` at ANY payload and takes `slot` there, fresh per occurrence.
/// Kept bare, the label met a member's `Error[T = String]` by binding `Error`'s one canonical
/// `T`, and a member taking a narrower row was admitted (MEASURED: the spec call handed it a
/// callback raising `Error[Bool]`, which left a pure `main` as "error: true"; behind an alias and
/// in an arrow's own row it still did after the slot's was closed). For the member rule's two
/// sides; a call's rows are related as written.
pub(super) fn expand_sorts_and_row_labels(
    kb: &mut KnowledgeBase,
    ty: &Value,
    slot: SlotVar,
) -> Value {
    expand_sorts_by_polarity(kb, ty, slot, slot)
}

/// [`expand_sorts_and_row_labels`] with the slots under an ARROW'S PARAMETER minted as
/// `under_param`: there the quantifier a bare sort stands for turns over. A type that is
/// PRODUCED leaves its unwritten slot to the producer — `-> List` is a list of SOME element type
/// — and a function it produces takes every instantiation of the slots its parameters leave
/// (`-> (xs: List) -> Int64` takes any list). So comparing a member's return against its spec's,
/// the member's slot is unknown (`Rigid`) and the spec's the member's to pick (`Flexible`), and
/// under a returned arrow's parameter the other way about.
pub(super) fn expand_sorts_by_polarity(
    kb: &mut KnowledgeBase,
    ty: &Value,
    slot: SlotVar,
    under_param: SlotVar,
) -> Value {
    let how = SlotExpansion {
        slot: Some(slot),
        under_param: Some(under_param),
        rows: true,
    };
    expand_slots(kb, ty, how).unwrap_or_else(|| ty.clone())
}

/// [`expand_sorts_by_polarity`] with the slots where the type stands LEFT UNWRITTEN and
/// only those under an arrow's parameter minted, as `under_param`: the form the subtype RELATION
/// is asked over, which reads an unwritten slot as any instantiation and binds no variable.
pub(super) fn expand_sorts_under_params(
    kb: &mut KnowledgeBase,
    ty: &Value,
    under_param: SlotVar,
) -> Value {
    let how = SlotExpansion {
        slot: None,
        under_param: Some(under_param),
        rows: true,
    };
    expand_slots(kb, ty, how).unwrap_or_else(|| ty.clone())
}

/// `ty` with the slots it leaves unwritten where it stands minted as fresh `slot` variables, those
/// of a function type's parameters left as they are. What a FIELD's type leaves out, whoever
/// builds the value chooses (`entity hold(s: Strm[T = List[T = ?]])`).
pub(super) fn expand_sorts_where_it_stands(kb: &mut KnowledgeBase, ty: &Value, slot: SlotVar) -> Value {
    let how = SlotExpansion {
        slot: Some(slot),
        under_param: None,
        rows: false,
    };
    expand_slots(kb, ty, how).unwrap_or_else(|| ty.clone())
}

/// How [`expand_slots`] reads a type's unwritten slots.
#[derive(Clone, Copy)]
struct SlotExpansion {
    /// What an unwritten slot becomes where the type stands (`None`: left unwritten) …
    slot: Option<SlotVar>,
    /// … and under an arrow's parameter.
    under_param: Option<SlotVar>,
    /// Whether the labels of the effect rows the type holds are expanded too.
    rows: bool,
}

impl SlotExpansion {
    /// The reading under an arrow's parameter, where the two turn over.
    fn under_param(self) -> Self {
        SlotExpansion {
            slot: self.under_param,
            under_param: self.slot,
            ..self
        }
    }
}

/// `ty` with the unwritten slots of every foreign sort application it holds minted as `how`
/// says — ONE walk, from the top, since what a slot becomes depends on where it stands: an
/// application's bindings, a named tuple's fields, an arrow's parameter, result and (where
/// `how.rows`) row, and the labels of a row slot's row. A spec view, a ∀, a projection and a
/// value are leaves. A rebuilt form takes the carrier its builder chooses, and an unchanged
/// subtree keeps its own: `None` when nothing changed.
fn expand_slots(kb: &mut KnowledgeBase, ty: &Value, how: SlotExpansion) -> Option<Value> {
    if value_is_bare_effect_expr(kb, ty) {
        return if how.rows {
            expand_row_labels(kb, ty, how)
        } else {
            None
        };
    }
    let (sp, owner) = site_of(ty);
    match extract_type(kb, ty) {
        TypeExtractor::SortRef(_) | TypeExtractor::Parameterized { .. } => {
            expand_application(kb, ty, how)
        }
        TypeExtractor::NamedTuple(fields) => {
            let mut changed = false;
            let mut out: Vec<(Symbol, Value)> = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                let mapped = expand_slots(kb, &v, how);
                changed |= mapped.is_some();
                out.push((k, mapped.unwrap_or(v)));
            }
            changed.then(|| named_tuple_value(kb, &out, sp, owner))
        }
        TypeExtractor::Arrow {
            param,
            result,
            effects,
            binders,
        } => {
            let p = expand_slots(kb, &param, how.under_param());
            let r = expand_slots(kb, &result, how);
            let e = if how.rows {
                expand_row_labels(kb, &effects, how)
            } else {
                None
            };
            (p.is_some() || r.is_some() || e.is_some()).then(|| {
                let (p, r, e) = (
                    p.unwrap_or(param),
                    r.unwrap_or(result),
                    e.unwrap_or(effects),
                );
                arrow_value(kb, &p, &r, &e, binders, sp, owner)
            })
        }
        TypeExtractor::EffectsRows(_) if how.rows => expand_row_labels(kb, ty, how),
        _ => None,
    }
}

/// A row's PRESENT labels expanded ([`expand_slots`]): each is a sort application.
fn expand_row_labels(kb: &mut KnowledgeBase, row: &Value, how: SlotExpansion) -> Option<Value> {
    map_row_present_labels(kb, row, &mut |kb, label| expand_slots(kb, label, how))
}

/// The row holding `label` alone, where `label` IS one — a sort application standing where a
/// row does (`E = Error[Foo]`), which is the row `{Error[Foo]}` writes; `None` for a row, a row
/// variable and a type parameter's reference, each a row already. On the label's carrier.
pub(super) fn row_holding_label(kb: &mut KnowledgeBase, label: &Value) -> Option<Value> {
    let is_label = matches!(
        type_head(kb, label),
        TypeHead::SortRef(_) | TypeHead::Parameterized { .. }
    ) && declared_type_param_vid(kb, label).is_none()
        && !value_is_bare_effect_expr(kb, label);
    is_label.then(|| row_holding(kb, label))
}

/// The row holding `atom` alone (`{atom}`), on `atom`'s carrier.
pub(super) fn row_holding(kb: &mut KnowledgeBase, atom: &Value) -> Value {
    match atom {
        Value::Term { id, .. } => {
            let present = kb.make_effect_expression_present(*id);
            Value::term(kb.make_effects_rows_type(present))
        }
        _ => {
            let (sp, owner) = site_of(atom);
            let child = value_to_type_child_at(kb, atom, sp, owner);
            let present = kb.make_present_occ(child, sp, owner);
            Value::Node(kb.make_effects_rows_occ(TypeChild::Node(present), sp, owner))
        }
    }
}

/// `node` — a sort application, bare or partial — with its written arguments expanded and each
/// unwritten declared slot a fresh `how.slot` variable ([`mint_unwritten_slots`]); `None` when
/// nothing changes: a sort declaring no parameter, every slot written and none of them changed.
/// An ALIAS reads as its shape
/// ([`sort_application_parts`]), whose written arguments — a row slot's labels among them — are
/// expanded as any other's: left as written, `x: AnyErr` with `sort AnyErr = Strm[T = Int64, E =
/// {Error}]` kept its bare label where the same type written in place did not (MEASURED: the
/// narrower member loaded behind the alias and ended a pure `main` in "error: true").
fn expand_application(kb: &mut KnowledgeBase, node: &Value, how: SlotExpansion) -> Option<Value> {
    let (sp, owner) = site_of(node);
    let (base, written) = sort_application_parts(kb, node)?;
    if is_sort_view_functor(kb, base) || kb.effect_ctor(base).is_some() {
        return None;
    }
    let mut changed = false;
    let mut out: Vec<(Symbol, Value)> = Vec::with_capacity(written.len());
    for (k, v) in written {
        let short = short_name_of(kb.local_name_of(k)).to_owned();
        let mapped = if slot_is_higher_kinded(kb, base, k) {
            // A higher-kinded slot takes a constructor unapplied (`F = Option`), which leaves no
            // argument out ([`leaves_a_slot_open`]).
            None
        } else if !sort_param_is_effect_row(kb, base, &short) {
            expand_slots(kb, &v, how)
        } else if how.rows {
            // One row, one form: `E = Error` is the row `E = {Error}` writes. Left in the two
            // spellings, a spec's and a member's one row compared as a label against a row.
            let mapped = expand_row_labels(kb, &v, how);
            row_holding_label(kb, mapped.as_ref().unwrap_or(&v)).or(mapped)
        } else {
            None
        };
        changed |= mapped.is_some();
        out.push((k, mapped.unwrap_or(v)));
    }
    let bindings = how
        .slot
        .and_then(|slot| mint_unwritten_slots(kb, base, &out, slot));
    if bindings.is_none() && !changed {
        return None;
    }
    let base_ref = kb.make_sort_ref(base);
    Some(parameterized_value(
        kb,
        base_ref,
        &bindings.unwrap_or(out),
        sp,
        owner,
    ))
}

/// `written` with each declared slot of `base` it leaves unwritten a fresh `slot` variable,
/// keyed by its SHORT name (the named-arg key convention the (parameterized, parameterized)
/// unify matches on) — `None` when every slot is written or `base` declares none. The mint both
/// expansions share ([`expand_sort_application_as`], [`expand_application`]).
fn mint_unwritten_slots(
    kb: &mut KnowledgeBase,
    base: Symbol,
    written: &[(Symbol, Value)],
    slot: SlotVar,
) -> Option<Vec<(Symbol, Value)>> {
    // The WI-424 memoized pairs — `(qualified param sym, canonical Var term)` — double as the
    // declared-param list, so a per-call path never walks the symbol table or SortAlias facts
    // for an already-seen sort.
    let declared: SmallVec<[Symbol; 4]> = sort_type_params_as_pairs(kb, base)
        .iter()
        .map(|(q, _)| *q)
        .collect();
    let mut out: Vec<(Symbol, Value)> = Vec::with_capacity(declared.len());
    let mut filled = false;
    for qsym in declared {
        let short = kb.local_name_of(qsym).to_string();
        match written.iter().find(|(k, _)| kb.local_name_of(*k) == short) {
            Some((k, v)) => out.push((*k, v.clone())),
            None => {
                let var_sym = kb.intern(&short);
                let vid = kb.fresh_var(var_sym);
                let var_t = kb.alloc(Term::Var(match slot {
                    SlotVar::Flexible => Var::Global(vid),
                    SlotVar::Rigid => Var::Rigid(vid),
                }));
                let short_sym = kb.intern(&short);
                out.push((short_sym, Value::term(var_t)));
                filled = true;
            }
        }
    }
    filled.then_some(out)
}

/// WI-20260929-0RP29 — `ty` with each TYPE PROJECTION (`s.T`, `P.Key`) a fresh variable: the
/// rest of a declaration kept to align with another around projections neither reduces here
/// (the WI-606 fallback's override against its spec: `-> Option[T = Pair[A = W, B = Sp[T = s.T,
/// E = s.E]]]` still relates `W`). A projection in an effect-row slot is kept, as every walk of
/// [`map_type_bottom_up`] keeps that slot.
pub(super) fn mask_projections(kb: &mut KnowledgeBase, ty: &Value) -> Value {
    map_type_bottom_up(kb, ty, &mut |kb, node| {
        matches!(
            type_head(kb, node),
            TypeHead::ExprCarried | TypeHead::RigidProjection
        )
        .then(|| {
            let sym = kb.intern("?masked");
            let vid = kb.fresh_var(sym);
            Value::term(kb.alloc(Term::Var(Var::Global(vid))))
        })
    })
    .unwrap_or_else(|| ty.clone())
}

/// The first contradiction `subst` recorded on one of `vids` that does not reconcile
/// ([`contradiction_reconciles`]), as `(variable, prior, attempted)`. The override's
/// ([`override_at_call`]) question.
pub(super) fn first_genuine_conflict_on(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    vids: &[VarId],
) -> Option<(VarId, Value, Value)> {
    subst
        .contradiction_details
        .iter()
        .filter(|(vid, _, _)| vids.contains(vid))
        .find(|(_, prior, attempted)| !contradiction_reconciles(kb, subst, prior, attempted))
        .cloned()
}

/// The refusal of a variable two arguments bind to types that do not reconcile — `what` names
/// the variable, `prior` the binding that held and `attempted` the one refused: the WI-606
/// fallback's decline (`concrete_override_threaded`).
pub(super) fn conflicting_bindings_error(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    prior: &Value,
    attempted: &Value,
    what: &str,
    error_name: Symbol,
    span: Option<Span>,
) -> TypeError {
    let prior_w = walk_type_deep_value(kb, subst, prior);
    let attempted_w = walk_type_deep_value(kb, subst, attempted);
    TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::OperationTypeParams {
            op_name: error_name,
        },
        expected: format!(
            "consistent bindings for {what} (first bound to {})",
            type_display_name_value(kb, &prior_w),
        ),
        actual: type_display_name_value(kb, &attempted_w),
    }
}

/// Does a contradiction `subst` recorded — `prior` held, `attempted` refused — RECONCILE under
/// the real relation? Bind-level inequality over-reports (bare `List` vs `List[T = Int64]`, a
/// wildcard, equal rows in different carriers or orders are refinement), so the pair is
/// re-tested by unification in a scratch σ. Both sides are walked through the LIVE σ first —
/// a recorded pair may hold a variable the call has since pinned (`Box[T = ?x]`, `?x` later
/// `Int64`), and re-testing it unwalked would spuriously re-unify and pass a genuine
/// conflict. Shared by every reader that must tell a conflict between two arguments from a
/// partial pin.
pub(super) fn contradiction_reconciles(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    prior: &Value,
    attempted: &Value,
) -> bool {
    let prior_w = walk_type_deep_value(kb, subst, prior);
    let attempted_w = walk_type_deep_value(kb, subst, attempted);
    let mut scratch = Substitution::new();
    unify_types(kb, &mut scratch, &prior_w, &attempted_w)
}

/// The first contradiction recorded in `subst` since `from` that does not reconcile
/// ([`contradiction_reconciles`]) — two bindings of one variable the relation cannot join —
/// as `(variable, prior, attempted)`.
pub(super) fn first_genuine_contradiction_since(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    from: usize,
) -> Option<(VarId, Value, Value)> {
    subst.contradiction_details[from..]
        .iter()
        .find(|(_, prior, attempted)| !contradiction_reconciles(kb, subst, prior, attempted))
        .cloned()
}

/// Is there a [`first_genuine_contradiction_since`]?
pub(super) fn genuine_contradiction_since(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    from: usize,
) -> bool {
    first_genuine_contradiction_since(kb, subst, from).is_some()
}

/// WI-381: resolve a defined-type / alias reference (`SortRef(S)`) to its underlying
/// SHAPE — following alias chains to a finite shape — so the typer judges members and
/// ungrounded positions on the *resolved* shape, not the opaque alias
/// (`docs/design/expansion-during-unification.md` §1, §6 OQ6). `sort IntStream =
/// Stream[T = Int]` resolves to `Stream[T = Int]` (so `T = Int` is KEPT and the
/// unwritten `E` stays open); a chain `Top = Mid`, `Mid = List[T = Int]` follows
/// through to `List[T = Int]`.
///
/// Returns `None` — the alias stays opaque — when `sym` is NOT a structured alias to a
/// GROUND shape:
///   - it has no `SortAlias` fact (a plain sort);
///   - the target is a bare logical `Var` — an opaque sort (`sort Term = ?`) or a type
///     parameter (`sort T = ?`); collapsing it would lose the sort-ref form (cf.
///     [`walk_type`]);
///   - the alias chain CYCLES (`sort A = A`, `A = B`/`B = A`) — a malformed definition;
///     refuse rather than loop (callers re-dispatch on the result, so a partial cyclic
///     result would not terminate);
///   - the resolved shape is NOT ground — a PARAMETRIC alias (`sort PairKey =
///     Pair[?X1, ?X2]`) with open `?` leaves, or one mentioning a sort parameter. Its
///     per-use fresh-leaf instantiation is WI-374's per-call scheme machinery; until
///     then it stays opaque, which is sound (a conservative compat / abstract-receiver
///     result, never a wrong ground bind).
pub(super) fn resolve_alias_shape(kb: &KnowledgeBase, sym: Symbol) -> Option<TermId> {
    let mut visited: Vec<Symbol> = vec![sym];
    let shape = resolve_alias_shape_chain(kb, sym, &mut visited)?;
    if !type_value_is_ground(kb, shape) {
        return None;
    }
    // WI-405: refuse a NON-WELL-FOUNDED alias — one whose ground shape transitively
    // references itself through a binding (`sort A = List[T = B]; sort B = List[T =
    // A]`). It has no finite expansion, so resolving it to a one-step shape and
    // re-dispatching through `types_compatible` (the WI-381 / WI-405 alias arms)
    // would recurse forever (a stack overflow on load). This generalizes
    // `resolve_alias_shape_chain`'s bare-ref cycle guard to DEEP structural cycles;
    // such an alias stays OPAQUE (a sound, terminating nominal comparison) exactly
    // as a bare-ref cycle does.
    if !alias_shape_well_founded(kb, shape, &mut vec![sym]) {
        return None;
    }
    Some(shape)
}

/// WI-405: a ground alias shape is WELL-FOUNDED iff fully expanding the aliases it
/// references — through bindings, recursively — terminates. `path` holds the alias
/// names on the current expansion path; encountering one already on the path is a
/// structural cycle (`sort A = List[T = B]; sort B = List[T = A]`), so the alias has
/// no finite shape. A non-alias sort-ref leaf, a logic var, or an atom is trivially
/// well-founded. The walk re-expands each alias reference with its own cycle
/// tracking, so it is robust to a bare-ref CHAIN that skipped intermediate names.
fn alias_shape_well_founded(kb: &KnowledgeBase, tid: TermId, path: &mut Vec<Symbol>) -> bool {
    // A bare sort-ref leaf (`Ref(S)` / nullary `Fn{S}`): expand if it names an alias.
    if let Some(s) = extract_sort_ref_sym(kb, &TermIdView(tid)) {
        return alias_sym_well_founded(kb, s, path);
    }
    // A parameterized / structural type: its base (the `Fn` functor) AND every
    // binding can name an alias, so check all of them. Collect the functor symbol
    // and child `TermId`s (cheap, `Copy`) so the immutable `kb` borrow from
    // `get_term` is released before the recursive calls re-borrow `kb`.
    let (functor, children): (Option<Symbol>, Vec<TermId>) = match kb.get_term(tid) {
        Term::Fn {
            functor,
            pos_args,
            named_args,
        } => (
            Some(*functor),
            pos_args
                .iter()
                .copied()
                .chain(named_args.iter().map(|(_, a)| *a))
                .collect(),
        ),
        _ => return true,
    };
    if let Some(f) = functor {
        if !alias_sym_well_founded(kb, f, path) {
            return false;
        }
    }
    children
        .iter()
        .all(|c| alias_shape_well_founded(kb, *c, path))
}

/// Expand a single sort symbol for [`alias_shape_well_founded`]: a non-alias name
/// bottoms out as well-founded; an alias is expanded under the path cycle guard
/// (revisiting a name already on the path = a structural cycle ⟹ not well-founded).
fn alias_sym_well_founded(kb: &KnowledgeBase, s: Symbol, path: &mut Vec<Symbol>) -> bool {
    let Some(target) = resolve_sort_alias(kb, s) else {
        return true;
    };
    if path.contains(&s) {
        return false;
    }
    path.push(s);
    let wf = alias_shape_well_founded(kb, target, path);
    path.pop();
    wf
}

/// The structural half of [`resolve_alias_shape`]: follow `SortAlias` (and bare-ref
/// chains) to a finite shape `TermId`. `None` for a non-alias, an alias whose target is
/// a logical `Var`, or a cyclic chain (`visited` guards revisits). A bare-ref target
/// to a NON-alias sort (`sort Top = List`) is itself the final shape.
fn resolve_alias_shape_chain(
    kb: &KnowledgeBase,
    sym: Symbol,
    visited: &mut Vec<Symbol>,
) -> Option<TermId> {
    let target = resolve_sort_alias(kb, sym)?;
    if matches!(kb.get_term(target), Term::Var(_)) {
        return None;
    }
    // A bare-ref target that NAMES another sort: if that sort is itself an alias, follow
    // the chain (`sort Top = Mid`); a revisit is a cycle → refuse. If it is NOT an alias
    // (`sort Top = List`), `target` (the bare ref) is the final shape. A parameterized
    // target (`List[T = Int]`) names its base sort, which is not an alias — same path
    // keeps `target`.
    if let Some(next) = extract_sort_ref_sym(kb, &TermIdView(target)) {
        if resolve_sort_alias(kb, next).is_some() {
            if visited.contains(&next) {
                return None;
            }
            visited.push(next);
            return resolve_alias_shape_chain(kb, next, visited);
        }
    }
    Some(target)
}

/// WI-20260925-SHED7 — `t` with each TYPE ALIAS in it read as the type it stands for:
/// `Radius` as `Int64` under `sort Radius = Int64`, `List[T = Name]` as `List[T = String]`.
///
/// A sort's DOMAIN is its target's — an alias declares no constructors of its own — so every
/// domain reader asks its question of this form: the derivation's field types, a typed head's
/// bound, the resolver's type evidence, a citation's route. MEASURED before it: `circle(r:
/// Radius)` declined `Shape`'s whole domain ("a type with no `SortDomain`") where `r: Int64`
/// filled it — an alias and its target disagreeing.
///
/// [`resolve_alias_shape`]'s aliases only: a BARE link to a GROUND shape. A type parameter
/// (`sort T = ?`), an opaque sort and a parametric alias stay as they are, as they do for the
/// typer; so does a cyclic or non-well-founded alias, which has no finite expansion. An
/// applied alias (`Name[…]`) is read as the sort it stands for where it is written (§5.1),
/// so only a bare leaf can be one.
pub(crate) fn dealias_type(kb: &mut KnowledgeBase, t: TermId) -> TermId {
    rewrite_term_leaves(kb, t, &|kb, leaf| {
        alias_leaf(kb, ref_or_nullary_name(kb.get_term(leaf))?)
    })
}

/// [`dealias_type`] on any carrier.
pub(super) fn dealiased(kb: &mut KnowledgeBase, ty: &Value) -> Value {
    if let Value::Term { id, .. } = ty {
        return Value::term(dealias_type(kb, *id));
    }
    map_type_bottom_up(kb, ty, &mut |kb, node| {
        alias_leaf(kb, extract_sort_ref_sym(kb, node)?).map(Value::term)
    })
    .unwrap_or_else(|| ty.clone())
}

/// The type the alias `s` stands for, its own aliases read through ([`dealias_type`]) — `None`
/// where `s` is no alias [`resolve_alias_shape`] expands. The one alias-leaf step of every alias
/// reader: [`dealias_type`], [`dealiased`] and a pattern's scrutinee ([`build_pattern_subst`]).
pub(crate) fn alias_leaf(kb: &mut KnowledgeBase, s: Symbol) -> Option<TermId> {
    // O(1) FIRST: `alias_targets` holds every alias, keyed as `resolve_sort_alias` matches
    // (the exact symbol), and nothing else — a `sort T = ?` parameter is not one — so a
    // miss is `resolve_alias_shape`'s `None`. Asked before it because the derivation runs
    // ahead of `sort_alias_index`, where that read is a scan of every `SortAlias` fact per
    // field leaf, for a pass that rarely meets an alias.
    if !kb.alias_targets.contains_key(&s) {
        return None;
    }
    let shape = resolve_alias_shape(kb, s)?;
    Some(dealias_type(kb, shape))
}

/// WI-20260924-F8PYZ — a type ALIAS read as the SORT APPLICATION it stands for, which is
/// how a spec clause reads the spec it names: `provides StoreAlias[State = WIS]` is
/// `provides Store[State = WIS]`, and `provides WisStore` over `sort WisStore = Store[State
/// = WIS]` is too. See [`alias_expansion`].
#[derive(Clone, Debug)]
pub(crate) enum AliasExpansion {
    /// The sort `base`, with the bindings the alias fixes (`WisStore` fixes `State`), each
    /// as a clause's own binding is written (`Loader::record_alias_target`), ready to
    /// splice into one.
    Sort {
        base: Symbol,
        bindings: SmallVec<[(Symbol, TermId); 2]>,
    },
    /// The alias stands for a type that is not a sort application — a tuple, an arrow, an
    /// effect row — so it names no spec.
    NotASort(TermId),
    /// The chain comes back to a name already on it (`sort A = B`, `sort B = A`), so it
    /// stands for no type at all. The chain in order, the repeated name last.
    Cycle(Vec<Symbol>),
    /// The name is an alias AND owns members of its own — a sort body beside `sort X =
    /// …`, or a `namespace X` entry at the alias's address — so it has two readings, the
    /// alias's target and itself, and nothing says which a clause means. Kernel-language
    /// §5.2 records such a duplicate as loading (rule R1 does not reach an alias); a
    /// reader that picked one reading would change what a clause about the other means.
    AlsoDeclared(Symbol),
}

/// WI-20260924-F8PYZ — what the type alias `sym` stands for, or `None` when `sym` is not a
/// type alias (a sort declared with a body, a `sort T = ?` parameter, an opaque sort).
///
/// Follows a chain of BARE links (`sort StoreAlias2 = StoreAlias`, `sort StoreAlias =
/// Store`) to the target that is not itself one, whose bindings are the ones the chain
/// fixes. An APPLIED link — `sort B = A[X = …]` with `A` an alias — needs no following
/// here: its declaration is recorded already merged (WI-20260924-SNJPR), `A`'s own
/// bindings and the link's in one application of the sort `A` stands for
/// (`Loader::sort_binding_to_value`), and the load records `A` before `B`
/// (`declare_type_aliases`).
///
/// Reads [`KnowledgeBase::alias_targets`], not the `SortAlias` scan: it is asked once per
/// spec clause while files load, and that map is complete by then.
pub(crate) fn alias_expansion(kb: &KnowledgeBase, sym: Symbol) -> Option<AliasExpansion> {
    let mut target = *kb.alias_targets.get(&sym)?;
    let mut chain = vec![sym];
    loop {
        let link = *chain.last().expect("the chain starts at `sym`");
        if owns_members(kb, link) {
            return Some(AliasExpansion::AlsoDeclared(link));
        }
        let Some((head, bindings)) = sort_application(kb, target) else {
            return Some(AliasExpansion::NotASort(target));
        };
        let next = match bindings.is_empty() {
            true => kb.alias_targets.get(&head).copied(),
            false => None,
        };
        let Some(next) = next else {
            return Some(AliasExpansion::Sort {
                base: head,
                bindings,
            });
        };
        if chain.contains(&head) {
            chain.push(head);
            return Some(AliasExpansion::Cycle(chain));
        }
        chain.push(head);
        target = next;
    }
}

/// A binding an alias fixes, recorded in the CLAUSE canon (`Loader::record_alias_target`),
/// as a TYPE position spells it: a type parameter's `Ref(param)` is the parameter's
/// variable there. Anything else is one term in both.
pub(crate) fn type_canon_binding(kb: &KnowledgeBase, value: TermId) -> TermId {
    match kb.get_term(value) {
        Term::Ref(p) if is_sort_param_symbol(kb, *p) => resolve_sort_alias(kb, *p).unwrap_or(value),
        _ => value,
    }
}

/// The sort the alias `written` stands for and the bindings it fixes, each in the TYPE
/// canon ([`type_canon_binding`]) — `(Box, [V = Int64])` for `sort CA = Box[V = Int64]`.
/// `None` for a name [`alias_expansion`] does not read as a sort application.
pub(crate) fn alias_type_application(
    kb: &KnowledgeBase,
    written: Symbol,
) -> Option<(Symbol, SmallVec<[(Symbol, TermId); 2]>)> {
    let AliasExpansion::Sort { base, bindings } = alias_expansion(kb, written)? else {
        return None;
    };
    let fixed = bindings
        .into_iter()
        .map(|(p, v)| (p, type_canon_binding(kb, v)))
        .collect();
    Some((base, fixed))
}

/// The PARAMETERS of a type alias at one use: each variable its definition writes by a name
/// — `?A` and `?B` of `sort PureFunction = Function[?A, ?B, {}]` — as it stands in `fixed`,
/// the bindings the alias fixes there, in the order it first stands there (the sort's slots
/// in the order the sort declares them). An application of
/// the alias binds them ([`alias_parameter_of`]). A sort's own parameter is none, and
/// neither is `?` nor `?_`, which no bracket can name.
pub(crate) fn alias_parameters(kb: &KnowledgeBase, fixed: &[(Symbol, TermId)]) -> SmallVec<[VarId; 2]> {
    let mut params: SmallVec<[VarId; 2]> = SmallVec::new();
    for (_, value) in fixed {
        push_alias_parameters(kb, kb.collect_vars(&TermIdView(*value)), &mut params);
    }
    params
}

/// [`alias_parameters`] of an alias that stands for a tuple, an arrow or a row, as `ty`, the
/// type it stands for at one use.
pub(crate) fn structural_alias_parameters(kb: &KnowledgeBase, ty: &Value) -> SmallVec<[VarId; 2]> {
    let mut params: SmallVec<[VarId; 2]> = SmallVec::new();
    push_alias_parameters(kb, kb.collect_vars(ty), &mut params);
    params
}

fn push_alias_parameters(kb: &KnowledgeBase, vars: Vec<VarId>, params: &mut SmallVec<[VarId; 2]>) {
    for v in vars {
        if !kb.is_canonical_type_param_var(v) && kb.local_name_of(v.name()) != "_" && !params.contains(&v) {
            params.push(v);
        }
    }
}

/// The alias parameter each argument of an application of an alias binds: a named argument
/// the parameter of its name, and each positional the next parameter no name takes; `None`
/// for an argument left to the sort the alias stands for — a name no parameter has, a
/// positional past the last parameter. `keys` are the written arguments' names, `None` for a
/// positional. A name two parameters have is `Err` with that name.
pub(crate) fn alias_parameter_of(
    kb: &KnowledgeBase,
    params: &[VarId],
    keys: &[Option<Symbol>],
) -> Result<SmallVec<[Option<VarId>; 4]>, Symbol> {
    let named = |key: Symbol| -> Result<Option<VarId>, Symbol> {
        let short = kb.local_name_of(key);
        let mut found = params.iter().filter(|v| kb.local_name_of(v.name()) == short);
        match (found.next(), found.next()) {
            (Some(_), Some(_)) => Err(key),
            (one, None) => Ok(one.copied()),
            (None, Some(_)) => unreachable!("a second match after none"),
        }
    };
    let mut bound: SmallVec<[Option<VarId>; 4]> = SmallVec::new();
    for key in keys {
        bound.push(match key {
            Some(key) => named(*key)?,
            None => None,
        });
    }
    let free: SmallVec<[VarId; 2]> = params
        .iter()
        .copied()
        .filter(|v| !bound.contains(&Some(*v)))
        .collect();
    let mut free = free.into_iter();
    for (key, slot) in keys.iter().zip(bound.iter_mut()) {
        if key.is_none() {
            *slot = free.next();
        }
    }
    Ok(bound)
}

/// The first argument of an application of an alias whose name is a parameter the argument
/// gives (`bound`, [`alias_parameter_of`]) and also a slot of `base`, the sort the alias
/// stands for, that `fixed` leaves open: the argument would bind two things.
pub(crate) fn ambiguous_alias_argument(
    kb: &KnowledgeBase,
    base: Symbol,
    fixed: &[(Symbol, TermId)],
    keys: &[Option<Symbol>],
    bound: &[Option<VarId>],
) -> Option<Symbol> {
    let open = |short: &str| {
        kb.type_params_of_sort(base).iter().any(|d| d == short)
            && !fixed.iter().any(|(p, _)| kb.local_name_of(*p) == short)
    };
    keys.iter()
        .zip(bound)
        .find(|(key, param)| param.is_some() && key.is_some_and(|k| open(kb.local_name_of(k))))
        .and_then(|(key, _)| *key)
}

/// The refusal of an argument whose name two parameters of `alias` have.
pub(crate) fn two_parameters_named_message(kb: &KnowledgeBase, alias: Symbol, key: Symbol) -> String {
    format!(
        "`{}` names two variables of the definition of `{}`, so the argument binds no one \
         parameter; rename one of them",
        kb.local_name_of(key),
        kb.qualified_name_of(alias),
    )
}

/// The written arguments' names, in the order [`alias_parameter_of`] reads them: `pos_count`
/// positionals, then `named`.
pub(crate) fn argument_keys(pos_count: usize, named: impl Iterator<Item = Symbol>) -> SmallVec<[Option<Symbol>; 4]> {
    std::iter::repeat_n(None, pos_count).chain(named.map(Some)).collect()
}

/// `fixed`, the bindings an alias fixes at one use, with each of its parameters given the
/// argument `given` holds for it: `Function[A = ?A, B = ?B, E = {}]` with `?A` and `?B`
/// given `Int64` is `Function[A = Int64, B = Int64, E = {}]`.
pub(crate) fn give_alias_parameters(
    kb: &mut KnowledgeBase,
    fixed: &[(Symbol, TermId)],
    given: &[(VarId, Value)],
) -> SmallVec<[(Symbol, Value); 2]> {
    let mut subst = crate::kb::subst::Substitution::new();
    for (var, value) in given {
        subst.bind_value(kb, *var, value.clone());
    }
    fixed
        .iter()
        .map(|&(key, value)| {
            let (value, _) =
                crate::kb::node_occurrence::subst_value_type(kb, &Value::term(value), &subst);
            (key, value)
        })
        .collect()
}

/// The receiver a member reached through the alias `alias` is called at: the sort the
/// alias stands for at the parameters it fixes, which is the receiver the same call has
/// with the type written out — `CA.wrap(…)` over `sort CA = Box[V = Int64]` is
/// `Box[V = Int64].wrap(…)`. A parameter the alias leaves open is left to the call, as a
/// written bracket leaves it.
///
/// `None` for an alias that fixes nothing (`sort CB = Box`): a bare sort says nothing of
/// its parameters, and neither does a call through it.
pub(crate) fn alias_receiver_type(kb: &mut KnowledgeBase, alias: Symbol) -> Option<TermId> {
    let (base, fixed) = alias_type_application(kb, alias)?;
    if fixed.is_empty() {
        return None;
    }
    let base = kb.make_sort_ref(base);
    Some(kb.make_parameterized_type(base, &fixed))
}

/// What a type ALIAS written as a VALUE stands for — a type value in an operation body, a
/// type held in a clause's data slot or in a query's: the type its definition names, as
/// that type is written there. So `IntOpt` over `sort IntOpt = Option[T = Int64]` is the
/// value `Option[T = Int64]` is, and a fact holding the one is found by a query holding the
/// other.
#[derive(Clone, Debug)]
pub(crate) enum ValueAlias {
    /// The sort the alias stands for and the bindings it fixes, in the canon a data slot is
    /// written in: a type parameter as `Ref(param)`, each key a parameter's declared name,
    /// each variable one of this use alone. An identical substitution is left unwritten at
    /// every level, as in a bracket written out (§5.4): `sort Some = Box[V = ?]` is the value
    /// `Box`, while `sort TQ = Two[R = ?]` under `sort Two[L, R = Int64]` keeps its `?`.
    ///
    /// `defaults` are the slots a definition that APPLIES its sort leaves out, neither
    /// written nor `?`, each holding its parameter's default as that bracket written as a
    /// value does: the alias written bare is `fixed` and these, so `TS` over `sort TS =
    /// Two[L = String]` under `sort Two[L, R = Int64]` is `Two[L = String, R = Int64]`. None
    /// for a bare link (`sort DB = Def`), which writes the sort's name, and for an
    /// application of the alias (`TS[R = Bool]`), which fills what it leaves out itself
    /// ([`value_alias`]'s `bare`).
    Sort {
        base: Symbol,
        fixed: SmallVec<[(Symbol, TermId); 2]>,
        defaults: SmallVec<[(Symbol, TermId); 2]>,
    },
    /// A tuple, an arrow or a row: the type itself, the value a bracket's entry writing it
    /// is ([`KnowledgeBase::alias_types`]).
    Structural(TermId),
}

/// [`ValueAlias`] for `sym`, or `None` for a name that is no type alias, and for one read as
/// written in a value position as in a type position: a chain that comes back to itself, a
/// name that also owns members, and one that names a type parameter of the sort declaring
/// it where `within_declaring_scope` is false — outside that sort the parameter is
/// nobody's. A tuple, an arrow or a row naming a parameter is read as written inside the
/// sort too: nothing gives such a type its parameter's value at run time.
///
/// Written without a bracket of its own, the alias takes the defaults its definition leaves
/// out (`ValueAlias::Sort`'s `defaults`); an application is read by [`value_alias_giving`].
pub(crate) fn value_alias(kb: &mut KnowledgeBase, sym: Symbol, within_declaring_scope: bool) -> Option<ValueAlias> {
    value_alias_giving(kb, sym, within_declaring_scope, true, &[]).map(|(alias, _)| alias)
}

/// [`value_alias`], `bare` or applied. An application may give some of the alias's own
/// parameters ([`alias_parameters`] of its definition): each variable of `given` stands at
/// this use for a variable of its own, returned beside the reading, which the caller replaces
/// with the argument given. Such a variable is no slot left out, and is written where the
/// definition writes it.
pub(crate) fn value_alias_giving(
    kb: &mut KnowledgeBase,
    sym: Symbol,
    within_declaring_scope: bool,
    bare: bool,
    given: &[VarId],
) -> Option<(ValueAlias, SmallVec<[(VarId, VarId); 2]>)> {
    let (base, bindings) = match alias_expansion(kb, sym)? {
        AliasExpansion::Sort { base, bindings } => (base, bindings),
        AliasExpansion::NotASort(_) => {
            let ty = kb.alias_types.get(&sym.plain())?.clone();
            let ty = crate::kb::node_occurrence::value_to_term(kb, &ty)
                .expect("an alias's type is recorded only where its term is");
            let names_a_parameter = kb
                .collect_vars(&TermIdView(ty))
                .into_iter()
                .any(|v| kb.is_canonical_type_param_var(v));
            return (!names_a_parameter).then_some((ValueAlias::Structural(ty), SmallVec::new()));
        }
        AliasExpansion::Cycle(_) | AliasExpansion::AlsoDeclared(_) => return None,
    };
    let names_a_parameter = is_sort_param_symbol(kb, base)
        || bindings.iter().any(|(_, v)| names_a_type_parameter(kb, *v));
    if names_a_parameter && !within_declaring_scope {
        return None;
    }
    // Each variable the definition writes is one of this use alone, as a written `?` is.
    let mut fresh = crate::kb::subst::Substitution::new();
    let mut at_this_use: SmallVec<[(VarId, VarId); 2]> = SmallVec::new();
    for (_, value) in &bindings {
        for v in kb.collect_vars(&TermIdView(*value)) {
            if !kb.is_canonical_type_param_var(v) && fresh.resolve_as_value(v).is_none() {
                let new = match given.contains(&v) {
                    true => {
                        let new = kb.fresh_var(v.name());
                        at_this_use.push((v, new));
                        new
                    }
                    false => {
                        let anon = kb.intern("_");
                        kb.fresh_var(anon)
                    }
                };
                let new = kb.alloc(Term::Var(Var::Global(new)));
                fresh.bind_term(kb, v, new);
            }
        }
    }
    let is_given = |v: &VarId| at_this_use.iter().any(|(_, new)| new == v);
    let bindings: SmallVec<[(Symbol, TermId); 2]> = bindings
        .into_iter()
        .map(|(key, value)| {
            let (value, _) =
                crate::kb::node_occurrence::subst_value_type(kb, &Value::term(value), &fresh);
            (key, value.expect_term())
        })
        .collect();
    // What the definition writes, its identical substitutions left out, and what a bare
    // reading adds: the defaults of the slots it leaves out, filled as a bracket's are.
    let mut kept: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
    let mut named_once = occurrences_once(kb, bindings.iter().map(|(_, v)| *v));
    named_once.retain(|v| !is_given(v));
    for (key, value) in bindings {
        if !identical_substitution(kb, base, key, value, &named_once) {
            kept.push((key, value));
        }
    }
    let mut fills: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
    if bare && crate::kb::load::alias_chain_applies(kb, sym) {
        let written: Vec<(Symbol, Value)> =
            kept.iter().map(|&(key, value)| (key, Value::term(value))).collect();
        for fill in crate::kb::load::parameter_default_fills(kb, base, &written) {
            let ty = crate::kb::node_occurrence::value_to_term(kb, &fill.value)
                .expect("a default instantiated over terms is a term");
            fills.push((fill.key, ty));
        }
    }
    let mut named_once = occurrences_once(kb, kept.iter().chain(fills.iter()).map(|(_, v)| *v));
    named_once.retain(|v| !is_given(v));
    let fixed = kept
        .into_iter()
        .map(|(key, value)| (key, written_type_value(kb, value, &named_once)))
        .collect();
    let defaults = fills
        .into_iter()
        .map(|(key, value)| (key, written_type_value(kb, value, &named_once)))
        .collect();
    Some((
        ValueAlias::Sort {
            base,
            fixed,
            defaults,
        },
        at_this_use,
    ))
}

/// Does the type `ty`, as a declaration lowered it, hold a sort's type-parameter variable —
/// an alias defined over the parameters of the sort declaring it (`sort L = List[T = A]`)? A
/// slot left open with `?` holds a variable of no parameter.
pub(crate) fn holds_type_parameter_var(kb: &KnowledgeBase, ty: &Value) -> bool {
    kb.collect_vars(ty)
        .into_iter()
        .any(|v| kb.is_canonical_type_param_var(v))
}

/// Does the clause-canon type `ty` name a type parameter anywhere — a `Ref(param)` leaf?
fn names_a_type_parameter(kb: &KnowledgeBase, ty: TermId) -> bool {
    let mut stack = vec![ty];
    while let Some(t) = stack.pop() {
        match kb.get_term(t) {
            Term::Ref(p) if is_sort_param_symbol(kb, *p) => return true,
            Term::Fn {
                pos_args,
                named_args,
                ..
            } => {
                stack.extend(pos_args.iter().copied());
                stack.extend(named_args.iter().map(|(_, v)| *v));
            }
            _ => {}
        }
    }
    false
}

/// A binding's value as a type value writes it: a sort application with its identical
/// substitutions left out ([`identical_substitution`]), at every level, its other bindings in
/// their order; anything else as it is.
fn written_type_value(kb: &mut KnowledgeBase, value: TermId, named_once: &[VarId]) -> TermId {
    match kb.get_term(value).clone() {
        Term::Fn {
            functor,
            pos_args,
            named_args,
        } if pos_args.is_empty() && kb.has_kind(functor, crate::intern::SymbolKind::Sort) => {
            let mut kept: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
            for (key, v) in named_args.iter().copied() {
                if !identical_substitution(kb, functor, key, v, named_once) {
                    kept.push((key, written_type_value(kb, v, named_once)));
                }
            }
            if kept.is_empty() {
                return kb.make_sort_ref(functor);
            }
            kb.alloc(Term::Fn {
                functor,
                pos_args: SmallVec::new(),
                named_args: kept,
            })
        }
        _ => value,
    }
}

/// Does the binding `key = value` of an application of `head` leave its parameter as it is
/// — a variable nothing else in the type names, at a slot that declares no default? Such a
/// binding is the slot left out, and is not written (§5.4); at a defaulted slot leaving it
/// out takes the default, so the variable is written there.
fn identical_substitution(
    kb: &KnowledgeBase,
    head: Symbol,
    key: Symbol,
    value: TermId,
    named_once: &[VarId],
) -> bool {
    matches!(kb.get_term(value), Term::Var(Var::Global(v)) if named_once.contains(v))
        && !slot_declares_default(kb, head, key)
}

/// Does the parameter `key` of `head`'s sort declare a default (proposal 069 §1.4)?
pub(crate) fn slot_declares_default(kb: &KnowledgeBase, head: Symbol, key: Symbol) -> bool {
    kb.type_arg_owner(head)
        .and_then(|sort| kb.type_param_sym_of(sort, short_name_of(kb.local_name_of(key))))
        .is_some_and(|param| kb.sort_param_defaults.contains_key(&param))
}

/// The global variables that occur exactly once across `types`.
fn occurrences_once(kb: &KnowledgeBase, types: impl Iterator<Item = TermId>) -> Vec<VarId> {
    let mut seen: Vec<(VarId, usize)> = Vec::new();
    let mut stack: Vec<TermId> = types.collect();
    while let Some(t) = stack.pop() {
        match kb.get_term(t) {
            Term::Var(Var::Global(v)) => match seen.iter_mut().find(|(s, _)| s == v) {
                Some((_, n)) => *n += 1,
                None => seen.push((*v, 1)),
            },
            Term::Fn {
                pos_args,
                named_args,
                ..
            } => {
                stack.extend(pos_args.iter().copied());
                stack.extend(named_args.iter().map(|(_, v)| *v));
            }
            _ => {}
        }
    }
    seen.into_iter().filter(|(_, n)| *n == 1).map(|(v, _)| v).collect()
}

/// Does `sym` own a declaration's members — anything pass 1 defined inside it? A sort
/// body's parameters and operations, or a `namespace` entry's items, live in the owner's
/// scope; a `sort X = T` alias opens no scope, so a pure alias owns nothing. Pass 1
/// defines every name of every file before the declaration pass records an alias, so the
/// answer does not depend on which file or line came first.
pub(crate) fn owns_members(kb: &KnowledgeBase, sym: Symbol) -> bool {
    kb.symbols
        .scope(kb.symbols.scope_id(sym))
        .is_some_and(|scope| !scope.locals.is_empty())
}

/// An alias's recorded reading as a sort application — `(sort, named bindings)` — or
/// `None` for a type that is not one, by the typer's own classification (`type_head`,
/// which also keeps the tuple, arrow and effect-row meta-constructors out): a bare sort
/// reference, or a sort applied by name — the plain term a clause binding lowers to, a
/// value-in-type one included since WI-20260924-F3FYJ. Nothing else is recorded: the
/// `SortView` wrapper an over-applied binding used to lower to, which this decoded, went
/// with WI-20260929-AAQT5 (an argument no parameter took is refused where it is written
/// and not built).
fn sort_application(
    kb: &KnowledgeBase,
    tid: TermId,
) -> Option<(Symbol, SmallVec<[(Symbol, TermId); 2]>)> {
    if let Some(sort) = extract_sort_ref_sym(kb, &TermIdView(tid)) {
        return Some((sort, SmallVec::new()));
    }
    let (base, positional, named) = parameterized_parts(kb, &TermIdView(tid))?;
    // A term's children are terms: the reading is recorded as it was stored.
    let named = named
        .into_iter()
        .map(|(key, child)| (key, child.expect_term()))
        .collect();
    positional.is_empty().then_some((base, named))
}
