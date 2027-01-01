//! Relations as values: typing a relation reference, its projection, rename and column
//! access, from the columns of its clauses.

use super::*;

/// WI-714 (proposal 052) C3 — synthesize the `Relation[T]` type a BARE rule
/// reference denotes. `T` is the named tuple of the relation's free head parameters
/// in declaration order (**`Unit`** for zero — a boolean/membership relation), each
/// column typed at the **lub** of that
/// head parameter across the relation's clauses (WI-287 `join_types`; a disjoint
/// pair with no lub is a column of some type, an unknown of the citation's own and never
/// a silent widen to `Term` — [`some_type_columns_at_citation`]). `sym` is a
/// rule label or head functor (the caller gates on `SymbolKind::Goal | Rule`).
///
/// The access-effect row `E ⊇ {Error}` is threaded through the `provides` edge; it
/// is not pinned on the sort here (Typing §3) — a follow-up increment.
pub(super) fn relation_reference_type(
    kb: &mut KnowledgeBase,
    sym: Symbol,
    span: Option<Span>,
    occ: &Rc<NodeOccurrence>,
    site: Option<CitationSite<'_>>,
) -> Result<Value, TypeError> {
    let (mut columns, params) = relation_columns_and_params(kb, sym, span, site.is_some())?;
    let Some(site) = site else {
        return relation_type_from_columns(kb, sym, columns, occ.span, span);
    };
    let opened = open_citation_params(kb, sym, &mut columns);
    let mut subst = Substitution::new();
    if let Some((owner, params)) = &opened {
        seed_citation_params(kb, &mut subst, occ, sym, span, *owner, params, site.env)?;
    }
    let unopened = unopened_citation_params(kb, occ, sym, opened.as_ref(), site.env);
    let column_types: Vec<(Symbol, Value)> =
        columns.iter().map(|c| (c.name, c.ty.clone())).collect();
    let ty = relation_type_from_columns(kb, sym, columns, occ.span, span)?;
    let opened_params = opened.as_ref().map(|(_, params)| params.clone()).unwrap_or_default();
    let (ty, expected_read) = settle_citation_type(
        kb,
        site.env,
        &mut subst,
        sym,
        span,
        opened,
        site.expected,
        ty,
    )?;
    // A bare reference takes no bracket: the loader refuses one on a relation's name, and
    // leaves the name — a citation whose type the refused bracket would have fixed, and whose
    // open types and routes would be refused for being open, the same refusal said again.
    let refused_bracket = kb.refused_bracket_sites.contains(&occ.span);
    if !refused_bracket && expected_read != ExpectedRead::Refused {
        refuse_unfixed_citation(kb, sym, span, &column_types, &[], &[], &params, &subst)?;
    }
    let ty = close_unfixed_clause_vars(kb, &column_types, &[], &subst, ty);
    // S2 — the bare citation's implicit arguments: no column is bound, so each read is
    // routed over the columns' own types at this citation — see [`PendingCitationRoutes`].
    // Not routed where the bracket was refused (above).
    if refused_bracket {
        return Ok(ty);
    }
    citation_routes(
        kb,
        site.env,
        occ,
        sym,
        column_types,
        Vec::new(),
        subst,
        opened_params,
        unopened,
        params,
        Vec::new(),
        expected_read == ExpectedRead::Refused,
    );
    Ok(ty)
}

/// WI-20260911-5G28A S1 — WHERE a citation is typed, for the step that reads its sort's
/// parameters: the environment (which sort's member the citation is written in) and the
/// type its consumer passed down, if any. Built only for a citation in FUNCTIONAL code —
/// an operation or `const` body. A rule body unifies types at run time (WI-622's rule for
/// an operation's parameter, which the rule-body walk skips for the same reason), so its
/// citations keep the relation's own variables and pass `None`.
pub(super) struct CitationSite<'a> {
    pub(super) env: &'a TypingEnv,
    pub(super) expected: Option<&'a Value>,
}

/// WI-20260911-5G28A S1 — one type parameter of the cited relation's ENCLOSING SORT, as
/// one citation sees it: a variable of its own, fresh per citation.
#[derive(Clone)]
pub(super) struct CitationParam {
    /// The declared parameter, qualified.
    param: Symbol,
    /// The sort's canonical variable for it — the one the relation's clauses mention.
    canonical: VarId,
    /// This citation's variable, which replaced `canonical` in every column type.
    var: VarId,
}

/// WI-20260911-5G28A S1 — OPEN the enclosing sort's parameters for ONE citation: every
/// parameter a column type mentions gets a fresh variable, substituted for the sort's
/// canonical one in every column. `None` when the relation is not declared in a sort with
/// parameters, or when no column mentions one.
///
/// WHY: a relation declared in `sort Wrap[T]` types a column `?x: Wrap[T = T]` at the
/// SORT's canonical `T` — one variable shared by every clause and every citation. It is
/// neither a wildcard nor something a citation may bind, so a citation that said which
/// instance it meant was refused against it: `Wrap[T = Colour].dom.head.x` returned as
/// `Wrap[T = Colour]` reported `got Wrap[T = ?T]`, and `Wrap.dom(wrap(red()))` "argument
/// binding column `x` has an incompatible type" (060-implementation §7.3, defect (2)). An
/// operation call has the same parameters and never had the problem, because it
/// instantiates them per call; this is that instantiation, for a citation.
///
/// ONE VARIABLE PER PARAMETER FOR THE WHOLE CITATION, across the relation's clauses — the
/// columns arrive here already lubbed across them, so a clause cannot pin its own copy.
fn open_citation_params(
    kb: &mut KnowledgeBase,
    sym: Symbol,
    columns: &mut [ClauseColumn],
) -> Option<(Symbol, Vec<CitationParam>)> {
    let owner = impl_parent_sort_of_op(kb, sym)?;
    let pairs = sort_type_params_as_pairs(kb, owner);
    let mut renaming = Substitution::new();
    let mut params: Vec<CitationParam> = Vec::new();
    for (param, var_term) in pairs.iter() {
        // WI-954: a published parameter's variable IS a `Var::Global` term — the loader
        // allocates it from a `VarId`, so there is no other shape to skip.
        let Term::Var(Var::Global(canonical)) = kb.get_term(*var_term) else {
            unreachable!("a published type parameter's canonical variable is a Var::Global term");
        };
        let canonical = *canonical;
        if !columns.iter().any(|c| occurs_in_view(kb, canonical, &c.ty)) {
            continue;
        }
        let var = kb.fresh_var(*param);
        let var_term = kb.alloc(Term::Var(Var::Global(var)));
        renaming.bind_term(kb, canonical, var_term);
        params.push(CitationParam {
            param: *param,
            canonical,
            var,
        });
    }
    if params.is_empty() {
        return None;
    }
    for c in columns.iter_mut() {
        c.ty = walk_type_deep_value(kb, &renaming, &c.ty);
    }
    Some((owner, params))
}

/// A parameter of the cited sort with what the citation writes for it: one no column mentions,
/// which [`open_citation_params`] opens no variable for ([`unopened_citation_params`]), or one a
/// column mentions, at what the citation's σ binds its variable to ([`cited_param_values`]).
#[derive(Clone)]
pub(crate) struct CitedParam {
    /// The declared parameter, qualified.
    param: Symbol,
    /// The sort's canonical variable for it — the one the sort's `requires` mention.
    canonical: VarId,
    /// The bracket's value for it, or — in a member of the sort — the enclosing instance's, or
    /// its declared default; `None` where the citation fixes nothing for it.
    written: Option<Value>,
}

/// The parameters of the cited sort no column mentions, each with what the citation writes for
/// it, in the order an operation call takes them ([`seed_citation_params`]): the bracket, then
/// the enclosing instance, then the parameter's declared default. Read by the requirement reads
/// of the relation's clauses ([`sort_requirement_route`]): in `sort GSat[C, E] requires Pc2[C =
/// C, Element = E]`, the citation `GSat[C = Bag, E = Bit].model(…)` reads `Pc2[C = Bag, Element
/// = Bit]`, and `GSat[C = Bag].model(…)` fixes no `E` the read needs.
pub(super) fn unopened_citation_params(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    sym: Symbol,
    opened: Option<&(Symbol, Vec<CitationParam>)>,
    env: &TypingEnv,
) -> Vec<CitedParam> {
    let Some(owner) = impl_parent_sort_of_op(kb, sym) else {
        return Vec::new();
    };
    // A bracket on another sort binds nothing here; where a column opens a parameter, the
    // seeding refuses it.
    let written = call_recv_type_of(occ)
        .cloned()
        .and_then(|rt| sort_application_parts(kb, &rt))
        .filter(|(base, _)| same_sort_canonical(kb, *base, owner))
        .map(|(_, written)| written)
        .unwrap_or_default();
    let bracket = receiver_bracket_entries(kb, env, owner, &written);
    let defaults = crate::kb::load::parameter_default_fills(kb, owner, &written);
    let same_sort = env
        .enclosing_sort()
        .is_some_and(|enclosing| same_sort_canonical(kb, enclosing, owner));
    let opened = opened.map_or(&[][..], |(_, params)| params.as_slice());
    sort_type_params_as_pairs(kb, owner)
        .iter()
        .filter(|(param, _)| !opened.iter().any(|p| p.param == *param))
        .map(|(param, var_term)| {
            let Term::Var(Var::Global(canonical)) = kb.get_term(*var_term) else {
                unreachable!("a published type parameter's canonical variable is a Var::Global term");
            };
            let canonical = *canonical;
            let written = bracket
                .iter()
                .find(|entry| entry.param == *param)
                .map(|entry| entry.value.clone())
                .or_else(|| {
                    same_sort.then_some(())?;
                    env.enclosing_instance_param_rigids()
                        .iter()
                        .find(|(param_var, _)| *param_var == canonical)
                        .map(|(_, rigid)| Value::term(*rigid))
                })
                .or_else(|| {
                    defaults
                        .iter()
                        .find(|fill| fill.default_of == Some(*param))
                        .map(|fill| fill.value.clone())
                });
            CitedParam {
                param: *param,
                canonical,
                written,
            }
        })
        .collect()
}

/// WI-20260911-5G28A S1 — what a citation says about its sort's parameters BEFORE its
/// arguments are read, in the order an operation call takes the same sources (Path 1 in
/// `check_apply_iter`): the RECEIVER BRACKET first — the written instance beats an
/// implicit one — then, for a citation written in a member of the relation's own sort,
/// the ENCLOSING INSTANCE (WI-424's sibling rule: inside `sort Wrap[T]`, `dom` means this
/// instance's `dom`). Applied arguments and the expected type reach the variables later,
/// through the same σ.
///
/// The bracket is read by [`receiver_bracket_entries`], the reader an operation call's
/// receiver uses, so `Wrap[T = Colour].dom` and `Wrap[T = Colour].op()` cannot read one
/// bracket two ways. It binds only a parameter the columns mention: a bracket that fills
/// nothing is not refused here (060-implementation §7.3, D4).
///
/// A BRACKET VALUE IS READ IN THE BODY'S OWN TERMS, by that shared reader
/// ([`written_type_at_body_rigids`]): `Wrap[T = X].dom` written in `operation g[X]` means
/// THIS body's `X`, a rigid that unifies with itself alone. MEASURED: bound to `X`'s
/// variable instead, the citation loaded both as the declared `Wrap[T = X]` and as
/// `Wrap[T = Colour]` or `Wrap[T = Y]` — the variable unified with whatever the return
/// check offered it.
#[allow(clippy::too_many_arguments)]
fn seed_citation_params(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    occ: &Rc<NodeOccurrence>,
    sym: Symbol,
    span: Option<Span>,
    owner: Symbol,
    params: &[CitationParam],
    env: &TypingEnv,
) -> Result<(), TypeError> {
    if let Some(rt) = call_recv_type_of(occ).cloned() {
        // A BRACKET ON ANOTHER SORT BINDS NOTHING HERE, and saying nothing about it would
        // be a silent drop of written text: the author named an instance, and a pin from an
        // argument or the expected type could then load the citation at some OTHER one.
        // Unreached by the corpus — `Sort[…].rel` resolves `rel` in `Sort`'s own scope, and
        // `sort_application_parts` reads an alias as its underlying sort — so this is the
        // loud form of an invariant, not a diagnostic anyone is expected to meet.
        let base = sort_application_parts(kb, &rt)
            .filter(|(base, _)| same_sort_canonical(kb, *base, owner));
        let Some((_, written)) = base else {
            return Err(TypeError::Other {
                site: TypeError::here(),
                span,
                context: TypeErrorContext::rule(sym, RuleField::Whole),
                expected: format!(
                    "a receiver bracket on `{}`, the sort that declares `{}`",
                    kb.qualified_name_of(owner),
                    kb.qualified_name_of(sym),
                ),
                actual: format!("`{}`, which binds none of its parameters", type_display_name_value(kb, &rt)),
            });
        };
        for entry in receiver_bracket_entries(kb, env, owner, &written) {
            if let Some(p) = params.iter().find(|p| p.param == entry.param) {
                // A FRESH variable, minted for this citation alone: nothing has bound it and
                // the value cannot mention it, so the bind cannot fail — and if it ever did,
                // the author would be told a parameter they WROTE is undetermined.
                let bound = bind_resolved(kb, subst, p.var, entry.value);
                assert!(bound, "binding a citation's fresh parameter variable");
            }
        }
    }
    let same_sort = env
        .enclosing_sort()
        .is_some_and(|enclosing| same_sort_canonical(kb, enclosing, owner));
    if same_sort {
        for p in params {
            if subst.resolve_as_value(p.var).is_some() {
                continue;
            }
            if let Some((_, instance_rigid)) = env
                .enclosing_instance_param_rigids()
                .iter()
                .find(|(canonical, _)| *canonical == p.canonical)
            {
                subst.bind_term(kb, p.var, *instance_rigid);
            }
        }
    }
    Ok(())
}

/// The type a citation gives a column its argument binds: the argument's type MET with the
/// column's, under `subst`, with the substitution the meet leaves; `None` where the two do not
/// unify. Read off the column, its variables bound to what the argument fixes, because what
/// the argument leaves open the column may fix — a slot only the citation's bracket writes:
/// in `Ranked[T = Int64, O = Descending].ordered(ranked(a: 5, b: 3))` the argument is
/// `Ranked[T = Int64, O = ?]`, whose `?` is an open slot that binds nothing, and a read the
/// clause makes `O`'s took `Int64`'s own order while the argument's side was read.
fn met_with_column(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    column: &Value,
    arg: &Value,
) -> Option<(Substitution, Value)> {
    let column = walk_type_deep_value(kb, subst, column);
    let mut trial = subst.clone();
    if !unify_types(kb, &mut trial, &column, arg) {
        return None;
    }
    let met = walk_type_deep_value(kb, &trial, &column);
    Some((trial, met))
}

/// WI-20260911-5G28A S1 — the last source, then the verdict. The type the consumer passed
/// down pins what the bracket, the arguments and the enclosing instance left open —
/// `operation g() -> Relation[T = (x: List[T = Letter]), …] = lists`, over `rule lists[A](?x:
/// List[T = A]) :- true` — adopted only
/// if the whole type unifies, so a mismatch is left for the ordinary expected-type check to
/// report rather than half-applied here. Then any parameter still free is REFUSED: the
/// relation value would carry a variable its consumer cannot recover, which is WI-270's
/// rule for an operation's parameter (`first_unconstrained_type_param`), applied at the
/// citation — LOCALLY, as WI-270 applies it: a consumer further up the chain that passes no
/// expected type down (`Wrap.dom.head.x` against the return) does not count, exactly as it
/// does not for `Option.none().isEmpty()`.
///
/// The expected type is read in the body's own terms, as the bracket is
/// ([`seed_citation_params`]): a parameter it names pins the citation to that parameter's
/// rigid, which nothing else can then unify with.
///
/// Answers the citation's type and what its expected type did there ([`ExpectedRead`]).
#[allow(clippy::too_many_arguments)]
fn settle_citation_type(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &mut Substitution,
    sym: Symbol,
    span: Option<Span>,
    opened: Option<(Symbol, Vec<CitationParam>)>,
    expected: Option<&Value>,
    ty: Value,
) -> Result<(Value, ExpectedRead), TypeError> {
    // 060.1 §9 item 2 (WI-20261127-DAPCN S2) — the expected type pins the cited clauses' own
    // variables as it pins the sort's parameters: `operation r() -> Relation[T = (x: Wrap[T =
    // Colour]), …] = tag` over `rule tag(?x) :- holder(h: ?x)` is `tag` at `Colour`, as a call
    // `mk()` of `mk[T]() -> List[T = T]` returned as a `List[T = Colour]` is. Read only for a
    // relation of a sort with parameters, it fixed none of them, and the citation was refused
    // for the return it left open.
    let mut read = ExpectedRead::Absent;
    if let Some(expected) = expected {
        let expected = written_type_at_body_rigids(kb, env, expected);
        let mut trial = subst.clone();
        read = if unify_types(kb, &mut trial, &ty, &expected) {
            *subst = trial;
            ExpectedRead::Adopted
        } else {
            let mut trial = subst.clone();
            if adopted_by_conformance(kb, &mut trial, &ty, &expected) {
                *subst = trial;
                ExpectedRead::Adopted
            } else {
                ExpectedRead::Refused
            }
        };
    }
    let Some((owner, params)) = opened else {
        return Ok((walk_type_deep_value(kb, subst, &ty), read));
    };
    for p in &params {
        let var_term = kb.alloc(Term::Var(Var::Global(p.var)));
        if resolved_var(kb, &walk_view(kb, subst, &TermIdView(var_term))).is_some() {
            return Err(TypeError::UnconstrainedCitationParam {
                span,
                relation: sym,
                sort: owner,
                type_param: p.param,
            });
        }
    }
    Ok((walk_type_deep_value(kb, subst, &ty), read))
}

/// The citation's type `ty` adopting `expected` where the two do not unify but `ty` conforms to
/// it: an effect row by row subtyping — a relation that raises `{Error}` is one where `{Error,
/// Error[Boom]}` is allowed, as an operation's call fixes its type parameters through a wider
/// expected row (060.1 §8.20) — and every other argument unified, binding what it fixes.
/// MEASURED before this: `let r: Relation[T = (x: Wrap[T = Int64]), E = {Error, Error[Boom]}] =
/// tag` was refused as `Wrap[T = ?t]`, where `E = {Error}` loaded.
fn adopted_by_conformance(kb: &mut KnowledgeBase, trial: &mut Substitution, ty: &Value, expected: &Value) -> bool {
    let (
        TypeExtractor::Parameterized { base: got_base, bindings: got },
        TypeExtractor::Parameterized { base: want_base, bindings: want },
    ) = (extract_type(kb, ty), extract_type(kb, expected))
    else {
        return false;
    };
    if !same_sort_canonical(kb, got_base, want_base) || got.len() != want.len() {
        return false;
    }
    for (key, g) in &got {
        let Some((_, w)) = want.iter().find(|(k, _)| kb.local_name_of(*k) == kb.local_name_of(*key)) else {
            return false;
        };
        let rows = matches!(type_head(kb, g), TypeHead::EffectsRows) && matches!(type_head(kb, w), TypeHead::EffectsRows);
        let fits = if rows {
            subtype_effect_rows(kb, trial, g, w)
        } else {
            unify_types(kb, trial, g, w)
        };
        if !fits {
            return false;
        }
    }
    true
}

/// What a citation's expected type did ([`settle_citation_type`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum ExpectedRead {
    /// No type was passed down.
    Absent,
    /// It unified with the citation's type, and fixed what it writes.
    Adopted,
    /// It did not unify: a mismatch, which the ordinary expected-type check reports. The
    /// citation's open types are not refused beside it (060.1 §9 item 2): which slot the
    /// expected type would have fixed is not known, and "nothing fixes its `T` — not the type
    /// it is expected at" named a slot the expected type writes, sending the author to repair
    /// the wrong thing (`-> Relation[T = (x: Wrap[T = Colour], n: String), …] = tagP` over an
    /// `Int64` `n`).
    Refused,
}

/// The refusal of a dotted name with a segment `internal` to a scope the text is not
/// written in, asked before any reading of the name: the relation and operation readings
/// look a name up whole, by its qualified name, which does not ask.
pub(super) fn dotted_name_hidden(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
) -> Option<TypeError> {
    let chain = dot_chain_segments(kb, occ)?;
    let from_scope = written_scope(kb, env, occ);
    match walk_dotted_name(kb, &chain, from_scope) {
        walked @ Walked::Hidden { .. } => name_refusal(kb, &chain, from_scope, &walked),
        Walked::NoRoot(_) | Walked::Resolved { .. } => None,
    }
}

/// What a dotted name no reading above took is ([`dotted_name_without_value`]).
pub(super) enum DottedNameReading {
    /// Refused, once for the whole name.
    Refused(TypeError),
    /// A prefix that names a value, and the members read off it, each a dot on what the
    /// one before it gives (`zz.S.mk.x` is `(zz.S.mk).x`), as the operation body's walk
    /// reads a name with a value prefix.
    MembersOf {
        receiver: Rc<NodeOccurrence>,
        members: Vec<Symbol>,
    },
}

/// A dotted name, written where a value is, that no reading above gave a value: refused
/// once, saying what the name is, or read as the dot on the value a prefix of it names.
/// `None` when `occ` is not such a name, or when the whole name resolved to something that
/// is not a namespace, or a prefix's member is read through what it is bound to (a type
/// member, a type parameter's).
///
/// The refusal is [`name_refusal`]'s, named through the segment where resolution fails, as
/// a data slot's check reports it too ([`data_dotted_name_error`]): read both ways, one name
/// is one diagnostic. A whole name that is a namespace has no value; a prefix with a value reading
/// — a const, a constructor, an operation, a relation — is the receiver of the rest. The
/// node must be the loader's desugaring of a dot at every level
/// ([`NodeOccurrence::is_dot_chain`]): a written `anthill.reflect.field_access(ns, x)` is a
/// call, and its `x` an argument.
pub(super) fn dotted_name_without_value(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
) -> Option<DottedNameReading> {
    let chain = dotted_name_of_no_binding(kb, env, occ)?;
    let from_scope = written_scope(kb, env, occ);
    let walked = walk_dotted_name(kb, &chain, from_scope);
    if let Some(refusal) = name_refusal(kb, &chain, from_scope, &walked) {
        return Some(DottedNameReading::Refused(refusal));
    }
    let Walked::Resolved { prefix, stop } = walked else {
        unreachable!("a hidden segment and a first segment no name answers are refused")
    };
    if stop == chain.members.len() {
        return namespace_only(kb, prefix).then_some(DottedNameReading::Refused(
            TypeError::NamespaceHasNoValue {
                span: Some(occ.span.span),
                namespace: prefix,
            },
        ));
    }
    if declares_its_members(kb, prefix) || is_type_parameter(kb, prefix) {
        return None;
    }
    Some(DottedNameReading::MembersOf {
        receiver: Rc::clone(&chain.nodes[stop]),
        members: chain.member_syms[stop..].to_vec(),
    })
}

/// A dotted name in a rule body's data slot — an argument of a goal or of a term, an
/// operand of `<=>` — judged as a clause head judges one ([`name_refusal`]): a segment
/// `internal` to a scope the text is not written in is refused as that access, and a name a
/// namespace or a sort declares nowhere names nothing, in the one text every node of the
/// chain gives it, so one report is kept. A namespace and a
/// value's field (`zz.S.mk.x`) are data a term may hold, as in a head.
pub(super) fn data_dotted_name_error(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
) -> Option<TypeError> {
    let chain = dotted_name_of_no_binding(kb, env, occ)?;
    let from_scope = written_scope(kb, env, occ);
    let walked = walk_dotted_name(kb, &chain, from_scope);
    name_refusal(kb, &chain, from_scope, &walked)
}

/// [`dot_chain_segments`], unless the first segment is a local binding — the chain is then
/// a dot on that value, as the loader's walks read it, and no name.
fn dotted_name_of_no_binding<'k>(
    kb: &'k KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
) -> Option<DotChain<'k>> {
    let chain = dot_chain_segments(kb, occ)?;
    match chain.root {
        Err(word) if env.lookup_var(word).is_some() => None,
        _ => Some(chain),
    }
}

/// Where resolution of a dotted name fails, and how it is refused: a segment `internal` to
/// `from_scope` as that access, a first segment no name answers, and a member a namespace
/// or a sort declares nowhere as naming nothing. Named through the failing segment, so
/// every node of the chain and both readings of it — as a value and as data — refuse it in
/// one text and one report is kept, as a clause head's is: `zz.inner.nosuch.y` as
/// `zz.inner.nosuch`.
/// `None` where nothing fails, and where a prefix the walk stopped at has a value, a type
/// member or a type parameter's reading.
fn name_refusal(
    kb: &KnowledgeBase,
    chain: &DotChain<'_>,
    from_scope: ScopeId,
    walked: &Walked,
) -> Option<TypeError> {
    let span = Some(chain.nodes[chain.nodes.len() - 1].span.span);
    // The name written up to and including `members[upto]`, its first segment qualified.
    let path = |upto: usize| {
        let head = match chain.root {
            Ok(sym) => kb.qualified_name_of(sym),
            Err(word) => kb.local_name_of(word),
        };
        std::iter::once(head)
            .chain(chain.members[..=upto].iter().copied())
            .collect::<Vec<_>>()
            .join(".")
    };
    match *walked {
        Walked::Hidden { hidden } => Some(TypeError::ForbiddenInternalPath {
            span,
            hidden,
            from_scope,
        }),
        Walked::NoRoot(word) => Some(TypeError::DottedNameNamesNothing {
            span,
            path: path(0),
            prefix: None,
            missing: short_name_of(kb.local_name_of(word)).to_string(),
            from_scope,
        }),
        Walked::Resolved { prefix, stop } => {
            let missing = *chain.members.get(stop)?;
            let kind = if namespace_only(kb, prefix) {
                "namespace"
            } else if declares_its_members(kb, prefix)
                && declared_type_member(kb, prefix, missing).is_none()
            {
                "sort"
            } else {
                return None;
            };
            Some(TypeError::DottedNameNamesNothing {
                span,
                path: path(stop),
                prefix: Some((prefix, kind)),
                missing: missing.to_string(),
                from_scope,
            })
        }
    }
}

/// A sort whose members are the names it declares, asked of a prefix that lacks one: not a
/// constructor, whose name is its instance, and not a type parameter — a requirement's
/// name among them (`R.zero` under `requires R: Ring[F]`) — whose members are read through
/// what it is bound to. Asked by the loader of a contract clause's dotted name too
/// (WI-20261126-EZQGX, `Loader::refuse_contract_clause_path_naming_nothing`), so the two
/// positions agree on which prefix declares its members.
pub(crate) fn declares_its_members(kb: &KnowledgeBase, prefix: Symbol) -> bool {
    kb.has_kind(prefix, crate::intern::SymbolKind::Sort)
        && !kb.is_entity_constructor(prefix)
        && !is_type_parameter(kb, prefix)
}

/// Is `sym` a type parameter of the scope that declares it?
fn is_type_parameter(kb: &KnowledgeBase, sym: Symbol) -> bool {
    kb.symbols
        .declaring_scope(sym)
        .is_some_and(|scope| kb.symbols.is_type_param(scope, kb.local_name_of(sym)))
}

/// A namespace and nothing else: no sort or constructor of its name gives it a reading.
/// Asked by the loader too, as [`declares_its_members`] is.
pub(crate) fn namespace_only(kb: &KnowledgeBase, s: Symbol) -> bool {
    let kinds = kb.kinds(s);
    let ns = crate::intern::SymbolKind::Namespace;
    kinds.contains(ns) && kinds.without(ns).is_empty()
}

/// What [`walk_dotted_name`] found.
enum Walked {
    /// A segment, `hidden`, `internal` to a scope the text is not written in; its
    /// qualified name is the path through it.
    Hidden { hidden: Symbol },
    /// The first segment, which no name answers.
    NoRoot(Symbol),
    /// The first segment and `members[..stop]` name `prefix`, and `members[stop]` is no
    /// qualified name under it; `stop` is the number of members when the whole name did.
    Resolved { prefix: Symbol, stop: usize },
}

/// Walk a dotted name from its first segment, each prefix resolved as a qualified name — or,
/// under a sort, through an alias or a sort it provides — other than a value place's, so a
/// segment hidden from `from_scope` is found where the loader's visible walk stopped at it.
fn walk_dotted_name(kb: &KnowledgeBase, chain: &DotChain<'_>, from_scope: ScopeId) -> Walked {
    let mut cur = match chain.root {
        Ok(sym) => sym,
        Err(word) => return Walked::NoRoot(word),
    };
    for (stop, member) in chain.members.iter().enumerate() {
        // A value place — a constructor's field, an operation's parameter — has a qualified
        // name and is no member a path reaches: a field is read off a value, and the
        // loader's ladder passes over both alike.
        let next = kb
            .try_resolve_symbol(&format!("{}.{member}", kb.qualified_name_of(cur)))
            .or_else(|| {
                // A sort's member reached through an alias or a sort it provides.
                kb.has_kind(cur, crate::intern::SymbolKind::Sort)
                    .then(|| crate::kb::load::member_past_qualified_names(kb, cur, member))
                    .flatten()
            })
            .filter(|s| !kb.kinds(*s).is_value_place());
        match next {
            Some(next) => {
                if !kb.symbols.internal_visible_from(next, from_scope) {
                    return Walked::Hidden { hidden: next };
                }
                cur = next;
            }
            None => return Walked::Resolved { prefix: cur, stop },
        }
    }
    Walked::Resolved {
        prefix: cur,
        stop: chain.members.len(),
    }
}

/// A dotted name the loader desugared to a `field_access` chain ([`dot_chain_segments`]).
struct DotChain<'k> {
    /// The first segment: its symbol where the loader resolved it, else the word written.
    root: Result<Symbol, Symbol>,
    /// `nodes[k]` names the first segment and `members[..k]`: `nodes[0]` is the first
    /// segment's node, the last the whole name's.
    nodes: Vec<Rc<NodeOccurrence>>,
    /// The short names of the members, and the symbols they are written as.
    members: Vec<&'k str>,
    member_syms: Vec<Symbol>,
}

/// The segments of a dotted name the loader desugared to a `field_access` chain. `None`
/// unless every level is the loader's desugaring of a dot.
fn dot_chain_segments<'k>(kb: &'k KnowledgeBase, occ: &Rc<NodeOccurrence>) -> Option<DotChain<'k>> {
    let mut members: Vec<&'k str> = Vec::new();
    let mut member_syms: Vec<Symbol> = Vec::new();
    let mut nodes: Vec<Rc<NodeOccurrence>> = Vec::new();
    let mut cur = Rc::clone(occ);
    let root = loop {
        match cur.as_expr()? {
            Expr::Apply {
                functor,
                pos_args,
                named_args,
                ..
            } if cur.is_dot_chain()
                && named_args.is_empty()
                && pos_args.len() == 2
                && kb.try_resolve_symbol(dt::qualified(dt::FIELD_ACCESS)) == Some(*functor) =>
            {
                // The rule body's walk writes the member as the word (`Ident`), the
                // operation body's as a reference (`VarRef`); its short name either way.
                let field = match pos_args[1].as_expr()? {
                    Expr::Ref(f) | Expr::Ident(f) | Expr::VarRef { name: f } => *f,
                    _ => return None,
                };
                members.push(short_name_of(kb.local_name_of(field)));
                member_syms.push(field);
                let receiver = Rc::clone(&pos_args[0]);
                nodes.push(std::mem::replace(&mut cur, receiver));
            }
            // The first segment, below the outermost level only: a name alone is not a chain.
            _ if members.is_empty() => return None,
            Expr::Ref(sym) | Expr::Ident(sym) | Expr::VarRef { name: sym } => {
                break if kb.kinds(*sym).is_empty() { Err(*sym) } else { Ok(*sym) };
            }
            // A prefix that names a sort, which the walk recorded as its type value where
            // it read it (`zz.Q` of `zz.Q.hidden`) — with the bracket of an alias it named
            // (`zz.CA` over `sort CA = Box[V = Int64]` is `zz.Box[V = Int64]`).
            Expr::TypeValue { head, .. } => break Ok(*head),
            // A prefix that names a constructor or an operation, which the walk built as
            // the construction or the call its name is (`zz.Color.blue` of
            // `zz.Color.blue.n`, a rule body's with its omitted fields as variables;
            // `zz.Box.wrap` of `zz.Box.wrap.x`). The stamp on the level above says the
            // whole chain was written as names, so this node is one.
            Expr::Constructor { name, .. } | Expr::Apply { functor: name, .. } => break Ok(*name),
            _ => return None,
        }
    };
    nodes.push(cur);
    nodes.reverse();
    members.reverse();
    member_syms.reverse();
    Some(DotChain {
        root,
        nodes,
        members,
        member_syms,
    })
}

/// WI-20260902-4NEKZ — THE DOTTED NAME a LOADER-BUILT `field_access` chain spells, when
/// every segment of it is already resolved.
///
/// A paren-less `ns.rel` in a rule-body VALUE slot keeps its `field_access` chain: 719FJ
/// collapses such a citation only in a LOGICAL position, because a data slot holds a term
/// whose spelling is its identity and `fact holds(ns.rel)` must build the term the goal
/// `holds(ns.rel)` searches for. So the chain reaches the typer whole, and the typer used
/// to walk into its LEAVES.
///
/// PROVENANCE FIRST, AND IT IS THE LOADER'S ANSWER RATHER THAN A SHAPE TEST. Every level
/// must carry [`NodeOccurrence::is_dot_chain`] — the parse term's `is_minted` bit, which
/// `load::dotted_citation_name` gates on for the same reason (WI-20260901-92VA4: a
/// HAND-WRITTEN `field_access(a, b)` is a call to whatever that name denotes at that
/// scope, not the desugaring of a dot). Without it this recognizer read a written
/// `anthill.reflect.field_access(ns, rel)` as the name `ns.rel` and let the program LOAD
/// CLEAN — a SILENT ACCEPTANCE, worse than the noisy refusal it replaced, found by
/// `/code-review` on this ticket's own first cut. It cannot be recovered by shape:
/// measured, with a one-segment receiver the two forms reach the typer as identical
/// nodes — same functor, a resolved `Ref` receiver and a bare `Ident` selector in both.
///
/// AND THEN NO SCOPE IS CONSULTED, which is what makes the rest a read rather than a
/// second resolution ladder: the loader re-routes the chain LEVEL BY LEVEL, so the first
/// segment already carries its FULLY-QUALIFIED symbol — a `Ref`, or the type value of a
/// sort a path names (`zz.S` of `zz.S.seven`) — and the rest are the words written
/// ([`dot_chain_segments`]). Measured on all three citation forms — `zzls.inner.rel`
/// (absolute), `inner.rel` written inside `zzls2` (relative), and `..zzls3.inner.rel`
/// (marked absolute) — the receiver leaf is `Ref` with qualified name `zzls.inner` /
/// `zzls2.inner` / `zzls3.inner` in each. Joining that with the members' SHORT names
/// therefore reproduces the name the author wrote, wherever they wrote it.
///
/// `None` the moment the first segment does NOT resolve, so a chain naming nothing keeps
/// whatever [`dotted_name_without_value`] says about it.
fn loader_chain_dotted_name(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>) -> Option<String> {
    let DotChain {
        root: Ok(root),
        members,
        ..
    } = dot_chain_segments(kb, occ)?
    else {
        return None;
    };
    Some(
        std::iter::once(kb.qualified_name_of(root))
            .chain(members)
            .collect::<Vec<_>>()
            .join("."),
    )
}

/// WI-20260902-4NEKZ — the RELATION a dotted paren-less citation in a rule-body value slot
/// cites, or `None` when this node is not such a citation.
///
/// WHAT IT REPAIRS, measured on the delivered WI-20260902-VNWAW tree — `rule dRel(1) :-
/// zzf2.inner.rel = 7` beside `rule rel(1) :- base(1)`:
///
///   6:19: type mismatch in zzf2.name:  expected resolved name, got unresolved
///   6:19: type mismatch in inner.name: expected resolved name, got unresolved
///   6:19: type mismatch in rel.name:   expected resolved name, got unresolved
///
/// THREE errors at ONE span, each blaming a segment of a name that RESOLVES, because
/// [`check_bare_ref`] was reached once per leaf and a namespace has no value reading. The
/// ONE-SEGMENT spelling of the same program says the true thing — one error, `eq.b
/// (op-arg): expected Relation[…], got Int64` — and so does the OPERATION-BODY spelling of
/// the dotted one, because `Loader::try_qualified_rule_ref` collapses the chain there.
///
/// SO THE FIX IS THE TYPER'S AND NOT THE LOADER'S, and that is a measurement, not a
/// preference. Collapsing the chain in a rule-body value slot would fell
/// `wi_719fj_dotted_paren_less_citation_test::a_data_slot_still_stores_the_chain_on_both_sides_of_a_match`:
/// the FACT's argument is a TERM built by `convert_term` (which keeps the chain) while the
/// rule body is an OCCURRENCE, so rewriting one side alone stops them matching — WI-756's
/// rule, and the whole reason 719FJ gated its collapse on a logical position. Reading the
/// chain here changes no term.
///
/// IT IS NOT A LIE ABOUT THE VALUE, checked rather than assumed: measured, `?t <=> ns.rel`
/// and the one-segment `?t <=> rel` BOTH bind the name (`Ref(rel)`) at run time, neither
/// builds a `Relation` value. So typing the chain as `Relation[T]` says exactly what the
/// one-segment spelling already says in the same position — which is the parity this
/// ticket is about — and does not invent a reading for one spelling only.
///
/// SCOPE — A RULE, AND NOTHING ELSE. A chain naming a constructor, a sort or an entity has
/// its own reading in both bodies; one naming a namespace, nothing, or an `internal` name
/// is refused once as that, in both bodies, by [`dotted_name_without_value`].
///
/// The precedence — the WHOLE chain first, a member of a shorter prefix second — is
/// `Loader::try_qualified_rule_ref`'s, quoted: "that ordering is what makes `Queen.find`
/// the relation itself rather than member `find` of a relation `Queen`".
pub(super) fn dotted_citation_relation(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
) -> Option<Symbol> {
    let name = loader_chain_dotted_name(kb, occ)?;
    let sym = kb.try_resolve_symbol(&name)?;
    kb.cites_a_relation(sym).then_some(sym)
}

/// The OPERATION a dotted paren-less name in a rule body names (`Box.zero`, `S.twice`,
/// `CA.wrap`), with the type a type alias it was read through fixes for the receiver
/// (`Box[V = Int64]` for `CA.wrap` over `sort CA = Box[V = Int64]`), or `None` —
/// [`dotted_citation_relation`]'s twin for the other kind that has a value reading there.
/// The chain stays the term a data slot holds; this is how the typer reads it where it is
/// typed, as the operation body reads the call it lowers the chain to
/// (`Loader::try_qualified_op_ref`), so `0 = Box.zero` types as `0 = seven` does instead of
/// walking into its segments. A nullary operation's call is made by the resolver where it
/// reduces the chain as an operand (`reduce_dot_value`). A receiver named by a path to an
/// alias reaches here as the alias's bracket (`zz.CA.wrap` as `zz.Box[V = Int64].wrap`),
/// and that bracket is the receiver's type.
pub(super) fn dotted_citation_operation(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
) -> Option<(Symbol, Option<Value>)> {
    let (sym, alias) = dotted_operation_through(kb, occ)?;
    let recv_type = match alias {
        Some(a) => alias_receiver_type(kb, a).map(Value::term),
        None => {
            let root = dot_chain_segments(kb, occ).map(|chain| Rc::clone(&chain.nodes[0]));
            match root.as_ref().and_then(|r| r.as_expr()) {
                Some(Expr::TypeValue {
                    pos_args,
                    named_args,
                    ..
                }) if !(pos_args.is_empty() && named_args.is_empty()) => {
                    type_value_denoted_type(kb, env, root.as_ref().expect("matched above"))
                        .map(Value::term)
                }
                _ => None,
            }
        }
    };
    Some((sym, recv_type))
}

/// [`dotted_citation_operation`]'s operation, with the type alias the name was read
/// through rather than the type it fixes.
pub(super) fn dotted_operation_through(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
) -> Option<(Symbol, Option<Symbol>)> {
    let name = loader_chain_dotted_name(kb, occ)?;
    let (sym, alias) = match kb.try_resolve_symbol(&name) {
        Some(sym) => (sym, None),
        None => crate::kb::load::member_and_alias_through_aliases(kb, &name)?,
    };
    kb.has_kind(sym, crate::intern::SymbolKind::Operation).then_some((sym, alias))
}

/// WI-714 (proposal 052) — the APPLIED citation position: a rule NAME applied to
/// arguments (`queens(board)`, `queryTwoParams(x: 3)`). Each supplied argument
/// **binds** a COLUMN — a positional arg by column ordinal (arg `i` ↦ the i-th
/// column), a named arg by column name (`x: 3` ↦ column `x`; rule params are
/// positional-with-names) — which **subtracts** that column, narrowing `T` (§8.3
/// partial-entity expansion). A supplied argument's type must be compatible with its
/// column's type (a loud error otherwise). The remaining free columns synthesize `T`
/// exactly as the bare form does.
///
/// Binding is on the relation's dedup'd COLUMNS (its schema), not the raw head slots,
/// so it matches what the user sees typed: a nonlinear head column binds as one
/// parameter, and a ground head slot before a free var doesn't block positional
/// binding (see [`resolve_relation_arg_columns`]).
///
/// Eval re-derives the applied form from the functor (its `Expr::Apply` rule arm,
/// `cites_a_relation`), so no `CallClass` mark is written; the SAME [`resolve_relation_arg_columns`]
/// binding plan over the SAME [`rule_head_var_slots`] enumeration drives the eval-side
/// splicing, keeping the two in lockstep.
pub(super) fn relation_reference_type_applied(
    kb: &mut KnowledgeBase,
    sym: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
    span: Option<Span>,
    occ: &Rc<NodeOccurrence>,
    site: CitationSite<'_>,
) -> Result<Value, TypeError> {
    let (mut columns, params) = relation_columns_and_params(kb, sym, span, true)?;
    // WI-20260911-5G28A S1 — the enclosing sort's parameters, opened for THIS citation and
    // seeded from its bracket / enclosing instance BEFORE the arguments bind columns, so an
    // argument meets `Wrap[T = ?t]` (a variable it can pin) or `Wrap[T = Colour]` (a type
    // it is checked against) rather than the sort's shared canonical `T`.
    let opened = open_citation_params(kb, sym, &mut columns);
    let unopened = unopened_citation_params(kb, occ, sym, opened.as_ref(), site.env);
    let arg_err = |kb: &KnowledgeBase, msg: String| TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::rule(sym, RuleField::Whole),
        expected: "supplied arguments that bind the relation's free columns".to_string(),
        actual: format!("{} (relation `{}`)", msg, kb.qualified_name_of(sym)),
    };
    // The relation's ordered, dedup'd COLUMN NAMES (a nonlinear head var is ONE
    // column). Binding operates on these, so `bound[i]` is the column the i-th supplied
    // argument (positionals first, then named) binds. A bad arity / unknown param /
    // double-bind is a loud error.
    let mut seen: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
    let column_names: Vec<Symbol> = columns
        .iter()
        .map(|c| c.name)
        .filter(|n| seen.insert(*n))
        .collect();
    let named_keys: Vec<Symbol> = named_args.iter().map(|(k, _)| *k).collect();
    let bound = resolve_relation_arg_columns(&column_names, pos_args.len(), &named_keys)
        .map_err(|e| arg_err(kb, e.message(kb)))?;
    // Type-check each supplied argument against the column it binds, threading ONE
    // shared substitution so a column type constrained by an earlier argument is
    // enforced on a later one — for a relation whose head columns share a type
    // variable (`rel(?x, ?y) :- eq(?x, ?y)`, both typed at one `T`), binding `rel(5,
    // "s")` binds `T := Int64` from arg 0, then rejects `"s"` against it. `bound[i]`
    // aligns with the i-th argument, matching how `pos_results` ++ `named_results` index.
    let mut subst = Substitution::new();
    if let Some((owner, params)) = &opened {
        seed_citation_params(kb, &mut subst, occ, sym, span, *owner, params, site.env)?;
    }
    // 060.1 §2 — what the citation's bracket binds of what the rule declares, before an
    // argument meets a column typed at a parameter.
    let selections = seed_rule_citation_bracket(kb, &mut subst, site.env, occ, sym, &params, span)?;
    // S2: the type each bound column takes AT THIS CITATION — its argument's — read by the
    // edge check below, which routes the relation's requirement reads over them.
    let mut bound_types: Vec<(Symbol, Value)> = Vec::with_capacity(bound.len());
    // WI-20260926-NEKR0: columns sharing a variable take the JOIN of their arguments, bound
    // before the loop below pins each column in order — which made the first argument decide
    // it (`via(c, s)` refused where `via(s, c)` loaded). The operation-body call asks the same.
    {
        let arg_pairs: Vec<(Symbol, Value, Value)> = bound
            .iter()
            .enumerate()
            .filter_map(|(i, cname)| {
                let arg_res = if i < pos_results.len() {
                    &pos_results[i]
                } else {
                    &named_results[i - pos_results.len()]
                };
                let arg = arg_res.as_ref().ok()?;
                let col = columns.iter().find(|c| c.name == *cname && !c.some)?;
                Some((*cname, col.ty.clone(), arg.ty.clone()))
            })
            .collect();
        let refs: Vec<(Symbol, &Value, &Value)> = arg_pairs.iter().map(|(c, d, a)| (*c, d, a)).collect();
        if let Err(no_join) = join_repeated_type_params(kb, &mut subst, JoinCandidates::AnyFree, &refs) {
            return Err(arg_err(
                kb,
                format!(
                    "argument binding columns {} have incompatible types: no common type for {}",
                    no_join
                        .contributions
                        .iter()
                        .map(|(c, _)| format!("`{}`", kb.local_name_of(*c)))
                        .collect::<Vec<_>>()
                        .join(", "),
                    no_join.listed(kb)
                ),
            ));
        }
    }
    for (i, cname) in bound.iter().enumerate() {
        let (col_ty, some) = columns
            .iter()
            .find(|c| c.name == *cname)
            .map(|c| (c.ty.clone(), c.some))
            .expect("a bound column name is one of the relation's columns");
        let arg_res = if i < pos_results.len() {
            &pos_results[i]
        } else {
            &named_results[i - pos_results.len()]
        };
        if let Ok(arg) = arg_res {
            // An argument at a column of some type is a filter: a value of any type goes
            // there, and the solutions are the ones that hold it.
            if some {
                bound_types.push((*cname, arg.ty.clone()));
                continue;
            }
            // A pair that does not meet is left to the check below, the argument's type
            // standing.
            let met = met_with_column(kb, &subst, &col_ty, &arg.ty).map_or_else(|| arg.ty.clone(), |(_, t)| t);
            bound_types.push((*cname, met));
            // Resolve the column type through the accumulated σ (a correlated
            // column's var may already be pinned by an earlier argument).
            let declared_col_ty = col_ty.clone();
            let col_ty = walk_type_deep_value(kb, &subst, &col_ty);
            // An UNCONSTRAINED column (a bare type var — a head param the body pins to
            // no concrete type, e.g. `rel(?x, ?y) :- eq(?x, ?y)`) accepts ANY argument:
            // BIND it to the argument's type (via σ) so a later correlated argument is
            // checked against the pin, and the surviving free columns narrow with it.
            // A CONCRETE column type is checked by subtyping. Binding to an
            // unconstrained column via `types_compatible` alone would spuriously reject
            // (a raw `Var::Global` is not its `TypeVar` wildcard), rejecting the valid,
            // runnable `rel(5)`.
            let ok = if resolved_var(kb, &col_ty).is_some() {
                pin_type_vars(kb, &mut subst, &arg.ty, &col_ty)
            } else if type_mentions_flex_var(kb, &col_ty) {
                // WI-20260911-5G28A — A COLUMN WHOSE TYPE *MENTIONS* A VARIABLE IS
                // CORRELATED TOO, and before this ticket only a column that WAS one
                // counted. `rule my_rule(?x: List[T = ?t], ?res: List[T = ?t])` ties its
                // two columns through a variable NESTED in each bound, so the arm above
                // never fires for it and `types_compatible` — a SUBTYPE test, which does
                // not bind — decided the pair. It does not merely fail to pin `?t`: a raw
                // `Var::Global` is `TypeHead::FlexVar`, which carries no dispatch tag, so
                // it is not even the `type_var` WILDCARD and the structural arms REFUSE.
                // MEASURED on b43d9670: all four driving rows — concrete argument,
                // wrong-typed argument, and both rigid ones — came back "argument binding
                // column `x` has an incompatible type", indistinguishable from a genuine
                // mismatch.
                //
                // UNIFY, and the direction is the point: σ is threaded across the
                // arguments of this citation (the loop's own shared `subst`), so a
                // concrete `List[Int64]` pins `?t := Int64` and the surviving free column
                // `res` walks out as `List[Int64]`; a RIGID `List[T = op.x.T]` pins `?t`
                // to that neutral, so `-> List[T = x.T]` is accepted and `-> List[T =
                // y.T]` refused by ordinary σ-equality of one projection. No receiver
                // re-keying is needed because in a rule the tie IS a variable, not a path.
                //
                // A CONCRETE column keeps `types_compatible` — SUBTYPING is the right
                // relation where nothing is to be pinned, and pinning there would refuse
                // an argument whose type is a legitimate SUBTYPE of the column's.
                //
                // THE SAME READER THE RESOLVER USES, not a second one. `pin_type_vars` is
                // where "match a determined type against a variable-bearing bound, binding
                // what stands opposite each variable" is decided, and the typer's citation
                // and the resolver's goal must not drift about what a bound MEANS. It also
                // brings the subtype FALLBACK with it: `unify_types` alone (this arm's
                // first cut) refused an argument whose type is a legitimate subtype of the
                // column's, since unification is not subsumption — found by `/code-review`.
                pin_type_vars(kb, &mut subst, &arg.ty, &col_ty)
            } else {
                // Stored column types name the actual carrier. Its separate
                // provider obligations are checked below before substitution
                // can erase the declared carrier variable.
                types_compatible(kb, &mut subst, &arg.ty, &col_ty)
            };
            if !ok
                || carrier_requirements_in_type(kb, &subst, &declared_col_ty)
                    == TypeBoundVerdict::Refuted
            {
                return Err(arg_err(
                    kb,
                    format!(
                        "argument binding column `{}` has an incompatible type",
                        kb.local_name_of(*cname)
                    ),
                ));
            }
        }
    }
    // Subtract the bound columns (BY NAME — every slot of a nonlinear column goes): the
    // remaining free columns narrow `T`, resolved through σ so a column correlated with
    // a bound one carries its now-pinned type (`rel(5)` → `Relation[Int64]`, not an
    // unresolved var).
    let column_types: Vec<(Symbol, Value)> =
        columns.iter().map(|c| (c.name, c.ty.clone())).collect();
    let free: Vec<ClauseColumn> = columns
        .into_iter()
        .filter(|c| !bound.contains(&c.name))
        .map(|mut c| {
            c.ty = walk_type_deep_value(kb, &subst, &c.ty);
            c
        })
        .collect();
    let ty = relation_type_from_columns(kb, sym, free, occ.span, span)?;
    let opened_params = opened.as_ref().map(|(_, params)| params.clone()).unwrap_or_default();
    let (ty, expected_read) = settle_citation_type(
        kb,
        site.env,
        &mut subst,
        sym,
        span,
        opened,
        site.expected,
        ty,
    )?;
    if expected_read != ExpectedRead::Refused {
        let arg_types: Vec<Value> = pos_results
            .iter()
            .chain(named_results.iter())
            .filter_map(|r| r.as_ref().ok().map(|a| a.ty.clone()))
            .collect();
        refuse_unfixed_citation(kb, sym, span, &column_types, &bound, &arg_types, &params, &subst)?;
    }
    let ty = close_unfixed_clause_vars(kb, &column_types, &bound, &subst, ty);
    citation_routes(
        kb,
        site.env,
        occ,
        sym,
        column_types,
        bound_types,
        subst,
        opened_params,
        unopened,
        params,
        selections,
        expected_read == ExpectedRead::Refused,
    );
    Ok(ty)
}

/// 060.1 §9 item 2 (WI-20261127-DAPCN S2) — AN OPERATION BODY'S CITATION FIXES THE TYPES OF THE
/// RELATION IT CITES, as its call of an operation fixes the operation's type parameters (WI-270):
/// a variable of the cited clauses' column types (`column_types`, fresh for this citation) that
/// a free column holds and nothing fixed — not an argument (`arg_types`, which a variable tied
/// to is the caller's to fix), the bracket, nor the expected type, each read into `subst` before
/// this — is refused, naming the column and the type it leaves open. `tag.head.x` over `rule
/// tag(?x: Wrap[T = ?t]) :- holder(h: ?x)` is refused; `tag[…]` nothing writes `?t` with, so the
/// repair is an argument's type or the column's, written in the head. Until §9 such a variable
/// was opened to a rigid of the citation, read off each value when the relation ran
/// ([`close_unfixed_clause_vars`], which still opens one an argument's type is tied to).
///
/// A FREE COLUMN AN ARGUMENT'S UNKNOWN REACHES IS OPEN. A slot an argument writes as a value at
/// every instance — the element of `[]`, which the operation typer types as an unknown — fixes
/// the bound column it is at (060.1 §8.20), and nothing more: where a variable of the clauses
/// carries that unknown into a free column, the free column's value is the relation's answer,
/// not the argument, and its type would be read off it. `pairW(wrap(v: [])).head.b` over `rule
/// pairW(?a: Wrap[T = ?t], ?b: Wrap[T = ?t]) :- stockW(w: ?b)` loaded and failed at run time
/// reading `b` at the `Int64` an annotation gave it where the fact held a `List[T = String]`.
///
/// A TYPE PARAMETER THE RELATION DECLARES (§9 items 1–2), `params` — each declaring clause's
/// variable for it, as the columns read it — is fixed as any variable of its columns is, its
/// bracket (`tag[T = Int64]()`, [`seed_rule_citation_bracket`]) among what fixes it; one nothing
/// fixes is refused naming the bracket to write. One a guard bounds is its requirement's: the
/// routing fixes it at each citation or refuses it (060.1 §1, §8.10).
///
/// NOT HERE, as at a rule body's goal ([`refuse_unfixed_relation_goals`]): a relation whose
/// clauses are all facts (060.1 §8.22), a column whose whole type is a variable, a sort's named
/// requirement slot (§8.2).
#[allow(clippy::too_many_arguments)]
fn refuse_unfixed_citation(
    kb: &mut KnowledgeBase,
    sym: Symbol,
    span: Option<Span>,
    column_types: &[(Symbol, Value)],
    bound: &[Symbol],
    arg_types: &[Value],
    params: &[(Symbol, Value)],
    subst: &Substitution,
) -> Result<(), TypeError> {
    if relation_of_facts(kb, sym) {
        return Ok(());
    }
    // Each declared parameter's variable, walked, by name — and whether a guard bounds it. In a
    // relation a guard bounds a parameter of, the requirement's routing reads its citations — a
    // column's type may reach the parameter through the guard's spec alone (`rule keep[A](?x: A)
    // :- src(?x), Show[A]`) — and only its parameters no guard bounds are held here.
    let guarded: Vec<Symbol> = relation_type_params(kb, sym)
        .into_iter()
        .filter(|(_, _, guarded)| *guarded)
        .map(|(name, _, _)| name)
        .collect();
    let routed = !guarded.is_empty();
    let mut declared: Vec<(Symbol, VarId, bool)> = Vec::new();
    // Each declared parameter an argument's unknown fills (`pairU([])`'s `A`, the element of
    // `[]`), by the declaring clause's variable for it: a column that holds it is open at that
    // parameter, and its bracket is what to write.
    let mut filled_by_unknown: Vec<(Symbol, VarId, bool)> = Vec::new();
    for (name, value) in params {
        let walked = walk_type_deep_value(kb, subst, value);
        let is_guarded = guarded.iter().any(|g| kb.local_name_of(*g) == kb.local_name_of(*name));
        if let Some(v) = resolved_var(kb, &walked) {
            declared.push((*name, v, is_guarded));
        } else if let Some(own) = resolved_var(kb, value) {
            if holds_a_type_placeholder(kb, &walked) {
                filled_by_unknown.push((*name, own, is_guarded));
            }
        }
    }
    let mut clause_vars: Vec<VarId> = Vec::new();
    let mut seen = HashSet::new();
    for (_, t) in column_types {
        crate::kb::node_occurrence::collect_value_type(kb, t, &mut clause_vars, &mut seen);
    }
    if clause_vars.is_empty() {
        return Ok(());
    }
    let mut tied: Vec<VarId> = Vec::new();
    let mut seen_tied = HashSet::new();
    for a in arg_types {
        let a = walk_type_deep_value(kb, subst, a);
        crate::kb::node_occurrence::collect_value_type(kb, &a, &mut tied, &mut seen_tied);
    }
    for (name, t) in column_types {
        if bound.contains(name) {
            continue;
        }
        let walked = walk_type_deep_value(kb, subst, t);
        // A column whose whole type is a variable no clause types says nothing; one whose whole
        // type is a parameter the relation declares (`rule g[A](?a: A, …)`) is typed, at the
        // parameter, and held as any column is.
        let unguarded_parameter =
            |v: VarId| declared.iter().any(|(_, d, guarded)| !*guarded && d.raw() == v.raw());
        if resolved_var(kb, &walked).is_some_and(|v| !unguarded_parameter(v)) {
            continue;
        }
        let mut vars: Vec<VarId> = Vec::new();
        type_vars_outside_requirement_slots(kb, &walked, &mut vars, &mut HashSet::new());
        let open: Vec<VarId> = vars
            .into_iter()
            .filter(|v| {
                clause_vars.iter().any(|c| c.raw() == v.raw())
                    && !tied.iter().any(|c| c.raw() == v.raw())
                    && (!routed || declared.iter().any(|(_, d, guarded)| !*guarded && d.raw() == v.raw()))
            })
            .collect();
        // An argument's unknown at the column — held as an open variable is, under the same
        // narrowing: in a relation a guard bounds a parameter of, only at a parameter no guard
        // bounds. MEASURED before this: `pairAt([])`, whose `A` a guard bounds, was refused here
        // in the routing's place, and `pairU([])` was told to write the column's type in the head
        // its bound already wrote, not the bracket.
        let mut column_vars: Vec<VarId> = Vec::new();
        crate::kb::node_occurrence::collect_value_type(kb, t, &mut column_vars, &mut HashSet::new());
        let unknown_parameter = filled_by_unknown
            .iter()
            .find(|(_, own, _)| column_vars.iter().any(|v| v.raw() == own.raw()))
            .copied();
        let unknown = holds_a_type_placeholder(kb, &walked)
            && !holds_a_type_placeholder(kb, t)
            && (!routed || unknown_parameter.is_some_and(|(_, _, guarded)| !guarded));
        if open.is_empty() && !unknown {
            continue;
        }
        let parameter = declared
            .iter()
            .find(|(_, d, _)| open.iter().any(|v| v.raw() == d.raw()))
            .map(|(name, _, _)| *name)
            .or_else(|| {
                unknown_parameter
                    .filter(|(_, _, guarded)| !guarded)
                    .map(|(name, _, _)| name)
            });
        let slot = open_slot_named(kb, &walked, &open);
        let shown = parameters_named(kb, &walked);
        return Err(TypeError::UnfixedRelationColumn {
            span,
            relation: sym,
            column: *name,
            ty: shown,
            slot,
            parameter,
            cited_at: CitedAt::Citation,
        });
    }
    Ok(())
}

/// Does `ty` hold an unknown of the operation typer's — a reflect `TypeVar` placeholder, the
/// element `[]` is typed with ([`open_type_placeholders`]' "not known")?
pub(super) fn holds_a_type_placeholder(kb: &mut KnowledgeBase, ty: &Value) -> bool {
    let found = std::cell::Cell::new(false);
    let mark = |kb: &mut KnowledgeBase, v: &Value| -> Option<Value> {
        if matches!(type_head(kb, v), TypeHead::TypeVar(_)) {
            found.set(true);
        }
        None
    };
    rewrite_type_leaves(kb, ty, &mark);
    found.get()
}

/// A VARIABLE OF THE CLAUSE THAT A CITATION LEAVES UNFIXED IS AN UNKNOWN, opened to one rigid
/// for this citation (user decision 2026-10-21, on WI-20260925-0RRQP). A relation's solutions
/// may stand at different instances of a column's sort: over `fact holder(h: wrap(1))` and
/// `fact holder(h: wrap(red))`, `rule tag(?x: Wrap[T = ?t]) :- holder(h: ?x)` has one at
/// `Wrap[T = Int64]` and one at `Wrap[T = Colour]`, `?t` read off each value. So what the
/// citation's arguments do not fix — and, for a relation of a sort with parameters, the
/// bracket and the expected type, which [`settle_citation_type`] reads there and nowhere else
/// — is no variable a later use may bind: `tag.head.x` is some `Wrap`, accepted where nothing
/// asks for its element and refused as a `Wrap[T = Colour]`, as `g(w: Wrap) -> Wrap[T =
/// Colour] = w` is. Left flexible, the return check bound `?t` and `f(0)` answered `wrap(v:
/// 1)` — the solutions come in no fixed order — and `colourName(f(0).v)` raised
/// `match_failed`. A citation's variable fixed by a later use would need one substitution
/// threaded through the operation body (WI-20261004-KEGNC).
///
/// NO SOLUTION IS AT ANOTHER INSTANCE than the one that the citation fixed: a column that the head
/// writes at a type gets only values that are proven at it (proposal 060 §3). Not filled at the
/// caller's own type parameter unless the caller holds its `SortDomain`: a stated limit of
/// `wi_0rrqp_clause_typed_through_constructor_test`.
///
/// THE HOLDER'S EXISTENTIALS, opened as a field read opens a declaration's
/// ([`open_existentials`]'s `brought`): the variables come from the clause's column types —
/// fresh for this citation ([`relation_clause_columns`], [`open_citation_params`]) — and are
/// neither the arguments' nor the caller's. A variable an argument bound walks to what the
/// argument gave, the caller's own flexible variables among it, and is not touched. One rigid
/// per variable, so a tie between two columns holds within the citation.
///
/// ONLY A VARIABLE INSIDE A COLUMN'S TYPE: a column whose whole type is a variable is one
/// nothing in the clause types at all ([`join_column_types`]: the absence of a type, a
/// recursive relation's column before its base clause is met), and stays as it was.
///
/// Before this, a clause variable carrying the name of an anonymous slot — a constructor's
/// per-application variable for `sort T = ?` — was opened by the first call that read it
/// (`.head`) and a written one was not, so `tag.head.x` was refused over `?x <=> wrap(?y)` and
/// loaded over `?x: Wrap[T = ?t]`; and the citation returned whole, `-> Relation[T = (x:
/// Wrap[T = Colour]), …] = tag`, loaded over either.
fn close_unfixed_clause_vars(
    kb: &mut KnowledgeBase,
    column_types: &[(Symbol, Value)],
    bound: &[Symbol],
    subst: &Substitution,
    ty: Value,
) -> Value {
    let mut clause_vars: Vec<VarId> = Vec::new();
    let mut seen = HashSet::new();
    for (_, t) in column_types {
        crate::kb::node_occurrence::collect_value_type(kb, t, &mut clause_vars, &mut seen);
    }
    if clause_vars.is_empty() {
        return ty;
    }
    let mut inside: Vec<VarId> = Vec::new();
    let mut seen = HashSet::new();
    for (name, t) in column_types {
        if bound.contains(name) {
            continue;
        }
        let t = walk_type_deep_value(kb, subst, t);
        if resolved_var(kb, &t).is_some() {
            continue;
        }
        crate::kb::node_occurrence::collect_value_type(kb, &t, &mut inside, &mut seen);
    }
    inside.retain(|v| clause_vars.iter().any(|c| c.raw() == v.raw()));
    if inside.is_empty() {
        return ty;
    }
    let mut opening = Substitution::new();
    for v in inside {
        let fresh = kb.fresh_var(v.name());
        let rigid = kb.alloc(Term::Var(Var::Rigid(fresh)));
        opening.bind_term(kb, v, rigid);
    }
    // `ty` arrives read through `subst` already: the applied citation's free columns were,
    // and `settle_citation_type` reads it again wherever it bound more.
    walk_type_deep_value(kb, &opening, &ty)
}

/// A COLUMN OF SOME TYPE IS AN UNKNOWN OF ITS OWN AT EACH CITATION (068-implementation §6.2,
/// decision 2): the relation's solutions there are of types with no join — `mix(?v) :-
/// isInt(?v)` beside `mix(?v) :- isStr(?v)`, or `anyHolds(?x) :- holds(?x)` over `fact
/// holds(1)` and `fact holds("a")` — so a value read from it goes where any type is taken and
/// is refused where one type is asked: `mix.takeN(5).length()` loads, `mix.head.v` returned as
/// an `Int64` is refused. `rigid` in functional code, where a citation's types are an operation
/// body's; a citation in a rule body keeps a variable, as it keeps the relation's own.
///
/// Before, two rule clauses with no join were refused at the citation, "disjoint types for
/// column", and a column a rule takes from one of some type was a variable read at the type
/// its use asked for: `anyHolds.head.x` loaded returned as an `Int64` and answered one of
/// the two values.
fn some_type_columns_at_citation(kb: &mut KnowledgeBase, columns: &mut [ClauseColumn], rigid: bool) {
    for c in columns.iter_mut().filter(|c| c.some) {
        let fresh = kb.fresh_var(c.name);
        let var = if rigid {
            Var::Rigid(fresh)
        } else {
            Var::Global(fresh)
        };
        c.ty = Value::term(kb.alloc(Term::Var(var)));
    }
}

/// WI-20260911-5G28A S2 — a citation's EDGE CHECK: what it reads at the citation — the column
/// types, each bound column's argument type, the citation's σ, and the caller's frame chain
/// and rigids — and the result stamped on the very occurrence captured here (a citation's
/// node is handed back unchanged by its typer arm, so the stored body holds it).
///
/// RUN WHERE THE CITATION'S BODY IS TYPED (WI-20261117-8J8NG), not at the citation: the column
/// types captured there hold variables the rest of the body fixes (MEASURED, routed at the
/// citation `cmpS[A = Int64, WeakOrd = Descending].head.c` was refused a second time, "the
/// citation leaves the type it is at open"). It reads the cited clauses' requirement reads —
/// `find_dictionary(spec, op, carrier, out: ?d)`, which [`install_rule_provider_dictionaries`]
/// compiles from a rule's declared requirement — and a typer run elaborates every rule before
/// it types an operation body (`type_check_sorts`). It was queued until the end of the run
/// while the rules were typed after the bodies, and so a guard's proof, run while a LATER body
/// was typed, evaluated an earlier body's citation with no route: MEASURED, `effects { Boom :-
/// firstIs(r, -1) }` at `g(made[A = Int64, WeakOrd = Descending](1, 5))` owed `Boom` with `made`
/// in the program's load, and was refuted with `made` in an earlier one. A citation typed
/// before the run's rule sweep is done — in a body a proof of the sweep had typed on demand
/// ([`super::body_readiness`]) — waits for it, and is routed where it ends
/// ([`settle_pending_citation_routes`]); so does one a `const` value writes.
#[derive(Clone)]
pub(crate) struct PendingCitationRoutes {
    occ: Rc<NodeOccurrence>,
    relation: Symbol,
    column_types: Vec<(Symbol, Value)>,
    bound_types: Vec<(Symbol, Value)>,
    subst: Substitution,
    chain: DictChain,
    param_rigids: Vec<(VarId, TermId)>,
    /// The cited sort's parameters a column mentions, each at this citation's variable
    /// ([`open_citation_params`]), which `subst` binds.
    opened: Vec<CitationParam>,
    /// The cited sort's parameters no column mentions ([`unopened_citation_params`]).
    unopened: Vec<CitedParam>,
    /// The type parameters the cited relation declares, each at this citation's variable for it
    /// ([`relation_columns_and_params`]), which `subst` binds where the citation's bracket
    /// writes it (060.1 §2).
    declared: Vec<(Symbol, Value)>,
    /// The providers the citation's bracket selects for the requirements the rule's guards
    /// state (060.1 §2, [`seed_rule_citation_bracket`]), pinned where a guard's read is
    /// routed. Empty for a citation with no bracket.
    selections: Vec<InstanceSelection>,
    /// Where the citation is written: an operation's or a `const`'s body, or a rule-body goal.
    from: CitedFrom,
}

/// Where a citation is written ([`PendingCitationRoutes::from`]).
#[derive(Clone, Copy)]
pub(crate) enum CitedFrom {
    /// An operation's or a `const`'s body. Its routes are all its callee is passed, so a
    /// requirement it leaves open is refused (proposal 073 §6.2), and so is a typed column it
    /// cites at a type of the operation's own that holds no `SortDomain` (077 S3.5d,
    /// [`CarriedMisfit::UnheldDomain`]). `citing` is the operation, `None` in a `const`'s body;
    /// `sort_rigids` is how many leading `param_rigids` are its sort's. `expected_refused`: the
    /// type the citation is expected at did not fit it, which the expected-type check reports,
    /// so a part it would have fixed is left open, and is not refused again as at every
    /// instance (WI-20261216-N0XG2).
    Body {
        citing: Option<Symbol>,
        sort_rigids: usize,
        expected_refused: bool,
    },
    /// A rule-body goal read as a citation. The goal's own router completes what its bracket
    /// leaves ([`super::rule_goal_routes`]).
    RuleGoal,
}

impl CitedFrom {
    /// Is the citation written in an operation's or a `const`'s body?
    fn is_body(self) -> bool {
        matches!(self, CitedFrom::Body { .. })
    }
}

/// Route a citation an operation or `const` body writes ([`route_citation`]).
#[allow(clippy::too_many_arguments)]
fn citation_routes(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    relation: Symbol,
    column_types: Vec<(Symbol, Value)>,
    bound_types: Vec<(Symbol, Value)>,
    subst: Substitution,
    opened: Vec<CitationParam>,
    unopened: Vec<CitedParam>,
    declared: Vec<(Symbol, Value)>,
    selections: Vec<InstanceSelection>,
    expected_refused: bool,
) {
    let pending = PendingCitationRoutes {
        occ: Rc::clone(occ),
        relation,
        column_types,
        bound_types,
        subst,
        chain: env.enclosing_frame_chain().clone(),
        param_rigids: env.param_rigids().to_vec(),
        opened,
        unopened,
        declared,
        selections,
        from: CitedFrom::Body {
            citing: env.enclosing_op(),
            sort_rigids: env.enclosing_instance_param_rigids().len(),
            expected_refused,
        },
    };
    kb.pending_citation_routes.push(pending);
}

/// WI-20260911-5G28A S2 — run one citation's edge check ([`PendingCitationRoutes`]) and stamp
/// the routes it finds. What it refuses — a named slot of a clause variable's type fixed to a
/// witness that does not answer the read the slot states, a goal of the cited clause left
/// free ([`CarriedMisfit`]) — is kept, at the citation with the file it is written in, for
/// the run's report ([`take_citation_refusals`]).
fn route_citation(kb: &mut KnowledgeBase, pending: PendingCitationRoutes) {
    let mut misfits = Vec::new();
    let mut routes = citation_requirement_routes(kb, &pending, &mut misfits);
    let mut unmet = Vec::new();
    routes.extend(citation_column_fills(kb, &pending, &mut unmet).into_iter().map(Some));
    // A type that the cited rule asks for too is refused once.
    if misfits.is_empty() {
        misfits = unmet;
    }
    if !routes.is_empty() {
        pending.occ.set_op_dicts(routes);
    }
    refuse_goals_left_free(kb, &pending, &mut Vec::new(), &mut misfits);
    // WI-20261216-N0XG2 — a type the argument is at every instance of is refused where nothing
    // else refuses the citation: a requirement the same type leaves unsupplied is, once, and an
    // expected type that did not fit is (the part it would have fixed is open, not at every
    // instance).
    let expected_refused = matches!(pending.from, CitedFrom::Body { expected_refused: true, .. });
    if expected_refused || misfits.iter().any(|m| !matches!(m, CarriedMisfit::EveryInstance { .. })) {
        misfits.retain(|m| !matches!(m, CarriedMisfit::EveryInstance { .. }));
    }
    // A `SortDomain` holds the `SortDomainFill` of its type: where both are missing, one
    // requirement is to write.
    use crate::kb::fill_derive::DomainMember;
    let without_test: Vec<String> = misfits
        .iter()
        .filter_map(|m| match m {
            CarriedMisfit::UnheldDomain { at, want: DomainMember::Check, .. } => Some(at.said().1.to_string()),
            _ => None,
        })
        .collect();
    misfits.retain(|m| match m {
        CarriedMisfit::UnheldDomain { at, want: DomainMember::Fill, .. } => {
            !without_test.iter().any(|t| t == at.said().1)
        }
        _ => true,
    });
    for misfit in misfits {
        let refusal = match rules_not_chosen(kb, &pending, &misfit) {
            Some(error) => (error, Some(pending.occ.span.source)),
            None => citation_misfit_error(kb, pending.relation, pending.occ.span, misfit),
        };
        kb.citation_refusals.push(refusal);
    }
}

/// Route the citations queued from `mark` on — those a body wrote, once it is typed
/// ([`check_operation_bodies`] marks where each body's begin) — where the run's rules are
/// elaborated; before, they wait for [`settle_pending_citation_routes`].
pub(super) fn route_citations_from(kb: &mut KnowledgeBase, mark: usize) {
    if !kb.rules_elaborated || mark >= kb.pending_citation_routes.len() {
        return;
    }
    for pending in kb.pending_citation_routes.split_off(mark) {
        route_citation(kb, pending);
    }
}

/// The run's queued citations, from `mark` on, routed — those of the bodies a proof of the rule
/// sweep typed on demand ([`super::body_readiness`]), once the sweep has elaborated the reads
/// they are routed to — and the run's rules marked elaborated.
pub(super) fn settle_pending_citation_routes(kb: &mut KnowledgeBase, mark: usize) {
    kb.rules_elaborated = true;
    route_citations_from(kb, mark);
}

/// What the routes of the citations a typer run typed refused ([`route_citation`]), from the
/// run's `mark` on, taken: the run reports them after its bodies, so a later pass cannot see a
/// stale one.
pub(super) fn take_citation_refusals(
    kb: &mut KnowledgeBase,
    mark: usize,
) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    kb.citation_refusals.split_off(mark.min(kb.citation_refusals.len()))
}

/// The wording of [`CarriedMisfit::UnfixedAtGoal`] at a citation of `cited`.
fn unfixed_at_goal_text(
    kb: &KnowledgeBase,
    cited: Symbol,
    clause_relation: Symbol,
    callee: Symbol,
    sort: Symbol,
    param: Symbol,
    columns: &[Symbol],
) -> String {
    let clause = short_name_of(kb.qualified_name_of(clause_relation)).to_string();
    let head = format!(
        "type parameter '{}' of `{}` is not determined at this citation of `{}`: the goal of `{}` in `{clause}`",
        kb.local_name_of(param),
        kb.qualified_name_of(sort),
        kb.qualified_name_of(cited),
        kb.qualified_name_of(callee),
    );
    let Some(first) = columns.first() else {
        return format!("{head} is given a variable of its body that nothing types");
    };
    let names = columns
        .iter()
        .map(|c| format!("`?{}`", kb.local_name_of(*c)))
        .collect::<Vec<_>>()
        .join(", ");
    let first = kb.local_name_of(*first);
    let repair = if clause_relation == cited {
        format!("pass this citation a value for `?{first}`")
    } else {
        format!(
            "type the column of `{}` that passes it, or pass this citation a value that fixes it",
            short_name_of(kb.qualified_name_of(cited))
        )
    };
    format!(
        "{head} is given {names}, whose type neither `{clause}` nor this citation fixes; \
         write the type of `?{first}` in `{clause}`, or {repair}"
    )
}

/// A citation's [`CarriedMisfit`] as the load error it is, at `at` — the citation of
/// `relation` — with that file.
pub(super) fn citation_misfit_error(
    kb: &KnowledgeBase,
    relation: Symbol,
    at: crate::span::SourceSpan,
    misfit: CarriedMisfit,
) -> (TypeError, Option<crate::span::SourceId>) {
    if let CarriedMisfit::TwoNames {
        requirement,
        spec,
        first,
        second,
    } = &misfit
    {
        let (first, second) = (kb.local_name_of(*first), kb.local_name_of(*second));
        let spec_short = short_name_of(kb.qualified_name_of(*spec)).to_string();
        // The citation's own bracket chooses where the relation declares the requirement
        // (060.1 §2); where it does not, the repair declares it first.
        let rel = short_name_of(kb.qualified_name_of(relation)).to_string();
        let declares = relation_declares_type_params(kb, relation)
            && kb.rule_ids_by_qn(kb.qualified_name_of(relation)).iter().any(|&rid| {
            kb.rule_provider_requirements(rid).iter().any(|r| {
                sort_functor_of_view(kb, &TermIdView(r.instance))
                    .is_some_and(|s| same_sort_canonical(kb, s, *spec))
            })
        });
        let repair = if declares {
            format!("write `{rel}[{spec_short} = {first}](…)` or `{rel}[{spec_short} = {second}](…)`")
        } else {
            format!(
                "declare it on `{rel}` with the head's introducer and its guard (`rule \
                 {rel}[A](…) :- {spec_short}[T = A], …`) and write `{rel}[{spec_short} = \
                 {first}](…)` or `{rel}[{spec_short} = {second}](…)`"
            )
        };
        let error = TypeError::Other {
            site: TypeError::here(),
            span: Some(at.span),
            context: TypeErrorContext::rule(relation, RuleField::Whole),
            expected: format!("one requirement of the citing declaration for `{requirement}`"),
            actual: format!(
                "the citation of `{}` needs `{requirement}`, which two requirements of the citing \
                 declaration hold, `{first}` and `{second}` — one sort at one type under two names, \
                 two dictionaries — and nothing at the citation says which: {repair}",
                kb.qualified_name_of(relation),
            ),
        };
        return (error, Some(at.source));
    }
    if let CarriedMisfit::UnfixedAtGoal {
        clause_relation,
        callee,
        sort,
        param,
        columns,
    } = &misfit
    {
        let error = TypeError::Other {
            site: TypeError::here(),
            span: Some(at.span),
            context: TypeErrorContext::rule(relation, RuleField::Whole),
            expected: format!("a type for '{}' at this citation", kb.local_name_of(*param)),
            actual: unfixed_at_goal_text(kb, relation, *clause_relation, *callee, *sort, *param, columns),
        };
        return (error, Some(at.source));
    }
    let span = Some(at.span);
    let error = match misfit {
        CarriedMisfit::UnfixedAtGoal { .. } | CarriedMisfit::TwoNames { .. } => {
            unreachable!("read above")
        }
        CarriedMisfit::Unfixed { param, sort } => TypeError::UnconstrainedCitationParam {
            span,
            relation,
            sort,
            type_param: param,
        },
        CarriedMisfit::SupplierTie { why } => TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::rule(relation, RuleField::Whole),
            expected: "a dictionary the provisions build for this citation".to_string(),
            actual: why,
        },
        CarriedMisfit::EveryInstance { open } => TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::rule(relation, RuleField::Whole),
            expected: "a type this citation fixes for each `SortDomain` its columns read".to_string(),
            actual: every_instance_refusal_text(kb, relation, &open, true),
        },
        CarriedMisfit::UnheldDomain { citing, at, want } => {
            let (whose, written) = at.said();
            let spec = want.spec_name();
            let requirement = format!("{spec}[T = {written}]");
            let (citer, repair) = match citing {
                Some(op) => {
                    let name = short_name_of(kb.qualified_name_of(op)).to_string();
                    let writes_requires = crate::kb::op_info::lookup_operation_info(kb, op)
                        .is_some_and(|info| !info.requires.is_empty());
                    let repair = if writes_requires {
                        format!("add `{requirement}` to the `requires` of `{name}`")
                    } else {
                        format!("write `requires {requirement}` on `{name}`")
                    };
                    (format!("`{name}`"), repair)
                }
                None => (
                    "the `const`".to_string(),
                    "cite it at a type of its own, which a `const` cannot take".to_string(),
                ),
            };
            TypeError::Other {
                site: TypeError::here(),
                span,
                context: TypeErrorContext::rule(relation, RuleField::Whole),
                expected: format!("a `{requirement}` the citing operation holds"),
                actual: format!(
                    "{citer} cites `{}` at {whose}, and holds no `{spec}` there. A relation \
                     reads no type off a value (proposal 060.1 §9): {repair}",
                    kb.qualified_name_of(relation),
                ),
            }
        }
        CarriedMisfit::Unprovided {
            requirement,
            owner,
            why,
        } => TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::rule(relation, RuleField::Whole),
            expected: "a requirement suppliable at this citation".to_string(),
            actual: format!(
                "requirement `{requirement}` of `{}` cannot be supplied for the citation \
                 of `{}`; {why}",
                kb.qualified_name_of(owner),
                kb.qualified_name_of(relation),
            ),
        },
        CarriedMisfit::SlotUnwritten { sort, binder, spec } => {
            let (sort_name, binder_name) = (
                short_name_of(kb.qualified_name_of(sort)).to_string(),
                kb.local_name_of(binder).to_string(),
            );
            TypeError::Other {
                site: TypeError::here(),
                span,
                context: TypeErrorContext::rule(relation, RuleField::Whole),
                expected: format!(
                    "a supplied `{binder_name}: {}` slot (write it in the type, or declare it)",
                    kb.qualified_name_of(spec),
                ),
                actual: format!(
                    "the citation of `{}` leaves the named requirement slot `{binder_name}` of \
                     `{sort_name}` unwritten, and a sort's named slot is filled only by what the \
                     citation writes: a witness, `{sort_name}[…, {binder_name} = <witness>]`, or a \
                     requirement of the citing declaration by its name, `{sort_name}[…, \
                     {binder_name} = up]` under `requires up: {}[…]`",
                    kb.qualified_name_of(relation),
                    short_name_of(kb.qualified_name_of(spec)),
                ),
            }
        }
        CarriedMisfit::NotAnswered { witness, spec } => TypeError::WitnessDoesNotProvide {
            span,
            op: relation,
            witness,
            spec,
            at_bindings: true,
        },
        CarriedMisfit::TwoProviders {
            spec,
            first,
            second,
        } => TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::rule(relation, RuleField::Whole),
            expected: format!(
                "one provider of `{}` for a read of the clause",
                kb.qualified_name_of(spec)
            ),
            actual: format!(
                "the citation's arguments fix two requirement slots that state it, to \
                 {first} and to {second}, and the read names neither"
            ),
        },
        CarriedMisfit::Unheld {
            param,
            binder,
            holder,
        } => TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::rule(relation, RuleField::Whole),
            expected: format!(
                "the caller's slot `{}.{}`, whose requirement a read of the clause is",
                kb.local_name_of(param),
                kb.local_name_of(binder),
            ),
            actual: match holder {
                Some((kept, kept_binder)) => format!(
                    "the frame holds one slot for it and `{}.{}`, {} — name the slot \
                     (`requires {}: …`) and write that name in the parameter's type",
                    kb.local_name_of(kept),
                    kb.local_name_of(kept_binder),
                    if kept == param {
                        "two slots of one carrier at one type"
                    } else {
                        "two parameters of one carrier"
                    },
                    kb.local_name_of(binder),
                ),
                None => format!(
                    "a requirement the caller writes answers it, so the frame holds no \
                     slot of `{}`'s own — name the slot (`requires {}: …`) and write \
                     that name in the parameter's type",
                    kb.local_name_of(param),
                    kb.local_name_of(binder),
                ),
            },
        },
        CarriedMisfit::Contested {
            param,
            binder,
            other,
        } => TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::rule(relation, RuleField::Whole),
            expected: "one slot of the caller's frame for a read of the clause"
                .to_string(),
            actual: contested_account(kb, param, binder, other),
        },
    };
    (error, Some(at.source))
}

/// WI-20260911-5G28A S2 — the cited relation's IMPLICIT ARGUMENTS at this citation: one
/// route per requirement READ of its clauses (clause after clause, read after read — the
/// layout [`requirement_read_counts`] indexes), each an IR term the caller's frame
/// evaluates to the dictionary that read is to receive, or `None` where this edge has none
/// to give and the read derives its own at run time, exactly as it did before.
///
/// WHY, measured: `viaRule[A](x: A, y: A) requires WeakOrd[T = A] = cmp(x, y).head.c` over
/// `rule cmp(?a, ?b, ?c) :- ?d = require[WeakOrd[T]], WeakOrd.compare(?a, ?b, ?c)`,
/// called `[WeakOrd = Descending]`, answered `Int64`'s own `-1` where `Descending` gives
/// `4`: the citation built its query from the head alone, the caller's dictionary stayed
/// in the caller's frame, and the clause re-derived at the value's type
/// (`wi_5g28a_rule_dictionary_test`). A rule body cannot choose a provider itself, so the
/// caller's dictionary is the only route its choice has into the rule.
///
/// EACH READ IS ROUTED THE WAY THE RUNTIME WOULD DERIVE IT, from types instead of values:
/// its witness arguments are typed from the citation's columns — an argument's own type
/// where one binds the column, the column's σ-resolved type otherwise, and for a witness
/// that is no column the type the clause's own typing gave it, as this citation's columns
/// fix it ([`ClauseTypes`]) — then [`witness_sort_goal`] / [`anchor_sort_goal`]
/// build the goal the resolver's `fetch_dictionary` builds, and [`resolve`] answers it
/// against the CALLER's frame chain under the edge's σ (so a rigid `A` meets the caller's
/// `requires WeakOrd[T = A]` through `param_rigids`, WI-821's σ-class agreement). The tree
/// becomes IR by [`emit_tree_as_projection`], the emitter an operation call's own routes use:
/// `FromScope` a read of the caller's slot, a construction a `Dictionary(…)`. A resolution
/// that cannot fill a slot routes nothing — it fails (WI-20260925-4ZZKZ), where it used to
/// hand back a tree with a marker slot that had to be filtered out here.
fn citation_requirement_routes(
    kb: &mut KnowledgeBase,
    pending: &PendingCitationRoutes,
    misfits: &mut Vec<CarriedMisfit>,
) -> SmallVec<[Option<TermId>; 2]> {
    let sym = pending.relation;
    let (column_types, bound_types, subst) =
        (pending.column_types.as_slice(), pending.bound_types.as_slice(), &pending.subst);
    let Some(fd) = find_dictionary_symbol(kb) else {
        return SmallVec::new();
    };
    let qn = kb.qualified_name_of(sym).to_string();
    let rids = kb.rule_ids_by_qn(&qn);
    let mut routes: SmallVec<[Option<TermId>; 2]> = SmallVec::new();
    let mut any = false;
    for rid in rids {
        let slots = rule_head_var_slots(kb, rid);
        let name = kb.intern("citation_carrier");
        // The clause's typed heads pinned at the citation's column types: what a provider's read
        // reads its instance through, and what fixes the clause's own sort's parameters for a
        // read of that sort's requirement.
        // The frame slots standing for the cited sort's parameters (077 S3b step 2: a clause's
        // `check` at its sort's parameter puts the parameter's variable there).
        let param_slots = sort_param_slots(kb, rid);
        let fresh: Vec<_> = if kb.rule_provider_requirements(rid).is_empty()
            && kb.rule_type_bounds(rid).is_empty()
            && param_slots.is_empty()
        {
            Vec::new()
        } else {
            // The whole frame, which a bound may name beyond the head: a typed head at the
            // sort's parameter (`vs: C`) is bound to the clause variable standing for `C`.
            (0..(kb.rule_arity(rid) as usize).max(kb.rule_globals(rid).len()))
                .map(|_| kb.fresh_var(name))
                .collect()
        };
        let mut carrier_subst = Substitution::with_parent(subst.clone());
        for (column, bound) in kb
            .rule_type_bounds(rid)
            .to_vec()
            .into_iter()
            .filter(|_| !fresh.is_empty())
        {
            let Some((_, name, _)) = slots.iter().find(|(_, _, d)| *d == column) else {
                continue;
            };
            // A column typed at one of the clause's type parameters is at the parameter's
            // instantiation — the JOIN of the arguments the citation gives every column typed
            // at it (`via[A](?a: A, ?b: A)` cited at `(Circle, Shape)` is at `Shape`), as an
            // operation call's is; any other column at its argument's type met with it.
            let at_parameter = matches!(bound.head(kb), ViewHead::Var(_));
            let met = bound_types.iter().find(|(n, _)| n == name);
            let instantiated = column_types.iter().find(|(n, _)| n == name);
            let actual = if at_parameter {
                instantiated.or(met)
            } else {
                met.or(instantiated)
            };
            if let Some((_, ty)) = actual {
                // The column's type as this citation fixes it: a bracket on the cited sort binds
                // the parameter the column was opened at (`Sat[C = List[T = Bit]]`, `?C`).
                let ty = walk_type_deep_value(kb, subst, ty);
                let (bound, _) = crate::kb::node_occurrence::open_value_type(kb, &bound, &fresh);
                if !pin_type_vars(kb, &mut carrier_subst, &ty, &bound) {
                    carrier_subst.contradiction = true;
                }
            }
        }
        // 077 S3.4 — a type parameter the clause declares that no column pinned above, at the
        // type this citation's bracket fixes it to: a guard at one no head column types reads it
        // there (`some[T = Int64]()` over `rule some[T]() :- SortDomain[T = T], Holder[E =
        // T].holder(h: ?w)`). A column's pin stands where there is one.
        if !fresh.is_empty() {
            for (name, d) in kb.rule_type_params(rid).to_vec() {
                let Some(&slot) = fresh.get(d as usize) else { continue };
                if carrier_subst.resolve_as_value(slot).is_some() {
                    continue;
                }
                let short = kb.local_name_of(name).to_owned();
                let Some(value) = pending
                    .declared
                    .iter()
                    .find(|(n, _)| kb.local_name_of(*n) == short)
                    .map(|(_, v)| walk_type_deep_value(kb, subst, v))
                else {
                    continue;
                };
                if resolved_var(kb, &value).is_some() {
                    continue;
                }
                if !pin_type_vars(kb, &mut carrier_subst, &value, &Value::Var(Var::Global(slot))) {
                    carrier_subst.contradiction = true;
                }
            }
        }
        // 077 S3b step 2 — a clause variable standing for the cited sort's parameter that no
        // column pinned above, at what this citation fixes the parameter to: this citation's
        // variable for it where a column opened it, else what the bracket writes. `Wrap[T =
        // Bool].isT(true)` over `rule isT(?x) :- SortDomain[T = T].check(?x, [], ?)` reads `Bool`'s
        // domain there. A column's pin stands where there is one.
        if !fresh.is_empty() && !param_slots.is_empty() {
            let globals = kb.rule_globals(rid).to_vec();
            let mut fixed: Vec<(crate::kb::term::VarId, Value)> = Vec::new();
            for o in &pending.opened {
                fixed.push((o.canonical, walk_type_deep_value(kb, subst, &Value::Var(Var::Global(o.var)))));
            }
            for u in &pending.unopened {
                if let Some(written) = &u.written {
                    fixed.push((u.canonical, walk_type_deep_value(kb, subst, written)));
                }
            }
            for (canonical, value) in fixed {
                let Some(slot) = frame_slot_of(&globals, canonical) else { continue };
                let Some(&var) = fresh.get(slot as usize) else { continue };
                if !param_slots.contains(&slot)
                    || carrier_subst.resolve_as_value(var).is_some()
                    || resolved_var(kb, &value).is_some()
                {
                    continue;
                }
                if !pin_type_vars(kb, &mut carrier_subst, &value, &Value::Var(Var::Global(var))) {
                    carrier_subst.contradiction = true;
                }
            }
        }
        let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        // Every read, a connective's goal slot's included, in the order the resolver binds the
        // routes in ([`clause_requirement_reads`]).
        let reads = clause_requirement_reads(kb, fd, &body);
        // Read for a clause with a read: the one source of a witness's type where the witness
        // is no column, and of the named slots its variables' types carry.
        let clause_types = (!reads.is_empty())
            .then(|| ClauseTypes::at_citation(kb, &body, &slots, column_types, bound_types, subst))
            .flatten();
        for read in &reads {
            let Some(Expr::Apply {
                pos_args,
                named_args,
                ..
            }) = read.as_expr()
            else {
                unreachable!("a requirement read is an application");
            };
            // 077 S3.3 — a typed column's parameter read: the parameter's `SortDomain` at the
            // type this citation fixes it to.
            if let Some(p) = domain_param_read_slot(kb, read) {
                let written = is_written_test(kb, fd, rid, read);
                let route = domain_param_citation_route(
                    kb,
                    pending,
                    rid,
                    p,
                    domain_param_read_member(kb, read),
                    written,
                    &fresh,
                    &carrier_subst,
                    misfits,
                );
                any |= route.is_some();
                routes.push(route);
                continue;
            }
            // 077 S3b.6b+ — a rule's implicit `SortDomain` read: the `SortDomain` of its type at
            // the types this citation fixes it to.
            if let Some((read_of, tau)) = domain_type_read_type(kb, read) {
                let want = domain_read_member(kb, read_of);
                let written = is_written_test(kb, fd, rid, read);
                let route =
                    domain_type_citation_route(kb, pending, rid, &tau, want, written, &fresh, &carrier_subst, misfits);
                any |= route.is_some();
                routes.push(route);
                continue;
            }
            let route = route_requirement_read(
                kb,
                pending,
                rid,
                pos_args,
                named_args,
                &slots,
                &fresh,
                &carrier_subst,
                clause_types.as_ref(),
                misfits,
            );
            any |= route.is_some();
            routes.push(route);
        }
    }
    if any {
        routes
    } else {
        SmallVec::new()
    }
}

/// The route of a `fill` goal at the end of the query that an operation makes of a rule it reads:
/// `column_fill(c, route)`, for the column `c` ([`citation_column_fills`]).
const COLUMN_FILL: &str = "anthill.kernel.column_fill";

/// Proposal 060, "The rule", item 2 — an operation that reads a rule makes a query of it, so the
/// query ends with a `fill` goal for each typed column of the rule that the operation gives no
/// value: the provider of each at the column's type here, stamped on the citation after the routes
/// of the rule's requirement reads. A type parameter of the operation is asked of its `requires`.
fn citation_column_fills(
    kb: &mut KnowledgeBase,
    pending: &PendingCitationRoutes,
    misfits: &mut Vec<CarriedMisfit>,
) -> Vec<TermId> {
    use crate::kb::fill_derive::DomainMember;
    let qn = kb.qualified_name_of(pending.relation).to_string();
    let mut typed: Vec<Symbol> = Vec::new();
    for rid in kb.rule_ids_by_qn(&qn) {
        let bounds = kb.rule_type_bounds(rid).to_vec();
        for (_, name, d) in rule_head_var_slots(kb, rid) {
            if bounds.iter().any(|(b, _)| *b == d) && !typed.contains(&name) {
                typed.push(name);
            }
        }
    }
    let mut fills = Vec::new();
    for (name, ty) in pending.column_types.clone() {
        if !typed.contains(&name) || pending.bound_types.iter().any(|(bound, _)| *bound == name) {
            continue;
        }
        let ty = walk_type_deep_value(kb, &pending.subst, &ty);
        let provided = crate::kb::node_occurrence::value_to_term(kb, &ty)
            .is_ok_and(|term| type_provides(kb, term, DomainMember::Fill));
        if !provided {
            continue;
        }
        let shown = ty.clone();
        let open = |kb: &mut KnowledgeBase| EveryInstanceOf::Type(type_display_name_value(kb, &shown));
        if let Some(route) = domain_route_at(kb, pending, ty, DomainMember::Fill, false, &open, misfits) {
            let functor = kb.intern(COLUMN_FILL);
            let column = kb.alloc(Term::Ref(name));
            fills.push(kb.alloc(Term::Fn {
                functor,
                pos_args: SmallVec::from_slice(&[column, route]),
                named_args: SmallVec::new(),
            }));
        }
    }
    fills
}

/// A [`COLUMN_FILL`] route with its provider evaluated.
pub(crate) fn column_fill_value(kb: &mut KnowledgeBase, column: Symbol, provider: Value) -> Value {
    Value::Entity {
        functor: kb.intern(COLUMN_FILL),
        pos: vec![Value::SymbolRef(column), provider].into(),
        named: Vec::new().into(),
    }
}

/// The column and the provider of a [`column_fill_value`]; `None` for any other value.
pub(crate) fn column_fill_of(kb: &KnowledgeBase, value: &Value) -> Option<(Symbol, Value)> {
    let marker = kb.symbols.lookup(COLUMN_FILL)?;
    match value {
        Value::Entity { functor, pos, .. } if *functor == marker => match &pos[..] {
            [Value::SymbolRef(column), provider] => Some((*column, provider.clone())),
            _ => unreachable!("built by `column_fill_value`"),
        },
        _ => None,
    }
}

/// The column and the provider's route of a [`COLUMN_FILL`] route; `None` for any other.
pub(crate) fn column_fill_route(kb: &KnowledgeBase, route: TermId) -> Option<(Symbol, TermId)> {
    let functor = kb.symbols.lookup(COLUMN_FILL)?;
    let Term::Fn { functor: f, pos_args, .. } = kb.get_term(route) else { return None };
    let [column, route] = pos_args.as_slice() else { return None };
    match kb.get_term(*column) {
        Term::Ref(name) if *f == functor => Some((*name, *route)),
        _ => None,
    }
}

/// ROW (g) of WI-20261102-ATVC1 — a citation through a goal that reaches its callee with a
/// parameter of the callee's sort nothing types is refused, at the citation. A goal that passes
/// its callee nothing at a position of its layout (`goals_passing_nothing`) leaves the callee to
/// find that dictionary from the values when the goal runs; where neither the clause nor the
/// citation types what the goal passes, there is no value to find it from, and the goal
/// flounders. Each such goal is read as a citation of its callee, its arguments typed as this
/// citation types them ([`goal_edge_citation`]), and the callee's own goals are read so in turn.
/// `path` holds the relations the walk is inside: a goal of one of them is its recursion, typed
/// where the walk entered it.
fn refuse_goals_left_free(
    kb: &mut KnowledgeBase,
    pending: &PendingCitationRoutes,
    path: &mut Vec<Symbol>,
    misfits: &mut Vec<CarriedMisfit>,
) {
    if path.contains(&pending.relation) {
        return;
    }
    path.push(pending.relation);
    let qn = kb.qualified_name_of(pending.relation).to_string();
    let base = subst_with_unopened(kb, pending);
    for rid in kb.rule_ids_by_qn(&qn) {
        let goals = goals_passing_nothing(kb, rid);
        if goals.is_empty() {
            continue;
        }
        let slots = rule_head_var_slots(kb, rid);
        let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        let clause_types =
            ClauseTypes::at_citation(kb, &body, &slots, &pending.column_types, &pending.bound_types, &base);
        for (goal, callee) in goals {
            if path.contains(&callee) {
                continue;
            }
            refuse_goal_left_free(kb, pending, &base, rid, &slots, clause_types.as_ref(), &goal, callee, path, misfits);
        }
    }
    path.pop();
}

/// 077 S3b.6b+ — `pending`'s substitution, with each parameter of the cited sort that no column
/// mentions bound to what the citation writes for it ([`unopened_citation_params`]). A goal of
/// the cited clause whose bracket names such a parameter stands at the citation's type there:
/// `Wrap[T = A].el(?x)` in `rule go(?t)` of `sort Fwd`, cited `Fwd[A = Int64].go`, is at `Wrap[T
/// = Int64]`. Such a parameter is the sort's canonical variable in the clause, which no column
/// renamed ([`open_citation_params`]); before a rule took its `SortDomain` implicitly, a goal
/// that read it was refused where the clause loaded.
///
/// The bindings are THIS citation's, in a layer of their own over `pending.subst`, which they
/// shadow. The canonical variable is every clause of the sort's, so an outer citation of the
/// sort may have bound it already: in `rule go(?t) :- Fwd[A = String].goS(?t)` cited `Fwd[A =
/// Int64].go`, `goS`'s goals are at `String`, not at the `Int64` the outer layer holds. What the
/// citation writes is read through the outer layer first, so `Fwd[A = Option[T = A]]` is at
/// `Option[T = Int64]` there and does not name itself. A parameter the citation writes nothing
/// for (a goal with no bracket on its clause's own sort) keeps the outer layer's: it stands at
/// the clause's instance. One whose written type still names it — the outer layer fixes nothing
/// for it — is left free, and the goals that read it are refused as not determined; bound, it
/// would be a cycle.
fn subst_with_unopened(kb: &mut KnowledgeBase, pending: &PendingCitationRoutes) -> Substitution {
    let mut subst = Substitution::with_parent(pending.subst.clone());
    for u in &pending.unopened {
        if let Some(written) = &u.written {
            let written = walk_type_deep_value(kb, &pending.subst, written);
            let canonical = Var::Global(u.canonical);
            if !kb.mentions_var(&written, &|v| v == canonical) {
                subst.bind_value(kb, u.canonical, written);
            }
        }
    }
    subst
}

/// [`refuse_goals_left_free`] for one goal of the cited clause, `goal` of `callee`.
#[allow(clippy::too_many_arguments)]
fn refuse_goal_left_free(
    kb: &mut KnowledgeBase,
    pending: &PendingCitationRoutes,
    base: &Substitution,
    rid: RuleId,
    slots: &[(SlotKey, Symbol, u32)],
    clause_types: Option<&ClauseTypes>,
    goal: &Rc<NodeOccurrence>,
    callee: Symbol,
    path: &mut Vec<Symbol>,
    misfits: &mut Vec<CarriedMisfit>,
) {
    let Some(Expr::Apply {
        pos_args,
        named_args,
        ..
    }) = goal.as_expr()
    else {
        unreachable!("a relation's goal is an application");
    };
    let (column_types, bound_types) =
        (pending.column_types.as_slice(), pending.bound_types.as_slice());
    // Each argument at the type this citation gives it, as a read's witness is typed
    // ([`route_requirement_read`]): a head column at the citation's type for it, another
    // variable at the cited clause's typing as this citation fixes it (`clause_types`), a
    // literal at its sort.
    let arg_type = |kb: &mut KnowledgeBase, arg: &Rc<NodeOccurrence>| -> Option<Value> {
        match arg.as_expr() {
            Some(Expr::Var(Var::DeBruijn(d))) => {
                match slots.iter().find(|(_, _, di)| di == d) {
                    Some((_, name, _)) => citation_column_type(kb, *name, column_types, bound_types, base),
                    None => clause_types?.witness_type(kb, *d),
                }
            }
            Some(Expr::Const(lit)) => Some(literal_sort(kb, lit)),
            _ => {
                let ty = arg.inferred_type()?;
                Some(clause_types?.type_at(kb, &ty))
            }
        }
    };
    // A goal no citation could be made of — a relation with no column interface, arguments
    // that align to no column — is not read: its callee finds what it reads from the values.
    let Ok((edge, unfixed)) = goal_edge_citation(
        kb,
        goal,
        callee,
        arg_type,
        base,
        pending.chain.clone(),
        pending.param_rigids.clone(),
    ) else {
        return;
    };
    let Some((sort, param, free)) = unfixed else {
        refuse_goals_left_free(kb, &edge, path, misfits);
        return;
    };
    // The clause's columns the goal passes, bare or inside a construction.
    let mut passed: Vec<Symbol> = Vec::new();
    for arg in pos_args.iter().chain(named_args.iter().map(|(_, a)| a)) {
        for_each_var_leaf(arg, &mut |var, _| {
            let Var::DeBruijn(d) = var else { return };
            if let Some((_, name, _)) = slots.iter().find(|(_, _, di)| *di == d) {
                if !passed.contains(name) {
                    passed.push(*name);
                }
            }
        });
    }
    let mut columns = Vec::new();
    for name in &passed {
        let untyped = match citation_column_type(kb, *name, column_types, bound_types, base) {
            Some(ty) => {
                let ty = walk_type_deep_value(kb, &edge.subst, &ty);
                resolved_var(kb, &ty).is_some() || occurs_in_view(kb, free, &ty)
            }
            None => true,
        };
        if untyped {
            columns.push(*name);
        }
    }
    // 077 S3b.6b+ — a goal with no bracket on a relation of a sort that encloses the cited clause
    // stands at the clause's instance (`rule_goal_routes::sibling_param_at`): where no head column
    // of the clause reaches the parameter, it is the clause's own, at what this citation writes
    // for it, and the clause takes its `SortDomain` there implicitly. `Wrap[T = Colour].counted`
    // over `rule counted(1) :- dom(?w)` in `sort Wrap[T]` reads `dom` at `Colour`. A citation that
    // writes nothing for it is refused by its route ([`domain_type_citation_route`]).
    if columns.is_empty()
        && call_recv_type_of(goal).is_none()
        && sort_encloses(kb, kb.rule_domain(rid), param)
    {
        if let Some(canonical) = type_param_global_var(kb, param) {
            let at = walk_type_deep_value(kb, base, &Value::Var(Var::Global(canonical)));
            let mut edge = edge;
            edge.subst.bind_value(kb, free, at);
            refuse_goals_left_free(kb, &edge, path, misfits);
            return;
        }
    }
    // The parameter stands at a parameter of the cited sort this citation fixes nothing for —
    // it writes nothing, or a type that names the parameter itself ([`subst_with_unopened`]) —
    // where the citation is refused for that already (`CarriedMisfit::Unfixed`, the route of the
    // implicit `SortDomain` read the cited clause takes there: [`domain_type_citation_route`]).
    // `Fwd.go` over `rule go(?t) :- vals(?t, ?x), Wrap[T = A].el(?x)` is refused for `Fwd`'s `A`,
    // and `Wrap`'s `T`, at `A` (met with `?x`'s type), says nothing more: one fault, one refusal.
    let at_unfixed_param = pending.unopened.iter().any(|u| {
        if base.resolve_as_value(u.canonical).is_some() {
            return false;
        }
        let at = walk_type_deep_value(kb, &edge.subst, &Value::Var(Var::Global(u.canonical)));
        resolved_var(kb, &at) == Some(free)
            && kb.type_param_of_canonical_var(u.canonical).is_some_and(|at_param| {
                misfits
                    .iter()
                    .any(|m| matches!(m, CarriedMisfit::Unfixed { param, .. } if *param == at_param))
            })
    });
    if at_unfixed_param {
        return;
    }
    // One refusal per goal relation and parameter: another goal of the clause, or another
    // clause, meeting it says nothing more.
    let said = misfits.iter().any(|m| {
        matches!(m, CarriedMisfit::UnfixedAtGoal { clause_relation, callee: c, param: p, .. }
            if *clause_relation == pending.relation && *c == callee && *p == param)
    });
    if !said {
        misfits.push(CarriedMisfit::UnfixedAtGoal {
            clause_relation: pending.relation,
            callee,
            sort,
            param,
            columns,
        });
    }
}

/// WI-20261102-ATVC1 — the routes a BRACKETED rule-body goal gives its callee at load —
/// `Wrap[T = Int64].el(?x)`. The bracket fixes the instance and a rule body has no caller
/// frame, so each route is a construction or none, as the same citation written in an
/// operation that holds no `requires` would get. What the edge refuses is in `misfits`; a goal
/// no citation could be made of is refused with why, since its bracket would be read by no one.
///
/// An argument the bracket does not fit is the clause typing's to refuse, a query's goal's as a
/// clause's ([`goal_edge_citation`]).
pub(super) fn bracketed_goal_routes(
    kb: &mut KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
    callee: Symbol,
    misfits: &mut Vec<CarriedMisfit>,
) -> Result<(SmallVec<[Option<TermId>; 2]>, Vec<CitedParam>), TypeError> {
    if let Some(params) = entity_goal_params(kb, goal, callee) {
        return Ok((SmallVec::new(), params));
    }
    // A parameter the bracket leaves free is not refused here: a rule body's goal owes its
    // callee nothing at load, and the callee derives what no route gives.
    let edge = rule_goal_edge(kb, goal, callee)?;
    let params = cited_param_values(kb, &edge);
    Ok((citation_requirement_routes(kb, &edge, misfits), params))
}

/// What a rule-body goal of `callee` with no bracket fixes each parameter of `callee`'s sort to
/// ([`cited_param_values`]): an argument at a column typed with it, else the parameter's
/// default. The refusal where the goal cannot be read as a citation of `callee`.
pub(super) fn goal_sort_param_values(
    kb: &mut KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
    callee: Symbol,
) -> Result<Vec<CitedParam>, TypeError> {
    if let Some(params) = entity_goal_params(kb, goal, callee) {
        return Ok(params);
    }
    let parametric = impl_parent_sort_of_op(kb, callee)
        .is_some_and(|owner| !sort_type_params_as_pairs(kb, owner).is_empty());
    if !parametric {
        return Ok(Vec::new());
    }
    let edge = rule_goal_edge(kb, goal, callee)?;
    Ok(cited_param_values(kb, &edge))
}

/// What a goal of an entity fixes the parameters of the entity's sort to: the types that it selects
/// the entity's facts by ([`entity_params_at_goal`]), else its bracket. `None` for a relation, whose
/// columns say it.
fn entity_goal_params(kb: &mut KnowledgeBase, goal: &Rc<NodeOccurrence>, callee: Symbol) -> Option<Vec<CitedParam>> {
    let sort = kb.is_entity_constructor(callee).then(|| kb.sort_of_constructor(callee))??;
    let found = entity_params_at_goal(kb, goal, callee);
    let bracket = call_recv_type_of(goal).cloned();
    let params = sort_type_params_as_pairs(kb, sort);
    let cited = params.iter().filter_map(|&(param, var)| {
        let Term::Var(Var::Global(canonical)) = kb.get_term(var) else { return None };
        let canonical = *canonical;
        let written = found.iter().find(|(p, _)| *p == param).map(|(_, at)| at.clone()).or_else(|| {
            bracket.as_ref()?.named_field(kb, short_name_of(kb.local_name_of(param))).map(|v| v.to_value())
        });
        Some(CitedParam { param, canonical, written })
    });
    Some(cited.collect())
}

/// A rule-body goal of `callee` read as a citation of it ([`goal_edge_citation`]): a rule body
/// has no caller frame, and an argument is at its literal's sort or the type inferred for it.
fn rule_goal_edge(
    kb: &mut KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
    callee: Symbol,
) -> Result<PendingCitationRoutes, TypeError> {
    // A construction written in the goal is at its arguments' types (`pr(a: 4, b: 5)` at
    // `Pair2[T = Int64, U = Int64]`), as the goal's guard routes read it.
    let arg_type = |kb: &mut KnowledgeBase, arg: &Rc<NodeOccurrence>| match arg.as_expr() {
        Some(Expr::Const(lit)) => Some(literal_sort(kb, lit)),
        _ => construction_type_at_goal(kb, arg).or_else(|| arg.inferred_type()),
    };
    let (edge, _) = goal_edge_citation(
        kb,
        goal,
        callee,
        arg_type,
        &Substitution::new(),
        DictChain::empty(),
        Vec::new(),
    )?;
    Ok(edge)
}

/// WI-20261102-ATVC1 — a rule-body GOAL of `callee` read as a citation of it: the relation's
/// columns opened for this goal and seeded from the goal's bracket, as an operation body's
/// citation is ([`open_citation_params`], [`seed_citation_params`]), each argument's column
/// bound to the type `arg_type` gives it, and the caller's frame `chain` and σ `base` — the
/// citing operation's, for a goal reached from one. The refusal where the relation has no
/// column interface a citation could read, the bracket names another sort, or the goal's
/// arguments do not align to its columns. Beside the edge, the first parameter of the callee's
/// sort that the bracket and the arguments leave free, with the variable it stands at.
///
/// An argument the goal's bracket does not fit is refused by the clause typing, which reads the
/// bracket on every parameter its relation declares ([`rule_goal_columns_at_goal`]), once — a
/// query's goal's as a clause's since 077 S3.5c item 6, a query typed as a rule body is. It
/// was refused here for a query's goal before, where a guard bounds the parameter, no typing
/// reading a query's arguments then; MEASURED, once item 6 typed them both refused it, twice
/// (`wi_j9ssg_…::a_querys_bracket_refuses_an_argument_it_does_not_fit`).
#[allow(clippy::too_many_arguments)]
fn goal_edge_citation(
    kb: &mut KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
    callee: Symbol,
    mut arg_type: impl FnMut(&mut KnowledgeBase, &Rc<NodeOccurrence>) -> Option<Value>,
    base: &Substitution,
    chain: DictChain,
    param_rigids: Vec<(VarId, TermId)>,
) -> Result<(PendingCitationRoutes, Option<(Symbol, Symbol, VarId)>), TypeError> {
    let Some(Expr::Apply {
        pos_args,
        named_args,
        ..
    }) = goal.as_expr()
    else {
        unreachable!("a goal a marker carries is an application");
    };
    let span = Some(goal.span.span);
    let (mut columns, declared) = relation_columns_and_params(kb, callee, span, true)?;
    let opened = open_citation_params(kb, callee, &mut columns);
    // A rule body has no rigids and no enclosing instance: its bracket values are types as
    // written.
    let env = TypingEnv::empty();
    let mut subst = Substitution::with_parent(base.clone());
    if let Some((owner, params)) = &opened {
        seed_citation_params(kb, &mut subst, goal, callee, span, *owner, params, &env)?;
    }
    // 060.1 §2 — the goal's own bracket on what the relation declares.
    // On a relation that declares nothing the bracket is refused where it is written
    // (`refuse_unread_brackets`), once.
    let bracketed = call_type_args_of(goal).is_some() && relation_declares_type_params(kb, callee);
    let selections = if bracketed {
        seed_rule_citation_bracket(kb, &mut subst, &env, goal, callee, &declared, span)?
    } else {
        Vec::new()
    };
    let unopened = unopened_citation_params(kb, goal, callee, opened.as_ref(), &env);
    let mut seen: HashSet<Symbol> = HashSet::new();
    let names: Vec<Symbol> = columns.iter().map(|c| c.name).filter(|n| seen.insert(*n)).collect();
    let keys: Vec<Symbol> = named_args.iter().map(|(k, _)| *k).collect();
    let bound = resolve_relation_arg_columns(&names, pos_args.len(), &keys).map_err(|e| {
        TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::rule(callee, RuleField::Whole),
            expected: "a goal whose arguments bind the relation's columns".to_string(),
            actual: format!("{} (relation `{}`)", e.message(kb), kb.qualified_name_of(callee)),
        }
    })?;
    let args: Vec<Rc<NodeOccurrence>> = pos_args
        .iter()
        .chain(named_args.iter().map(|(_, a)| a))
        .cloned()
        .collect();
    let mut bound_types: Vec<(Symbol, Value)> = Vec::with_capacity(bound.len());
    for (name, arg) in bound.iter().zip(&args) {
        let Some(ty) = arg_type(kb, arg) else {
            continue;
        };
        // The argument's type MET with its column's: a clause's variable is typed by what it is
        // given and by where it goes, and the column may know more — the bracket's instance, a
        // tie to another column. Unified both ways, so a variable of either side reads the
        // other's. An argument that does not unify with its column matches no solution of it
        // (`Wrap[T = Int64].el("a")`), and the column's own type stands: a column's type is a
        // data sort's or a variable's, and no other type is a subtype of a data sort. One the
        // goal's bracket put at another type is refused by the clause typing, a query's as a
        // clause's (077 S3.5c item 6), which reads the bracket on every parameter the relation
        // declares ([`rule_goal_columns_at_goal`]). MEASURED: a clause's was refused here too before 077
        // S3.1, for a guarded parameter, and before 060.1 §9 item 2 for any — `tag[T =
        // Int64](?x), ?x <=> wrap(v: "s")` was refused twice.
        let ty = match columns.iter().find(|c| c.name == *name && !c.some) {
            Some(col) => {
                let Some((met_subst, met)) = met_with_column(kb, &subst, &col.ty, &ty) else {
                    continue;
                };
                subst = met_subst;
                met
            }
            None => ty,
        };
        // A bare variable says nothing of the column ([`ClauseTypes::at_citation`]'s rule).
        if resolved_var(kb, &ty).is_some() {
            continue;
        }
        bound_types.push((*name, ty));
    }
    let unfixed = opened.as_ref().and_then(|(owner, params)| {
        params.iter().find_map(|p| {
            let var_term = kb.alloc(Term::Var(Var::Global(p.var)));
            resolved_var(kb, &walk_view(kb, &subst, &TermIdView(var_term)))
                .map(|free| (*owner, p.param, free))
        })
    });
    let column_types: Vec<(Symbol, Value)> = columns.iter().map(|c| (c.name, c.ty.clone())).collect();
    let edge = PendingCitationRoutes {
        occ: Rc::clone(goal),
        relation: callee,
        column_types,
        bound_types,
        subst,
        chain,
        param_rigids,
        opened: opened.map(|(_, params)| params).unwrap_or_default(),
        unopened,
        declared,
        selections,
        from: CitedFrom::RuleGoal,
    };
    Ok((edge, unfixed))
}

/// Proposal 077 S3.3 (060.1 §9 items 4 and 6) — what a citation passes the parameter read of the
/// cited clause at its type variable `p`: the variable's `SortDomain` at the type the citation
/// fixes it to (`carrier_subst`: the clause's bounds pinned at the citation's column types), laid
/// out as [`domain_dictionary_over`] lays a dictionary out. Each part of that type:
///
///   * a GROUND part, as a concrete type's. In an operation's body through [`sort_domain_route`]:
///     eval builds the route and takes no type where a dictionary goes, so a ground part with no
///     domain passes nothing. In a rule body's citation through [`concrete_domain_or_type`]: the
///     type itself where no domain is built, which the fill reads as its conformance check.
///   * a part at the citing operation's own TYPE PARAMETER, through [`sort_domain_route`]: from
///     the operation's `requires SortDomain[T = X]` where it holds one (060.1 §8.23 asks it of
///     the operation).
///   * in an operation's body, a part the citation leaves OPEN, as WI-857's absence: the argument
///     is at every instance of it (060.1 §8.20), S2 having refused any other open part. A
///     rule-body goal's open part is left to its routing (`rule_goal_routes::domain_param_route`),
///     which reads the caller's own there.
///
/// 077 S3.5d (060.1 §9 item 5, §8.23) — in an operation's body, a part at a type of the
/// operation's own that holds no `SortDomain` is refused ([`CarriedMisfit::UnheldDomain`]): its
/// type parameter, its sort's, a projection of its argument (`x.T`). No caller of the operation
/// can pass the column's read, and a relation reads no type off a value (§9). So is a part two of
/// the operation's requirements hold under two names, which the citation says neither of.
///
/// `None` — unrouted, the column's fill reading its bound as the clause fixed it, and faulting
/// where it is still open (S3.5e; it read the type off the value before) — where nothing at the
/// citation fixes the variable, or a part of a compound has no dictionary to pass.
///
/// Proposal 077.1 — `want` is the spec the read is of ([`domain_param_read_member`]).
#[allow(clippy::too_many_arguments)]
fn domain_param_citation_route(
    kb: &mut KnowledgeBase,
    pending: &PendingCitationRoutes,
    rid: crate::kb::RuleId,
    p: u32,
    want: crate::kb::fill_derive::DomainMember,
    written_test: bool,
    fresh: &[VarId],
    carrier_subst: &Substitution,
    misfits: &mut Vec<CarriedMisfit>,
) -> Option<TermId> {
    if carrier_subst.is_contradiction() {
        return None;
    }
    let Some(at) = carrier_subst.resolve_as_value(*fresh.get(p as usize)?).cloned() else {
        // 077 S3b — a parameter of the clause's sort that no column carries, which a written
        // `SortDomain[T = A].check(?x, [], ?)` took into its frame (`block_members::
        // lower_parameter_domain_goal`): a citation that writes nothing for it is refused, as for
        // the implicit read ([`domain_type_citation_route`]). MEASURED before (2026-12-19):
        // `Fwd.go` from an operation, over `rule go(?t) :- vals(?t, ?x), SortDomain[T =
        // A].check(?x, [], ?), Wrap[T = A].el(?x)`, was refused for `Wrap`'s `T` at `el`'s goal, the
        // fault being `Fwd`'s `A`, which the citation writes nothing for.
        if let Some(param) = callee_sort_param_at(kb, rid, p).filter(|_| !a_column_names_slot(kb, rid, p)) {
            if cited_param_written(&cited_param_values(kb, pending), param).is_none() {
                misfits.push(CarriedMisfit::Unfixed {
                    param,
                    sort: kb.rule_domain(rid),
                });
            }
        }
        return None;
    };
    let at = walk_type_deep_value(kb, carrier_subst, &at);
    domain_route_at(kb, pending, at, want, written_test, &|kb| every_instance_slot(kb, rid, p), misfits)
}

/// Proposal 077 S3b.6b+ — what a citation passes clause `rid`'s IMPLICIT `SortDomain` read at
/// `tau`, a type in the clause's frame ([`REQUIREMENT_DOMAIN_TYPE_LABEL`]): the `SortDomain` of
/// `tau` at the types the citation fixes its variables to — `carrier_subst`, the clause's typed
/// heads pinned at the citation's column types and its sort's parameters at what the citation
/// writes for them — routed as a typed column's parameter read is ([`domain_route_at`]).
/// `Fwd[A = Int64].go(?t)` passes `go`'s read at `Marker[T = A]` the dictionary of `Marker[T =
/// Int64]`. A parameter of the clause's sort the citation fixes nothing for is refused
/// ([`CarriedMisfit::Unfixed`]): the read is at no type. One it fixes at a variable of a citing
/// clause (`Fwd[A = B].go(?t)` in a rule of `sort Outer` with `B`) is that clause's to pass, from
/// what it holds (`rule_goal_routes`' routing of the goal): `None` here.
#[allow(clippy::too_many_arguments)]
fn domain_type_citation_route(
    kb: &mut KnowledgeBase,
    pending: &PendingCitationRoutes,
    rid: crate::kb::RuleId,
    tau: &Value,
    want: crate::kb::fill_derive::DomainMember,
    written_test: bool,
    fresh: &[VarId],
    carrier_subst: &Substitution,
    misfits: &mut Vec<CarriedMisfit>,
) -> Option<TermId> {
    if carrier_subst.is_contradiction() {
        return None;
    }
    let cited = cited_param_values(kb, pending);
    for d in debruijn_vars(kb, tau.expect_term()) {
        let Some(&var) = fresh.get(d as usize) else {
            return None;
        };
        if carrier_subst.resolve_as_value(var).is_some() {
            continue;
        }
        if let Some(param) = callee_sort_param_at(kb, rid, d) {
            if cited_param_written(&cited, param).is_none() {
                misfits.push(CarriedMisfit::Unfixed {
                    param,
                    sort: kb.rule_domain(rid),
                });
            }
            return None;
        }
    }
    let (opened, _) = crate::kb::node_occurrence::open_value_type(kb, tau, fresh);
    let at = walk_type_deep_value(kb, carrier_subst, &opened);
    let open = |kb: &mut KnowledgeBase| EveryInstanceOf::Type(type_display_name_value(kb, tau));
    domain_route_at(kb, pending, at, want, written_test, &open, misfits)
}

/// The route of a `SortDomain` read a citation fixes at the type `at` — a typed column's
/// parameter read ([`domain_param_citation_route`]) or a rule's implicit read
/// ([`domain_type_citation_route`]) — laid out as [`domain_dictionary_over`] lays a dictionary
/// out, each part as [`domain_param_citation_route`] says. `open` says what the read is of, as a
/// refusal names it where the argument is at every instance of the type: asked only then.
fn domain_route_at(
    kb: &mut KnowledgeBase,
    pending: &PendingCitationRoutes,
    at: Value,
    want: crate::kb::fill_derive::DomainMember,
    // The read is of a test that the cited clause writes (`rule_goal_routes::is_written_test`).
    written_test: bool,
    open: &dyn Fn(&mut KnowledgeBase) -> EveryInstanceOf,
    misfits: &mut Vec<CarriedMisfit>,
) -> Option<TermId> {
    // The typer's mark for a type it could not infer (`[]` is `List[T = ??T]`, `ok(value: "s")`
    // a `Result` at `E = ??_`) is open: the argument is at every instance of it.
    let at = open_literal_type_vars(kb, &at);
    let at = crate::kb::node_occurrence::value_to_term(kb, &at).ok()?;
    want.spec(kb)?;
    let syms = ProjectionSyms::resolve(kb)?;
    let (chain, param_rigids, subst) = (&pending.chain, pending.param_rigids.as_slice(), &pending.subst);
    let in_operation = pending.from.is_body();
    // Proposal 077.1 §6 — a type whose sort requires what nothing here provides has no `fill` to
    // pass. A rule's goal is refused where it is routed (`rule_goal_routes::unmet_at_goal`).
    if in_operation {
        if let Some(unmet) = unmet_at_operation(kb, at, chain, param_rigids, subst) {
            let owes = unmet.open.then(|| "the operation does not hold it: write it in the operation's `requires`");
            let why = unmet_why(&unmet, owes);
            misfits.push(CarriedMisfit::Unprovided {
                requirement: unmet.requirement,
                owner: unmet.sort,
                why,
            });
            return None;
        }
    }
    let (mut at_rigid, mut at_ground) = (Vec::new(), Vec::new());
    // The first part at a type of the operation's own that nothing it holds reaches.
    let unheld: std::cell::RefCell<Option<UnheldAt>> = std::cell::RefCell::new(None);
    // WI-20261216-N0XG2 — a part the argument is at every instance of: refused, not passed.
    let every_instance = std::cell::Cell::new(false);
    // Each part is asked as the spec its place in the dictionary holds: a `SortDomain` that the
    // operation requires gives a part's `SortDomainFill` by the slot that holds it, which eval
    // reads (`requirement_at_sort`). The form a rule's goal has for that, `__domain_fill`, eval
    // does not.
    let built = domain_dictionary_at(
        kb,
        &syms,
        want,
        at,
        &mut |kb, v, asked| match v {
            Var::Rigid(_) => {
                let rigid = Value::term(kb.alloc(Term::Var(v)));
                let spec = asked.spec(kb)?;
                let route = sort_domain_route(kb, chain, param_rigids, subst, spec, &rigid, &syms, &mut at_rigid);
                if route.is_none() && in_operation {
                    unheld.borrow_mut().get_or_insert_with(|| unheld_rigid(kb, pending, v));
                }
                route
            }
            Var::Global(_) if in_operation => {
                every_instance.set(true);
                None
            }
            _ => None,
        },
        // An operation's route is a dictionary eval builds, as its column read's is: a ground
        // part with no domain to build passes nothing. A rule-body goal's is a value the fill
        // reads, which may be the type itself (`concrete_domain_or_type`).
        &mut |kb, ty, asked| {
            if in_operation {
                let spec = asked.spec(kb)?;
                let route =
                    sort_domain_route(kb, chain, param_rigids, subst, spec, &Value::term(ty), &syms, &mut at_ground);
                if route.is_none() && value_contains_projection(kb, &Value::term(ty)) {
                    unheld
                        .borrow_mut()
                        .get_or_insert_with(|| UnheldAt::Projection(type_display_name(kb, ty)));
                }
                route
            } else {
                let dict = concrete_domain_or_type(kb, ty, want)?;
                domain_evidence_as(kb, dict, want, asked)
            }
        },
    );
    if every_instance.get() {
        misfits.push(CarriedMisfit::EveryInstance { open: open(kb) });
        return None;
    }
    let built = built.filter(|_| at_rigid.is_empty() && at_ground.is_empty());
    // Proposal 077.1 §4 — a clause that WRITES a test is called at no type that provides no
    // `SortDomain`: nothing is passed in its place.
    if written_test && passes_as_itself(kb, at) && !built.is_some_and(|b| b != at) {
        if let Some(why) = no_sort_domain_at(kb, at) {
            misfits.push(CarriedMisfit::Unprovided {
                requirement: format!("SortDomain[{}]", type_display_name(kb, at)),
                owner: pending.relation,
                why,
            });
            return None;
        }
    }
    // 077 S3.5b — at a WHOLE closed type with no domain to build (a sort no `SortDomain`
    // provision covers, a function type), the type itself, as a rule goal passes it: eval passes
    // it as it is ([`passed_type_of_route`]), and the clause binds its variable to it when it
    // opens. A part of a compound with none passes nothing, as a rule goal's does. Not a type
    // that holds a projection: `x.T` in `op4(x: List, …)` names the element type of the
    // operation's argument, which no closed type says (MEASURED: passed, it was bound as written,
    // and `my_rule(x)`'s column refused `[a(), b()]` against it).
    if built.is_none() && in_operation && passes_as_itself(kb, at) {
        return Some(passed_type_route(kb, at));
    }
    if let (None, CitedFrom::Body { citing, .. }) = (built, pending.from) {
        if at_rigid.is_empty() && at_ground.is_empty() {
            if let Some(at) = unheld.into_inner() {
                misfits.push(CarriedMisfit::UnheldDomain { citing, at, want });
            }
        } else {
            misfits.append(&mut at_rigid);
            misfits.append(&mut at_ground);
        }
    }
    built
}

/// 077 S3.5d — what rigid `v` of an operation body's typing is to the operation, as a
/// requirement names it: its sort's parameter or its own, by the body's `param_rigids`. A sort's
/// parameter is named by its declaration: the variable the bridge holds for it is not.
fn unheld_rigid(kb: &KnowledgeBase, pending: &PendingCitationRoutes, v: Var) -> UnheldAt {
    let CitedFrom::Body { citing, sort_rigids, .. } = pending.from else {
        unreachable!("a rigid is held to the operation's requirements in an operation's body alone")
    };
    let rigid_name = || match v.as_rigid() {
        Some(id) => kb.local_name_of(id.name()).to_string(),
        None => unreachable!("a rigid's part is read at a rigid"),
    };
    let Some(i) = pending
        .param_rigids
        .iter()
        .position(|(_, t)| matches!(kb.get_term(*t), Term::Var(w) if *w == v))
    else {
        return UnheldAt::Rigid(rigid_name());
    };
    let param = pending.param_rigids[i].0;
    if i >= sort_rigids {
        return UnheldAt::OwnParam(kb.local_name_of(param.name()).to_string());
    }
    let declared = citing.and_then(|op| impl_parent_of_op(kb, op)).and_then(|sort| {
        sort_type_params_as_pairs(kb, sort)
            .iter()
            .find(|(_, t)| matches!(kb.get_term(*t), Term::Var(Var::Global(g)) if *g == param))
            .map(|(name, _)| kb.local_name_of(*name).to_string())
    });
    UnheldAt::SortParam(declared.unwrap_or_else(rigid_name))
}

/// 077 S3.5b — can a citation pass `ty` itself where it builds no dictionary at it: a type with no
/// variable, no slot left open and no projection, which names one type wherever it is read.
pub(super) fn passes_as_itself(kb: &mut KnowledgeBase, ty: TermId) -> bool {
    let ty = Value::term(ty);
    instance_is_concrete(kb, &ty) && !value_contains_projection(kb, &ty)
}

/// 077 S3.5b — the functor of the route an operation's citation passes a parameter read where
/// it fixes the parameter at a whole type with no domain to build: `__passed_type(T)`, which
/// eval passes as the type `T` ([`passed_type_of_route`]). A route is otherwise a requirement
/// chain eval builds a dictionary from, and a type is no chain.
pub(crate) const PASSED_TYPE_FUNCTOR: &str = "__passed_type";

/// The route `__passed_type(ty)` ([`PASSED_TYPE_FUNCTOR`]).
fn passed_type_route(kb: &mut KnowledgeBase, ty: TermId) -> TermId {
    let functor = kb.intern(PASSED_TYPE_FUNCTOR);
    kb.alloc(Term::Fn {
        functor,
        pos_args: SmallVec::from_elem(ty, 1),
        named_args: SmallVec::new(),
    })
}

/// The type a citation's route `route` passes as it is ([`PASSED_TYPE_FUNCTOR`]), or `None` for a
/// route eval builds a dictionary from.
pub(crate) fn passed_type_of_route(kb: &KnowledgeBase, route: TermId) -> Option<TermId> {
    let functor = kb.symbols.lookup(PASSED_TYPE_FUNCTOR)?;
    match kb.get_term(route) {
        Term::Fn {
            functor: f,
            pos_args,
            named_args,
        } if *f == functor => match (pos_args.as_slice(), named_args.is_empty()) {
            ([ty], true) => Some(*ty),
            _ => unreachable!("a `{PASSED_TYPE_FUNCTOR}` route holds its one type, as `passed_type_route` builds it"),
        },
        _ => None,
    }
}

/// One read's route for [`citation_requirement_routes`] — `pos_args` is the read's
/// `[spec, op, witness…]`, and `named_args` carries a SLOT read's `slot: k`.
#[allow(clippy::too_many_arguments)]
fn route_requirement_read(
    kb: &mut KnowledgeBase,
    pending: &PendingCitationRoutes,
    rid: crate::kb::RuleId,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    slots: &[(SlotKey, Symbol, u32)],
    fresh: &[VarId],
    carrier_subst: &Substitution,
    clause_types: Option<&ClauseTypes>,
    misfits: &mut Vec<CarriedMisfit>,
) -> Option<TermId> {
    let (chain, param_rigids, subst) =
        (&pending.chain, pending.param_rigids.as_slice(), &pending.subst);
    let (column_types, bound_types) =
        (pending.column_types.as_slice(), pending.bound_types.as_slice());
    let spec_sort = sort_functor_of_view(kb, &Value::Node(pos_args[0].clone()))?;
    if named_args
        .iter()
        .any(|(k, _)| kb.local_name_of(*k) == PROVIDER_CARRIER_TYPE_LABEL)
    {
        if carrier_subst.is_contradiction() {
            return None;
        }
        let Some(Expr::Spliced(Value::Term { id, .. })) = pos_args[0].as_expr() else {
            return None;
        };
        let instance = kb.term_from_debruijn(*id, fresh);
        let instance = walk_type_deep_value(kb, carrier_subst, &Value::term(instance));
        // An element at a parameter of the sort the clause is written in is what the citation
        // fixes for it, as for the sort's own requirement: `Box[P = Bool].g(…)` reads `g`'s
        // `Sp[C = A, P = P]` at `P = Bool`.
        let params = cited_param_values(kb, pending);
        let (instance, unfixed) =
            cited_sort_params(kb, &params, rid, fresh, carrier_subst, &instance);
        if let Some(param) = unfixed {
            misfits.push(CarriedMisfit::Unfixed {
                param,
                sort: kb.rule_domain(rid),
            });
            return None;
        }
        let bracket = requirement_bracket(kb, &instance);
        // The provider the citation's bracket selects for the requirement this guard states
        // (060.1 §2): nothing else is asked for it.
        // A guard under a name is selected by its name, one with none by its spec's (§8.6).
        let name = named_args
            .iter()
            .find(|(k, _)| kb.local_name_of(*k) == REQUIREMENT_OUT_LABEL)
            .and_then(|(_, out)| match out.as_expr() {
                Some(Expr::Var(Var::DeBruijn(d))) => Some(*d),
                _ => None,
            })
            .and_then(|d| {
                kb.rule_provider_requirements(rid)
                    .iter()
                    .find(|r| r.dictionary == d)
                    .and_then(|r| r.name)
            });
        let selected = pending
            .selections
            .iter()
            .find(|s| {
                same_sort_canonical(kb, s.spec_sort, spec_sort)
                    && match (name, s.slot) {
                        (Some(n), SelectedSlot::Named(b)) => kb.local_name_of(n) == kb.local_name_of(b),
                        (None, SelectedSlot::Unnamed) => true,
                        _ => false,
                    }
            })
            .cloned();
        if let Some(selection) = selected {
            let demand = RequiresEntry {
                required_sort: spec_sort,
                spec: instance.clone(),
                supply: SupplySource::Required,
                binder: None,
            };
            if selection.enclosing().is_some() {
                let sigma = SigmaCtx {
                    subst,
                    param_rigids,
                };
                let syms = ProjectionSyms::resolve(kb)?;
                return match forward_by_name(kb, &demand, chain, &syms, Some(&sigma), Some(&selection)) {
                    NamedForward::Forward(route) => Some(route),
                    NamedForward::Refused(why) => {
                        misfits.push(CarriedMisfit::Unprovided {
                            requirement: render_requires_entry(kb, &demand),
                            owner: pending.relation,
                            why,
                        });
                        None
                    }
                    NamedForward::Unsaid => unreachable!("a selection of a requirement's name says it"),
                };
            }
            let Some(Expr::Var(Var::DeBruijn(d))) = pos_args.get(2)?.as_expr() else {
                return None;
            };
            // The witness provides the spec at a type: one the citation does not fix is refused,
            // where the read would otherwise derive its own.
            let Some(carrier) = carrier_subst.resolve_as_value(*fresh.get(*d as usize)?).cloned() else {
                misfits.push(CarriedMisfit::Unprovided {
                    requirement: render_requires_entry(kb, &demand),
                    owner: pending.relation,
                    why: format!(
                        "the bracket selects `{}` for it, and nothing at the citation fixes the \
                         type it is at — bind the parameter in the bracket or pass an argument \
                         at it",
                        kb.local_name_of(selection.provider.symbol()),
                    ),
                });
                return None;
            };
            let built = anchor_sort_goal(kb, spec_sort, &[carrier], &bracket.written)?;
            return match resolve_at_caller(kb, chain, param_rigids, subst, &built.goal, Some(&selection)) {
                ResolutionResult::Resolved(tree) => emit_route(kb, chain, &tree, misfits),
                _ => {
                    misfits.push(CarriedMisfit::NotAnswered {
                        witness: selection.provider.symbol(),
                        spec: spec_sort,
                    });
                    None
                }
            };
        }
        // Omitted companion elements impose no restriction. Forward a uniquely
        // covering caller slot using the existing sigma-precise requirement
        // cover, rather than inventing rigid defaults for those elements.
        let demand = RequiresEntry {
            required_sort: spec_sort,
            spec: instance.clone(),
            supply: SupplySource::Required,
            binder: None,
        };
        let sigma = SigmaCtx {
            subst,
            param_rigids,
        };
        // At a concrete carrier the requirement is built from the provisions (060.1 §1), as an
        // operation's call at a concrete type is: `ordPr(q)` with `q: Pr[T = Int64]` inside an
        // operation holding `WeakOrd[T = A]` reads `Int64`'s own, not the caller's.
        let at_concrete = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(spec_sort))
            .and_then(|key| spec_binding_value(kb, &instance, kb.local_name_of(key)))
            .is_some_and(|carrier| instance_is_concrete(kb, &carrier));
        // An element the citation writes at a type parameter of the citing body (`Box[P =
        // X].g(…)` in `kr[X]`) selects the caller's instance, which its `requires` supplies.
        let at_concrete = at_concrete && !value_contains_rigid(kb, &instance);
        let covering: Vec<_> = if at_concrete {
            Vec::new()
        } else {
            chain
                .entries()
                .iter()
                .enumerate()
                .filter_map(|(i, entry)| entries_cover(kb, entry, &demand, Some(&sigma)).then_some(i))
                .collect()
        };
        if let [index] = covering.as_slice() {
            let syms = ProjectionSyms::resolve(kb)?;
            let tree = ResolvedRequiresNode::FromScope {
                scope_index: *index,
                spec_sort,
                projection: SmallVec::new(),
            };
            return emit_tree_as_projection(kb, chain, &tree, &syms);
        }
        let Some(Expr::Var(Var::DeBruijn(d))) = pos_args.get(2)?.as_expr() else {
            return None;
        };
        // Proposal 073 §6.2 — a carrier the citation leaves open is a requirement no caller
        // passes: refused here, as a rule body's goal at such a type is at load. The read would
        // otherwise find its dictionary from the value when the goal runs.
        let Some(carrier) = carrier_subst.resolve_as_value(*fresh.get(*d as usize)?).cloned() else {
            if pending.from.is_body() {
                misfits.push(open_at_citation(render_requires_entry(kb, &demand), pending.relation));
            }
            return None;
        };
        let built = anchor_sort_goal(kb, spec_sort, &[carrier], &bracket.written)?;
        let owner = Some(kb.rule_domain(rid));
        let open = pending.from.is_body();
        return resolve_route(kb, chain, param_rigids, subst, &built.goal, owner, open, misfits);
    }
    let op_functor = occ_head_symbol(&pos_args[1])?;
    // A read for a call with no argument at its spec's carrier, in a clause whose sort requires
    // the spec: its instance is that requirement at the types the citation fixes the sort's
    // parameters to, through the clause's typed heads — `Builds.fromList([…])` in `sort Sat[C]
    // requires Builds[C = C]`, cited at `Sat[C = List[T = Bit]]`, reads `Builds[C = List[T =
    // Bit]]`. No witness could say it: what the call is given carries nothing at the carrier.
    if !is_anchor_form(kb, spec_sort, op_functor) && !op_has_spec_carrier_param(kb, op_functor, spec_sort) {
        // A citation is typed outside a rule body only, where a requirement it cannot supply
        // is refused as a call's is (kernel-language §5.2); in a rule body the relation is a
        // subgoal and owes it nothing at load.
        match sort_requirement_route(kb, pending, rid, spec_sort, fresh, carrier_subst) {
            Some(Ok(route)) => return Some(route),
            Some(Err(misfit)) => {
                misfits.push(misfit);
                return None;
            }
            None => {}
        }
    }
    // A read for a call whose receiver is a column typed at the parameter the sort's requirement
    // of the spec is at: the call's dictionary is that requirement (060.1 §8.2), at the types the
    // citation fixes the sort's parameters to — `Conv.conv(?x, ?r)` with `?x: T` in `sort Two2`
    // with `requires Conv[A = T, B = U]`, cited at `Two2[T = Int64, U = Bool]`, reads `Conv[A =
    // Int64, B = Bool]`, which the witness's `Int64` alone leaves to two providers.
    //
    // A requirement with a name is what the argument's type fixes it to, first, as where the
    // receiver is no column: `CBox.atColumn(asc(), 1)` over `atColumn(?p: Self, ?x: T, ?c)`
    // compares by the `O` of `asc()`'s type. Asked of the requirement alone it was `Int64`'s own
    // order, whatever the argument's type named.
    if slot_read_index(kb, named_args).is_none()
        && call_read_is_the_sorts_requirement(kb, rid, spec_sort, op_functor, &pos_args[2..])
    {
        let written = requirement_bracket(kb, &Value::Node(Rc::clone(&pos_args[0]))).written;
        let carried = carried_reading(kb, chain, clause_types, spec_sort, op_functor, &pos_args[2..], &written);
        if !matches!(carried, CarriedReading::None) {
            return route_carried(kb, chain, param_rigids, subst, spec_sort, carried, misfits);
        }
        match sort_requirement_route(kb, pending, rid, spec_sort, fresh, carrier_subst) {
            Some(Ok(route)) => return Some(route),
            Some(Err(misfit)) => {
                misfits.push(misfit);
                return None;
            }
            None => {}
        }
    }
    let bracket = requirement_bracket(kb, &Value::Node(Rc::clone(&pos_args[0])));
    let mut arg_types: Vec<Value> = Vec::with_capacity(pos_args.len().saturating_sub(2));
    for witness in &pos_args[2..] {
        let var = match witness.as_expr() {
            Some(Expr::Var(Var::DeBruijn(d))) => Some(*d),
            _ => None,
        };
        let column = var.and_then(|d| {
            slots
                .iter()
                .find(|(_, _, di)| *di == d)
                .map(|(_, name, _)| *name)
        });
        let ty = match (column, var) {
            (Some(name), _) => citation_column_type(kb, name, column_types, bound_types, subst),
            (None, Some(d)) => clause_types.and_then(|c| c.witness_type(kb, d)),
            (None, None) => None,
        };
        let ty = match ty {
            Some(t) => t,
            None => {
                let name = kb.intern("witness");
                let v = kb.fresh_var(name);
                Value::term(kb.alloc(Term::Var(Var::Global(v))))
            }
        };
        arg_types.push(ty);
    }
    // WI-20260925-P7VP4 — a SLOT read is routed from its callee's own chain entry.
    if let Some(k) = slot_read_index(kb, named_args) {
        let open = pending.from.is_body();
        return op_slot_route(kb, chain, param_rigids, subst, op_functor, k, &arg_types, open, misfits);
    }
    // WI-20260925-SHED7 — a `SortDomain` read is routed from the TYPE, never by a search; a
    // `SortDomainFill` read too (proposal 077.1).
    if is_domain_spec(kb, spec_sort) {
        let ty = arg_types.first()?.clone();
        let syms = ProjectionSyms::resolve(kb)?;
        return sort_domain_route(kb, chain, param_rigids, subst, spec_sort, &ty, &syms, misfits);
    }
    let goal = read_goal_at(kb, spec_sort, op_functor, &arg_types, &bracket.written)?;
    let carried = carried_reading(kb, chain, clause_types, spec_sort, op_functor, &pos_args[2..], &bracket.written);
    match carried {
        CarriedReading::None => {
            // A read no slot of the clause's variables states is answered by the caller's
            // frame; two of the caller's parameters of one carrier answer it alike, and
            // nothing in the read says which.
            if let Some((param, binder, other)) =
                contested_cover(kb, chain, &goal, param_rigids, subst)
            {
                misfits.push(CarriedMisfit::Contested {
                    param,
                    binder,
                    other,
                });
                return None;
            }
            let owner = Some(kb.rule_domain(rid));
            let open = pending.from.is_body();
            resolve_route(kb, chain, param_rigids, subst, &goal, owner, open, misfits)
        }
        carried => route_carried(kb, chain, param_rigids, subst, spec_sort, carried, misfits),
    }
}

/// The goal a requirement read states, its witnesses at `types`.
fn read_goal_at(
    kb: &mut KnowledgeBase,
    spec_sort: Symbol,
    op_functor: Symbol,
    types: &[Value],
    written: &[(Symbol, Value)],
) -> Option<SortGoal> {
    if is_anchor_form(kb, spec_sort, op_functor) {
        anchor_sort_goal(kb, spec_sort, types, written)
    } else {
        witness_sort_goal(kb, spec_sort, op_functor, types, written)
    }
    .map(|built| built.goal)
}

/// What the citation fixes a read to through a named slot of a clause variable's type, as a call
/// reads the slot off its argument's type ([`carried_slot_reading`]).
fn carried_reading(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    clause_types: Option<&ClauseTypes>,
    spec_sort: Symbol,
    op_functor: Symbol,
    witnesses: &[Rc<NodeOccurrence>],
    written: &[(Symbol, Value)],
) -> CarriedReading {
    let Some(c) = clause_types else { return CarriedReading::None };
    let stamped: Option<Vec<Value>> = witnesses
        .iter()
        .map(|w| match w.as_expr() {
            Some(Expr::Var(Var::DeBruijn(d))) => c.stamped_type(*d),
            _ => None,
        })
        .collect();
    match stamped.and_then(|types| read_goal_at(kb, spec_sort, op_functor, &types, written)) {
        Some(stated) => carried_slot_reading(kb, chain, c, &stated),
        None => CarriedReading::None,
    }
}

/// The route of a read that a named slot answers ([`carried_reading`]).
fn route_carried(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
    subst: &Substitution,
    spec_sort: Symbol,
    carried: CarriedReading,
    misfits: &mut Vec<CarriedMisfit>,
) -> Option<TermId> {
    match carried {
        CarriedReading::None => None,
        CarriedReading::Scope(i) => emit_route(
            kb,
            chain,
            &ResolvedRequiresNode::FromScope {
                scope_index: i,
                spec_sort,
                projection: SmallVec::new(),
            },
            misfits,
        ),
        CarriedReading::Pinned(selected, slot_goal) => {
            // A witness that does not answer the slot's requirement at the citation's types
            // is refused, as the call `Box.directOf(mk())` refuses it: `mk() -> Box[T =
            // String, O = Descending]` names a witness of `WeakOrd[T = Int64]` only.
            let Some(tree) =
                resolve_against_caller(kb, chain, param_rigids, subst, &slot_goal, Some(&selected))
            else {
                misfits.push(CarriedMisfit::NotAnswered {
                    witness: selected
                        .witness()
                        .expect("a carried selection names its witness"),
                    spec: selected.spec_sort,
                });
                return None;
            };
            emit_route(kb, chain, &tree, misfits)
        }
        CarriedReading::Refused(misfit) => {
            misfits.push(misfit);
            None
        }
    }
}

/// Why a citation is refused at a requirement read of the cited clause
/// ([`route_requirement_read`]).
pub(crate) enum CarriedMisfit {
    /// A parameter of the cited sort `sort` that a read of its requirement names, no column
    /// mentions, and the citation fixes nothing for.
    Unfixed { param: Symbol, sort: Symbol },
    /// The cited sort's requirement, at the instance the citation fixes, which nothing
    /// answers (`why`, the search's account).
    Unprovided {
        requirement: String,
        owner: Symbol,
        why: String,
    },
    /// A named slot of a clause variable's type states the read, and the citation fixes it
    /// to a witness that does not answer it at the citation's types.
    NotAnswered { witness: Symbol, spec: Symbol },
    /// Two such slots state the read, and the citation fixes them to two providers:
    /// `CBox.two(asc(), desc())` over `two(?p, ?q, ?c) :- …, WeakOrd.compare(?x, ?y, ?c)`.
    TwoProviders {
        spec: Symbol,
        first: String,
        second: String,
    },
    /// The caller's frame answers the read from a parameter's slot that another unwritten
    /// slot answers alike ([`SupplySource::FromParam`]'s `contested`), and the read names
    /// neither.
    Contested {
        param: Symbol,
        binder: Symbol,
        other: (Symbol, Symbol),
    },
    /// The read is the slot `binder` of the caller's parameter `param`, which the collision
    /// screen gave no slot of its own: the frame holds `holder`'s for both, or — `None` — a
    /// requirement the caller writes answers it (the spec's collision rule, kernel-language
    /// §5.2).
    Unheld {
        param: Symbol,
        binder: Symbol,
        holder: Option<(Symbol, Symbol)>,
    },
    /// A goal of `clause_relation`'s clause reaches `callee` with the parameter `param` of
    /// `sort` free — the clause's `columns` it passes have no type and the citation gives
    /// them none. Reported at the citation, however many goals down it is met: an argument
    /// there is what would fix it.
    UnfixedAtGoal {
        clause_relation: Symbol,
        callee: Symbol,
        sort: Symbol,
        param: Symbol,
        columns: Vec<Symbol>,
    },
    /// A named requirement slot `binder` of `sort` that states the read of `spec`, which the
    /// citation writes nothing for (060.1 §8.2).
    SlotUnwritten {
        sort: Symbol,
        binder: Symbol,
        spec: Symbol,
    },
    /// The citing declaration holds two requirements under two names, `first` and `second`,
    /// that both answer a requirement of the cited clause, `requirement` of `spec`: two
    /// dictionaries, and the citation says which of them the clause takes nowhere. Reported at
    /// the citation, however many goals down it is met.
    TwoNames {
        requirement: String,
        spec: Symbol,
        first: Symbol,
        second: Symbol,
    },
    /// 077 S3.5d — an operation's citation fixes a typed column's type variable at `at`, a type
    /// of the citing operation's own, and the operation holds no `SortDomain` there: nothing
    /// passes the column's read ([`domain_param_citation_route`]). `citing` is the operation,
    /// `None` in a `const`'s body.
    /// `want`, the spec that the column reads: its `SortDomainFill` alone where it tests nothing.
    UnheldDomain {
        citing: Option<Symbol>,
        at: UnheldAt,
        want: crate::kb::fill_derive::DomainMember,
    },
    /// WI-20261216-N0XG2 — the citation's argument is at every instance of a type the cited
    /// clause reads the `SortDomain` of (`ok(value: "s")` at `Result[T = String, E = ?e]`): it
    /// holds no value of that type and nothing names it, so no dictionary is built for it.
    /// `open`, what of the clause that type is.
    EveryInstance { open: EveryInstanceOf },
    /// WI-20261216-P0R3N — the dictionary the citation would pass is refused where it is built: a
    /// provider in it supplies an operation of its spec twice (`instance_supplier_tie`), and a
    /// dictionary answers every operation of its spec (§8.7). `why`, the tie said.
    SupplierTie { why: String },
}

/// What the type an operation's citation leaves without a `SortDomain` is to the operation
/// ([`CarriedMisfit::UnheldDomain`]), with the name a requirement writes it by.
pub(crate) enum UnheldAt {
    /// The operation's own type parameter.
    OwnParam(String),
    /// A parameter of the sort the operation is declared in.
    SortParam(String),
    /// A projection of the operation's argument (`x.T`).
    Projection(String),
    /// Another rigid type of the body.
    Rigid(String),
}

/// Proposal 060 §4 — a citation that has no one type at a column where the relation's rules write
/// different types says no rule, as a goal there does. No requirement of the operation repairs it.
///
/// ```text
/// rule mix(?v: Int64) :- …      rule mix(?v: String) :- …
/// operation n() -> Int64 … = mix.takeN(5).length()
/// ```
fn rules_not_chosen(kb: &mut KnowledgeBase, pending: &PendingCitationRoutes, misfit: &CarriedMisfit) -> Option<TypeError> {
    let CarriedMisfit::UnheldDomain { at: UnheldAt::Rigid(_), .. } = misfit else { return None };
    let (slot, written) = rule_choice::column_of_different_types(kb, pending.relation)?;
    let column = match slot {
        SlotKey::Pos(i) => kb.intern(&format!("_{}", i + 1)),
        SlotKey::Named(k) => k,
    };
    Some(TypeError::RuleNotChosen {
        span: Some(pending.occ.span.span),
        relation: pending.relation,
        column,
        why: rule_choice::WhyUnchosen::NoType,
        written,
    })
}

impl UnheldAt {
    /// What the type is to the citing operation, and how a requirement writes it.
    fn said(&self) -> (String, &str) {
        match self {
            UnheldAt::OwnParam(n) => (format!("its type parameter `{n}`"), n),
            UnheldAt::SortParam(n) => (format!("its sort's parameter `{n}`"), n),
            UnheldAt::Projection(n) => (format!("`{n}`, a projection of its argument"), n),
            UnheldAt::Rigid(n) => (format!("its type `{n}`"), n),
        }
    }
}

/// What a citation reads for a requirement read off the named slots of its clause's
/// variables' types ([`carried_slot_reading`]).
enum CarriedReading {
    /// No slot states the read, or none the citation settles: the caller's frame answers it.
    None,
    /// The witness one or more slots are fixed to, and the slot's requirement at the
    /// citation's types.
    Pinned(InstanceSelection, SortGoal),
    /// The caller's own slot for the parameter the slots are fixed to (`b.O`), by index.
    Scope(usize),
    Refused(CarriedMisfit),
}

/// What the citation fixes one slot that states the read to.
enum SlotFixed {
    Witness(InstanceSelection, SortGoal),
    /// A parameter of the caller, `b` of `b.O`: its slot in the caller's frame, or — the
    /// collision screen gave it none — the slot the frame holds in its place, where that is
    /// another unwritten slot.
    Param {
        param: Symbol,
        binder: Symbol,
        slot: Result<usize, Option<(Symbol, Symbol)>>,
    },
    /// One of the caller's own type parameters (`O = P` written): its frame answers.
    Rigid(Value),
}

/// What the NAMED SLOTS of the clause variables' types say of a read, as this citation fixes
/// them, where the read `stated` — built at the clause's own typing — is the requirement a
/// slot states.
///
/// In `sort Box { sort T = ?; requires O: WeakOrd[T]; entity box(a: T, b: T) }`, `rule
/// order(?p, ?c) :- ?p <=> box(a: ?x, b: ?y), WeakOrd.compare(?x, ?y, ?c)` types `?p` as
/// `Box[T = t, O = o]` and `?x` as `t`, so the read is `WeakOrd[T = t]`, what `O` states at
/// those bindings. Cited as `Box.order(mk())` with `mk() -> Box[T = Int64, O = Ascending]`,
/// `o` is `Ascending`, and the read is answered by it, as `Box.directOf(mk())` reads the
/// slot off its argument; cited as `Box.order(b)` with the caller's `b: Box[T = A]`, `o` is
/// `b.O`, the caller's slot for `b`. A read at another type (`WeakOrd.compare(1, 5, ?c)` in
/// the same clause) is not the slot's, as in the operation-body twin.
///
/// Slots the citation fixes to two providers — two witnesses, a witness and a parameter, two
/// parameters — leave the read naming neither, and the citation is refused, as a body's read
/// two parameters of one carrier answer is (user, 2026-10-22). A slot the clause writes
/// itself, or one the citation leaves open, says nothing.
fn carried_slot_reading(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    clause_types: &ClauseTypes,
    stated: &SortGoal,
) -> CarriedReading {
    let mut fixed: Vec<SlotFixed> = Vec::new();
    // A slot that states the read and that the citation leaves open: the sort and the slot.
    let mut open: Option<(Symbol, Symbol)> = None;
    for (_, ty) in &clause_types.types {
        let TypeExtractor::Parameterized { base, bindings } = extract_type(kb, ty) else {
            continue;
        };
        let named = kb.named_requirement_slots(base).to_vec();
        if named.is_empty() {
            continue;
        }
        let entries = provider_dict_entries(kb, base, None);
        for slot in named {
            if !slot
                .spec_base
                .is_some_and(|s| same_sort_canonical(kb, s, stated.spec_sort))
            {
                continue;
            }
            let binder = kb.local_name_of(slot.binder).to_string();
            let Some((_, held)) = bindings.iter().find(|(k, _)| kb.local_name_of(*k) == binder)
            else {
                continue;
            };
            // A slot the clause's own type WRITES at a witness (`?p: Pair2[T = ?v, U = String, O
            // = Down]`) is fixed there, whatever the citation passes: the witness, read at the
            // types the citation fixes (`Down` at `T = Int64`). Any other binding that is no
            // variable of the clause's typing — the sort's own parameter, in its own rules — is
            // the frame's, as before.
            let a_variable = resolved_var(kb, held).is_some();
            let written_witness =
                !a_variable && matches!(slot_selection_of(kb, base, slot, held, SlotPinSource::Carrier), Ok(Some(_)));
            if !a_variable && !written_witness {
                continue;
            }
            let entry = named_slot_chain_entry(kb, base, &slot, &entries);
            let Some(spec) = slot_spec_at_bindings(kb, base, &entry.spec, &bindings) else {
                continue;
            };
            let Some(slot_goal) = goal_from_requires_entry(kb, &RequiresEntry { spec, ..entry })
            else {
                continue;
            };
            if !slot_states_the_read(kb, &slot_goal, stated) {
                continue;
            }
            let at = walk_type_deep_value(kb, &clause_types.subst, held);
            if let Ok(Some(selected)) =
                slot_selection_of(kb, base, slot, &at, SlotPinSource::Carrier)
            {
                let bindings = slot_goal
                    .bindings
                    .iter()
                    .map(|(k, v)| (*k, walk_type_deep_value(kb, &clause_types.subst, v)))
                    .collect();
                fixed.push(SlotFixed::Witness(
                    selected.selection,
                    SortGoal { bindings, ..slot_goal },
                ));
            } else if let TypeExtractor::ExprCarried { value, member } = extract_type(kb, &at) {
                // The caller's `b.O`: its slot for `b`, keyed by the parameter.
                let Some(param) = extract_sort_ref_sym(kb, &value) else {
                    continue;
                };
                let slot = chain
                    .entries()
                    .iter()
                    .position(|e| {
                        matches!(e.supply, SupplySource::FromParam { param: p, binder: b, .. }
                            if p == param && kb.local_name_of(b) == kb.local_name_of(member))
                    })
                    .ok_or(param);
                // The argument names the parameter, so its own slot answers even where a
                // second parameter contests it, as a call naming it does. One with no slot
                // of its own — the collision screen kept the other's — is refused, as such
                // a call is.
                let slot = slot.map_err(|p| {
                    chain.entries().iter().find_map(|e| match e.supply {
                        SupplySource::FromParam {
                            param: kept,
                            binder: kept_binder,
                            contested: Some((c, cb)),
                        } if c == p && kb.local_name_of(cb) == kb.local_name_of(member) => {
                            Some((kept, kept_binder))
                        }
                        _ => None,
                    })
                });
                fixed.push(SlotFixed::Param {
                    param,
                    binder: member,
                    slot,
                });
            } else if matches!(type_head(kb, &at), TypeHead::FlexVar(_) | TypeHead::TypeVar(_)) {
                // Nothing at the citation fixed it: a variable, or the unknown a slot no
                // argument names is opened at.
                open.get_or_insert((base, slot.binder));
            } else {
                fixed.push(SlotFixed::Rigid(at));
            }
        }
    }
    // 060.1 §8.2 — a sort's named slot is filled only by what the citation writes: a witness,
    // or a requirement of the citing declaration by its name. One it leaves open is refused,
    // as an operation's call that leaves it so is, not answered by the caller's frame.
    let Some((first, rest)) = fixed.split_first() else {
        return match open {
            Some((sort, binder)) => CarriedReading::Refused(CarriedMisfit::SlotUnwritten {
                sort,
                binder,
                spec: stated.spec_sort,
            }),
            None => CarriedReading::None,
        };
    };
    if let Some(second) = rest.iter().find(|f| !same_fixed(kb, first, f)) {
        return CarriedReading::Refused(CarriedMisfit::TwoProviders {
            spec: stated.spec_sort,
            first: describe_fixed(kb, first),
            second: describe_fixed(kb, second),
        });
    }
    match fixed.swap_remove(0) {
        SlotFixed::Witness(selected, goal) => CarriedReading::Pinned(selected, goal),
        SlotFixed::Param { slot: Ok(i), .. } => CarriedReading::Scope(i),
        SlotFixed::Param {
            param,
            binder,
            slot: Err(holder),
        } => CarriedReading::Refused(CarriedMisfit::Unheld {
            param,
            binder,
            holder,
        }),
        SlotFixed::Rigid(_) => CarriedReading::None,
    }
}

/// Do two slots the citation fixes name one provider.
fn same_fixed(kb: &KnowledgeBase, a: &SlotFixed, b: &SlotFixed) -> bool {
    match (a, b) {
        (SlotFixed::Witness(x, _), SlotFixed::Witness(y, _)) => same_selection(kb, x, y),
        (
            SlotFixed::Param {
                param: p,
                binder: b1,
                ..
            },
            SlotFixed::Param {
                param: q,
                binder: b2,
                ..
            },
        ) => p == q && kb.local_name_of(*b1) == kb.local_name_of(*b2),
        (SlotFixed::Rigid(x), SlotFixed::Rigid(y)) => values_structurally_equal(kb, x, y),
        _ => false,
    }
}

/// A provider a slot is fixed to, as a refusal names it.
fn describe_fixed(kb: &KnowledgeBase, f: &SlotFixed) -> String {
    match f {
        SlotFixed::Witness(selected, _) => selected
            .witness()
            .map(|w| format!("`{}`", kb.qualified_name_of(w)))
            .unwrap_or_else(|| "a witness".to_string()),
        SlotFixed::Param { param, binder, .. } => format!(
            "the caller's `{}.{}`",
            kb.local_name_of(*param),
            kb.local_name_of(*binder)
        ),
        SlotFixed::Rigid(v) => format!("the caller's `{}`", format_value_for_goal(kb, v)),
    }
}

/// A slot of the caller's frame that answers `goal` and that another unwritten slot contests
/// ([`SupplySource::FromParam`]'s `contested`): the kept slot's parameter and binder, and the
/// slot that contests it.
fn contested_cover(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    goal: &SortGoal,
    param_rigids: &[(VarId, TermId)],
    subst: &Substitution,
) -> Option<(Symbol, Symbol, (Symbol, Symbol))> {
    let sigma = SigmaCtx {
        subst,
        param_rigids,
    };
    chain.entries().iter().find_map(|e| match e.supply {
        SupplySource::FromParam {
            param,
            binder,
            contested: Some(other),
        } if e.required_sort == goal.spec_sort
            && requires_entry_covers_goal(kb, e, goal, Some(&sigma)) =>
        {
            Some((param, binder, other))
        }
        _ => None,
    })
}

/// Does the requirement a named slot states, `slot`, say what the read `stated` says: each
/// element the read decides is the slot's, structurally, and it decides one. An element the
/// read leaves open rides as the spec's own parameter ([`witness_sort_goal`]'s wildcard), which
/// any slot meets: `Conv.conv(?x, ?c)` decides `A` from its argument and leaves `B`, and is
/// `requires C: Conv[A = T, B = Int64]`'s at `A = t`.
fn slot_states_the_read(kb: &KnowledgeBase, slot: &SortGoal, stated: &SortGoal) -> bool {
    if !same_sort_canonical(kb, slot.spec_sort, stated.spec_sort) {
        return false;
    }
    let spec_qn = kb.qualified_name_of(stated.spec_sort).to_string();
    let params = kb.type_params_of_sort(stated.spec_sort);
    let mut decided = false;
    for (key, value) in &stated.bindings {
        // Open is the spec's OWN parameter: another sort's, written by its name, is decided.
        let open = view_ref_symbol(kb, value).is_some_and(|s| {
            let qn = kb.qualified_name_of(s);
            params.iter().any(|p| qn == format!("{spec_qn}.{p}"))
        });
        if open {
            continue;
        }
        let Some(at_slot) = binding_for_param(kb, &slot.bindings, *key, BindingKeyMatch::Label)
        else {
            return false;
        };
        if !values_structurally_equal(kb, at_slot, value) {
            return false;
        }
        decided = true;
    }
    decided
}

/// The type a citation gives the column `name`: its argument's own type where one binds the
/// column, the column's σ-resolved type otherwise.
fn citation_column_type(
    kb: &mut KnowledgeBase,
    name: Symbol,
    column_types: &[(Symbol, Value)],
    bound_types: &[(Symbol, Value)],
    subst: &Substitution,
) -> Option<Value> {
    let bound = bound_types.iter().find(|(n, _)| *n == name);
    if let Some((_, ty)) = bound {
        return Some(ty.clone());
    }
    let (_, ty) = column_types.iter().find(|(n, _)| *n == name)?;
    Some(walk_type_deep_value(kb, subst, ty))
}

/// One clause's own typing of its variables, as ONE citation meets it: the type each
/// variable was stamped with when the clause's body was typed, with the clause's type
/// variables bound by what the citation gives its columns.
///
/// WHY: a condition of the clause may be witnessed by a variable that is no column. In
/// `rule order(?p, ?c) :- ?p <=> box(a: ?x, b: ?y), WeakOrd.compare(?x, ?y, ?c)` the read
/// for `compare` is witnessed by `?x`, and the citation `order(p)` says nothing of `?x` —
/// but the clause's typing does: `?p` is `Box[T = t]` and `?x` is `t`. Bound by the type of
/// the argument given for `?p`, `t` is the citing operation's own `T`, and the read is
/// routed to that operation's `requires WeakOrd[T]`. Typed as a variable nothing binds, the
/// witness named no instance, nothing was routed, and the clause derived `Int64`'s own
/// dictionary from the values where the caller had chosen another.
///
/// THE STAMPS, not a new collection: they were made from the body its author wrote, before
/// the clause's calls were woven, and a woven call is no application the collector reads.
/// They are one instantiation for the clause, shared by every citation of it, and stay so:
/// what a citation binds, it binds in a substitution of its own (`subst`, over the
/// citation's σ), which is dropped with this value.
struct ClauseTypes {
    types: Vec<(u32, Value)>,
    /// The enclosing sort's parameters opened for this citation, as `types` were.
    opened: Substitution,
    subst: Substitution,
}

impl ClauseTypes {
    /// `None` where a column's stamped type does not admit what this citation gives the
    /// column: the clause cannot answer the citation as typed, and its witnesses are left
    /// untyped, as they were.
    fn at_citation(
        kb: &mut KnowledgeBase,
        body: &[Rc<NodeOccurrence>],
        slots: &[(SlotKey, Symbol, u32)],
        column_types: &[(Symbol, Value)],
        bound_types: &[(Symbol, Value)],
        subst: &Substitution,
    ) -> Option<Self> {
        let mut types: Vec<(u32, Value)> = Vec::new();
        for goal in body {
            for_each_var_leaf(goal, &mut |var, leaf| {
                let Var::DeBruijn(d) = var else { return };
                if types.iter().any(|(seen, _)| *seen == d) {
                    return;
                }
                if let Some(ty) = leaf.inferred_type() {
                    types.push((d, ty));
                }
            });
        }
        // THE ENCLOSING SORT'S PARAMETERS ARE VARIABLES OF THE CLAUSE THE CITATION FIXES, opened
        // for it as its columns are ([`open_citation_params`]). A head's bound reaches the
        // stamps (`?p: Self` makes `?x` of `?p <=> box(a: ?x, b: ?y)` the sort's `T`), and a
        // sort's parameter is no variable [`pin_type_vars`] binds: left as it is, the read
        // `compare` makes at `?x` was routed to nothing and answered `Int64`'s own.
        let mut params: Vec<VarId> = Vec::new();
        let mut seen = HashSet::new();
        for (_, ty) in &types {
            crate::kb::node_occurrence::collect_value_type(kb, ty, &mut params, &mut seen);
        }
        params.retain(|v| kb.is_canonical_type_param_var(*v));
        let mut opened = Substitution::new();
        if !params.is_empty() {
            for v in params {
                let fresh = kb.fresh_var(v.name());
                let fresh = kb.alloc(Term::Var(Var::Global(fresh)));
                opened.bind_term(kb, v, fresh);
            }
            for (_, ty) in types.iter_mut() {
                *ty = walk_type_deep_value(kb, &opened, ty);
            }
        }
        let mut pins = Substitution::with_parent(subst.clone());
        for (_, name, d) in slots {
            let Some((_, stamp)) = types.iter().find(|(seen, _)| seen == d) else {
                continue;
            };
            let Some(given) = citation_column_type(kb, *name, column_types, bound_types, subst)
            else {
                continue;
            };
            // A column the citation has no type for says nothing of the clause's. A later
            // load's citation of a clause whose calls were woven has none for a column only
            // such a call typed.
            if resolved_var(kb, &given).is_some() {
                continue;
            }
            if !pin_type_vars(kb, &mut pins, &given, stamp) {
                return None;
            }
        }
        Some(ClauseTypes {
            types,
            opened,
            subst: pins,
        })
    }

    /// The type of a clause expression stamped `ty`, as this citation fixes it — a goal's
    /// argument that is no variable (WI-20261102-ATVC1).
    fn type_at(&self, kb: &mut KnowledgeBase, ty: &Value) -> Value {
        let ty = walk_type_deep_value(kb, &self.opened, ty);
        walk_type_deep_value(kb, &self.subst, &ty)
    }

    /// The type of the clause variable at De Bruijn index `d`, as this citation fixes it.
    fn witness_type(&self, kb: &mut KnowledgeBase, d: u32) -> Option<Value> {
        let (_, ty) = self.types.iter().find(|(seen, _)| *seen == d)?;
        Some(walk_type_deep_value(kb, &self.subst, ty))
    }

    /// The type of the clause variable at De Bruijn index `d` as the clause types it, before
    /// this citation fixes anything.
    fn stamped_type(&self, d: u32) -> Option<Value> {
        let (_, ty) = self.types.iter().find(|(seen, _)| *seen == d)?;
        Some(ty.clone())
    }
}

/// `ty`, a type a clause of `rid` states, at a citation: each parameter of the sort the clause
/// is written in read as the clause variable that stands for it — the one the clause was closed
/// over, opened as `fresh` — through `pins`, and a parameter no typed head reads as the citation
/// writes it (`params`). Beside it, a parameter the type names and the citation fixes nothing
/// for.
pub(super) fn cited_sort_params(
    kb: &mut KnowledgeBase,
    params: &[CitedParam],
    rid: crate::kb::RuleId,
    fresh: &[VarId],
    pins: &Substitution,
    ty: &Value,
) -> (Value, Option<Symbol>) {
    let globals = kb.rule_globals(rid).to_vec();
    let unfixed: std::cell::Cell<Option<Symbol>> = std::cell::Cell::new(None);
    let rewritten = rewrite_type_leaves(kb, ty, &|kb, leaf| {
        // The parameter, written by its name or carried as its own variable.
        let vid = match crate::kb::term_view::TermView::head(leaf, kb) {
            crate::kb::term_view::ViewHead::Var(Var::Global(v)) => v,
            _ => type_param_global_var(kb, ref_or_nullary_name_view(kb, leaf)?)?,
        };
        let opened = frame_slot_of(&globals, vid).and_then(|slot| fresh.get(slot as usize).copied());
        if let Some(opened) = opened {
            match walk_type_deep_value(kb, pins, &Value::Var(Var::Global(opened))) {
                Value::Var(Var::Global(end)) if end == opened => {}
                pinned => return Some(pinned),
            }
        }
        // A parameter no typed head reads is the one the citation writes.
        let param = params.iter().find(|p| p.canonical == vid)?;
        if param.written.is_none() {
            unfixed.set(Some(param.param));
        }
        param.written.clone()
    })
    .unwrap_or_else(|| ty.clone());
    (rewritten, unfixed.get())
}

/// Each parameter of the cited sort with what `pending`'s citation fixes it to: one a column
/// mentions at its variable through the citation's σ — the bracket, and the arguments met with
/// the columns — where σ binds it, and one no column mentions as the citation writes it.
pub(super) fn cited_param_values(
    kb: &mut KnowledgeBase,
    pending: &PendingCitationRoutes,
) -> Vec<CitedParam> {
    let mut params = pending.unopened.clone();
    for p in &pending.opened {
        let at = walk_type_deep_value(kb, &pending.subst, &Value::Var(Var::Global(p.var)));
        params.push(CitedParam {
            param: p.param,
            canonical: p.canonical,
            written: resolved_var(kb, &at).is_none().then_some(at),
        });
    }
    params
}

/// What `params`, a citation's ([`cited_param_values`]), fixes the cited sort's parameter
/// `param` to, or `None` where it fixes nothing for it.
pub(super) fn cited_param_written(params: &[CitedParam], param: Symbol) -> Option<Value> {
    params.iter().find(|c| c.param == param).and_then(|c| c.written.clone())
}

/// The route of a read of the requirement at `spec_sort` that the sort clause `rid` is written
/// in states ([`route_requirement_read`]): the entry, each of the sort's parameters read as the
/// clause variable that stands for it — the one the clause was closed over, opened as `fresh` —
/// through `pins`, the clause's typed heads met with the citation's column types, and a
/// parameter no column mentions as the citation writes it. `None` where the sort states no such
/// requirement, or the citation leaves a parameter of it to the caller's own; the misfit where
/// the citation fixes nothing for a parameter no column mentions (`GSat[C = Bag].model(…)`
/// under `sort GSat[C, E] requires Pc2[C = C, Element = E]`), and where the instance is ground
/// and nothing answers it — `Sat[C = Foo].model(…)` under `sort Sat[C] requires Pc2[C = C,
/// Element = Bit]` with no provision of `Pc2[C = Foo, Element = Bit]`.
fn sort_requirement_route(
    kb: &mut KnowledgeBase,
    pending: &PendingCitationRoutes,
    rid: crate::kb::RuleId,
    spec_sort: Symbol,
    fresh: &[VarId],
    pins: &Substitution,
) -> Option<Result<TermId, CarriedMisfit>> {
    if pins.is_contradiction() {
        return None;
    }
    let entry = requires_chain(kb, kb.rule_domain(rid))
        .into_iter()
        .find(|e| same_sort_canonical(kb, e.required_sort, spec_sort))?;
    let (spec, unfixed) = cited_sort_params(kb, &pending.unopened, rid, fresh, pins, &entry.spec);
    if let Some(param) = unfixed {
        return Some(Err(CarriedMisfit::Unfixed {
            param,
            sort: kb.rule_domain(rid),
        }));
    }
    // A caller's own parameter is determined: the caller's `requires` answers it, or nothing.
    if !type_is_determined(kb, &spec) {
        return None;
    }
    let goal = goal_from_requires_entry(kb, &RequiresEntry { spec, ..entry })?;
    if let Some(tie) = two_names_at_caller(kb, &pending.chain, &pending.param_rigids, &pending.subst, &goal, true) {
        return Some(Err(tie));
    }
    // At a concrete instance two providers that answer the requirement refuse the citation, as
    // an operation's call there is, and as no provider does.
    let concrete = goal_is_concrete(kb, &goal);
    match resolve_at_caller(kb, &pending.chain, &pending.param_rigids, &pending.subst, &goal, None) {
        ResolutionResult::Resolved(tree) => match supplier_tie_misfit(kb, &tree) {
            Some(misfit) => Some(Err(misfit)),
            None => emit_route(kb, &pending.chain, &tree, &mut Vec::new()).map(Ok),
        },
        ResolutionResult::Ambiguous { .. } if !concrete => None,
        failure @ (ResolutionResult::NoMatch { .. }
        | ResolutionResult::Undecided { .. }
        | ResolutionResult::Ambiguous { .. }) => Some(Err(CarriedMisfit::Unprovided {
            requirement: format_goal(kb, &goal),
            owner: kb.rule_domain(rid),
            why: describe_resolution_failure(kb, &failure),
        })),
        _ => None,
    }
}

/// The tail every route shares: resolve `goal` against the citing caller's frame `chain` —
/// a rigid element meeting the caller's own `requires` through `param_rigids` — and emit
/// the tree as the projection the citation passes. `None` routes nothing.
#[allow(clippy::too_many_arguments)]
fn resolve_route(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
    subst: &Substitution,
    goal: &SortGoal,
    // Whose requirement `goal` is, where an unanswered one refuses the citation.
    refused_for: Option<Symbol>,
    // Is an answer at a type the citation leaves open refused too — a citation whose routes are
    // all its callee is passed ([`CitedFrom::Body`])?
    open_refused: bool,
    misfits: &mut Vec<CarriedMisfit>,
) -> Option<TermId> {
    if let Some(tie) = two_names_at_caller(kb, chain, param_rigids, subst, goal, true) {
        misfits.push(tie);
        return None;
    }
    let failure = match resolve_at_caller(kb, chain, param_rigids, subst, goal, None) {
        ResolutionResult::Resolved(tree) => return emit_route(kb, chain, &tree, misfits),
        failure => failure,
    };
    if let Some(tie) = two_names_at_caller(kb, chain, param_rigids, subst, goal, false) {
        misfits.push(tie);
        return None;
    }
    match failure {
        // At a concrete instance a requirement is built here or the citation is refused, as an
        // operation's call there is (060.1 §1): no provider, or two, answer it.
        failure @ (ResolutionResult::NoMatch { .. }
        | ResolutionResult::Undecided { .. }
        | ResolutionResult::Ambiguous { .. })
            if refused_for.is_some() && goal_is_concrete(kb, goal) =>
        {
            misfits.push(CarriedMisfit::Unprovided {
                requirement: format_goal(kb, goal),
                owner: refused_for.expect("checked"),
                why: describe_resolution_failure(kb, &failure),
            });
            None
        }
        // Proposal 073 §6.2 — at a type the citation leaves open, nothing the caller holds
        // answers it, and no caller further out can: refused, as a rule body's goal at such a
        // type is. The read would otherwise find its dictionary from the value when it runs.
        _ if open_refused && refused_for.is_some() => {
            misfits.push(open_at_citation(format_goal(kb, goal), refused_for.expect("checked")));
            None
        }
        _ => None,
    }
}

/// The misfit of a requirement an operation body's citation leaves at an open type: no caller
/// passes it, and none is read from the value when the goal runs (proposal 073 §6.2).
fn open_at_citation(requirement: String, owner: Symbol) -> CarriedMisfit {
    CarriedMisfit::Unprovided {
        requirement,
        owner,
        why: "the citation leaves the type it is at open, so no caller passes the dictionary, \
              and none is read from the value when the goal runs — pass an argument at the \
              column, or write the bracket"
            .to_string(),
    }
}

/// Is every binding of `goal` — its carrier's arguments too — a concrete type, no variable of
/// the caller's or of the clause's in it?
fn goal_is_concrete(kb: &mut KnowledgeBase, goal: &SortGoal) -> bool {
    let bindings: Vec<Value> = goal
        .bindings
        .iter()
        .chain(goal.carrier.iter().flat_map(|c| c.args.iter()))
        .map(|(_, v)| v.clone())
        .collect();
    bindings.iter().all(|v| instance_is_concrete(kb, v))
}

/// Two requirements of the citing declaration, told apart by their names alone, that both
/// answer `goal`, as the misfit that refuses the citation: two dictionaries, and nothing at
/// the citation says which. The search answers neither, and the clause would derive a third
/// from the values. `direct`: each is a requirement of the goal's own spec; otherwise each is that
/// or holds one, which is asked where nothing else answers the goal ([`resolve_at_caller`]).
fn two_names_at_caller(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
    subst: &Substitution,
    goal: &SortGoal,
    direct: bool,
) -> Option<CarriedMisfit> {
    let sigma = SigmaCtx {
        subst,
        param_rigids,
    };
    let scope = ResolutionScope {
        available_requires: chain.entries(),
        sigma: Some(&sigma),
        pin: None,
        sub_goal_requires: &[],
    };
    let (first, second) = scope_requirement_tie(kb, &scope, goal, direct)?;
    Some(CarriedMisfit::TwoNames {
        requirement: format_goal(kb, goal),
        spec: goal.spec_sort,
        first,
        second,
    })
}

/// [`resolve_route`]'s resolution, with the provider `pin` selects for the goal itself.
fn resolve_against_caller(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
    subst: &Substitution,
    goal: &SortGoal,
    pin: Option<&InstanceSelection>,
) -> Option<ResolvedRequiresNode> {
    match resolve_at_caller(kb, chain, param_rigids, subst, goal, pin) {
        ResolutionResult::Resolved(tree) => Some(tree),
        _ => None,
    }
}

/// [`resolve_against_caller`]'s search, with its account where it fails.
pub(super) fn resolve_at_caller(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
    subst: &Substitution,
    goal: &SortGoal,
    pin: Option<&InstanceSelection>,
) -> ResolutionResult {
    let sigma = SigmaCtx {
        subst,
        param_rigids,
    };
    let scope = ResolutionScope {
        available_requires: chain.entries(),
        sigma: Some(&sigma),
        pin,
        sub_goal_requires: &[],
    };
    let answer = resolve(kb, goal, &scope);
    // WI-20261225-C0GK0 — WHERE NOTHING ELSE ANSWERS, A REQUIREMENT THAT THE CALLER'S OWN HOLDS:
    // `SortDomain` requires `SortDomainFill` (proposal 077.1), so an operation that writes
    // `requires SortDomain[X]` passes its `SortDomainFill[X]` to a rule that needs it. As an
    // operation's call does, for any spec, in the same order and by the same search
    // ([`build_dep_projection`]'s last strategy). A pinned goal names its provider.
    if matches!(answer, ResolutionResult::Resolved(_)) || pin.is_some() {
        return answer;
    }
    // Two requirements told apart by their names alone each hold one: neither is taken.
    if scope_requirement_tie(kb, &scope, goal, false).is_some() {
        return answer;
    }
    match scope_chain_cover(kb, &scope, goal) {
        Some((scope_index, projection)) => match contested_slot_refusal(kb, &chain.entries()[scope_index], goal) {
            Some(refused) => refused,
            None => ResolutionResult::Resolved(ResolvedRequiresNode::FromScope {
                scope_index,
                spec_sort: goal.spec_sort,
                projection,
            }),
        },
        None => answer,
    }
}

/// A resolved route as the projection the citation passes. A dictionary refused where it is built
/// — a provider in it that supplies an operation of its spec twice — is the citation's refusal,
/// pushed onto `misfits` (WI-20261216-P0R3N): no route, and said.
fn emit_route(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    tree: &ResolvedRequiresNode,
    misfits: &mut Vec<CarriedMisfit>,
) -> Option<TermId> {
    if let Some(misfit) = supplier_tie_misfit(kb, tree) {
        misfits.push(misfit);
        return None;
    }
    let syms = ProjectionSyms::resolve(kb)?;
    emit_tree_as_projection(kb, chain, tree, &syms)
}

/// [`CarriedMisfit::SupplierTie`] for `tree`, where a provider in it supplies an operation of its
/// spec twice ([`instance_supplier_tie`]).
fn supplier_tie_misfit(kb: &mut KnowledgeBase, tree: &ResolvedRequiresNode) -> Option<CarriedMisfit> {
    let (op, tie) = instance_supplier_tie(kb, tree)?;
    let spec = tree.spec_sort();
    let dep = kb.qualified_name_of(spec).to_owned();
    Some(CarriedMisfit::SupplierTie {
        why: tie.type_error(op, None, Some(dep)).format(kb),
    })
}

/// WI-20260925-P7VP4 — the slot index `k` of a SLOT read (`slot: k`), or `None` for any
/// other read.
fn slot_read_index(
    kb: &KnowledgeBase,
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Option<usize> {
    let (_, v) = named_args
        .iter()
        .find(|(k, _)| kb.local_name_of(*k) == REQUIREMENT_SLOT_LABEL)?;
    match v.as_expr() {
        Some(Expr::Const(Literal::Int(k))) => usize::try_from(*k).ok(),
        _ => None,
    }
}

/// WI-20260925-P7VP4 — the route of a SLOT read: slot `k` of `op`'s dictionary chain, at the
/// argument types this citation gives the call — the entry the bridge would resolve from the
/// VALUES ([`resolve_bridge_requirements`]), resolved here from the TYPES against the
/// caller's frame chain, so a rigid element meets the caller's own `requires` through
/// `param_rigids` exactly as a written read's does.
///
/// `None` routes nothing, and the slot is then derived from the values as it always was: an
/// entry written at a PROJECTION (δ needs the receiver's value, which a type does not carry)
/// or one these types leave open.
#[allow(clippy::too_many_arguments)]
#[allow(clippy::too_many_arguments)]
fn op_slot_route(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
    subst: &Substitution,
    op: Symbol,
    k: usize,
    arg_types: &[Value],
    // An open slot is refused ([`resolve_route`]).
    open_refused: bool,
    misfits: &mut Vec<CarriedMisfit>,
) -> Option<TermId> {
    let rec = crate::kb::op_info::lookup_operation_info(kb, op)?;
    let entry = op_dict_entries(kb, op).iter().nth(k)?.clone();
    if value_contains_projection(kb, &entry.spec) {
        return None;
    }
    // THE CALLEE'S PARAMETERS ARE WHAT GET PINNED, so each is unified FIRST: a citation's
    // argument type may itself be a variable — the caller's own rigid `A`, which is what
    // meets the caller's `requires` below through `param_rigids` — and a variable-variable
    // unification binds the left one. Arguments first bound the CALLER's variable to the
    // callee's, and the goal named a type the caller holds no entry for (MEASURED: the
    // route came back empty exactly for the rigid citation, and filled for an `Int64` one).
    //
    // An argument type that does not UNIFY with its parameter pins nothing there when it is a
    // SUBTYPE of it — `circle()` for `s: Shape`, which the citation accepted (above:
    // "unification is not subsumption") — and the other parameters still pin the slot; the
    // failed trial's partial bindings are dropped with it. Refusing the whole route there sent
    // the call back to the value's own dictionary where the caller had chosen one.
    let mut pins = Substitution::new();
    // WI-20260926-NEKR0 — BUT A TYPE PARAMETER SEVERAL ARGUMENTS BIND IS THEIR JOIN, first, as
    // the typer instantiates it; the loop below then pins only what that leaves free. A call
    // with no join routes nothing — the typer has refused it.
    let refs: Vec<(Symbol, &Value, &Value)> = rec
        .params
        .iter()
        .zip(arg_types)
        .map(|((p, pty), aty)| (*p, pty, aty))
        .collect();
    if join_repeated_type_params(
        kb,
        &mut pins,
        JoinCandidates::TypeParams(&rec.type_params),
        &refs,
    )
    .is_err()
    {
        return None;
    }
    for ((_, pty), aty) in rec.params.iter().zip(arg_types) {
        let mut trial = pins.clone();
        if unify_types(kb, &mut trial, pty, aty) {
            pins = trial;
        }
    }
    // THEN EVERY ARGUMENT MUST CONFORM TO ITS PARAMETER AS PINNED — asked once all parameters
    // have pinned, against the pinned type and not the written one (WI-20260925-PRVA2 (e)).
    // Against the WRITTEN `y: A` the subtype test compared `Circle` with the bare parameter and
    // refused: `cmp2[A](x: A, y: A)` cited at `(Shape, Circle)` routed NOTHING, so the slot was
    // derived from the values (`Circle`'s own) where the typer instantiates `A = Shape` for the
    // same call (`Shape`'s). And a pin is not a verdict: `unify_types` answers a mismatch of
    // two sorts with a ONE-WAY subtype test, so at `(Circle, Shape)` it pinned `A = Circle` and
    // accepted the `Shape` beside it — a route for a type one argument is not. Since
    // WI-20260926-NEKR0 the join above pins `A = Shape` at that order first, so the pin this
    // check refuses is one only a join-less call could reach — and the typer refuses that.
    //
    // THE TYPER'S OWN QUESTION, `validate_arg_against_param`, and not a bare
    // `types_compatible`: it walks BOTH sides through the pins — an argument's type is itself a
    // variable where the clause binds it only through another parameter, a body variable's
    // witness pinned to the caller's rigid `A` by the column beside it — and it accepts the
    // conversions an operation-body argument gets (WI-408's some-coercion, the reflect-`Term`
    // escape, a provider-admissible carrier). With the bare relation, `f[A](x: Option[T = A],
    // y: A)` given a bare `Shape` for `x` through a typed column routed nothing where the typer
    // wraps it, and the slot fell back to the value's dictionary. An argument the typer would
    // refuse routes nothing.
    for ((param, pty), aty) in rec.params.iter().zip(arg_types) {
        let mut sigma = pins.clone();
        match validate_arg_against_param(
            kb,
            &mut sigma,
            aty,
            pty,
            None,
            TypeErrorContext::OperationArgument {
                op_name: op,
                param: *param,
            },
            None,
        ) {
            ArgValidation::Ok | ArgValidation::WrapSome { .. } => {}
            ArgValidation::Fail(_) => return None,
        }
    }
    // NOT `substitute_spec_via_subst`, which declines a parameter bound to another TYPE
    // VARIABLE ("the enclosing sort's own `requires` carries it"). Here that variable is the
    // point: it is the citing caller's rigid, and `resolve` below meets the caller's own
    // entry at it through `param_rigids`. Each parameter is WALKED through the pins to its
    // end: a parameter bound to a witness variable a later parameter pinned reads as that
    // pin, not as the variable (a one-step lookup made the route depend on parameter order).
    //
    // A pin is taken on the carrier it rides, and the entry is walked on its own: a
    // parameter pinned to a type that holds a value is pinned.
    let spec = rewrite_type_leaves(kb, &entry.spec, &|kb, leaf| {
        let param = ref_or_nullary_name_view(kb, leaf)?;
        let vid = type_param_global_var(kb, param)?;
        match walk_type_deep_value(kb, &pins, &Value::Var(Var::Global(vid))) {
            Value::Var(Var::Global(end)) if end == vid => None,
            pinned => Some(pinned),
        }
    })
    .unwrap_or_else(|| entry.spec.clone());
    let goal = goal_from_requires_entry(kb, &RequiresEntry { spec, ..entry })?;
    resolve_route(kb, chain, param_rigids, subst, &goal, Some(op), open_refused, misfits)
}

/// WI-20260925-SHED7 (proposal 060 §2.3) — the route of a `SortDomain` read at the type
/// `ty`, built from the `SortDomain` table: a sort has ONE domain, so nothing is chosen, and
/// a search among providers is exactly what `SortDomain[?]` must never get (its wildcard
/// matches every candidate — X9PB4). The construction is laid out as the typer lays every
/// `SortDomain` dictionary out (`sort_domain_sub_offset`): the slots no `fill` reads — the
/// sort's sort-level `requires` — hold an empty bundle, and each condition holds the route of
/// the argument at it. So a citation needs no provision row.
///
/// A TUPLE's is `Dictionary(r₁ … rₙ, impl: NamedTuple, labels: (l₁, …, lₙ))`, each component's
/// route in the type's order, and the labels its fill builds the tuple with.
///
/// A TYPE WITH NO ENTRY — a caller's RIGID `X` — is the caller's own evidence, resolved
/// against its frame chain: the one way a rigid's domain reaches a clause (§7.3). `None`
/// where there is none; the read then builds its own from the value at run time.
///
/// EACH DICTIONARY OF ONE WALK IS BUILT ONCE ([`BuiltDomains`]). A `SortDomain` dictionary holds
/// the type's `SortDomainFill` one, and where a sort requires `SortDomain` of its parameter both
/// hold the parameter's `SortDomain`: built at each place that holds it, a type nested `n` deep
/// takes `2ⁿ` steps.
#[allow(clippy::too_many_arguments)]
pub(super) fn sort_domain_route(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
    subst: &Substitution,
    spec: Symbol,
    ty: &Value,
    syms: &ProjectionSyms,
    misfits: &mut Vec<CarriedMisfit>,
) -> Option<TermId> {
    let mut built = BuiltDomains::default();
    domain_route_in(kb, chain, param_rigids, subst, spec, ty, syms, misfits, &mut built)
}

/// The dictionaries one walk of a type has built, each by its type and the spec it is of: `None`
/// for one the walk found it cannot build.
pub(super) type BuiltDomains = HashMap<(TermId, crate::kb::fill_derive::DomainMember), Option<TermId>>;

/// [`sort_domain_route`] at a part of the type it was asked at, `built` holding what the walk
/// has built.
#[allow(clippy::too_many_arguments)]
fn domain_route_in(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
    subst: &Substitution,
    spec: Symbol,
    ty: &Value,
    syms: &ProjectionSyms,
    misfits: &mut Vec<CarriedMisfit>,
    built: &mut BuiltDomains,
) -> Option<TermId> {
    let ty = walk_type_deep_value(kb, subst, ty);
    let member = crate::kb::fill_derive::DomainMember::of_spec(kb, spec)
        .expect("a route from a type is asked of `SortDomainFill` or of `SortDomain`");
    // A type that holds a value with no term is built at each place it stands.
    let key = crate::kb::node_occurrence::value_to_term(kb, &ty).ok().map(|term| (term, member));
    if let Some(done) = key.and_then(|key| built.get(&key)) {
        return *done;
    }
    let route = domain_route_once(kb, chain, param_rigids, subst, spec, &ty, syms, misfits, built);
    if let Some(key) = key {
        built.insert(key, route);
    }
    route
}

/// The dictionary itself, its parts through [`domain_route_in`]. `ty` is walked.
#[allow(clippy::too_many_arguments)]
fn domain_route_once(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
    subst: &Substitution,
    spec: Symbol,
    ty: &Value,
    syms: &ProjectionSyms,
    misfits: &mut Vec<CarriedMisfit>,
    built: &mut BuiltDomains,
) -> Option<TermId> {
    let ty = ty.clone();
    // 077 S3b.6b++ — a VALUE written in a type's bracket (`3` in `Vec[T = Int64, N = 3]`, a
    // `Denoted` type) has its one-value provider ([`one_value_provider_term`]).
    // Proposal 077.1 — which of the two dictionaries is built: `SortDomainFill`'s or
    // `SortDomain`'s.
    let member = crate::kb::fill_derive::DomainMember::of_spec(kb, spec)
        .expect("a route from a type is asked of `SortDomainFill` or of `SortDomain`");
    if is_denoted_type(kb, &ty) {
        return one_value_provider_term(kb, syms, &ty, member);
    }
    // 077 S3b.6b++ — an ARROW's provider is `Function`'s at the application it is: one provider
    // per argument, as every sort's (`Function provides SortDomain[T = Function[A = A, B = B, E =
    // E]] :- SortDomain[T = A], SortDomain[T = B], SortDomain[T = E]`, made at the call,
    // `domain_made_at_the_call`).
    let ty = arrow_as_function(kb, &ty).unwrap_or(ty);
    // 077 S3b.6b++ — a CLOSED EFFECT ROW's provider holds one provider per label, under the row's
    // head; an open one names no one type, and has none.
    match effect_row_of(kb, &ty) {
        Some(EffectRow::Closed(labels)) => {
            if labels.iter().any(|label| effect_leaves_a_parameter_open(kb, label)) {
                return None;
            }
            let rows = effects_rows_sym(kb)?;
            let mut subs = domain_chain_slots(kb, member, &mut |kb, fill_spec| {
                domain_route_in(kb, chain, param_rigids, subst, fill_spec, &ty, syms, misfits, built)
            })?;
            for label in &labels {
                subs.push(domain_route_in(kb, chain, param_rigids, subst, spec, label, syms, misfits, built)?);
            }
            let ops = evidence_ops(kb, rows, spec);
            return Some(build_dictionary_term(kb, syms, rows, &subs, &ops));
        }
        // A row that is one row variable is that variable.
        Some(EffectRow::Tail(var)) => {
            return domain_route_in(kb, chain, param_rigids, subst, spec, &Value::term(var), syms, misfits, built)
        }
        Some(EffectRow::Open) => return None,
        None => {}
    }
    if let Some(fields) = schema_fields(kb, &ty) {
        let named_tuple = kb.named_tuple_sort()?;
        let mut subs: Vec<TermId> = Vec::with_capacity(fields.len());
        for (_, component) in &fields {
            subs.push(domain_route_in(
                kb,
                chain,
                param_rigids,
                subst,
                spec,
                component,
                syms,
                misfits,
                built,
            )?);
        }
        let labels: Vec<Symbol> = fields.iter().map(|(label, _)| *label).collect();
        let chain_slots = domain_chain_slots(kb, member, &mut |kb, fill_spec| {
            domain_route_in(kb, chain, param_rigids, subst, fill_spec, &ty, syms, misfits, built)
        })?;
        return tuple_domain_dictionary_term(kb, syms, spec, named_tuple, chain_slots, &subs, &labels);
    }
    let head = match ty.head(kb) {
        ViewHead::Functor {
            functor: f, ..
        } => Some(f),
        ViewHead::Ident(s) => Some(s),
        _ => None,
    };
    // A TYPE ALIAS has its target's domain (`dealias_type`); a bare name is the only form one
    // takes.
    if let Some(h) = head.filter(|&h| kb.fill_answer(h).is_none()) {
        let bare = kb.alloc(Term::Ref(h));
        let target = dealias_type(kb, bare);
        if target != bare {
            return domain_route_in(
                kb,
                chain,
                param_rigids,
                subst,
                spec,
                &Value::term(target),
                syms,
                misfits,
                built,
            );
        }
    }
    if let Some((head, entry)) = head.and_then(|h| crate::kb::fill_derive::domain_layout(kb, h, member).map(|e| (h, e))) {
        let head = kb.canonical_sort_sym(head);
        // The chain slots before the conditions are PADDING, `head` standing in each (`sort_domain_
        // sub_offset`): no claim about a spec, so no operations.
        let mut subs: Vec<TermId> = (0..entry.sub_offset)
            .map(|_| build_dictionary_term(kb, syms, head, &[], &DictionaryOps::none()))
            .collect();
        // THE SPEC'S OWN CHAIN (proposal 077.1): `SortDomain requires SortDomainFill[T = T]`, so
        // a `SortDomain` dictionary holds the type's `SortDomainFill` dictionary in the slot of
        // that requirement, the first — what `fill` runs with where a typed column, which reads
        // `SortDomain`, fills (`resolve`'s `domain_fill_of`). `SortDomainFill`'s chain is empty.
        let chain_slots = domain_chain_slots(kb, member, &mut |kb, fill_spec| {
            domain_route_in(kb, chain, param_rigids, subst, fill_spec, &ty, syms, misfits, built)
        })?;
        for (slot, held) in subs.iter_mut().zip(chain_slots) {
            *slot = held;
        }
        for (key, slot, requirement) in sort_domain_binder_slots(kb, head, member) {
            subs[slot] = named_requirement_route(
                kb,
                chain,
                param_rigids,
                subst,
                head,
                &ty,
                &requirement,
                key,
                syms,
                misfits,
            )?;
        }
        for (k, &j) in entry.conditions.iter().enumerate() {
            // The condition's own spec: a made provision asks its own of each parameter, a
            // written block what its provision writes.
            let spec = entry.condition_members[k].spec(kb)?;
            // 077 S3b.6b++ — a parameter the type leaves UNWRITTEN (`Error` in a row is `Error[T =
            // ?]`, `Option` at a constructor parameter) holds the unwritten mark, which the type
            // read off the provider leaves unwritten, as `TypeValue`'s does (proposal 074 H5).
            let Some(arg) = crate::kb::fill_derive::condition_arg(kb, &ty, &entry.params[j]) else {
                let unwritten = kb.type_value_unwritten();
                subs.push(build_dictionary_term(kb, syms, unwritten, &[], &DictionaryOps::none()));
                continue;
            };
            let arg = arg.to_value();
            subs.push(domain_route_in(
                kb,
                chain,
                param_rigids,
                subst,
                spec,
                &arg,
                syms,
                misfits,
                built,
            )?);
        }
        let ops = evidence_ops(kb, head, spec);
        return Some(build_dictionary_term(kb, syms, head, &subs, &ops));
    }
    let anchored = anchor_sort_goal(kb, spec, &[ty], &[])?;
    // A domain at a concrete type with none is the type test's to answer, not the citation's.
    resolve_route(kb, chain, param_rigids, subst, &anchored.goal, None, false, misfits)
}


/// Proposal 077 S3b.6b++ — the ONE-VALUE provider of `denoted`, a value written in a type's bracket
/// (`3` in `Vec[T = Int64, N = 3]`, which rides as the type `Denoted(value: 3)`; decided with the
/// user 2026-12-13, "One-value provider"): `Dictionary(impl: OneValue, at: Denoted(value: 3))`
/// ([`KnowledgeBase::one_value_provider`]), that type its `at`. The type read off it is that
/// type. `None` in a KB that declares no `Dictionary.at`. It is `SortDomain` evidence
/// ([`sort_domain_route`]), a spec with no operation, so it holds none
/// ([`one_value_provider_ops`]).
///
/// Proposal 077.1 — as the dictionary of `member`'s spec: `SortDomain`'s holds the value's
/// `SortDomainFill` one in the slot of its chain, as every `SortDomain` dictionary does.
pub(super) fn one_value_provider_term(
    kb: &mut KnowledgeBase,
    syms: &ProjectionSyms,
    denoted: &Value,
    member: crate::kb::fill_derive::DomainMember,
) -> Option<TermId> {
    let at = crate::kb::node_occurrence::value_to_term(kb, denoted).ok()?;
    let held = domain_chain_slots(kb, member, &mut |kb, _| {
        one_value_provider_term(kb, syms, denoted, crate::kb::fill_derive::DomainMember::Fill)
    })?;
    let mark = kb.one_value_provider();
    let ops = one_value_provider_ops(kb, mark)?;
    dictionary_term_at(kb, (syms.dict_ctor, syms.dict_impl), mark, &held, None, Some(at), &ops)
}

/// Proposal 077.1 — THE SLOTS OF THE SPEC'S OWN CHAIN in a dictionary of `member`'s spec, the
/// first of it: `SortDomain requires SortDomainFill[T = T]`, so one slot, the type's
/// `SortDomainFill` dictionary, which `fill_at` builds, given that spec; and none for
/// `SortDomainFill`. EVERY `SortDomain` dictionary holds it, a tuple's, an effect row's and a
/// value's too, so that a reader takes what the requirement holds with no question of what the
/// type is: eval's `requirement_at_sort(D, 0)`, the resolver's `__domain_sub(D, 0)`.
pub(super) fn domain_chain_slots(
    kb: &mut KnowledgeBase,
    member: crate::kb::fill_derive::DomainMember,
    fill_at: &mut dyn FnMut(&mut KnowledgeBase, Symbol) -> Option<TermId>,
) -> Option<Vec<TermId>> {
    let slots = domain_spec_half(kb, member);
    if slots == 0 {
        return Some(Vec::new());
    }
    let fill_spec = crate::kb::fill_derive::DomainMember::Fill.spec(kb)?;
    let fill = fill_at(kb, fill_spec)?;
    Some(vec![fill; slots])
}

/// A tuple's dictionary of `spec`, `SortDomainFill` or `SortDomain`: its components' own under
/// their labels, and, where the spec's chain has slots (`chain_slots`, [`domain_chain_slots`]),
/// those first and the labelled dictionary of the components after them — laid out as a tuple's
/// `Hash` is (`synth::tuple_instance`), labels standing beside one sub-dictionary each.
pub(super) fn tuple_domain_dictionary_term(
    kb: &mut KnowledgeBase,
    syms: &ProjectionSyms,
    spec: Symbol,
    named_tuple: Symbol,
    mut chain_slots: Vec<TermId>,
    components: &[TermId],
    labels: &[Symbol],
) -> Option<TermId> {
    // The labels' tuple is viewed by `_N` keys (`term_view::labels_of_view`).
    kb.intern_positional_labels(labels.len());
    let ops = evidence_ops(kb, named_tuple, spec);
    let labelled =
        labelled_dictionary_term(kb, (syms.dict_ctor, syms.dict_impl), named_tuple, components, labels, &ops)?;
    if chain_slots.is_empty() {
        return Some(labelled);
    }
    chain_slots.push(labelled);
    Some(build_dictionary_term(kb, syms, named_tuple, &chain_slots, &ops))
}

/// The operations of a one-value provider's dictionary ([`one_value_provider_term`]): `SortDomain`
/// evidence, so `SortDomain`'s ([`evidence_ops`]). `None` in a KB with no `SortDomain`.
pub(crate) fn one_value_provider_ops(
    kb: &mut KnowledgeBase,
    mark: Symbol,
) -> Option<DictionaryOps> {
    let sort_domain = kb.try_resolve_symbol(SORT_DOMAIN_SPEC)?;
    Some(evidence_ops(kb, mark, sort_domain))
}

/// Proposal 077 S3b.6b++ — the slots of a `SortDomain` provider of `head` that hold a NAMED
/// requirement's provider (`SortedSet`'s `requires O: WeakOrd[T]`), in the layout's sort-level half
/// (`sort_domain_sub_offset`): each binder's short name, as a type writes it (`O = ByLength`), its
/// slot, and the requirement. Decided with the user 2026-12-13, "Hold O's provider": the provider
/// holds, at `O`, the provider `O` names, and the type read off it names `O` by it.
pub(crate) fn sort_domain_binder_slots(
    kb: &mut KnowledgeBase,
    head: Symbol,
    member: crate::kb::fill_derive::DomainMember,
) -> Vec<(Symbol, usize, RequiresEntry)> {
    let chain = provider_dict_entries(kb, head, None);
    let entries: Vec<RequiresEntry> = chain.entries().to_vec();
    let spec_half = sort_domain_sub_offset(kb, head, member) - entries.len();
    entries
        .into_iter()
        .enumerate()
        .filter_map(|(i, e)| {
            let short = short_name_of(kb.local_name_of(e.binder?)).to_string();
            Some((kb.intern(&short), spec_half + i, e))
        })
        .collect()
}

/// Proposal 077 S3b.6b++ — the provider a `SortDomain` provider of `head` at the type `ty` holds in
/// a named requirement's slot ([`sort_domain_binder_slots`]): the provider the type's argument at
/// `binder` names, pinned to it as a call's named slot is — `ByLength`'s `WeakOrd[T = String]` in
/// `SortedSet[T = String, O = ByLength]`. At a variable, the requirement the caller holds answers.
/// Where `ty` leaves the binder unwritten, the unwritten mark (proposal 074 H5). `None` where
/// nothing answers.
#[allow(clippy::too_many_arguments)]
pub(super) fn named_requirement_route(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
    subst: &Substitution,
    head: Symbol,
    ty: &Value,
    requirement: &RequiresEntry,
    binder: Symbol,
    syms: &ProjectionSyms,
    misfits: &mut Vec<CarriedMisfit>,
) -> Option<TermId> {
    let Some(at) = ty.named_field(kb, kb.local_name_of(binder)).map(|a| a.to_value()) else {
        // The unwritten mark names no provider of the requirement's spec, and runs nothing.
        let unwritten = kb.type_value_unwritten();
        return Some(build_dictionary_term(kb, syms, unwritten, &[], &DictionaryOps::none()));
    };
    let (spec, view) = unwrap_spec_view_value(kb, &requirement.spec)?;
    let args = receiver_type_args(kb, ty);
    let (bindings, _) = provider_view_at_instance(kb, subst, head, &args, view);
    let goal = SortGoal {
        spec_sort: spec,
        bindings,
        carrier: None,
        left_open: SmallVec::new(),
    };
    let at = walk_type_deep_value(kb, subst, &at);
    let named = match at.head(kb) {
        ViewHead::Ident(p) | ViewHead::Functor { functor: p, .. } if kb.has_kind(p, crate::intern::SymbolKind::Sort) => Some(p),
        _ => None,
    };
    let Some(provider) = named else {
        return resolve_route(kb, chain, param_rigids, subst, &goal, None, false, misfits);
    };
    let pin = InstanceSelection {
        spec_sort: spec,
        slot: SelectedSlot::Unnamed,
        provider: SelectedProvider::Witness(provider),
        slots: Vec::new(),
        args: Vec::new(),
    };
    match resolve_at_caller(kb, chain, param_rigids, subst, &goal, Some(&pin)) {
        ResolutionResult::Resolved(tree) => emit_route(kb, chain, &tree, misfits),
        // At a type the goal leaves open the provider is named and not yet built: what the
        // dictionary says is its name (`Dictionary.impl`), and whether it
        // answers there is the sort's requirement's to say where the type is fixed. MEASURED
        // before: `cmpV(?p: Pair2[T = ?v, U = ?v, O = Down], ?c)` lost its provider, and its
        // check faulted at the open type.
        _ if !goal_is_concrete(kb, &goal) => match dictionary_operations(kb, provider, spec, None) {
            Ok(ops) => Some(build_dictionary_term(kb, syms, provider, &[], &ops)),
            Err((op, tie)) => {
                let dep = kb.qualified_name_of(spec).to_owned();
                misfits.push(CarriedMisfit::SupplierTie {
                    why: tie.type_error(op, None, Some(dep)).format(kb),
                });
                None
            }
        },
        _ => None,
    }
}

/// WI-714 — the free-variable columns of a relation, merged across its clauses:
/// compound-var heads rejected loudly, each column's type the **lub** of that SLOT
/// across every clause (aligned by slot IDENTITY, not free-column index) — or of some
/// type, where there is none or a clause's column is of some type — and a
/// heterogeneous free-slot interface rejected loudly. Shared by the bare
/// ([`relation_reference_type`]) and applied ([`relation_reference_type_applied`])
/// citation positions; before-dedup so the applied form can subtract bound slots.
///
/// With the columns, each declaring clause's variable for each type parameter it declares, as
/// the columns read it ([`seed_rule_citation_bracket`]).
pub(super) fn relation_columns_and_params(
    kb: &mut KnowledgeBase,
    sym: Symbol,
    span: Option<Span>,
    rigid: bool,
) -> Result<(Vec<ClauseColumn>, Vec<(Symbol, Value)>), TypeError> {
    let qn = kb.qualified_name_of(sym).to_string();
    let rids = kb.rule_ids_by_qn(&qn);
    let first = *rids.first().ok_or(TypeError::UnresolvedName { span, name: sym })?;
    let head_err = |kb: &KnowledgeBase, msg: &str| TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::rule(sym, RuleField::Whole),
        expected: "a relation with a uniform, simple-variable head interface".to_string(),
        actual: format!("{} (rule `{}`)", msg, kb.qualified_name_of(sym)),
    };
    // WI-714: a COMPOUND head argument that mentions a variable (`some(?x)`) cannot
    // ride verbatim into a runnable query goal (its raw DeBruijn unifies
    // reflexively-only → zero solutions) and its column semantics are unsettled;
    // reject it loudly (per "loud error over silent skip") across every clause. A
    // fully-ground compound (`pair(1, 2)`) is a legitimate filter and passes.
    for &rid in &rids {
        if clause_head_has_compound_var(kb, rid) {
            return Err(head_err(
                kb,
                "a compound head argument (e.g. `some(?x)`) is not yet supported",
            ));
        }
    }
    // WI-714: every clause must share ONE head functor. The relation's runnable query
    // is built from a SINGLE head shape — `functor(?cols)` at the first clause's
    // structure (`build_relation_value`) — and SLD unions the clauses THROUGH that
    // shared functor. Clauses grouped under one LABEL may carry DIFFERENT head
    // functors (`rule L: foo(?x) …` / `rule L: bar(?y) …`); the column fold below
    // would then silently union them in the SCHEMA while eval runs only the first
    // functor's clauses, dropping the rest — a typer/eval divergence. Reject loudly
    // (per "loud error over silent skip"). Keys on the head FUNCTOR, not the label, so
    // an ordinary homogeneous multi-clause relation (and every unlabeled rule, whose
    // clauses share a functor by construction) passes.
    let first_functor = kb.fact_head_term(first).and_then(|t| kb.head_functor(t));
    for &rid in rids.iter().skip(1) {
        if kb.fact_head_term(rid).and_then(|t| kb.head_functor(t)) != first_functor {
            return Err(head_err(
                kb,
                "clauses with differing head functors (one label over multiple head \
                 predicates) are not yet supported",
            ));
        }
    }
    // WI-714, the same divergence from the other side: the query runs EVERY clause of the
    // functor, so a label that names only some of them is typed over those and answered by all
    // of them. MEASURED before this: `rule l1: tagY[T](…)` beside `rule l2: tagY[T](…)`, cited
    // `l1[T = String]()`, answered both facts — neither a `String` — the clause outside the
    // label handed no dictionary its check reads; and `l3()` over `rule l3: pw(?x) :- ?x <=> 1`
    // beside `rule l4: pw(?x) :- ?x <=> "s"` typed `x` as `Int64` and failed at run time.
    if let Some(functor) = first_functor {
        let outside = kb
            .rules_by_functor_iter(functor)
            .filter(|rid| !rids.contains(rid))
            .count();
        if outside > 0 {
            let msg = format!(
                "the label names {} of the {} clauses of `{}`, and a citation runs every clause \
                 of it; cite `{}`, or give every clause of it the label",
                rids.len(),
                rids.len() + outside,
                kb.qualified_name_of(functor),
                kb.local_name_of(functor),
            );
            return Err(head_err(kb, &msg));
        }
    }
    // Columns come from the FIRST clause (the goal is built at its structure); each
    // column's TYPE is the lub of that SLOT across every clause. Alignment is by
    // slot IDENTITY (`SlotKey`), not free-column index — a clause pinning a
    // different slot to a constant shifts the free-column order, so index-alignment
    // would lub unrelated columns. A clause whose free-slot SET differs (a
    // heterogeneous interface) is rejected loudly rather than silently dropped
    // (which would under-approximate the schema — unsound).
    let (mut columns, mut params) = relation_clause_columns(kb, first);
    // What the clauses' own type variables are bound to where two clauses' types for one
    // column meet ([`join_column_types`]); the columns are read through it once the fold
    // is done.
    let mut met = Substitution::new();
    for &rid in rids.iter().skip(1) {
        let (other, other_params) = relation_clause_columns(kb, rid);
        params.extend(other_params);
        if !slot_keys_match(&columns, &other) {
            return Err(head_err(
                kb,
                "clauses with differing free-variable slots are not yet supported",
            ));
        }
        for oc in other {
            let Some(c) = columns.iter_mut().find(|c| c.slot == oc.slot) else {
                continue;
            };
            if c.some || oc.some {
                c.some = true;
                continue;
            }
            // Two clauses whose types for the column have no join make it a column of some
            // type, which is no refusal of the relation: a citation reads it at an unknown,
            // and a use that asks for one type is refused there.
            match join_column_types(kb, &mut met, c.ty.clone(), oc.ty) {
                Some(j) => c.ty = j,
                None => c.some = true,
            }
        }
    }
    if !met.is_empty() {
        for c in columns.iter_mut() {
            c.ty = walk_type_deep_value(kb, &met, &c.ty);
        }
        for (_, p) in params.iter_mut() {
            *p = walk_type_deep_value(kb, &met, p);
        }
    }
    some_type_columns_at_citation(kb, &mut columns, rigid);
    Ok((columns, params))
}

/// 060.1 §2 — does a clause of `relation` declare type parameters, which a citation's
/// bracket binds?
pub(super) fn relation_declares_type_params(kb: &KnowledgeBase, relation: Symbol) -> bool {
    let qn = kb.qualified_name_of(relation).to_string();
    kb.rule_ids_by_qn(&qn)
        .iter()
        .any(|&rid| !kb.rule_type_params(rid).is_empty())
}

/// 060.1 §9 item 2 (WI-20261127-DAPCN S2) — the ONE variable a relation's type parameter `name`
/// stands at in the typing of each of its clauses (`clause_type_frame`): the first declaring
/// clause's frame variable for it. So the relation's columns, read across its clauses
/// ([`relation_goal_columns`]), hold the parameter as one variable, which a goal's own bracket
/// binds ([`rule_goal_columns_at_goal`]). `None` where no clause declares `name`.
pub(super) fn relation_type_param_var(kb: &KnowledgeBase, relation: Symbol, name: Symbol) -> Option<VarId> {
    let short = kb.local_name_of(name).to_owned();
    let qn = kb.qualified_name_of(relation).to_string();
    kb.rule_ids_by_qn(&qn).into_iter().find_map(|rid| {
        let &(_, d) = kb
            .rule_type_params(rid)
            .iter()
            .find(|(n, _)| kb.local_name_of(*n) == short)?;
        let globals = kb.rule_globals(rid);
        globals.get(globals.len().checked_sub(1 + d as usize)?).copied()
    })
}

/// Whether clause `rid`'s type parameter at frame slot `d` is a guard's — the carrier of a
/// requirement (`A` of `rule cmp[A](…) :- WeakOrd[T = A]`) or a parameter it names at an element
/// (`U` of `:- Conv[A = X, B = U]`, [`guard_element_vars`]), which the requirement's routing fixes
/// at each citation or refuses (060.1 §1, §8.7, §8.10) — rather than one no guard bounds (§9 item
/// 1). MEASURED before the element was counted: `U` was held rigid in the body, so `toS[X, U](…)
/// :- Conv[A = X, B = U], ?u <=> "km", …`, which ran to 7, was refused, and an open citation was
/// refused twice, here and by the routing.
pub(super) fn type_param_is_guarded(kb: &KnowledgeBase, rid: RuleId, d: u32) -> bool {
    kb.rule_provider_requirements(rid)
        .iter()
        .any(|r| r.carrier == d || guard_element_vars(kb, rid, r.instance, r.carrier).contains(&d))
}

/// The type parameters `relation` declares, by name, each with its one variable
/// ([`relation_type_param_var`]) and whether a guard bounds it ([`type_param_is_guarded`]) in ANY
/// clause that declares it: its routing then reads every citation of it (§8.4 lets a clause
/// declare none, or other guards). MEASURED before this read every clause: the first declaring
/// clause decided, so `p[E] :- holder(…)` beside `p[E] :- PartialEq[T = E], holder(…)` was
/// refused once or twice, and its bracketed query refused or answered, by the clauses' order.
pub(super) fn relation_type_params(kb: &KnowledgeBase, relation: Symbol) -> Vec<(Symbol, VarId, bool)> {
    let qn = kb.qualified_name_of(relation).to_string();
    let mut out: Vec<(Symbol, VarId, bool)> = Vec::new();
    for rid in kb.rule_ids_by_qn(&qn) {
        for &(name, d) in kb.rule_type_params(rid) {
            let guarded = type_param_is_guarded(kb, rid, d);
            if let Some(seen) = out
                .iter_mut()
                .find(|(n, _, _)| kb.local_name_of(*n) == kb.local_name_of(name))
            {
                seen.2 |= guarded;
                continue;
            }
            let Some(var) = relation_type_param_var(kb, relation, name) else { continue };
            out.push((name, var, guarded));
        }
    }
    out
}

/// WI-714 — the lub of ONE column's type across two clauses, where a clause that
/// leaves the column UNCONSTRAINED contributes no information.
///
/// A clause types a head parameter only where a body goal constrains it (an
/// operation parameter, an entity field). A parameter whose only occurrence is a
/// RULE subgoal gets no type at all — rule subgoals do not type their arguments —
/// so [`relation_clause_columns`] mints it as a fresh raw `Var::Global`. That is the
/// ABSENCE of a type, not a rival type, and it must not veto the lub. [`join_types`]
/// already returns the other side for its own `TypeVar` inference wildcard, but does
/// not recognize a raw `Var::Global` (whose type-dispatch tag is `None`), so it would
/// climb the lattice, find the column incomparable, and report it disjoint.
/// `resolved_var` is the same seam [`relation_reference_type_applied`] uses to spot an
/// unconstrained column (there: accept the argument and narrow to its type).
///
/// This is what makes a RECURSIVE relation citable by name. In
/// `anc(?c, ?e) :- parent(of: ?c, is: ?m), anc(?m, ?e)` the column `e` is typed only
/// by the rule's OWN recursive self-reference, so it is unconstrained in that clause
/// and takes String from the base clause — the fixpoint answer, reached without an
/// assume-then-check iteration precisely BECAUSE a self-reference contributes nothing
/// to begin with. It covers mutual recursion (and a plain rule subgoal) for the same
/// reason, neither of which a self-reference-specific rule would catch.
///
/// Returns the informative side WITHOUT binding, mirroring `join_types`' own wildcard
/// arm, which likewise returns the other side rather than unifying: the columns are
/// lubbed independently, slot by slot, so nothing here should pin one column's type
/// from another's.
///
/// This recognizes ONE spelling of "unconstrained", the raw `Var::Global`, and that is
/// deliberate — WI-741 retired the second. A column left open as an uninstantiated
/// SPEC TYPE PARAMETER (`rule r(?x) :- eq(?x, "root")` typed `?x` at
/// `anthill.prelude.PartialEq.T`, a `Term::Ref` to the parameter symbol) used to reach
/// `join_types` and be reported disjoint against a concrete column, though both
/// clauses plainly meant `String`. [`relation_clause_columns`] now normalizes it into
/// the raw `Var::Global` at the producer, so do NOT add a second recognizer here: a
/// parameter arriving at this function again means the producer stopped normalizing,
/// and the lub is the wrong place to learn it.
///
/// A VARIABLE INSIDE THE TYPE is the same absence one level down, and is met the same way.
/// A clause that takes a list apart types its column `List[T = t]` at a variable of its
/// own — `rule kind(?l, ?k) :- ?l <=> nil, …` beside `rule kind(?l, ?k) :- ?l <=> cons(head:
/// ?h, tail: ?t), …` is two such clauses — and [`join_types`] reads two variables, or a
/// variable and a sort, as incomparable: the relation was refused at its citation for
/// "disjoint types for column `l`". So where the two types have no join as written, one is
/// matched against the other ([`pin_type_vars`], either way round), which binds a clause's
/// own variable to what the other clause says there and never binds a sort's parameter.
/// `met` keeps those bindings for the columns still to come, so a variable two columns of
/// one clause share is bound once.
fn join_column_types(
    kb: &mut KnowledgeBase,
    met: &mut Substitution,
    a: Value,
    b: Value,
) -> Option<Value> {
    let (a, b) = if met.is_empty() {
        (a, b)
    } else {
        (walk_type_deep_value(kb, met, &a), walk_type_deep_value(kb, met, &b))
    };
    if resolved_var(kb, &a).is_some() {
        return Some(b);
    }
    if resolved_var(kb, &b).is_some() {
        return Some(a);
    }
    if let Some(joined) = join_types(kb, a.clone(), b.clone()) {
        return Some(joined);
    }
    let pinned = [(&b, &a), (&a, &b)].into_iter().find_map(|(ty, bound)| {
        let mut trial = met.clone();
        pin_type_vars(kb, &mut trial, ty, bound).then_some(trial)
    })?;
    *met = pinned;
    Some(a)
}

/// WI-714 — assemble the `Relation[T = schema, E = {Error}]` value type from a final
/// (post-subtraction) column list: dedup by name (a nonlinear head var is ONE
/// column), `Unit` for zero columns, else the named tuple.
/// Shared by both citation positions.
fn relation_type_from_columns(
    kb: &mut KnowledgeBase,
    sym: Symbol,
    columns: Vec<ClauseColumn>,
    sp: crate::span::SourceSpan,
    span: Option<Span>,
) -> Result<Value, TypeError> {
    // Dedup by column NAME: a nonlinear head variable (`twin(?n, ?n)`) fills two
    // slots but is ONE logical column (same var ⟹ same name) — keep the first.
    let mut seen_names: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
    let columns: Vec<(Symbol, Value)> = columns
        .into_iter()
        .filter(|c| seen_names.insert(c.name))
        .map(|c| (c.name, c.ty))
        .collect();
    let relation_sym = kb
        .try_resolve_symbol("anthill.prelude.Relation")
        .ok_or(TypeError::UnresolvedName { span, name: sym })?;
    // The EFFECT-ROW param `E` is pinned to `{Error}` — running a relation is not pure
    // (search can raise, 026.1 `execute effects Error`), and the `provides LogicalStream[T,
    // E]` edge threads this row so every inherited Stream op types at `{Error}`, not `{}`
    // (Typing §3). Pinned HERE (at the value site), not on the sort — a concrete override on
    // the abstract sort op would widen it (WI-347); the sort threads `E` abstractly.
    let error_row = error_effect_row(kb);
    Ok(assemble_relation_type(
        kb,
        relation_sym,
        &columns,
        error_row,
        sp,
    ))
}

/// WI-714 — the canonical `{Error}` access-effect row (a `present(Error)` effects row), the
/// floor every relation value carries (running a query can raise, 026.1 `execute effects
/// Error`). `None` only if `anthill.prelude.Error` is unresolvable (prelude not loaded).
fn error_effect_row(kb: &mut KnowledgeBase) -> Option<Value> {
    kb.try_resolve_symbol("anthill.prelude.Error").map(|es| {
        let label = kb.make_sort_ref(es);
        Value::term(kb.build_canonical_effects_rows(&[label]))
    })
}

/// WI-714 — assemble `Relation[T = <schema from `columns`>, E = <effect_row>]`. The schema is
/// `Unit` for no columns, else the named tuple keyed by the column symbols in the GIVEN order
/// (NOT re-sorted, so the type's field order matches the runtime materialized row). `effect_row` binds the sort's effect-row param
/// (`sort_param_is_effect_row`) when `Some` — `{Error}` for a fresh relation reference
/// ([`relation_type_from_columns`]). `make_parameterized_type`'s producer flip makes the base
/// sort the functor; `parameterized_value` keeps a ground schema hash-consed and a
/// denoted-bearing one occurrence-carried.
///
/// WI-732: a PROJECTION no longer comes through here. It used to, to re-pin
/// `Relation[T = <projected>, E = <receiver's, FLOORED to {Error} if absent>]` as a typer
/// stamp; `project_run`'s signature now states `E = r.E` directly, as `where_run` /
/// `join_run` do, so the receiver's row THREADS instead of being re-pinned. That floor was
/// load-bearing only for a receiver whose type omits `E` — an under-specified relation type,
/// which already fails the same way when consumed without a projection.
pub(super) fn assemble_relation_type(
    kb: &mut KnowledgeBase,
    relation_sym: Symbol,
    columns: &[(Symbol, Value)],
    effect_row: Option<Value>,
    sp: crate::span::SourceSpan,
) -> Value {
    let schema = relation_schema_type(kb, columns, sp);
    let params = sort_type_params_as_pairs(kb, relation_sym);
    let mut bindings: Vec<(Symbol, Value)> = Vec::with_capacity(params.len());
    let mut schema = Some(schema);
    for (psym, _) in params.iter() {
        let short = short_name_of(kb.local_name_of(*psym)).to_string();
        if sort_param_is_effect_row(kb, relation_sym, &short) {
            if let Some(e) = &effect_row {
                bindings.push((*psym, e.clone()));
            }
        } else if let Some(s) = schema.take() {
            // The first value parameter is the schema `T`.
            bindings.push((*psym, s));
        }
    }
    let base = kb.make_sort_ref(relation_sym);
    parameterized_value(kb, base, &bindings, sp, None)
}

/// WI-731 — what a relation schema's columns ARE, as the parenthetical every "no such
/// column" refusal appends. ONE owner, because there are now two such refusals — the
/// projection's ([`projection_columns`]) and the rename's ([`rename_schema_type`]) — and the
/// EMPTY case is the half that is easy to get wrong twice.
///
/// A ZERO-COLUMN schema gets its own sentence rather than an empty list. It is a reachable
/// operand since WI-20260818-YQB1Y — `Unit` now means zero columns and ONLY zero columns, so
/// a membership relation lands in both refusals for EVERY member — and "(its columns are: )"
/// reads as a rendering bug rather than as the fact that there is nothing there. That was
/// fixed at the projection site and left standing at the rename site one function over, which
/// is why the wording lives here now instead of at either.
fn schema_columns_tail(kb: &KnowledgeBase, fields: &[(Symbol, Value)]) -> String {
    if fields.is_empty() {
        return "it has NONE — a membership relation's schema is `Unit`, which is zero \
                columns, so there is nothing there to name"
            .to_string();
    }
    format!(
        "its columns are: {}",
        fields
            .iter()
            .map(|(f, _)| short_name_of(kb.local_name_of(*f)).to_string())
            .collect::<Vec<_>>()
            .join(", ")
    )
}

/// WI-714 (proposal 052) — PROJECTION `r.(f1, f2)`. The projected `Relation[T', E]`
/// TYPE for selecting `projections` (an ordered `(result-key, source-column-short-name)`
/// map — bare `r.(f)` auto-labels result = source, rename `r.(a: f)` differs) from a
/// relation whose type is `recv_ty`. The receiver's schema `T` (a named tuple, or `Unit`
/// for a membership relation, which has no column to select) supplies each kept column's
/// TYPE; the projected schema is `Unit` for no kept column, else the named tuple keyed by
/// the RESULT keys. The
/// access-effect row `E` threads through unchanged (projection runs no extra search).
/// `None` when the receiver is not a Relation, its schema is not a named tuple, or a
/// source names no column — the caller then falls through (dot dispatch →
/// `DotDispatchNoMatch`; the tuple pre-check → ordinary tuple typing).
fn projection_columns(
    kb: &KnowledgeBase,
    schema: &Value,
    projections: &[(Symbol, String)],
) -> Result<Vec<(Symbol, Value)>, String> {
    // WI-1128: read by the shared [`schema_fields`], phrased here.
    //
    // WI-20260818-YQB1Y — REACHED FROM BOTH SURFACES NOW. It used to be reachable only from a
    // WRITTEN `Project[T, Keep]`, because on the dot surface `r.(f)` 1-collapsed at convert
    // time to `r.f` (§6.8) and a one-column receiver never built a projection at all — so
    // `ages.(age)` fell through to dot dispatch and reported "no such member"
    // (WI-20260818-7X7NK). `.( )` no longer collapses, so a single-member projection over a
    // one-column relation is an ordinary projection and selects `age` by name.
    //
    // WI-20260818-7X7NK — AND THE FAILING DIRECTION REACHES THE DOT SURFACE TOO. The `Err`
    // below used to be dot-surface-unreachable for a different reason than the collapse: a
    // member that names no column does not type as a dot access either, so the FIELD failed
    // one level down and its "no such member" short-circuited the tuple before any projection
    // was recognized. [`projection_column_errors`] calls this ahead of that
    // short-circuit, so the sentence below is what the author of `r.(nosuch)` reads.
    let fields = schema_fields(kb, schema).ok_or_else(|| {
        format!(
            "`Project` cannot select from operand `T`: {}",
            not_a_schema_tail(kb, schema)
        )
    })?;
    // Resolve each source column against the schema by SHORT name — the schema field
    // symbol IS the runtime column symbol (both from `rule_head_var_slots`), so this is
    // the schema's own field lookup (WI-638 mode 3), not a cross-scope compare (WI-672).
    let mut proj_columns: Vec<(Symbol, Value)> = Vec::with_capacity(projections.len());
    for (result_key, source) in projections {
        let col_ty = fields
            .iter()
            .find_map(|(f, t)| (short_name_of(kb.local_name_of(*f)) == *source).then(|| t.clone()))
            .ok_or_else(|| {
                format!(
                    "the projection selects column `{source}`, which the relation's schema \
                     does not have ({})",
                    schema_columns_tail(kb, &fields)
                )
            })?;
        proj_columns.push((*result_key, col_ty));
    }
    Ok(proj_columns)
}

/// WI-732 — the projection's KEEP SPEC, read back out of TYPE position. `Keep` is a
/// named-tuple TYPE whose field name is each RESULT key and whose component is a `denoted`
/// carrying the SOURCE column's name — `Keep = (person: "name", years: "age")` for
/// `r.(person: name, years: age)`. A named tuple is the natural carrier because the keep spec
/// IS a map from result key to source name, and there are no singleton types (WI-759), so the
/// source name reaches type position only as a denoted.
fn keep_spec_projections(
    kb: &KnowledgeBase,
    keep: &Value,
) -> Result<Vec<(Symbol, String)>, String> {
    let TypeExtractor::NamedTuple(fields) = extract_type(kb, keep) else {
        return Err(
            "`Project` operand `Keep` must be a named-tuple type mapping each result \
                    key to its source column name (`Keep = (person: \"name\")`)"
                .to_string(),
        );
    };
    let projections: Vec<(Symbol, String)> = fields
        .iter()
        .map(|(result_key, source)| {
            denoted_name(kb, source)
                .map(|s| (*result_key, s))
                .ok_or_else(|| {
                    format!(
                    "`Project` keep-spec entry `{}` must name its source column as a string in \
                     type position (a `denoted`), which is how a compile-time name reaches a \
                     type argument",
                    short_name_of(kb.local_name_of(*result_key))
                )
                })
        })
        .collect::<Result<_, _>>()?;
    // WI-763 — a duplicate RESULT key. The dot surface rejects this at parse
    // (`validate_projection_labels` on `r.(a: f1, a: f2)`), but a WRITTEN `Keep` does not pass
    // through that check — so the two keys would silently reach `relation_schema_type` and build a
    // schema with two `a` columns, which no field lookup can then answer unambiguously.
    // Checked here so the invariant holds for BOTH surfaces of the same spec rather than only
    // the one that happens to route through the parser.
    // WI-805 added the same rule to the tuple TYPE and the tuple LITERAL
    // (`check_label_unique`), which is where this comment used to say "a named-tuple
    // TYPE carries duplicate field names without complaint". That is now true only of a
    // DERIVED schema — one this code builds — which is exactly what this check covers, and
    // `concat_named_tuple_types` covers for the merging case.
    // INSTRUMENTED, not assumed: a `panic!` on this branch was run against the full workspace
    // suite (3354 tests) and NEVER FIRED. A written `Keep` is a tuple type and so is refused a
    // stage earlier now; a derived one arrives from `concat_named_tuple_types` (which refuses
    // colliding names itself) or from `Project` (which runs this check). So this guard has no
    // live witness and cannot be given one from source today. KEPT anyway: it answers for a
    // producer the parse-stage rule cannot see, and the alternative is a silent duplicate-keyed
    // schema — the exact failure WI-763 measured here.
    // Compared by SHORT name for the same reason `projection_columns` resolves source columns
    // that way: these are one tuple's own field labels, so this is a within-schema field
    // comparison (WI-638 mode 3), not a cross-scope symbol identity (WI-672).
    for (i, (key, _)) in projections.iter().enumerate() {
        let key_name = short_name_of(kb.local_name_of(*key));
        if projections[..i]
            .iter()
            .any(|(k, _)| short_name_of(kb.local_name_of(*k)) == key_name)
        {
            return Err(format!(
                "`Project` keep spec names the result key `{key_name}` twice; each key is a \
                 distinct column of the projected schema, so it must appear once"
            ));
        }
    }
    Ok(projections)
}

/// WI-731 — the SOURCE COLUMN each entry of a `Rename` map names, read out of TYPE position.
///
/// THE CHANNEL, AND WHY IT IS NOT A DENOTED. `Project` carries its sources as `denoted`
/// strings (`Keep = (person: "name")`) because the surface `r.(person: name)` writes a bare
/// member that has no value; `rename`'s surface writes `r.rename(who: r.name)`, whose operand
/// IS a value — the one-column relation `r.name`. So the source name arrives as that
/// relation's SCHEMA, `Relation[T = (name: String)]`, and no denoted is needed.
///
/// THAT ONLY WORKS BECAUSE OF WI-20260818-YQB1Y. Until the schema 1-collapse was dropped,
/// `r.name` typed as `Relation[T = String]` — the column's NAME was nowhere in the type — and
/// a captured source therefore could not reach type position at all. That is the premise this
/// ticket's "blocked on the macro face" note was written on, and dropping the collapse
/// retired it: the ordinary variadic-capture face (proposal 056 §2.1, `fix`'s shape) now
/// carries a column name to the type level, with no compile-time macro and nothing keyed on
/// `rename`'s identity.
///
/// LOUD on every shape that is not exactly one column: a non-relation operand, a whole
/// relation (`r.rename(who: r)` — which column?), and a membership relation (none).
fn rename_map_sources(kb: &KnowledgeBase, map: &Value) -> Result<Vec<(Symbol, String)>, String> {
    let TypeExtractor::NamedTuple(entries) = extract_type(kb, map) else {
        return Err(
            "`Rename` operand `Map` must be the record of renames — each entry `newName: \
             r.oldName`, whose value is the ONE-COLUMN relation naming the source column"
                .to_string(),
        );
    };
    let relation_sym = kb.try_resolve_symbol("anthill.prelude.Relation");
    let mut out: Vec<(Symbol, String)> = Vec::with_capacity(entries.len());
    for (result_key, operand) in entries.iter() {
        let key_name = short_name_of(kb.local_name_of(*result_key));
        let describe = |what: &str| {
            format!(
                "`rename` entry `{key_name}` must name ONE source column as a single-column \
                 relation (`{key_name}: r.oldName`), {what}"
            )
        };
        if sort_functor_of_view(kb, operand) != relation_sym {
            return Err(describe(&format!(
                "but its value is `{}`, which is no relation at all",
                type_display_name_value(kb, operand)
            )));
        }
        let schema = extract_type_param(kb, operand, "T").ok_or_else(|| {
            describe("but its relation type states no schema `T` to read the column name from")
        })?;
        let fields = schema_fields(kb, &schema)
            .ok_or_else(|| describe(&format!("but {}", not_a_schema_tail(kb, &schema))))?;
        match fields.as_slice() {
            [(f, _)] => out.push((*result_key, short_name_of(kb.local_name_of(*f)).to_string())),
            [] => {
                return Err(describe(
                    "but its relation is a MEMBERSHIP relation, which has no column to rename",
                ))
            }
            many => {
                return Err(describe(&format!(
                    "but its relation has {} columns ({}) — project the one first (`{key_name}: \
                     r.{}`)",
                    many.len(),
                    many.iter()
                        .map(|(f, _)| short_name_of(kb.local_name_of(*f)).to_string())
                        .collect::<Vec<_>>()
                        .join(", "),
                    short_name_of(kb.local_name_of(many[0].0)),
                )))
            }
        }
    }
    Ok(out)
}

/// WI-731 — the TYPE of the source column one `Map` entry names, re-read off the same
/// operand [`rename_map_sources`] read the NAME from. Separate because the two answers have
/// different consumers — the name resolves the column, the type CHECKS it — and folding them
/// into one tuple would make every caller carry the half it does not use.
fn rename_source_column_type(kb: &KnowledgeBase, map: &Value, result_key: Symbol) -> Option<Value> {
    let TypeExtractor::NamedTuple(entries) = extract_type(kb, map) else {
        return None;
    };
    let operand = entries
        .iter()
        .find_map(|(k, v)| (*k == result_key).then_some(v))?;
    let schema = extract_type_param(kb, operand, "T")?;
    match schema_fields(kb, &schema)?.as_slice() {
        [(_, ty)] => Some(ty.clone()),
        _ => None,
    }
}

/// WI-731 — the INTERNAL type-level operation behind the `Rename[T, Map]` type constructor:
/// the relation SCHEMA that re-keying `Map`'s columns leaves of schema `T`.
///
/// RENAME IN PLACE, and the result keeps `T`'s ORDER. A renamed column stays where it was;
/// the ellipsis-shaped alternative (renamed columns first) is not merely uglier, it is
/// observable — kernel-language §6.7 says a destructuring binder falls back to the VALUE's
/// own component order where no tuple type is known for the pattern, which is the one reader
/// that would see the difference. (It is NOT a schema-type change: §4.5 makes permutation a
/// subtyping rule, so a permuted named tuple is the same type. That correction is recorded on
/// this ticket; the conclusion survived it, the original reason did not.) The VALUE half
/// moves with this one — `relation_rename` walks the relation's own `columns` in order.
///
/// FOUR REFUSALS, each because the silent reading is a WRONG SCHEMA rather than a crash:
/// a source naming no column of `T`; two entries renaming the SAME source; two entries with
/// the same RESULT key; and a result key colliding with a column that is not itself renamed
/// away. The last is the one worth stating — `(a, b).rename(b: r.a)` would build a schema
/// with two `b` columns, which label distinctness forbids (§4.5) and which no field lookup
/// could then answer.
pub(super) fn rename_schema_type(
    kb: &mut KnowledgeBase,
    t: &Value,
    map: &Value,
    site: &CtorReduceSite,
) -> Result<Value, String> {
    let fields = schema_fields(kb, t).ok_or_else(|| {
        format!(
            "`Rename` cannot re-key operand `T`: {}",
            not_a_schema_tail(kb, t)
        )
    })?;
    let renames = rename_map_sources(kb, map)?;
    let column_names: Vec<String> = fields
        .iter()
        .map(|(f, _)| short_name_of(kb.local_name_of(*f)).to_string())
        .collect();
    // The source column's TYPE must MATCH the column it renames — the same membership+type
    // pair `Without` checks of a captured argument, and the same reason: the `Map` entry
    // states a type, and a `Map` whose type disagrees with `T`'s column is describing a
    // different column than the one it names. It is also the only part of the foreign-source
    // hole (`r.rename(who: other.name)`, which no TYPE can see — a `Relation[T = (name: …)]`
    // states no provenance) that a type CAN close: a foreign source of the same name but a
    // different type is caught here, and only a same-name same-TYPE one reaches the runtime's
    // column-variable check.
    for (result_key, source) in renames.iter() {
        let Some((_, col_ty)) = fields
            .iter()
            .find(|(f, _)| short_name_of(kb.local_name_of(*f)) == source)
        else {
            continue; // named-no-column: reported by its own arm below, with the column list
        };
        let Some(src_ty) = rename_source_column_type(kb, map, *result_key) else {
            continue; // shape already accepted by `rename_map_sources`
        };
        let mut probe = Substitution::new();
        if !types_compatible(kb, &mut probe, &src_ty, col_ty) {
            return Err(format!(
                "`rename` renames column `{source}` from a source column of type `{}`, but \
                 the relation's `{source}` is `{}`. The source must be THIS relation's own \
                 column (`r.{source}`)",
                type_display_name_value(kb, &src_ty),
                type_display_name_value(kb, col_ty),
            ));
        }
    }
    // Resolve each SOURCE against `T` by SHORT name — a schema's field symbols and the ones
    // a rename entry's operand carries are minted in different scopes, so this is the
    // schema's own field lookup (WI-638 mode 3), not a cross-scope symbol compare (WI-672).
    // Same reading `projection_columns` takes, for the same reason.
    for (i, (result_key, source)) in renames.iter().enumerate() {
        if !column_names.iter().any(|c| c == source) {
            return Err(format!(
                "`rename` renames column `{source}`, which the relation's schema does not \
                 have ({})",
                schema_columns_tail(kb, &fields)
            ));
        }
        if let Some((prev_key, _)) = renames[..i].iter().find(|(_, s)| s == source) {
            return Err(format!(
                "`rename` renames column `{source}` twice — to `{}` and to `{}`. A column has \
                 one name in the result, so name it once",
                short_name_of(kb.local_name_of(*prev_key)),
                short_name_of(kb.local_name_of(*result_key)),
            ));
        }
        let key_name = short_name_of(kb.local_name_of(*result_key));
        if renames[..i]
            .iter()
            .any(|(k, _)| short_name_of(kb.local_name_of(*k)) == key_name)
        {
            return Err(format!(
                "`rename` names the result column `{key_name}` twice; each is a distinct column \
                 of the renamed schema, so it must appear once"
            ));
        }
    }
    // The RESULT names, in `T`'s order — a renamed column keeps its position.
    let renamed: Vec<(Symbol, Value)> = fields
        .iter()
        .map(|(f, ty)| {
            let name = short_name_of(kb.local_name_of(*f));
            let key = renames
                .iter()
                .find_map(|(k, s)| (s == name).then_some(*k))
                .unwrap_or(*f);
            (key, ty.clone())
        })
        .collect();
    // A rename onto a name a SURVIVING column already has. Checked over the RESULT rather
    // than over `T`, which is what makes the swap `(a, b).rename(a: r.b, b: r.a)` legal while
    // `(a, b).rename(b: r.a)` is not: the first leaves no duplicate, the second does.
    for (i, (f, _)) in renamed.iter().enumerate() {
        let name = short_name_of(kb.local_name_of(*f));
        if renamed[..i]
            .iter()
            .any(|(g, _)| short_name_of(kb.local_name_of(*g)) == name)
        {
            return Err(format!(
                "`rename` would leave TWO columns named `{name}` — the schema's own `{name}` is \
                 still there. Rename it too, or pick another result name (a schema's column \
                 names are distinct, §4.5)"
            ));
        }
    }
    Ok(relation_schema_type(kb, &renamed, site.sp))
}

/// WI-732 — the INTERNAL type-level operation behind the `Project[T, Keep]` type constructor:
/// the relation SCHEMA that keeping (and renaming) `Keep`'s columns leaves of schema `T`.
/// The third schema member of the family — where `Concat` merges two schemas and `Without`
/// shrinks one by a drop-set, `Project` restricts one to a keep-set — so `project_run` states
/// its own result type instead of the typer stamping it afterwards.
///
/// Shares [`projection_columns`] with the FORWARD dot/tuple recognition, so the direction that
/// decides "this IS a projection" and the direction that re-derives its schema on a re-type
/// are ONE decision procedure and cannot drift (the WI-759 `FieldOf` discipline; the drift
/// WI-758 recorded is what that discipline exists to prevent). The result is `Unit` for no
/// kept column and the named tuple of the kept ones otherwise, exactly as any relation schema
/// is typed — arity one included (WI-20260818-YQB1Y).
pub(super) fn project_schema_type(
    kb: &mut KnowledgeBase,
    t: &Value,
    keep: &Value,
    site: &CtorReduceSite,
) -> Result<Value, String> {
    let projections = keep_spec_projections(kb, keep)?;
    let columns = projection_columns(kb, t, &projections)?;
    Ok(relation_schema_type(kb, &columns, site.sp))
}

/// WI-714 (proposal 052) — synthesize the `project_run(receiver, <spec>)` call for a
/// distribute-dot projection over a relation, and TYPE IT through ordinary operation typing.
/// `project` carries no lambda, so — unlike `where`/`join` — there is no compile-time macro:
/// the typer builds the runtime call directly.
///
/// The projection travels on TWO channels, both built HERE from one `projections` list so
/// they cannot disagree (the WI-759 `field_access` shape — a `String` value argument beside a
/// `Name` denoted type argument):
///  - the VALUE channel — a `Value::Tuple` (result-key ↦ `Str(source-name)`) spliced as a
///    `Term`, the same compile-time→runtime handoff `where`/`join` use, which the runtime
///    `project_run` reads to rebuild the relation's materialized `columns`;
///  - the TYPE channel — the same map as a `Keep` type argument, a named-tuple TYPE whose
///    components are `denoted` source names. This is what makes `project_run`'s declared
///    return `Relation[T = Project[T = r.T, Keep = Keep], E = r.E]` state the projected schema
///    itself. Before WI-732 the signature declared the nominal `-> Relation[T = r.T]` — the
///    UNPROJECTED schema — and the typer stamped the real one over it, so a re-type had to be
///    intercepted by a hatch keyed on `project_run`'s own identity.
///
/// `Keep` is GROUND (hash-consed), not occurrence-carried, for WI-759's measured reason: the
/// return type is term-backed, so the type-param binding resolves through the `TermId` deep
/// σ-walk, which STOPS at a non-`Term` binding (WI-394) and would leave `Keep` an unresolved
/// var — reducing `Project` to a residual on every projection. A keep spec is closed ground
/// data, which is what hash-consing is for. (The `Value`-level walk the apply resolves a
/// return type through now SPLICES such a binding back — `splice_non_term_bindings` — so
/// that stop no longer strands it; ground is kept for the sharing reason, and dropping it is
/// unmeasured.)
///
/// `None` when this is not a projection at all — the receiver is not a `Relation`, or a source
/// names no column — so the caller falls through (dot dispatch → `DotDispatchNoMatch`; the
/// tuple pre-check → ordinary tuple typing). `Some(Err)` is a projection that failed to type,
/// which is LOUD rather than a silent fall-through.
pub(super) fn build_relation_projection(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    flow: &FlowEnv,
    recv_ty: &Value,
    recv_effects: &[Value],
    receiver_node: &Rc<NodeOccurrence>,
    projections: &[(Symbol, String)],
    occ: &Rc<NodeOccurrence>,
) -> Option<Result<TypeResult, TypeError>> {
    // The GATE — is this a projection of a relation at all? Shares `projection_columns` with
    // the `Project` reduction that computes the schema below, so "this IS a projection" and
    // "this is its schema" are one decision procedure over one lookup. The columns it returns
    // are deliberately discarded: the SIGNATURE derives the schema, and re-deriving it here
    // would be the second producer whose drift from the first this shares the lookup to
    // prevent.
    let relation_sym = kb.try_resolve_symbol("anthill.prelude.Relation")?;
    if sort_functor_of_view(kb, recv_ty) != Some(relation_sym) {
        return None;
    }
    let schema = extract_type_param(kb, recv_ty, "T")?;
    projection_columns(kb, &schema, projections).ok()?;

    // The runtime spec: a `Value::Tuple` mapping each RESULT key to its source column
    // NAME (a `Value::Str`), in projection order. `project_run` selects `r`'s column of
    // that source name and re-keys it to the result key.
    let spec_named: Vec<(Symbol, Value)> = projections
        .iter()
        .map(|(k, src)| (*k, Value::Str(src.clone())))
        .collect();
    let spec = Value::Tuple {
        pos: Vec::new().into(),
        named: spec_named.into(),
    };
    let pass = crate::kb::simp_rewrite::simp_pass(kb);
    // Splice the spec as a `Term` carrier (the `project_run` `spec: Term` slot); the
    // `Expr::Spliced` typer arm reads `inferred_type`, so stamp it (as `where`/`join` do).
    let spliced =
        NodeOccurrence::synthesized_expr(Expr::Spliced(spec), Rc::clone(occ), pass, occ.owner);
    let term_ty = Value::term(kb.make_sort_ref_by_name("anthill.reflect.Term"));
    spliced.set_inferred_type(term_ty.clone());
    let project_run = kb.try_resolve_symbol("anthill.prelude.Relation.project_run")?;
    // The keep spec in TYPE position, keyed by the callee's OWN `Keep` type-param symbol read
    // off the declaration — `seed_op_type_args` matches type-argument labels by symbol
    // IDENTITY, and an op-scoped param symbol is not the bare intern of its short name
    // (WI-708). A missing `Keep` parameter is LOUD: falling through would report `no such
    // member` for every projection in every program, naming the user's code instead of the
    // malformed declaration (the `synthesize_field_access` precedent).
    let keep_param = lookup_operation_info_full(kb, project_run).and_then(|op| {
        op.type_params
            .iter()
            .find(|(n, _)| short_name_of(kb.local_name_of(*n)) == PROJECT_KEEP_OPERAND)
            .map(|(n, _)| *n)
    });
    let Some(keep_param) = keep_param else {
        return Some(Err(projection_type_error(
            &TypeErrorContext::OperationReturn {
                op_name: project_run,
                surface: None,
            },
            Some(occ.span.span),
            &format!(
                "`anthill.prelude.Relation.project_run` must declare a `{}` type parameter — \
                 the channel a projection's keep spec travels to type position through",
                PROJECT_KEEP_OPERAND
            ),
        )));
    };
    let keep_fields: Vec<(Symbol, TermId)> = projections
        .iter()
        .map(|(k, src)| {
            let name = kb.alloc(Term::Const(Literal::String(src.clone())));
            (*k, kb.make_denoted(name))
        })
        .collect();
    let keep = Value::term(kb.make_named_tuple_type(&keep_fields));
    let pos_args = vec![Rc::clone(receiver_node), Rc::clone(&spliced)];
    let synth = NodeOccurrence::synthesized_expr(
        Expr::Apply {
            recv_type: None,
            functor: project_run,
            pos_args: pos_args.clone(),
            named_args: Vec::new(),
            type_args: vec![(Some(keep_param), keep)],
        },
        Rc::clone(occ),
        pass,
        occ.owner,
    );
    // Type the synthesized call the ordinary way, so the schema comes from the SIGNATURE.
    // The arguments are already typed — the receiver by the caller, the spec by construction —
    // so they are handed over as results rather than re-visited.
    //
    // This RE-ENTERS `check_apply_iter`, which can reach back here via
    // `check_constructor_iter` → `check_tuple_literal_constructor` →
    // `try_relation_projection_tuple`. It takes no `fuel` because it cannot cycle: the callee
    // is `project_run`, which is an operation and not a constructor (so the constructor route
    // is never taken), and both arguments arrive ALREADY TYPED as `pos_results`, so no
    // argument is re-visited and no new tuple literal can be reached. Both properties are
    // structural rather than asserted — if either changes, this needs the `fuel` counter the
    // work-loop's `push_visit` path carries.
    let pos_results = vec![
        Ok(TypeResult {
            ty: recv_ty.clone(),
            env: env.clone(),
            effects: recv_effects.to_vec(),
            node: Rc::clone(receiver_node),
        }),
        Ok(TypeResult {
            ty: term_ty,
            env: env.clone(),
            effects: Vec::new(),
            node: spliced,
        }),
    ];
    Some(check_apply_iter(
        kb,
        env,
        flow,
        &synth,
        project_run,
        &pos_args,
        &[],
        &pos_results,
        &[],
        Some(occ.span.span),
        None,
        // WI-1104: a synthesized `project_run` call standing in for a tuple field — a
        // VALUE wherever the enclosing tuple is written, goal position included.
        NodePos::Value,
        // WI-20260904-50B2K part (c): a synthesized projection shape, not a written
        // body — nothing reads what it solves.
        None,
        // Nothing hinted it: its readings are its own.
        &PathOpenings::default(),
    ))
}

/// WI-714 — the `(receiver, member-symbol, source-column-short-name)` of a tuple field that
/// is a bare single-column access `rel.c` on a relation VALUE — an `Expr::DotApply {
/// receiver, name }` (the distribute-dot's desugaring over a value receiver, zero call
/// args). `None` for any other field shape — a NON-VALUE receiver, for which `convert.rs`
/// builds `field_access` rather than `dot_apply` — so the tuple falls through to ordinary
/// tuple typing.
///
/// A BARE RULE REF IS NOT ONE OF THOSE, though this said it was. The claim was that a rule
/// ref's members "desugar to `field_access(…, Ident)` and error before reaching here — that
/// form needs a `let` binding first, the WI-443/F1 dot-access limitation `where`/`join`
/// share". MEASURED otherwise on this tree: `person_row.(name)` with no `let` loads and runs,
/// and `person_row.(nosuch)` reaches the WI-20260818-7X7NK diagnostic — which is only
/// reachable through a `Some` from here. The loader's value-rooted re-route
/// (`field_access_root_is_value`, kb/load.rs) converts it to a `DotApply`, and
/// [`projection_receiver_type`]'s `relation_ref_arg_type` rung types the bare ref. The `let`
/// limitation is real for `where`/`join`, whose lambda argument is a different shape; it was
/// carried over to projection, where it does not hold.
///
/// BOTH SPELLINGS OF THE MEMBER, because the two consumers ask different questions of it.
/// The SHORT NAME is the schema lookup key — a relation schema's field symbols and the
/// member written after the dot are minted in different scopes, so the column lookup is a
/// within-schema name compare (WI-638 mode 3), not a symbol identity (WI-672). The SYMBOL is
/// what a DIAGNOSTIC names (WI-20260818-7X7NK): `TypeErrorContext::DotProjection` locates the
/// failure by the member the author wrote, which for a RENAME `r.(a: f)` is `f` and not the
/// result key `a`.
fn relation_column_access_parts(
    kb: &KnowledgeBase,
    field: &Rc<NodeOccurrence>,
) -> Option<(Rc<NodeOccurrence>, Symbol, String)> {
    match field.as_expr()? {
        Expr::DotApply {
            receiver,
            name,
            pos_args,
            named_args,
            type_args,
        } if pos_args.is_empty() && named_args.is_empty() && type_args.is_empty() => Some((
            Rc::clone(receiver),
            *name,
            short_name_of(kb.local_name_of(*name)).to_string(),
        )),
        _ => None,
    }
}

/// WI-714 — the `Relation[T]` type of an argument that a SIBLING CALLBACK PARAM projects
/// (`join(r1, r2, cond: (c: r1.T, q: r2.T) -> Bool)`): a let-bound relation var (env), a
/// bare rule reference (a `Relation` value, WI-714 C2, never in the value env), or a
/// computed relation the node already carries stamped (WI-750). Composed from the
/// [`varref_arg_env_type`] / [`relation_ref_arg_type`] readers, env first — a still-flexible
/// env binding is the live one, a stamp only a fallback.
///
/// TWO CONSUMERS, both wanting the same thing — a receiver's `Relation[T]`: the row-lambda
/// hint path ([`known_arg_types_and_staged`]) and the relation-projection recognizer
/// ([`try_relation_projection_tuple`]). WI-762 removed only the recognizer's use of this to
/// find the LOWERED receiver NODE (that now comes from the `DotApply` frame's own record);
/// the TYPE still comes from here, and it must, because the rung ORDER is load-bearing:
/// env FIRST, stamp only as a fallback. A let-bound receiver's env binding is the live,
/// still-refinable one while the stamp is a snapshot, so reading the stamp alone can compute
/// a projected schema from a stale type.
pub(super) fn projection_receiver_type(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    receiver: &Rc<NodeOccurrence>,
) -> Option<Value> {
    varref_arg_env_type(kb, env, receiver)
        .or_else(|| relation_ref_arg_type(kb, receiver))
        .or_else(|| receiver.inferred_type())
}

/// WI-714 (proposal 052) — synthesize the projected relation for the named tuple a
/// MULTI-member distributive projection `r.(f1, f2)` (rename `r.(a: f1, …)`) desugared
/// into (§6.8).
///
/// RECOGNIZED BY PROVENANCE, not by shape (WI-762). `convert.rs` desugars `r.(f1, f2)` to
/// `(f1: r.f1, f2: r.f2)` — a term IDENTICAL to that tuple written by hand — and marks the
/// result. Before the mark this function inferred projection-hood from the fields' shape
/// plus a SOURCE-SPAN comparison of their receivers, which is what told ONE receiver
/// duplicated by the desugaring from two the author wrote. Every field of a marked tuple
/// carries the same receiver BY CONSTRUCTION, so the first field's receiver is THE
/// receiver and there is nothing to compare.
///
/// THE NARROWING THIS MADE DELIBERATE: a HAND-WRITTEN `(name: r.name, age: r.age)` is no
/// longer read as a projection. It is a tuple, and it types as one — a tuple of two
/// independent single-column relations. Proposal 052:182 introduced the shape-based
/// reading explicitly as the stopgap "until `.( )` lands"; `.( )` landed as WI-639, so the
/// stopgap has served its purpose. 052:184-187 states the positive rule that replaces it:
/// projection is the distribute-dot, and anything COMPUTED per row is written functionally
/// with `.map`, which yields a plain `Stream` rather than a `Relation`. Nothing in the
/// corpus relied on the old reading; the one hand-written instance
/// (`wi714_project_two_written_receivers_stay_a_tuple`) asserts the tuple reading, and now
/// gets it structurally rather than by a span compare.
///
/// The gate is a SURFACE FORM, which is what keeps it inside the rule the deleted doc block
/// stated and was the only citation of: "keying a typer decision on a domain op's identity is
/// what the `join` → `Concat` discipline forbids". An operation's identity is an OPEN set the
/// stdlib owns — branching on it means editing the typer to add `leftJoin`. A surface form is
/// a CLOSED set the grammar owns, and branching on it is what an IR variant is for.
///
/// Returns `None` — ordinary tuple typing — when the tuple is not marked, or when a field
/// is not a bare column access. The latter is the NON-VALUE receiver: `convert.rs` builds
/// `field_access` rather than `dot_apply` for it (`is_value_receiver`), and a projection
/// over e.g. a type-level receiver is not a relation projection.
pub(super) fn try_relation_projection_tuple(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    flow: &FlowEnv,
    positional: usize,
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    named_results: &[Result<TypeResult, TypeError>],
    occ: &Rc<NodeOccurrence>,
) -> Option<Result<TypeResult, TypeError>> {
    if !matches!(
        occ.as_expr(),
        Some(Expr::Constructor {
            from_projection: true,
            ..
        })
    ) {
        return None;
    }
    // A TOTAL guard, not a `debug_assert`. Both conditions are implied by the mark —
    // `convert.rs` builds the projection tuple with named args only, and never with none —
    // but an assert compiles out, and the release-mode consequence of a violation is that a
    // positional field is SILENTLY DROPPED from the synthesized projection. Falling through
    // to ordinary tuple typing is the safe reading of a shape this function does not
    // understand.
    //
    // WI-20260818-YQB1Y — the floor moved from TWO named args to ONE. `convert.rs` used to
    // 1-collapse `r.(f)` to the scalar `r.f` before any tuple existed, so a marked tuple
    // always had ≥2 fields; it now builds and marks the one-field tuple too, and a
    // single-member projection is recognized HERE rather than falling through to dot
    // dispatch's single-column arm. Both surfaces still agree — `r.f` and `r.(f)` each yield
    // `Relation[T = (f: …)]` — because both end at [`build_relation_projection`].
    if positional > 0 || named_args.is_empty() {
        return None;
    }
    let mut receiver: Option<Rc<NodeOccurrence>> = None;
    let mut projections: Vec<(Symbol, String)> = Vec::with_capacity(named_args.len());
    for (label, field) in named_args {
        let (recv_occ, _member, source) = relation_column_access_parts(kb, field)?;
        match &receiver {
            None => receiver = Some(recv_occ),
            // WI-814 made this WRITABLE — see the note below.
            Some(first) if !views_structurally_equal(kb, first, &recv_occ) => {
                return Some(Err(projection_type_error(
                    &TypeErrorContext::DotProjection { member: *label },
                    Some(occ.span.span),
                    "internal: this tuple is marked as a distributive projection `.( )`, whose \
                     fields share ONE receiver by construction, but its fields' receivers are \
                     structurally different. A rewrite (`@[simp]`) changed one field's receiver \
                     without clearing the mark.",
                )));
            }
            Some(_) => {}
        }
        projections.push((*label, source));
    }
    let receiver = receiver?;
    let columns = projections
        .iter()
        .map(|(_, src)| src.as_str())
        .collect::<Vec<_>>()
        .join(", ");
    // VERIFIED, not assumed (the loop above) — every field shares this receiver, so taking
    // the FIRST field's receiver is sound and not merely licensed by the mark. The hazard
    // the check closes: the mark rides through rewrites (`simp_rewrite::reassemble` carries
    // `from_projection`), so a `@[simp]` rule that rewrote ONE field's receiver would leave a
    // marked tuple whose fields disagree, and this would have projected the first and
    // SILENTLY DROPPED the rest.
    //
    // The comparator is `views_structurally_equal` and there is deliberately NO second one
    // beside it. It became usable here only with WI-814: a computed receiver
    // (`r.where(lambda c -> …)`) nests a LAMBDA in its args, and `Expr::Lambda` used to fall
    // to `occ_head`'s `_ => ViewHead::Opaque` arm, which has no `(Opaque, Opaque)` equal arm
    // — sound for a MATCHING predicate, a false negative as an IDENTITY test, and it
    // rejected all ten `wi714_project` tests. WI-814 gave `Lambda` (and the Pattern-kind
    // `param` it binds) the head its loader-emitted term twin already had.
    //
    // Two other tools were tried and are the wrong shape; recorded so neither is reached for
    // again:
    //  - `occurrence_to_term` (and the memoizing `cached_term` wrapper it then had):
    //    answers a pure question by MUTATING the KB, and that cache "owns the single `+1`
    //    … and never releases it (pin-for-lifetime)", so each comparison pinned a term for
    //    the KB's life. It is also a GOAL-POSITION reifier — an args-bearing
    //    `Expr::DotApply` (`r.where(λ)`) takes its `debug_assert!(false)` arm and yields
    //    `Term::Bottom`, so in RELEASE two DIFFERENT computed receivers would both reify to
    //    ⊥ and compare EQUAL. WI-815 DELIVERED the half of this that was actionable: the
    //    wrapper and its cache are gone, and the one caller that wanted structural identity
    //    (value-fact dedup) reads a `GoalKey` — the same answer this note reached.
    //  - a hand-rolled `for_each_child` walk: a second comparator, diverging on first
    //    contact with a carrier `views_structurally_equal` already handles.
    //
    // WHY AN ERROR AND NOT A FALL-THROUGH to ordinary tuple typing. Divergence here is an
    // INTERNAL INVARIANT VIOLATION (convert.rs built the fields from one receiver), not a
    // program the author could write — an unmarked tuple of two receivers is a tuple and
    // never reaches this function. So the reachable cause is a compiler bug, and the
    // "safe reading of a shape this function does not understand" that the positional guard
    // above takes does not apply: falling through would type a mis-rewritten projection as
    // two independent single-column relations and say nothing.
    let lowered = receiver.lowered_receiver();
    let recv_ty = projection_receiver_type(kb, env, &receiver);
    let (Some(receiver), Some(recv_ty)) = (lowered, recv_ty) else {
        return Some(Err(projection_type_error(
            &TypeErrorContext::DotProjection {
                member: projections[0].0,
            },
            Some(occ.span.span),
            &format!(
                "this is a column projection `({columns})` over ONE receiver, but the \
                 receiver's typed form is not available here, so the projected schema cannot \
                 be computed. Bind the receiver with a `let` first \
                 (`let r = …; r.({columns})`)."
            ),
        )));
    };
    // The receiver's EFFECTS. Every field is a single-column projection of the SAME
    // receiver, and a single-column projection's effects ARE the receiver's (projection
    // adds no search — the dot-dispatch mode threads `recv.effects` through unchanged), so
    // the first typed field carries exactly what a multi-column projection must incur.
    // Reading them here is what lets the receiver be COMPUTED (WI-732): the pre-WI-732
    // leaf-only recognizer could hardcode `&[]` because a let-bound var / bare rule ref is
    // pure, and left threading a computed receiver's effects as an explicit follow-up NOTE.
    //
    // `.expect` rather than a default: `check_constructor_iter` runs `collect_arg_errors`
    // before routing here, so every result is already `Ok` — the file's own idiom for a
    // slot the aggregator has already guaranteed.
    let recv_effects: &[Value] = named_results
        .first()
        .map(|r| r.as_ref().expect("aggregator").effects.as_slice())
        .unwrap_or(&[]);
    build_relation_projection(
        kb,
        env,
        flow,
        &recv_ty,
        recv_effects,
        &receiver,
        &projections,
        occ,
    )
}

/// WI-20260818-7X7NK — the diagnostic for a `.( )` projection that names no column of the
/// relation it projects. Called from the `TypeBuildFrame::Constructor` arm AHEAD of its
/// `collect_arg_errors`, because the defect is that the field's own error arrives first and
/// is about the wrong question — and it arrives THERE, not at `check_constructor_iter`'s own
/// aggregator, which a failing field never reaches.
///
/// THE ROUTE IT REPLACES. `r.(nosuch)` desugars (§6.8) to the marked tuple
/// `(nosuch: r.nosuch)`, so the projection is recognized at the TUPLE
/// ([`try_relation_projection_tuple`]) while `r.nosuch` is typed as an ordinary member
/// access one level down. `nosuch` is no column and no member, so dot dispatch fails and
/// `collect_arg_errors` surfaces "no such member (dot dispatch)" — a TRUE sentence about a
/// question the author did not ask. They wrote a column selection and were told their
/// relation has no METHOD of that name.
///
/// PER FIELD, AND IT REPLACES NOTHING IT DID NOT ANSWER. This returns the projection's
/// COMPLETE error list, in field order, with only the fields it can re-ask rewritten and
/// every other error kept verbatim for the caller to aggregate. It was first written to pick
/// the FIRST failing field and return that one error, and both halves of that were wrong:
/// `r.(takeN, nosuch)` reported `nosuch` through dot dispatch again — the very defect, one
/// coordinate (field order) over, on a surface where the order is the author's arbitrary
/// choice — and `r.(nosuch, takeN)` DROPPED `takeN`'s arity error entirely. Neither is
/// visible to a fixture whose fields all fail the same way, which is why every arm of the
/// first cut agreed with it.
///
/// `None` when nothing was rewritten, so the ordinary aggregator runs unchanged rather than
/// this cloning an identical list.
///
/// THREE GATES, and the order is the whole justification:
///  1. the SURFACE FORM — `Expr::Constructor { from_projection: true }`, the mark
///     `convert.rs` leaves on the desugared tuple (WI-762). A grammar-owned closed set, which
///     is what [`try_relation_projection_tuple`] already keys its typing decision on, so a
///     hand-written `(nosuch: r.nosuch)` is untouched and keeps dot dispatch's message.
///  2. the FIELD's failure is `DotDispatchNoMatch` for that field's OWN member — see below.
///  3. the receiver's SORT is `Relation`. This is the same gate
///     [`build_relation_projection`] uses to decide projection-vs-tuple in the first place —
///     not a new one — and it is inside the standing "nothing keys on an operation's
///     identity" discipline for the reason that discipline exists: an op identity is an OPEN
///     set the stdlib owns, while `Relation` is one kernel sort, named by §6.8 and declared
///     in `stdlib/anthill/prelude/relation.anthill`. Nothing here keys on a Relation
///     OPERATION.
///
/// WHY IT DOES NOT SWALLOW THE MEMBER READING. §6.8 admits ANY member after `.(`, not only
/// a column — `r.(isEmpty)` is the tuple `(isEmpty: Bool)` and stays one. So the message
/// says BOTH things: no column of that name, and no member either.
///
/// WHICH IS WHY THE FIELD'S FAILURE MUST BE `DotDispatchNoMatch` AND NOTHING ELSE. "The
/// field failed" is NOT "the member does not exist", and reading it as such makes the second
/// clause a LIE. MEASURED: `r.(takeN)` fails because `Stream.takeN` needs its `n` argument —
/// the member is reachable, the repair is to supply it — and an unfiltered read reported "no
/// member `takeN` is reachable on it either", destroying the arity error that said what to
/// do. The same shape covers a requirement/coherence refusal, an effect mismatch, and — the
/// sharpest case — `TypeErrorContext::DotProjection`'s OWN first population (WI-759: the
/// member resolves but its type does not), which this very context is shared with.
///
/// `None` per field, too, for a non-`Relation` receiver, and that is not a gap: over an
/// entity or a tuple, `x.(nosuch)` IS a member lookup by §6.8 and dot dispatch's message —
/// which names the receiver's own sort — is the accurate one. The projection is still
/// located, because `convert.rs` mints every distributed accessor with the WHOLE `.( )` span.
pub(super) fn projection_column_errors(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    positional: usize,
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    named_results: &[Result<TypeResult, TypeError>],
    occ: &Rc<NodeOccurrence>,
) -> Option<Vec<TypeError>> {
    if !matches!(
        occ.as_expr(),
        Some(Expr::Constructor {
            from_projection: true,
            ..
        })
    ) {
        return None;
    }
    // THE SAME TOTAL GUARD [`try_relation_projection_tuple`] takes, mirrored deliberately: a
    // marked constructor with a POSITIONAL field is a shape the projection path refuses to
    // interpret, so this must not speak for it either. It also bounds what the caller's early
    // return can drop — the frame splits one result list at `pos_args.len()`, so `positional
    // == 0` means there are no positional results beside these, and returning here in their
    // place loses nothing. Both are implied by `convert.rs` building projections named-only;
    // neither is a type-level fact, which is why the recognizer states it as a guard.
    if positional > 0 || named_args.is_empty() {
        return None;
    }
    if named_results.iter().all(|r| r.is_ok()) {
        return None;
    }
    let mut errors: Vec<TypeError> = Vec::new();
    let mut rewrote = false;
    for (idx, result) in named_results.iter().enumerate() {
        let Err(err) = result else { continue };
        match named_args
            .get(idx)
            .and_then(|(_label, field)| projection_column_error(kb, env, field, err, occ))
        {
            Some(rewritten) => {
                errors.push(rewritten);
                rewrote = true;
            }
            None => errors.push(err.clone()),
        }
    }
    rewrote.then_some(errors)
}

/// WI-20260818-7X7NK — ONE field of a marked `.( )` projection, re-asked as the column
/// selection the author wrote. `None` leaves `err` exactly as it is; see
/// [`projection_column_errors`] for what each gate is and why.
fn projection_column_error(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    field: &Rc<NodeOccurrence>,
    err: &TypeError,
    occ: &Rc<NodeOccurrence>,
) -> Option<TypeError> {
    let (receiver, member, source) = relation_column_access_parts(kb, field)?;
    // THE FAILURE'S VARIANT, checked against THIS field's own member. Anything else — an
    // arity error on a member that does exist, a requirement refusal, an unreadable member
    // type — is a failure whose own message is the actionable one, and re-asking it as a
    // column lookup would both destroy that message and assert a falsehood about
    // reachability. The symbol compare cannot itself disable the gate: both sides read
    // `*name` off the SAME `Expr::DotApply` occurrence (the frame binds the member it was
    // pushed for; `relation_column_access_parts` reads it back off this very node), so it is
    // a free conservative guard rather than a second question. The WI-672 short-name hazard
    // lives in the SCHEMA lookup below, which is a short-name compare for that reason.
    if !matches!(err, TypeError::DotDispatchNoMatch { member: m, .. } if *m == member) {
        return None;
    }
    let recv_ty = projection_receiver_type(kb, env, &receiver)?;
    let relation_sym = kb.try_resolve_symbol("anthill.prelude.Relation")?;
    if sort_functor_of_view(kb, &recv_ty) != Some(relation_sym) {
        return None;
    }
    let schema = extract_type_param(kb, &recv_ty, "T")?;
    // The SHARED lookup, not a second one — `projection_columns` is the same decision
    // procedure [`build_relation_projection`] runs to accept a projection and
    // [`project_schema_type`] runs to re-derive its schema, so "this names no column" and
    // its wording cannot drift from them (the WI-759 `FieldOf` discipline). `Ok` here means
    // the column DOES exist while dot dispatch could not reach it as a member, which is not
    // this function's question — that error is left alone.
    let selection = [(member, source.clone())];
    let why = projection_columns(kb, &schema, &selection).err()?;
    Some(projection_type_error(
        &TypeErrorContext::DotProjection { member },
        Some(occ.span.span),
        &format!(
            "{why}. `.( )` admits any other member of the receiver too (spec §6.8), and no \
             member `{source}` is reachable on it either — that second lookup is what the \
             desugared `.{source}` reported."
        ),
    ))
}

/// WI-714 — the identity of a rule-head argument SLOT, stable across a relation's
/// clauses so the cross-clause column lub aligns a slot with ITSELF (not with a
/// free-column index that shifts when a clause pins a different slot to a constant).
/// `pub(crate)` so the eval-side applied builder shares the SAME head-slot enumeration
/// ([`rule_head_var_slots`]) as the typer, keeping the two in lockstep.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SlotKey {
    Pos(usize),
    Named(Symbol),
}

/// WI-714 — one free-variable column of a relation clause: its head SLOT (for
/// cross-clause alignment), its NAME (the field key for a named slot, else the
/// source variable name), and its inferred TYPE.
///
/// `some`: the column is of some type ([`ColumnType::Some`]) — its variable is one a column
/// of some type gives and nothing else types, or the relation's clauses give it types with no
/// join. [`relation_columns_and_params`] answers such a column with `ty` an unknown of the
/// citation's own ([`some_type_columns_at_citation`]); one clause's column says nothing there.
pub(super) struct ClauseColumn {
    pub(super) slot: SlotKey,
    pub(super) name: Symbol,
    pub(super) ty: Value,
    pub(super) some: bool,
}

/// WI-714 — the free-variable SLOTS of a rule's head: `(slot, name, debruijn)` in
/// declaration order (positionals first, then named). A head slot holding a bare
/// variable (`Var::DeBruijn`, how rules store head params) is a free slot named by the
/// head parameter — the field key for a named slot, else the source variable name
/// recovered by the reversed DeBruijn `globals[len-1-d]`. Ground / compound slots are
/// omitted (a compound-var slot is rejected upstream by [`clause_head_has_compound_var`]).
///
/// This is the SINGLE source of a relation's head slots, shared by the typer
/// ([`relation_clause_columns`], which attaches column types via `debruijn`) and eval
/// (`build_relation_value`, which splices bound slots / freshens free ones) — so the
/// typed schema and the runtime column set are enumerated identically and cannot
/// drift. An out-of-range reversed-DeBruijn (a malformed head, non-reachable for a
/// well-formed rule) is skipped on BOTH sides, retiring the old typer-`continue`
/// vs eval-`Err` asymmetry.
pub(crate) fn rule_head_var_slots(kb: &KnowledgeBase, rid: RuleId) -> Vec<(SlotKey, Symbol, u32)> {
    let head = match kb.rule_head_value(rid) {
        Value::Term { id, .. } => *id,
        _ => return Vec::new(),
    };
    let globals = kb.rule_globals(rid);
    let n = globals.len();
    let (pos_args, named_args) = match kb.get_term(head) {
        Term::Fn {
            pos_args,
            named_args,
            ..
        } => (pos_args.clone(), named_args.clone()),
        _ => return Vec::new(),
    };
    let mut slots: Vec<(SlotKey, Symbol, u32)> =
        Vec::with_capacity(pos_args.len() + named_args.len());
    for (i, &a) in pos_args.iter().enumerate() {
        if let Term::Var(Var::DeBruijn(d)) = kb.get_term(a) {
            let d = *d;
            if let Some(v) = globals.get(n.wrapping_sub(1).wrapping_sub(d as usize)) {
                slots.push((SlotKey::Pos(i), v.name(), d));
            }
        }
    }
    for &(k, a) in named_args.iter() {
        if let Term::Var(Var::DeBruijn(d)) = kb.get_term(a) {
            slots.push((SlotKey::Named(k), k, *d));
        }
    }
    slots
}

/// WI-714 — the free-variable COLUMNS of one relation clause, in declaration order:
/// [`rule_head_var_slots`] with a TYPE attached to each. The column TYPE is the
/// explicit `?x: T` bound if present, else the type inferred from the var's op-param /
/// entity-field positions (`collect_rule_var_types`, keyed by DeBruijn index), else a
/// fresh type var (an unconstrained column).
///
/// WI-9C2PZ — "ELSE" IS NOW THE WHOLE STORY, because the inferred type is already the
/// right thing. A column typed only by a SPEC operation used to take that spec's own
/// parameter verbatim (`rule named(?x) :- eq(?x, "root")` recorded
/// `anthill.prelude.PartialEq.T`, the symbol every `eq` in the KB shares), which is the
/// ABSENCE of a column type rather than a column type — so WI-741 normalized it here into
/// a variable, minting ONE per distinct PARAMETER SYMBOL so that columns which shared the
/// parameter still shared a variable.
///
/// [`instantiate_declared_type`] now mints that variable at the CALL instead, which is
/// both earlier and sharper: `rule pair_eq(?x, ?y) :- eq(?x, ?y)` still puts both columns
/// on one variable (one call, one instantiation — the correlation
/// `wi714_applied_correlated_columns_reject_contradiction` and
/// `wi714_applied_unconstrained_column_accepts_and_narrows` own), while two INDEPENDENT
/// `eq` calls now get two, which the parameter-keyed mint could not express — it keyed on
/// a symbol shared by every call in the KB. So "unknown" still leaves this function spelled
/// exactly one way, and the normalization that guaranteed it is gone because nothing
/// arrives needing it.
///
/// And the variable each type parameter the clause declares is opened at (060.1 §2): what a
/// citation's bracket binds by the parameter's name.
fn relation_clause_columns(
    kb: &mut KnowledgeBase,
    rid: RuleId,
) -> (Vec<ClauseColumn>, Vec<(Symbol, Value)>) {
    let head = match kb.rule_head_value(rid).clone() {
        Value::Term { id, .. } => id,
        _ => return (Vec::new(), Vec::new()),
    };
    // The clause as written ([`body_without_goal_markers`]): a relation's columns read the same
    // before its goals are routed and after (077 S3.4).
    let body_nodes: Vec<Rc<NodeOccurrence>> = body_without_goal_markers(kb, kb.rule_body_nodes(rid));
    let typing = collect_row_types(kb, rid, head, &body_nodes);
    let (mut var_types, some_typed) = (typing.var_types, typing.some_typed);
    // WI-20260911-5G28A — OPEN THIS CLAUSE'S BOUNDS PER CITATION, and that is what makes
    // a TIE between two columns readable at a call site. `rule my_rule(?x: List[T = ?t],
    // ?res: List[T = ?t])` stores both bounds De Bruijn-closed against one frame, so ONE
    // fresh global per citation reaches BOTH columns — the two share a variable the
    // caller's argument can then pin (`relation_reference_type_applied` binds it through
    // σ), and `res` comes back at whatever `x` was.
    //
    // FRESH PER CITATION, not once per clause: two citations of the same rule in one
    // program are two independent instantiations, exactly as two firings are. Reading the
    // stored De Bruijn term directly instead would hand `types_compatible` a bound
    // variable, which it treats as a WILDCARD — measured before this ticket, when the
    // bound rode a shared `Var::Global`: every one of the four driving rows came back
    // "argument binding column `x` has an incompatible type", the concrete and the rigid
    // alike.
    //
    // NOTHING IS MINTED FOR A CLAUSE WITH NO BOUNDS, which is nearly every clause a
    // citation names: the `is_empty` test comes FIRST because this runs once per clause
    // per citation (`relation_columns_and_params` folds over all of them), and an
    // earlier cut allocated a whole frame of throwaway `VarId`s before ever looking at
    // `rule_type_bounds`. Found by `/code-review`.
    //
    // Each fresh variable keeps its SLOT's OWN NAME, so a diagnostic rendering a column
    // type says `?x` / `?res` rather than one borrowed placeholder for every slot.
    //
    // A clause that declares type parameters and types no head column with them is opened too
    // (077 S3.4): `rule some[T]() :- SortDomain[T = T], Holder[E = T].holder(h: ?w)` holds `T`
    // through its goal's receiver bracket alone, and a citation's bracket binds it there.
    let stored_bounds = kb.rule_type_bounds(rid).to_vec();
    let mut params: Vec<(Symbol, Value)> = Vec::new();
    let type_bounds: Vec<(u32, Value)> = if stored_bounds.is_empty() && kb.rule_type_params(rid).is_empty() {
        Vec::new()
    } else {
        // INDEXED BY DE BRUIJN NUMBER, which is what `term_from_debruijn` reads: slot `k`
        // holds `globals[len - 1 - k]`. A slot holding an enclosing SORT's type parameter
        // (a relational clause's, §7.3 S3(d)) stays that parameter: it opens fresh per
        // ACTIVATION, but at a citation it is the variable S1's `open_citation_params`
        // renames and the bracket pins. MEASURED, built in POSITION order instead the
        // parameter landed in the other slot and every bracket check stopped firing
        // (`wi_5g28a_citation_bracket_test`'s refusals loaded clean) — harmless while
        // every slot was fresh, where only the names came out swapped.
        let globals: Vec<VarId> = kb.rule_globals(rid).to_vec();
        let fresh_frame: Vec<VarId> = globals
            .iter()
            .rev()
            .map(|&v| {
                if kb.is_canonical_type_param_var(v) {
                    v
                } else {
                    kb.fresh_var(v.name())
                }
            })
            .collect();
        kb.open_rule_provider_requirements(rid, &fresh_frame);
        // The clause's typing names its frame's slots too — a typed body is read closed, its
        // bound's variable a slot — and is opened with the bounds, so the two meet at one
        // variable and a citation's bracket binds both.
        for ty in var_types.values_mut() {
            *ty = crate::kb::node_occurrence::open_value_type(kb, ty, &fresh_frame).0;
        }
        params = kb
            .rule_type_params(rid)
            .iter()
            .map(|&(name, d)| (name, Value::Var(Var::Global(fresh_frame[d as usize]))))
            .collect();
        stored_bounds
            .into_iter()
            .map(|(i, t)| {
                (i, crate::kb::node_occurrence::open_value_type(kb, &t, &fresh_frame).0)
            })
            .collect()
    };
    let unified = if type_bounds.is_empty() {
        None
    } else {
        unified_column_types(kb, &type_bounds, &var_types)
    };
    let slots = rule_head_var_slots(kb, rid);
    let mut columns: Vec<ClauseColumn> = Vec::with_capacity(slots.len());
    for (slot, name, d) in slots {
        // Split before the chain so the immutable read of `var_types` is finished
        // before the `&mut kb` arms below.
        let inferred = var_types.get(&d).cloned();
        let ty = if let Some(t) = unified.as_ref().and_then(|u| u.get(&d)) {
            t.clone()
        } else if let Some((_, t)) = type_bounds.iter().find(|(i, _)| *i == d) {
            t.clone()
        } else if let Some(t) = inferred {
            t
        } else {
            let fresh = kb.fresh_var(name);
            Value::term(kb.alloc(Term::Var(Var::Global(fresh))))
        };
        let some = some_typed.contains_key(&d);
        columns.push(ClauseColumn {
            slot,
            name,
            ty,
            some,
        });
    }
    (columns, params)
}

/// ONE TYPE PER CLAUSE VARIABLE, WRITTEN OR INFERRED (user, 2026-10-21: once typing is
/// finished, inference and writing make no difference). Each written bound — opened, so its
/// variables are the frame's or this citation's — is unified with the type the clause's
/// body gives its variable, and every type is read through what that bound: in `rule p(?w,
/// ?x: Wrap[T = ?e]) :- holder(h: ?x), ?z <=> same(a: ?w, b: ?x)` the body ties `?w` to
/// `?x` and the bound names `?x`'s element `?e`, so `?w` is a `Wrap[T = ?e]` too and an
/// argument for `?w` fixes the `?e` the bound's domain check reads. Read apart, the bound's
/// `?e` was a variable nothing in the body reached.
///
/// `None` where a bound and its variable's inferred type do not unify — a bound the clause
/// typing admits by a conversion, a carrier at its spec — or where the body would fix the
/// enclosing sort's own parameter — the instance, which a clause holds at every value (`rule
/// pr(?x: Box2[T = T]) :- ?x <=> b2(v: 5)` says `T` is `Int64`). Each is then read as before.
/// The second is refused at load (068-implementation §6.2, decision 3), and is read here for
/// what the rest of that load reads of it. A sort's parameter the body only names stays
/// itself, so a citation's bracket still reads it ([`open_citation_params`]).
pub(super) fn unified_column_types(
    kb: &mut KnowledgeBase,
    bounds: &[(u32, Value)],
    var_types: &HashMap<u32, Value>,
) -> Option<HashMap<u32, Value>> {
    let mut sigma = Substitution::new();
    for (d, bound) in bounds {
        if let Some(inferred) = var_types.get(d) {
            if !unify_types(kb, &mut sigma, bound, inferred) {
                return None;
            }
        }
    }
    // THE WRITTEN VARIABLES STAY THEMSELVES: where the unification bound one to a variable
    // of the body's, that variable reads as the written one, so a sort's parameter is still
    // the parameter and a refusal names the author's `?t`. A sort's parameter first, since it
    // must win a tie with another written variable.
    let mut written: Vec<VarId> = Vec::new();
    let mut seen = HashSet::new();
    for (_, bound) in bounds {
        crate::kb::node_occurrence::collect_value_type(kb, bound, &mut written, &mut seen);
        // A sort's parameter written by its NAME (`Wrap[T = T]` in a sort nested in the one
        // that declares `T`) is that parameter's variable, which the unification reaches
        // through the name.
        collect_param_refs(kb, bound, &mut written);
    }
    written.sort_by_key(|v| !kb.is_canonical_type_param_var(*v));
    let mut back = Substitution::new();
    for w in written.clone() {
        let param = kb.is_canonical_type_param_var(w);
        let w_term = kb.alloc(Term::Var(Var::Global(w)));
        let read = walk_type_deep_value(kb, &sigma, &Value::term(w_term));
        let read = walk_type_deep_value(kb, &back, &read);
        match resolved_var(kb, &read) {
            Some(v) if v.raw() == w.raw() => {}
            Some(v)
                if !kb.is_canonical_type_param_var(v)
                    && (param || !written.iter().any(|x| x.raw() == v.raw()))
                    && back.resolve_as_value(v).is_none() =>
            {
                back.bind_term(kb, v, w_term)
            }
            // Two parameters the body makes one, or one it makes a type, disagree.
            _ if param => return None,
            _ => {}
        }
    }
    let read = |kb: &mut KnowledgeBase, t: &Value| {
        let t = walk_type_deep_value(kb, &sigma, t);
        walk_type_deep_value(kb, &back, &t)
    };
    let mut out: HashMap<u32, Value> = HashMap::with_capacity(var_types.len() + bounds.len());
    for (d, t) in var_types {
        out.insert(*d, read(kb, t));
    }
    for (d, bound) in bounds {
        out.insert(*d, read(kb, bound));
    }
    Some(out)
}

/// The canonical variable of every sort parameter `t` names by its symbol, into `out` — read
/// through the view, so a type on any carrier answers.
fn collect_param_refs<V: TermView>(kb: &KnowledgeBase, t: &V, out: &mut Vec<VarId>) {
    match t.head(kb) {
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        } => {
            if let Some(v) = kb.canonical_type_param_var(s) {
                if let Term::Var(Var::Global(vid)) = kb.get_term(v) {
                    if !out.iter().any(|o| o.raw() == vid.raw()) {
                        out.push(*vid);
                    }
                }
            }
        }
        ViewHead::Functor { .. } => {
            for c in kb.structural_child_views(t) {
                collect_param_refs(kb, &c, out);
            }
        }
        _ => {}
    }
}

/// WI-714 — true iff any top-level rule-head slot is a COMPOUND term mentioning a
/// variable (`some(?x)`, `pair(?a, 1)`). Such a slot cannot ride verbatim into a
/// runnable query goal — its raw DeBruijn would unify reflexively-only and silently
/// yield zero solutions — and its column semantics are unsettled, so a relation
/// reference over it is rejected loudly. A fully-ground compound (`pair(1, 2)`,
/// no variable) is a legitimate filter and returns `false`.
fn clause_head_has_compound_var(kb: &KnowledgeBase, rid: RuleId) -> bool {
    let Some(head) = kb.fact_head_term(rid) else {
        return false;
    };
    let (pos_args, named_args) = match kb.get_term(head) {
        Term::Fn {
            pos_args,
            named_args,
            ..
        } => (pos_args.clone(), named_args.clone()),
        _ => return false,
    };
    let is_compound_var = |kb: &KnowledgeBase, arg: TermId| -> bool {
        // A BARE var slot is a column (fine); anything else is a compound only if it
        // mentions a DeBruijn variable.
        !matches!(kb.get_term(arg), Term::Var(_)) && kb.term_mentions_debruijn(arg)
    };
    pos_args.iter().any(|&a| is_compound_var(kb, a))
        || named_args.iter().any(|&(_, a)| is_compound_var(kb, a))
}

/// WI-714 — the two clauses share the SAME set of free-variable slots (a uniform
/// head interface), so their columns lub slot-for-slot. A differing set (a clause
/// pins a slot the other leaves free, or a differing arity) is a heterogeneous
/// interface the schema synthesis does not yet support.
fn slot_keys_match(a: &[ClauseColumn], b: &[ClauseColumn]) -> bool {
    a.len() == b.len() && a.iter().all(|ca| b.iter().any(|cb| cb.slot == ca.slot))
}

/// WI-714 — why an applied rule reference's supplied arguments don't map cleanly to
/// the relation's free COLUMNS. Rendered to a message by [`Self::message`] and wrapped
/// in a loud `TypeError` (typer) / `EvalError` (eval).
pub(crate) enum RelationArgError {
    /// A positional argument beyond the relation's columns (`edge(?x)` given two
    /// positional args). 0-based index.
    PositionalOutOfRange(usize),
    /// A named argument whose key names no free column.
    UnknownParam(Symbol),
    /// A named argument binding a column a positional argument already bound.
    DoubleBind(Symbol),
}

impl RelationArgError {
    pub(crate) fn message(&self, kb: &KnowledgeBase) -> String {
        match self {
            Self::PositionalOutOfRange(i) => {
                format!("positional argument #{} has no free column to bind", i + 1)
            }
            Self::UnknownParam(k) => format!(
                "named argument `{}` names no free column",
                kb.local_name_of(*k)
            ),
            Self::DoubleBind(k) => format!(
                "named argument `{}` binds a column already bound positionally",
                kb.local_name_of(*k)
            ),
        }
    }
}

/// WI-714 — the binding plan for an APPLIED rule reference: which COLUMN each supplied
/// argument binds. Binding operates on the relation's ordered, dedup'd COLUMNS (its
/// schema) — NOT the raw head slots — so it matches what the user sees typed: a
/// positional argument at index `i` binds `column_names[i]` (the i-th column left to
/// right, skipping ground head slots), and a named argument `k` binds the column named
/// `k` (rule params are positional-with-names — `queryTwoParams(x: 3)` binds param
/// `x`). Returns the bound column NAMES in supplied order (positionals first, then
/// `named_keys` order), so the i-th entry aligns with the i-th supplied argument.
///
/// Column-based (not slot-based) binding is what makes a NONLINEAR head column
/// (`twin(?n, ?n)` → one column `n`) bind as ONE parameter (→ `Relation[Unit]`, not a
/// residual echo column), and a ground head slot before a free var (`ranked(1, ?name)`)
/// positionally bindable (`ranked("alice")` binds the sole `name` column). A positional
/// overrun, an unknown param name, or a double-bind is a loud error. Shared by the
/// typer ([`relation_reference_type_applied`]) and eval (`build_relation_value`) so the
/// schema-subtraction and the runtime column set never diverge.
pub(crate) fn resolve_relation_arg_columns(
    column_names: &[Symbol],
    n_pos: usize,
    named_keys: &[Symbol],
) -> Result<Vec<Symbol>, RelationArgError> {
    let mut bound: Vec<Symbol> = Vec::with_capacity(n_pos + named_keys.len());
    // Positional args bind columns left to right.
    for i in 0..n_pos {
        let name = *column_names
            .get(i)
            .ok_or(RelationArgError::PositionalOutOfRange(i))?;
        bound.push(name);
    }
    // Named args bind the column of the matching name.
    for &k in named_keys {
        if !column_names.contains(&k) {
            return Err(RelationArgError::UnknownParam(k));
        }
        if bound.contains(&k) {
            return Err(RelationArgError::DoubleBind(k));
        }
        bound.push(k);
    }
    Ok(bound)
}

/// Who reads the columns of a relation.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum ColumnsOf {
    /// A goal of a rule or of a query: the types that the heads of the relation's rules write. A column
    /// with no written type has none (proposal 060 §2, §3), whatever values its clauses give. MEASURED
    /// before (2027-01-01): over `fact one(5)`, `rule g(?v) :- one(?v), SortDomain[String].check(?v, [],
    /// ?)` was refused, and a second `fact one("a")` made it load.
    Goal,
    /// An operation that reads the rows of the relation: also the types its clauses give.
    Row,
}

/// The columns of a relation as a goal on it reads them: per head slot, the type that its clauses'
/// heads write ([`ColumnsOf::Goal`]) — generalized across the clauses ([`generalize_columns`]), and opened
/// fresh for each goal. A slot some clause does not have is left out. `None` where a
/// clause's head cannot be read, or for a relation of no clause.
///
/// GENERALIZED, NOT JOINED AS A CITATION'S COLUMNS ARE. [`join_column_types`] reads a
/// variable as the absence of a type, which is what it is in a column only a rule goal
/// fills; a goal's column is read once rule goals type their arguments, and a variable
/// there is a clause that holds at every type. Over `description_view(some(?d), ?d)` and
/// `description_view(none(), none())` the join made the second column an `Option` — the
/// first clause's `?d` read as nothing — and github-todo's `open_item`, whose `?desc` it
/// fills, got that bound and answered nothing.
///
/// THE CALLEE BEFORE THE CALLER: typing a clause of the relation reads the columns of the
/// relations it calls in turn, each once per typer run (`rule_goal_columns_memo`). A goal on
/// a relation of the caller's own cycle reads nothing ([`same_rule_goal_cycle`]), so the
/// columns of every relation of a cycle are read without the others', whichever is asked
/// first.
pub(super) fn rule_goal_columns(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    of: ColumnsOf,
) -> Option<Vec<(SlotKey, ColumnType)>> {
    let columns = rule_goal_columns_unopened(kb, functor, of)?;
    Some(freshen_columns(kb, &columns))
}

/// A goal's columns as [`rule_goal_columns_at_goal`] reads them for it.
pub(super) struct GoalColumns {
    pub(super) columns: Vec<(SlotKey, ColumnType)>,
    /// The goal's own copies of the parameters of the sort its relation is declared in — those
    /// a column mentions — that its receiver bracket does not write. A goal on a relation of the
    /// citing clause's own sort stands there at the clause's instance, as an operation's sibling
    /// call does ([`place_sibling_call_at_callers_instance`]).
    pub(super) unwritten_params: Vec<VarId>,
    /// The goal's copy of each type parameter its relation declares (060.1 §9 items 1–2), by
    /// name, and whether a guard bounds it: what its own bracket binds (`tag[T = Int64](?x)`), and
    /// a guarded one its requirement's routing fixes.
    pub(super) declared: Vec<(Symbol, VarId, bool)>,
}

/// 060.1 §9 (WI-20261127-DAPCN S2) — [`rule_goal_columns`] read at the goal's RECEIVER
/// BRACKET: `Box[T = List[T = Int64]].twin(…)` reads `twin`'s columns with `Box`'s `T` as the
/// bracket writes it, the rest opened fresh, as a citation's bracket is read
/// ([`seed_citation_params`], through the one reader [`receiver_bracket_entries`]). A goal
/// with no receiver bracket, or one on another sort than the relation's — which the goal's
/// routing refuses where it is written —, reads the columns as [`rule_goal_columns`] does.
///
/// THE BRACKET IS READ IN THE CLAUSE'S OWN TERMS, AFTER THE COLUMNS ARE OPENED: a value naming
/// the citing clause's sort parameter (`Box[T = T].held(?b)` in `sort Box`, `Box[T = U]` in
/// `sort Outer[U]`) is that parameter's own variable, which the clause holds as its own, and it
/// binds the goal's FRESH copy of the relation's parameter — a variable the value cannot
/// mention. Read into the relation's own variable before the columns were opened, the value
/// was renamed with them, and `Box[T = T]` fixed nothing; `Box[T = List[T = T]]` bound the
/// variable to a type holding itself, and the walk of the columns overflowed the stack.
pub(super) fn rule_goal_columns_at_goal(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    goal: &Rc<NodeOccurrence>,
    of: ColumnsOf,
) -> Option<GoalColumns> {
    let unopened = rule_goal_columns_unopened(kb, functor, of)?;
    let (columns, renaming) = freshen_columns_renaming(kb, &unopened);
    let copy_of = |v: VarId| renaming.iter().find(|(x, _)| x.raw() == v.raw()).map(|(_, c)| *c);
    // The goal's copy of each type parameter the relation declares, where a column holds it.
    let declared: Vec<(Symbol, VarId, bool)> = relation_type_params(kb, functor)
        .into_iter()
        .filter_map(|(name, var, guarded)| Some((name, copy_of(var)?, guarded)))
        .collect();
    let mut bracket = Substitution::new();
    // 060.1 §9 item 2 — the goal's own bracket on the parameters its relation declares, read as
    // a citation's is ([`seed_rule_citation_bracket`]): a guarded one too, whose requirement the
    // goal's routing builds at the same type (077 S3.1). The arguments are checked at the
    // columns it fixes HERE, and only here: the routing reads each argument at the type this
    // typing gave it. MEASURED before 077 S3.1, when a guarded parameter was the routing's alone:
    // `rule viaColour(?w) :- declaredSD[A = Colour](?w)` typed its column `List[T = ?A]`, and the
    // query `viaColour(?w)` was refused, its column "left open" by the bracket that fixes it. A
    // bracket that does not read is refused where the goal is routed, which reads it the same
    // way: a parameter it names is then held fixed here, not refused a second time.
    let mut bracket_refused = false;
    if call_type_args_of(goal).is_some() && !declared.is_empty() {
        let params: Vec<(Symbol, Value)> = declared
            .iter()
            .map(|(name, copy, _)| (*name, Value::Var(Var::Global(*copy))))
            .collect();
        let mut seeded = Substitution::new();
        match seed_rule_citation_bracket(kb, &mut seeded, &TypingEnv::empty(), goal, functor, &params, None) {
            Ok(_) => bracket = seeded,
            Err(_) => bracket_refused = true,
        }
    }
    let declared: Vec<(Symbol, VarId, bool)> = declared
        .into_iter()
        .map(|(name, copy, guarded)| (name, copy, guarded || bracket_refused))
        .collect();
    let Some(owner) = impl_parent_sort_of_op(kb, functor) else {
        let columns = walk_goal_columns(kb, &bracket, columns);
        return Some(GoalColumns {
            columns,
            unwritten_params: Vec::new(),
            declared,
        });
    };
    // The goal's copy of each of the owner's parameters a column mentions.
    let params: Vec<(Symbol, VarId)> = sort_type_params_as_pairs(kb, owner)
        .iter()
        .filter_map(|(param, var_term)| {
            let Term::Var(Var::Global(canonical)) = kb.get_term(*var_term) else {
                unreachable!("a published type parameter's canonical variable is a Var::Global term");
            };
            Some((*param, copy_of(*canonical)?))
        })
        .collect();
    let written = call_recv_type_of(goal).cloned().and_then(|rt| {
        let (base, written) = sort_application_parts(kb, &rt)?;
        same_sort_canonical(kb, base, owner).then_some(written)
    });
    let mut unwritten_params: Vec<VarId> = params.iter().map(|(_, copy)| *copy).collect();
    if let Some(written) = written {
        for entry in receiver_bracket_entries(kb, &TypingEnv::empty(), owner, &written) {
            let Some(&(_, copy)) = params.iter().find(|(param, _)| *param == entry.param) else {
                continue;
            };
            // A fresh variable, minted for this goal alone: the value is read off the bracket's
            // text, so it cannot mention it.
            bracket.bind_value(kb, copy, entry.value);
            unwritten_params.retain(|v| v.raw() != copy.raw());
        }
    }
    let columns = walk_goal_columns(kb, &bracket, columns);
    Some(GoalColumns {
        columns,
        unwritten_params,
        declared,
    })
}

/// `columns` read through what a goal's brackets bound (`bracket`).
fn walk_goal_columns(
    kb: &mut KnowledgeBase,
    bracket: &Substitution,
    columns: Vec<(SlotKey, ColumnType)>,
) -> Vec<(SlotKey, ColumnType)> {
    if bracket.is_empty() {
        return columns;
    }
    columns
        .into_iter()
        .map(|(slot, ty)| {
            let ty = match ty {
                ColumnType::Of(ty) => ColumnType::Of(walk_type_deep_value(kb, bracket, &ty)),
                ColumnType::Some => ColumnType::Some,
            };
            (slot, ty)
        })
        .collect()
}

/// [`rule_goal_columns`] before they are opened for a goal: the relation's columns as its
/// clauses type them, each read once per typer run for each reader.
pub(super) fn rule_goal_columns_unopened(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    of: ColumnsOf,
) -> Option<Rc<Vec<(SlotKey, ColumnType)>>> {
    if kb.rule_goal_columns_in_flight.borrow().contains(&functor) {
        // A goal on a relation being read — its own, or one of a cycle the walk of
        // [`same_rule_goal_cycle`] did not see — reads nothing, rather than typing its
        // clauses for ever.
        return None;
    }
    let key = (functor, of);
    let memo = kb.rule_goal_columns_memo.borrow().get(&key).cloned();
    let columns = match memo {
        Some(columns) => columns?,
        None => {
            kb.rule_goal_columns_in_flight.borrow_mut().insert(functor);
            let columns = relation_goal_columns(kb, functor, of).map(Rc::new);
            kb.rule_goal_columns_in_flight.borrow_mut().remove(&functor);
            kb.rule_goal_columns_memo
                .borrow_mut()
                .insert(key, columns.clone());
            columns?
        }
    };
    Some(columns)
}

/// The type of a relation's column as a goal reads it: a type, or SOME TYPE — the column of a
/// relation whose clauses give it types with no join (`fact holds(1)`, `fact holds("a")`). A
/// value of some type goes where any type is taken: a goal's argument there is a filter, and a
/// variable it takes needs a type from a test or another position before a demand reads it.
#[derive(Clone)]
pub(crate) enum ColumnType {
    Of(Value),
    Some,
}

/// [`rule_goal_columns`] before it is opened: each clause's, joined.
///
/// Nothing for a relation written at two arities, which is refused at its load
/// ([`LoadError::ClausesOfDifferentArity`](crate::kb::load::LoadError)): a clause of one
/// arity answers no goal of the other, and joined slot by slot, `fact reaches(1)` beside the
/// library's `reaches(?from: Symbol, ?to)` made its first column of some type, and so the
/// columns of the library relations that read it.
fn relation_goal_columns(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    of: ColumnsOf,
) -> Option<Vec<(SlotKey, ColumnType)>> {
    let rids: Vec<RuleId> = kb.rules_by_functor_iter(functor).collect();
    if rids.is_empty() {
        // A rule a sort declares, which its providers answer: the types the declaration writes.
        return kb.declared_columns.get(&functor).map(|columns| {
            columns
                .iter()
                .map(|&(i, ty)| (SlotKey::Pos(i), ColumnType::Of(Value::term(ty))))
                .collect()
        });
    }
    relation_columns_over(kb, &rids, of)
}

/// [`relation_goal_columns`] over the clauses `rids` of one relation: what a goal on it reads
/// were these its clauses. The sealed-relation check reads it over the sealed load's clauses
/// and over all of them ([`clauses_that_change_a_sealed_relation`]).
pub(super) fn relation_columns_over(
    kb: &mut KnowledgeBase,
    rids: &[RuleId],
    of: ColumnsOf,
) -> Option<Vec<(SlotKey, ColumnType)>> {
    let rids = rids.to_vec();
    let arity = |kb: &KnowledgeBase, rid: RuleId| {
        crate::kb::head_functor_and_arity(kb, kb.rule_head_value(rid)).map(|(_, n)| n)
    };
    if let Some((&first, rest)) = rids.split_first() {
        let a = arity(kb, first);
        if rest.iter().any(|&rid| arity(kb, rid) != a) {
            return None;
        }
    }
    let keep = unguarded_param_vars(kb, &rids);
    let rids_of = rids.clone();
    let mut joined: Option<Vec<GoalColumn>> = None;
    for rid in rids {
        let columns = clause_goal_columns(kb, rid, of)?;
        joined = Some(match joined.take() {
            None => columns,
            Some(previous) => generalize_columns(kb, &previous, &columns, &keep),
        });
    }
    Some(
        joined?
            .into_iter()
            .filter(|c| of == ColumnsOf::Row || column_is_written_by(kb, &rids_of, c.slot))
            .map(|c| (c.slot, if c.some { ColumnType::Some } else { ColumnType::Of(Value::term(c.ty)) }))
            .collect(),
    )
}

/// The first column two readings of one relation ([`relation_columns_over`]) read apart: a
/// column of some type beside one of a type, two types that are not one up to the names
/// of their variables, or a column with a type in one reading alone. `None` where they agree at every slot.
pub(super) fn first_column_read_apart<'a>(
    kb: &KnowledgeBase,
    before: &'a [(SlotKey, ColumnType)],
    after: &'a [(SlotKey, ColumnType)],
) -> Option<(SlotKey, Option<&'a ColumnType>, Option<&'a ColumnType>)> {
    for (slot, was) in before {
        let now = after.iter().find(|(s, _)| s == slot).map(|(_, t)| t);
        let agree = match (was, now) {
            (ColumnType::Some, Some(ColumnType::Some)) => true,
            (ColumnType::Of(a), Some(ColumnType::Of(b))) => {
                views_alike_up_to_renaming(kb, a, b, &mut Vec::new())
            }
            _ => false,
        };
        if !agree {
            return Some((*slot, Some(was), now));
        }
    }
    let new = after.iter().find(|(slot, _)| before.iter().all(|(s, _)| s != slot));
    new.map(|(slot, now)| (*slot, None, Some(now)))
}

/// `a` and `b` are one type but for the names of their variables, renamed one-to-one. Read
/// through the view, so the two may ride different carriers.
pub(super) fn views_alike_up_to_renaming<A: TermView, B: TermView>(
    kb: &KnowledgeBase,
    a: &A,
    b: &B,
    renamed: &mut Vec<(Var, Var)>,
) -> bool {
    match (a.head(kb), b.head(kb)) {
        (ViewHead::Var(x), ViewHead::Var(y)) => {
            match renamed.iter().find(|(p, q)| *p == x || *q == y) {
                Some((p, q)) => *p == x && *q == y,
                None => {
                    renamed.push((x, y));
                    true
                }
            }
        }
        (
            ViewHead::Functor {
                functor: fa,
                pos_arity: pa,
                named_arity: na,
            },
            ViewHead::Functor {
                functor: fb,
                pos_arity: pb,
                named_arity: nb,
            },
        ) => {
            fa == fb
                && pa == pb
                && na == nb
                && (0..pa).all(|i| match (a.pos_arg(kb, i), b.pos_arg(kb, i)) {
                    (Some(x), Some(y)) => views_alike_up_to_renaming(kb, &x, &y, renamed),
                    _ => false,
                })
                && a.named_keys(kb).into_iter().all(|k| {
                    match (a.named_arg(kb, k), b.named_arg(kb, k)) {
                        (Some(x), Some(y)) => views_alike_up_to_renaming(kb, &x, &y, renamed),
                        _ => false,
                    }
                })
        }
        (ViewHead::Var(_), _) | (_, ViewHead::Var(_)) => false,
        _ => views_structurally_equal(kb, a, b),
    }
}

/// One clause's column, as a goal on its relation reads it.
#[derive(Clone, Copy)]
struct GoalColumn {
    slot: SlotKey,
    ty: TermId,
    /// The column's type is a variable whose only other position is an argument of a goal
    /// that read nothing — on the clause's own relation, or another of its cycle — so the
    /// clause says nothing of it.
    unread: bool,
    /// The clauses give the column types with no join ([`ColumnType::Some`]).
    some: bool,
}

/// The most specific columns two clauses' columns are both instances of — anti-unification,
/// one pair of differing subterms read as one fresh variable throughout, so a variable two
/// columns of each clause share stays shared and one only a single clause ties is dropped.
/// At the top of a column two types with no variable in them meet at their join
/// ([`join_types`]); below it they must be one type, as a type argument is read. A slot
/// only one side has is left out.
///
/// A COLUMN A CLAUSE SAYS NOTHING OF ([`GoalColumn::unread`]) takes the other side's type, as
/// a citation's join takes it ([`join_column_types`]). That is what a relation that calls
/// itself reads: `reach(?c) :- reach(?d), ?c <=> ?d` beside `reach(?c) :- ?c <=> cnt(n: 4)`
/// holds its column at the one type its own goal reads, `Cnt`. A column whose variable nothing
/// in its clause names — `classify(?x, ?c) :- ?c <=> 2` — takes every type, and is
/// generalized: beside `classify(?x: Colour, ?c)` the column is open.
fn generalize_columns(
    kb: &mut KnowledgeBase,
    a: &[GoalColumn],
    b: &[GoalColumn],
    keep: &[VarId],
) -> Vec<GoalColumn> {
    let mut pairs: Vec<((TermId, TermId), TermId)> = Vec::new();
    let mut out = Vec::with_capacity(a.len());
    for ca in a {
        let Some(cb) = b.iter().find(|c| c.slot == ca.slot) else {
            continue;
        };
        if ca.unread {
            out.push(*cb);
            continue;
        }
        if cb.unread {
            out.push(*ca);
            continue;
        }
        let (ta, tb) = (ca.ty, cb.ty);
        let ground = !term_mentions_type_var(kb, ta) && !term_mentions_type_var(kb, tb);
        // The join of two types with a term form has one: it is built of their parts.
        let joined = if ground && !ca.some && !cb.some {
            join_types(kb, Value::term(ta), Value::term(tb)).map(|j| {
                crate::kb::node_occurrence::value_to_term(kb, &j)
                    .expect("the join of two types with a term has one")
            })
        } else {
            None
        };
        // Two types with no variable in them and no join, or a column already of some type,
        // make a column of some type — and so do two of different sorts with no join, a
        // variable in either: `List[T = t]` beside `Int64` is no instance of one type, as
        // the citation reads it ([`relation_columns_and_params`]).
        let apart = !ground
            && match (concrete_type_head(kb, ta), concrete_type_head(kb, tb)) {
                (Some(ha), Some(hb)) => {
                    ha != hb && join_types(kb, Value::term(ta), Value::term(tb)).is_none()
                }
                _ => false,
            };
        let some = ca.some || cb.some || (ground && joined.is_none()) || apart;
        let ty = joined.unwrap_or_else(|| generalize_term(kb, ta, tb, keep, &mut pairs));
        out.push(GoalColumn {
            slot: ca.slot,
            ty,
            unread: false,
            some,
        });
    }
    out
}

/// The variables of the type parameters the relation of `rids` declares and no guard bounds
/// ([`relation_type_params`]): what [`generalize_term`] keeps.
fn unguarded_param_vars(kb: &KnowledgeBase, rids: &[RuleId]) -> Vec<VarId> {
    let Some(functor) = rids
        .first()
        .and_then(|&rid| kb.fact_head_term(rid))
        .and_then(|head| kb.head_functor(head))
    else {
        return Vec::new();
    };
    relation_type_params(kb, functor)
        .into_iter()
        .filter(|(_, _, guarded)| !guarded)
        .map(|(_, var, _)| var)
        .collect()
}

/// The sort a column's type is an application of, where it is one: no variable and no sort's
/// parameter.
fn concrete_type_head(kb: &KnowledgeBase, t: TermId) -> Option<Symbol> {
    match kb.get_term(t) {
        Term::Fn { functor, .. } => Some(*functor),
        Term::Ref(s) if kb.canonical_type_param_var(*s).is_none() => Some(*s),
        _ => None,
    }
}

/// [`generalize_columns`] below the top of a column.
///
/// A TYPE PARAMETER THE RELATION DECLARES STAYS ITS ONE VARIABLE (`keep`, 060.1 §9 item 2): a
/// clause that declares none (§8.4's base case, `lenE(?l) :- ?l <=> nil()` beside `lenE[E](?l:
/// List[T = E])`) types the column at an instance of it, and the goal's own bracket binds it
/// ([`rule_goal_columns_at_goal`]). MEASURED before this: the parameter was generalized to a
/// fresh variable beside the base case's, so `lenE[E = Int64](?l)` was refused as fixing
/// nothing, and in a relation a guard bounds another parameter of, `mix(5, ?l)` loaded and
/// answered at two types. A base case that types the column at a concrete instance does not fix
/// the parameter for a goal: a goal passes the run time nothing for it, so the goal fixes it or
/// is refused, and its bracket is checked against that clause where the goal is routed
/// ([`seed_rule_citation_bracket`]: "a clause of `tag` fixes it to Int64").
fn generalize_term(
    kb: &mut KnowledgeBase,
    a: TermId,
    b: TermId,
    keep: &[VarId],
    pairs: &mut Vec<((TermId, TermId), TermId)>,
) -> TermId {
    if a == b {
        return a;
    }
    let kept = |kb: &KnowledgeBase, t: TermId| match kb.get_term(t) {
        Term::Var(Var::Global(v)) => keep.iter().any(|k| k.raw() == v.raw()),
        _ => false,
    };
    match (kept(kb, a), kept(kb, b)) {
        (true, false) => return a,
        (false, true) => return b,
        _ => {}
    }
    // A clause that leaves the slot a variable (`nil()`'s element beside `allW[T](?l: List[T =
    // Wrap[T = T]])`) types it at every instance, so the other side's type — which holds the
    // parameter — stands there, as a column the clause says nothing of does.
    if !keep.is_empty() {
        let holds_kept = |kb: &KnowledgeBase, t: TermId| {
            kb.mentions_var(&TermIdView(t), &|v| matches!(v, Var::Global(g) if keep.iter().any(|k| k.raw() == g.raw())))
        };
        let bare = |kb: &KnowledgeBase, t: TermId| matches!(kb.get_term(t), Term::Var(_));
        if bare(kb, b) && holds_kept(kb, a) {
            return a;
        }
        if bare(kb, a) && holds_kept(kb, b) {
            return b;
        }
    }
    if let (
        Term::Fn {
            functor: fa,
            pos_args: pa,
            named_args: na,
        },
        Term::Fn {
            functor: fb,
            pos_args: pb,
            named_args: nb,
        },
    ) = (kb.get_term(a), kb.get_term(b))
    {
        // The named arguments are paired by NAME: the two clauses may key a sort's parameter by
        // different symbols of one name (the sort's own `T` in a written bound, an interned `T`
        // in a construction's type). MEASURED before this: `Wrap[T = ?t]` beside a fact's
        // `Wrap[T = Int64]` paired nothing, and the column was generalized to a bare variable —
        // a column no clause types, which no goal on it is held to (060.1 §9 item 2), so
        // `tag(5)` loaded and `tag(?x)` answered at two types.
        let named: Option<Vec<(Symbol, TermId, TermId)>> = (fa == fb
            && pa.len() == pb.len()
            && na.len() == nb.len())
        .then(|| {
            na.iter()
                .map(|(k, x)| {
                    nb.iter()
                        .find(|(k2, _)| kb.local_name_of(*k2) == kb.local_name_of(*k))
                        .map(|(_, y)| (*k, *x, *y))
                })
                .collect()
        })
        .flatten();
        if let Some(named) = named {
            let functor = *fa;
            let pos: Vec<(TermId, TermId)> = pa.iter().copied().zip(pb.iter().copied()).collect();
            let pos_args = pos
                .into_iter()
                .map(|(x, y)| generalize_term(kb, x, y, keep, pairs))
                .collect();
            let named_args = named
                .into_iter()
                .map(|(k, x, y)| (k, generalize_term(kb, x, y, keep, pairs)))
                .collect();
            return kb.alloc(Term::Fn {
                functor,
                pos_args,
                named_args,
            });
        }
    }
    if let Some((_, v)) = pairs.iter().find(|(p, _)| *p == (a, b)) {
        return *v;
    }
    let name = kb.intern("column");
    let fresh = kb.fresh_var(name);
    let v = kb.alloc(Term::Var(Var::Global(fresh)));
    pairs.push(((a, b), v));
    v
}

/// How often the variable `v` stands in `t`.
pub(super) fn count_var_occurrences(kb: &KnowledgeBase, t: TermId, v: Var) -> usize {
    match kb.get_term(t) {
        Term::Var(w) => usize::from(*w == v),
        Term::Fn {
            pos_args,
            named_args,
            ..
        } => pos_args
            .iter()
            .chain(named_args.iter().map(|(_, a)| a))
            .map(|a| count_var_occurrences(kb, *a, v))
            .sum(),
        _ => 0,
    }
}

/// Does `t` hold a type variable — a flexible one or a sort's parameter?
fn term_mentions_type_var(kb: &KnowledgeBase, t: TermId) -> bool {
    match kb.get_term(t) {
        Term::Var(_) => true,
        Term::Ref(s) | Term::Ident(s) => kb.canonical_type_param_var(*s).is_some(),
        Term::Fn {
            pos_args,
            named_args,
            ..
        } => pos_args
            .iter()
            .chain(named_args.iter().map(|(_, a)| a))
            .any(|a| term_mentions_type_var(kb, *a)),
        _ => false,
    }
}

/// One clause's columns: its typing ([`collect_rule_var_types`]) read at each head slot, as
/// terms, the carrier [`generalize_columns`] compares on. `None` where a column's type has
/// none.
fn clause_goal_columns(kb: &mut KnowledgeBase, rid: RuleId, of: ColumnsOf) -> Option<Vec<GoalColumn>> {
    let head = kb.fact_head_term(rid)?;
    let (pos_args, named_args) = match kb.get_term(head) {
        Term::Fn {
            pos_args,
            named_args,
            ..
        } => (pos_args.clone(), named_args.clone()),
        Term::Ref(_) | Term::Ident(_) => return Some(Vec::new()),
        _ => return None,
    };
    let slots: Vec<(SlotKey, TermId)> = pos_args
        .iter()
        .enumerate()
        .map(|(i, a)| (SlotKey::Pos(i), *a))
        .chain(named_args.iter().map(|(k, a)| (SlotKey::Named(*k), *a)))
        .collect();
    // The clause as written ([`body_without_goal_markers`]): the routing puts a goal in its
    // citation marker after the clause was typed, its bracket on the marker, and a relation's
    // columns read the same before and after. Read off the routed body, `tagInt(?x) :- tag[T =
    // Int64](?x)` read its goal without the bracket, and its column at `Wrap[T = ?]` (077 S3.4).
    let body: Vec<Rc<NodeOccurrence>> = body_without_goal_markers(kb, kb.rule_body_nodes(rid));
    let mut st = ClauseConstraints::new();
    st.columns_of = of;
    walk_clause(kb, rid, head, &body, &mut st);
    // A slot that is no variable is typed as a term filling a slot of its own type.
    let mut term_slots: Vec<(SlotKey, Value)> = Vec::new();
    for &(slot, arg) in &slots {
        if arg.var_key(kb).is_some() {
            continue;
        }
        // 077 S3b.6b++ (decided with the user 2026-12-15, "Check at load") — an operation named
        // without parentheses is its function value (§5.4), typed as an operation body types the
        // reference ([`super::rule_constraints::fact_function_value_type`]). MEASURED before: no
        // type at all, so the column was open, `fact one("a", fi)` beside `rule r(?f) :-
        // one(?, ?f), ?f <=> 5` loaded, and over `named("mi", mi)` and `named("ms", ms)` no
        // test at a function type with a marker part was refused.
        if let Some(ty) = super::rule_constraints::fact_function_value_type(kb, rid, arg) {
            term_slots.push((slot, ty));
            continue;
        }
        let ty = match kb.get_term(arg) {
            Term::Const(lit) => {
                let lit = lit.clone();
                literal_sort(kb, &lit)
            }
            // A type written as data is a value of `Type` (proposal 055 §2), as a goal's
            // argument reads it ([`constrain_arg`]) and a fact's key does (077 S3.4). Walked as
            // a construction, a constructor's type face read as the constructor: `fact
            // holds(Box[V = Int64])` over `entity Box(v: Int64)` joined its column to `Box[V =
            // ?_]`.
            _ if is_type_written_as_data(kb, &TermIdView(arg)) => type_type_value(kb),
            _ => {
                let name = kb.intern("column");
                let fresh = kb.fresh_var(name);
                let ty = Value::term(kb.alloc(Term::Var(Var::Global(fresh))));
                collect_term_type_constraints(kb, arg, Some(&ty), &mut st);
                ty
            }
        };
        term_slots.push((slot, ty));
    }
    let (term_slot_slots, term_slot_types): (Vec<SlotKey>, Vec<Value>) =
        term_slots.into_iter().unzip();
    // What the clause's constructions make is the rule-body pass's to judge, and this pass
    // reports no finding of the clause: resolved here, their goals would be resolved again
    // per column read, for nothing.
    st.instances.clear();
    let (typing, term_slot_types) = finish_clause_typing(kb, ClauseSite::Rule { rid, head }, st, term_slot_types);
    let mut columns = Vec::with_capacity(slots.len());
    // The slots whose variable nothing types and a goal that read nothing takes: such a column
    // says nothing ([`GoalColumn::unread`]).
    let mut unread_slots: Vec<SlotKey> = Vec::new();
    let mut frame: Option<Vec<VarId>> = None;
    // Proposal 060 §3 — A COLUMN THAT THE HEAD GIVES NO TYPE, AND THAT THE CLAUSE TESTS, TAKES ANY
    // VALUE, where the head types another column: `rule narrow(?x, ?y: T, …) :-
    // SortDomain[T].check(?x, [], ?open), ?y <=> ?x` is there for a `?x` that nothing proves a `T`.
    // Every other column with no written type is still read with the body, and so is each column of
    // a head that writes no type.
    let written: Vec<u32> = kb.rule_type_bounds(rid).iter().map(|(d, _)| *d).collect();
    let tested = if written.is_empty() { Vec::new() } else { tested_vars(kb, &body) };
    for (slot, arg) in slots {
        let d = arg.var_key(kb);
        let left_open = d.is_some_and(|d| tested.contains(&d) && !written.contains(&d));
        let ty = match d {
            Some(_) if left_open => {
                let name = kb.intern("column");
                let fresh = kb.fresh_var(name);
                Value::term(kb.alloc(Term::Var(Var::Global(fresh))))
            }
            // A variable the clause types nowhere is a column of every type; left out, the
            // slot was dropped from the relation and the other clauses' type with it.
            Some(d) => match typing.var_types.get(&d) {
                Some(ty) => ty.clone(),
                None => {
                    if typing.unread_vars.contains(&d) {
                        unread_slots.push(slot);
                    }
                    let name = kb.intern("column");
                    let fresh = kb.fresh_var(name);
                    Value::term(kb.alloc(Term::Var(Var::Global(fresh))))
                }
            },
            None => {
                let at = term_slot_slots.iter().position(|s| *s == slot)?;
                term_slot_types[at].clone()
            }
        };
        // The columns are generalized as terms ([`generalize_term`] builds the type both
        // clauses are instances of). A clause's typing is read off types written in it, a
        // `domain` goal's included, which [`constrain_domain_test`] takes only where it has a
        // term; so every type here has one.
        let ty = crate::kb::node_occurrence::value_to_term(kb, &ty)
            .expect("a column's type is a type, which has a term");
        // A type the stored clause names by its frame slot — the clause's own type parameter,
        // in the guard's read and the typed column's `domain` test the load wove in — is that
        // parameter opened for this reading, as a citation opens the clause.
        let ty = if kb.mentions_var(&TermIdView(ty), &|v| matches!(v, Var::DeBruijn(_))) {
            let frame = frame.get_or_insert_with(|| {
                let name = kb.intern("column");
                let len = (kb.rule_arity(rid) as usize).max(kb.rule_globals(rid).len());
                (0..len).map(|_| kb.fresh_var(name)).collect()
            });
            kb.term_from_debruijn(ty, frame)
        } else {
            ty
        };
        // A variable a column of some type gives, and nothing else types, makes this column
        // one too: `anyHolds(?x) :- holds(?x)` holds `holds`'s values.
        let some = !left_open && d.is_some_and(|d| typing.some_typed.contains_key(&d));
        columns.push(GoalColumn {
            slot,
            ty,
            unread: false,
            some,
        });
    }
    // A column whose type is a variable no other column names, and which an argument of a
    // goal that read nothing has: `?e` in `anc(?c, ?e) :- parent(of: ?c, is: ?m), anc(?m,
    // ?e)` while `anc` is being read.
    let types: Vec<TermId> = columns.iter().map(|c| c.ty).collect();
    for column in &mut columns {
        let Term::Var(v) = kb.get_term(column.ty) else {
            continue;
        };
        let v = *v;
        let once = types.iter().map(|t| count_var_occurrences(kb, *t, v)).sum::<usize>() == 1;
        column.unread = once
            && (unread_slots.contains(&column.slot)
                || typing.unread.iter().any(|u| u.index_var(kb) == Some(v)));
    }
    Some(columns)
}

/// The clause variables that a goal of `body` tests: `?x` of `SortDomain[T].check(?x, ?rest, ?open)`,
/// as written and as the typer lowered it. A test in a choice or under a `not` is not one of the
/// clause's own.
fn tested_vars(kb: &KnowledgeBase, body: &[Rc<NodeOccurrence>]) -> Vec<u32> {
    let lowered = [APPLY_CHECK_GOAL, APPLY_CHECK_OPEN_GOAL].map(|goal| kb.try_resolve_symbol(goal));
    body.iter()
        .filter_map(|goal| {
            let (functor, args, _) = expr_call_parts(goal.as_expr()?)?;
            let value = match is_domain_check(kb, functor) {
                true => args.first()?,
                false => args.get(1).filter(|_| lowered.contains(&Some(functor)))?,
            };
            match value.as_expr() {
                Some(Expr::Var(Var::DeBruijn(d))) => Some(*d),
                _ => None,
            }
        })
        .collect()
}

/// `columns` with every variable in them renamed to a fresh one — the enclosing sort's
/// parameters too, since a goal is an activation of its own — one renaming for all of them,
/// so a variable two columns share stays shared.
fn freshen_columns(
    kb: &mut KnowledgeBase,
    columns: &[(SlotKey, ColumnType)],
) -> Vec<(SlotKey, ColumnType)> {
    freshen_columns_renaming(kb, columns).0
}

/// [`freshen_columns`], with each variable renamed and its fresh copy: `(variable, copy)`.
pub(super) fn freshen_columns_renaming(
    kb: &mut KnowledgeBase,
    columns: &[(SlotKey, ColumnType)],
) -> (Vec<(SlotKey, ColumnType)>, Vec<(VarId, VarId)>) {
    let mut vars: Vec<VarId> = Vec::new();
    let mut seen = HashSet::new();
    for (_, ty) in columns {
        if let ColumnType::Of(ty) = ty {
            crate::kb::node_occurrence::collect_value_type(kb, ty, &mut vars, &mut seen);
        }
    }
    if vars.is_empty() {
        return (columns.to_vec(), Vec::new());
    }
    let mut renaming = Substitution::new();
    let mut copies: Vec<(VarId, VarId)> = Vec::with_capacity(vars.len());
    for v in vars {
        let fresh = kb.fresh_var(v.name());
        let term = kb.alloc(Term::Var(Var::Global(fresh)));
        renaming.bind_term(kb, v, term);
        copies.push((v, fresh));
    }
    let columns = columns
        .iter()
        .map(|(slot, ty)| {
            let ty = match ty {
                ColumnType::Of(ty) => ColumnType::Of(walk_type_deep_value(kb, &renaming, ty)),
                ColumnType::Some => ColumnType::Some,
            };
            (*slot, ty)
        })
        .collect();
    (columns, copies)
}

/// Does a goal on `callee` from a clause of `caller` close a cycle — is `callee` a relation
/// whose clauses reach `caller` through their goals, other than `caller` itself? Read off
/// the goals of every clause reachable from `caller` once per typer run
/// (`rule_goal_cycle_memo`): the relations each reaches are numbered by the cycle they are
/// in, Tarjan's way.
pub(super) fn same_rule_goal_cycle(kb: &mut KnowledgeBase, caller: Symbol, callee: Symbol) -> bool {
    if caller == callee {
        return false;
    }
    let of = |kb: &mut KnowledgeBase, f: Symbol| -> u32 {
        if let Some(c) = kb.rule_goal_cycle_memo.borrow().get(&f) {
            return *c;
        }
        number_rule_goal_cycles(kb, f);
        kb.rule_goal_cycle_memo.borrow()[&f]
    };
    of(kb, caller) == of(kb, callee)
}

/// Number the cycles of the relations reachable from `root` through their rule goals
/// ([`same_rule_goal_cycle`]), with Tarjan's walk.
fn number_rule_goal_cycles(kb: &mut KnowledgeBase, root: Symbol) {
    struct Walk {
        index: HashMap<Symbol, u32>,
        low: HashMap<Symbol, u32>,
        stack: Vec<Symbol>,
        on_stack: HashSet<Symbol>,
        next: u32,
    }
    fn visit(kb: &mut KnowledgeBase, w: &mut Walk, f: Symbol) {
        w.index.insert(f, w.next);
        w.low.insert(f, w.next);
        w.next += 1;
        w.stack.push(f);
        w.on_stack.insert(f);
        for g in rule_goal_callees(kb, f) {
            if kb.rule_goal_cycle_memo.borrow().contains_key(&g) {
                continue;
            }
            if !w.index.contains_key(&g) {
                visit(kb, w, g);
                let low = w.low[&f].min(w.low[&g]);
                w.low.insert(f, low);
            } else if w.on_stack.contains(&g) {
                let low = w.low[&f].min(w.index[&g]);
                w.low.insert(f, low);
            }
        }
        if w.low[&f] == w.index[&f] {
            let mut memo = kb.rule_goal_cycle_memo.borrow_mut();
            let id = memo.len() as u32;
            while let Some(g) = w.stack.pop() {
                w.on_stack.remove(&g);
                memo.insert(g, id);
                if g == f {
                    break;
                }
            }
        }
    }
    let mut w = Walk {
        index: HashMap::new(),
        low: HashMap::new(),
        stack: Vec::new(),
        on_stack: HashSet::new(),
        next: 0,
    };
    visit(kb, &mut w, root);
}

/// The relations `functor`'s clauses hold goals on ([`rule_goal_functor`]), each once.
fn rule_goal_callees(kb: &KnowledgeBase, functor: Symbol) -> Vec<Symbol> {
    fn walk(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, pos: BodyPos, out: &mut Vec<Symbol>) {
        let Some(expr) = occ.as_expr() else { return };
        if matches!(pos, BodyPos::Goal(_) | BodyPos::GoalTuple(_)) {
            if let Some(g) = rule_goal_functor(kb, expr, pos) {
                if !out.contains(&g) {
                    out.push(g);
                }
            }
        }
        let mut children: SmallVec<[Rc<NodeOccurrence>; 8]> = SmallVec::new();
        for_each_child(expr, |c| children.push(Rc::clone(c)));
        let child_pos = child_body_positions(kb, expr, pos, children.len());
        for (c, p) in children.iter().zip(child_pos) {
            walk(kb, c, p, out);
        }
    }
    let mut out = Vec::new();
    for rid in kb.rules_by_functor_iter(functor) {
        for node in kb.rule_body_nodes(rid) {
            walk(kb, node, BodyPos::Goal(GoalCommit::Top), &mut out);
        }
    }
    out
}
