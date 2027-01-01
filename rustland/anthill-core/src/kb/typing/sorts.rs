//! Unified type checking: `type_check_sorts` and the per-sort checks it drives
//! (signatures, effects, entity facts, provides).

use super::*;

/// What ONE `load_all` call added to the KB — the typer's work list.
///
/// TWO HALVES THAT TRAVEL TOGETHER, and for a long time only the first existed. The sort
/// loop reaches a fact through its constructor's SORT and a rule through its domain SORT,
/// so given the sorts a call defined it checks exactly the clauses written under THOSE.
/// Loaded in one call with the stdlib, that is every clause there is. Loaded in a LATER
/// call, a clause under a sort the earlier call defined is under no sort in the list and
/// was never checked. MEASURED over a base `box(n: Int64)`, each refused in one call and
/// loading clean in two — through a second `load_all` and through `KB.loaded` alike:
///
///   * `fact box(n: "seven")`, and its exact other spelling `rule box(n: "seven") :- true`;
///   * a rule with contradictory variable types, written into the base's sort through a
///     second `namespace` entry.
///
/// Found by running the suite with the stdlib and the test's files loaded in two calls
/// (WI-20261006-SZKV7; `docs/design/test-infrastructure.md` §4 A3).
///
/// THE CLAUSES ARE A RANGE OF RULE SLOTS, not a list a producer keeps. Every clause the
/// call asserted before its typer is in it whatever wrote it — a `fact`, a `rule`, a
/// derivation — which is what the sort loop's bucket walk sees in one call, and what a
/// list fed by ONE producer (`LoadResult::fact_rule_ids`, pushed to by `load_fact` alone)
/// does not.
///
/// BUILT BY A LOAD, NOT BY A CALLER: [`LoadResult::loaded`](crate::kb::load::LoadResult)
/// for the load that just ran, [`Loaded::nothing`] to re-run the typer over a KB nothing
/// was added to. The fields are the crate's, so "these sorts and no clauses" — the call
/// that reproduces the defect above — is not something a test can write by accident.
#[derive(Clone, Debug)]
pub struct Loaded<'a> {
    /// The sorts the call defined — `LoadResult::defined_sorts`. The sort loop's list.
    pub(crate) sorts: &'a [Symbol],
    /// Sorts the call defined in a file that then FAILED to load. The loop does not visit
    /// them — a file that did not load was never typed, and still is not — but they are
    /// this call's all the same, so a clause under one is not "under a sort an earlier
    /// call defined". Empty for a load that succeeded.
    pub(crate) refused_sorts: &'a [Symbol],
    /// The clauses the call asserted before its typer — `LoadResult::loaded_rules`.
    pub(crate) rules: Range<usize>,
}

impl Loaded<'_> {
    /// Nothing added: a RE-RUN of the typer's whole-KB passes — the free-op sweep, the
    /// signature and rule-body checks — over what the KB already holds.
    pub fn nothing() -> Self {
        Loaded {
            sorts: &[],
            refused_sorts: &[],
            rules: 0..0,
        }
    }
}

/// THE typer entry: check what one `load_all` call added (see [`Loaded`]) and return
/// errors as `LoadError`. Use [`type_check_sorts_typed`] when structured `TypeError`
/// values are needed (programmatic access, IDE diagnostics).
///
/// It is what the load pipeline calls, and — because its argument can only come from a
/// load — what a hand-driven call after a `run_typer: false` load runs too:
/// `type_check_sorts(&mut kb, result.loaded())` is given the same work list the
/// pipeline's own call would have been, so the two cannot disagree.
pub fn type_check_sorts(kb: &mut KnowledgeBase, loaded: Loaded<'_>) -> Vec<LoadError> {
    let (typed, sources) = type_check_sorts_collect(kb, loaded);
    typed
        .iter()
        .zip(sources.iter())
        .map(|(e, src)| {
            let le = e.to_load_error(kb);
            // WI-745: attribute to the file the error's span indexes into (an
            // entity-fact / op-body error carries its file's `source_id`), so it
            // renders `path:line:col` instead of a byte offset naming nothing.
            match src {
                Some(sid) => le.located_in_kb_source(kb, *sid),
                None => le,
            }
        })
        .collect()
}

/// Feature flag — type-check + simp-rewrite operations declared at
/// *namespace* level (free functions, e.g. the `anthill.cli.parse` parser).
/// They have bodies in `op_bodies` but no `SortInfo`, so the sort loop in
/// [`type_check_sorts_typed`] never reaches them; before WI-289 they were
/// **not type-checked at all** (a pre-existing gap, independent of WI-283).
///
/// **ON (WI-289, delivered).** The typer now handles the free-op-body
/// constructs that the trial sweep surfaced — higher-order calls of
/// `Function[A, B]`-typed values (`f(f(x))`, via [`arrow_function_compatible`]),
/// effect-declaration checks, and name resolution — and the eval fixtures that
/// genuinely lacked a declaration were fixed. Kept as a named marker for the
/// free-op sweep below (and so the acceptance's `TYPECHECK_FREE_OPS = true`
/// stays greppable); the `false` path is retained only as a debug kill-switch.
const TYPECHECK_FREE_OPS: bool = true;

/// Structured form of [`type_check_sorts`]: returns `Vec<TypeError>`,
/// preserving occurrence ids and term ids so consumers can format on
/// demand or filter by variant.
pub fn type_check_sorts_typed(kb: &mut KnowledgeBase, loaded: Loaded<'_>) -> Vec<TypeError> {
    type_check_sorts_collect(kb, loaded).0
}

/// WI-745: like [`type_check_sorts_typed`], but also returns, parallel to the
/// errors, the `SourceId` of the file each error's span indexes into — `None`
/// for a whole-KB pass whose error isn't tied to one file. Entity-fact and
/// operation-body errors are tagged (all of one fact's / one body's occurrences
/// carry that file's `source_id`), so `type_check_sorts` can render them
/// `path:line:col` instead of a bare byte offset. Passes after the sort loop
/// (signature/rule-body/provider checks) leave `None`.
pub(super) fn type_check_sorts_collect(
    kb: &mut KnowledgeBase,
    loaded: Loaded<'_>,
) -> (Vec<TypeError>, Vec<Option<crate::span::SourceId>>) {
    let sort_names = loaded.sorts;
    // WI-20261010-9BKZ4 — A TYPER RUN STARTS FROM NO MEMOIZED DISPATCH. `resolve_cache`
    // keeps who answered a spec-op goal, and its own rule is that whoever asserts a
    // provision after it filled must drop it; a later LOAD is such a producer and nothing
    // did. MEASURED, an unsealed base and then a file with a strictly more specific
    // provision: the file's own call was answered with the base's memoized choice (12
    // where one load of both answers 2), and a COPY of the same base, whose memos start
    // empty, answered 2 — so the two test recipes disagreed. Every answer this run
    // memoizes is read off the provisions as they now stand.
    kb.invalidate_resolve_cache();
    kb.invalidate_rule_goal_columns();
    let oracle = oracle_on();
    if oracle {
        oracle_reset();
    }
    let mut errors: Vec<TypeError> = Vec::new();
    // Parallel to `errors`: the file each error belongs to, where known.
    let mut sources: Vec<Option<crate::span::SourceId>> = Vec::new();
    // WI-656 — build the O(1) operation-signature index once, up front: the per-op
    // and per-node passes below make `lookup_operation_info` the typer's hottest
    // call, and without this index each call linearly scans every `OperationInfo`
    // fact (quadratic overall). Every `OperationInfo` fact is asserted by now.
    let malformed_type_params = crate::kb::op_info::build_op_signatures(kb);
    // WI-849 — the LOUD half of `extract_type_params`' skip. A `type_params` entry that
    // is not a logical variable cannot become a type parameter, and dropping it silently
    // (which is what happened before) leaves the parameter uncheckable, unbindable and
    // unskolemizable with no diagnostic anywhere. The decode itself cannot raise — it
    // runs under `&KnowledgeBase`, pre-typer — so the sweep above carries the offenders
    // out and they are reported here. `None` source: this is a whole-KB pass, and the
    // offending fact carries no occurrence span.
    for (op_sym, bad) in malformed_type_params {
        // Rendered HERE, where a renderer is in reach. `build_op_signatures` carries the
        // offending VALUE out rather than a string precisely so this renders readably
        // instead of the `Fn { functor: Symbol(16), … TermId(3060) }` a `{:?}` at the
        // decode site produced. Carrier-neutral, so a value-fact head's bad entry — which
        // has no `TermId` at all — renders by the same path as a term-carried one.
        // `TermPrinter` for a term-carried offender: it is a general TERM printer
        // (`.anthill` source text), whereas `type_display_name_value` is a TYPE renderer
        // and falls back to leaking `TermId(13506)` for an entry that is not a type —
        // which is exactly what an offender here is. A non-term carrier has no TermId to
        // print, so it renders by the carrier-neutral path.
        let rendered = match &bad {
            Value::Term { id, .. } => {
                crate::persistence::print::TermPrinter::over(kb).print_term(*id)
            }
            other => type_display_name_value(kb, other),
        };
        errors.push(TypeError::Other {
            site: TypeError::here(),
            span: None,
            context: TypeErrorContext::OperationTypeParams { op_name: op_sym },
            expected: "each `type_params` entry to be a type variable".to_string(),
            // Says "the `OperationInfo` fact naming X", NOT "operation X" (review): the
            // loader writes every `type_params` entry as a variable, so what reaches here is a
            // record the loader did not write. A program's own is refused at load since
            // WI-20261221-0H36M (`refuse_if_head_is_a_loader_record`, user 2026-12-25) — it was
            // not always shadowed by the loader's, as this said: `build_op_signatures` keeps the
            // FIRST fact per name, and one written before the declaration was read first
            // (MEASURED 2026-12-25). So the report is reached by a record a host asserts itself,
            // and calling its name an operation would name the wrong thing, the same defect
            // WI-839's review fixed in `TypeArgsOnNonOperation`.
            actual: format!(
                "the `OperationInfo` fact naming '{}' declares a type parameter that is \
                 not a variable ({rendered}), so it can never be bound at a call, checked \
                 for being unconstrained, or skolemized in a body",
                kb.qualified_name_of(op_sym),
            ),
        });
        sources.push(None);
    }
    // WI-659 — likewise index the SortAlias facts once: `resolve_sort_alias` is
    // called on many sort-references per node and was the #1 hotspot post-WI-656
    // (a double linear scan of every SortAlias fact per call).
    build_sort_alias_index(kb);
    // WI-660 — the SortProvidesInfo (provider/coherence) index is NOT built here any
    // more (WI-20261010-ANK4X): it takes each row where the row is asserted, so it
    // stands already, as it does for a run of the typer made by hand.
    // WI-671 — index the SortInfo (per-sort reflect metadata) facts once, keyed by the
    // sort's short name, so the four per-query keyed lookups (`find_sort_info` — called
    // once per sort in the loop below — `sort_operation_names`, `operations_of_sort`,
    // `collect_sort_operations`) stop scanning every SortInfo fact per call. Sound
    // build-once: SortInfo is frozen at the end of the file-loading loop (only
    // `emit_sort_info` asserts it; nothing re-asserts it), so no runtime guard is
    // needed and no eq_derive rebuild (eq_derive never touches SortInfo).
    build_sort_info_index(kb);
    // WI-1112 — and the SortRequiresInfo facts, keyed by canonical `sort_ref`, so
    // `collect_sort_requires` stops scanning the whole relation once per requires-TREE
    // node. Sound here: both its producers (`load_requires_decl`,
    // `resolve_requires_bindings`) are done by this line, and any later one drops the
    // index via `invalidate_requires_chain_cache` — see `KnowledgeBase::requires_index`.
    build_requires_index(kb);
    // WI-657(6) — resolve the `anthill.reflect.TupleLiteral` symbol once, so the
    // per-constructor-arg `is_tuple_lit` compares a `Symbol` rather than the long
    // qualified-name string. Reflect is fully loaded by now; `None` (reflect-less
    // KB) leaves `is_tuple_lit` on its exact string fallback.
    kb.tuple_literal_sym = kb.try_resolve_symbol(dt::qualified(dt::TUPLE_LITERAL));
    // WI-314 / WI-20260920-E3DC5 — the region set for result-escape masking. PROGRAM-GLOBAL
    // and loop-invariant across this pass, so it is computed here, once, and threaded into
    // every `check_operation_bodies` call; that function used to compute it itself and so
    // walked the whole provision relation once per SORT. Its own comment carries the
    // measurement and the `debug_assert` that pins the invariance.
    //
    // ABOVE BOTH CALLS, so the sort loop and the free-op sweep share the one set.
    let region_sorts = crate::kb::region::region_sorts(kb);

    // Each sort's constructors and operations, read ONCE: the clause pass and the body pass
    // below walk them, and `check_late_clauses` needs the constructors to know which clauses
    // are the loop's. `SortInfo` is frozen by now, so the answer cannot change under any.
    // Without reflect there is no `SortInfo` to read, and neither pass checks anything.
    let reflect = kb.try_resolve_symbol("anthill.reflect.SortInfo").is_some();
    let sort_infos: Vec<(Symbol, (Vec<Symbol>, Vec<Symbol>))> = if reflect {
        sort_names
            .iter()
            .filter_map(|&sort_sym| match find_sort_info(kb, sort_sym) {
                Some(info) => Some((sort_sym, info)),
                // WI-928 — JUSTIFIED, and only since that ticket. `sort_names` is
                // `LoadResult.defined_sorts`, and both of its producers emit a `SortInfo`
                // for every name they push: `load_sort_with_body` (always did) and
                // `load_entity` (§6.3's free-standing spelling). So a `None` is no longer
                // "this declaration has no record" — the shape that made this arm a SILENT
                // SKIP of 68 entities' facts, which is the defect that ticket fixed. What
                // remains is a KB that has no `anthill.reflect.SortInfo` symbol to emit
                // under at all, i.e. one loaded without reflect: `reflect` above answers
                // that case for the whole pass, so reaching here means a caller passed a
                // name that no load defined. Nothing to report about it and nothing to
                // check — there is no declaration. MEASURED rather than argued: two
                // full-workspace runs with a `panic!` in this arm never reached it.
                None => None,
            })
            .collect()
    } else {
        Vec::new()
    };

    // THE CLAUSES, BEFORE THE RULE SWEEP WEAVES THEM. A fact against its constructor's
    // fields, a rule against the pattern fragment — read as the author wrote them.
    if reflect {
        // The call's clauses under sorts an EARLIER call defined — BEFORE the loop, where
        // one call over both would have met them: the earlier sorts come first in its
        // list. Inside this guard on purpose: without reflect the loop checks no clause
        // at all, and a later call must not be held to more than one call is.
        check_late_clauses(kb, &loaded, &sort_infos, &mut errors, &mut sources);
        for (sort_sym, (ctor_syms, _)) in &sort_infos {
            check_entity_facts(kb, ctor_syms, &mut errors, &mut sources);
            check_pattern_fragment(kb, *sort_sym, &mut errors);
            // WI-745 invariant, restored INSIDE the loop (review): `sources` must stay
            // parallel to `errors`, and `check_pattern_fragment` takes only `errors` (its
            // diagnostics are per-SORT, with no one file to attribute them to). The pad
            // at the end of this function cannot substitute — once this sort emits one,
            // every LATER sort's entity-fact error pairs with the PREVIOUS error's
            // `SourceId` and renders `path:line:col` for the wrong file.
            sources.resize(errors.len(), None);
        }
    }

    // Proposal 077 S3.4 — each fact of a parametrized relation the load wrote a clause of, filed
    // under its type, before anything this run resolves selects facts by a goal's type. An
    // earlier load's goal on a relation whose facts were filed again is typed again by the sweep,
    // and the load is refused where such a goal is in a body the sweep does not type again —
    // and so is every load after it.
    let refiled = file_fact_type_keys(kb, &loaded);
    retype_readers_of_refiled_relations(kb, &refiled, &loaded);
    sources.resize(errors.len(), None);
    report_stale_fact_selections(kb, &mut errors, &mut sources);

    // The operations this run types: each sort's, and — WI-289 (ON, see
    // [`TYPECHECK_FREE_OPS`]) — every operation body no sort of this load owns, typed and
    // simp-rewritten the same way. A symbol list, read before any body is typed (typing
    // mutates `op_bodies` via the simp write-back); `check_operation_bodies` skips body-less
    // / OperationInfo-less symbols and derives each op's enclosing sort from its QN parent (a
    // namespace ⇒ no requires).
    //
    // WI-20261010-9BKZ4 — AND NOT A SEALED LOAD'S. "No sort of this load owns it" is
    // every operation the KB holds once an earlier load's are counted: a four-line file
    // loaded after the standard library typed every library body again, 99 ms of that
    // 267 ms load. A sealed load's bodies were typed by that load, and what a later one
    // could have changed in them is refused (`sealed::sealed_code_refusals`); the
    // oracle types them all the same and says if that changed anything.
    let sort_owned_ops: HashSet<Symbol> = sort_infos
        .iter()
        .flat_map(|(_, (_, ops))| ops.iter().copied())
        .collect();
    let (free_ops, sealed_ops) = if TYPECHECK_FREE_OPS {
        let (free, sealed): (Vec<_>, Vec<_>) = kb
            .op_checked_texts_iter()
            .filter(|(s, _)| !sort_owned_ops.contains(s))
            .partition(|(s, _)| !kb.sealed.holds_typed_operation(*s));
        // In the order the bodies were written, as the constants below are: the
        // operation table is a hash map, and its order is another each run. The sealed
        // ones are read by the oracle alone.
        let in_written_order = |mut ops: Vec<(Symbol, &Rc<NodeOccurrence>)>| -> Vec<Symbol> {
            ops.sort_by_cached_key(|(s, body)| written_order(body.written_site(), *s));
            ops.into_iter().map(|(s, _)| s).collect()
        };
        let free_ops = in_written_order(free);
        let sealed_ops = if oracle { in_written_order(sealed) } else { Vec::new() };
        (free_ops, sealed_ops)
    } else {
        (Vec::new(), Vec::new())
    };

    // WI-20261117-8J8NG — EVERY RULE BEFORE THE OPERATION BODIES WHOSE TYPING RUNS IT. Typing
    // a body runs rules: a guard is refuted, a precondition proved, an in-body proof and a
    // contract's proof discharged (`prove_from_gamma`), and each may run a relation's clauses
    // and take a guarded `=` law as a premise (§5.3); and a citation in a body is routed to
    // the requirement reads of the clauses it cites. When the rules were typed and woven
    // after the bodies, a rule of THIS load had no reads yet where the same rule of an EARLIER
    // load had them, so the same program was decided in two loads and undecided in one.
    // MEASURED: `effects { Boom :- firstIs(r, -1) }` at `g(made[A = Int64, WeakOrd =
    // Descending](1, 5))`, with `rule cmp[A](…) :- WeakOrd[T = A], WeakOrd.compare(…)` and
    // `made` in an earlier load, was refuted, and in the program's own load owed `Boom`
    // (WI-20261105-CBRD2: a proof derives no dictionary from the values). WI-20261117-22S8N
    // had moved the untagged guarded laws ahead alone; now the whole sweep is: a load's
    // bodies are typed over its rules as a later load's are over an earlier one's.
    //
    // What a pass of this sweep reads of the bodies stays after them: the citation routes'
    // refusals ([`take_citation_refusals`] — the routes themselves are found where each
    // citation is typed, the reads being there), the unsuppliable-requirement report (the
    // callee's body classifications), and the sealed-code refusals.
    //
    // The signature-level checks first, as before the rule sweep: the operation and entity
    // metadata the rule collection and its dispatch read is settled by then.
    //
    // WI-398: signature well-formedness over EVERY operation — independent of the
    // sort/body split, so a body-less FREE spec is covered too.
    errors.extend(check_operation_signatures(kb));
    errors.extend(check_sort_parameter_carriers(kb));
    // WI-20261013-50ZMN: and which requirement each of an operation's unnamed
    // `requires` lines states, where its frame holds two it could be.
    errors.extend(check_unnamed_requirement_lines(kb));
    // WI-701 (proposal 054 §"Branch and External"): reject a declared effect row that
    // carries BOTH Branch and External — a Branch region may not perform External.
    // Load-time, over every OperationInfo fact, like the signature check above.
    errors.extend(check_branch_external_exclusion(kb));
    let run_ops: Vec<Symbol> = sort_owned_ops.iter().copied().chain(free_ops.iter().copied()).collect();
    // A constant's value is a body too: typed, with the equations applied, and stored as
    // typed, whether or not an operation ever reads the constant. And a sealed load's is
    // typed once, as its operation bodies are — the same split, the same oracle, and the
    // refusal below asks both.
    let (constants, sealed_constants) = constant_values_by_seal(kb);
    // From here to the end of the constants' pass, a proof that reaches one of the run's bodies
    // or constants before its turn has it typed there ([`body_readiness`]); and until the rule
    // sweep is done, a citation a body writes waits for the reads it is routed to
    // ([`route_citation`]). The queues are this run's from their marks on: a run made inside a
    // run — none is today — leaves the outer's to it, and gives its record back.
    let outer_bodies = kb
        .bodies_in_run
        .replace(BodiesInRun::new(run_ops.iter().copied(), &constants, region_sorts.clone()));
    let outer_elaborated = std::mem::replace(&mut kb.rules_elaborated, false);
    let citations_mark = kb.pending_citation_routes.len();
    let refusals_mark = kb.citation_refusals.len();
    let written_mark = kb.written_values.len();
    // The run's contracts, typed ahead of the sweep that reads them: a rule body's call of an
    // operation is refuted at its precondition's typed conjuncts.
    type_contracts_ahead(kb, &run_ops, &region_sorts);
    if let Some(run) = kb.bodies_in_run.as_mut() {
        run.type_on_demand();
    }
    elaborate_rules(kb, oracle, &mut errors, &mut sources);
    settle_pending_citation_routes(kb, citations_mark);

    // THE BODIES, over the rules: each sort's, then the free ones, then the constants.
    for (_, (_, op_syms)) in &sort_infos {
        check_operation_bodies(kb, OpBodyPass::Full, op_syms, &mut errors, &mut sources, &region_sorts);
        sources.resize(errors.len(), None);
    }
    if !free_ops.is_empty() {
        check_operation_bodies(kb, OpBodyPass::Full, &free_ops, &mut errors, &mut sources, &region_sorts);
    }
    check_constant_bodies(kb, &constants, &mut errors, &mut sources);
    // What typing on demand reported, each with its file.
    sources.resize(errors.len(), None);
    let run = std::mem::replace(&mut kb.bodies_in_run, outer_bodies)
        .expect("the run's record stands until its bodies are typed");
    for (err, src) in run.into_reported() {
        errors.push(err);
        sources.push(src);
    }
    kb.rules_elaborated = outer_elaborated;
    if oracle && !sealed_ops.is_empty() {
        oracle_type_sealed_operations(kb, &sealed_ops, &region_sorts);
    }
    if oracle && !sealed_constants.is_empty() {
        oracle_type_sealed_constants(kb, &sealed_constants);
    }
    // …and what a `@[simp]` rule that is not a sealed load's would have done to one.
    // HERE: it types the sealed bodies the rule could reach, and what typing a body
    // queues is drained below, by this run.
    sources.resize(errors.len(), None);
    simp_rules_that_reach_a_sealed_body(kb, &region_sorts, &mut errors, &mut sources);

    // WI-945: every call site whose parent-bundle dictionary could not be built for an
    // element nothing at the call pins. HERE and not inside either sweep above: the
    // verdict reads the CALLEE's body classifications, and only now has every body
    // been through one of the two.
    report_unsuppliable_requirements(kb, &mut errors, &mut sources);
    // …and nothing may park after it. Only `check_operation_bodies` sets the
    // `enclosing_op` the park is gated on, so today no later pass can — this asserts
    // that rather than trusting it, because a park added downstream would otherwise be
    // dropped in silence (/code-review).
    debug_assert!(
        kb.unsuppliable_requirements.is_empty(),
        "a requirement refusal was parked after `report_unsuppliable_requirements` drained \
         the queue — it would never be reported",
    );

    // WI-20260911-5G28A S2: what the routes of the citations the bodies wrote refused —
    // each routed where its body was typed, the reads being there by then; a `const` value's
    // here ([`take_citation_refusals`]). Each names its file.
    route_citations_from(kb, citations_mark);
    sources.resize(errors.len(), None);
    for (err, src) in take_citation_refusals(kb, refusals_mark) {
        errors.push(err);
        sources.push(src);
    }
    // A bracket the loader refused was the load's: its bodies are typed.
    kb.refused_bracket_sites.clear();

    // Proposal 060 §8 — the `check` of each value that the program writes, once every rule is
    // elaborated and every body typed.
    let constant_syms: Vec<Symbol> = constants.iter().map(|c| c.symbol).collect();
    note_body_values(kb, &run_ops, &constant_syms);
    note_head_values(kb);
    let narrower = narrower_body_values(kb, &run_ops, &constant_syms);
    let said: Vec<_> =
        errors.iter().zip(&sources).filter_map(|(e, s)| Some(((*s)?, e.span(kb)?))).collect();
    for (err, src) in settle_written_values(kb, written_mark, &said).into_iter().chain(narrower) {
        errors.push(err);
        sources.push(src);
    }

    // 077 S3.5c — each quantified constraint's goals, typed as one query once the rules and the
    // bodies are: its goals read the columns their typing stamped.
    sources.resize(errors.len(), None);
    type_constraint_goals(kb, &mut errors, &mut sources);

    // WI-745: `sources` stays parallel to `errors` — the sealed-code passes below push in
    // pairs, and the caller zips the two, so a refusal pushed above without its source would
    // otherwise take the ones after it with it.
    sources.resize(errors.len(), None);
    // WI-20261010-9BKZ4 — the other thing a later load could have changed in a sealed
    // body: who answers its dispatches. LAST, and inside the run, so that every typer
    // run raises it and the provision index it asks is this run's.
    provisions_that_change_a_sealed_dispatch(kb, &mut errors, &mut sources);
    sorts_a_later_load_moves(kb, &mut errors, &mut sources);
    clauses_that_change_a_sealed_relation(kb, &mut errors, &mut sources);
    if oracle {
        oracle_verdict(
            errors
                .iter()
                .any(|e| matches!(e, TypeError::ChangesSealedCode { .. }))
                || crate::kb::load::declares_a_sealed_name_again(kb),
        );
    }
    (errors, sources)
}

/// WI-20261117-8J8NG — THE CONTRACTS OF `ops`, TYPED AHEAD OF THE RULE SWEEP. A rule body's
/// call of an operation is refuted at the operation's precondition as typed — the typed
/// conjunct of each comparison and of its negation ([`type_contract_comparisons`]), which
/// `check_operation_bodies` types before the body — and the rule sweep runs before the
/// bodies. So each contract is typed here first, and again where its operation's body is,
/// which reports what it refuses: what this pass reports is dropped, and what it parks for
/// the end-of-typing report, or queues of a citation, is taken back. Typing a contract twice
/// records the same conjuncts, the second over the first. Only an operation that declares a
/// comparison to type is handed to it ([`declares_contract_comparisons`]).
fn type_contracts_ahead(kb: &mut KnowledgeBase, ops: &[Symbol], region_sorts: &HashSet<Symbol>) {
    let ops: Vec<Symbol> = ops
        .iter()
        .copied()
        .filter(|&op| declares_contract_comparisons(kb, op))
        .collect();
    let parked = kb.unsuppliable_requirements.len();
    let waiting = kb.pending_citation_routes.len();
    let (mut errors, mut sources) = (Vec::new(), Vec::new());
    check_operation_bodies(kb, OpBodyPass::ContractsOnly, &ops, &mut errors, &mut sources, region_sorts);
    kb.unsuppliable_requirements.truncate(parked);
    // A citation the pass queued is of a copy it typed: nothing routes it (the pass routes
    // none, its rules not elaborated), and the body's pass queues its own.
    kb.pending_citation_routes.truncate(waiting);
}

/// WI-20261117-8J8NG — THE RULE SWEEP: every rule a seal does not hold typed and elaborated,
/// before the operation bodies whose typing runs it ([`type_check_sorts_collect`] says why).
/// Each pass's refusals join `errors`, `sources` parallel to them on entry and on exit.
fn elaborate_rules(
    kb: &mut KnowledgeBase,
    oracle: bool,
    errors: &mut Vec<TypeError>,
    sources: &mut Vec<Option<crate::span::SourceId>>,
) {
    // WI-282 + WI-603: type every rule body in one pass — collect each rule's var
    // types once, report a (sort-scoped) contradiction, dispatch its `Expr::DotApply`
    // to method/field form, and stamp the collected type onto every `Var` leaf.
    // Runs over ALL rules (free namespace-level rules too, which the sort passes miss).
    // WI-1026: takes `sources` too — this pass raises the WI-1012 supplier-tie
    // refusal, whose value over eval's face is precisely that it is LOCATED.
    // Padded HERE: the untagged signature checks before this call push errors, and the
    // `check_entity_facts` / `check_operation_bodies` contract is that `sources` is
    // parallel on ENTRY. Repairing it inside the callee gave this one pass a second
    // convention.
    sources.resize(errors.len(), None);
    // A goal of a spec's rule that writes no type, at the type it is at: the typing below holds
    // its values to it.
    write_member_goal_types(kb);
    unproved_values::write_declared_column_types(kb);
    type_rule_bodies(kb, RuleBodies::NotSealed, errors, sources);
    if oracle {
        oracle_type_sealed_rules(kb);
    }

    // WI-702 (proposal 054 §"Consumers"): reject a `@[simp]` rewrite whose
    // sides mention an effectful operation — firing it would duplicate/reorder/drop
    // the call. Load-time (all OperationInfo facts loaded), like the WI-701 sibling,
    // and AFTER `type_rule_bodies` so a body/guard method call (`?x.effectful_op()`)
    // is already dispatched to `Apply` form — otherwise the un-dispatched `DotApply`
    // would slip the functor walk.
    errors.extend(check_simp_effectful_ops(kb));

    for (error, source) in unproved_values::refuse_undeclared_column_types(kb) {
        errors.push(error);
        sources.push(source);
    }

    take_fills_of_head_type_variables(kb);

    // Proposal 077.1 §5: a `SortDomain` goal that leaves a type argument out, at the type its
    // clause gives its value — before every pass below that reads such a goal's bracket.
    let left_out = fill_left_out_arguments(kb);

    // Proposal 077 S2b: a conditional `SortDomain` block's member goals, read through the
    // dictionary its `fill` is handed — after the typer has read them as written, before the
    // routing refuses a spec's rule goal no clause answers (`block_members`).
    lower_block_condition_goals(kb);
    // Proposal 077 S3b: the waiting clause of a written domain's `check` derived from a
    // conditional `fill`, which hands the cases the dictionary the lowering above read them
    // through (`fill_derive::emit_written_check_waits`).
    crate::kb::fill_derive::emit_written_check_waits(kb);
    // Proposal 077 S3.1: a spec's rule member at a concrete bracket (`SortDomainFill[T =
    // Colour].fill(?x)`), read through the dictionary built here — after the blocks' own goals,
    // before the routing's bracket check, which refused it before (`block_members`).
    let concrete = lower_concrete_member_goals(kb);

    // A rule's declared requirements — the head introducer's guards — compiled into reads
    // of their dictionaries, each covered call woven through its own.
    // Each refusal located at its call (proposal 077 S2c gave the pass a refusal of its own).
    let installed = install_rule_provider_dictionaries(kb);
    // A goal of a spec's rule at a parameter of the clause's own sort, through the requirement
    // that the sort states: after the ones the clause writes, before the refusal below.
    let own_parameter = lower_parameter_member_goals(kb);
    // Proposal 077 S2c: a rule member goal no requirement covers reaches nothing — refused, now
    // that the guards' pass above has woven the covered ones (`block_members`).
    let uncovered = refuse_uncovered_member_goals(kb);
    // Proposal 077.1 — a `check` whose list nothing reads only tests: the last of the passes that
    // lower a `check` ran above (`block_members`).
    drop_unread_lists(kb);
    sources.resize(errors.len(), None);
    for (err, src) in left_out.into_iter().chain(concrete).chain(installed).chain(own_parameter).chain(uncovered) {
        errors.push(err);
        sources.push(src);
    }
    // WI-642: this flags a rule-body spec-op call whose requirement is neither declared nor
    // satisfiable by a provision — statically missing, so the call would fail at
    // resolution for a reason no message names. Runs after the guards' reads are installed
    // so a declared requirement is visible, and after `type_rule_bodies` so the
    // per-arg `inferred_type` the carrier decision reads is stamped; and BEFORE the
    // inference below, which weaves a call it reads unwoven: a call left to its clause with
    // a carrier no provision binds among its known ones is refused, not woven past.
    let (requirement_errors, refused_calls) = check_rule_body_requirements(kb);
    sources.resize(errors.len(), None);
    for (err, src) in requirement_errors {
        errors.push(err);
        sources.push(src);
    }
    // WI-20260925-P7VP4: every rule-body call whose requirement is not known at load gets
    // the condition its author could have written — a read before the goal holding it, the
    // call woven through it. AFTER the requirement sweep, which grounds each WRITTEN
    // `require` on a body call and only finds that call unwoven (a transitive or inherited
    // witness woven first made a loading clause fail "no such call"); BEFORE the bodies,
    // whose citations route the inferred reads as the written ones.
    // A call the requirement sweep above refused is not refused again for what it lacks.
    let undeclared = infer_rule_body_requirements(kb, &refused_calls);
    // WI-20261102-ATVC1: every rule-body goal whose callee takes dictionaries is given the ones
    // its clause routes to it — a requirement the clause declares, a dictionary built here.
    // AFTER the inference, whose reads are what a callee takes; BEFORE the bodies, whose
    // citations read a cited clause's goals that pass nothing.
    let goals_refused = route_rule_goal_requirements(kb);

    // WI-20260917-NR6FJ: the OPERATION-CALL twin of the above — a rule-body call to an
    // operation whose declared `requires` names a concrete carrier that provides no such
    // spec. Before this the program loaded and then either ABORTED in the eval bridge
    // (a body-less spec op) or silently folded the spec's default (a defaulted one).
    errors.extend(check_rule_body_operation_requires(kb));

    // WI-583 / WI-20260822-J38JE item 4: the STATIC face of the resolver's goal
    // routing — refuse a rule-body goal that has no goal reading. A Bool-returning op
    // used bare in a goal (`:- valid(?x)`) is gated to `eq(valid(?x), true)` at resolve
    // time (`bare_bodied_bool_relation`) and a boolean CONSTANT is a search answered in
    // `step_init`; a NON-Bool op and a non-boolean constant have no reading and would
    // otherwise fall through to a silent failed lookup — flag both loudly here. Same
    // rule-body-walk phase as `check_rule_body_requirements`, after
    // `build_op_signatures` so every op's return type is available.
    //
    // WI-745's localization: every error this pass raises is anchored on a body
    // occurrence, whose `SourceSpan` names its file. The passes above push untagged errors,
    // so the pad has to happen HERE, before these are pushed, or `sources` would fall out
    // of step with `errors`. Without it both this pass's errors render a bare byte offset,
    // which names nothing — measured on `:- 42`, which reported `at 98..100`.
    sources.resize(errors.len(), None);
    for (err, src) in check_rule_body_goal_readings(kb)
        .into_iter()
        .chain(undeclared)
        .chain(goals_refused)
    {
        errors.push(err);
        sources.push(src);
    }

    // Proposal 077 S3b (kernel-language §8.7): what each read of a provider's rule member is
    // handed at a call through the spec, and a typed column such a call cannot fill, refused —
    // AFTER the routing above, the last pass that adds a read to a clause (`block_members`).
    let member_reads = route_member_reads(kb);
    sources.resize(errors.len(), None);
    for (err, src) in member_reads {
        errors.push(err);
        sources.push(src);
    }
    let judged = std::mem::take(errors).into_iter().zip(std::mem::take(sources)).collect();
    (*errors, *sources) = leave_unproved_to_refused_goals(kb, judged).into_iter().unzip();
}

/// A constant with a written value, and that value as the KB holds it.
#[derive(Clone, Debug)]
pub(super) struct ConstantValue {
    pub(super) symbol: Symbol,
    pub(super) value: Rc<NodeOccurrence>,
    /// Where the value was written ([`NodeOccurrence::written_site`]), read once.
    pub(super) site: crate::span::SourceSpan,
}

impl ConstantValue {
    pub(super) fn of(symbol: Symbol, value: Rc<NodeOccurrence>) -> Self {
        let site = value.written_site();
        ConstantValue { symbol, value, site }
    }
}

/// The key two bodies are typed in order of: the file and the place each was written
/// at, and the symbol's index between two a pass built at one place, so the order is
/// the same each run.
fn written_order(site: crate::span::SourceSpan, symbol: Symbol) -> (usize, u32, u32) {
    (site.source.index(), site.span.start, symbol.index())
}

/// Every constant with a written value, split by whether a sealed load typed it:
/// `(the ones this run types, the sealed ones)`. Host-supplied constants have no value
/// here and are in neither.
///
/// By where the value was WRITTEN ([`NodeOccurrence::written_site`]), and in that order,
/// so the refusals of one load read the same each run. Not by the stored root's own
/// span: an equation that rewrote the value at the top left its right-hand side there,
/// which names the rule's file.
pub(super) fn constant_values_by_seal(
    kb: &KnowledgeBase,
) -> (Vec<ConstantValue>, Vec<ConstantValue>) {
    let mut constants: Vec<ConstantValue> = kb
        .const_bodies_iter()
        .map(|(symbol, value)| ConstantValue::of(symbol, Rc::clone(value)))
        .collect();
    constants.sort_by_key(|c| written_order(c.site, c.symbol));
    constants
        .into_iter()
        .partition(|c| !kb.sealed.holds_typed_source(c.site))
}

/// A CONSTANT'S VALUE IS TYPED AS AN OPERATION BODY IS, and the typed value is what the
/// KB keeps (kernel-language.md §5.3, §5.9): a `@[simp]` equation fires on the calls it
/// matches, a dot call becomes the call it dispatches to, and the evaluator, the purity
/// gate and a code generator read that text. With `rule dbl(?n) <=> ?n + ?n @[simp]`
/// over a body-less `dbl`, `const c: Int64 = dbl(4)` is `4 + 4`. It was typed with no
/// equation applied and the typed text dropped, so the call loaded clean and died
/// `OperationBodyMissing` where the constant was first read.
///
/// A folded value has no construction site to refuse, so the construction rule is held
/// here, on the text (§5.2): `const bad: Hold[E = Other] = hold(other())` is refused as
/// the operation body that builds it is.
///
/// AND THE VALUE IS OF THE DECLARED TYPE: `: Type` is the name's contract (§5.9). The
/// hint alone directs the forms that read one — a branch, a list element — and a value
/// that reads none was never compared, so `const LIMIT: Int64 = "s"` and `const B:
/// String = A` over `const A: Int64` loaded, and failed where they were used
/// (MEASURED). Compared as a `let` annotation is with its value, after the two unify: a
/// slot the declared type leaves out is the declaration's to pick.
///
/// No runtime requirement frame belongs to a constant: it has no parameters, so every
/// carrier in its value is one the text names, and a spec operation there is dispatched
/// where it is typed.
pub(super) fn check_constant_bodies(
    kb: &mut KnowledgeBase,
    constants: &[ConstantValue],
    errors: &mut Vec<TypeError>,
    sources: &mut Vec<Option<crate::span::SourceId>>,
) {
    // Read once: typing a value rewrites it and asserts no equation.
    let (simp_enabled, simp_rids) = simp_gate(kb);
    let call_watch = CallWatch::of(kb);
    sources.resize(errors.len(), None);
    for ConstantValue { symbol, value, site } in constants {
        let (symbol, site) = (*symbol, *site);
        // WI-20261117-8J8NG: one the run typed on demand before its turn is passed over.
        if !begin_typing_body(kb, symbol) {
            continue;
        }
        let expected = kb
            .const_type(symbol)
            .expect("a constant with a value has a declared type")
            .clone();
        let mut env = TypingEnv::empty();
        env.enclosing_const = Some(symbol);
        match type_check_node_gated(
            kb,
            &env,
            value,
            Some(expected.clone()),
            simp_enabled,
            &simp_rids,
        ) {
            Err(error) => {
                for error in error.flatten() {
                    errors.push(error);
                    sources.push(Some(site.source));
                }
            }
            Ok(result) => {
                // Only when the typer built another tree: an equation fired, or a dot
                // call was dispatched.
                if !Rc::ptr_eq(&result.node, value) {
                    // Whose const this is — a sealed load's or not — is read off the
                    // source its value was written in, and the typed tree must still say
                    // so. The span may move within it: an equation that answers with one
                    // of the call's own arguments leaves that argument as the value.
                    debug_assert_eq!(
                        result.node.written_site().source,
                        site.source,
                        "the typed value of const '{}' no longer chains to the source it \
                         was written in: a pass built its root with no `Synthesized` link",
                        kb.qualified_name_of(symbol),
                    );
                    kb.set_const_body_node(symbol, Rc::clone(&result.node));
                }
                // WI-20261117-8J8NG: the stored value is the typed one, and may be read.
                typed_body(kb, symbol);
                // A call eval cannot run as the typer left it, on the stored value as on an
                // operation's stored body ([`simp_calls_left`]).
                if !call_watch.is_empty() {
                    for refusal in simp_calls_left(kb, &result.node, &call_watch) {
                        errors.push(refusal);
                        sources.push(Some(site.source));
                    }
                }
                // WI-20261020-VQPRP — a const binds nothing, so every variable its value
                // reads as one is unbound ([`unbound_value_variable`]).
                if let Some((var, span)) = unbound_value_variable(kb, &result.node, &[], &[]) {
                    errors.push(TypeError::UnboundVariableRead {
                        span: Some(span),
                        var,
                        owner: symbol,
                        param: None,
                    });
                    sources.push(Some(site.source));
                }
                // The slots the declaration leaves open are the value's to fill, so the
                // two unify before they are compared, as an operation's result and its
                // body do: `const d: Car[V = ?] = car(v: 3)` is a `Car[V = Int64]`.
                let mut probe = Substitution::new();
                let mut subst = if unify_types(kb, &mut probe, &result.ty, &expected) {
                    probe
                } else {
                    Substitution::new()
                };
                let value_ty = walk_type_deep_value(kb, &subst, &result.ty);
                let declared = walk_type_deep_value(kb, &subst, &expected);
                if !types_compatible(kb, &mut subst, &value_ty, &declared)
                    // As at an operation's result (proposal 077.1 §5).
                    || function_takes_less(kb, &mut Substitution::new(), &value_ty, &expected)
                {
                    errors.push(conformance_error(
                        kb,
                        expected,
                        value_ty,
                        Some(site.span),
                        TypeErrorContext::ConstValue { name: symbol },
                        Some(&result.node),
                    ));
                    sources.push(Some(site.source));
                    continue;
                }
                // Proposal 073 §2 — a value of a known sort used at an abstract type in the
                // value is the instance it is there, as in an operation body.
                for error in stamp_instance_conversions(
                    kb,
                    &env,
                    TypeErrorContext::ConstValue { name: symbol },
                    &result.node,
                    &expected,
                ) {
                    errors.push(error);
                    sources.push(Some(site.source));
                }
            }
        }
    }
}

/// WI-398: reject a CYCLIC cross-parameter type projection (`f(a: b.T, b: a.T)`, or the
/// length-1 self-projection `f(a: a.T)`) loudly at LOAD, for EVERY operation. Unlike
/// `check_operation_bodies` (keyed off `SortInfo` / `op_bodies`, so it skips body-less
/// FREE specs), this walks ALL `OperationInfo` facts, so no operation's signature escapes
/// the check. A cyclic signature has no synthesis order — it is ill-formed by the
/// projection's definitional content (design path-dependent-types.md §6, WI-398).
fn check_operation_signatures(kb: &KnowledgeBase) -> Vec<TypeError> {
    let mut errors: Vec<TypeError> = Vec::new();
    // One operation symbol may carry more than one `OperationInfo` fact (e.g. a spec and
    // its impl); report each cyclic signature once.
    let mut reported: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
    for (op_sym, params) in crate::kb::op_info::all_operation_params(kb) {
        if !reported.insert(op_sym) {
            continue; // already reported this op (multiple OperationInfo facts)
        }
        if let Some(cycle_syms) = param_projection_cycle(kb, &params) {
            let mut names: Vec<String> = cycle_syms
                .iter()
                .map(|s| kb.local_name_of(*s).to_owned())
                .collect();
            // Close the cycle visually (`a -> b -> a`) so the diagnostic reads as one.
            if let Some(first) = names.first().cloned() {
                names.push(first);
            }
            let span = kb.functor_span(op_sym).map(|s| s.span);
            errors.push(projection_type_error(
                &TypeErrorContext::OperationReturn {
                    op_name: op_sym,
                    surface: None,
                },
                span,
                &format!(
                    "cyclic cross-parameter type projection among parameters: {} — a \
                 parameter's type may project another parameter, not form a cycle",
                    names.join(" -> "),
                ),
            ));
        }
    }
    errors
}

/// WI-20261001-80ZV8 (user, 2026-10-04) — A SORT'S PARAMETER NEEDS A CARRIER WHERE THE
/// OPERATION TAKES THE SORT.
///
/// ```anthill
/// sort Cell
///   sort V = ?
///   operation get(c: Cell) -> V          -- refused: `V` has no carrier
///   operation get(c: Self) -> V          -- `c` is the carrier
///   operation get(c: Cell) -> c.V        -- no `V` used: `c`'s own, by projection
/// end
/// ```
///
/// A bare `Cell` inside `Cell` is `Cell[V = ?]`, ANY cell (proposal 070 §1.3), and `V` in
/// the signature is the operation's type parameter, fixed at each call by a bracket, the
/// arguments or the expected type (§1.1). The first `get` therefore takes any cell and
/// returns whatever `V` its caller expects — `asString(c: Cell[V = Int64]) -> String =
/// Cell.get(c)` loaded (MEASURED) — while every reader takes `c` for the cell whose `V` that
/// is. So the pairing is refused at the definition, and the author says which was meant:
/// `Self` for the carrier, or a projection off the parameter.
///
/// THE THREE CONDITIONS, all of them, per parameter `V` of the declaring sort:
///
/// * the signature USES `V` — in a parameter, the return or an effect;
/// * some PARAMETER is, or holds, the sort at an OPEN `V`: the slot left out, or written
///   `?`. A slot left out is left out whether or not its parameter's default then fills it
///   (proposal 069 §2: `c: Cell` under `sort Cell[V = Int64]` is not this cell). A slot
///   written with a NAME of its own (`[X](c: Cell[V = X])`) is another instance said aloud,
///   and is not this;
/// * no parameter is, or holds, the sort at `V` itself — which is what `Self` is.
///
/// WHAT IT LEAVES ALONE, each by a condition failing rather than by a list: an operation
/// that takes no value of its sort (`new(x: V) -> Self`, `empty() -> Self`, a spec's `eq(a:
/// T, b: T)` or `zero() -> T` — `V` is then only the type parameter it always was); one
/// that has its carrier (`both(s: Self, o: Cell) -> V`); and one that does not use `V`
/// (`same(a: Cell, b: Cell) -> Bool` — any two cells, which is what it says).
///
/// AN ALIAS IS READ AS THE TYPE IT STANDS FOR ([`alias_expansion`]): `p: MyCell` under `sort
/// MyCell = Cell` is any cell, `p: IntPair` under `sort IntPair = Pair[L = Int64]` a pair that
/// leaves `R` open, `p: AnyPair` under `sort AnyPair = Pair[L = ?, R = ?]` a pair at two
/// written `?`, and `p: Pairs` under `sort Pairs = List[T = Pair]` a list that HOLDS any
/// pair. Until proposal 070's stage (e) the loader wrote a `?` into every slot a reference
/// to the enclosing sort left out, following an alias OF the sort to do it, so the sort's own
/// name is what stood here for the first two; with that fill deleted `get(p: MyPair) -> L`
/// LOADED (MEASURED), the alias being a sort of another name. The last two loaded before it
/// and after, and are refused with the rest now. A slot the alias's definition LEFT OUT is
/// left out here as in a type written out: the alias's recorded type keeps the default's mark
/// ([`KnowledgeBase::alias_types`]), so `p: MyCell` under `sort Cell[V = Int64]` is not this
/// cell either.
///
/// ONE REFUSAL PER OPERATION, at the first parameter of the sort that leaves the slot open.
fn check_sort_parameter_carriers(kb: &KnowledgeBase) -> Vec<TypeError> {
    /// One application of the sort in a parameter's type: whether it is nested, the alias it
    /// is written through, and the bindings it writes.
    type Application = (bool, Option<Symbol>, Vec<(Symbol, Value)>);
    /// Every application of `sort` in `ty`, as the bindings it writes (none for the bare
    /// name), whether it is NESTED in the type rather than the whole of it, and the alias it
    /// is written through, if any (`MyBox` of `b: MyBox`), for the message. `expanding` is
    /// the aliases being read through, so one that names itself in its own definition —
    /// which has no finite expansion — is read once.
    fn applications_of(
        kb: &KnowledgeBase,
        ty: &Value,
        sort: Symbol,
        nested: bool,
        expanding: &mut Vec<Symbol>,
        out: &mut Vec<Application>,
    ) {
        let through = match ty {
            Value::Node(occ) => crate::kb::node_occurrence::written_alias(kb, occ),
            _ => None,
        };
        match extract_type(kb, ty) {
            TypeExtractor::SortRef(s) if kb.canonical_sort_sym(s) == sort => {
                out.push((nested, through, Vec::new()));
            }
            TypeExtractor::SortRef(s) if !expanding.contains(&s) => {
                expanding.push(s);
                match alias_expansion(kb, s) {
                    Some(AliasExpansion::Sort { base, bindings }) => {
                        let bindings: Vec<(Symbol, Value)> =
                            bindings.iter().map(|&(p, v)| (p, Value::term(v))).collect();
                        for (_, v) in &bindings {
                            applications_of(kb, v, sort, true, expanding, out);
                        }
                        if kb.canonical_sort_sym(base) == sort {
                            out.push((nested, Some(s), bindings));
                        }
                    }
                    Some(AliasExpansion::NotASort(shape)) => {
                        applications_of(kb, &Value::term(shape), sort, nested, expanding, out);
                    }
                    // No alias; or one with no reading to follow (a cycle, a name that is
                    // also declared), which its own declaration is refused for.
                    _ => {}
                }
                expanding.pop();
            }
            TypeExtractor::Parameterized { base, bindings } => {
                for (_, v) in &bindings {
                    applications_of(kb, v, sort, true, expanding, out);
                }
                if kb.canonical_sort_sym(base) == sort {
                    out.push((nested, through, bindings));
                }
            }
            TypeExtractor::NamedTuple(fields) => {
                for (_, v) in &fields {
                    applications_of(kb, v, sort, true, expanding, out);
                }
            }
            TypeExtractor::Arrow { param, result, .. } => {
                applications_of(kb, &param, sort, true, expanding, out);
                applications_of(kb, &result, sort, true, expanding, out);
            }
            _ => {}
        }
    }
    let mut errors: Vec<TypeError> = Vec::new();
    let mut seen_ops: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
    for (op_sym, params) in crate::kb::op_info::all_operation_params(kb) {
        if !seen_ops.insert(op_sym) {
            continue;
        }
        let Some(sort) = impl_parent_sort_of_op(kb, op_sym).map(|s| kb.canonical_sort_sym(s))
        else {
            continue;
        };
        // The sort's parameters, each with its variable — read off the declaration itself and
        // not through [`sort_type_params_as_pairs`], which ASSERTS that a variable was
        // published for every one. This pass visits every operation of every sort, a sort
        // the loader has already refused among them (a dotted `sort Inner.T = ?` binder
        // registers a parameter that has no variable — `wi1000
        // a_dotted_declaration_name_is_not_the_entrys_content`, which the first cut of this
        // check turned from a refusal into a panic), and it has nothing to say about a
        // parameter with none.
        let sort_params: SmallVec<[(Symbol, TermId); 2]> = kb
            .type_param_syms_of(sort)
            .iter()
            .filter_map(|&param| Some((param, kb.canonical_type_param_var(param)?)))
            .collect();
        if sort_params.is_empty() {
            continue;
        }
        // The operation's parameters that are, or hold, its own sort — nearly every
        // operation stops at this list being empty.
        let mut refs: Vec<(Symbol, Application)> = Vec::new();
        for (name, ty) in &params {
            let mut found = Vec::new();
            applications_of(kb, ty, sort, false, &mut Vec::new(), &mut found);
            refs.extend(found.into_iter().map(|application| (*name, application)));
        }
        if refs.is_empty() {
            continue;
        }
        let Some(info) = lookup_operation_info_full(kb, op_sym) else {
            continue;
        };
        // A signature stores a sort's parameter as a REFERENCE to it (`c: C` is `Ref(S.C)`,
        // [`declared_type_param_vid`]), so the uses are read through that reader as well as
        // off the variables a type holds.
        let mut used: Vec<VarId> = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for ty in info
            .params
            .iter()
            .map(|(_, ty)| ty)
            .chain(std::iter::once(&info.return_type))
            .chain(info.effects.iter())
        {
            crate::kb::node_occurrence::collect_value_type(kb, ty, &mut used, &mut seen);
            referenced_param_vars(kb, ty, &mut used);
        }
        for (sort_param, canonical) in sort_params.iter() {
            let Term::Var(Var::Global(vid)) = kb.get_term(*canonical) else {
                continue;
            };
            if !used.iter().any(|u| u.raw() == vid.raw()) {
                continue;
            }
            let slot = |bindings: &[(Symbol, Value)]| {
                bindings
                    .iter()
                    .find(|(k, _)| same_label(kb, *k, *sort_param))
                    .map(|(_, v)| v.clone())
            };
            let carried = refs.iter().any(|(_, (_, _, bindings))| {
                slot(bindings).is_some_and(|v| {
                    declared_type_param_vid(kb, &v).map(|h| h.raw()) == Some(vid.raw())
                })
            });
            if carried {
                continue;
            }
            // A slot holding its parameter's default was LEFT OUT, and is read as such
            // (proposal 069 §2): `p: Box` under `sort Box[T = Int64]` is not this box.
            let open = refs.iter().find(|(_, (_, _, bindings))| match slot(bindings) {
                None => true,
                Some(v) => {
                    crate::kb::node_occurrence::is_default_fill(&v)
                        || value_is_anonymous_wildcard(kb, &v)
                        // … or left out below the top, a type parameter of the operation that
                        // the signature does not name (`load::open_operation_parameters`).
                        || matches!(v.head(kb), ViewHead::Var(Var::Global(g))
                            if matches!(kb.minted_param(g.name()), Some(crate::kb::MintedParam::UnwrittenSlot { .. })))
                }
            });
            if let Some((param, (nested, through, bindings))) = open {
                let defaulted = slot(bindings)
                    .is_some_and(|v| crate::kb::node_occurrence::is_default_fill(&v));
                errors.push(TypeError::SortParamWithoutCarrier {
                    span: kb.functor_span(op_sym).map(|s| s.span),
                    op: op_sym,
                    sort,
                    sort_param: *sort_param,
                    param: *param,
                    nested: *nested,
                    through: *through,
                    defaulted,
                });
                break;
            }
        }
    }
    errors
}

/// The `label` child of a `guarded(label, guard)` effect atom, else `None`. WI-067
/// (proposal 048): a guarded effect element `E :- g` is CONSERVATIVELY PRESENT — the
/// same over-approximation [`decompose_effect_row_raw`] makes (guarded contributes its
/// label exactly like `present` until discharge lands) — so the co-occurrence gate
/// peeks past the guard to the underlying sort rather than silently missing it.
///
/// Matched by QUALIFIED functor (WI-818 review), like
/// [`explode_incurred_effect_row`]'s row-algebra recognition and unlike the
/// short-name decompose walk: this helper also feeds the op-effects
/// conformance ADMISSION (a declared guarded atom admits a body incurring its
/// raw label), where a user sort that merely SHARES the short name `guarded`
/// must not be read as the kernel algebra atom — that would admit an effect
/// the row never declared.
pub(super) fn guarded_effect_label(kb: &KnowledgeBase, v: &Value) -> Option<Value> {
    match kb.effect_ctor_of(v)? {
        EffectCtor::Guarded => named_child_value(kb, v, kb.lookup_symbol("label")?),
        EffectCtor::Present
        | EffectCtor::Absent
        | EffectCtor::Open
        | EffectCtor::Merge
        | EffectCtor::EmptyRow => None,
    }
}

/// Does an effect label name the effect sort `sort` (canonically)? `Branch` and
/// `External` are nullary effect sorts, so a PRESENT label is a bare `sort_ref`; the
/// `Parameterized` arm is defensive so a future indexed spelling of either sort is
/// still recognized rather than silently missed. A guarded label is peeked past to its
/// underlying sort (conservatively present — see [`guarded_effect_label`]); an
/// `absent(...)` (`-External`) is deliberately NOT unwrapped — an absent label is not
/// performed, so it must not trip the gate. A row var / arrow / other head is not a
/// named effect sort. Carrier-agnostic — reads the head through [`TermView`].
///
/// WI-722: `pub(in crate::kb)` so the load-time macro purity gate (`load.rs`) can test a
/// macro's declared effect labels against `Error`.
pub(in crate::kb) fn effect_label_names_sort(
    kb: &KnowledgeBase,
    label: &Value,
    sort: Symbol,
) -> bool {
    let guarded = guarded_effect_label(kb, label);
    let label = guarded.as_ref().unwrap_or(label);
    match type_head(kb, label) {
        TypeHead::SortRef(s) | TypeHead::Parameterized { base: s } => {
            same_sort_canonical(kb, s, sort)
        }
        _ => false,
    }
}

/// WI-20260830-APWM3 — one operation's declared effect row AS THE PER-LABEL GATES MUST
/// READ IT: every projection eliminated against the operation's own parameter types, then
/// every resulting ROW flattened to its member labels.
///
/// A per-label gate over `all_operation_effects` asks a question about LABELS ("is this
/// one `External`?", "is this `Modify`'s target a place?"), and the list it walks holds
/// ELEMENTS. The two coincide only while every element is written as a bare label. They
/// come apart at a projection: `effects {llm.E, Error}` is two elements and, once `llm`'s
/// type is concrete, three labels — and the element carrying the third answers every
/// per-label question with "no". Both steps are needed and neither suffices:
/// ELIMINATION turns `llm.E` into the row `{External}`, FLATTENING turns that row into
/// the label `External`.
///
/// ORDER OF THE OUTPUT IS THE DECLARED ORDER, elements expanded in place. No caller
/// depends on it, but a diagnostic built from this list should read like the row.
///
/// WHAT IT COSTS: a row of bare labels — the overwhelming majority — pays two whole-list
/// scans and allocates nothing. A row carrying a PROJECTION or any row-shaped element
/// pays a `decompose_effect_row` per such element, and "row-shaped" INCLUDES a single
/// `guarded` atom, so the WI-818 partial primitives (`Stream.head`, `Stream.tail`,
/// `List.head`) take the flattening path on every load even though none of them projects
/// anything. That is a handful of operations per KB against a pass that already walks
/// every `OperationInfo` fact, so it is stated rather than optimized — but stated,
/// because an earlier draft of this doc claimed "no allocation" for exactly that
/// population and would have misled the next person sizing this pass (/code-review).
///
/// AN ELIMINATION FAILURE KEEPS THE RAW ELEMENT, deliberately: see
/// [`check_branch_external_exclusion`]'s doc for why this reader does not also own that
/// diagnostic.
///
/// TWO SIBLINGS STILL READ THE RAW ROW: [`check_modify_targets`] and
/// [`check_effect_registration`] ask the same per-label question of the same facts, so a
/// `Modify[T]` or an unregistered kind reached only through a projection is invisible to
/// each. They are left alone because this ticket's change does not worsen them, and
/// because the registration one has a SPEC EXEMPTION to renegotiate first
/// (`docs/kernel-language.md` §5.5 lists "a receiver projection (`s.E`)" among the
/// positions that name no kind). WI-20260831-RSRP5 decides both.
///
/// THE THIRD SIBLING IS FIXED HERE, and the difference is the whole rule for when a
/// deferral is legitimate: [`check_declared_row_contradiction`] was made WRONG by this
/// ticket, not merely left blind by it. Flattening the declared side removed an
/// accidental refusal — `{llm.E, -External}` had been caught downstream as a violated
/// denial, and once the coverage match succeeded nothing caught it at all. A change that
/// breaks a gate owns that gate; it takes [`eliminate_declared_row_projections`], the
/// half of this function it needs. Found by /code-review, measured loading, and
/// `a_denial_is_not_evaded_by_projecting_the_label_it_denies` is the program.
fn declared_row_labels_read_through(
    kb: &mut KnowledgeBase,
    op_sym: Symbol,
    params: &[(Symbol, Value)],
    effects: &[Value],
) -> Vec<Value> {
    let eliminated = eliminate_declared_row_projections(kb, op_sym, params, effects);
    if !eliminated.iter().any(|e| effect_value_is_row_shaped(kb, e)) {
        return eliminated;
    }
    let mut out: Vec<Value> = Vec::new();
    for e in eliminated {
        match explode_declared_effect_row(kb, &e) {
            // The ABSENT half is dropped: a per-label gate asks about labels the row
            // PRESENTS, and `-X` is the row promising X is not performed. Reading it as a
            // present label would make `effects {Branch, -External}` — a row that
            // explicitly forbids the co-occurrence — read as the co-occurrence itself.
            // A gate that must see BOTH halves does its own decomposition off the
            // eliminated elements ([`check_declared_row_contradiction`]).
            Some((admitting, _absent)) => out.extend(admitting),
            None => out.push(e),
        }
    }
    out
}

/// WI-20260830-APWM3 — THE FIRST HALF OF [`declared_row_labels_read_through`], on its own
/// because the two gates that need it need DIFFERENT second halves. Discharge each
/// declared element's receiver projections against the operation's own parameter types,
/// leaving the elements otherwise as declared.
///
/// [`check_branch_external_exclusion`] wants the result FLATTENED TO PRESENT LABELS —
/// its question is "which labels does this row perform". [`check_declared_row_contradiction`]
/// wants the elements themselves, because it decomposes present AND absent across the
/// whole list with its own measured classification, and an absence is half of the
/// question it asks. Sharing only the elimination is what lets each keep its own reading.
///
/// AN ELIMINATION FAILURE KEEPS THE RAW ELEMENT, deliberately — see
/// [`check_branch_external_exclusion`]'s doc for why neither of these readers also owns
/// that diagnostic.
///
/// COST: one [`value_contains_projection`] walk per element, and nothing else, for the
/// overwhelming majority of rows — a projection in an effect row is rare. The walk is
/// what the whole-list pre-check tests, so a row with none allocates nothing.
pub(super) fn eliminate_declared_row_projections(
    kb: &mut KnowledgeBase,
    op_sym: Symbol,
    params: &[(Symbol, Value)],
    effects: &[Value],
) -> Vec<Value> {
    if !effects.iter().any(|e| value_contains_projection(kb, e)) {
        return effects.to_vec();
    }
    let param_map: HashMap<Symbol, Value> = params.iter().cloned().collect();
    let ctx = TypeErrorContext::OperationEffects { op_name: op_sym };
    let span = kb.functor_span(op_sym).map(|s| s.span);
    effects
        .iter()
        .map(|e| {
            if !value_contains_projection(kb, e) {
                return e.clone();
            }
            eliminate_type_projections(kb, e, &param_map, Receivers::Own(None), None, &ctx, span)
                .unwrap_or_else(|_| e.clone())
        })
        .collect()
}

/// Is this effect element a ROW (rather than one label)? The `effects_rows` wrapper OR a bare
/// `EffectExpression` node ([`value_is_bare_effect_expr`], matched by QUALIFIED functor so a
/// user sort that merely shares the short name `merge` is not misclassified); a bound row
/// var walks to the bare form. `false` for an ordinary label (`Modify[c]`, `Error`, a bare
/// row var), compared atom-to-atom.
///
/// ONE CLASSIFICATION for the declared side and the incurred side
/// ([`explode_declared_effect_row`], WI-20260830-APWM3): the two are compared against each
/// other, so a shape one calls a row and the other a label is the mismatch this exists to
/// avoid. A row so classified is decomposed as it stands, on whatever carrier it rides.
pub(super) fn effect_value_is_row_shaped(kb: &KnowledgeBase, effect: &Value) -> bool {
    matches!(type_dispatch_name_view(kb, effect), Some("effects_rows"))
        || value_is_bare_effect_expr(kb, effect)
}

/// WI-701 / proposal 054 §"`Branch` and `External`": a `Branch` region may not
/// perform `External`, so the typer REJECTS a declared effect row that carries both.
///
/// WHY (054): 027/037/047 §8 give a tracked resource exactly two lawful
/// branch-interaction contracts — ranked ABOVE `Branch` it is snapshotted on entry
/// and rolled back on backtrack (`register_undo`); ranked BELOW it survives across
/// branches — and both rest on one premise: the runtime mediates every change to the
/// resource. `External` names precisely the state for which that premise fails IN
/// PRINCIPLE — there is no `register_undo` for the world (above `Branch` is
/// impossible: a branch that `fail()`s after `create_issue` cannot un-mint the id),
/// and a solver multi-shot-resumes the continuation once per solution (below `Branch`
/// is unsound: an `External` call reached after a `reflect` runs once per branch) — so
/// NEITHER contract is available and the hazard is permanent.
///
/// This is the BLUNT co-occurrence reject the ticket scopes: any operation whose
/// declared effect row PRESENTS both labels is rejected at load. It is sound to add
/// now and purely additive — the `Branch`/suspend-resume runtime is still a
/// placeholder, so no runnable code declares both today (the gate forbids nothing we
/// can currently run). It is deliberately NOT compositional: WI-329's row-discharge
/// typing (047 §9 step 5) is what later makes it exact — a solver's reify discharges
/// `Branch` from the row, so `External` becomes legal again at precisely the point
/// where the search has committed to its solutions (the sound sandwich: read the
/// world before the search, search over tracked state only, write after the commit).
///
/// Walks every `OperationInfo` fact (via [`all_operation_params_and_effects`], NOT the
/// first-fact-only cache) so a spec AND its impl are each checked; a diagnostic is
/// emitted once per offending op symbol. Inert on a KB without the `External` prelude
/// (WI-699) — nothing can carry the label, so there is nothing to exclude.
///
/// READS EACH ROW THROUGH ITS PROJECTIONS (WI-20260830-APWM3), which is what makes the
/// gate hold at a concrete carrier rather than only on a literal row. `effects {Branch,
/// llm.E, Error}` with `llm: LiveLlm` and `LiveLlm provides Llm[E = {External}]` PRESENTS
/// both labels, and the un-eliminated `llm.E` names neither — so this gate saw only
/// `Branch` and admitted it. It did not matter while the sibling coverage check refused
/// that row for its own (wrong) reason; closing that gap is precisely what turned this
/// blindness into a live evasion, which is why the two moved in one commit. The evasion
/// is not theoretical: it is a `Branch` region performing `External`, the one thing 054
/// says can never be made sound.
///
/// THE ELIMINATION IS A READ, NOT A VERDICT. An un-dischargeable projection (`effects
/// s.Nonexistent`) keeps its raw atom here and is judged as one — this gate does not
/// report it. The well-formedness verdict for a broken signature projection belongs to
/// the body pass (`effect_proj_failed`), and raising it a second time here would make one
/// defect print two errors. What that leaves open is a BODY-LESS operation whose effect
/// projection names nothing: no pass eliminates its row, so no pass refuses it. That gap
/// predates this ticket and is untouched by it.
fn check_branch_external_exclusion(kb: &mut KnowledgeBase) -> Vec<TypeError> {
    let mut errors: Vec<TypeError> = Vec::new();
    let (Some(branch_sym), Some(external_sym)) = (
        kb.try_resolve_symbol("anthill.prelude.Branch"),
        kb.try_resolve_symbol("anthill.prelude.External"),
    ) else {
        return errors;
    };
    let mut reported: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
    for (op_sym, params, effects) in crate::kb::op_info::all_operation_params_and_effects(kb) {
        let effects = declared_row_labels_read_through(kb, op_sym, &params, &effects);
        let has_branch = effects
            .iter()
            .any(|e| effect_label_names_sort(kb, e, branch_sym));
        let has_external = effects
            .iter()
            .any(|e| effect_label_names_sort(kb, e, external_sym));
        if has_branch && has_external && reported.insert(op_sym) {
            let span = kb.functor_span(op_sym).map(|s| s.span);
            errors.push(TypeError::Other {
                site: TypeError::here(),
                span,
                context: TypeErrorContext::OperationEffects { op_name: op_sym },
                // The operation is named by the context, qualified (WI-20260903-2VPHT).
                expected: "the row to declare at most one of `Branch` / `External`"
                    .to_string(),
                actual: "effect row carries BOTH `Branch` and `External` — a Branch region \
                     may not perform External: External state has no register_undo (above \
                     Branch is impossible) and is re-run once per solution (below Branch is \
                     unsound). Proposal 054 §\"Branch and External\"."
                    .to_string(),
            });
        }
    }
    errors
}

/// WI-702: collect every `Term::Fn` functor reachable in the hash-consed head
/// term `id` — the operation symbols an equational `@[simp]` head
/// (`eq(lhs, rhs)`) mentions, so the formation gate can test each for an effect
/// row. Iterative to survive a deep head.
///
/// A dot in the head (`?e.m(?x)`, stored as the `dot_apply` entity) names no operation:
/// its member is the name it resolves to where the rule is written, and the operation
/// the dot reaches is the receiver's, decided at each call the rule fires on. So its
/// `name` slot is not collected — read here it refused `Holder.risky` for a dot that
/// reaches a pure `Other.risky` and missed an effectful one outside the rule's scope.
/// The dot is judged at the redex instead ([`effectful_rewrite_call`], and
/// `typing::build`'s dot arm for the call a dot rule replaces). Its receiver and
/// arguments are collected like any other term.
fn collect_op_functors_in_term(kb: &KnowledgeBase, id: TermId, out: &mut Vec<Symbol>) {
    let dot_apply = crate::kb::simp_rewrite::dot_apply_head_sym(kb);
    let member_label = kb.lookup_symbol("name");
    let mut stack = vec![id];
    while let Some(t) = stack.pop() {
        match kb.get_term(t) {
            Term::Fn {
                functor,
                pos_args,
                named_args,
            } => {
                let dot = Some(*functor) == dot_apply;
                if !dot {
                    out.push(*functor);
                }
                for a in pos_args.iter() {
                    stack.push(*a);
                }
                for (label, a) in named_args.iter() {
                    if !(dot && Some(*label) == member_label) {
                        stack.push(*a);
                    }
                }
            }
            // WI-20260902-CZJ2N — A NULLARY CALL IS STORED BARE, so `rule tau() <=> 7
            // @[simp]` has a `Term::Ref` LHS and the `Fn`-only walk never pushed `tau`.
            // That SILENTLY DROPS WI-702's soundness refusal: a `@[simp]`
            // rule naming an EFFECTFUL nullary operation loaded clean, and the firing
            // sites are effect-blind by design, so the effectful call was free to be
            // duplicated, reordered or dropped at rewrite time. Reaches a nested call
            // too (`g(tau())`), not only the head.
            Term::Ref(s) | Term::Ident(s) => out.push(*s),
            _ => {}
        }
    }
}

/// WI-702: carrier-agnostic head-functor collection — a hash-consed `Value::Term`
/// head walks as a term; an occurrence `Value::Node` head reuses the shared
/// call-functor walk [`crate::kb::op_requirements::walk_calls_node`] (`Apply` /
/// `ApplyWithin`), so this gate and the requirement scanner can't drift.
fn collect_op_functors_in_value(kb: &KnowledgeBase, v: &Value, out: &mut Vec<Symbol>) {
    match v {
        Value::Term { id, .. } => collect_op_functors_in_term(kb, *id, out),
        Value::Node(occ) => {
            crate::kb::op_requirements::walk_calls_node(occ, &mut |sym, _| out.push(sym))
        }
        _ => {}
    }
}

/// WI-702 / proposal 054 §"Consumers that must decline it — loudly": the FORMATION
/// HOLE. A `@[simp]`-tagged equation is a DIRECTIONAL rewrite the resolver
/// (`fire_simp_equation`) and typer (`fire_simp`) fire LHS→RHS, so firing DUPLICATES,
/// REORDERS, or DROPS the matched redex. That is sound today only because effectful
/// ops never *become* simp equations — the defining-equation family declines them
/// (`body_specialize::defining_equations`, WI-702 part 1). The one hole left is a
/// USER-WRITTEN `@[simp]` rule whose sides mention an EFFECTFUL operation:
/// rewriting its call is unsound for the same reason equations of it are refused (an
/// `External` `create_issue` rewritten twice mints two issues; a `Modify`/`Error` op
/// is not equational either — the FUNCTION-HOOD predicate, matching the part-1 gate).
/// This LOAD-TIME gate rejects the rule for each operation it NAMES. An operation the
/// rule reaches only at a call it fires on is judged there, by the same predicate and
/// the same refusal ([`effectful_rewrite_error`]): a dot in its text
/// ([`effectful_rewrite_call`]), the call a dot rule replaces, and a call its macro
/// builds. A rule no call fires on is then refused for none of those.
///
/// Keyed on the effect ROW only, NOT `requires`: `Set`/`Map` carry a sort-level
/// `requires Eq[T]` that rides into their ops (`member`/`insert`/`get`), and the
/// stdlib's own `member(?x, insert(?s, ?x)) <=> true @[simp]` laws mention them — a
/// requires-inclusive gate would reject the standard library. A `requires`-only op is
/// still a pure function once its dictionary is supplied, so rewriting it is sound;
/// only a non-empty EFFECT row is the hazard. (Shares the effect predicate with the
/// part-1 request-site gate — [`KnowledgeBase::effect_row_blocking_equations`].)
///
/// Runs in [`type_check_sorts_typed`] after every `OperationInfo` fact is loaded,
/// like the WI-701 sibling, so a mentioned op's effect row is visible regardless of
/// whether the rule or the op it names loaded first.
fn check_simp_effectful_ops(kb: &mut KnowledgeBase) -> Vec<TypeError> {
    let mut errors: Vec<TypeError> = Vec::new();
    // Candidate directional rewrites live under the `eq`/`unify` functors — an
    // equational head keeps its functor index only when `@[simp]`-tagged
    // (an untagged law is `unindex_functor`'d at load, WI-139). Filter to the
    // tagged ones; their own `is_fact` status is irrelevant (a `lhs <=> rhs` law is
    // stored as an empty-body rule, i.e. a fact — so DO NOT skip facts here). Asked
    // through the firing sites' own predicate, not a third spelling of it (WI-906).
    for rid in kb.simp_equation_rids() {
        if !crate::kb::simp_rewrite::is_simp_equation(kb, rid) {
            continue;
        }
        // Every operation symbol the rule's sides mention: the head equation term
        // (`eq(lhs, rhs)`) plus any body goals/guards (a guarded `@[simp]` rule fires
        // with its guard). The body is already dot-dispatched (this pass runs after
        // `type_rule_bodies`), so a `?x.effectful_op()` guard is an `Apply` here. A
        // dot in the head is not: it stays a `dot_apply` term, whose operation is known
        // only at a call the rule fires on, and is judged there
        // ([`collect_op_functors_in_term`] says where).
        let mut functors: Vec<Symbol> = Vec::new();
        collect_op_functors_in_value(kb, kb.rule_head_value(rid), &mut functors);
        for node in kb.rule_body_nodes(rid) {
            crate::kb::op_requirements::walk_calls_node(node, &mut |sym, _| functors.push(sym));
        }
        // WI-757 — the ONE exemption: a MACRO whose call the expander EVALUATES AWAY.
        // The gate above is about the call this rewrite EMITS; that macro is the
        // REWRITER — `try_expand_macro` runs it at compile time and splices its
        // RESULT, so the call never reaches runtime and cannot be duplicated,
        // reordered, or dropped there. Its `Error` is a COMPILE-TIME diagnostic
        // (proposal 043.1 §3.6: a macro rejects by raising), not a runtime effect, and
        // without this exemption `check_macro_purity`'s "at most `Error`" allowance
        // would be dead — every macro declaring it refused at the rule that names it.
        // What the macro splices IS a call this rewrite emits, and is judged where it is
        // built (`simp_rewrite::instantiate_rhs`, `RewriteCall::MacroBuilt`).
        //
        // `macro_expanded_rhs_head` — NOT a local `is_macro` test — is what keeps the
        // exemption tied to the expansion that justifies it: it asks for @[simp], no
        // typed bounds and a positional RHS, so a rule whose macro call can survive
        // into the program keeps the gate (a typed rule the typer declines may be fired
        // later by the resolver, which does not expand macros). MEASURED while the
        // resolver-only tag `@[unfold]` existed (WI-906 removed it): keyed on `is_macro` alone, an
        // effectful macro under it — fired by the RESOLVER, which never macro-expands —
        // loaded clean and rewrote the effectful call into the program.
        //
        // Skipping by SYMBOL also exempts that macro elsewhere in the same rule. Every
        // such spelling is refused AHEAD of here, measured: as a body goal by WI-583
        // ("no relational reading" — an occurrence-returning op is not a predicate),
        // and in any value position by the occurrence-vs-value parameter mismatch.
        // `wi757_macro_diagnostic_test` pins both, so this stays a checked claim.
        let rhs_macro = crate::kb::simp_rewrite::macro_expanded_rhs_head(kb, rid);
        let mut reported: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
        for f in functors {
            if Some(f) == rhs_macro {
                continue;
            }
            if !reported.insert(f) {
                continue;
            }
            let Some(block) = kb.effect_row_blocking_equations(f) else {
                continue;
            };
            errors.push(effectful_rewrite_error(
                kb,
                rid,
                f,
                &block,
                RewriteCall::Named,
                kb.functor_span(f).map(|s| s.span),
            ));
        }
    }
    errors
}

/// How a `@[simp]` rule puts a call of an operation where it fires — the
/// first clause of its refusal ([`effectful_rewrite_error`]).
#[derive(Clone, Copy, Debug)]
pub(super) enum RewriteCall {
    /// The rule names the operation, and is refused where it loads.
    Named,
    /// A dot in the rule's text reaches it, at a call the rule fires on.
    Dot,
    /// A dot rule fires on a dot that reaches it, and so replaces that call.
    Replaced,
    /// The macro at the rule's right-hand side builds a call of it.
    MacroBuilt,
}

/// The refusal of `rule` for putting a call of `op` where it fires, `block` being why
/// `op` is potentially effectful. One text for the four ways of [`RewriteCall`], so a
/// dot and the operation's written name are refused alike.
pub(super) fn effectful_rewrite_error(
    kb: &KnowledgeBase,
    rule: RuleId,
    op: Symbol,
    block: &crate::kb::body_specialize::EquationBlock,
    how: RewriteCall,
    span: Option<Span>,
) -> TypeError {
    let label = kb
        .rule_label(rule)
        .map(|l| format!("`{}`", kb.qualified_name_of(l)))
        .unwrap_or_else(|| "an unlabeled".to_string());
    let op_name = kb.qualified_name_of(op);
    TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::OperationEffects { op_name: op },
        // ONE predicate, named once: POTENTIALLY EFFECTFUL. The two arms
        // are the reason, not two verdicts — a row that is already an
        // effect and a row that may become one are refused alike, because
        // nothing here can tell which instantiation will be written
        // (WI-1049 decision). The `actual` clause below says which, since
        // that is what tells the author what to do. A dot at a redex is held to the
        // same predicate, the declared row, rather than to its call's instance: the
        // dot and the written name of the operation it reaches are one call.
        expected: match how {
            RewriteCall::Named => format!(
                "{label} `@[simp]` rewrite not to mention potentially \
                 effectful operation `{op_name}`"
            ),
            RewriteCall::Dot => format!(
                "{label} `@[simp]` rewrite not to reach potentially effectful operation \
                 `{op_name}` by a dot in its text"
            ),
            RewriteCall::Replaced => format!(
                "{label} `@[simp]` dot rule not to replace a call of potentially effectful \
                 operation `{op_name}`"
            ),
            RewriteCall::MacroBuilt => format!(
                "{label} `@[simp]` rewrite not to build, by its macro, a call of potentially \
                 effectful operation `{op_name}`"
            ),
        },
        // WI-1049 — one arm per case, NOT a shared prefix plus a suffix.
        // Composing them doubled the claim ("… is not a function — … an
        // effectful operation is not equational") and moved the sentence
        // boundary, which broke `wi757`'s `EFFECTFUL_REWRITE_MARKER` on
        // capitalization alone. The Effectful text is therefore byte-identical
        // to the pre-WI-1049 wording: that arm was never the defect.
        //
        // The polymorphic repair is measured, not guessed: a law over a
        // carrier's OWN pure `insert`/`isEmpty` loads clean under `@[simp]`,
        // while the same law on the effect-polymorphic spec is refused.
        actual: match block {
            crate::kb::body_specialize::EquationBlock::Effectful(row) => format!(
                "operation `{op_name}` carries effect row {row} — a directional rewrite \
                 DUPLICATES, REORDERS, or DROPS the matched call, which no effect \
                 tolerates (an External call rewritten twice runs twice); an \
                 effectful operation is not equational. Proposal 054 §\"Consumers \
                 that must decline it\".",
            ),
            crate::kb::body_specialize::EquationBlock::Polymorphic(row) => format!(
                "operation `{op_name}` is effect-POLYMORPHIC — its row {row} is a row \
                 VARIABLE, so the operation is pure at a pure carrier and effectful \
                 at an effectful one, and a declaration here binds EVERY carrier. It \
                 is therefore POTENTIALLY EFFECTFUL and refused alike: a directional \
                 rewrite DUPLICATES, REORDERS, or DROPS the matched call, which no \
                 effect tolerates. Declare the equation where the row is already \
                 concrete (on a carrier whose own operations are pure) rather than on \
                 the sort that leaves `{}` open. Proposal 054 §\"Consumers that must \
                 decline it\".",
                row.trim_matches(['{', '}']),
            ),
        },
    }
}

/// The refusal of `dot`, a dot in a rewrite's text that reached `op`, when `op` is
/// potentially effectful — asked where the dot is dispatched, the redex, because only
/// there does its receiver have a type. `None` for a dot written where it stands, and
/// for one that reaches an operation with no effect.
///
/// Located at the call the rule fired on ([`NodeOccurrence::written_site`]), in the
/// body being typed: the dot's own span is in the rule's text, which may be another
/// file than the one the error is reported against.
pub(super) fn effectful_rewrite_call(
    kb: &KnowledgeBase,
    dot: &NodeOccurrence,
    op: Symbol,
) -> Option<TypeError> {
    let rule = dot.rewritten_by()?;
    let block = kb.effect_row_blocking_equations(op)?;
    Some(effectful_rewrite_error(
        kb,
        rule,
        op,
        &block,
        RewriteCall::Dot,
        Some(dot.written_site().span),
    ))
}

/// The refusal of `rule`, a dot rule that fired on `dot`, for the call it replaces —
/// `replaced`, what the dot reaches without the rule (`dot_method_operation`) — when
/// that operation is potentially effectful: the rewrite drops the call. Located as
/// [`effectful_rewrite_call`] is.
pub(super) fn replaced_call_refusal(
    kb: &KnowledgeBase,
    rule: RuleId,
    dot: &NodeOccurrence,
    replaced: Symbol,
) -> Option<TypeError> {
    let block = kb.effect_row_blocking_equations(replaced)?;
    Some(effectful_rewrite_error(
        kb,
        rule,
        replaced,
        &block,
        RewriteCall::Replaced,
        Some(dot.written_site().span),
    ))
}

/// Extract constructor and operation symbol lists from a SortInfo fact.
///
/// WI-237: matched by qualified-name identity (`same_symbol` then; `canonical_sort_sym`
/// since WI-672) like the other five local_name_of audit sites. The bundle's `sort Main` short
/// name no longer collides with `anthill.cli.Main` here, so the typer
/// actually checks the anthill-todo bundle's cmd_X bodies. The chain of
/// follow-up issues this exposed is fixed under WI-237: types_compatible
/// name-binding normalization, pattern type-arg propagation (now
/// ctor-aware via `entity_field_types`, not SortAlias short-name lookup),
/// anthill-stl spec-fact embedding, bundle effect declarations, and
/// `op_has_runnable_body` guarding WI-218 from rewriting spec ops to
/// body-less impl symbols. Diagnostic: `wi237_diag_test.rs`.
pub(super) fn find_sort_info(
    kb: &KnowledgeBase,
    sort_functor: Symbol,
) -> Option<(Vec<Symbol>, Vec<Symbol>)> {
    // WI-671/WI-672 — the SortInfo canonical-sort bucket (or a live scan pre-index).
    // Called once PER SORT in `type_check_sorts_typed`, so the index turns an O(sorts²)
    // scan into O(sorts). The re-filter below compares by `canonical_sort_sym` (WI-672,
    // was `same_symbol`) — no last-segment matching, so a top-level `sort Ring` no longer
    // reads `anthill.prelude.algebra.Ring`'s constructors/operations.
    for rid in sort_info_rids_by_sort(kb, sort_functor) {
        if !kb.is_fact(rid) {
            continue;
        }
        let Some(head) = kb.fact_head_term(rid) else {
            continue;
        };
        let named_args = match kb.get_term(head) {
            Term::Fn { named_args, .. } => named_args,
            _ => continue,
        };

        let name_tid = match named_args
            .iter()
            .find(|(s, _)| kb.local_name_of(*s) == "name")
            .map(|(_, v)| *v)
        {
            Some(t) => t,
            None => continue,
        };
        let name_sym = match kb.get_term(name_tid) {
            Term::Fn { functor, .. } => *functor,
            Term::Ref(s) => *s,
            _ => continue,
        };
        if !same_sort_canonical(kb, name_sym, sort_functor) {
            continue;
        }

        let ctors = named_args
            .iter()
            .find(|(s, _)| kb.local_name_of(*s) == "constructors")
            .map(|(_, v)| extract_sym_list(kb, *v))
            .unwrap_or_default();

        let ops = named_args
            .iter()
            .find(|(s, _)| kb.local_name_of(*s) == "operations")
            .map(|(_, v)| extract_sym_list(kb, *v))
            .unwrap_or_default();

        return Some((ctors, ops));
    }
    None
}

/// Extract a list of Symbols from a cons-list of Ref terms.
fn extract_sym_list(kb: &KnowledgeBase, list_tid: TermId) -> Vec<Symbol> {
    list_to_vec(kb, list_tid)
        .iter()
        .filter_map(|tid| match kb.get_term(*tid) {
            Term::Ref(s) => Some(*s),
            Term::Fn { functor, .. } => Some(*functor),
            _ => None,
        })
        .collect()
}

/// Check a value against a declared type. Returns Some(TypeError) on mismatch.
///
/// Takes `&mut KnowledgeBase` because the parameterized-spec path runs
/// the canonical instance resolver (WI-274), which allocates
/// substituted subgoal terms during conditional resolution.
fn check_value_against_type(
    kb: &mut KnowledgeBase,
    value: TermId,
    declared_type: &Value,
    entity_sym: Symbol,
    field_sym: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    // WI-946 / WI-930: the conversions of a reflect slot — a `Term` field takes every
    // value (reflection is TOTAL; why `Term` is NOT thereby a top type is
    // [`is_reflect_term_type`]'s), a `Symbol` field a name, which the arms below read as
    // the instance of a constructor's sort. One owner, [`reflect_slot_admits`], shared
    // with the clause walk's construction arguments (`argument_fits_field`). Stated here
    // because until WI-946 the `Term` rule was never REACHED: the membership check below
    // was skipped for the free-standing carriers reflect fields actually hold (`entity
    // Holder(pat: Term)` + `fact Holder(pat: Thing(id: "z"))`, WI-716), so the accident
    // stood in for the rule; and the `Symbol` rule is what lets a declaration record be
    // checked at all (WI-930, [`checkable_field_types`]).
    let is_name = matches!(kb.get_term(value), Term::Ref(_));
    if reflect_slot_admits(kb, declared_type, is_name) {
        return None;
    }
    // A name that nothing declares, as in a rule (`undeclared_name_at`).
    if let Term::Ident(name) = kb.get_term(value) {
        let name = *name;
        if reflect_slot_admits(kb, declared_type, true) || is_type_variable(kb, declared_type) {
            return None;
        }
        return Some(TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::EntityField { entity: entity_sym, field: field_sym },
            expected: declared_type_display(kb, declared_type),
            actual: undeclared_name_said(kb, name),
        });
    }
    if is_type_written_as_data(kb, &TermIdView(value)) {
        return check_type_value_against_field(
            kb,
            value,
            declared_type,
            entity_sym,
            field_sym,
            span,
        );
    }
    // WI-361: dispatch on the canonical form tag so a term-backed `Ref(S)` /
    // `Fn{S,named}` routes to the same arms as the deep `sort_ref` / `parameterized`.
    // WI-342: the declared type is carrier-agnostic — read it through [`TermView`]
    // (a `Value::Node` denoted-bearing field type is handled, not re-grounded).
    let type_functor = type_dispatch_name_view(kb, declared_type);

    match type_functor {
        Some("sort_ref") => {
            let declared_sym = extract_sort_ref_sym(kb, declared_type)?;
            check_value_against_sort_ref(
                kb,
                value,
                declared_sym,
                declared_type,
                entity_sym,
                field_sym,
                span,
            )
        }
        Some("parameterized") => {
            check_value_against_parameterized(kb, value, declared_type, entity_sym, field_sym, span)
        }
        Some("named_tuple") => {
            check_value_against_tuple(kb, value, declared_type, entity_sym, field_sym, span)
        }
        _ => None, // type_var, arrow, nothing — skip for now
    }
}

/// Proposal 055 §2 — a type written as data ([`is_type_written_as_data`]) is a value of
/// `Type`, and a field takes it as a construction's field in a clause does
/// ([`value_type_fits_field`]); a field still at a type parameter takes it too, which the
/// fact fixes. Any other field refuses it, quoting the type as the rule-body typer does
/// (`got Type (Box[V = Int64])`), and at a spec over its parameter saying so, as the
/// operation-body typer does. Read as the sort of a value, the type's head named no
/// constructor and every field took it: `fact num(i: Box)` loaded beside `entity num(i:
/// Int64)`, where the same goal in a rule body was refused. A constructor's type face
/// (`red[]`, WI-20260902-JB6RS) is such a type too: it was refused only at a sort with
/// constructors, so a `String` field took it.
fn check_type_value_against_field(
    kb: &mut KnowledgeBase,
    value: TermId,
    declared_type: &Value,
    entity_sym: Symbol,
    field_sym: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    if is_type_variable(kb, declared_type) {
        return None;
    }
    let type_ty = type_type_value(kb);
    if value_type_fits_field(kb, &Substitution::new(), declared_type, &type_ty) {
        return None;
    }
    let context = TypeErrorContext::EntityField {
        entity: entity_sym,
        field: field_sym,
    };
    let written = crate::persistence::print::TermPrinter::new(kb).print_value(&Value::term(value));
    let got = format!("Type ({written})");
    // The note `check_value_sort_membership` gives a provider's value at such a field.
    let note = extract_sort_ref_sym(kb, declared_type).and_then(|spec| {
        let type_sym = sort_functor_of_view(kb, &type_ty)?;
        spec_over_parameter(kb, spec).filter(|_| sort_provides(kb, type_sym, spec))?;
        let param = param_a_provider_stands_at(kb, spec, type_sym)?;
        Some(provider_is_not_the_spec_note(
            kb, spec, param, type_sym, &context,
        ))
    });
    Some(TypeError::Other {
        site: TypeError::here(),
        span,
        context,
        expected: declared_type_display(kb, declared_type),
        actual: match note {
            Some(note) => format!("{got} — {note}"),
            None => got,
        },
    })
}

/// Check a value against a tuple type — `Unit` is the tuple of no components. The value's
/// type, read off the stored term, is related to the declared one by the relation an
/// argument meets its slot by, so width and labels are judged as everywhere else (§4.5).
/// A variable is not judged here.
fn check_value_against_tuple(
    kb: &mut KnowledgeBase,
    value: TermId,
    declared_type: &Value,
    entity_sym: Symbol,
    field_sym: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    if matches!(kb.get_term(value), Term::Var(_)) {
        return None;
    }
    let mut subst = Substitution::new();
    let actual = value_type_term(kb, &subst, &Value::term(value));
    if types_compatible(kb, &mut subst, &actual, declared_type) {
        return None;
    }
    Some(TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::EntityField {
            entity: entity_sym,
            field: field_sym,
        },
        expected: declared_type_display(kb, declared_type),
        actual: type_display_name_value(kb, &actual),
    })
}

/// Check value against a simple sort_ref type.
fn check_value_against_sort_ref(
    kb: &KnowledgeBase,
    value: TermId,
    declared_sym: Symbol,
    declared_type: &Value,
    entity_sym: Symbol,
    field_sym: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    let is_prim = |sym: Symbol, expected: &str| -> bool {
        let name = kb.local_name_of(sym);
        name == expected || name == &format!("anthill.prelude.{}", expected)
    };

    match kb.get_term(value) {
        Term::Const(lit) => {
            let ok = match lit {
                Literal::String(_) => is_prim(declared_sym, "String"),
                Literal::Int(_) => is_prim(declared_sym, "Int64"),
                Literal::Float(_) => is_prim(declared_sym, "Float"),
                Literal::Bool(_) => is_prim(declared_sym, "Bool"),
                _ => true,
            };
            let actual = match lit {
                Literal::String(_) => "String",
                Literal::Int(_) => "Int64",
                Literal::Float(_) => "Float",
                Literal::Bool(_) => "Bool",
                _ => "?",
            };
            // WI-036: a primitive value also satisfies a field typed at a sort its
            // primitive sort provides AND IS A VALUE OF — one that is its own carrier.
            // A spec over a parameter is no type of the value (`5` is the `T` of an `Eq`,
            // not an `Eq`): see [`lit_sort_provides`].
            if ok || lit_sort_provides(kb, actual, declared_sym) {
                None
            } else {
                Some(TypeError::Other {
                    site: TypeError::here(),
                    span,
                    context: TypeErrorContext::EntityField {
                        entity: entity_sym,
                        field: field_sym,
                    },
                    expected: declared_type_display(kb, declared_type),
                    actual: actual.to_string(),
                })
            }
        }
        // A type written as data — a constructor's type face (`red[]`) among them — never
        // reaches here: [`check_type_value_against_field`] took it.
        // WI-946: the value's sort is the TOTAL belongs-to (`sort_of_constructor`).
        // The strict view answered `None` for an eponymous / free-standing carrier,
        // and `check_value_sort_membership`'s `parent?` turned that into a SILENT
        // ACCEPT: `fact Holder(c: Vec3(x: 1.0))` on a field declared `Colour` loaded
        // clean, while the same fact with a sort-NESTED carrier was refused.
        Term::Fn {
            functor: val_functor,
            ..
        } => check_value_sort_membership(
            kb,
            kb.sort_of_constructor(*val_functor),
            declared_sym,
            declared_type,
            entity_sym,
            field_sym,
            span,
        )
        .map(|e| instance_where_a_type_is_declared(kb, declared_sym, *val_functor, e)),
        // A free-standing entity too (`is_entity_constructor`): its nullary instance is the
        // `Ref` since its two spellings are one term (WI-20260902-JB6RS), and asked by
        // `is_constructor_symbol` it fell to the silent `None` below — `role: Alpha()` loaded.
        Term::Ref(val_sym) if kb.is_entity_constructor(*val_sym) => check_value_sort_membership(
            kb,
            kb.sort_of_constructor(*val_sym),
            declared_sym,
            declared_type,
            entity_sym,
            field_sym,
            span,
        )
        .map(|e| instance_where_a_type_is_declared(kb, declared_sym, *val_sym, e)),
        _ => None,
    }
}

/// WI-20260902-JB6RS — an INSTANCE in a field declared `Type` is what an entity's bare name
/// writes there since a constructor's bare name is its instance (`covers: [WorkItem]`), so
/// its refusal says how the type is written: `WorkItem[]`.
fn instance_where_a_type_is_declared(
    kb: &KnowledgeBase,
    declared_sym: Symbol,
    ctor: Symbol,
    error: TypeError,
) -> TypeError {
    if kb.qualified_name_of(declared_sym) != "anthill.prelude.Type" {
        return error;
    }
    match error {
        TypeError::Other {
            site,
            span,
            context,
            expected,
            actual,
        } => TypeError::Other {
            site,
            span,
            context,
            expected,
            actual: format!(
                "{actual} — an instance; the entity's TYPE is written `{}[]` (kernel-language.md §4.4)",
                kb.local_name_of(ctor)
            ),
        },
        other => other,
    }
}

/// True if the primitive sort of a literal (`"Int64"`, `"String"`, …) provides the sort
/// `declared_sym` admissibly (WI-036 — a primitive value in a field typed at a sort it
/// provides).
///
/// ADMISSIBLY, as the operation typer reads the same field ([`sort_provides_admissibly`],
/// WI-20261005-KSSA4): a fact's value is a value like any other, and this reader kept
/// the bare `sort_provides` — so `fact Holder(item: widget(7))` over `entity Holder(item:
/// Comparable)` loaded while `Holder(item: widget(7))` in an operation body was refused
/// (MEASURED).
fn lit_sort_provides(kb: &KnowledgeBase, prim: &str, declared_sym: Symbol) -> bool {
    kb.try_resolve_symbol(&format!("anthill.prelude.{prim}"))
        .is_some_and(|prim_sym| sort_provides_admissibly(kb, prim_sym, declared_sym))
}

/// Shared check for a constructor value against a declared sort: accept direct
/// membership (the value's parent sort is the declared sort) or, per WI-036,
/// when the parent sort provides the declared sort and is a value of it
/// ([`lit_sort_provides`]'s note).
fn check_value_sort_membership(
    kb: &KnowledgeBase,
    parent: Option<Symbol>,
    declared_sym: Symbol,
    declared_type: &Value,
    entity_sym: Symbol,
    field_sym: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    let parent = parent?;
    if constructor_matches_declared(kb, parent, declared_sym) {
        return None;
    }
    if sort_provides_admissibly(kb, parent, declared_sym) {
        return None;
    }
    let context = TypeErrorContext::EntityField {
        entity: entity_sym,
        field: field_sym,
    };
    let got = kb.local_name_of(parent).to_string();
    // A provider at a spec over a parameter is told so, in the words the operation typer
    // uses for the same field.
    let actual = match spec_over_parameter(kb, declared_sym)
        .filter(|_| sort_provides(kb, parent, declared_sym))
        .and_then(|_| param_a_provider_stands_at(kb, declared_sym, parent))
    {
        Some(param) => format!(
            "{got} — {}",
            provider_is_not_the_spec_note(kb, declared_sym, param, parent, &context),
        ),
        None => got,
    };
    Some(TypeError::Other {
        site: TypeError::here(),
        span,
        context,
        expected: declared_type_display(kb, declared_type),
        actual,
    })
}

/// Check value against a parameterized type like List[T=Int].
///
/// Takes `&mut KnowledgeBase` for the binding-precise spec check
/// (WI-274) — see [`spec_resolves_at_bindings`].
fn check_value_against_parameterized(
    kb: &mut KnowledgeBase,
    value: TermId,
    declared_type: &Value,
    entity_sym: Symbol,
    field_sym: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    // WI-361: read base + bindings form-agnostically — deep
    // `parameterized(base: sort_ref(S), bindings)` or term-backed `Fn{S, named}`.
    // WI-342: carrier-agnostic over [`TermView`] (the declared type is a `Value`).
    let TypeExtractor::Parameterized {
        base: base_sym,
        bindings,
    } = extract_type(kb, declared_type)
    else {
        return None;
    };

    // Get the value's constructor symbol
    let val_functor = match kb.get_term(value) {
        Term::Fn { functor, .. } => *functor,
        Term::Ref(s) if kb.is_constructor_symbol(*s) => *s,
        // A literal stands bare at an `Option` only where that holds options, and is none.
        Term::Const(lit) if is_option_type(kb, declared_type) => {
            let lit = lit.clone();
            let actual = literal_sort(kb, &lit);
            if value_type_fits_field(kb, &Substitution::new(), declared_type, &actual) {
                return None;
            }
            return Some(TypeError::Other {
                site: TypeError::here(),
                span,
                context: TypeErrorContext::EntityField {
                    entity: entity_sym,
                    field: field_sym,
                },
                expected: declared_type_display(kb, declared_type),
                actual: type_display_name_value(kb, &actual),
            });
        }
        _ => return None,
    };

    // Check entity belongs to base sort. WI-036: when the base is a spec
    // sort (e.g. `Comparable[T = Int]`), a value whose own sort provides that
    // spec is accepted — and since its constructor is not a base constructor,
    // the per-field substitution walk below is skipped.
    //
    // WI-274: precise about the *bindings*. Rather than the base-only
    // `sort_provides` (does the value's sort provide the spec at all),
    // run the canonical instance resolver at the declared bindings —
    // the same resolver operation-requires uses. This rejects a
    // binding mismatch (`Comparable[T = Gadget]` holding a Widget,
    // where Widget provides Comparable only at `T = Widget`) and
    // checks conditional providers at the actual element type (List
    // provides Eq requires elementEq: `Eq[T = List[Int]]` resolves,
    // `Eq[T = List[NonEq]]` does not). The base-only `sort_provides`
    // is kept for the binding-free case, where it is already precise.
    //
    // WI-946: the TOTAL belongs-to. Under the strict view an eponymous /
    // free-standing carrier answered `None`, skipping this whole check and
    // falling straight through to the per-field walk below — so `fact Holder(l:
    // Vec3(x: 1.0))` on a field declared `List[T = Int64]` loaded clean while the
    // sort-NESTED carrier was refused.
    if let Some(parent) = kb.sort_of_constructor(val_functor) {
        if !constructor_matches_declared(kb, parent, base_sym) {
            // …and only at a sort the value can be a value OF ([`lit_sort_provides`]'s
            // note), by a sort that provides it: `spec_resolves_at_bindings` asks whether
            // the instance EXISTS, which it does for a spec over a parameter too, and
            // never looks at the value — so a `gadget(…)` was a `Ranked[K = Int64]`
            // because a `Widget` is one (MEASURED, on the parent commit as on this tree).
            let accepted = provider_conforms_to(kb, base_sym)
                && sort_provides(kb, parent, base_sym)
                && (bindings.is_empty()
                    // The declared type's bindings are the goal's, each on the carrier it
                    // rides: one that holds a value was once filtered out here, and the
                    // goal then omitted the parameter and refused every candidate binding it.
                    || spec_resolves_at_bindings(
                        kb,
                        base_sym,
                        bindings.iter().cloned().collect(),
                    ));
            if accepted {
                return None;
            }
            return Some(TypeError::Other {
                site: TypeError::here(),
                span,
                context: TypeErrorContext::EntityField {
                    entity: entity_sym,
                    field: field_sym,
                },
                expected: declared_type_display(kb, declared_type),
                actual: kb.local_name_of(parent).to_string(),
            });
        }
    }

    // Build substitution from type bindings (T → Int). Look up each
    // param's `Var` scoped to `base_sym` — the SortAlias index has
    // multiple entries for short names like "T" (List, Option, Stream,
    // …), and an unscoped short-name lookup may return the wrong sort's
    // `Var`, leaving `walk_type` on the entity's field types
    // unsubstituted. WI-361: bindings come carrier-agnostic from `extract_type`.
    let mut subst = Substitution::new();
    for (psym, value_type) in &bindings {
        if let Some(vid) = type_param_vid_in_sort(kb, base_sym, *psym) {
            // WI-342: bind carrier-agnostically (`bind_value`) so a `Value::Node`
            // binding is carried; `walk_type_value` resolves a field type through it.
            subst.bind_value(kb, vid, value_type.clone());
        }
    }

    // Check each field of the value entity against the instantiated field type
    let val_named_args = match kb.get_term(value) {
        Term::Fn { named_args, .. } => named_args.clone(),
        _ => return None,
    };

    let ctor_field_types = match kb.entity_field_types(val_functor) {
        Some(ft) => ft.to_vec(),
        None => return None,
    };

    for (fsym, declared_field_type) in &ctor_field_types {
        let fval = match val_named_args.iter().find(|(s, _)| s == fsym) {
            Some((_, v)) => *v,
            None => continue,
        };
        if matches!(kb.get_term(fval), Term::Var(_)) {
            continue;
        }

        // Walk the field type through the substitution to resolve type params,
        // carrier-agnostically (WI-342) — a `Value::Node` field type is carried.
        let instantiated_type = walk_type_value(kb, &subst, declared_field_type);

        // The field is the VALUE's constructor's (`cons.head`), as the clause walk names it;
        // with the fact's entity it read `SortInfo.head`, a field `SortInfo` has not (WI-930).
        if let Some(err) =
            check_value_against_type(kb, fval, &instantiated_type, val_functor, *fsym, span)
        {
            return Some(err);
        }
    }

    None
}

/// WI-274: binding-precise spec satisfaction. A field declared with a
/// parameterized spec is accepted iff the spec resolves at the
/// *declared bindings* through the canonical instance resolver
/// ([`resolve`], `typing/synth.rs`) — the same resolver operation-requires
/// uses, accepting iff `Resolved`. Empty scope: field validation has
/// no enclosing `requires` to draw on. Conditional providers descend
/// recursively (List provides Eq requires elementEq), so the goal
/// resolves only when the element type also provides the spec.
///
/// WI-20260829-7QVD5 — A BINDING VALUE IS TAKEN IN WHATEVER SPELLING ITS PRODUCER HAS.
/// Three producers feed this (declared-field validation, the witness leg
/// [`witness_provides_admissibly`], and `coherence::eq_holds_at`), and only the first
/// used to canonicalize — so a bare sort spelled as the nullary `Fn{S}` rather than
/// `Ref(S)` answered differently depending on which one asked. No producer owes a normal
/// form, because every reader of a goal value in the candidate matcher classifies it
/// through the view rather than by raw shape: [`impl_param_ref`] (the candidate side's
/// wildcard test), and on the goal side [`dispatch_values_match`] (via [`types_compatible`]),
/// [`values_structurally_equal`] (via `sort_sym_of_view` → [`extract_sort_ref_sym`]) and
/// [`is_type_param_value`], all of which read `Ref(S)` and `Fn{S}` as one bare sort.
/// `parametric_view_parts` matches an application with named arguments, which is the one
/// spelling a type application has. A new raw-shape reader there reopens this; the
/// `q7vd5_goal_spelling_test` rows are what notice.
pub(super) fn spec_resolves_at_bindings(
    kb: &mut KnowledgeBase,
    spec_sort: Symbol,
    bindings: SmallVec<[(Symbol, Value); 2]>,
) -> bool {
    // Field validation resolves a spec at declared bindings — no call-site
    // receiver, so no carrier discrimination (WI-350).
    let goal = SortGoal {
        spec_sort,
        bindings,
        carrier: None,
        left_open: SmallVec::new(),
    };
    matches!(resolve_at_declaration(kb, &goal), ResolutionResult::Resolved(_))
}

/// `spec` resolved at `ty` bound to its first declared parameter, as a declaration is
/// validated ([`spec_resolves_at_bindings`]). The parameter is read off the declaration
/// rather than spelled, the same way `eq_derive::spec_view` builds the views the derived
/// rows are recorded under: the two must agree or the goal matches no provision. `None`
/// where the spec declares no parameter, so there is nothing to bind `ty` to.
pub(super) fn resolve_spec_at(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    ty: &Value,
) -> Option<ResolutionResult> {
    let goal = spec_goal_at(kb, spec, ty)?;
    Some(resolve_at_declaration(kb, &goal))
}

/// The goal [`resolve_spec_at`] resolves: `spec` with `ty` bound to its first declared
/// parameter, for a caller that resolves it in a scope of its own.
pub(super) fn spec_goal_at(kb: &mut KnowledgeBase, spec: Symbol, ty: &Value) -> Option<SortGoal> {
    let param = kb.type_params_of_sort(spec).into_iter().next()?;
    let key = kb.intern(&param);
    Some(SortGoal {
        spec_sort: spec,
        bindings: smallvec::smallvec![(key, ty.clone())],
        carrier: None,
        left_open: SmallVec::new(),
    })
}

/// WI-841: no call site, hence no selection — a DECLARATION is being validated.
pub(super) fn resolve_at_declaration(kb: &mut KnowledgeBase, goal: &SortGoal) -> ResolutionResult {
    let scope = ResolutionScope {
        available_requires: &[],
        sigma: None,
        pin: None,
        sub_goal_requires: &[],
    };
    resolve(kb, goal, &scope)
}

/// The declared field types a fact of `ctor_sym` is held to, or `None` when there is
/// nothing to hold it to: a functor that declares no fields.
///
/// A DECLARATION RECORD is held to its fields like any other fact (WI-930), and so is a
/// fact of any reflect or realization functor a program writes. WI-928 skipped them
/// (`is_metadata_functor`): measured then, 685 reports over the loader's own records, none
/// a user fact. Two rules emptied that set — a `Term` slot takes any value (WI-946), a
/// `Symbol` slot a name ([`reflect_slot_admits`]) — and the three reflect forms' records
/// name them by `Ref`, not by their empty literal
/// ([`KnowledgeBase::declaration_name_term`]). So `fact EntityInfo(name: "Foo", …)` is
/// refused as a mismatch where it loaded.
fn checkable_field_types(kb: &KnowledgeBase, ctor_sym: Symbol) -> Option<Vec<(Symbol, Value)>> {
    let field_types = kb.entity_field_types(ctor_sym)?;
    (!field_types.is_empty()).then(|| field_types.to_vec())
}

/// Check all facts for the given entity constructors against their declared field types.
fn check_entity_facts(
    kb: &mut KnowledgeBase,
    ctor_syms: &[Symbol],
    errors: &mut Vec<TypeError>,
    // WI-745: parallel to `errors`; each error is tagged with the `source_id` of
    // the fact it came from. Parallel on entry and on exit.
    sources: &mut Vec<Option<crate::span::SourceId>>,
) {
    for &ctor_sym in ctor_syms {
        let Some(field_types) = checkable_field_types(kb, ctor_sym) else {
            continue;
        };
        for rid in kb.rules_by_functor(ctor_sym) {
            if kb.is_fact(rid) {
                check_entity_fact(kb, ctor_sym, rid, &field_types, errors, sources);
            }
        }
    }
}

/// Check ONE fact of `ctor_sym` against that constructor's declared `field_types`
/// ([`checkable_field_types`]). `sources` is parallel to `errors` on entry and on exit:
/// the errors pushed here are tagged with this fact's own file.
fn check_entity_fact(
    kb: &mut KnowledgeBase,
    ctor_sym: Symbol,
    rid: RuleId,
    field_types: &[(Symbol, Value)],
    errors: &mut Vec<TypeError>,
    sources: &mut Vec<Option<crate::span::SourceId>>,
) {
    // WI-515: no skip-list needed. It existed to exempt the loader's
    // same-functor `Entity` schema fact (field TYPES in the data
    // slots), which is no longer asserted; the other names it listed
    // (EntityInfo/SortInfo/…) never appear as fact SORTS — loader
    // metadata facts are asserted under "Sort"/"Operation" with their
    // own reflect functors, so they never reach a user constructor's
    // rules_by_functor bucket anyway.

    // A VALUE head (WI-348) is a fact carrying an occurrence — `OperationParamDefault`'s
    // `default`, an `OperationInfo` with a denoted effect label. Its fields carried as terms
    // are checked as a term head's are (WI-930: the whole fact was skipped); a field carried
    // on a value is the occurrence the head exists to carry, which this check, reading
    // terms, does not read — `None` below.
    let named_args: Vec<(Symbol, Option<TermId>)> = match kb.rule_head_value(rid) {
        Value::Term { id, .. } => match kb.get_term(*id) {
            Term::Fn { named_args, .. } => named_args.iter().map(|(s, v)| (*s, Some(*v))).collect(),
            _ => return,
        },
        Value::Entity { named, .. } => named
            .iter()
            .map(|(s, v)| match v {
                Value::Term { id, .. } => (*s, Some(*id)),
                _ => (*s, None),
            })
            .collect(),
        _ => return,
    };

    // WI-458: this fact's OWN head span, keyed by RuleId. The dropped
    // `term_span(head)` step keyed on the hash-consed head TermId, which
    // a same-head/different-domain fact in ANOTHER file shares (they are
    // distinct rules — `assert_fact` dedups only when term+sort+domain all
    // match — but alias onto one first-write-wins span). That aliasing hit
    // WI-745's `cur_src` too: the file an error is ATTRIBUTED to came from
    // the same lookup, so a cross-file alias mislabelled the file, not just
    // the offsets. Every source-written fact records a head span here, so
    // the dropped step only ever fired for a synthesized head, where it
    // could only alias. The `functor_span` fallback stays: it is the
    // constructor's own declaration site, a documented representative
    // span, not an alias.
    let head_ss = kb.rule_head_span(rid).or_else(|| kb.functor_span(ctor_sym));
    let span: Option<Span> = head_ss.map(|s| s.span);

    for (field_sym, declared_type) in field_types {
        let field_sym = *field_sym;
        let field_value = match named_args.iter().find(|(s, _)| *s == field_sym) {
            Some((_, Some(v))) => *v,
            Some((_, None)) | None => continue,
        };

        if matches!(
            kb.get_term(field_value),
            Term::Var(Var::Global(_) | Var::DeBruijn(_))
        ) {
            continue;
        }

        // WI-342: the field type is a carrier-agnostic `Value` — checked in
        // place, no re-ground.
        if let Some(err) =
            check_value_against_type(kb, field_value, declared_type, ctor_sym, field_sym, span)
        {
            errors.push(err);
        }
    }
    // WI-745: this fact's errors belong to this fact's file.
    sources.resize(errors.len(), head_ss.map(|s| s.source));
}

/// The clauses ONE load asserted under sorts an EARLIER load defined — what
/// [`Loaded::rules`] is for. The sort loop of [`type_check_sorts_collect`] reaches a
/// clause through a sort the call defined; these are the call's other clauses, held to
/// exactly what that loop holds its own to:
///
///   * a bodyless clause under a constructor: its fields, by [`check_entity_fact`];
///   * a rule whose domain is a sort: the pattern fragment.
///
/// A clause under one of the call's OWN sorts is left to the loop — it walks the whole
/// bucket — so nothing is reported twice. "Own" includes [`Loaded::refused_sorts`]: the
/// loop does not visit a sort whose file failed to load, and neither does this, so a
/// batch with a refused file reports what it always did and nothing cascades from it.
///
/// THE SAME DIAGNOSTICS AS ONE CALL, NOT ALWAYS IN ITS ORDER. One call reports a clause
/// when the loop reaches its sort; this reports the call's clauses in the order they
/// were asserted, ahead of the loop.
///
/// IN ONE CALL OVER THE STDLIB THIS CHECKS NOTHING — measured, stdlib + the Rust host
/// bindings + one user file in one call: of 4 600 rule slots, 370 are bodyless clauses
/// under a constructor outside the loop's sorts, and not one of those constructors
/// declares checkable field types; no rule's domain is a sort outside them. The walk
/// itself is 3 ms at opt-level 0, beside a 2 s load. Measured again with declaration
/// records checked (WI-930): still nothing in one call. A LATER load is where it reads
/// them — the loader's records of the load's own declarations are clauses under
/// reflect's constructors, an earlier load's sorts: for one `entity A` and a fact, its
/// `SortInfo`, `EntityInfo`, `MemberInfo`, `DeclarationMeta` and three
/// `SortProvidesInfo`.
fn check_late_clauses(
    kb: &mut KnowledgeBase,
    loaded: &Loaded<'_>,
    sort_infos: &[(Symbol, (Vec<Symbol>, Vec<Symbol>))],
    errors: &mut Vec<TypeError>,
    sources: &mut Vec<Option<crate::span::SourceId>>,
) {
    if loaded.rules.is_empty() {
        return;
    }
    let own_sorts: HashSet<Symbol> = loaded
        .sorts
        .iter()
        .chain(loaded.refused_sorts)
        .copied()
        .collect();
    // The constructors of the call's own sorts, off their `SortInfo` — the list the loop
    // walks. A sort with no record would contribute none HERE while still being "own" for
    // the rule arm; there is no such sort: both producers of `defined_sorts` write the
    // record in the step that lists the sort, with no exit between (WI-928, and the
    // `None` arm where `sort_infos` is read, which two full runs with a panic in it never
    // reached).
    let mut own_ctors: HashSet<Symbol> = sort_infos
        .iter()
        .flat_map(|(_, (ctors, _))| ctors.iter().copied())
        .collect();
    for &sort_sym in loaded.refused_sorts {
        if let Some((ctors, _)) = find_sort_info(kb, sort_sym) {
            own_ctors.extend(ctors);
        }
    }
    let ho_apply_sym = kb.try_resolve_symbol(dt::qualified(dt::HO_APPLY));
    // Decided once per constructor / per domain the call's clauses touch.
    let mut field_types: HashMap<Symbol, Option<Vec<(Symbol, Value)>>> = HashMap::new();
    let mut domain_is_sort: HashMap<Symbol, bool> = HashMap::new();

    for index in loaded.rules.clone() {
        let rid = RuleId::from_index(index);
        // Retracted in the same call it was asserted in (a requires fact re-resolved, a
        // layer's tombstone): not a clause of the KB, and its head may be gone.
        if !kb.is_rule_alive(rid) {
            continue;
        }
        if kb.is_fact(rid) {
            // Carrier-agnostic, as `retract` reads it. No functor, no constructor.
            let Some(ctor_sym) = TermView::head(kb.rule_head_value(rid), kb).functor_sym() else {
                continue;
            };
            if own_ctors.contains(&ctor_sym) {
                continue;
            }
            let field_types = field_types
                .entry(ctor_sym)
                .or_insert_with(|| checkable_field_types(kb, ctor_sym));
            if let Some(field_types) = field_types {
                check_entity_fact(kb, ctor_sym, rid, field_types, errors, sources);
            }
        } else {
            let domain = kb.rule_domain(rid);
            if own_sorts.contains(&domain) {
                continue;
            }
            // The loop's own test for "a sort it visits": one with a `SortInfo`. A rule
            // written at namespace level has a namespace for its domain and stays
            // outside both checks, as it does in one call.
            let is_sort = *domain_is_sort
                .entry(domain)
                .or_insert_with(|| find_sort_info(kb, domain).is_some());
            if !is_sort {
                continue;
            }
            if let Some(ho_apply_sym) = ho_apply_sym {
                check_rule_pattern_fragment(kb, rid, ho_apply_sym, errors);
                // Per-rule diagnostics with no one file to attribute them to, as the
                // loop pads after `check_pattern_fragment`.
                sources.resize(errors.len(), None);
            }
        }
    }
}

/// True if sort `carrier` provides spec `spec` — directly OR transitively.
///
/// A `SortProvidesInfo` fact records `carrier` as its `sort_ref` and a spec as
/// its base; `maybe_emit_fact_provides_info` normalizes both explicit `provides`
/// clauses and bare `fact Spec[T=X]` facts into `SortProvidesInfo`, so this one
/// query covers both. Used so a fact field declared with a spec sort accepts a
/// value whose own sort satisfies that spec (WI-036).
///
/// WI-385 (user decision "transitive everywhere") + WI-407: the `provides` /
/// `is-a` relation is TRANSITIVE over the `SortProvidesInfo` edge set. If `A`
/// provides `M` and `M` provides `spec`, then `A` provides `spec` —
/// `IndexedFileStore → QueryableStore → Store`. Every `sort_provides` caller —
/// subtype admissibility (`types_compatible`), requires-coverage, the
/// receiver-sort checks, and the loader skip — sees the full chain rather than
/// just the first hop. WI-407 made the loader emit edges for non-parametric
/// `fact <Spec>` declarations so this closure has something to chase.
pub(crate) fn sort_provides(kb: &KnowledgeBase, carrier: Symbol, spec: Symbol) -> bool {
    // WI-864 — CANONICALIZE ONCE PER WALK, not once per comparison. `same_sort_canonical`
    // is `a == b || canonical(a) == canonical(b)`, and `a == b` implies the canonical
    // equality, so the predicate IS `canonical(a) == canonical(b)` — which means the walk
    // can carry canonical symbols and compare them RAW. Identical verdicts, and the
    // `canonical_sym` call (a `qualified_name_of` plus a `HashMap<String, _>` probe, i.e.
    // a string hash) drops from O(visited) per node to O(1) per walk.
    let (carrier_canon, spec_canon) = (kb.canonical_sort_sym(carrier), kb.canonical_sort_sym(spec));
    // A sort provides itself, by its own operations (kernel-language.md §5.3). The
    // relation holds no row for it, so the walk below would answer no.
    carrier_canon == spec_canon
        || provides_reaches(kb, carrier_canon, spec_canon)
        // 077 S3b, the `SortDomain` step — a sort's `SortDomain` made at the call stands as no
        // row ([`made_domain_view`]).
        || made_domain_view(kb, carrier_canon, spec_canon).is_some()
}

/// Does `carrier` provide `spec` for its OWN values — through a provision of its own that
/// witnesses no other sort, of `spec` or of a spec that provides it ([`sort_provides`] from
/// there)? [`sort_provides`] asks whether `carrier` is a PROVIDER of `spec` anywhere, a witness
/// row included: `W provides Eq[T = Other]` answers yes for `W`.
///
/// WI-20261126-DHB0C — the equality derivation asks this one. Asked the other, a composite that
/// witnessed another sort's equality was read as already having its own, so which specs it
/// witnessed decided whether its values had an equality — MEASURED, `W` with `entity w(n:
/// Int64)` and `provides PartialEq[T = Other, eq = W.oeq]` was derived nothing, and `eq(w(n:
/// 1), w(n: 2))` refused, "unresolved: PartialEq[T = W]"; writing `provides Eq[T = Other]`
/// beside it made `W` a `Hash` candidate (it "provides `Eq`"), and the forwarding from that
/// `Hash[T = W]` gave it the `Eq` and `PartialEq` the derivation had not.
pub(crate) fn sort_provides_for_itself(kb: &KnowledgeBase, carrier: Symbol, spec: Symbol) -> bool {
    let spec_canon = kb.canonical_sort_sym(spec);
    provides_rows_of_provider(kb, carrier).any(|row| {
        provision_is_own(kb, row.spec_base, carrier, &row.spec_view)
            && (kb.canonical_sort_sym(row.spec_base) == spec_canon
                || sort_provides(kb, row.spec_base, spec))
    })
}

/// WI-660/WI-672 — the spec-base targets of the `SortProvidesInfo` edges OUT of `node` (the
/// specs `node` directly provides). Uses the provider index's carrier direction (canonical
/// bucket + canonical exactness), so the transitive walk queries only the out-edges per hop
/// instead of re-extracting the whole edge table on every `sort_provides` call. (It fell
/// back to a scan of the whole relation while the index was dropped, until
/// WI-20261010-ANK4X; the index stands at every read now.)
///
/// WI-864 — CANONICAL IN, CANONICAL OUT, and both halves are a CONTRACT rather than a
/// convention. `node_canon` must already be `canonical_sort_sym`'d: the memo is keyed that
/// way, so a raw symbol whose canonical form differs would MISS the bucket and read as "no
/// provisions" — the WI-954 failure mode. The returned spec bases are canonical for the
/// same reason the input is: the sole caller compares them against a canonical `spec` and
/// recurses on them as the next `node_canon`.
///
/// The obligation is discharged at ONE place — [`sort_provides`], which canonicalizes both
/// ends once and then never leaves canonical space — and that is why this takes the
/// canonical symbol rather than canonicalizing defensively here: canonicalizing per hop is
/// exactly the cost this ticket removed.
///
/// AND IT IS ASSERTED, because the failure is SILENT and WRONG rather than loud. A raw
/// symbol whose canonical form differs misses the canonically-keyed bucket and comes back
/// `unwrap_or_default()` — "this carrier provides nothing" — which is not a refusal but a
/// wrong verdict, feeding `sort_provides_admissibly`, the dispatch carrier filter and
/// requires-coverage, so a conforming program is silently REFUSED. Exactly WI-954's mode.
/// The corpus cannot catch it today (every provides carrier is already its own canonical
/// form, which `provides_filing`'s own `debug_assert` asserts), so a second caller
/// added later is the hazard, and this turns it into a test-time panic instead.
pub(super) fn provides_out_edges(kb: &KnowledgeBase, node_canon: Symbol) -> SmallVec<[Symbol; 4]> {
    debug_assert_eq!(
        node_canon,
        kb.canonical_sort_sym(node_canon),
        "WI-864: `provides_out_edges` is keyed on the CANONICAL carrier; `{}` is not \
         canonical, so the bucket lookup would miss and answer `provides nothing`",
        kb.qualified_name_of(node_canon),
    );
    // WI-864 — the decoded bucket. Every filter a walk of the carrier's rows would apply
    // was discharged when the row was FILED (`is_fact`, a readable `sort_ref` whose
    // canonical form IS this key, a readable `spec` base), and a retracted row has been
    // taken out (WI-20261010-ANK4X) — so this is the bucket as it stands. The definition
    // it is held to is [`provides_out_edges_decoded`].
    carrier_edge_targets(kb, node_canon)
}

/// [`provides_out_edges`] DECODED, by a walk of the WHOLE relation: the canonical spec
/// base of each provision ROW ([`ProvidesRow`]) whose provider is `node_canon`, in
/// relation order — the definition the filed edges are that function computed once of.
/// It was the arm the walk took while the index was dropped; nothing takes it now but
/// the tests that hold the memo to it, and it reads no bucket so that they can.
#[cfg(test)]
pub(super) fn provides_out_edges_decoded(
    kb: &KnowledgeBase,
    node_canon: Symbol,
) -> SmallVec<[Symbol; 4]> {
    // CANONICAL out-edges: the sole caller compares them canonically and recurses on
    // them (where the recursion would canonicalize anyway), so canonicalizing at the
    // producer is the same relation with the conversion done once.
    provides_rows(kb)
        .filter(|row| kb.canonical_sort_sym(row.provider) == node_canon)
        .map(|row| kb.canonical_sort_sym(row.spec_base))
        .collect()
}

/// The canonical specs `carrier_canon` provides through one or more provides edges — what
/// [`sort_provides`] asks of the relation, for every spec at once: a walk of the edges out
/// of each sort reached ([`provides_out_edges`]), each sort expanded once, so a cyclic
/// `provides` declaration (a sort that transitively provides itself) ends it. Held per
/// carrier by the provider index ([`provides_reaches`]).
///
/// WI-864 — BOTH ENDS ARE CANONICAL, and so is everything the set holds: `sort_provides`
/// converts once at the entry and the walk stays in canonical space, so the set is asked by
/// raw `Symbol` equality rather than by `same_sort_canonical` (two `qualified_name_of` reads
/// and two `HashMap<String, _>` probes). The two are the same predicate —
/// `same_sort_canonical(a, b)` is `a == b || canonical(a) == canonical(b)`, and `a == b`
/// implies the right disjunct, so the relation IS canonical equality. WI-672 canonical: the
/// spec asked may be a `required_sort` (via `check_provider_requires` /
/// `check_requires_shadows`), but those are resolved (stdlib qualified; top-level user specs
/// self-consistent — see `entries_cover`), so canonical is exact.
pub(super) fn provides_reach_walk(kb: &KnowledgeBase, carrier_canon: Symbol) -> HashSet<Symbol> {
    let mut reached: HashSet<Symbol> = HashSet::new();
    let mut pending: SmallVec<[Symbol; 8]> = SmallVec::from_elem(carrier_canon, 1);
    while let Some(node) = pending.pop() {
        for dst_canon in provides_out_edges(kb, node) {
            if reached.insert(dst_canon) {
                pending.push(dst_canon);
            }
        }
    }
    reached
}

/// Check if a constructor's parent sort matches the declared type symbol.
fn constructor_matches_declared(
    kb: &KnowledgeBase,
    parent: Symbol,
    declared_type_sym: Symbol,
) -> bool {
    let declared_name = kb.local_name_of(declared_type_sym);
    let pn = kb.local_name_of(parent);
    pn == declared_name
        || pn
            .strip_suffix(declared_name)
            .is_some_and(|p| p.ends_with('.'))
        || declared_name
            .strip_suffix(pn)
            .is_some_and(|p| p.ends_with('.'))
}
