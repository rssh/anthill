//! WI-054 — unified `OperationInfo` lookup.
//!
//! Three callers used to walk `OperationInfo` facts independently:
//! `kb::typing::lookup_operation_info_full`,
//! `kb::typing::check_operation_bodies` (hand-inlined), and
//! `eval::eval::lookup_operation_body`. They each picked different
//! fields out of the same record. This module collapses the walk
//! into one helper that returns a complete `OpInfoRecord`; callers
//! then read whatever fields they need.

use std::rc::Rc;

use crate::eval::value::Value;
use crate::intern::Symbol;

use super::node_occurrence::NodeOccurrence;
use super::term::{Term, TermId, Var};
use super::term_view::{TermView, ViewHead, ViewItem};
use super::typing::list_to_vec;
use super::KnowledgeBase;
use super::RuleId;

/// Full `OperationInfo` view for one operation symbol.
///
/// WI-251 — the legacy `body: Option<TermId>` and `body_occ:
/// Option<OccurrenceId>` fields were removed. The body is now sourced
/// exclusively from `kb.op_body_node(op_sym)` as a value-typed
/// `Rc<NodeOccurrence>`. Consumers that need a body inspect
/// `body_node` directly.
#[derive(Debug, Clone)]
pub struct OpInfoRecord {
    pub op_sym: Symbol,
    /// Each entry: `(param_name_symbol, declared_type)`. WI-341 Stage A: the
    /// type is carrier-agnostic `Value` — a callback parameter whose arrow
    /// effect is `denoted`-bearing (`Modify[a]`) is a `Value::Node` arrow that
    /// cannot be a hash-consed `TermId`. A ground param type is a `Value::Term`.
    /// Read carrier-faithfully from the `OperationInfo` head (value fact when any
    /// param/effect is `Node`), never materialized back to a term.
    pub params: Vec<(Symbol, Value)>,
    /// WI-341: carrier-agnostic — a denoted-bearing return type (an op returning
    /// a `Modify`-carrying callback) is a `Value::Node`; ground returns are
    /// `Value::Term`. Read carrier-faithfully, never materialized to a term.
    pub return_type: Value,
    /// Effect labels, carrier-agnostic `Value`s read directly from the
    /// `OperationInfo` fact (WI-348). A ground label (`Error`) is a
    /// `Value::Term`; a `denoted`-bearing label (`Modify[c]`) is a `Value::Node`
    /// — the fact is then a *value fact* and these labels ride in its value
    /// effects list, not a side-table.
    pub effects: Vec<Value>,
    /// Operation-level type parameters, three families in this order: the ones
    /// `operation foo[A, B](...)` writes in its bracket, the ones the member sugar mints for
    /// a `Spec.Member` in the signature (WI-20261006-XQGEW), and the variables the signature
    /// writes in a parameter type (`via(b: Box[?t])`, WI-20260911-VNQTR, in the order they
    /// are first written). Each entry: `(name_symbol, the parameter's own logical
    /// variable)`. The typer matches call-site bindings against the bracket's
    /// ([`bracket_type_params`]) to seed its substitution; the name of a parameter of the
    /// other two families is a symbol of its own that reads as written and is no key's
    /// equal ([`KnowledgeBase::minted_param`]).
    ///
    /// WI-849: a `Var`, not the `TermId` of a `Term::Var` — the entries ARE
    /// variables (the loader mints each one via `fresh_var`, `kb/load.rs`
    /// `load_operation`), and the term spelling made every reader destructure
    /// `kb.get_term(tid)` back to a `Var` and SILENTLY DROP anything else. The
    /// var is the whole content: the `Symbol` is `vid.name()` on this side, and
    /// a reader that wants a term carrier re-allocs `Term::Var(v)`, which
    /// hash-conses to the identical `TermId` the loader built.
    ///
    /// Deliberately NOT `Value` / `ViewItem`: a variable is not a carrier, so
    /// carrier-neutrality buys nothing here — `Value::Var` would only re-admit
    /// carriers that cannot occur, and `ViewItem<'a>` borrows `kb`, which this
    /// record (cloned out of the [`OpSignature`] cache, then read under `&mut
    /// KnowledgeBase`) cannot hold.
    pub type_params: Vec<(Symbol, Var)>,
    /// Body NodeOccurrence read from `kb.op_bodies`. `None` when the
    /// operation is body-less (a spec op declaration).
    pub body_node: Option<Rc<NodeOccurrence>>,
    /// WI-347 — precondition clauses (the `requires` field). Each entry is one
    /// clause: a goal term, or a `conjunction(g1, …)` when the clause had several
    /// goals. **Includes** the auto-inferred `EffectsRuntime[Effects=E]` requires
    /// appended by the loader (WI-320); a consumer comparing user preconditions
    /// filters those out (see `check_override_refinement`). WI-366 B2:
    /// carrier-agnostic `Value` — a denoted-bearing precondition (`requires
    /// Modify[c]`) is a `Value::Node` that a hash-consed `TermId` can't hold; a
    /// ground clause is a `Value::Term`. Read carrier-faithfully, never
    /// materialized back to a term (mirrors `params`/`effects`).
    pub requires: Vec<Value>,
    /// WI-347 — postcondition clauses (the `ensures` field), same per-clause shape
    /// and carrier-agnostic `Value` as `requires` (WI-366 B2). No auto-inferred
    /// entries are mixed in.
    pub ensures: Vec<Value>,
    /// WI-087 — operation attributes: the `meta(key: value, ...)` term lowered
    /// from the operation's `meta_block`. `None` when the operation carries no
    /// attributes (an empty `meta()` reads back as `None`). Inspect with
    /// [`crate::kb::load::meta_has_flag`] / [`crate::kb::load::meta_value`].
    pub meta: Option<TermId>,
}

/// WI-656 — the body-INDEPENDENT half of an operation's `OperationInfo`: every
/// field of [`OpInfoRecord`] except the body node. Cached per operation in
/// [`crate::kb::KnowledgeBase`]'s `op_records` so `lookup_operation_info` is an
/// O(1) map hit instead of an O(N_ops) linear scan of the `OperationInfo` facts
/// (which, per operation-reference during inference, was quadratic). Load-stable:
/// the typer rewrites bodies, never signatures, so a cached copy never goes stale
/// within a load.
#[derive(Debug, Clone)]
pub struct OpSignature {
    pub params: Vec<(Symbol, Value)>,
    pub return_type: Value,
    pub effects: Vec<Value>,
    pub type_params: Vec<(Symbol, Var)>,
    pub requires: Vec<Value>,
    pub ensures: Vec<Value>,
    pub meta: Option<TermId>,
}

/// WI-656 — the unified per-operation record: an operation's cached
/// [`OpSignature`] and its (mutable) body node — and its parameter defaults, the typed
/// conjuncts of its contract and its contract as written — keyed by op symbol in
/// [`crate::kb::KnowledgeBase`]'s `op_records`. Replaces the former standalone
/// `op_bodies` map — the body now lives here beside the signature, so the typer's
/// signature lookup and body access are one O(1) hit. `signature` is `None` until
/// [`build_op_signatures`] populates it; `body` is `None` for a body-less spec op
/// and is written in place by `set_op_body_node` (the `@[simp]`-rewrite write-back),
/// so it is never a stale snapshot.
#[derive(Debug, Clone, Default)]
pub struct OperationRecord {
    pub signature: Option<OpSignature>,
    pub body: Option<Rc<NodeOccurrence>>,
    /// Proposal 069 §1.1 — each defaulted parameter's default, in declaration order: the
    /// parameter (its symbol in `signature.params`) and the default as the loader lowered
    /// it in the operation's scope, where an earlier parameter it names is that
    /// parameter's reference. A call that leaves the parameter out takes a copy, typed
    /// where the call is (`typing::complete_defaulted_arguments`). Empty for an operation
    /// that declares none.
    pub param_defaults: Vec<(Symbol, Rc<NodeOccurrence>)>,
    /// Each conjunct of the contract (`requires`, `ensures`) holding a comparison, as loaded
    /// (its term) and as typed in the operation's signature: the comparisons carry the member
    /// the typer gave them (`typing::type_contract_comparisons`), and a proof over the
    /// conjunct reads them there (`typing::clause_goal`). The clause in the signature stays
    /// as loaded, which every other reader reads.
    pub typed_contract: Vec<(crate::kb::term::TermId, Rc<NodeOccurrence>)>,
    /// WI-20261122-517Y5 — the contract as the declaration wrote it ([`OperationContract`]),
    /// recorded by the loader where it converts the clauses.
    ///
    /// So a body-less operation with no defaults has a record from its conversion on, where
    /// before the first was `build_op_signatures`' (in the typer). The readers that take a
    /// record's PRESENCE for "this names an operation" — `names_a_computation`, the reduction
    /// gate in `resolve.rs`, and the typer's `operation_application`, `is_operation_call`,
    /// `holds_an_operation_call`, `takes_dictionaries` — now answer for such an operation
    /// correctly from conversion on; before, it read as no operation in between. Measured
    /// 2026-11-22 with a probe at each of the six that panicked on a record holding nothing
    /// but its contract: no load of the workspace gate (12 564 tests) or of the generated
    /// families (8 168 programs) asked one of them about such an operation in between.
    pub contract: Option<OperationContract>,
}

/// WI-20261122-517Y5 — AN OPERATION'S CONTRACT AS WRITTEN: every `requires` and `ensures`
/// clause its declaration wrote, each with where it is written and its goals, and apart from
/// them the `requires` clauses the loader adds.
///
/// Why it is a record of its own. `OperationInfo.requires` / `.ensures` hold one `Value` per
/// clause, and a ground clause is a hash-consed term: it has no location, and two clauses
/// written alike are one term (`term_spans` is keyed by that term, first-write-wins across
/// files). The loader has each goal's parse node when it converts the clause, so it records
/// the site there; and it is the loader that appends its own clauses, so it says which those
/// are rather than leaving a reader to recognise them by their functor.
///
/// The clauses line up with `OperationInfo` BY POSITION, by construction, and a reader may
/// rely on it: `OperationInfo.requires` is each `requires[i].stored` in order, then each
/// `added_requires[j].stored`; `OperationInfo.ensures` is each `ensures[i].stored`. A
/// clause's index among the written clauses of its kind is its position in `requires` /
/// `ensures`. Pair by that position: two clauses written alike are one hash-consed term, so
/// a stored value names no clause by itself — it confirms a pairing, it does not make one.
///
/// Recorded for every declaration the loader converts, a derived member's included (an
/// entity's `eq` is loaded from the text its derivation writes, which writes no clause, so
/// its record is empty — measured).
///
/// The goals are the occurrences of the goals AS LOADED, each located at its own written
/// span ([`WrittenClause::goals`] says how far down). Read as the KB's own readers read a
/// stored conjunct (`value_as_occurrence` in the typer and the contract prover materializes
/// the same term the same way), so a reflect form written in a goal reads as they read it.
/// Not the typed form: the typer types only a conjunct that holds a comparison
/// ([`OperationRecord::typed_contract`]), and places every node of that copy at the
/// operation's declaration, so it has neither a node for every goal nor the goal's site.
#[derive(Debug, Clone, Default)]
pub struct OperationContract {
    pub requires: Vec<WrittenClause>,
    pub ensures: Vec<WrittenClause>,
    /// The loader's `requires` clauses, in the order `OperationInfo.requires` holds them
    /// after the written ones.
    pub added_requires: Vec<AddedClause>,
}

/// One `requires` or `ensures` clause as its declaration wrote it ([`OperationContract`]).
#[derive(Debug, Clone)]
pub struct WrittenClause {
    /// Where the clause is written: from the first byte of its first goal to the last byte
    /// of its last, each goal as written ([`crate::parse::ir::ContractGoal::written`]: its
    /// parentheses, and a named requirement slot's binder, `plus: Monoid[T]` (WI-840),
    /// included). The keyword is not part of it.
    pub site: crate::span::SourceSpan,
    /// The clause as `OperationInfo` holds it, at this clause's position there: its one
    /// goal, or `conjunction(g1, …, gn)` of its goals — the same `Value`.
    pub stored: Value,
    /// Its goals, in the order written — the conjunction split — each the occurrence of the
    /// goal as loaded, its root located at the goal's written span. Located TO THE GOAL, not
    /// below it: every node materialized from the goal's term is at that same span, and
    /// carries no owner. The one exception is a binding written through a type alias, which
    /// the goal holds on the loader's own occurrence of it — at the binding's span, owned by
    /// the operation. Never empty: the grammar writes a clause with at least one goal.
    pub goals: Vec<Rc<NodeOccurrence>>,
}

/// A `requires` clause the loader adds to an operation's own ([`OperationContract`]).
#[derive(Debug, Clone)]
pub struct AddedClause {
    /// The clause as `OperationInfo.requires` holds it.
    pub stored: Value,
    pub by: AddedBy,
}

/// Which rule of the loader added a `requires` clause ([`AddedClause`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AddedBy {
    /// WI-320 (proposal 045 §6): `EffectsRuntime[Effects = E]` for a free row variable `E`
    /// of the operation's effects.
    EffectsRow,
    /// WI-201: `Spec[Member = ?P]` for a bare `Spec.Member` written in the signature, `?P`
    /// the type parameter minted for it.
    BareSpecMember,
}

/// WI-398: every operation's `(symbol, params)` in ONE pass over the `OperationInfo`
/// facts. The signature-wellformedness check (a cyclic cross-parameter projection)
/// must cover EVERY operation — body-less free specs included — which the body-type-
/// check pass (`check_operation_bodies`, keyed off `op_bodies`/`SortInfo`) does not
/// reach. Carrier-agnostic, mirroring [`lookup_operation_info`]'s param decode.
pub fn all_operation_params(kb: &KnowledgeBase) -> Vec<(Symbol, Vec<(Symbol, Value)>)> {
    operation_info_fact_heads(kb)
        .into_iter()
        .map(|(op_sym, head)| (op_sym, extract_params(kb, head)))
        .collect()
}

/// WI-701: every operation's `(symbol, declared effect labels)` in ONE pass over the
/// `OperationInfo` facts — the effect-row twin of [`all_operation_params`]. Returns
/// ONE entry PER FACT, deliberately un-deduped by symbol: a spec op and its impl are
/// separate `OperationInfo` facts, each with its OWN declared row, and the
/// Branch×External co-occurrence gate (proposal 054 §"`Branch` and `External`") must
/// see every declared row — not just the first-fact-only [`lookup_operation_info`]
/// cache. Carrier-agnostic via [`effects_of_head`] (a `denoted`-bearing label rides
/// as a `Value::Node`, a ground one as a `Value::Term`).
pub fn all_operation_effects(kb: &KnowledgeBase) -> Vec<(Symbol, Vec<Value>)> {
    operation_info_fact_heads(kb)
        .into_iter()
        .map(|(op_sym, head)| (op_sym, effects_of_head(kb, head)))
        .collect()
}

/// WI-20260830-APWM3 — `(symbol, params, declared effects)` per `OperationInfo` FACT,
/// PAIRED. [`all_operation_params`] and [`all_operation_effects`] each walk the facts
/// alone, and a reader that needs both cannot zip them: they are keyed by SYMBOL and a
/// symbol may carry more than one fact (a spec op and its impl), so the pairing has to
/// happen at the fact. The Branch×External gate needs exactly this — it reads the row,
/// and reading a row written as a projection (`effects {llm.E}`) means eliminating it
/// against THAT fact's own parameter types.
pub fn all_operation_params_and_effects(
    kb: &KnowledgeBase,
) -> Vec<(Symbol, Vec<(Symbol, Value)>, Vec<Value>)> {
    operation_info_fact_heads(kb)
        .into_iter()
        .map(|(op_sym, head)| {
            (
                op_sym,
                extract_params(kb, head),
                effects_of_head(kb, head),
            )
        })
        .collect()
}

/// WI-20260823-TR8CF — `(symbol, params, return type, declared effects)` per
/// `OperationInfo` FACT, paired at the fact for [`all_operation_params_and_effects`]'s
/// reason: a `Modify[result]` is judged against THAT fact's return type, not the
/// first-fact cache a symbol's [`OpSignature`] holds. The return type is `None` for a
/// head that lacks one (malformed).
#[allow(clippy::type_complexity)]
pub fn all_operation_signature_facts(
    kb: &KnowledgeBase,
) -> Vec<(Symbol, Vec<(Symbol, Value)>, Option<Value>, Vec<Value>)> {
    operation_info_fact_heads(kb)
        .into_iter()
        .map(|(op_sym, head)| {
            (
                op_sym,
                extract_params(kb, head),
                head_field_value(kb, head, "return_type"),
                effects_of_head(kb, head),
            )
        })
        .collect()
}

/// One `OperationInfo` fact's own contract clauses, as [`all_operation_contract_clauses`]
/// reads them.
pub struct OperationContractClauses {
    /// The fact.
    pub rid: RuleId,
    /// The operation it declares.
    pub op: Symbol,
    /// Its `requires` clause list, as stored: a multi-goal clause is one `conjunction(…)`.
    pub requires: Vec<Value>,
    /// Its `ensures` clause list, likewise.
    pub ensures: Vec<Value>,
}

/// WI-20260831-V25N3 — every operation's own `requires` / `ensures` clauses. The
/// contract-clause twin of [`all_operation_params_and_effects`], and ONE ENTRY PER FACT
/// for that function's reason: a spec op and its impl are separate facts, each with its
/// OWN clause list. A fact with neither list is left out.
///
/// The AUTO-INFERRED `EffectsRuntime[Effects = E]` clauses WI-320 appends ride in this
/// list too and are NOT filtered out — filtering them would mean re-deriving which
/// clauses the loader synthesized, a second answer to a settled question. A consumer
/// that must tell them apart does what `check_override_refinement` does.
pub fn all_operation_contract_clauses(kb: &KnowledgeBase) -> Vec<OperationContractClauses> {
    let mut out = Vec::new();
    for (rid, op, head) in operation_info_fact_rows(kb) {
        let requires = clause_list_field(kb, head, "requires");
        let ensures = clause_list_field(kb, head, "ensures");
        if !requires.is_empty() || !ensures.is_empty() {
            out.push(OperationContractClauses {
                rid,
                op,
                requires,
                ensures,
            });
        }
    }
    out
}

/// `(op_sym, &head)` for every `OperationInfo` FACT — the shared walk behind
/// [`all_operation_params`] / [`all_operation_effects`]. ONE entry PER FACT (a spec op
/// and its impl are separate facts, each with its own signature); each `&Value` head
/// borrows `kb`. A fact whose head carries no resolvable `name` ref is skipped.
/// Every operation an `OperationInfo` fact declares, once each — the population of a pass that
/// must see every declared operation, which the records cache (`KnowledgeBase::op_records`) is
/// not until its signatures are built: in a load that holds the standard library and a program at
/// once it lacked `PartialEq.eq` when `typing::record_members_that_supply_nothing` ran
/// (WI-20261020-NNQ1S, MEASURED under the fresh-load recipe).
pub(crate) fn all_operation_symbols(kb: &KnowledgeBase) -> Vec<Symbol> {
    let mut seen = std::collections::HashSet::new();
    operation_info_fact_heads(kb)
        .into_iter()
        .filter_map(|(op, _)| seen.insert(op).then_some(op))
        .collect()
}

fn operation_info_fact_heads(kb: &KnowledgeBase) -> Vec<(Symbol, &Value)> {
    operation_info_fact_rows(kb)
        .into_iter()
        .map(|(_, op_sym, head)| (op_sym, head))
        .collect()
}

/// [`operation_info_fact_heads`] with each fact's own `RuleId` — for a reader whose
/// question is per-FACT and crosses loads, so it needs an identity for the row rather
/// than for the operation. WI-20260831-V25N3's written-row-label walk is the one: it
/// claims each fact once per KB so a `load_all` into a live KB does not re-report an earlier
/// batch's clause, and the loader drops that claim when it re-presents the fact
/// (`KnowledgeBase::note_metadata_fact_presented`) so a re-presented file is refused
/// again.
fn operation_info_fact_rows(kb: &KnowledgeBase) -> Vec<(RuleId, Symbol, &Value)> {
    let Some(op_info_sym) = kb.try_resolve_symbol("anthill.reflect.OperationInfo") else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for rid in kb.rules_by_functor(op_info_sym) {
        if !kb.is_fact(rid) {
            continue;
        }
        let head = kb.rule_head_value(rid);
        let Some(op_sym) = head_name_ref(kb, head) else {
            continue;
        };
        out.push((rid, op_sym, head));
    }
    out
}

/// WI-1049 — HOW MANY `OperationInfo` FACTS CARRY EACH OPERATION SYMBOL, in one
/// walk. An operation IS its qualified name (one name in one scope is one symbol,
/// WI-926), so more than one fact per symbol means every signature reader —
/// [`lookup_operation_info`], [`declared_arity`], [`build_op_signatures`] — answers
/// from whichever fact the walk reaches FIRST.
///
/// NOT A DUPLICATE-DECLARATION VERDICT, and the distinction is measured, not
/// cautionary: `load_all` into a live KB re-presents already-loaded files, and every
/// type-parameter-bearing operation then banks a SECOND fact — `load_operation`
/// mints a `fresh_var` per declared type parameter, so the re-emitted head cannot
/// hash-cons to the first. One clean re-load, two facts, one declaration.
/// `load::check_duplicate_operation_declarations` counts DECLARATIONS
/// and carries this number only as corroboration in its message.
///
/// Un-deduped by symbol is exactly the point, so this is NOT
/// [`all_operation_effects`]' "one row per fact" in another spelling — that one
/// wants every row, this one wants the COUNT of rows per name.
pub fn operation_info_fact_counts(kb: &KnowledgeBase) -> std::collections::HashMap<Symbol, usize> {
    let mut counts = std::collections::HashMap::new();
    for (op_sym, _) in operation_info_fact_heads(kb) {
        *counts.entry(op_sym).or_insert(0) += 1;
    }
    counts
}

/// WI-20260912-1QVWA — THE `OperationInfo` FACTS THAT CAN CARRY `name = op_sym`: the
/// [`crate::kb::KnowledgeBase::op_info_index`] bucket when that index is built, else every
/// `OperationInfo` fact in the KB. Live facts only, in `rules_by_functor` order, so a
/// keyed reader's loop body is identical on both arms — the index arm simply hands it a
/// handful of rids instead of all of them. The caller still re-reads each fact's `name`,
/// because the fallback arm returns the facts under EVERY name; that is
/// [`crate::kb::typing::SymbolKeyedFactIndex::rids_or_scan`]' discipline, and this is its
/// allocation-free twin (the speculative probes in [`operation_is_declared`] are the
/// reason — WI-1092 removed a per-probe `Vec` from that path and this must not put one
/// back).
///
/// THE MISS IS WHAT IT IS FOR. A keyed reader that finds nothing used to walk every
/// `OperationInfo` fact to establish that, and the symbols it finds nothing for — entity
/// constructors above all — are the bulk of what the typer asks about.
///
/// `is_rule_alive` on BOTH arms, for `rids_or_scan`' reason: a bucket is frozen at build
/// time while `rules_by_functor` filters at query time, and `is_fact` reads a retracted
/// slot as happily as a live one, so without this filter a retracted declaration would be
/// SERVED from the index and dropped by the scan — the two arms disagreeing for one input,
/// which is the invariant the whole index rests on.
pub(crate) fn op_info_fact_rids(
    kb: &KnowledgeBase,
    op_sym: Symbol,
) -> impl Iterator<Item = RuleId> + '_ {
    let bucket: &[RuleId] = kb.op_info_index.as_ref().map_or(&[], |ix| ix.get(op_sym));
    // Resolving the functor's qualified name is itself a per-call string lookup, so the
    // index arm does not pay it; with no index there is nothing to scan without it.
    let scan = if kb.op_info_index.is_some() {
        None
    } else {
        kb.try_resolve_symbol("anthill.reflect.OperationInfo")
    };
    bucket
        .iter()
        .copied()
        .chain(
            scan.into_iter()
                .flat_map(move |sym| kb.rules_by_functor_iter(sym)),
        )
        .filter(move |rid| kb.is_rule_alive(*rid) && kb.is_fact(*rid))
}

/// Walk `OperationInfo` facts, returning the record for `op_sym` if
/// any. None means no OperationInfo fact carries `name = op_sym`.
///
/// WI-348: carrier-agnostic. The head may be a hash-consed `Term::Fn`
/// (`Value::Term`) or — for an op with a `denoted`-bearing effect (`Modify[c]`)
/// — a `Value::Entity` *value fact* carrying a value effects list. Every field
/// is read through the head's [`TermView`], so both carriers funnel through one
/// walk; the effects field decodes to `Vec<Value>` (term list → `Value::Term`s,
/// value list → its elements verbatim, preserving `Value::Node` identity).
pub fn lookup_operation_info(kb: &KnowledgeBase, op_sym: Symbol) -> Option<OpInfoRecord> {
    // The body is read from the operation's record on either tier — mutated in place by
    // `set_op_body_node`, so never a stale snapshot.
    with_op_signature(kb, op_sym, |sig| {
        op_info_from_signature(op_sym, sig, kb.op_body_node(op_sym).cloned())
    })
}

/// WI-904 — `read` applied to `op_sym`'s declared signature, BY REFERENCE where it is
/// cached; `None` when no `OperationInfo` fact carries `name = op_sym`, or when the first
/// one that does is malformed (no `return_type`).
///
/// THE ONE OWNER of the two tiers, for every reader of a signature:
/// [`lookup_operation_info`] is built on it, and so are the readers that need a field or
/// two — [`declared_arity`], [`declared_type_param_var`], `typing::is_macro` — which used
/// to copy the tiers by hand to avoid building an [`OpInfoRecord`], whose construction
/// clones every per-field `Vec`. A reader built here cannot read another signature than
/// the typer's.
pub(crate) fn with_op_signature<R>(
    kb: &KnowledgeBase,
    op_sym: Symbol,
    read: impl FnOnce(&OpSignature) -> R,
) -> Option<R> {
    // WI-656 fast path: the operation's signature is cached in its record (built
    // once by `build_op_signatures`), so this is an O(1) map hit rather than an
    // O(N_ops) scan of every `OperationInfo` fact.
    if let Some(sig) = kb.op_record(op_sym).and_then(|r| r.signature.as_ref()) {
        return Some(read(sig));
    }
    // Fallback: the fact read. Taken by any lookup that runs BEFORE
    // `build_op_signatures` — the eq-dispatch-table build (`load.rs`'s
    // `build_eq_dispatch_index`, which runs before `type_check_sorts`), when no record
    // holds a signature yet (a converted operation's record holds its contract and, where
    // written, its body and defaults — WI-20261122-517Y5) — or on a KB that never
    // type-checks. NOT
    // the const-purity gate, which this comment used to name beside it: that one runs
    // AFTER the type-check (`check_const_purity`, well below `type_check_sorts` in
    // `load_phase_inner`), so both tiers are populated by the time it asks. The example
    // was wrong before WI-656 indexed anything and stayed wrong (`/code-review`).
    //
    // IT IS ALSO EVERY MISS, which is what this comment used to deny. It said
    // "post-typecheck callers (the typer, then eval / reflect / codegen) hit the fast
    // path above", and the typer does not: the record above is keyed per OPERATION, so a
    // question about a symbol that is NOT one reaches here by construction, and those
    // questions are the majority. MEASURED on a debug stdlib load (WI-20260912-1QVWA):
    // 1790 of 3363 calls took this path and 1712 of those answered `None` — 189 ms of the
    // call's 198 ms. Entity constructors are the population; `constrain_application` asks
    // the operation table first and `kb.entity_field_types` second.
    //
    // Ground truth — behaviour-identical to the pre-WI-656 code, only slower — so the
    // index is a pure accelerator, never a correctness change. (WI-1082's elaboration of
    // an elided self slot was the one exception, a rewrite of the CACHED signature; it
    // went with the tie at proposal 070's stage (e), and the two tiers answer alike again.)
    //
    // WI-20260912-1QVWA — the "scan" is [`op_info_fact_rids`], which is this symbol's
    // INDEX BUCKET once `build_op_signatures` has run and the full walk before that. The
    // per-fact `name` re-read below stays either way: on the pre-index arm it IS the
    // filter, on the bucket arm it is what keeps the two arms' answers identical.
    for rid in op_info_fact_rids(kb, op_sym) {
        let head = kb.rule_head_value(rid);
        if head_name_ref(kb, head) != Some(op_sym) {
            continue;
        }
        return extract_signature_from_head(kb, head).map(|sig| read(&sig));
    }
    None
}

/// WI-818 (review): does `op_sym` have a DECLARED signature — an `OperationInfo`
/// fact / cached record — without materializing the full [`OpInfoRecord`]
/// (whose construction clones every per-field Vec)? The dispatch fall-through
/// needs only PRESENCE to pick its error variant, and it sits on a path the
/// resolver bridge probes speculatively per candidate and residualizes, where
/// a full record build per probe is pure waste. Same two tiers as
/// [`lookup_operation_info`]: the WI-656 record fast path, then the
/// pre-`build_op_signatures` fact scan.
pub fn operation_is_declared(kb: &KnowledgeBase, op_sym: Symbol) -> bool {
    if let Some(rec) = kb.op_record(op_sym) {
        if rec.signature.is_some() {
            return true;
        }
    }
    // WI-1092: an ITERATOR, never a snapshot — this tier walks every `OperationInfo` fact
    // in the KB and `any` stops at the first match, so materializing the whole list
    // first was a per-probe allocation the scan never needed. WI-20260912-1QVWA keeps that
    // property and removes the walk: [`op_info_fact_rids`] yields this symbol's index
    // bucket once the index is built, so the PROBE THAT FINDS NOTHING — which is what this
    // is called for — stops after zero facts instead of after every fact in the KB.
    op_info_fact_rids(kb, op_sym)
        .any(|rid| head_name_ref(kb, kb.rule_head_value(rid)) == Some(op_sym))
}

/// WI-1092 — is `sym` an operation that is DECLARED and NOWHERE DEFINED? A
/// signature, and none of the four things that could answer a call to it: a clause
/// indexed under it (SLD proves it), a runnable body or an interpreter host mapping
/// (eval runs it — `typing::op_is_interpretable`), or a resolver builtin (which
/// decides the goal before any clause is consulted, spec §5.3).
///
/// The question is "is there ANY definition", so it must not be answered by any one
/// of those readers alone: `op_is_interpretable` is the eval half and is also the
/// supplier filter's (`spec_op_suppliers_for_carrier`) — widening THAT to count
/// clauses would change which members a carrier is read as implementing, which is a
/// different question with different callers. This one composes it instead.
///
/// DECLARED is load-bearing, not decoration. An undeclared symbol with no clauses is
/// the EMPTY RELATION and refutes under the closed-world reading — that is ordinary
/// SLD, and `resolve.rs`'s `no_such_pred` / `myeq0` unit tests pin it. A declared
/// operation makes a promise a name alone does not: something implements this. When
/// nothing does, the call is unrunnable (WI-818's `OperationBodyMissing`), never
/// false.
///
/// ORDERED CHEAPEST-FIRST, and [`operation_is_declared`] is last for the reason its
/// own doc gives: without an `OperationInfo` record it scans every such fact in the
/// KB. Its caller keeps the same discipline one level up — `prove_rule_predicate`
/// asks this only where the search came back EMPTY, never before it, so a proved
/// compare on the per-dispatch `eq` path pays nothing.
/// WI-861 (found by review) — THE EXECUTABLE READER, NOT THE INTERPRETABLE ONE, and the
/// difference is a whole host backend. `op_is_interpretable`'s mapping leg is
/// `is_interpreter_mapped_op` (rust only, WI-886), so composing it here answered "declared
/// and nowhere defined" for an operation implemented by a cpp `operation_map` entry — and
/// `prove_rule_predicate` then returned `Undefined` where the same program built for rust
/// returns `Refuted`. One goal, two answers, decided by which backend loaded it.
///
/// TWO EXISTING DOCS ALREADY LEGISLATED IT and the code disagreed with both:
/// [`crate::kb::resolve::PredicateProof::Undefined`] defines its class as "no runnable
/// body and no host mapping" — program-wide — and [`crate::kb::typing::op_is_executable`]
/// says a question of this kind "must not change answer with the host backend". That
/// function IS `is_builtin || is_host_mapped_op || op_has_runnable_body`, so asking it
/// replaces both legs above and drops the divergence rather than patching around it.
///
/// The DIRECTION is the one the docs give: a cpp mapping IS a definition, so the promise
/// "something implements this" is kept and the goal refutes under the closed-world reading
/// exactly as it does for a rust mapping. What this runtime can RUN is a different
/// question with a different reader, and eval already asks it (`op_is_interpretable`, at
/// the supplier filter and the override gate).
pub fn declared_op_with_no_definition(kb: &KnowledgeBase, sym: Symbol) -> bool {
    !kb.has_clauses_under(sym)
        && !crate::kb::typing::op_is_executable(kb, sym)
        && operation_is_declared(kb, sym)
}

/// WI-943 — the canonical logical variable `op_sym` DECLARES IN ITS BRACKET for the
/// type parameter whose short name is `short`, or `None` when its bracket declares no
/// such parameter.
///
/// NOT WHAT [`crate::kb::KnowledgeBase::canonical_type_param_var`] ANSWERS, and WI-954
/// kept this alive after publishing that map because the two answer different
/// questions. The map is keyed by the parameter's own SYMBOL and says what a written
/// occurrence denotes; this is keyed by the OPERATION and says whether that operation's
/// BRACKET is what declared it. A symbol registered as both `Sort` and `Operation`
/// (`define` accumulates categories, WI-926) owns ONE `ScopeId`, so the sort body's
/// `sort T = ?` and the operation's `[T]` land in the same scope and no scope read can
/// tell them apart — `OperationInfo.type_params` can, because it is the operation's own
/// declaration list. WI-402's existential carrier is the same distinction seen from the
/// other side: it is `add_type_param`'d into the op scope but is NOT a bracket
/// parameter, and this answers `None` for it.
///
/// Its one caller is `typing`'s `ground_rigid_projection_if_concrete`, whose WI-383
/// split ("only an OPERATION-type-param projection grounds here") is exactly the
/// bracket/not-bracket question.
///
/// Keyed by SHORT NAME because that is how the loader interns each entry's `Symbol`
/// (`kb.intern("T")`), not as the op-scoped `<ns>.<op>.T` local a body reference
/// resolves to — the same two keyings WI-708 bridges in the other direction
/// (`op_scoped_type_param_symbol`).
///
/// [`declared_arity`]'s sibling in shape: read through [`with_op_signature`], for the
/// same reason — reading one variable should not build an [`OpInfoRecord`] on the path
/// that already has the answer cached.
///
/// WI-20261006-XQGEW — a member's parameter is in that list and is NOT the bracket's
/// ([`bracket_type_params`]): `operation mk(x: X.C, k: C.K) -> C ensures KVStore[C]` has
/// one named `C`, and this answered it for the existential carrier `C`.
pub fn declared_type_param_var(kb: &KnowledgeBase, op_sym: Symbol, short: &str) -> Option<Var> {
    let pick = |tps: &[(Symbol, Var)]| -> Option<Var> {
        bracket_type_params(kb, tps)
            .find(|(n, _)| kb.local_name_of(*n) == short)
            .map(|(_, v)| v)
    };
    with_op_signature(kb, op_sym, |sig| pick(&sig.type_params)).flatten()
}

/// WI-20261006-XQGEW — of the type parameters an operation's record lists, the ones its
/// declaration WRITES IN ITS BRACKET: every entry but a member's and a variable's.
///
/// `OperationInfo.type_params` holds three families, in this order: the parameters the
/// bracket declares, the ones the member sugar mints for `Spec.Member` in the signature,
/// and the variables the signature writes in a parameter type (`via(b: Box[?t])`,
/// WI-20260911-VNQTR) — `load`'s `load_operation`, §5.4. The second and third have no
/// name a bracket could write, and each is told from the first by its own, a symbol
/// minted for it alone ([`KnowledgeBase::minted_param`]).
///
/// THE ONE OWNER of the split, for the two readers that ask "did the bracket declare
/// it": what a call's bracket may bind (`typing`'s `call_bracket_scopes`), and
/// [`declared_type_param_var`]. Named after the bare member and listed with the rest, a
/// member's parameter was a bracket target ahead of the enclosing sort's own parameter of
/// that name — see `call_bracket_scopes` for what that cost.
pub(crate) fn bracket_type_params<'a>(
    kb: &'a KnowledgeBase,
    type_params: &'a [(Symbol, Var)],
) -> impl Iterator<Item = (Symbol, Var)> + 'a {
    type_params
        .iter()
        .copied()
        .filter(|(name, _)| kb.minted_param(*name).is_none())
}

/// WI-20260902-CZJ2N — is `sym` an OPERATION taking no arguments, i.e. a name whose
/// bare spelling IS a call?
///
/// THE ONE OWNER of that question, because three producers ask it and they must agree
/// on one node shape: the rule-body occurrence builder
/// (`load::Loader::nullary_op_call_or_ref`), the `@[simp]` RHS substituter
/// (`simp_rewrite::subst_visit`) and the macro-RHS head reader
/// (`simp_rewrite::macro_expanded_rhs_head`). Each of them used to tell a nullary CALL
/// from a bare NAME by the stored shape — `Fn{f, [], []}` versus `Ref(f)` — and that
/// shape is gone: the two spellings are one term. What remains is the DECLARATION, and
/// this is it.
///
/// It is deliberately NOT `has_kind(Operation)`: an operation of arity > 0 named bare is
/// an eta reference (§5.4), not a call, and folding the two would turn `map(f)` into a
/// call to `f`.
pub fn is_nullary_operation(kb: &KnowledgeBase, sym: Symbol) -> bool {
    declared_arity(kb, sym) == Some(0)
}

/// WI-886 — how many parameters does `op_sym` DECLARE? [`operation_is_declared`]'s
/// sibling, read through [`with_op_signature`] for the reason that function gives —
/// reading one number should not build an [`OpInfoRecord`], whose construction clones
/// every per-field `Vec` to be dropped immediately.
///
/// ONE OWNER for a question two host backends ask of the same mappings. The rust
/// runtime checks a registered `host_fn`'s arity against this at
/// `register_operation_mappings` (`eval/builtins.rs`), and cpp-gen checks an
/// expression template's `$N` slots against it at `HostOpTable::from_kb`. Before this
/// the two were written separately and could not share: the cheap path is
/// `kb.op_record`, which is `pub(crate)`, so a backend crate could only reach
/// `lookup_operation_info` — the very call the rust side documents itself as avoiding.
pub fn declared_arity(kb: &KnowledgeBase, op_sym: Symbol) -> Option<usize> {
    with_op_signature(kb, op_sym, |sig| sig.params.len())
}

/// WI-656 — decode the body-independent [`OpSignature`] from an `OperationInfo`
/// fact head. The SINGLE field-decode, shared by [`lookup_operation_info`]'s
/// fallback and [`build_op_signatures`], so a cached signature and a scanned one
/// can never disagree. `None` when the head lacks a `return_type` (malformed —
/// the pre-WI-656 code likewise bailed the whole lookup on a missing `return_type`).
fn extract_signature_from_head(kb: &KnowledgeBase, head: &Value) -> Option<OpSignature> {
    let type_params = extract_type_params(kb, head);
    signature_from_head_with_type_params(kb, head, type_params)
}

/// [`extract_signature_from_head`] with the `type_params` already decoded — for
/// [`build_op_signatures`], which needs BOTH halves of that decode (the usable
/// parameters and the offenders to report) and must not walk the list twice to get
/// them. `head_field` is not free: it resolves every named key to a `&str` and string-
/// compares, per field, per operation, on every type-check.
fn signature_from_head_with_type_params(
    kb: &KnowledgeBase,
    head: &Value,
    type_params: Vec<(Symbol, Var)>,
) -> Option<OpSignature> {
    let return_type = head_field_value(kb, head, "return_type")?;
    let effects = effects_of_head(kb, head);
    let params = extract_params(kb, head);
    let requires = clause_list_field(kb, head, "requires");
    let ensures = clause_list_field(kb, head, "ensures");
    // WI-087: an empty `meta()` (the no-attributes case) reports as `None`.
    let meta = head_field_term(kb, head, "meta").filter(|t| meta_term_nonempty(kb, *t));
    Some(OpSignature {
        params,
        return_type,
        effects,
        type_params,
        requires,
        ensures,
        meta,
    })
}

/// WI-656 — assemble the public [`OpInfoRecord`] from a cached [`OpSignature`]
/// plus the operation's (freshly read) body node, so a `@[simp]`-rewritten body is
/// always seen. The signature fields are cloned out of the cache.
fn op_info_from_signature(
    op_sym: Symbol,
    sig: &OpSignature,
    body_node: Option<Rc<NodeOccurrence>>,
) -> OpInfoRecord {
    OpInfoRecord {
        op_sym,
        params: sig.params.clone(),
        return_type: sig.return_type.clone(),
        effects: sig.effects.clone(),
        type_params: sig.type_params.clone(),
        body_node,
        requires: sig.requires.clone(),
        ensures: sig.ensures.clone(),
        meta: sig.meta,
    }
}

/// WI-656 — populate every operation's cached [`OpSignature`] in `kb.op_records`
/// in ONE pass over the `OperationInfo` facts, collapsing what was an O(N_ops)
/// scan per `lookup_operation_info` call — quadratic across the typer's per-node
/// lookups — into O(N_ops) once. Cheap; run at the start of type-checking, by when
/// every `OperationInfo` fact is asserted. The body node in each record is untouched.
///
/// Mirrors the fallback scan EXACTLY, so the fast path stays a pure accelerator:
/// only the FIRST `OperationInfo` fact per name is consulted (`seen`), well-formed
/// or not. When that first fact is malformed — no `return_type`, so
/// [`extract_signature_from_head`] is `None` — NOTHING is cached; the fast path
/// then misses and the fallback re-derives the same `None` from that first fact.
/// Caching a *later* well-formed fact instead would flip the op from unresolved to
/// resolved, diverging from the scan (a `/code-review`-flagged latent case — no
/// loader emits a `return_type`-less head today). A re-run OVERWRITES each op's
/// signature from its current first fact, so a re-typecheck after a signature change
/// refreshes (a retracted op's entry would persist, but nothing mutates
/// `OperationInfo` post-load).
///
/// WI-849 — RETURNS the `type_params` entries that are not logical variables, as
/// `(op symbol, the offending value)`, for the caller to RENDER and report. It travels
/// unrendered because this site has no printer, and as a carrier-agnostic `Value`
/// because a value-fact head's bad entry has no `TermId` to travel as (review). Carried out of THIS pass
/// rather than found by a second sweep: this one already visits every fact and decodes
/// every `type_params` list, and it defines WHICH fact each operation is read from —
/// so the report covers exactly the facts the system consults, no more (a shadowed
/// duplicate is not read, so its contents are not diagnosed) and no less.
#[must_use = "the malformed type-param entries must be reported, not dropped"]
pub fn build_op_signatures(kb: &mut KnowledgeBase) -> Vec<(Symbol, Value)> {
    let Some(op_info_sym) = kb.try_resolve_symbol("anthill.reflect.OperationInfo") else {
        return Vec::new();
    };
    // Collect under the immutable borrow, then insert — the head decode reads
    // `&kb` while the record insert needs `&mut kb`. `seen` keeps only the FIRST
    // fact per op, so a later duplicate the scan would never reach is ignored.
    let mut seen: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
    let mut sigs: Vec<(Symbol, OpSignature)> = Vec::new();
    let mut malformed: Vec<(Symbol, Value)> = Vec::new();
    // WI-20260912-1QVWA — the `name`-keyed bucket map, filled from THIS walk. Every fact
    // per name, in this order, and BEFORE the `seen` de-duplication below: the index must
    // answer what the un-indexed scan answered, and that scan saw a name's second fact
    // whenever the first was malformed. `seen` is about which fact a SIGNATURE is read
    // from, a different question.
    let mut index = crate::kb::typing::SymbolKeyedFactIndex::default();
    for rid in kb.rules_by_functor(op_info_sym) {
        if !kb.is_fact(rid) {
            continue;
        }
        let head = kb.rule_head_value(rid);
        let Some(op_sym) = head_name_ref(kb, head) else {
            // Faithful, not a silent skip: a head with no resolvable `name` ref is
            // `continue`d by every keyed reader of these facts too, so a bucket entry for
            // it could never be looked up under any symbol.
            continue;
        };
        index.insert(op_sym, rid);
        if !seen.insert(op_sym) {
            continue;
        }
        // ONE decode, both halves: the usable parameters go into the cached signature,
        // the offenders out to the caller to render and report. Splitting here rather
        // than in a helper keeps the decode's shape honest — `type_param_entries` takes
        // the list's `TermId` and hands back, per element, either the decoded parameter
        // or that element's `TermId` unchanged; there is nothing to convert an
        // undecodable entry INTO, so it passes through as the handle it arrived as.
        let mut type_params = Vec::new();
        for entry in type_param_entries(kb, head) {
            match entry {
                Ok(p) => type_params.push(p),
                Err(bad) => malformed.push((op_sym, bad)),
            }
        }
        // A malformed first fact caches nothing (signature stays `None`) — the
        // fallback then reproduces the same `None`, so the paths agree.
        if let Some(sig) = signature_from_head_with_type_params(kb, head, type_params) {
            sigs.push((op_sym, sig));
        }
    }
    for (op_sym, sig) in sigs {
        kb.op_records.entry(op_sym).or_default().signature = Some(sig);
    }
    // WI-20260912-1QVWA — published only now, after the walk that filled it, so no reader
    // can see a half-built bucket map. A re-run REPLACES it wholesale, which is what a
    // `load_all` into a live KB needs (the same re-runnability the signature cache above
    // relies on).
    kb.op_info_index = Some(index);
    malformed
}

/// Does `op`'s declaration carry the `@[host_implemented]` claim? One operation's
/// question, where [`host_implemented_operations`] answers every operation's. Read by a
/// check that would otherwise diagnose a second time the absence
/// `load::check_host_implemented_claims` reports: who OWES an implementation
/// (`typing::host_implements`), and whether a call of the operation has something to run
/// (`load::operation_route`, at a call).
pub(crate) fn declares_host_implemented(kb: &KnowledgeBase, op: Symbol) -> bool {
    lookup_operation_info(kb, op).is_some_and(|rec| {
        crate::kb::load::meta_has_flag(kb, rec.meta, crate::kb::load::HOST_IMPLEMENTED_ATTR)
    })
}

/// WI-20260922-BRT4Y — every operation whose declaration carries the
/// `@[host_implemented]` attribute ([`crate::kb::load::HOST_IMPLEMENTED_ATTR`]), keyed
/// by CANONICAL symbol, in one walk over the `OperationInfo` facts.
///
/// A value the load check computes and drops, NOT an index on the KB, and that is the
/// ticket's point (b). The attribute is the CLAIM, a binding block's `operation_map` is
/// the EVIDENCE, and the one reader allowed to consult the claim is the check that holds
/// the two together (`load::check_host_implemented_claims`). Every "is this operation
/// host-backed?" question keeps asking the evidence — `is_host_mapped_op` /
/// `is_interpreter_mapped_op` — and a cached claim set would be a second reader that can
/// disagree with them, which is the failure this codebase keeps writing comments about.
///
/// The `meta` field is read the way [`build_op_signatures`] reads it
/// (`head_field_term`), so the marker checked here is the one `OperationInfo.meta` and
/// its reflect readers see. EVERY fact rather than the first per name: a re-presented
/// file banks a second fact for a type-parameterized operation (see
/// [`operation_info_fact_counts`]), and both carry the same block.
pub(crate) fn host_implemented_operations(
    kb: &KnowledgeBase,
) -> std::collections::HashSet<Symbol> {
    operation_info_fact_heads(kb)
        .into_iter()
        .filter(|(_, head)| {
            crate::kb::load::meta_has_flag(
                kb,
                head_field_term(kb, head, "meta"),
                crate::kb::load::HOST_IMPLEMENTED_ATTR,
            )
        })
        .map(|(op_sym, _)| kb.canonical_sym(op_sym))
        .collect()
}

/// WI-087: a `meta(...)` term carries attributes iff it has at least one named
/// arg. An empty `meta()` (the no-attributes default the loader always emits)
/// reports as having none, so `OpInfoRecord::meta` is `None` for it.
fn meta_term_nonempty(kb: &KnowledgeBase, meta_tid: TermId) -> bool {
    matches!(kb.get_term(meta_tid), Term::Fn { named_args, .. } if !named_args.is_empty())
}

/// Find a named field of a carrier-agnostic head, by short name. Both `Term`
/// and `Value` carriers expose their named args through `TermView`.
fn head_field<'a>(kb: &'a KnowledgeBase, head: &'a Value, key: &str) -> Option<ViewItem<'a>> {
    // A hash-consed head is read where it is stored, nothing built: the provision
    // relation alone is decoded 155 000 times in a stdlib load, a field at a time.
    if let Value::Term { id, .. } = head {
        let Term::Fn { named_args, .. } = kb.get_term(*id) else {
            return None;
        };
        return named_args
            .iter()
            .find(|(s, _)| kb.local_name_of(*s) == key)
            .map(|(_, t)| ViewItem::Term(*t));
    }
    head.named_keys(kb)
        .into_iter()
        .find(|s| kb.local_name_of(*s) == key)
        .and_then(|sym| head.named_arg(kb, sym))
}

/// A named field as a ground `TermId`, when it is one (every `OperationInfo`
/// field except `effects` is ground regardless of head carrier). Shared with
/// the other carrier-agnostic `OperationInfo` walks, in-crate and out (WI-348).
pub fn head_field_term(kb: &KnowledgeBase, head: &Value, key: &str) -> Option<TermId> {
    match head_field(kb, head, key)? {
        ViewItem::Term(t) => Some(t),
        ViewItem::Value(Value::Term { id: t, .. }) => Some(*t),
        _ => None,
    }
}

/// A named field as a carrier-agnostic `Value` — for fields that may be
/// `denoted`-bearing (`return_type`, a `params` FieldInfo type). A hash-consed
/// `Term` field reads as `Value::Term`; a `Value::Node` field is returned
/// verbatim (occurrence preserved, never materialized to a term). WI-341 Stage A.
pub fn head_field_value(kb: &KnowledgeBase, head: &Value, key: &str) -> Option<Value> {
    Some(match head_field(kb, head, key)? {
        ViewItem::Term(t) => Value::term(t),
        ViewItem::Value(v) => v.clone(),
        ViewItem::Owned(v) => v,
        ViewItem::Node(occ) => Value::Node(occ),
    })
}

/// Decode a clause-list field (`requires` / `ensures`) to its clause `Value`s
/// carrier-faithfully (WI-366 B2). The field is a cons-list built by
/// `load_operation` (`value_or_ground_list`) from the written clauses
/// (`convert_written_clauses`) and then the loader's own; a hash-consed head stores a `TermId` list (each element
/// wrapped `Value::Term`), a value fact a value list whose elements (possibly
/// `Value::Node` for a denoted precondition) are returned verbatim. Mirrors
/// [`effects_of_head`]. `pub` so the reflect builtins (`KB.operations`) surface
/// `requires`/`ensures` carrier-faithfully (WI-548), matching the host bridge.
pub fn clause_list_field(kb: &KnowledgeBase, head: &Value, key: &str) -> Vec<Value> {
    match head_field(kb, head, key) {
        Some(ViewItem::Term(t)) => list_to_vec(kb, t).into_iter().map(Value::term).collect(),
        Some(ViewItem::Value(Value::Term { id: t, .. })) => {
            list_to_vec(kb, *t).into_iter().map(Value::term).collect()
        }
        Some(ViewItem::Value(v)) => value_list_to_vec(kb, v),
        _ => Vec::new(),
    }
}

/// The operation symbol carried in an `OperationInfo` head's `name` field, for
/// the by-functor walks that match a fact to an op symbol. Carrier-agnostic
/// (WI-348) — `pub` so out-of-crate consumers (codegen) can match a fact to its
/// op symbol without reading the head as a term.
///
/// BY CONTENT (WI-1016). It read `head_field_term` + `Term::Ref`, which answers
/// `None` for a `Value::SymbolRef` field — and every caller treats `None` as
/// "skip this fact", so an op fact would go silently invisible rather than
/// erroring. Narrow reachability (an all-leaf head lowers to the term carrier at
/// `fn_value`, so a `SymbolRef` survives as a value child only beside a `Node`
/// sibling, which nothing mints today) — but the fix costs a line and removes a
/// silent skip, which beats a comment explaining why the skip is currently safe.
/// The `Ident` arm `value_symbol` adds is inert here: an unresolved identifier's
/// symbol matches no declared op.
pub fn head_name_ref(kb: &KnowledgeBase, head: &Value) -> Option<Symbol> {
    kb.value_symbol(&head_field_value(kb, head, "name")?)
}

/// Decode the `effects` field to carrier-agnostic labels. A hash-consed head
/// stores a `TermId` cons-list (each element wrapped `Value::Term`); a value
/// fact stores a value cons-list whose elements (possibly `Value::Node`) are
/// returned verbatim, preserving occurrence identity. `pub` so the reflect
/// builtins (`KB.operations`) read effects carrier-faithfully (WI-348).
pub fn effects_of_head(kb: &KnowledgeBase, head: &Value) -> Vec<Value> {
    match head_field(kb, head, "effects") {
        Some(ViewItem::Term(t)) => list_to_vec(kb, t).into_iter().map(Value::term).collect(),
        Some(ViewItem::Value(Value::Term { id: t, .. })) => {
            list_to_vec(kb, *t).into_iter().map(Value::term).collect()
        }
        Some(ViewItem::Value(v)) => value_list_to_vec(kb, v),
        _ => Vec::new(),
    }
}

/// Walk a value cons/nil list (the value-fact twin of [`list_to_vec`]) into its
/// element `Value`s. Cells are `Value::Entity`s over the prelude `cons`/`nil`
/// constructors; each `head` element is returned as-is (a `Value::Node` keeps
/// its occurrence identity). A ground `Value::Term` tail is decoded as a term
/// list for robustness against mixed shapes. `pub(crate)` so the WI-067 guard
/// discharge can read a denoted-label guarded atom's `build_value_list` guard.
pub(crate) fn value_list_to_vec(kb: &KnowledgeBase, mut v: &Value) -> Vec<Value> {
    let cons_sym = kb.try_resolve_symbol("anthill.prelude.List.cons");
    let mut out: Vec<Value> = Vec::new();
    loop {
        match v {
            Value::Entity { functor, named, .. } if Some(*functor) == cons_sym => {
                let head_el = named
                    .iter()
                    .find(|(s, _)| kb.local_name_of(*s) == "head")
                    .map(|(_, x)| x);
                let tail = named
                    .iter()
                    .find(|(s, _)| kb.local_name_of(*s) == "tail")
                    .map(|(_, x)| x);
                match (head_el, tail) {
                    (Some(h), Some(t)) => {
                        out.push(h.clone());
                        v = t;
                    }
                    _ => break,
                }
            }
            Value::Term { id: t, .. } => {
                out.extend(list_to_vec(kb, *t).into_iter().map(Value::term));
                break;
            }
            _ => break, // nil cell, or a shape that is not a cons list
        }
    }
    out
}

/// Walk a `type_params` list (a ground `TermId` list) into the parameters' own
/// logical variables. Each entry is a `Term::Var(Global(vid))`; the surface name
/// comes from `vid.name()`.
///
/// WI-849 — an entry that is not a `Term::Var(Global)` is skipped HERE and reported via
/// [`type_param_entries`]' `Err` half, which [`build_op_signatures`] carries out of its
/// pass. The skip is not the silent one it replaced:
/// this decode runs under `&KnowledgeBase`, has no error channel, and is reached from
/// load-time paths that run BEFORE the typer exists (the const-purity gate, the
/// eq-dispatch table build), so it is the wrong place to raise from. The sweep that
/// visits every `OperationInfo` fact exactly once — [`build_op_signatures`], called
/// from `type_check_sorts_collect` where the error list lives — is the right one.
///
/// A dropped op type param is invisible in four ways at once, which is why it must be
/// reported SOMEWHERE: [`crate::kb::typing`]'s `first_unconstrained_type_param` never
/// checks it; `resolve_call_type_arg_targets` cannot find its label, so `op[T = …]`
/// reports `NoSuchTypeParam` naming the USER's call for a malformed DECLARATION;
/// `rigidify_op_type_params` never skolemizes it, so the body sees a solvable flex var
/// instead of a rigid (WI-392); and `seed_op_type_args` has nothing to match.
///
/// REACHABILITY, measured twice — and the second measurement is why this is a report
/// rather than a panic. WI-849 found that a hand-written
/// `fact OperationInfo(name: <any resolvable symbol>, return_type: …,
/// type_params: cons(head: 42, tail: nil()), …)` reached this arm from ordinary user
/// source: `type_params` is not a declared field of the stdlib `OperationInfo` entity
/// (the loader appends it via `kb.alloc`, bypassing term conversion), and an undeclared
/// label was accepted everywhere. WI-851 closed THAT — an undeclared constructor label
/// is now refused at load — so no source spelling reaches here today.
///
/// The report stays anyway, and stays non-fatal: what WI-851 closed is the TERM
/// CONVERSION path, not this decode's contract. A producer that asserts an
/// `OperationInfo` fact directly (as the loader itself does) still bypasses that
/// refusal, and a panic would then take down a load over metadata the user never wrote.
fn extract_type_params(kb: &KnowledgeBase, head: &Value) -> Vec<(Symbol, Var)> {
    type_param_entries(kb, head)
        .into_iter()
        .filter_map(|e| e.ok())
        .collect()
}

/// One `type_params` entry: the decoded parameter, or the thing that could not be one.
/// The SINGLE decode behind both halves — [`extract_type_params`] keeps the `Ok`s,
/// [`build_op_signatures`] reports the `Err`s — so the two can never disagree about
/// which entries were usable.
///
/// CARRIER-NEUTRAL, and the offender is a `Value` rather than a `TermId` for a reason
/// that is structural, not stylistic (review): an `OperationInfo` head is a value fact
/// whenever any param/return/effect is `denoted`-bearing, and a non-term-carried entry
/// — or a non-term-carried FIELD — has NO `TermId` to name it, so a `TermId`-typed error
/// channel could not report the very cases it exists for. Reading the field with the
/// term-only `head_field_term` had the same blind spot one level up: it returns `None`
/// for a value-carried field, indistinguishable from "this operation declares no type
/// parameters". Mirrors [`effects_of_head`] / [`clause_list_field`] / [`extract_params`],
/// which are all carrier-neutral for exactly this reason.
///
/// A field that is present but is NOT A LIST AT ALL (`type_params: 42`) reports as one
/// offender — the field itself. Previously it decoded to zero entries and zero reports,
/// so the operation simply appeared to have no type parameters: the same silent-drop
/// class as a bad element, one layer out.
fn type_param_entries(kb: &KnowledgeBase, head: &Value) -> Vec<Result<(Symbol, Var), Value>> {
    let Some(field) = head_field(kb, head, "type_params") else {
        return Vec::new();
    };
    let field: Value = match field {
        ViewItem::Term(t) => Value::term(t),
        ViewItem::Value(v) => v.clone(),
        ViewItem::Owned(v) => v,
        ViewItem::Node(occ) => Value::Node(occ),
    };
    // AN OMITTED `type_params` IS A FRESH VARIABLE, not a malformed entry.
    //
    // `convert_term_inner`'s named-arg completion fills an absent REQUIRED field with a
    // fresh var (only an `Option` field fills with `none()`), so a hand-written
    // `fact OperationInfo(name: …, return_type: …, …)` that leaves `type_params` out
    // arrives here as `?type_params`. A variable in the slot means UNSPECIFIED — zero
    // type parameters — which is what the author wrote.
    //
    // Reachable only from source: every loader-emitted head carries a real list, `nil()`
    // when the operation declares none. Before WI-20260823-GMG6N declared `type_params`,
    // an omitted field was simply ABSENT and the `head_field` guard above returned early;
    // declaring the field moved that case down here, where `list_items_strict` reads a
    // `Term::Var` as "not a list" and reported it. A non-list that is NOT a variable
    // (`type_params: 42`) still reports — see
    // `wi849_type_param_var_test::a_type_params_field_that_is_not_a_list_is_reported`.
    let unspecified = match &field {
        Value::Var(_) => true,
        Value::Term { id, .. } => matches!(kb.get_term(*id), Term::Var(_)),
        _ => false,
    };
    if unspecified {
        return Vec::new();
    }
    let Some(items) = list_items_strict(kb, &field) else {
        return vec![Err(field)];
    };
    items
        .into_iter()
        .map(|entry| match &entry {
            Value::Term { id, .. } => match kb.get_term(*id) {
                Term::Var(Var::Global(vid)) => Ok((vid.name(), Var::Global(*vid))),
                _ => Err(entry),
            },
            Value::Var(Var::Global(vid)) => Ok((vid.name(), Var::Global(*vid))),
            _ => Err(entry),
        })
        .collect()
}

/// A cons/nil list's elements, or `None` when `v` is NOT a list — the distinction
/// [`list_to_vec`] and [`value_list_to_vec`] both erase by `break`ing out of the walk
/// and returning what they had. Carrier-neutral, so a term list and a value list decode
/// alike. Only the top of the spine is classified; a malformed TAIL still truncates, as
/// it does for every other list field.
fn list_items_strict(kb: &KnowledgeBase, v: &Value) -> Option<Vec<Value>> {
    let nil_sym = kb.try_resolve_symbol("anthill.prelude.List.nil");
    let is_nil = |name: &str| name == "nil";
    match v {
        Value::Term { id, .. } => match kb.get_term(*id) {
            Term::Ref(s) if is_nil(kb.local_name_of(*s)) => Some(Vec::new()),
            Term::Fn { functor, .. } => {
                let name = kb.local_name_of(*functor);
                if is_nil(name) {
                    Some(Vec::new())
                } else if name == "cons" {
                    Some(list_to_vec(kb, *id).into_iter().map(Value::term).collect())
                } else {
                    None
                }
            }
            _ => None,
        },
        Value::Entity { functor, .. } => {
            let name = kb.local_name_of(*functor);
            if is_nil(name) || Some(*functor) == nil_sym {
                Some(Vec::new())
            } else if name == "cons" {
                Some(value_list_to_vec(kb, v))
            } else {
                None
            }
        }
        // The `Term::Ref(nil)` arm above, on the other carrier of the same
        // symbol: an empty list is a bare `nil` reference, and reaching `_ =>
        // None` here would classify it MALFORMED rather than empty.
        //
        // Matched to the `Term` arm EXACTLY — local name only. The `Entity` arm
        // below also accepts `Some(*functor) == nil_sym`; adding that here would
        // make this carrier answer on a qualified `nil` its own twin rejects,
        // i.e. codify a new cross-carrier disagreement while fixing one.
        Value::SymbolRef(s) if is_nil(kb.local_name_of(*s)) => Some(Vec::new()),
        _ => None,
    }
}

/// Decode an `OperationInfo` head's `params` field to `(name, type)` pairs carrier-faithfully.
/// The params list AND each `FieldInfo` may be hash-consed (`Term`) or — when a
/// param type is `denoted`-bearing (a callback's `Modify[a]` arrow) — value
/// carriers; the type is returned as a `Value`, preserving `Value::Node`
/// occurrence identity and **never** materialized back to a term. Mirrors
/// [`effects_of_head`] (WI-341 Stage A).
///
/// A `FieldInfo` holds the parameter's name as written; its symbol is the operation's
/// field `<operation>.<name>`, the one the loader defines beside the record — read off the
/// operation's scope, where a sort of the operation's name can hold the qualified name.
fn extract_params(kb: &KnowledgeBase, head: &Value) -> Vec<(Symbol, Value)> {
    let Some(owner) = head_field(kb, head, "name").and_then(|n| view_ref_sym(kb, n)) else {
        return Vec::new();
    };
    let owner = kb.canonical_sym(owner);
    let params_field = head_field(kb, head, "params");
    let items: Vec<Value> = match params_field {
        Some(ViewItem::Term(t)) => list_to_vec(kb, t).into_iter().map(Value::term).collect(),
        Some(ViewItem::Value(Value::Term { id: t, .. })) => {
            list_to_vec(kb, *t).into_iter().map(Value::term).collect()
        }
        Some(ViewItem::Value(v)) => value_list_to_vec(kb, v),
        _ => return Vec::new(),
    };
    items
        .into_iter()
        .filter_map(|fi| {
            let ViewHead::Const(crate::kb::term::Literal::String(name)) =
                head_field(kb, &fi, "name")?.head(kb)
            else {
                return None;
            };
            let field = kb.symbols.operation_place(owner, &name);
            // The loader defines the field beside the record it writes; a name naming none is
            // a record the loader did not write, whose parameter this decode cannot place.
            debug_assert!(
                field.is_some(),
                "`{}`'s parameter `{name}` names no field in its scope",
                kb.qualified_name_of(owner)
            );
            let name = field?;
            let ptype = head_field_value(kb, &fi, "type_name")?;
            Some((name, ptype))
        })
        .collect()
}

/// The symbol a `name`-field `ViewItem` refers to. Carrier-agnostic: a ref reads as a
/// NULLARY `ViewHead::Functor` through `TermView` whether the field is a hash-consed
/// `Term::Ref`, a `Value::Term(Ref)`, or a `Value::Node` `Expr::Ref` occurrence — so no
/// `kb.get_term` (which would only see the `Term` carrier).
///
/// WI-20260902-CZJ2N: the arity is PINNED at 0 rather than read through
/// `functor_sym`. This asks "is this field a NAME", and an applied term
/// (`some(?x)`) is not one; before the `ViewHead::Ref` head was retired the
/// variant carried that restriction, and dropping it here without the pin would
/// silently widen a name field to any application.
fn view_ref_sym(kb: &KnowledgeBase, item: ViewItem) -> Option<Symbol> {
    match item.head(kb) {
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        } => Some(s),
        _ => None,
    }
}
