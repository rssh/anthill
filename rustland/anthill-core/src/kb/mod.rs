pub(crate) mod body_specialize;
pub mod call_form;
pub(crate) mod const_value;
pub mod deep_clone;
pub mod defaults;
pub(crate) mod discrim;
pub(crate) mod entity_slots;
pub(crate) mod eq_derive;
pub(crate) mod type_value_derive;
pub(crate) mod sort_domain_derive;
pub(crate) mod fill_derive;
pub mod execute;
pub mod extent;
pub(crate) mod flow_derive;
pub mod host_fns;
pub(crate) mod layer;
pub mod load;
pub mod node_occurrence;
pub mod occurrence;
pub mod op_info;
pub mod op_requirements;
pub(crate) mod persist_subst;
pub mod proof_verify;
pub mod reflect_reader;
pub(crate) mod region;
pub mod req_insertion;
pub mod resolve;
pub(crate) mod sld_proof;
pub mod simp_rewrite;
pub mod subst;
/// Unified KnowledgeBase — hash-consed terms, facts, indexes, sort lattice.
///
/// One struct maintains everything. Sort relations are facts; entity-of
/// indexes are materialized alongside other indexes.
///
/// See: docs/stage0/rust-term-store-design.md §7, §9 (Layer 0)
pub mod term;
pub mod term_view;
#[cfg(test)]
pub(crate) mod test_support;
pub mod typing;

/// WI-669: body-derived defining-equation types, produced by
/// `KnowledgeBase::op_defining_equations` for the prover/SMT tier.
pub use body_specialize::{DefiningEquation, DefiningGuard, EquationBlock};

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use smallvec::SmallVec;

use crate::intern::{Decl, ResolveResult, ScopeId, Symbol, SymbolDef, SymbolKind, SymbolTable};

/// The entity a call held as data stands in (proposal 068 §1.3): `quoted(term: add(1, 2))` is
/// the code `add(1, 2)`, which nothing that reads it runs.
pub(crate) const QUOTED_ENTITY: &str = "anthill.reflect.quoted";

/// WI-20261121-G8E02 — the builtin relations the stdlib declares in a sort's scope, bound by
/// [`KnowledgeBase::resolve_builtins`] once the stdlib's names are defined.
const SORT_SCOPED_BUILTIN_RELATIONS: &[(&str, BuiltinTag)] =
    &[("anthill.reflect.SLDProof.of", BuiltinTag::SldProofOf)];
use crate::parse::desugar_target as dt;
use crate::span::{SourceRegistry, SourceSpan};
use discrim::SubstTree;
use node_occurrence::NodeOccurrence;
use resolve::BuiltinTag;
use term::{Term, TermId, TermSource, TermStore, Var, VarId};

// ── Rule handle ─────────────────────────────────────────────────

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RuleId(u32);

impl RuleId {
    pub fn index(self) -> usize {
        self.0 as usize
    }

    pub fn from_index(index: usize) -> Self {
        RuleId(index as u32)
    }

    pub fn from_raw(raw: u32) -> Self {
        RuleId(raw)
    }

    pub fn raw(self) -> u32 {
        self.0
    }
}

// ── Constraint handle ───────────────────────────────────────────

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ConstraintId(u32);

impl ConstraintId {
    pub fn index(self) -> usize {
        self.0 as usize
    }
    pub fn raw(self) -> u32 {
        self.0
    }
}

// ── Guard types ─────────────────────────────────────────────────

/// Classification of a guard for optimized checking.
#[derive(Clone, Debug)]
#[allow(dead_code)]
enum GuardKind {
    /// Functional dependency: at most one fact with these key field values.
    /// Pre-check: query discrim tree for existing fact with same key.
    FunctionalDep {
        sort_functor: Symbol,
        key_fields: Vec<Symbol>,
    },
    /// Cardinality bound: count of matching facts <= max_count.
    CardinalityBound {
        sort_functor: Symbol,
        max_count: usize,
    },
    /// General guard: insert, evaluate full LogicalQuery, retract on failure.
    General,
}

/// A registered integrity guard.
#[derive(Clone)]
struct Guard {
    id: ConstraintId,
    /// The guard's `LogicalQuery`, carried carrier-agnostically (WI-023): a
    /// `Value::Term` for the hash-consed structural form the loader builds today,
    /// a `Value::Node` occurrence when a guard rides denoted patterns. Read only
    /// through [`TermView`](term_view::TermView), so the engine never assumes a
    /// `TermId`.
    query: crate::eval::value::Value,
    #[allow(dead_code)]
    kind: GuardKind,
    #[allow(dead_code)]
    trigger_sorts: Vec<Symbol>,
    /// The `constraint` the guard was registered for, or the host that registered it: what
    /// a violation is reported by, and where the post-load check reads whether the load
    /// refused the constraint's text.
    source: GuardSource,
}

/// WI-20261121-MVQP8 — where a registered guard comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GuardSource {
    /// A `constraint` written in a source: its label (written or generated, §6.2), the
    /// symbol the label is in its scope (the target of its descriptions), and where it is
    /// written.
    Written {
        label: String,
        symbol: Symbol,
        site: crate::span::SourceSpan,
    },
    /// A guard a host registered at run time (`KB.add_guard`). It has no text, so no
    /// name and no site.
    Host,
}

/// A guard written as `constraint name: …`, at a site no test reads, for the guard
/// engine's own rows to register and compare.
#[cfg(test)]
pub(crate) fn test_guard_source(kb: &mut KnowledgeBase, name: &str) -> GuardSource {
    GuardSource::Written {
        label: name.to_owned(),
        symbol: kb.intern(name),
        site: crate::span::SourceSpan::new(crate::span::SourceId::from_raw(0), 0, 0),
    }
}

impl GuardSource {
    /// ` 'label'` after the word "constraint" in a message, or nothing for a host's
    /// guard.
    pub(crate) fn name_suffix(&self) -> String {
        match self {
            GuardSource::Written { label, .. } => format!(" '{label}'"),
            GuardSource::Host => String::new(),
        }
    }
}

/// Outcome of evaluating one registered guard in the WI-023 post-load check.
#[derive(Debug, PartialEq, Eq)]
pub enum GuardCheck {
    /// The constraint holds under the current facts.
    Holds,
    /// The constraint is violated. Carries where the guard comes from.
    Violated(GuardSource),
    /// The constraint uses a `LogicalQuery` form the shared lowerer cannot
    /// handle — an unknown constructor, or a non-goal-shaped leaf (WI-513).
    /// Carries where the guard comes from and the lowering-error detail. The
    /// loader routes this to a load-BLOCKING error rather than silently loading
    /// with the invariant unenforced.
    Unsupported(GuardSource, String),
    /// WI-628 — the constraint's proof search TRUNCATED at the resolver depth
    /// limit, or a goal of it faulted, or a branch of it ended with goals no answer
    /// settled (WI-20261202-KDHQQ), so it can be neither confirmed nor refuted;
    /// the reason says which. Distinct
    /// from `Unsupported` (a malformed form): the form is fine, the SEARCH was
    /// incomplete. The loader routes this to a load-BLOCKING error rather than
    /// silently passing — deciding a constraint from a truncated search is the
    /// unsoundness WI-628 closes. Carries where the guard comes from and a reason.
    Undecidable(GuardSource, String),
    /// The constraint's goals are refused where they are read, typed as a query's are
    /// (proposal 073 §6.2): a requirement at a type nothing fixes, or one nothing provides.
    /// Carries where the guard comes from and the typer's account.
    Refused(GuardSource, String),
}

/// WI-628 — the three-way verdict of evaluating an integrity guard, distinct
/// from a [`execute::LowerError`] (a malformed-constraint failure, the guard's
/// `Err` channel). `Undecidable` is the arm the deferred WI-628 half adds: the
/// guard's proof search TRUNCATED at the depth limit, so an empty / short result
/// cannot be read as `Holds` or `Violated` without deciding from an incomplete
/// search. Carries a static reason for the loud diagnostic.
enum GuardStatus {
    /// The constraint is satisfied (search ran to completion).
    Holds,
    /// The constraint is violated (search ran to completion).
    Violated,
    /// The search did not decide the constraint — it truncated at the depth limit, it
    /// reported a FAULT ([`crate::kb::resolve::ResolveError`]), or it dropped a branch no
    /// answer settled ([`resolve::ResolveStats::dropped_residual`], WI-20261202-KDHQQ).
    ///
    /// AN OWNED STRING, and it had to stop being `&'static str`. The static wording
    /// always named the depth budget, which is the wrong cause for a fault: a cross-sort
    /// `gt` inside `negation(query(…))` reports "undecidable within depth budget" for a
    /// search that never came near a depth limit, while the resolver's own message —
    /// naming the operand pair — was thrown away with `ResolveStats::errors`. A guard
    /// that cannot say WHY is the "channel with no reader" this change exists to end.
    Undecidable(String),
}

/// Whether a guard's drained search may be MISSING answers, so that an empty result or a
/// count is no verdict: a branch was cut (WI-628 — a fault marks the search cut too), or a
/// branch ended with goals no answer settled and the definite-only search dropped it
/// (WI-20261202-KDHQQ). The second is the one the guards did not read: a `no` constraint
/// over an `eq` the carrier declares and nothing defines counted zero witnesses and held,
/// though `red = red` — the comparison was undecided, and the branch was simply gone.
///
/// One reader for the three guards, so a fourth cannot read `truncated` alone.
fn guard_search_incomplete(stats: &resolve::ResolveStats) -> bool {
    stats.truncated || stats.dropped_residual.is_some()
}

/// The reason an undecided guard reports: WHY its search may be missing answers, every cause
/// it has — where the search was CUT, the resolver's own words for the fault that cut it, else
/// the budget it reached (the step budget where it ran out of fuel, the depth budget where a
/// branch went too deep); and where it DROPPED a branch no answer settled, the goals that
/// branch left (kernel-language §8.4).
///
/// A fault is named only where it cut the search: one recorded as a mere diagnostic
/// (`SearchStream::note_error` — a faulted candidate beside one that proved the goal) decided
/// nothing, and naming it for a guard a dropped branch left undecided would blame a fault that
/// has nothing to do with it.
///
/// One builder for the three guards, so a fourth cannot quietly go back to blaming the
/// depth limit for a fault, or for a goal, that has nothing to do with it.
fn guard_undecided_reason(
    kb: &mut KnowledgeBase,
    kind: &str,
    stats: &resolve::ResolveStats,
) -> String {
    let mut causes: Vec<String> = Vec::new();
    if stats.truncated {
        causes.push(match stats.errors.first() {
            Some(err) => err.message.clone(),
            None if stats.out_of_fuel => "its search ran out of its step budget".to_string(),
            None => "its search was cut at the depth budget".to_string(),
        });
    }
    if let Some(dropped) = &stats.dropped_residual {
        causes.push(dropped.describe(kb));
    }
    format!("{kind} constraint undecidable: {}", causes.join("; and "))
}

impl GuardStatus {
    /// Map a DECIDED boolean verdict — one read off a search that ran to
    /// completion — to `Holds`/`Violated`. Centralizes the holds→variant
    /// polarity so the per-guard call sites don't each risk inverting it.
    fn from_holds(holds: bool) -> Self {
        if holds {
            GuardStatus::Holds
        } else {
            GuardStatus::Violated
        }
    }

    /// WI-628 — map a guard whose verdict is "holds iff the search came back
    /// EMPTY" (negation, forall) to a three-way verdict. If the search is INCOMPLETE
    /// ([`guard_search_incomplete`]: truncated, or a branch dropped undecided) and
    /// empty, the emptiness may be an artifact of what was cut or dropped, so the
    /// verdict is `Undecidable(reason)` rather than a definite refutation. This is
    /// the check that MUST accompany every `is_empty()`-as-verdict read;
    /// centralizing it here (like the `drain_verdict` extraction on the resolver
    /// side) is what keeps a future emptiness-reading guard from forgetting it —
    /// the exact bug class WI-628 closes.
    /// `reason` is a CLOSURE, not a `String`: these guards run per constraint per fact
    /// assert, and the overwhelmingly common case is the non-truncated one that
    /// discards it. Passing the built string allocated a `format!` on every evaluation
    /// for a branch almost never taken — a cost the `&'static str` it replaced did not
    /// have.
    fn from_emptiness(is_empty: bool, incomplete: bool, reason: impl FnOnce() -> String) -> Self {
        if incomplete && is_empty {
            GuardStatus::Undecidable(reason())
        } else {
            GuardStatus::from_holds(is_empty)
        }
    }
}

// ── Clause kind ─────────────────────────────────────────────────

/// WI-922 — which syntactic form of the kernel language produced a stored
/// clause. Every clause in the KB has exactly one, assigned by the loader site
/// that files it.
///
/// This is NOT the sort a clause is *about*. That question has three
/// correctly-keyed homes of its own — `is_entity_of` (what proposal 010's
/// `sort_query` lowers to), `guards_by_sort` (constraint triggering, via
/// `view_to_trigger_sort`) and `sort_info_index` (the typer's SortInfo lookup)
/// — and none of them is this. Until WI-922 this classification rode a bare
/// `Symbol` field named `sort`, raw-interned per site (`ClauseKind::Fact`),
/// which let three loader sites file a clause under a *user sort's* qualified
/// name instead of a kind and left the field holding two different
/// classifications with nothing able to tell them apart. A closed enum makes
/// that state unrepresentable.
///
/// The nine variants above `Flow` are also *declared*, qualified-only, as
/// kernel meta-sorts by `register_prelude` (`load::KERNEL_META_SORTS`) — that
/// registration exists to keep the names from leaking into user scopes
/// (WI-422/423) and is independent of this enum. `Flow` and `OperationImpl`
/// are deliberately absent from that list: nothing resolves them by name.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum ClauseKind {
    /// A `sort` declaration and its derived entity/subsort clauses.
    Sort,
    /// A sort member (`MemberInfo`) clause.
    Member,
    /// An `operation` declaration.
    Operation,
    /// A `rule` — including the equations `emit_operation_equation` derives
    /// from a body-less operation's defining `=` / `<=>`.
    Rule,
    /// A `fact` — including loader-synthesized metadata facts.
    Fact,
    /// A `requires` clause.
    Requirement,
    /// A `namespace` declaration.
    Namespace,
    /// A doc/description clause.
    Description,
    /// A `constraint` declaration.
    Constraint,
    /// Derived flow clauses (`flow_derive`). Not a kernel meta-sort.
    Flow,
    /// A `provides … { operation … }` implementation clause. Not a kernel
    /// meta-sort.
    OperationImpl,
}

impl ClauseKind {
    /// The kind's spelling — the exact text the pre-WI-922 loader interned as
    /// this clause's key, so diagnostics and persisted output are unchanged.
    pub fn as_str(self) -> &'static str {
        match self {
            ClauseKind::Sort => "Sort",
            ClauseKind::Member => "Member",
            ClauseKind::Operation => "Operation",
            ClauseKind::Rule => "Rule",
            ClauseKind::Fact => "Fact",
            ClauseKind::Requirement => "Requirement",
            ClauseKind::Namespace => "Namespace",
            ClauseKind::Description => "Description",
            ClauseKind::Constraint => "Constraint",
            ClauseKind::Flow => "Flow",
            ClauseKind::OperationImpl => "OperationImpl",
        }
    }
}

impl std::fmt::Display for ClauseKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// WI-20260821-6WVJB — one 061 predicate declaration: the number of arguments its head
/// writes, positional and named counted together, and where it is written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct PredicateDeclaration {
    pub(crate) arity: usize,
    pub(crate) site: crate::span::SourceSpan,
}

// ── Clause origin ───────────────────────────────────────────────

/// WI-5XBBQ — WHO WROTE THIS CLAUSE: the source text, or the loader?
///
/// [`ClauseKind`] answers a different question and cannot stand in for this one. It
/// records the SYNTACTIC FORM, and its own doc says so: `Fact` covers "a `fact` —
/// **including loader-synthesized metadata facts**", `Rule` covers the equations
/// `emit_operation_equation` derives. So every reflect row the loader banks for a
/// `provides` clause is a `ClauseKind::Fact` indistinguishable from one a program
/// typed out.
///
/// The distinction is load-bearing for a checker that loads UNTRUSTED source into a
/// discardable layer and then asks what that source contributed
/// (`examples/guardians/lib/gate.anthill`). Measured there: a candidate can hand-write
/// `fact SortProvidesInfo(sort_ref: LiarTriage, spec: LiarTriage)` and it lands beside
/// the loader's own row for a real `provides`, structurally alike and equally
/// believable. A containment rule over the layer's clauses must refuse the first and
/// admit the second, and NOTHING ELSE IN THE ROW SAYS WHICH IS WHICH.
///
/// The alternative — exempting clauses by head namespace ("not under `anthill.reflect`")
/// — is the wrong shape and re-opens exactly the forgery it is meant to close: the
/// candidate writes the reflect functor itself and is exempted by name.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ClauseOrigin {
    /// A `fact`, `rule` or `constraint` item written in a loaded file.
    Source,
    /// Everything the loader derives: reflect metadata rows, subsort and provision
    /// clauses, operation equations, flow clauses, and every clause a host built by
    /// hand through the `assert_*` API.
    Derived,
}

/// WI-20261121-G8E02 — WHERE A STORED CLAUSE'S LABEL COMES FROM. Every entry point that
/// stores a clause takes one, so no site stores a clause without saying, and the compiler
/// finds every site (proposal 075 §6, *Labels for derived clauses*; kernel-language.md
/// §4.1: every clause the loader stores has a label).
///
/// A clause stored again — a fact that dedups onto one already labeled — keeps the label
/// it has, whatever this one says: a clause has one citation label (WI-20261121-MVQP8).
/// [`ClauseOrigin`] is a different question and is not decided here.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClauseLabel {
    /// The clause is written in source: the label it was written with, or the one the
    /// converter generated from its text (WI-20261121-MVQP8). Several clauses may share
    /// one — the heads of a rule written with several.
    Written(Symbol),
    /// The loader derives the clause, and names it by its derivation: an induction
    /// principle's one clause by the principle (`IntList.induction`), a sort domain's case
    /// by the domain and the constructor (`IntList.domain-i_cons`, minted for it by
    /// `KnowledgeBase::derived_label`). It names that one clause: the store refuses it,
    /// loudly, for a clause while it labels another.
    Derived(Symbol),
    /// The loader derives a bodyless clause its derivation does not name — a reflect row,
    /// a provision, a flow edge — ABOUT the declaration this names: it is labeled by what
    /// it stores, as a written fact is (WI-20261121-MVQP8), the predicate's name (an
    /// equation's subject's), `-` and a hash of the stored head, and the label is a name
    /// under that declaration (`anthill.prelude.List.SortInfo-K3M9Q2XA`), as every derived
    /// label is a name of what derived it — never one of `<global>`, where a clause's
    /// domain can be. Two different such clauses have two different labels; one stored
    /// twice is one clause.
    Content(Symbol),
    /// Asserted while a program runs — a `KB` operation, a store's rows read back, a
    /// guard's probe: not the loader's, and stored with no label (proposal 075 §7,
    /// question 2).
    Runtime,
}

/// The runtime's accounts of what it could not do, raised on the `Error` channel: a
/// program matches them and raises a caught one again, and does not construct one — a
/// construction of one in a program is refused at load (kernel-language.md §5.3). So the
/// constructor IS the cause, wherever the payload is raised.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RuntimeAccount {
    /// A relation drain stayed undischarged (`Interpreter::raise_relation_floundered`): the
    /// search did not decide, which is no failure of the callee.
    RelationFloundered,
    /// A scoped load reported its diagnostics (`Interpreter::raise_load_failed`): a verdict
    /// the operation was asked for.
    LoadFailed,
    /// A resolver search behind a stream faulted (`Interpreter::fault_stream`): the account
    /// of a search the runtime could not finish.
    EvaluationFailure,
    /// A resolver search behind a stream ran dry with a branch cut at a depth limit
    /// (`Interpreter::fault_stream`): the search did not decide what it did not reach, which
    /// is no failure of the callee.
    SearchTruncated,
}

impl RuntimeAccount {
    pub const ALL: [RuntimeAccount; 4] = [
        RuntimeAccount::RelationFloundered,
        RuntimeAccount::LoadFailed,
        RuntimeAccount::EvaluationFailure,
        RuntimeAccount::SearchTruncated,
    ];

    /// Why no program constructs one, said by every refusal of a construction made at run
    /// time or read from outside the program: a reflect builder, a query pattern, a data
    /// file.
    pub const NOT_CONSTRUCTED: &'static str = "an account the runtime gives of something it \
         could not do: a program matches one and raises a caught one again, and does not \
         construct one";

    /// The constructor's qualified name, the one place each is spelled.
    pub fn qualified_name(self) -> &'static str {
        match self {
            RuntimeAccount::RelationFloundered => {
                "anthill.prelude.RelationFloundered.relation_floundered"
            }
            RuntimeAccount::LoadFailed => "anthill.reflect.LoadFailed.load_failed",
            RuntimeAccount::EvaluationFailure => {
                "anthill.reflect.ResolveStreamFailure.evaluation_failure"
            }
            RuntimeAccount::SearchTruncated => {
                "anthill.reflect.ResolveStreamFailure.search_truncated"
            }
        }
    }
}

// ── Rule entry ──────────────────────────────────────────────────

/// A provider proof has its own dictionary slot; the carrier slot is a type.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RuleProviderRequirement {
    pub carrier: u32,
    pub instance: TermId,
    pub dictionary: u32,
    /// The name the clause writes it under, `require up: WeakOrd[A]` (060.1 §8.6): what the
    /// body calls through and a citation's bracket binds. `None` for a guard with no name.
    pub name: Option<Symbol>,
}

#[derive(Clone, Copy, Debug)]
struct TypeVarProviderRequirement {
    instance: TermId,
    dictionary: VarId,
    name: Option<Symbol>,
}

#[derive(Clone)]
struct RuleEntry {
    /// The fact/rule head, carrier-agnostic (WI-348 Phase B): `Value::Term`
    /// for the universal hash-consed case, a `Value::Node` for a value fact
    /// carrying a `denoted` occurrence. The many term-only callers read it as a
    /// `TermId` via `rule_head` (which panics on a value head — carrier-agnostic
    /// readers use `rule_head_value` / `TermView`; term-only readers migrate
    /// reactively when that panic actually fires, as `is_equation` did).
    head: crate::eval::value::Value,
    /// WI-246: the rule body — body atoms as `NodeOccurrence` (De Bruijn-encoded
    /// `Expr::Var` leaves), the SOLE body representation now that the term
    /// `body: Vec<TermId>` field is dropped. What the resolver opens as goals
    /// (`with_fresh_vars`) and the typer / `simp_rewrite` walk and rewrite
    /// (uniform with op bodies). Empty for ground facts.
    body_nodes: Vec<Rc<NodeOccurrence>>,
    /// WI-922 — which syntactic form produced this clause. See [`ClauseKind`].
    clause_kind: ClauseKind,
    domain: Symbol,
    meta: Option<TermId>,
    retracted: bool,
    /// Number of de Bruijn-encoded free variables in head+body.
    /// Zero for ground facts. Used by resolver to allocate fresh globals.
    arity: u32,
    /// Pre-DeBruijn Global VarIds in DeBruijn-index order (i.e.
    /// `globals[0]` is the Global VarId that was assigned DeBruijn 0
    /// during rule load). Empty for ground facts. Used by structured-
    /// proof step synthesis to assert step rules in the parent's
    /// variable frame so cited-rule lifts produce `var_<i>` names
    /// aligned with the consumer's preamble declarations.
    globals: Vec<VarId>,
    /// Number of leading DeBruijn slots whose vars are SHARED with a
    /// parent rule's frame. When `shared_arity > 0`, the lift skips
    /// forall-quantifying `var_0..var_{shared_arity-1}` (those refer
    /// to the consumer's already-declared preamble vars); only
    /// `var_{shared_arity}..var_{arity-1}` (the step-introduced new
    /// vars) get emitted as declare-consts.
    shared_arity: u32,
    /// Citation handle. Indexed under
    /// `rules_by_label` so `rule_id_by_qn` resolves a rule by its
    /// label even when the head's functor differs from the label
    /// (e.g. `rule simple_lemma: gte(?x, 3.0) :- ...` — head functor
    /// is `gte`, label is `simple_lemma`). Set by the store from the
    /// [`ClauseLabel`] the clause was asserted with: every clause the loader
    /// stores has one (WI-20261121-G8E02), and `None` is a clause asserted
    /// while a program runs (reachable through `rules_by_functor` on the head).
    label: Option<Symbol>,
    /// WI-582 — typed rule-pattern bounds: `(debruijn_index, bound_type)` pairs
    /// from explicit `?x: T` head annotations. Each entry says "the variable at
    /// this DeBruijn index must, when the rule fires, bind to a value whose
    /// carried type conforms to `bound_type`". Provider obligations and their
    /// dictionary slots are separate from the carrier type. Empty for untyped rules — the discrimination tree keys
    /// only on the (structurally identical) head, so the bound rides HERE, off
    /// the structural index (carrier-neutral, M1). Read at fire by
    /// `apply_eq_rules`'s post-match conforms check.
    ///
    /// The bound is a type on whichever carrier it rides: a term, or an occurrence where
    /// it was written through a type alias, which keeps the name beside the type it
    /// stands for ([`node_occurrence::TypeNode::Aliased`]). Every reader reads it through
    /// the view, and closes and opens it with the type walks that take any carrier.
    type_bounds: Vec<(u32, crate::eval::value::Value)>,
    /// Provider obligations on carrier-type frame slots, closed against the same
    /// frame as type_bounds. These are spec instances, never value types.
    provider_requirements: Vec<RuleProviderRequirement>,
    /// The type parameters the head's introducer declares (`rule cmp[A](…)`), in the
    /// order written, each with the De Bruijn index of the frame slot its occurrences
    /// share — what a citation's bracket binds by name or by position (060.1 §2).
    /// Empty for a clause that declares none.
    type_params: Vec<(Symbol, u32)>,
    /// WI-635: the stored head's `Var::Global`s, in first-occurrence order —
    /// empty when the head is ground. Collected carrier-agnostically at assert
    /// (`push_value_head_entry` → `collect_head_global_vars`) and read two ways,
    /// so the resolver never walks a (potentially large) head per match:
    ///  - `rule_head_has_vars` (`!is_empty`) is the O(1) fact fast-path gate.
    ///  - `with_fresh_vars`' arity-0 legacy path seeds its rename set from this
    ///    cached list instead of re-walking the head every match — and reads no
    ///    term-only `rule_head`, so it is carrier-neutral (a `Value::Node` /
    ///    `Value::Entity` head no longer panics there).
    ///
    /// Meaningful only for the arity-0 fact case the gate consults: a De Bruijn
    /// rule is closed to `Var::DeBruijn` before storage (so this is empty) and is
    /// gated out by `arity > 0` regardless. A non-ground arity-0 fact — the
    /// loader's omitted-field `Term` fills, or a value fact whose children carry
    /// Globals (e.g. an `OperationInfo` whose `type_params` cons-list holds them)
    /// — has a non-empty list and routes through `with_fresh_vars`, freshening
    /// its head vars per match instead of raw-binding their persistent VarIds
    /// into aliasing goals (the arity-0 remnant of the WI-624 leak).
    head_vars: Vec<VarId>,
    /// WI-458 — this head's own source span, or `None` when the loader recorded
    /// none (a synthesized head has no source text). Keyed HERE, on the rule
    /// itself, rather than read back from the `term_spans` side-table: that table
    /// keys on the hash-consed head `TermId`, which two DIFFERENT rules can
    /// share — identical head structure interns once, and `assert_fact` only
    /// dedups when `(term, sort, domain)` ALL match, so same-head/different-domain
    /// facts become distinct rules aliased onto one span (first-write-wins). A
    /// `RuleId` is unique per stored rule, so this cannot cross-file-alias. Set by
    /// the loader right after assert (see `set_rule_head_span`), read by the
    /// typing.rs head-error paths.
    head_span: Option<crate::span::SourceSpan>,
    /// WI-20261121-G8E02 — where the ITEM that wrote this clause is written, for a clause
    /// whose head is not that text: a `constraint`'s reflection row, `Constraint(…)`, which
    /// the loader builds around what the source wrote. A message that names a clause by its
    /// label says where it is written (WI-20261121-MVQP8), and for this clause this is that
    /// place ([`KnowledgeBase::rule_written_site`]). Kept apart from `head_span`, which says
    /// the head IS source text and so puts a fact under the typer's construction check
    /// (`check_fact_constructions`) — which refuses the row of a quantified constraint: its
    /// `LogicalQuery` holds a quantifier's variable as its name, a string, where the field is
    /// a `Symbol` (MEASURED: 43 rows of `wi_tests` refused).
    item_span: Option<crate::span::SourceSpan>,
    /// WI-20260903-FCZ3N — an EQUATION'S RHS AS THE AUTHOR WROTE IT, De Bruijn-closed
    /// beside `head` and `body_nodes`. `None` for every clause that is not a bodyless
    /// equation, and for one whose head no source text produced.
    ///
    /// THE HEAD IS A TERM AND A TERM CANNOT ANSWER TWO OF THE QUESTIONS A FIRE ASKS.
    /// `@[simp]` firing splices the RHS into an operation body as an OCCURRENCE, and
    /// `simp_rewrite::subst_visit` used to re-derive that occurrence from the stored
    /// head term — so every node of it arrived `Synthesized`, at the REDEX's span, with
    /// `dot_chain` clear. Both losses are real and were measured: a dotted paren-less
    /// citation `ns.inner.rel` in a fired RHS reported THREE "expected resolved name"
    /// errors (the per-leaf cascade WI-20260902-4NEKZ removed, back because
    /// `loader_chain_dotted_name`'s provenance gate could no longer read the chain) and
    /// reported them at `trig(5)`, where that name does not appear.
    ///
    /// The occurrence is built where the PARSE NODE is (`Loader::equation_rhs_occurrence`
    /// → `lowered_child_occurrence`), which is WI-20260902-2SZ88's and
    /// WI-20260902-2NXAC's rule for the same class of defect: an occurrence a pass needs
    /// is built from the syntax that produced it, never re-derived from the term.
    ///
    /// Installed after the assert by [`Self::set_rule_equation_rhs_node`], the shape
    /// `head_span` and `type_bounds` already use — the loader has the `RuleId` only
    /// then, and the De Bruijn close needs `globals`, which `finalize_rule_debruijn_nodes`
    /// has just written.
    rhs_node: Option<Rc<NodeOccurrence>>,
    /// WI-5XBBQ — [`ClauseOrigin`]: did the SOURCE TEXT write this clause, or did the
    /// loader derive it?
    ///
    /// `Derived` at construction and flipped by [`KnowledgeBase::mark_source_clause`],
    /// which the loader calls right after asserting a `fact` / `rule` / `constraint`
    /// item — the same shape as `set_rule_head_span` directly above, and for the same
    /// reason: the caller has the `RuleId` only after the assert.
    ///
    /// THE DEFAULT IS THE FAIL-LOUD DIRECTION. A derived clause mis-marked `Source` is
    /// refused by the guardians gate's containment rule and reddens its `good.anthill`
    /// control immediately; a source clause left `Derived` would be silently EXEMPT
    /// from it. So the two source sites are the ones that must say, and everything
    /// else — every host `assert_*` call, every loader emission — is `Derived` without
    /// having to.
    origin: ClauseOrigin,
}

/// Immutable, value-facing view of one loaded program clause.
///
/// This intentionally describes source-resident program text: a body, domain,
/// and metadata have no representation in an extent-owned row. It is the
/// inspection seam for callers that need clauses without exposing `RuleId`.
#[derive(Clone, Debug)]
pub struct ProgramClause {
    pub head: crate::eval::value::Value,
    pub body_nodes: Vec<Rc<NodeOccurrence>>,
    /// Which syntactic form produced this clause — see [`ClauseKind`] (WI-922).
    pub clause_kind: ClauseKind,
    pub domain: Symbol,
    pub meta: Option<TermId>,
    /// Leading De Bruijn slots borrowed from a parent rule frame.
    pub shared_arity: u32,
    /// WI-20261012-ZZ7PH — the TYPED HEAD VARIABLES, as the clause holds them
    /// ([`KnowledgeBase::rule_type_bounds`]): `(De Bruijn index, bound)`, the bound
    /// closed against the clause's frame. A bound is written on a head variable and
    /// nowhere else — `?b: T` in a body is a load error — so a variable that is not
    /// here has none.
    pub type_bounds: Vec<(u32, crate::eval::value::Value)>,
    /// WI-20261012-ZZ7PH — WHICH FRAME SLOTS ARE A DECLARED TYPE PARAMETER, by the
    /// parameter's symbol: `(De Bruijn index, the `T` of an enclosing `sort T = ?`)`.
    /// A relational clause admits the parameter its bound names to its frame, so the
    /// bound `?a: T` is stored as a variable of the clause and says nothing of WHICH
    /// parameter it is; this does. Read where the bounds are, and empty where there
    /// are none: nothing else of a clause holds a type.
    pub frame_type_params: Vec<(u32, Symbol)>,
}

impl ProgramClause {
    pub fn is_fact(&self) -> bool {
        self.body_nodes.is_empty()
    }
}

/// One law of a spec, as [`KnowledgeBase::spec_laws`] reads it.
#[derive(Clone, Debug)]
pub struct SpecLaw {
    /// The name the law is cited by: written (`rule eq_refl: …`, `constraint
    /// compare_congruent: …`), or the one generated for a clause written without
    /// (`gt-PMMH12JG`, WI-20261121-MVQP8). Every clause the loader stores has one
    /// (WI-20261121-G8E02) — a constraint's clause carries the constraint's, which it did
    /// not before — so `None` is a clause asserted at run time, which no law is.
    pub label: Option<Symbol>,
    /// Where the law is written, so a message that names it can say where to find it — a
    /// generated label names no line ([`KnowledgeBase::rule_written_site`]: a constraint's
    /// is the constraint's). `None` for a clause the loader derived.
    pub site: Option<crate::span::SourceSpan>,
    /// Whether its head is an equation — `lhs <=> rhs`, or a guarded `lhs = rhs :- g`.
    pub is_equation: bool,
    pub clause: ProgramClause,
}

/// A structural program-browse match, without exposing the resident rule slot.
///
/// This is deliberately narrower than the resolver's candidate interface: it
/// is for tools that display matching source clauses (for example CLI
/// `query --match`), not for evaluating facts. Ordinary fact readers use
/// [`KnowledgeBase::read_facts`] / [`KnowledgeBase::read_facts_resolved`] and
/// receive values only. The resolver retains its `RuleId` candidates privately,
/// because it must open the selected rule body.
#[derive(Clone, Debug)]
pub struct ProgramClauseMatch {
    pub clause: ProgramClause,
    pub bindings: subst::Substitution,
}

/// The LIVE RuleId at `key` in a ground-fact dedup index, or `None`.
///
/// `None` covers two different situations that both mean "store it": no entry,
/// and an entry naming a RETRACTED rule. The stale entry is deliberate — `retract`
/// only evicts a key when the RuleId there is its own ([`remove_dedup_entry`]), so
/// a retracted-then-superseded key can linger.
///
/// THE TWO INDEXES DISAGREE ABOUT WHAT TO DO NEXT, and this doc describes only the
/// VALUE path. `assert_fact_value` re-points a stale key with `insert`; the Term
/// path in `assert_rule_nodes` still uses `.or_insert(..)` and says so ("We do not
/// overwrite an existing entry"). On the Term path a stale entry would therefore
/// never be re-pointed, and every later assert of that fact would store another
/// duplicate. That is pre-existing (WI-233) and unreached — the flip that could
/// strand an entry is guarded by a `debug_assert_eq!` in `set_rule_body_nodes`,
/// compiled out in release — but the two indexes should not answer this
/// differently, and this note is here so the next reader sees the asymmetry rather
/// than inferring one rule from the other. Liveness is read bounds-checked, the
/// same rule as [`KnowledgeBase::is_rule_alive`].
///
/// One owner because the two indexes now have different key types (WI-815), so
/// `assert_fact` and `assert_fact_value` would otherwise spell this — and its
/// stale-entry subtlety — twice, as they already do for the removal half.
/// WI-20260821-6WVJB — a clause head's FUNCTOR and how many ARGUMENTS it carries,
/// positional and named counted together; a bare head is an application of arity 0.
/// `None` when the head is not an application at all — a literal, a variable, `⊥`.
///
/// Read through `TermView`, so a value head answers as a term head does. The one reader
/// the load's one-arity check and a run-time write's ([`KnowledgeBase::established_arity`])
/// share, so the two cannot count a head differently.
pub(crate) fn head_functor_and_arity<V: term_view::TermView + ?Sized>(
    kb: &KnowledgeBase,
    head: &V,
) -> Option<(Symbol, usize)> {
    match head.head(kb) {
        term_view::ViewHead::Functor {
            functor: f,
            pos_arity,
            named_arity,
        } => Some((f, pos_arity + named_arity)),
        term_view::ViewHead::Ident(f) => Some((f, 0)),
        _ => None,
    }
}

fn live_dedup_hit<K: std::hash::Hash + Eq>(
    map: &HashMap<(K, ClauseKind, Symbol), RuleId>,
    rules: &[RuleEntry],
    key: &(K, ClauseKind, Symbol),
) -> Option<RuleId> {
    let rid = *map.get(key)?;
    // INDEXED, not `get`: a RuleId sitting in a dedup index that is out of bounds is
    // index CORRUPTION, and the read it replaced panicked on it. Degrading to "not
    // alive" would answer "store it", so the map would silently duplicate that fact
    // forever instead of failing — the silent skip CLAUDE.md forbids. (This is why
    // it is not `KnowledgeBase::is_rule_alive`, whose contract is the opposite: it
    // exists for callers that CANNOT guarantee the id is well-formed.)
    (!rules[rid.index()].retracted).then_some(rid)
}

/// Drop `key`'s entry from a ground-fact dedup index, but ONLY when `id` is the
/// RuleId currently sitting there.
///
/// The rid guard is the whole point and is easy to forget: a fact that was
/// retracted and then re-asserted holds a DIFFERENT RuleId at the same key, and
/// evicting it would un-dedup a live fact. WI-815 gave the two indexes different
/// key types (`fact_dedup` on `TermId`, `value_fact_dedup` on `GoalKey`), which
/// would otherwise mean spelling the guard twice in `retract`; one generic owner
/// keeps them from drifting.
fn remove_dedup_entry<K: std::hash::Hash + Eq>(
    map: &mut HashMap<(K, ClauseKind, Symbol), RuleId>,
    key: (K, ClauseKind, Symbol),
    id: RuleId,
) {
    if let std::collections::hash_map::Entry::Occupied(e) = map.entry(key) {
        if *e.get() == id {
            e.remove();
        }
    }
}

/// Collect the ground `TermId` leaves reachable in a value (WI-348 Phase B), for
/// the value-fact refcount helpers. Recurses through `Value::Entity` / `Tuple`
/// children directly and through a `Value::Node` occurrence via `TermView`.
fn collect_value_ground_terms_into(
    kb: &KnowledgeBase,
    v: &crate::eval::value::Value,
    out: &mut Vec<TermId>,
) {
    use crate::eval::value::Value;
    match v {
        Value::Term { id: t, .. } => out.push(*t),
        Value::Entity { pos, named, .. } | Value::Tuple { pos, named, .. } => {
            for c in pos.iter() {
                collect_value_ground_terms_into(kb, c, out);
            }
            for (_, c) in named.iter() {
                collect_value_ground_terms_into(kb, c, out);
            }
        }
        Value::Node(occ) => collect_occ_ground_terms_into(kb, occ, out),
        _ => {}
    }
}

/// Walk a `Value::Node` occurrence through `TermView`, pushing every ground
/// `TermId` child and recursing into nested value / occurrence children. A
/// non-`Functor` head (Const / Ref / Ident / Opaque) carries no ground child.
fn collect_occ_ground_terms_into(
    kb: &KnowledgeBase,
    occ: &std::rc::Rc<node_occurrence::NodeOccurrence>,
    out: &mut Vec<TermId>,
) {
    use term_view::{TermView, ViewHead, ViewItem};
    let pos_arity = match occ.head(kb) {
        ViewHead::Functor { pos_arity, .. } => pos_arity,
        _ => return,
    };
    for i in 0..pos_arity {
        match occ.pos_arg(kb, i) {
            Some(ViewItem::Term(t)) => out.push(t),
            Some(ViewItem::Value(c)) => collect_value_ground_terms_into(kb, c, out),
            Some(ViewItem::Owned(c)) => collect_value_ground_terms_into(kb, &c, out),
            Some(ViewItem::Node(o)) => collect_occ_ground_terms_into(kb, &o, out),
            None => {}
        }
    }
    for sym in occ.named_keys(kb) {
        match occ.named_arg(kb, sym) {
            Some(ViewItem::Term(t)) => out.push(t),
            Some(ViewItem::Value(c)) => collect_value_ground_terms_into(kb, c, out),
            Some(ViewItem::Owned(c)) => collect_value_ground_terms_into(kb, &c, out),
            Some(ViewItem::Node(o)) => collect_occ_ground_terms_into(kb, &o, out),
            None => {}
        }
    }
}

// ── Sort kind ───────────────────────────────────────────────────

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SortKind {
    Sort,
    Enum,
}

// ── Sort operations table ───────────────────────────────────────

/// WI-240 — per-impl-sort operations table. For each impl sort `S`
/// with a `fact Spec[bindings]`, maps each of `Spec`'s declared op
/// short names to the symbol the runtime should invoke: `S.<op>` when
/// the impl overrides with a runnable body, otherwise the spec op
/// itself (`Spec.<op>` — resolved via the spec's rewrite rule or a
/// registered builtin at runtime).
///
/// Built once at load time by `load::build_sort_ops_table` (and, for the
/// `eq_dispatch` field below, `load::build_eq_dispatch_index` right after), once all
/// `SortProvidesInfo` / `OperationInfo` facts are asserted. Dispatch
/// consumers (the typer's `resolve_at_goal`, the eval's
/// `apply_within`) read it via [`KnowledgeBase::sort_ops_lookup`] — a
/// direct table lookup, replacing the prior
/// `format!("{impl_qn}.{op}").or_else(spec_qn)` string-concatenation
/// fallback. See `docs/design/operation-call-model.md` §"Putting it
/// together: dispatch end-to-end".
#[derive(Default, Debug, Clone)]
pub(crate) struct SortOpsTable {
    /// impl sort symbol → (op short-name symbol → target op symbol).
    by_impl: HashMap<Decl, HashMap<Symbol, Symbol>>,
    /// WI-616 — semantic-equality dispatch index: value-head functor →
    /// the carrier's `eq` override op. Built by `load::build_eq_dispatch_index`
    /// for every sort with exactly one `eq` supplier — its own member
    /// (`typing::carrier_own_op` filters: not the `PartialEq.eq` spec op, parented
    /// by the sort itself), a retroactive instance fact's op binding, or (WI-837) a
    /// witness sort's; two DISTINCT suppliers is a load error, not a silent pick.
    /// `load::EqDispatchIndex` owns that criterion. Keys are the
    /// sort's entity constructors and its SELF-RETURNING ops (the shapes its
    /// values are made of — `Set.insert`/`Set.empty`; a non-self-returning
    /// op like `Map.get` returns a DIFFERENT sort's value and must not key
    /// dispatch here). NO RUN-TIME READER ASKS IT BY A VALUE'S HEAD (WI-20261105-CBRD2): a
    /// typed comparison carries its member, and one no type reached is an error. Its values
    /// answer which operations are a carrier's `eq` ([`KnowledgeBase::is_eq_dispatch_target`]).
    eq_dispatch: HashMap<Symbol, Symbol>,
    /// Every carrier's `eq` member — keyed in [`Self::eq_dispatch`] or not — each under its
    /// symbol and its canonical copy, with whether every carrier whose `eq` it is provides
    /// `Eq` and the member is typed at it: then
    /// identical operands are equal by `eq_refl` and the member is not asked
    /// (kernel-language.md §8.3). Rebuilt by `load::build_eq_dispatch_index`.
    eq_members: HashMap<Symbol, EqLaw>,
    /// WI-20261201-TX62Q — each carrier's `eq`, by the carrier's canonical symbol: its own
    /// member or the operation a provision binds, for EVERY carrier
    /// `load::build_eq_dispatch_index` finds one `eq` for — keyed by its values' shapes in
    /// [`Self::eq_dispatch`] or not (a host carrier has no constructor, and `Function` no
    /// operation returning it). Rebuilt with [`Self::eq_members`].
    carrier_eq_member: HashMap<Symbol, Symbol>,
    /// Each sort that provides `Eq`, by its canonical symbol, and whether under a condition:
    /// the law at an instance a dictionary names ([`KnowledgeBase::dictionary_is_lawful`]).
    /// Rebuilt with [`Self::eq_members`].
    eq_carriers: HashMap<Symbol, crate::kb::load::CarrierEq>,
    /// WI-20261020-NNQ1S / WI-20260930-FB53M — `(carrier, spec operation)`, both canonical,
    /// where the carrier's own member of the operation's short name does NOT supply it: the
    /// operation has an implementation of its own (a body, a builtin) and the member does not
    /// fit it at that carrier, so it is another operation of the same name. Every reader of a
    /// carrier's own member goes through `typing::carrier_own_op`, which passes such a member
    /// over. Filled by `typing::record_members_that_supply_nothing` after each build of the
    /// table above.
    supplies_nothing: HashSet<(Symbol, Symbol)>,
    /// WI-20261126-Q1WE9 — `(witness, spec operation, provision)`, the two symbols canonical,
    /// where the witness's own member of the operation's short name does NOT supply it at one of
    /// the witness's provisions of the spec: it does not fit the operation there — a composite's
    /// own `eq`, written or derived, typed by the composite. The verdict above is the witness's
    /// own, reached at any of its provisions; this one is per witness provision.
    ///
    /// PER PROVISION, NOT PER CARRIER WITNESSED (WI-20261126-QG6ZR): one witness may provide a
    /// spec at two applications that share the carrier dispatch files them at — `Show[T =
    /// Box[E = Int64]]` and `Show[T = Box[E = String]]` at `Box`, `Sp[A = Other, B = Int64]` and
    /// `Sp[A = W, B = Int64]` at `Int64` — and a member fitting one does not fit the other. Keyed
    /// by the carrier, one misfit made the member supply nothing at both (MEASURED, a call that
    /// fits answered the default's 0 where the member's 7 runs).
    /// Read by the witness route (`typing::witness_own_op`); filled beside the set above.
    witness_supplies_nothing: HashSet<(Symbol, Symbol, RuleId)>,
}

/// Where the law `eq_refl` decides a call of a carrier's `eq` member on identical operands
/// ([`KnowledgeBase::eq_law_of_member`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EqLaw {
    /// At every call: the member is typed at carriers that each provide `Eq`.
    Always,
    /// Only at an equality call, which the typer pins to it at one of the carriers it is the
    /// `eq` of: the member has type parameters of its own, so it is called at other types too,
    /// where `Eq` says nothing.
    AtItsCarriers,
    /// Never: a carrier whose `eq` it is provides no `Eq`.
    Never,
    /// A derived member of a carrier that provides `Eq` under a condition or not at all: two
    /// identical operands are equal by the law where the instance the call is entered at is
    /// lawful ([`KnowledgeBase::dictionary_is_lawful`]) — the member compares field by field,
    /// each at its own member, so its own answer there is the same.
    ByItsFields,
}

// ── KnowledgeBase ───────────────────────────────────────────────

/// WI-20260825-6RRVA — which part of a clause head a name the post-load check judges is
/// written in ([`KnowledgeBase::record_head_name_site`]). The two are refused by one
/// authority in two sentences: an argument is a pattern the head matches, a replacement is
/// what an equation says its subject equals.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum HeadNamePosition {
    /// An argument of the head, or of an equation's subject.
    Argument,
    /// Inside an equation head's replacement — the right-hand side of `<=>`, `=` or `===`.
    Replacement,
}

/// One name the loader met in a clause head that the post-load undefined-name check
/// judges ([`KnowledgeBase::record_head_name_site`]).
#[derive(Clone, Copy, Debug)]
pub(crate) struct HeadNameSite {
    /// A compound's functor, or the bare intern of a paren-less dotted name.
    pub name: Symbol,
    /// Where it is written.
    pub at: crate::span::SourceSpan,
    /// Which part of the head it is written in.
    pub position: HeadNamePosition,
    /// A paren-less dotted name (`Bogus.zero`) rather than a compound's functor. Such a
    /// name is a declaration of its own where a paren-less fact head files a proposition
    /// under it (`fact Bogus.zero`), which only the discrimination tree holds.
    pub paren_less: bool,
}

/// One goal of an effect guard, as the loader lowered it, for the post-load undefined-name
/// check ([`KnowledgeBase::record_effect_guard_site`]).
#[derive(Clone, Debug)]
pub(crate) struct EffectGuardSite {
    /// The goal, as the guard stores it.
    pub goal: TermId,
    /// Where the goal is written.
    pub at: crate::span::SourceSpan,
    /// The functors in the goal written as a dot on a value (`xs.isEmpty` in
    /// `xs.isEmpty()` over a parameter `xs`), as written. Nothing dispatches a dot in a
    /// guard, so such a functor names nothing, and its repair is to apply the operation to
    /// the value, not to import a name.
    pub dots_on_values: Vec<String>,
}

/// Proposal 062 — one `requires <goal>` of a sort, as the loader lowered it, for the
/// post-load check ([`KnowledgeBase::record_sort_goal_declaration`]).
#[derive(Clone, Debug)]
pub(crate) struct SortGoalDeclaration {
    /// The sort that declares the goal.
    pub sort: Symbol,
    /// The goal, as its `SortGoalInfo` fact holds it.
    pub goal: TermId,
    /// Where the goal is written.
    pub at: crate::span::SourceSpan,
}

/// WI-835 — one written parameterized type instantiation (`Map[K = Float, V =
/// Int64]`), as the post-load use-site checks need it: the base sort, the
/// bindings that name a CARRIER, and where the base name was written.
///
/// Recorded by the type lowerings that have a `TypeExpr::Parameterized` arm —
/// `type_expr_to_child` (ordinary type positions) and `sort_binding_to_value` (a
/// type written as a binding VALUE inside a sort's `requires` / `provides` clause) —
/// and, for a type nested in an OPERATION's `requires`, which no type lowering reads, by
/// `convert_term` at the bracket ([`SiteOrigin::OperationRequires`]). Each records, because "the sole
/// type lowering" is not one function: `type_expr_to_value`'s doc says it is, but the
/// spec-clause path builds its own `SortView` and never routes through it, so a `requires
/// Spec[C = Map[K = Float]]` escaped a check keyed on the ordinary lowering alone.
///
/// The BINDINGS are recorded, not the assembled type term, for two reasons. The
/// lowering has already mapped positional arguments onto declared parameter names,
/// so a consumer that re-decomposed the term would duplicate that mapping (and its
/// positional half would be dead code, since the assembled term carries named args
/// only). And a DENOTED-bearing instantiation (`Buf[T = Int64, N = 3]`) has no
/// ground term at all — it rides as a `Value::Node` — yet its non-denoted siblings
/// still bind carriers: recording the term dropped `K = Float` from `Map[K = Float,
/// V = Buf[T = Int64, N = 3]]` entirely, so an unrelated value-in-type argument
/// silently disabled the lawful-key check.
#[derive(Clone, Debug)]
pub(crate) struct ParameterizedSite {
    /// The sort being instantiated (`anthill.prelude.Map`) — the sort whose parameters the
    /// bindings name, so for an application of a CONSTRUCTOR (`Option.some[T = Int64]`) its
    /// sort, never the constructor ([`KnowledgeBase::type_arg_owner`], WI-20260929-AAQT5):
    /// the readers ask this symbol what it requires of its parameters.
    pub base: Symbol,
    /// EVERY binding, by DECLARED parameter name (positionals already mapped),
    /// CARRIER-FAITHFULLY: a ground type as `Value::Term`, a `denoted`-bearing one
    /// (`Modify[clock]`, `Vector[Int64, 3]`) as the `Value::Node` it actually is — or, at an
    /// operation's `requires`, the clause's term, a value's name there being its `denoted`
    /// term (the clause holds no literal yet, WI-20261012-6SAAP).
    ///
    /// WI-20260831-V25N3 WIDENED THIS FROM GROUND-ONLY, and the reason is that ONE
    /// FIELD WAS ANSWERING TWO QUESTIONS. WI-835 recorded only `TermId`s, on the
    /// ground that "a `denoted` binding stands a VALUE in a type-argument position,
    /// so it carries no `requires Spec[param]` obligation" — true of a bare value at
    /// the `Eq`-key question, and FALSE of "what row did the author write". A row is
    /// poisoned to `Value::Node` by ONE denoted element, so `Spec[E = {Beep,
    /// Modify[clock]}]` dropped its whole `E` binding and the unregistered `Beep`
    /// beside the lawful place went unjudged — MEASURED loading clean, while the same
    /// row in a `provides` clause was refused.
    ///
    /// So the field records what was WRITTEN and each consumer applies its own
    /// filter: [`crate::kb::typing::check_use_site_requires_eq`] drops a binding that
    /// IS a value at its root (`N = 3` names no carrier to look up) and judges a TYPE
    /// that holds one like any other key (`K = Buf[T = Float, N = 3]` is refused as
    /// its `N = Bool` twin is, WI-20260929-TJ3G4), and `check_written_row_bindings`
    /// reads every one it is handed ([`WrittenTypeSites::for_row_check`]).
    pub bindings: SmallVec<[(Symbol, crate::eval::value::Value); 2]>,
    /// Where the base name was written, for a `path:line:col` diagnostic. Carries the
    /// `SourceId`: byte offsets alone repeat across files.
    pub span: SourceSpan,
    /// Which walk recorded it — see [`SiteOrigin`].
    pub origin: SiteOrigin,
    /// WI-20261102-7AB56 — the operation the type is written in, its signature or its body:
    /// its declared parameters are receivers a projection written there can name, so a key
    /// `Set[T = x.E]` is read at `x`'s declared type. A binder of the body is a symbol of
    /// its own, never a parameter's, so a projection off one is not read as off the
    /// parameter it shadows. `None` outside an operation.
    pub operation: Option<Symbol>,
}

/// Which walk recorded a [`ParameterizedSite`], by which [`WrittenTypeSites`] hands it to
/// the checks that read it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SiteOrigin {
    /// A type lowering, at the type as written.
    TypeLowering,
    /// WI-20260929-TJ3G4 — a bracket written as a type argument in a goal of an operation's
    /// `requires`, as `Loader::convert_term` builds it, its bindings read through the type aliases they
    /// name. The clause is lowered as a term, so no type lowering records it, and the
    /// use-site `Eq` check had nothing of it: `requires Holder[C = Map[K = Float, V =
    /// Int64]]` loaded.
    OperationRequires,
}

/// One load's [`ParameterizedSite`]s, in the order recorded, handed to each check as the
/// sites it reads — each origin routed by a `match`, so a new [`SiteOrigin`] is routed where
/// it is added and no reader filters the list itself.
pub(crate) struct WrittenTypeSites {
    sites: Vec<ParameterizedSite>,
}

impl WrittenTypeSites {
    /// Every site — the `Eq`-key check's: a type an operation's `requires` holds is a key
    /// like one its signature does.
    pub(crate) fn for_eq_key_check(&self) -> &[ParameterizedSite] {
        &self.sites
    }

    /// Every site — the sort-goal check's (proposal 062): an instance of a sort is held to
    /// its goals wherever it is written.
    pub(crate) fn for_sort_goal_check(&self) -> &[ParameterizedSite] {
        &self.sites
    }

    /// The written-row check's: not an operation's `requires`, which it reads whole, as
    /// stored (its source 3) — handed these as well, it reported one label twice (MEASURED,
    /// WI-20260929-TJ3G4's /code-review).
    pub(crate) fn for_row_check(&self) -> impl Iterator<Item = &ParameterizedSite> {
        self.sites.iter().filter(|site| match site.origin {
            SiteOrigin::TypeLowering => true,
            SiteOrigin::OperationRequires => false,
        })
    }
}

/// WI-20260913-KXNEX — one `provides` clause AS WRITTEN, recorded so the post-load
/// carrier check can ask whether it names a carrier at all.
///
/// A SEPARATE REGISTRY FROM THE PROVISION RELATION, and that is the whole point: the
/// relation holds DERIVED rows beside written ones (`eq_derive::run`'s `NonEq`,
/// `derive_forwarded_provisions`' conversions) and a derived row binds whatever its
/// deriver bound. The rule being enforced is about what an AUTHOR wrote, so the check
/// reads the authors' clauses directly rather than filtering the relation by a
/// growing list of "not this producer either" — the negative-filter shape that WI-838
/// is the standing warning about.
///
/// IT IS EVERY WRITTEN PROVISION, not a subset, and that is a property of the surface
/// rather than of this registry: WI-20260917-S8JYF made `provides` the ONLY spelling of
/// a provision at both levels, so there is no `fact Spec[…]` route left to record. A
/// `fact` is an ordinary fact wherever it stands, and a carrier with no body of its own
/// writes its clause in a `namespace <Carrier>` SECONDARY ENTRY — which reaches this
/// same recorder, because the loader takes the entry's address as the provider.
#[derive(Clone, Debug)]
pub(crate) struct WrittenProvidesClause {
    /// The sort whose body the clause stands in — the PROVIDER, which a `provides`
    /// clause names by WHERE it is written (§5.1).
    pub provider: Symbol,
    /// The spec base the clause names (`anthill.prelude.Stream`), when it resolves.
    /// The check needs it to ask which parameter the spec's carrier goes in.
    pub spec: Symbol,
    /// The spec reference AS WRITTEN, lowered. Kept whole rather than pre-decoded
    /// into a binding list: which parameter is the carrier is a question about the
    /// spec's OPERATIONS, and under cross-file mutual recursion (WI-321) those need
    /// not have loaded when this clause did. Record now, decide once the KB is whole.
    pub spec_view: crate::eval::value::Value,
    /// Where the clause was written, for a `path:line:col` diagnostic. Carries the
    /// `SourceId`: byte offsets alone repeat across files.
    pub span: SourceSpan,
}

/// WI-20260923-ZBWMC — one use of the bare-spec sugar `Spec.Member` (WI-201) that a
/// carrier block's own provisions decided, for `typing::check_bare_spec_narrowings`.
///
/// RECORDED, because the block is not the whole carrier. A sort's provisions are the
/// SORT'S wherever they are written (059): its body, a `namespace <Sort>` entry, another
/// file. The loader narrows from the block it is in, and only once every file has loaded
/// can a check ask whether the carrier provides `Spec` anywhere else with `Member` bound
/// to something different — which makes the member ambiguous, and the narrowing wrong.
#[derive(Clone, Debug)]
pub(crate) struct BareSpecNarrowing {
    /// The sort whose block the operation is written in.
    pub carrier: Symbol,
    /// The spec named at the use, as the sugar resolved it.
    pub spec: Symbol,
    /// The member, by its interned short name (`State`).
    pub member: Symbol,
    /// The carrier the block's provisions bound the member to, or `None` when they bound
    /// it to several — already ambiguous in the block itself.
    pub narrowed: Option<TermId>,
    /// The use, for a `path:line:col` diagnostic.
    pub span: SourceSpan,
}

/// WI-20261005-KSSA4 — one sort NAME a rule writes where it types a value, for
/// `typing::check_rule_sort_uses`.
///
/// RECORDED, because the loader cannot say what the name means there. `?x: Summable` types
/// the variable at a spec whose operations receive on its parameter `T` — a type no value
/// has — while `?x: Stream` types it at a sort a `List` is; and `?x: Summable.T` requires
/// `Summable` of the matched value's sort only where `T` is the parameter `Summable`
/// receives on. Which of these a sort is depends on its operations and its provisions,
/// in whichever file they stand.
#[derive(Clone, Debug)]
pub(crate) struct RuleSortUse {
    /// The sort the rule names.
    pub sort: Symbol,
    /// Where, and in which spelling.
    pub site: RuleSortSite,
    /// The use, for a `path:line:col` diagnostic.
    pub span: SourceSpan,
}

/// The positions of a rule that type a value at a written sort ([`RuleSortUse`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RuleSortSite {
    /// `?x: Sort`, or `x: Sort` in the parameter form — the sort anywhere in a head
    /// variable's bound.
    HeadBound,
    /// `?x: Sort.member` — the member of a spec named in a head variable's bound, which
    /// is that spec required of the matched value's sort.
    HeadMember(Symbol),
    /// `domain(?x, Sort)` written in a body — the sort anywhere in the goal's type.
    DomainGoal,
}

/// WI-840/WI-841 (058 §4.7) — one NAMED requirement slot of an operation or a sort:
/// `requires O: Ord[T = E]`. See [`KnowledgeBase::named_requirement_slots`] for the
/// two lists `slot` indexes and why `spec_base` is recorded beside it rather than
/// derived from it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NamedRequirementSlot {
    /// The name the author gave the slot — an ordinary type parameter of the owner
    /// by the time this is recorded, so it is also a call-bracket key (§4.2 rule 1).
    pub binder: Symbol,
    /// The slot's POSITION: for a sort, its requirement's place in the sort's chain
    /// (settled once the requirement facts are final —
    /// [`KnowledgeBase::settle_named_requirement_slots`]); for an operation, its goal's
    /// place in the operation's written `requires` list.
    pub slot: usize,
    /// The base sort of the spec the slot demands (`Ord` in `O: Ord[T = E]`).
    /// `None` only when the declaration's spec had no resolvable base — a shape the
    /// converter already refused (`requires <name>: <not a spec>`), kept as an
    /// option rather than a panic so a malformed declaration still loads its
    /// siblings.
    pub spec_base: Option<Symbol>,
    /// WI-20261013-0K8WD — a SORT's slot: which of the sort's FACTS on `spec_base` its
    /// line states, counted among those in fact order — a sort stated twice at one
    /// type is one fact. It is what the chain finds the name's fact by
    /// (`typing::collect_sort_requires`), and two slots share it where their lines
    /// state one fact under two names. `None` for an operation's slot, whose `slot` is
    /// a place in the operation's own `requires` list.
    pub of_base: Option<usize>,
}

/// WI-873 — the identity of one classified call site: the operation whose body
/// holds the call, the functor the call is spelled with, and the call's span.
///
/// THE KEY OF [`KnowledgeBase::dispatch_rewrites`], and picking it is the whole of
/// WI-873. The pass that records rewrites walks operation BODIES, which are
/// `NodeOccurrence` trees — there is no "original apply `TermId`" to key by, so
/// `req_insertion` used to synthesize one (`apply(fn = Ref(functor), args = nil())`)
/// and key by that. Terms are hash-consed, so that key named the CALLEE and nothing
/// else: every call site of one spec op in the image shared it, and the recorders'
/// idempotence guard dropped all but the first.
///
/// Each field earns its place for a different reason, and saying so plainly matters
/// more than a tidier story:
///
/// - `op` is the handle a CONSUMER needs. "The rewrite for this spec op" is not a
///   question the KB can answer for a caller who means their own fixture's, because
///   one spec op is deferred from many bodies; "the rewrite for this spec op in THIS
///   operation" is. Every test that reads one rewrite selects by it.
/// - `span` carries most of the injectivity — MEASURED over stdlib + `anthill-stl` +
///   one fixture: 47 classified sites, 47 distinct spans.
/// - `functor` is free (the pass already holds it) and can only SPLIT keys, never
///   merge them. It also makes an entry self-describing without a term lookup.
/// - `nth_at_span` is what closes the gap the other three leave, and it is NOT
///   defensive: see its own doc for the `@[simp]` program that collides without it.
///   With it the key is injective BY CONSTRUCTION, which is why nothing asserts
///   distinctness on the load path — there is no residual case left to announce.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CallSite {
    /// The operation whose body holds the call — `req_insertion::run` walks
    /// [`KnowledgeBase::op_bodies_iter`], so this is that walk's key, not something
    /// re-derived from the occurrence (whose own `owner` is `None` on every one of
    /// those 47 classified expression nodes — measured at WI-873).
    pub op: Symbol,
    /// The functor the call site is spelled with: the SPEC op for a deferred or
    /// abstract call, the impl for one already pinned at the source.
    pub functor: Symbol,
    /// The call's source span, with file identity.
    pub span: SourceSpan,
    /// WI-873 — WHICH of the calls sharing this `(op, functor, span)`: `0` for the
    /// only one, `1`, `2`, … for further ones in `req_insertion`'s walk order.
    ///
    /// A SPAN IS NOT UNIQUE PER CALL, and the case is a real program rather than a
    /// theoretical one. DRIVEN at WI-873 (found in review of the first patch, which
    /// had only `(op, functor, span)`). Without this field the colliding call's rewrite
    /// is lost — the WI-873 defect recurring one coordinate over, at a key that had
    /// merely stopped naming the callee and started naming the source position.
    ///
    /// WHICH PROGRAM COLLIDES MOVED AT WI-20260903-FCZ3N. The shape this note used to
    /// give was TWO CALLS IN ONE `@[simp]` RHS: `substitute_to_occurrence` built every
    /// node of the RHS from the single redex occurrence and `synthesized_expr` inherited
    /// that span, so `rule both(?a, ?b) <=> and(eq(?a, ?b), eq(?b, ?a)) @[simp]` expanded
    /// into two classified applies at one `(op, functor, span)`. A fired RHS now keeps
    /// the span its AUTHOR wrote, so those two `eq` calls carry two spans and no longer
    /// collide (`wi873_…_test::a_simp_expansion_with_two_calls_is_two_entries` asserts
    /// their distinctness now). What collides instead is the mirror — ONE written call
    /// spliced at N REDEXES:
    ///
    /// ```anthill
    /// operation both(a: T, b: T) -> Bool = true
    /// rule both(?a, ?b) <=> eq(?a, ?b) @[simp]
    /// operation drive(a: T, b: T) -> Bool = and(both(a, b), both(b, a))
    /// ```
    ///
    /// which cannot stop colliding: one authored span is all there is.
    /// `…::one_rule_fired_at_two_redexes_collides_on_one_span` is the pin, and its own
    /// back-out (`r.nth_at_span = 0`) fails it at `got 1`.
    ///
    /// Stable across re-runs of the pass (which is what the recorders' idempotence
    /// needs): the ordinal comes from a deterministic walk of a fixed occurrence tree,
    /// and it is scoped to the colliding group, so walk order cannot reach a singleton.
    /// RE-MEASURED after FCZ3N, because moving the collision class is exactly what could
    /// have invalidated that: the stamp is `0` for every call in the stdlib /
    /// `github-todo` corpora and across `anthill-todo` (488 loads), and over the whole
    /// `wi_tests` corpus (5 551 loads) exactly ONE entry is non-zero — the fixture
    /// written to drive it.
    pub nth_at_span: u32,
}

/// WI-873 — what one [`CallSite`] was rewritten to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DispatchRewrite {
    /// The rewritten term: `apply(fn = <impl>, …)` for a pinned call,
    /// `apply_within(fn = …, args = …, requirements = [<dict>])` for one that
    /// carries a requirement dictionary.
    pub rewritten: TermId,
    /// The spec op the call was spelled with — its provenance.
    pub spec_op: Symbol,
}

/// WI-20260906-7YPGM — the carrier [`KnowledgeBase::reify`] rebuilds a σ-MOVED
/// application on. The two answers are the same answer: an `Entity` spine and its
/// interned `Term::Fn` twin read identically through
/// [`crate::kb::term_view::TermView`], index to the same `DiscrimKey`s, and
/// fingerprint to the same [`crate::kb::term_view::GoalKey`]. Only the STORAGE
/// differs, and the choice is the CLAUDE.md representation note applied:
///
///  - `HashConsed` — the ASSERT and ANSWER sides. What they build is persistent,
///    heavily-shared structure (a stored fact, a binding handed out), which is
///    what hash-consing pays off for.
///  - `Transient` — the resolver's GOAL WALK. A σ-applied goal lives for one
///    resolution step (memoized back into `goals[0]` for this frame's retries,
///    then dropped), so interning it is pure cost — and worse than cost when a
///    substituted leaf is still an UNBOUND variable: `with_fresh_vars` mints a
///    new `VarId` per clause opening, so `Term::Var(Global(fresh))` can never
///    dedup and the store grew +2 per resolve of a `Value::Term` conjunction, for
///    ever, under a store that is monotone by design (WI-SPGBP). MEASURED on
///    `[loose(?x, ?y), simple(?y)]`; pinned flat by
///    `wi_7ypgm_goal_walk_flatness_test`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ReifyCarrier {
    /// Lower an all-leaf rebuild to a hash-consed `Term::Fn` via
    /// [`KnowledgeBase::fn_value`].
    HashConsed,
    /// Rebuild as a `Value::Entity` spine; touch the store not at all.
    Transient,
}

/// What a type parameter's name that was minted for it alone stands for
/// ([`KnowledgeBase::minted_param`]). Such a name reads as written and is no other symbol's
/// equal; a name with no entry is a parameter a bracket or a sort declares.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MintedParam {
    /// The parameter the member sugar mints for `head.Member` in a signature (`llm:
    /// Llm.C`), `head` being the spec or the alias the member was reached through.
    ///
    /// `at` — WI-20261020-DNX0E: where the name is the member a body's `requires` clause
    /// leaves unwritten, of its instance at a type parameter the scope declares
    /// ([`KnowledgeBase::mint_instance_member_name`]), that parameter's canonical variable: such
    /// a member is the projection `P.Member` the signature writes.
    Member { head: Symbol, at: Option<VarId> },
    /// A variable an operation's signature writes in a parameter type (`via(b: Box[?t])`).
    Inline,
    /// The unknown a body check opens for a slot its signature leaves unwritten inside a
    /// parameter's type (`xs: List[T = Box]`'s `Box.V`): no clause can name it. `slot` is
    /// the sort's parameter the slot is (`Box.V`).
    UnwrittenSlot { slot: Symbol },
    /// An open slot of a boundary's type pattern (proposal 071 §1.6): a slot the labels the
    /// pattern is read from leave open, or the whole pattern `?`. To the one test a pattern
    /// runs (`typing::type_pattern_admits`) and to the evidence the typer builds for it, its
    /// rigid admits every type; to every other reader it is a type not known. Printed `?`.
    PatternSlot,
}

/// WI-20260924-SNJPR — one type alias the scan declared, awaiting its head
/// ([`KnowledgeBase::alias_heads`]).
#[derive(Clone, Debug)]
pub(crate) struct ScanAliasDecl {
    /// The scope the declaration is written in — where its target name resolves.
    pub(crate) scope: ScopeId,
    /// The file that wrote it, so the target resolves through that file's imports.
    pub(crate) source: crate::span::SourceId,
    /// The target's base name as written (`Store` of `Store[State = WIS]`).
    pub(crate) target: String,
}

pub struct KnowledgeBase {
    // Term storage (hash-consed, refcounted)
    pub(crate) terms: TermStore,
    pub(crate) symbols: SymbolTable,

    /// WI-628 — TEST-ONLY override of the CLOSED carrier-`eq`/`neq` sub-proof depth
    /// budget ([`Self::prove_rule_predicate`], default [`Self::DEFAULT_SEM_EQ_SUB_DEPTH`]).
    /// Production always uses the const (a fixed, generous budget — 100_000, so a
    /// legitimate compare truncates only for very large operands, degrading to
    /// UNDECIDED, never a wrong verdict); this `cfg(test)` field lets a unit test
    /// force truncation in a handful of steps instead of a 100k-step loop, WITHOUT
    /// widening production KB's mutable surface with a soundness-critical knob.
    #[cfg(test)]
    pub(crate) sem_eq_sub_depth: usize,

    // Rules (facts are rules with empty body)
    rules: Vec<RuleEntry>,

    // Indexes — all maintained atomically by assert/retract.
    //
    // WI-922 — there is deliberately no index on [`RuleEntry::clause_kind`].
    // One was maintained from the first commit until WI-922, as
    // `by_sort: HashMap<Symbol, Vec<RuleId>>`, and its name was the original
    // defect: the stage-0 design (`docs/rust-term-store-design.md`) specified it
    // as "all facts of a given sort (including its entities)" and proposal 010
    // planned a user-facing `by_sort(Color)` on top of it, but the loader — its
    // only producer — never filed a clause under a sort. It files the clause
    // KIND, so the index answered "which clauses are of kind K" from the first
    // commit onward while its name promised something else.
    //
    // Naming it honestly is what showed it should not exist. A kind is a
    // FILTER, not a selector: of its readers, `rule_heads_for_sort` selects on
    // `by_domain` (far more selective) and merely filters on the kind; the proof
    // tests want `rules_by_functor`; and the last one, `hint_cites_for`, runs
    // once per Z3 dispatch and discriminates on a `hint` meta flag anyway. One
    // cold caller does not pay for a map pushed at every assert and
    // retain-scanned at every retract. Filtering a live-clause walk on a `Copy`
    // enum is the cheaper and clearer answer. The sort question, meanwhile, has
    // three correctly-keyed homes of its own — `is_entity_of` (what proposal
    // 010's `sort_query` lowers to), `guards_by_sort` (constraint triggering,
    // via `view_to_trigger_sort`) and `sort_info_index` (the typer's SortInfo
    // lookup) — and none of them was ever this.
    rules_by_functor: HashMap<Symbol, Vec<RuleId>>,
    by_domain: HashMap<Symbol, Vec<RuleId>>,
    rules_by_label: HashMap<Symbol, Vec<RuleId>>,
    /// WI-20261121-G8E02 — every symbol [`Self::derived_label`] minted: the loader's names
    /// for the clauses it derives, which no source declared. What a reader of the names a
    /// load introduced leaves out (`KB.layer_symbols`), as `KB.layer_clauses` leaves out
    /// the derived clauses themselves. MONOTONE, as the symbol table's definitions are.
    derived_labels: HashSet<Symbol>,
    /// Rule slots allocated when the last load finished: a `RuleId` below it was
    /// produced by loading source, one at or above it was asserted afterwards — a
    /// defining rule synthesized at proof time (WI-669/687), a structured-proof
    /// step, a runtime assert. `None` until a load completes. Read through
    /// [`Self::is_loaded_rule`].
    loaded_rule_frontier: Option<usize>,

    /// WI-812: per-functor count of currently-indexed BODIED rules (non-facts) —
    /// maintained in lockstep with `rules_by_functor` at each of its three
    /// mutation sites (`push_value_head_entry`, `retract`, `unindex_functor`).
    /// Backs the O(1) [`Self::has_bodied_rule`] gate that [`Self::read_facts`]
    /// reads for its blanket bodied-rule refusal, so the common (pure-table) read
    /// proves the ABSENCE of a bodied rule with one map lookup instead of a
    /// `rules_by_functor` bucket scan + per-row `is_fact`. A COUNT (not a
    /// bool/set) so dropping one of several bodied rules under a functor leaves
    /// the flag correctly set. Entries at zero are removed, so the map holds only
    /// functors that currently have ≥1 bodied rule.
    bodied_rule_counts: HashMap<Symbol, u32>,

    // Entity-of indexes: entity → parent sort (1-level, non-transitive).
    // Materialized indexes for EntityOf(entity, parent) facts.
    sort_entities: HashMap<Decl, Vec<Symbol>>, // sort → its entity constructors (WI-697 finished: by SYMBOL)
    entity_parent: HashMap<Decl, Symbol>, // entity ctor SYMBOL → its parent sort NAME (WI-697, both halves)
    sort_info: HashMap<Decl, SortKind>,

    // Discrimination tree index for structural term matching
    discrim: SubstTree<RuleId>,

    // WI-233: dedup index for ground facts (body-empty rules) with a
    // `Value::Term` head. Keyed by (head, clause_kind, domain) so `assert_fact`
    // can short-circuit on a duplicate in O(1) instead of scanning
    // `by_clause_kind[kind]` linearly. Pre-WI-233 the scan averaged ~180 entries
    // per call on a stdlib load; this index brings it to a single hash lookup.
    //
    // A hash-consed `TermId` IS the structural identity of a `Term` head, so this
    // stays the O(1) key it has always been. A `Node`/`Entity` head has no such
    // id and keys `value_fact_dedup` instead (WI-815).
    fact_dedup: HashMap<(TermId, ClauseKind, Symbol), RuleId>,

    /// WI-815: the same dedup index for a `Node`/`Entity`-carrier ground-fact
    /// head, keyed by its carrier-agnostic [`GoalKey`] structural fingerprint.
    ///
    /// THE RULE: the two spaces are DISJOINT — a `Value::Term` head and a
    /// structurally-identical `Node`/`Entity` head do NOT dedup against each other,
    /// where pre-WI-815 they could (the value key was materialized into
    /// `fact_dedup`). That is deliberate, not incidental, and is pinned by
    /// `wi815_the_two_key_spaces_are_disjoint`. It is sound in the only direction
    /// that matters: splitting can only LOSE a dedup (a miss — the duplicate is
    /// stored), never collapse two facts into one.
    ///
    /// Keeping ONE space would have meant fingerprinting every `Term` head too,
    /// trading an O(1) interned id for a walk plus a `Vec` alloc on the load path
    /// — and a hash-consed `TermId` already IS a `Term`'s structural identity, the
    /// case CLAUDE.md's representation note names as where hash-consing pays.
    ///
    /// Evidence that the split costs nothing in practice (a corpus-wide
    /// cross-carrier hit count of zero) is in
    /// `docs/design/value-facts-carrier-agnostic-resolver.md` §Delivered, not
    /// restated here — it is a measurement of one moment, and the rule above is
    /// what a maintainer must not break. See [`Self::value_fact_dedup_key`].
    value_fact_dedup: HashMap<(term_view::GoalKey, ClauseKind, Symbol), RuleId>,

    // Builtin dispatch: functor symbol → builtin tag
    builtins: HashMap<Symbol, BuiltinTag>,
    /// The primitive that runs a carrier's host-mapped member of a spec operation, keyed by
    /// the spec operation (`PartialOrd.gt` ↦ [`BuiltinTag::Gt`]). Not a builtin: a goal on
    /// the spec operation dispatches like any spec operation's, and only the carrier member
    /// it lands on is one ([`load::derive_carrier_builtin_tags`] tags it from this table).
    spec_op_primitives: HashMap<Symbol, BuiltinTag>,

    // Entity field registry: functor symbol → ordered field names.
    // Populated during load_entity, used by convert_term for partial named-arg expansion.
    pub(crate) entity_fields: HashMap<Decl, Vec<Symbol>>,

    // Set of functor symbols that are constructors (entities with a parent sort).
    // Populated by register_entity_of, used by is_constructor_symbol for O(1) lookup.
    constructor_symbols: HashSet<Decl>,
    /// WI-20260904-B8ESG — one per name the loader met in a clause head that the post-load
    /// undefined-name check judges. See [`Self::record_head_name_site`].
    head_name_sites: Vec<HeadNameSite>,
    /// The equations whose replacement the post-load undefined-name check refused
    /// ([`Self::refuse_replacement`]). The typer fires none of them: the refusal is the
    /// report, and a fired copy would report its text again at each call it rewrites.
    refused_replacements: HashSet<RuleId>,
    /// One per goal of an effect guard the loader lowered, drained by the post-load
    /// undefined-name check. See [`Self::record_effect_guard_site`].
    effect_guard_sites: Vec<EffectGuardSite>,
    /// WI-20261117-8J8NG — where the loader refused a bracket written alone on a relation or an
    /// operation (`LoadError::BracketOnCallable`), which it leaves as the bare name: the typer
    /// routes no citation there, whose refusal would say again that the bracket is not read
    /// (`typing::relation_reference_type`).
    pub(crate) refused_bracket_sites: HashSet<crate::span::SourceSpan>,
    /// One per `requires <goal>` a sort declares (proposal 062), drained by the post-load
    /// check of the goal itself. See [`Self::record_sort_goal_declaration`].
    sort_goal_declarations: Vec<SortGoalDeclaration>,

    /// WI-865 — WHY each `NoProvider` marker symbol records an absence.
    ///
    /// The marker occupies a dictionary slot whose goal did not resolve, and until
    /// this ticket the slot carried nothing but the marker's identity: a two-provider
    /// TIE and a plain no-match were the same symbol, so the refusal at the read could
    /// only hedge ("nothing provides it, or more than one does"). That was an
    /// attribution regression against WI-843, which goes to specific trouble to
    /// FORWARD a sub-goal tie verbatim rather than restamp it.
    ///
    /// A SIDE TABLE rather than a payload on the dictionary VALUE, deliberately: 058
    /// §9 / WI-1045 make a dictionary one shape — `(impl symbol, ordered children)` —
    /// and the two ways to widen that shape both break it (extra named children put
    /// keys on `Dictionary` that its sort does not declare and that the canonical
    /// named-arg order must then place; payload-carrying positional children make
    /// "the children are sub-dictionaries" false in meaning while true in form). The
    /// marker is already a SYMBOL both dictionary producers can name — the IR-term
    /// one (`emit_tree_as_projection`) and the value one (`dictionary_of_tree`) — so
    /// keying the record by it needs nothing new at either crossing.
    ///
    /// Written only by [`crate::kb::typing::absence_marker_sym`], which interns a name
    /// rendered FROM the record, so the key is a function of the value and re-minting
    /// the same absence is idempotent. Read only by
    /// [`crate::kb::typing::marker_refusal`].
    absence_records: HashMap<Symbol, crate::kb::typing::AbsenceRecord>,

    /// The same relation the other way — an intern table's back-index, not a second
    /// fact. It exists so a RE-MINT costs one probe instead of rendering the name
    /// again (the mint is per-call on the dispatch path; see
    /// [`crate::kb::typing::absence_marker_sym`]). Both directions are written
    /// together by [`Self::record_absence`], which is why they cannot come to
    /// disagree — the pair is one insertion, not two facts to keep in step.
    absence_marker_syms: HashMap<crate::kb::typing::AbsenceRecord, Symbol>,

    // Variable counter for fresh VarId allocation
    next_var: u32,

    // Base substitution for each sort: maps all params + operations to themselves.
    // Computed by resolve_instantiations() after loading.
    // Key: sort functor symbol. Value: list of (slot_name, Ref(slot_name)) pairs.
    sort_base_subst: HashMap<Decl, Vec<(Symbol, TermId)>>,

    // Well-known sort terms (cached for future layers)
    #[allow(dead_code)]
    sort_sort: Option<TermId>,
    #[allow(dead_code)]
    entity_of_sort: Option<TermId>,

    // Guards — integrity constraints checked on assert
    guards: Vec<Guard>,
    guards_by_sort: HashMap<Decl, Vec<usize>>,

    /// WI-251 — span side-table keyed by stored term TermId. Populated
    /// by `load.rs::create_occurrence_ex` for every expression /
    /// fact-head / rule-head term registered during load. Replaces the
    /// legacy `the legacy occurrence by-term index(t).first().span(...)` lookup
    /// used by typing.rs error-formatting paths.
    pub(crate) term_spans: HashMap<TermId, crate::span::SourceSpan>,
    /// WI-251 — first-encountered span keyed by functor symbol.
    /// Populated alongside `term_spans` so typing.rs can recover a
    /// representative span for an operation / sort / entity when only
    /// its symbol is in hand (e.g. `check_operation_bodies`'s
    /// span-by-op-sym lookup).
    pub(crate) functor_spans: HashMap<Symbol, crate::span::SourceSpan>,

    /// WI-242 — value-typed operation bodies keyed by operation symbol.
    /// WI-305: this side-table is now the SOLE store of operation bodies — the
    /// `OperationInfo.body` / `OperationImpl.body` fact fields were dropped, and
    /// the term handle is no longer built/stored. anthill code reaches a body via
    /// the `anthill.reflect.operation_body` builtin (which reads this table).
    /// See `docs/design/occurrence-as-value-type.md`.
    ///
    /// WI-348 / **WI-370**: deliberately NOT collapsed into the `OperationInfo`
    /// value fact (which would complete the "everything is facts" model). The
    /// body is keyed data (`Symbol` → body), but it is *also* an `Expr`
    /// occurrence whose control-flow forms (`let`/`if`/`match`) read `Opaque` in
    /// `occ_head`. The discrimination tree indexes a fact head's *full* nested
    /// structure, so a fact-resident body would force the insert walk down into
    /// that `Expr` — building a per-body structural MIRROR in the trie that no
    /// query prunes on (the body is never a discriminator; ops are found by
    /// `name`), needing `occ_head` to mirror the whole `Expr` enum, and risking
    /// deep recursion. Doing the collapse *cleanly* — body in the fact, still
    /// shape-queryable — needs a **custom-unification / custom-search hook at a
    /// discrim node** (delegate the body subterm to on-demand `TermView` unify
    /// instead of trie descent): tracked as **WI-370**. Until that lands, the
    /// body stays here, reachable relationally via `operation_body`.
    ///
    /// WI-656 — the body now rides in a unified per-operation `OperationRecord`
    /// alongside the operation's cached `OpSignature`, so the typer's signature
    /// lookup (`op_info::lookup_operation_info`) is an O(1) map hit instead of an
    /// O(N_ops) scan of the `OperationInfo` facts. The three body accessors
    /// (`op_body_node` / `set_op_body_node` / `op_bodies_iter`) are unchanged in
    /// signature; they just read/write `record.body`.
    pub(crate) op_records: HashMap<Symbol, op_info::OperationRecord>,

    /// WI-1049 — WHERE each `operation <name>` THIS LOAD PHASE converted was
    /// written: one entry per `Item::Operation`, keyed by the symbol it landed on.
    /// Two entries under one symbol means one name was declared twice in one scope
    /// (`SymbolTable::define` merges them, WI-926), which
    /// `load::check_duplicate_operation_declarations` refuses — naming both lines,
    /// which is why this is a `Vec` and not the single span `functor_spans` keeps
    /// (first-write-wins, so it can only ever name the first).
    ///
    /// PER LOAD PHASE, cleared at the top of `load::load_phase_inner` beside the
    /// WI-659/660/671 index resets, and that is load-bearing rather than tidy: a
    /// `load_all` into a live KB re-load converts every already-loaded declaration a
    /// second time, so a log that outlived the phase would read two declarations of
    /// every operation and refuse a clean re-load. Within one phase the count needs
    /// no de-duplication — two entries are two `Item::Operation`s in the program as
    /// presented, whether they sit in one file or in two files with identical text.
    pub(crate) op_decl_sites: HashMap<Symbol, Vec<crate::span::SourceSpan>>,

    /// WI-20260909-M8QWJ — the operations THIS load phase declared WITH a body the loader
    /// refused and did not store (a bare `->` in it, WI-605's recovery). The source does
    /// define them, so `load::check_operations_have_a_definition` must not add "has no
    /// definition" to the refusal the body already drew. Per phase, cleared beside
    /// [`Self::op_decl_sites`] for its reason.
    pub(crate) op_bodies_refused: HashSet<Symbol>,

    /// WI-20260821-6WVJB — every 061 predicate DECLARATION (a body-less `rule p(…)`) with the
    /// arity its head states and where it is written, keyed by the predicate's symbol.
    /// `load::check_one_arity_per_name` holds a predicate's clauses to it: a declaration
    /// states the arity, and a clause of another arity beside it is refused as two clauses
    /// of different arities are.
    ///
    /// NOT PER PHASE, unlike [`Self::op_decl_sites`]: a later load's clause is held to an
    /// earlier load's declaration, which a phase-cleared log would have forgotten. A load
    /// presented again records the same row again, so a row is kept once.
    pub(crate) predicate_declarations: HashMap<Symbol, Vec<PredicateDeclaration>>,

    /// WI-999 (proposal 059 R4 clause 3) — EVERY NAMED DECLARATION THIS SCAN WROTE,
    /// as written: the scope it declares into, its local name, the symbol it landed
    /// on and its site. `load::check_name_captures` reads it to ask, per declaration,
    /// whether the name it takes already resolved in that scope.
    ///
    /// A LEDGER AND NOT A SYMBOL WALK, for one half of `DeclLedger`'s reason and one
    /// of its own. `SymbolTable::define` merges a declaration onto an existing symbol,
    /// so the scope's finished `locals` map says which name won but not where it was
    /// written — and a refusal that cannot name the line is not actionable. It also
    /// cannot say WHICH KEYWORD was written, and 059's category list turns on exactly
    /// that: `sort T = ?` (a binder, excluded) and `sort Alias = T` (a type, checked)
    /// both define a `SymbolKind::Sort` in the same scope.
    ///
    /// EVERY declaration, including the two categories that can never CAPTURE (a type
    /// parameter, an entity variant): they can still BE captured, and the diagnostic
    /// names the captured declaration's line off this same log.
    ///
    /// PER SCAN, cleared at the top of `load::scan_definitions_with_sources` — the
    /// pass that fills it — so the second `load_all` of a staged load, or a standalone
    /// query scan, starts from empty rather than re-checking declarations an earlier
    /// phase already ruled on.
    pub(crate) decl_sites: Vec<load::DeclSite>,
    /// WI-20261009-4ZRTG — the TYPE declarations the last scan made, as its R1 ledger
    /// held them (`load::DeclLedger`): one row per written `sort` / `enum` / `entity`,
    /// keyed as R1 keys them. PER SCAN, replaced by each
    /// `load::scan_definitions_with_sources`. It outlives the scan for one reader:
    /// [`load::seal_declarations`], which is called after the load it seals.
    ///
    /// NOT [`Self::decl_sites`] filtered to its type categories, though that log is
    /// beside it and holds the same sites: it holds MORE. A `sort Alias = T` is a
    /// `Type` there (it can capture a name) and is not in R1's ledger, so one load of
    /// two such declarations is accepted — and a seal read off `decl_sites` would
    /// refuse across loads what one call lets through.
    pub(crate) scan_type_decls: load::ScanTypeDecls,
    /// WI-20261010-9BKZ4 — what a seal taken now needs to know about the load it seals
    /// and no ledger says ([`load::LastLoad`]).
    pub(crate) last_load: load::LastLoad,
    /// WI-20261009-4ZRTG — WHAT THE SEALED LOADS DECLARED: the operations and types of
    /// every load [`load::seal_declarations`] was called after — the standard
    /// library's under the test recipes, and in the product once it loads the library
    /// on its own (WI-20261009-AN6CQ). Empty in a KB nothing sealed, and then no load
    /// reads it. A later load that declares one of them is refused as a second
    /// declaration, unless it is the same source presented again
    /// (`docs/kernel-language.md` §8.3).
    ///
    /// An `Arc`: written once, at the seal, and from then on the same for the sealed KB
    /// and every copy and layer of it.
    pub(crate) sealed: std::sync::Arc<load::SealedDeclarations>,

    /// WI-999 — WHICH FILES HAVE TEXT AT EACH ADDRESS: one entry per
    /// `sort`/`enum`/`namespace` body the defining pass descends into, keyed by the
    /// scope that body opens.
    ///
    /// `load::check_name_captures` asks the capture question once per such file,
    /// because under WI-995 an import resolves only in the file that wrote it: a name
    /// can have meant something else *for one file* and nothing at all for another, so
    /// there is no single answer to ask for. The alternative — the union over every
    /// file — refuses programs no file could have misread.
    ///
    /// SEPARATE FROM [`Self::decl_sites`], which records declarations INTO an address.
    /// The two differ in both directions and the check reads their union: a file may
    /// hold a sort body containing only rules (text here, no declaration here), and a
    /// DOTTED declaration — `operation Rec.f` written at namespace level — declares
    /// into `Rec` from a file that never descended into it.
    ///
    /// PER SCAN, cleared beside `decl_sites` and by the same pass.
    pub(crate) scope_text_files: HashMap<crate::intern::ScopeId, Vec<crate::span::SourceId>>,

    /// WI-727 (proposal 056) — the VARIADIC CAPTURE parameter of each operation that
    /// declares one: `op_sym → the name symbol of its `...args: R` capture parameter`.
    /// Populated by the loader, read O(1) by the typer's argument matching
    /// (`check_apply_iter`) to collect leftover named arguments into the capture record
    /// rather than rejecting them. Absent ⇒ the op has no capture.
    ///
    /// A dedicated side-table (mirroring `op_records` / `sort_alias_index`) rather than a
    /// marker field on the `OperationInfo` fact's per-param `FieldInfo`: `FieldInfo` is
    /// SHARED with entity fields (a capture marker is meaningless there), and `params`
    /// threads through many typer sites as `Vec<(Symbol, Value)>` — a fact-backed flag
    /// would either leak into that shape or need a parallel read anyway. The `...` marker
    /// is loader-only (no runtime/persistence surface — the printer renders no operation
    /// declarations), so the side-table needs no fact backing to survive.
    pub(crate) op_capture_params: HashMap<Symbol, Symbol>,

    /// WI-1129 (proposal 056 §2.3) — the RULE-HEAD face of the same capture: for a
    /// `@[simp]` equation whose left-hand side ends in a `...?args` rest pattern
    /// (`rule fix(?r, ...?args) <=> fix_of(?r, ?args) @[simp]`), the INDEX among that
    /// LHS's positional arguments of the capture variable. Read by
    /// [`super::simp_rewrite::try_fire`], which folds the redex's leftover named
    /// arguments into one record occurrence bound there, so the macro on the RHS
    /// receives them as SYNTAX — labels and sub-occurrences intact — which is what
    /// the operation face cannot give it (a captured argument reaches the callee as
    /// its TYPE, and §4.5 has no singleton types).
    ///
    /// Keyed by `RuleId`, not by head functor: a multi-head rule desugars to one
    /// `RuleId` per head, and two rules may lower the same functor.
    ///
    /// A side-table for [`Self::op_capture_params`]' reasons — loader-produced,
    /// typer-consumed, with no runtime or persistence surface. The rule ITSELF is
    /// stored with the capture variable as an ordinary positional argument, so its
    /// head term, its `DeBruijn` numbering and its discrimination-tree key are
    /// exactly what they would be without the marker; only this table says the last
    /// positional slot is a residue rather than an argument.
    pub(crate) rule_head_captures: HashMap<RuleId, usize>,

    /// WI-840 (proposal 058 §4.7) — the NAMED requirement slots declared by an
    /// operation or a sort: `owner → [(binder, slot position)]`, in source order.
    ///
    /// `requires O: Ord[T]` is TWO facts about one declaration. The first — that `O`
    /// is a type PARAMETER of the owner — needs no table: the converter desugars the
    /// binder into the ordinary parameter machinery, so `O` is addressable in type
    /// position and at a call bracket exactly like any `[T]`. This table carries the
    /// second: WHICH requirement slot that parameter names.
    ///
    /// A POSITION, not the spec. A slot's identity is positional throughout
    /// (`requirement_at_sort(node, k)`), and phase 1 adds a name where one was
    /// missing rather than re-keying the projection path (§4.7 wrinkle 3) — and the
    /// spec would not discriminate the case that motivates naming at all: the two
    /// slots of `requires plus: Monoid[T], times: Monoid[T]` hash-cons to ONE term.
    /// WI-20261013-50ZMN: so the NAME is what tells those two apart, and it rides on
    /// the chain's entries too (`typing::RequiresEntry::binder`), read off this table.
    ///
    /// **WHICH list `k` indexes, exactly — it is not the same list at both levels.**
    ///
    /// * an OPERATION — the flattened requirement GOALS in SOURCE order, i.e. what
    ///   `op_requires_entries` enumerates (value preconditions included, since they
    ///   occupy positions in the written list too). NOT `OperationInfo.requires`,
    ///   which holds CLAUSES: `convert_written_clauses` collapses a multi-goal
    ///   clause into one `conjunction(…)`, so the two named slots of the example
    ///   above index a list of length 1 there.
    /// * a SORT — its CHAIN, which is the order of its `SortRequiresInfo` facts
    ///   (`direct_requires`) and so the dictionary's. That is NOT the source order:
    ///   `resolve_requires_bindings` RETRACTS and re-asserts every requirement whose
    ///   op bindings it completes, moving it to the end of the functor index
    ///   (measured: `requires O: Ord[T = E]` followed by a parameterless `requires
    ///   Marker` comes back `Marker, Ord`); and it is not the facts one for one
    ///   either — a sort stated twice at one type is one fact, and one entry of the
    ///   chain for each NAME its lines gave it (WI-20261013-50ZMN,
    ///   `typing::collect_sort_requires`). The loader records a slot where its line is
    ///   loaded and [`Self::settle_named_requirement_slots`] puts it at the chain's
    ///   position once the facts are final (WI-20261013-0K8WD). Until then the
    ///   position was the source one and its readers took it for the chain's, each
    ///   behind a check of the entry it found.
    ///
    /// A side-table rather than a field on those facts, for `op_capture_params`'
    /// reasons: the record is loader-produced and typer-consumed, with no runtime or
    /// persistence surface (the printer renders no declarations). Putting the binder
    /// ON the requirement instead — a third `SortRequiresInfo` field, which the
    /// retract/re-assert would carry — is the coordinate-free alternative.
    ///
    /// WI-841 records the slot's SPEC base beside the position, written where both are
    /// in hand (the loader): selection needs to know a slot's spec to pin a provider
    /// for it, and the readers of the position check the entry they find against it.
    ///
    /// Keyed by the owner's DECLARATION (WI-20260902-JB6RS): an eponymous sort's type
    /// face, which a carrier read off a type names it by, reaches its slots.
    pub(crate) named_requirement_slots: HashMap<Decl, Vec<NamedRequirementSlot>>,

    /// WI-20261013-50ZMN — the sort each of a SORT's named `requires` lines requires, as
    /// the line wrote it: `Semi → [(Plus, Mon), (Times, Mon)]`. Written by scan
    /// sub-pass 2, where the line's sort is resolved to link its scope, so it is known
    /// for every sort of a load before any body is read — which is when a call through
    /// a name asks (`Loader::requirement_name_call`): the operation that writes
    /// `Plus.combine(…)` may stand above the `requires` line, or in an entry at the
    /// sort's address that loads before the sort does.
    ///
    /// [`Self::named_requirement_slots`] says the same of a name and cannot serve: it is
    /// written where the line is LOADED, since a slot's place is read off the facts.
    /// The sort is kept as resolved; a reader takes it through a type alias.
    pub(crate) requirement_sorts: HashMap<Decl, Vec<(Symbol, Symbol)>>,

    /// WI-954 — A TYPE PARAMETER'S CANONICAL LOGICAL VARIABLE, PUBLISHED BY THE
    /// LOADER: the parameter's own symbol → the hash-consed `Term::Var(Var::Global)`
    /// every written occurrence of it denotes.
    ///
    /// The loader mints exactly one variable per declared parameter, and used to drop
    /// the mapping on the floor: readers reconstructed it, each by its own route —
    /// `SortAlias` for an alias-form declaration, `OperationInfo.type_params` for a
    /// bracket parameter — behind a two-rung ladder. Two channels meant two keyings,
    /// and getting from one to the other round-tripped through strings in both
    /// directions.
    ///
    /// WI-954's OWN STATED HAZARD WAS NOT THE LIVE ONE, and the difference is worth
    /// keeping. The ticket said the ladder's RUNG ORDER was load-bearing with nothing
    /// enforcing it — WI-402's existential carrier being op-scoped yet publishing as an
    /// alias, so "correct only because the alias rung ran first". The two rungs are in
    /// fact DISJOINT on that carrier: `detect_existential_carrier` refuses the rewrite
    /// outright when the operation's bracket already declares the return name
    /// (`load.rs`), so `OperationInfo.type_params` can never hold the carrier's name and
    /// the operation rung answers `None` for it in either order. What WAS live is
    /// recorded at [`typing::type_param_global_var`](crate::kb::typing::type_param_global_var):
    /// the alias rung is UNGATED and answered for 8 namespace-level opaque sorts that
    /// declare no parameter at all.
    ///
    /// [`typing::type_param_global_var`](crate::kb::typing::type_param_global_var) is
    /// now one read of this map — no ladder, no channel dispatch, no order to get
    /// wrong. Written at the two points where a canonical variable is DECIDED
    /// (`load`'s `assert_sort_alias` and `load_operation`'s bracket loop), which is
    /// what makes the two spellings of a declaration one fact again.
    ///
    /// A SIDE TABLE, not a fact field, for [`Self::named_requirement_slots`]' reasons:
    /// loader-produced, typer-consumed, no runtime or persistence surface.
    pub(crate) type_param_canonical_var: HashMap<Symbol, TermId>,
    /// WI-20260909-NAR1X (`/code-review`) — the same facts keyed the way the RESOLVER
    /// asks for them: by `VarId`, so [`Self::is_canonical_type_param_var`] is a hash hit
    /// rather than a scan of every declared type parameter.
    ///
    /// ONE WRITER, and that is what keeps it from drifting: both this and its
    /// `Symbol`-keyed twin above are written only by [`Self::record_type_param_var`],
    /// under the same first-write-wins rule (see there for why re-load must not
    /// overwrite). A second writer of either would be the defect this pairing invites.
    ///
    /// WHY: `is_canonical_type_param_var` sits under `bindable_type_var`, which
    /// `type_mentions_flex_var` calls at EVERY node of a bound, which
    /// `pin_bound_from_value` calls on every conformance and typed-head `apply_domain` goal. MEASURED
    /// with the scan instrumented: the map holds 202 entries with the stdlib loaded, so
    /// each call walked 202 entries and did a `terms.get` on each. The corpus does not
    /// pay much for that today (fewer than 5000 calls per test thread across the whole
    /// `wi_tests` binary, ~100 in the domain suites), so this is a shape fix rather than
    /// a measured win — recorded that way rather than dressed up as one.
    ///
    /// WI-20260923-WN9P8 — a MAP, to the parameter the variable is canonical for, because
    /// the typer asks the reverse question too: a body's rigid is found in its
    /// `param_rigids` by canonical `VarId`, and [`Self::type_param_of_canonical_var`] turns
    /// that into the DECLARATION, which is what says whether the parameter is a named
    /// requirement slot and so where the frame holds its dictionary.
    type_param_canonical_vids: HashMap<VarId, Symbol>,
    /// WI-20261006-XQGEW, WI-20260911-VNQTR — the NAMES minted for type parameters that have
    /// none a bracket could write, each with what it stands for ([`MintedParam`]): the
    /// parameter the member sugar mints for `Spec.Member` in a signature, a variable a
    /// signature writes in a parameter type (§5.4), and the unknown a body check opens for a
    /// slot its signature leaves unwritten inside a parameter's type.
    ///
    /// SUCH A NAME IS A SYMBOL OF ITS OWN that reads as written. Named by the interned
    /// spelling, a member's `E` was the same symbol as the enclosing sort's `E`, a
    /// bracket's and another spec's member, and a variable `?t` was a bracket `[t]`'s —
    /// which a call's bracket matches by identity, every message printed alike, and a
    /// clause list keyed by name dropped one of `[U]` and `?U`.
    ///
    /// KEYED BY THE NAME, NOT BY A VARIABLE, because the spelling is the parameter's and
    /// a parameter has many variables: the loader's, the rigid a body check makes of it,
    /// the copy an operation used as a value is instantiated at. Each carries the name
    /// (`VarId::name`), so one write here answers for all of them.
    minted_params: HashMap<Symbol, MintedParam>,
    /// Proposal 074 stage 8 — the HIGHER-KINDED parameter each body's skolem stands for
    /// ([`Self::record_rigid_carrier`]): a constructor application is keyed by its parameter
    /// and reaches the skolem through the parameter's variable, so a reader that meets the
    /// skolem (`M := ?F` in `F`'s own body) reads it back as that parameter, over its own
    /// parameters (`typing::constructor_of`).
    rigid_carriers: HashMap<VarId, Symbol>,

    /// The one name per slot an unwritten slot's unknown is opened under
    /// ([`Self::unwritten_slot_name`]), keyed by the sort's parameter the slot is. A body
    /// check opens such a slot every time it runs, and a name per opening would grow the
    /// symbol table for as long as the KB lives; the unknown's identity is its variable, and
    /// the name only says what it is.
    unwritten_slot_names: HashMap<Symbol, Symbol>,

    /// The one name a type pattern's open slot is opened under ([`Self::pattern_slot`]),
    /// minted at the first: a slot's identity is its rigid's variable, as an unwritten slot's
    /// is.
    pattern_slot_name: Option<Symbol>,
    /// Proposal 074 stage 8 (H5) — the `impl` of the `TypeValue` evidence at a parameter a
    /// type leaves UNWRITTEN ([`Self::type_value_unwritten`]), minted at the first ask.
    type_value_unwritten: Option<Symbol>,
    /// Proposal 074 stage 8 (G1) — the members of higher-kinded parameters an operation's
    /// signature or an entity's field writes a ROW at (`M[E = {}, T = A]`,
    /// [`Self::record_hk_row_member`]); read with the
    /// members a clause gives a row by order by `typing::hk_row_members`.
    hk_row_members: HashSet<Symbol>,

    /// The one open slot the run reads ([`Self::run_time_pattern_slot`]), minted at the first.
    run_time_pattern_slot: Option<TermId>,

    /// WI-743, WI-20260925-SHED7 — every sort with constructors whose domain the loader
    /// derives (or found written), keyed by [`Self::canonical_sort_sym`], mapped to its
    /// declared TYPE PARAMETERS (`fill_derive::DomainParam`: the binding key, the declared
    /// symbol, the canonical variable). Taken back out when the derivation declines the sort.
    ///
    /// TWO readers, both about PARAMETERS. The DERIVATION ([`load::derive_sort_domains`],
    /// `kb::fill_derive`) repairs a field type that names a parameterised sort bare —
    /// `entity cons(head: T, tail: List)` lowers `tail` to `Ref(List)`, which must read as
    /// `List`'s own self type. And the BOUND EXPANSION (`load::expand_unwritten_type_params`)
    /// writes an unwritten parameter of such a sort as a rule-scoped variable. It is KB
    /// state and not a per-batch map because that sort may have been derived in an EARLIER
    /// LOAD BATCH. Whether a sort HAS a domain is [`Self::sort_domains`]' question, not this.
    pub(crate) domain_params: HashMap<Decl, Vec<fill_derive::DomainParam>>,

    /// WI-20260925-SHED7 (proposal 060 §2.3, 067) — every sort's `SortDomain`, keyed by
    /// [`Self::canonical_sort_sym`]: the relation its `fill` runs and the layout of the
    /// dictionary that reaches it ([`fill_derive::SortDomainEntry`]).
    ///
    /// ONE TABLE, THREE READERS, which is why the layout lives here and nowhere else: the
    /// LOADER derives each sort's `fill` clause against it (a field of a parametric type is
    /// filled through the sub-dictionary this layout places), the RESOLVER builds a
    /// dictionary one level at a time from a TYPE against it (`apply_domain` with no
    /// caller), and the provision rows `kb::sort_domain_derive` asserts carry its conditions
    /// in its order — so a dictionary built by any of the three is read the same way.
    pub(crate) sort_domains: HashMap<Decl, fill_derive::SortDomainEntry>,

    /// WI-20260925-SHED7 — each `fill` relation the table above names, and each derived value
    /// face over one (WI-20261115-YR3N7), mapped back to its (canonical) sort. The typed-head
    /// sweep reads it to leave a sort's own domain clauses alone: they ARE the generator, and
    /// a goal generated from their bound would run it again (060-typedomains §0).
    pub(crate) fill_relations: HashMap<Symbol, Symbol>,

    /// WI-743 — the derivations collected during the item walk and drained ONCE by
    /// [`load::derive_sort_domains`], after every file's sorts are loaded.
    ///
    /// NOT emitted where they are collected, and the reason is a field type that names
    /// a PARAMETERISED sort bare: `entity cons(head: T, tail: List)` lowers `tail` to
    /// `Ref(List)`, which does not unify with the head this derivation gives `List`
    /// (`List[T = ?T]`). Re-applying it needs that sort's parameter list, and a sort
    /// declared later in the file — or in another file — has none yet at its use site.
    /// Draining after the walk is what makes every referenced sort's parameters known.
    pub(crate) domain_jobs: Vec<load::DomainJob>,

    /// WI-20260911-WT8WG — the sorts that HAVE a domain but NO `<Sort>.domain` VALUE face,
    /// with the reason, keyed by canonical sort symbol: something else already holds the
    /// name — an operation, a const, the author's own relation at another arity — so the
    /// sort's `fill` is derived under an internal name (`kb::fill_derive::fill_symbol`).
    ///
    /// A SECOND MAP, not a second meaning for [`Self::sort_domain_declined`]. That one
    /// answers "this sort has no domain at all"; this one answers "the domain exists, the
    /// NAME does not", and folding the two would make
    /// [`Self::sort_domain_decline_reason`] say such a sort was declined.
    pub(crate) domain_value_face_declined: HashMap<Symbol, String>,

    /// WI-743 — the sorts whose derivation was DECLINED, with the reason, keyed by
    /// canonical sort symbol.
    ///
    /// A declined sort is not a silent skip: it keeps WI-742's ladder exactly — the
    /// conformance goal delays, a later goal may bind, and a still-unbound variable
    /// flounders LOUDLY at the drain (`Error[RelationFloundered]`, WI-737). This record
    /// is what lets a test — and a reader — see WHICH sorts took that route and why,
    /// rather than inferring it from an absence.
    pub(crate) sort_domain_declined: HashMap<Symbol, String>,

    /// WI-659 — the SortAlias resolution index (source sort → alias target), built
    /// once at type-check start by `typing::build_sort_alias_index`. `None` until
    /// built; while `None`, `resolve_sort_alias` falls back to its (slower) scan.
    /// Made `resolve_sort_alias` — the #1 `type_check_sorts` hotspot after WI-656 —
    /// an O(1) lookup instead of a double linear scan of every SortAlias fact.
    pub(crate) sort_alias_index: Option<crate::kb::typing::SortAliasIndex>,

    /// WI-20260924-F8PYZ — each TYPE ALIAS's target (`sort StoreAlias = Store` ↦
    /// `Store`), written by the loader's one `SortAlias` emitter
    /// (`Loader::assert_sort_alias`) beside the fact, for the reader that asks while files
    /// are still loading: a spec clause reads an alias as the spec it stands for
    /// ([`typing::alias_expansion`]), and so do the TYPE positions and the bare-spec sugar
    /// (WI-20260924-SNJPR). The scan passes run before it is written; the names they
    /// resolve read an alias through [`Self::alias_heads`] instead.
    ///
    /// ONLY an alias: a `sort T = ?` parameter or opaque sort, whose target is a logic
    /// variable, is not one and is not here. A SECOND map of the `SortAlias` relation,
    /// beside [`Self::sort_alias_index`], because that one is built as a batch at
    /// type-check start and a batch built earlier would miss the parameter facts WI-402's
    /// existential carriers add DURING the load pass — it has no fallback on a miss. One
    /// map kept by this same emitter for every target could serve both and retire the
    /// load-time scan; that is not done here. This one needs no fallback: every alias is
    /// declared before any clause loads (`load::declare_type_aliases` records every `sort X =
    /// …` of every file ahead of the WI-936 declaration pass, an alias after the aliases it
    /// names), and a miss means "not an alias", exactly. O(1), where the
    /// pre-index `resolve_sort_alias` scans every `SortAlias` fact — MEASURED ~110 in a
    /// stdlib load, one of them an alias, against ~165 spec clauses asking.
    pub(crate) alias_targets: HashMap<Symbol, TermId>,

    /// Each type alias's TYPE, as its declaration lowered it, for the readers that ask
    /// while files still load: an alias written where a type is (`Loader::bare_alias_type`)
    /// and as a clause binding's value (`Loader::clause_alias_type`). Recorded beside
    /// [`Self::alias_targets`], which holds the same alias as a CLAUSE spells it; the two
    /// differ at a type parameter.
    ///
    /// Lowered as a declaration's written type is, so it says what was written as well as
    /// what the type is: a slot the definition left out rides its default's
    /// [`node_occurrence::TypeNode::Defaulted`], an alias it names its
    /// [`node_occurrence::TypeNode::Aliased`]. Its term is the target the `SortAlias` fact
    /// holds. `sort MyBox = Box` under `sort Box[T = Int64]` is `Box[T = Int64]` with `T`
    /// left out, so `b: MyBox` is no more `Box`'s carrier than `b: Box` is.
    ///
    /// An alias only, as there: not a `sort T = ?` parameter or an opaque sort. O(1),
    /// where reading the fact before the type check builds [`Self::sort_alias_index`] is a
    /// scan of every `SortAlias` fact, once per use of an alias.
    pub(crate) alias_types: HashMap<Symbol, crate::eval::value::Value>,

    /// Proposal 069 §1.4 — each type or effect-row PARAMETER's declared default, keyed by
    /// the parameter's symbol, as its declaration lowered it in the declaring sort's
    /// scope: an earlier parameter it names (`T2 = T1`) is that parameter's canonical
    /// variable, which a use site replaces by what it writes there. Recorded with the
    /// aliases (`load::declare_type_aliases`), before any written type is lowered, so
    /// every written application that leaves the parameter out reads it.
    pub(crate) sort_param_defaults: HashMap<Symbol, TermId>,

    /// Proposal 069 §1.3 (stage 2) — each OPERATION type parameter's declared default
    /// (`operation decode[T = String](…)`), keyed by the parameter's variable, the one the
    /// operation's `OperationInfo.type_params` lists, as its declaration lowered it in the
    /// operation's scope: an earlier parameter it names is that parameter's variable. A call
    /// whose inference leaves the parameter unbound binds it to this term in the call's own
    /// substitution, where the earlier parameter is already bound (`typing::
    /// install_type_param_defaults`). Recorded by `Loader::record_operation_type_param_defaults`.
    pub(crate) op_type_param_defaults: HashMap<VarId, TermId>,

    /// WI-20260924-SNJPR — each TYPE ALIAS's target HEAD, as a SYMBOL (`sort WisStore =
    /// Store[State = WIS]` ↦ `Store`), known from the SCAN on: the scan resolves each
    /// alias's written target in the scope that declares it once imports are wired
    /// (`resolve_scan_alias_heads`). The readers that answer a NAME read an alias through
    /// it — a member reached through an alias, an import path, the scope parent a
    /// `requires`/`provides` clause wires, a binding block — so the name means the same
    /// thing in the scan as in the load pass. [`Self::alias_targets`] is the TERM reading
    /// (bindings included) the load pass and the typer read; the two are kept by the same
    /// declarations, and an alias whose target is no sort application (a tuple, an arrow)
    /// is in neither as a head.
    ///
    /// One link per alias: the target head AS WRITTEN, which may itself be an alias; a
    /// reader follows the chain with [`Self::alias_head`].
    pub(crate) alias_heads: HashMap<Symbol, Symbol>,

    /// WI-20260924-SNJPR — the aliases whose definition APPLIES its target (`sort WisStore
    /// = Store[State = WIS]`), recorded by the scan's pass 1. A `provides` naming one is
    /// not known, at scan time, to speak only of the providing sort's own parameters —
    /// the bindings it fixes are types the scan has not lowered — so it lends no names
    /// (`wire_provides_scope_parent`'s gate), as the same clause written out may not.
    pub(crate) aliases_applying: HashSet<Symbol>,

    /// Proposal 074 §2 — the sorts DECLARED OPAQUE, `sort Handle = ?` written where no sort
    /// encloses it (a namespace's, not a sort's type parameter): their values are the
    /// host's or a binding's, a class of "Which sorts have a dictionary" the declaration
    /// says and nothing else does. Filled by the scan's pass 1.
    pub(crate) opaque_sorts: HashSet<Symbol>,

    /// Proposal 074 §2 — memoized `typing::sort_class`, against the count of clauses stored
    /// when the memo was taken (`rules.len()`): see that function.
    pub(crate) sort_class_cache: RefCell<(usize, HashMap<Symbol, typing::SortClass>)>,

    /// WI-20260924-SNJPR — the aliases THIS scan declared, with what the head resolution
    /// needs: the scope the target is written in, the file asking, and the written target
    /// name. Filled by pass 1, drained by `resolve_scan_alias_heads`; empty outside a scan.
    pub(crate) scan_alias_decls: HashMap<Symbol, ScanAliasDecl>,

    /// WI-660 — the SortProvidesInfo (provider/coherence) index: providers keyed
    /// BOTH by canonical spec-base symbol AND by canonical carrier symbol. Replaces the
    /// per-call linear scans of every provides fact at the dispatch/coherence sites (the
    /// SAME `rules_by_functor` antipattern as `op_records`/`sort_alias_index`). A
    /// MANY-TO-MANY relation (carrier × spec), so TWO `SymbolKeyedFactIndex` buckets
    /// (WI-661), both keyed by `canonical_sort_sym` (WI-672 re-keyed the carrier
    /// direction from a short-name bucket to the canonical carrier symbol; consumers
    /// compare by `canonical_sort_sym`, not `same_symbol` — see `ProvidesIndex`).
    ///
    /// WI-20261010-ANK4X — NOT AN `Option`, AND NOT BUILT: it takes a row where one is
    /// asserted ([`Self::push_value_head_entry`]) and gives one up where it is retracted
    /// ([`Self::retract`]), so it is true at every read, in a load as after one, and no
    /// producer of the relation owes it anything. It was built once per frozen state and
    /// was `None` — its readers scanning the relation — across every window of a load in
    /// which a pass asserted: from `load_phase_inner`'s start to the typer's, around
    /// `derive_forwarded_provisions`, around `eq_derive::run`. That scan was 39 % of a
    /// later load, and the drop a rule each producer had to remember. `ProvidesIndex`
    /// says what a key is a function of and what holds the filed index to the relation.
    ///
    /// AT RUNTIME nothing changes: `SortProvidesInfo` is marked `constant`
    /// (`fact_monotonicity`, reflect.anthill; proposal 053 / WI-665), so the WI-666 eval
    /// guard makes a runtime `Store.persist`/`retract` of it a LOUD error (this is what
    /// closed the WI-607 ABA hole that once blocked WI-660).
    ///
    /// A LAYER snapshots it and restores it with the clauses it indexes (`kb/layer.rs`),
    /// and `deep_clone` copies it: both by the rule for a state that is true of the KB
    /// it is in.
    ///
    /// IN A `RefCell`, for the one thing a READ may have to do: its keys are canonical
    /// symbols, the name table can move under them, and a read that finds it has
    /// computes them again (`typing::ProvidesIndex` — the type says when, and that it is
    /// rare). Every read and every filing is through that module's functions; the two
    /// copiers (`deep_clone`, a layer's snapshot) take the cell as it is.
    pub(crate) provides_index: std::cell::RefCell<crate::kb::typing::ProvidesIndex>,

    /// WI-671/WI-672 — the SortInfo (per-sort reflect metadata) index: each sort's fact
    /// keyed by the CANONICAL sort symbol (`canonical_sort_sym`) of its `name` field, in
    /// a shared `SymbolKeyedFactIndex` (WI-661), built once at type-check start by
    /// `typing::build_sort_info_index`. Replaces the
    /// per-call linear scan of every SortInfo fact at the four per-query keyed lookup
    /// sites (the SAME `rules_by_functor` antipattern as `op_records`/`sort_alias_index`/
    /// `provides_index`), the hottest being `find_sort_info`, called once PER SORT in
    /// the `type_check_sorts` loop (O(sorts²) before this).
    ///
    /// Keyed by CANONICAL sort symbol (WI-672, re-keyed from the former short name).
    /// `SortInfo.name` is always a resolved sort functor (`emit_sort_info` emits
    /// `Term::Ref(sort_functor)`), so its canonical symbol IS the sort identity — an
    /// exact key. This de-conflates two DISTINCT sorts that merely share a last segment
    /// (a top-level `sort Ring` vs `anthill.prelude.algebra.Ring`), which the former
    /// short-name bucket + `same_symbol` re-filter silently merged. The two consumers
    /// that compared `name` via `same_symbol` now compare via `canonical_sort_sym` (no
    /// short-name / last-segment matching); the two that used raw `==` are unchanged
    /// (raw `==` within a canonical bucket returns the same exact fact).
    ///
    /// SOUND BUILD-ONCE — no per-mutation invalidation, no `constant` runtime guard.
    /// `SortInfo` is frozen well before `type_check_sorts` and cannot go stale. Reset to `None` at
    /// `load_phase_inner` start for incremental loads; `None` until first built, and
    /// while `None` every consumer falls back to the live scan.
    ///
    /// WI-1008 — "asserted ONLY by `emit_sort_info`, never retracted or re-asserted" was
    /// how that freeze used to be argued, and it no longer holds:
    /// `load::merge_secondary_entry_operations` retracts and re-asserts a sort's record to
    /// add the operations its SECONDARY ENTRIES declare (059 R2). The freeze survives on a
    /// narrower claim — that writer runs inside `resolve_instantiations`, strictly before
    /// the build — and it drops this index when it rewrites, which is what covers the
    /// `load` entry point, where the `load_phase_inner` reset never runs. THE STANDING
    /// RULE for any future writer: drop the index, because a retracted RuleId left in a
    /// bucket is SERVED, not detected — `is_fact` and `fact_head_named_args` read a
    /// retracted slot happily, so the failure is a stale answer rather than an error.
    pub(crate) sort_info_index: Option<crate::kb::typing::SymbolKeyedFactIndex>,

    /// WI-1112 — the SortRequiresInfo (requirement) index: each `requires` clause's
    /// fact keyed by the CANONICAL symbol of its `sort_ref` functor, in the shared
    /// `SymbolKeyedFactIndex` (WI-661), built by `typing::build_requires_index`. The
    /// last reflect relation whose one keyed consumer — `typing::collect_sort_requires`,
    /// via `requires_rids_by_sort` — still scanned every fact of the functor per call.
    /// MEASURED with both arms alternating in one process (min of 5 pairs, warmup
    /// dropped, stdlib + host bindings): 3148 `direct_requires` calls per load, of which
    /// `collect_sort_requires` was 69.4 ms of the debug load's 657.8 ms — 85 % of
    /// `direct_requires` and the largest single cost in the load — against 1.55 ms once
    /// indexed. The provides side's own note records the same measurement from the other
    /// end: putting `self_supplied_entries` on a raw scan took a stdlib load from 0.10 s
    /// to 0.18 s.
    ///
    /// Keyed by `canonical_sort_sym` of the `sort_ref` field's functor, which is what
    /// the consumer compares (`same_sort_canonical`), so the bucket is exact — identity
    /// by symbol, never by last segment (spec §8.6).
    ///
    /// NOT BUILD-ONCE — DROPPED WITH THE CHAIN CACHES. Unlike `sort_info_index`, this
    /// relation has a writer that runs after the build in practice: any post-load
    /// `SortRequiresInfo` assert. Its lifetime is therefore pinned to the derived state
    /// that has the SAME input — [`Self::invalidate_requires_chain_cache`] drops this
    /// index alongside `requires_tree_cache` and friends, so a producer that already
    /// owes that call owes nothing new, and one that forgets it was already serving a
    /// stale chain. Reset to `None` at the start of `load_phase_inner`, beside its
    /// sibling index resets — one door, since WI-20260901-Q68AK folded the single-file
    /// `load` entry point into `LoadOptions { run_typer: false }` — and (re)built by
    /// `build_requires_index` at `type_check_sorts` start and once more at the end of the
    /// load pipeline, so the RUNTIME readers (eval, codegen) get a live index. A
    /// `run_typer: false` load returns above BOTH build points, which is what the reset is
    /// for: that path leaves the index dropped rather than stale. `None`
    /// until built; while `None`, the consumer falls back to the live scan
    /// (`rids_or_scan`), which returns every fact and is re-filtered per fact at the call
    /// site — so a `None` index is slow, never wrong.
    ///
    /// A stale index here is not a slow answer, it is a MISSING REQUIREMENT — a
    /// dictionary slot that silently stops existing, so a program that should be refused
    /// loads clean and dies at eval (WI-954's failure mode). `SortRequiresInfo` is also
    /// marked `constant` (`fact_monotonicity`, reflect.anthill) beside `SortProvidesInfo`,
    /// which makes a RUNTIME `Store.persist`/`retract` of it a loud error rather than a
    /// silent desync.
    pub(crate) requires_index: Option<crate::kb::typing::SymbolKeyedFactIndex>,

    /// WI-20260912-1QVWA — the `OperationInfo` index: every fact keyed by the `Symbol`
    /// its `name` field refers to, in the shared `SymbolKeyedFactIndex` (WI-661), built
    /// inside `op_info::build_op_signatures`' existing pass.
    ///
    /// IT FIXES THE MISS, NOT THE HIT, and that is the whole point. `op_records`
    /// (WI-656) caches every operation's signature, so a symbol that IS an operation
    /// already answers O(1) — but a symbol that is NOT one has no record, drops into
    /// `op_info::lookup_operation_info`'s fact scan, walks every `OperationInfo` fact in
    /// the KB and returns `None`. Entity CONSTRUCTORS are that population and the typer
    /// asks about them constantly: `typing::constrain_application` asks the operation
    /// table first and only then `entity_field_types`, which is where the answer was.
    ///
    /// MEASURED, and the measurement is the reason this exists. On a debug stdlib load,
    /// 1790 of 3363 `lookup_operation_info` calls missed the record and 1712 of those
    /// returned `None` — 189 ms of the call's 198 ms.
    ///
    /// Indexed, `anthill check` over an EMPTY namespace (so the stdlib load is the whole
    /// run), alternated min-of-11 over pre-built debug binaries on an idle box: 857 → 654 ms
    /// and, re-measured on the shipped tree, 864 → 647 ms. The noise floor for two copies of
    /// ONE binary, same protocol, was 926 vs 923 ms — 0.3 %, two orders below the effect.
    /// Per phase (paired min-of-7, `ANTHILL_LOAD_TIMING=1`), `type_check_sorts`
    /// 419 → 270 ms and 606 → 222 ms on the two occasions it was taken.
    ///
    /// `load_with_visited` IS NOT SERVED BY THIS INDEX and the numbers say so rather than
    /// the design alone: the index is `None` for the whole load phase, so that phase still
    /// reads the facts, and the two paired measurements land on OPPOSITE sides of zero
    /// (base 229 vs 239 ms, then base 310 vs 218 ms) — i.e. inside the noise. A future
    /// author who finds this phase faster or slower has measured the box, not the index.
    ///
    /// SUITE-WIDE, from this box's archived run logs (`rustland/target/test-run-*.log`),
    /// min-of-K with BOTH arms' spreads quoted — `wi_tests`, the 4578/4601-test binary that
    /// dominates a run: WITHOUT the index 442.3 / 444.3 / 447.2 / 773.1 s, WITH it
    /// 326.7 / 334.4 / 334.8 / 338.6 s. So 442.3 against 326.7 (−26 %), and the 773 s run is an
    /// outlier that began with a full `Compiling anthill-core`, i.e. its tests ran against
    /// the rest of the workspace still building — the condition measured at a ~33 % penalty,
    /// which does not account for it, so it is reported rather than explained away. Do not
    /// read 326.7 as the new floor: 338.6 is the same tree.
    ///
    /// KEYED BY THE RAW SYMBOL, not `canonical_sort_sym` — the one departure from
    /// `SymbolKeyedFactIndex`' "identity is always the canonical symbol" rule, and
    /// required rather than tolerated: the scan this replaces compares
    /// `head_name_ref(head) == Some(op_sym)` with raw `==`, and `op_records` is keyed
    /// under one spelling too (`resolve.rs`'s `canonical_sym`-twin note). Canonicalizing
    /// would MERGE two distinct symbols that share a qualified name, flipping a `None`
    /// to a `Some` — a behaviour change, not an accelerator.
    ///
    /// EVERY fact per name, un-deduped, in `rules_by_functor` order, so a bucket answers
    /// exactly what the scan answers. The signature readers consult only the FIRST fact
    /// per name (`build_op_signatures`' `seen` set) and a bucket that kept only that one
    /// would diverge from the scan for a name whose first fact is malformed — the scan
    /// re-derives `None` from the first fact, and so must the bucket.
    ///
    /// SOUND BUILD-ONCE, by `sort_info_index`' argument rather than a new one.
    /// `OperationInfo` is marked `constant` (`fact_monotonicity`, reflect.anthill), so a
    /// RUNTIME `Store.persist`/`retract` of it is a LOUD error — the case reflect.anthill's
    /// own comment names as "the guarantee a fallback-less build-once index over them
    /// needs" — and every loader assert runs strictly before `build_op_signatures`. Reset
    /// to `None` at the start of `load_phase_inner` beside its sibling index resets;
    /// `None` until built, and while `None` every consumer falls back to the live scan, so
    /// a dropped index is slow, never wrong. THE STANDING RULE is `sort_info_index`': a
    /// future writer of this relation must drop the index, because a retracted RuleId left
    /// in a bucket is SERVED, not detected — `rids_or_scan`'s `is_rule_alive` filter (which
    /// `op_info::op_info_fact_rids` shares) covers a retraction, never a later ASSERT.
    pub(crate) op_info_index: Option<crate::kb::typing::SymbolKeyedFactIndex>,

    /// Proposal 039 / WI-084 — a term-level constant's DECLARED TYPE, keyed by
    /// its `SymbolKind::Const` symbol, as a carrier-agnostic `Value`. Read by
    /// the typer to type a bare const reference (fold-free: only the declared
    /// type, never the value). A dedicated table — NOT folded into a reflect
    /// `ConstInfo` fact in this phase; that consolidation can come with the
    /// resolution/typing phase if reflection needs it.
    pub(crate) const_types: HashMap<Symbol, crate::eval::value::Value>,

    /// Proposal 039 / WI-084 — a term-level constant's defining-expression body,
    /// keyed by its `SymbolKind::Const` symbol. A SEPARATE table from `op_bodies`
    /// on purpose: `op_bodies_iter` is scanned by operation-only passes (e.g.
    /// `req_insertion`), which must not see const bodies. Bodyless (host-supplied)
    /// consts have no entry. Folding the body to a value is a later phase.
    pub(crate) const_bodies: HashMap<Symbol, Rc<NodeOccurrence>>,

    /// WI-20261001-KDMQS — each const's LOAD-TIME value source, recorded by the
    /// declaration pass before any clause converts. Read only through
    /// [`Self::const_slot_value`]; see `kb::const_value` for what has a value at load.
    /// Persists across load phases: a later phase's data slot may name an earlier
    /// phase's const.
    pub(crate) const_sources: HashMap<Symbol, const_value::ConstSource>,

    /// WI-20261001-KDMQS — [`Self::const_slot_value`]'s memo. Cleared whenever a source
    /// is recorded (`record_const_source`).
    pub(crate) const_slot_values:
        HashMap<Symbol, Result<term::Literal, const_value::ConstUnavailable>>,

    /// WI-443 — true once the loader has built any `dot_apply` expression.
    /// The typer's tree-reassembly gate reads it: a DotApply is ALWAYS
    /// rewritten by the typer (to the dispatched call), so its ancestors
    /// must be reassembled for the rewrite to reach the stored body (and
    /// thus eval) even when no `@[simp]` equation is loaded.
    pub(crate) has_dot_applies: bool,

    /// WI-646 — cached O(1) answer to "does this KB hold ANY directional
    /// (`@[simp]`) equation under the `eq` or `unify` functor?" — the
    /// gate [`Self::has_directional_rewrite`] reads so the resolver's
    /// `apply_eq_rules` short-circuits a no-rewrite KB on the SLD hot path
    /// WITHOUT the per-call `rules_by_functor` bucket scan (2 `Vec` allocs). It
    /// mirrors `equation_is_directional_rewrite` over BOTH functors, so it is the
    /// CORRECT gate — unlike the `eq`-only one whose narrowness made WI-643's naive
    /// gate skip `<=>`-only KBs. The typer reads it too since WI-906
    /// (`simp_rewrite::has_simp_equations`). `None` = not yet computed /
    /// invalidated; recomputed lazily on the next
    /// gate read. Set to `None` wherever the `eq`/`unify` functor buckets (or a
    /// member's retracted/meta state) change: `push_value_head_entry`, `retract`,
    /// `unindex_functor`.
    simp_gate_cache: Option<bool>,

    /// WI-20260820-8RJK8 — how many CONDITIONAL-REWRITE GUARDS are being proved
    /// right now, nested. A guarded equation's guard is discharged by an ordinary
    /// nested SLD search ([`super::simp_rewrite::guard_holds`]), and that search can
    /// in principle reach the rewriter again (a builtin that calls
    /// [`Self::apply_eq_rules`] — `fact_monotonicity` does), so without a bound the
    /// two could chase each other. The bound is
    /// [`super::simp_rewrite::SIMP_GUARD_MAX_DEPTH`]; past it a guard is UNDECIDED,
    /// which for a rewrite means "do not fire" — the same conservative answer an
    /// under-determined guard gets, never a NAF-decided "false" (WI-067).
    ///
    /// A counter rather than a bool so the bound is a number that can be raised and
    /// stated, not a hidden one-shot.
    pub(crate) simp_guard_depth: usize,

    /// WI-20261005-KSSA4 — how many comparisons are being made right now, nested, in which
    /// a spec over a parameter STANDS FOR THE SORTS THAT PROVIDE IT: `0` while a type is
    /// compared as a value's type, positive inside [`super::typing::spec_as_its_providers`].
    ///
    /// A sort that provides `Tagger[C = B]` is not a `Tagger`: a value of `B` is the `C`
    /// of a `Tagger` (kernel-language §8.2). Two questions are nevertheless about the
    /// PROVISION and name the spec where the provider goes — a requirement on a rule
    /// variable's sort, which a rule stores as the spec it requires (`?x: Summable.T`,
    /// §5.3), and the capability a `Permission` label names, which a provider's
    /// permission entails (§5.5). The subtype relation has no parameter to carry which is
    /// being asked through its recursion into type arguments, so the asker says it here.
    ///
    /// A counter, every increment paired with a decrement on the way out, as
    /// [`Self::simp_guard_depth`] is.
    pub(crate) spec_as_providers_depth: usize,

    /// How many proofs from Γ are being made right now, nested ([`super::typing::prove_from_gamma`]):
    /// a guard refuted, a precondition proved, an in-body proof while a load is typed, and a
    /// contract's proof. A proof reads no dictionary from the values: inside one, the eval
    /// bridge refuses to derive a call's dictionaries from its arguments
    /// ([`super::typing::resolve_bridge_requirements_supplied`]), and the proof is undecided
    /// where it would need them. A rule a proof at load runs has its requirement reads — a
    /// typer run elaborates its rules before its bodies (WI-20261117-8J8NG) — but a call
    /// nothing routes a dictionary to would read the provider the values give, not the one the
    /// run will.
    ///
    /// A counter, every increment paired with a decrement on the way out, as
    /// [`Self::simp_guard_depth`] is.
    pub(crate) gamma_proof_depth: usize,

    /// Explicit obligations attached to opened carrier type variables. Rule
    /// entries close these into provider_requirements; activations and citations
    /// reopen them with their own fresh frame, preserving rigid variable identity.
    type_var_provider_requirements: HashMap<VarId, Vec<TypeVarProviderRequirement>>,

    /// WI-627: the resolved `anthill.prelude.PartialEq.eq` / `anthill.kernel.unify`
    /// connective symbols, cached at [`Self::register_builtin_tags`] time
    /// (re-synced in [`Self::resolve_builtins`]) so
    /// [`Self::is_equality_connective_functor`] — on the resolver's per-candidate
    /// `is_equation` hot path — is an O(1) field read, not two long-string
    /// `by_qualified_name` lookups per call. `None` in a prelude/kernel-less unit
    /// KB (never registers builtins); that KB's only equation shape is a bare
    /// `intern("eq")`/`intern("unify")` head, matched by short name in the
    /// fallback. The two symbols are load-stable (the `by_qualified_name` entry is
    /// reused, never re-minted — verified for the full stdlib load), so the cache
    /// never goes stale.
    eq_connective_sym: Option<Symbol>,
    unify_connective_sym: Option<Symbol>,
    /// `anthill.prelude.PartialEq.neq`, cached with the connectives above for the goal step,
    /// which asks of every goal whether it is a `neq` ([`Self::neq_as_not_eq`]). `None` before
    /// the prelude loads.
    neq_sym: Option<Symbol>,
    /// `anthill.kernel.not`, negation as failure, which a `neq` goal is read through. Cached
    /// with `neq_sym`.
    kernel_not_sym: Option<Symbol>,

    /// WI-20260826-XED22 — the two GOAL CONNECTIVES (`anthill.kernel.or` / `.and`),
    /// cached for the same reason and refreshed at the same place as the pair above:
    /// [`Self::is_goal_connective`] is asked per goal node during load AND again in the
    /// typer's rule-body walk, so a `by_qualified_name` lookup on a 19-char string there
    /// is the cost WI-627 already removed once. `None` before the kernel loads — then no
    /// functor is a connective, which is the right answer rather than a fallback.
    or_connective_sym: Option<Symbol>,
    and_connective_sym: Option<Symbol>,

    /// Proposal 027.4 — `anthill.prelude.Error.reify`, cached for the reason and at the
    /// place the connectives above are: [`Self::is_reify_operation`] is asked on the
    /// resolver's per-goal gates. `None` before the prelude loads, when no symbol is it.
    reify_operation_sym: Option<Symbol>,

    /// `anthill.prelude.Error`, cached where the connectives are:
    /// [`Self::effect_member_is_error`] is asked on the resolver's per-goal gates. `None`
    /// before the prelude loads.
    error_sort_sym: Option<Symbol>,

    /// `anthill.reflect.TypePattern`, cached where the connectives are: the resolver asks of
    /// every goal whether it is a pattern's (`typing::synth`). `None` before the prelude loads.
    type_pattern_sym: Option<Symbol>,
    /// `anthill.reflect.SortGoalInfo` (proposal 062), read where an instance of a sort is
    /// made — at every call and construction the typer checks.
    sort_goal_info_sym: Option<Symbol>,

    /// The runtime's accounts of what it could not do ([`RuntimeAccount`]), in
    /// [`RuntimeAccount::ALL`]'s order, cached where the connectives are: the bridge reads one
    /// per raise that escapes it, and the typer one per construction. `None` before the
    /// library loads.
    runtime_account_syms: [Option<Symbol>; RuntimeAccount::ALL.len()],

    /// The symbol of each sort's derived induction axiom (`<Sort>.induction`), canonical, as
    /// `emit_induction_rule` files it: the name the axiom owns, which the load refuses to an
    /// operation or a hand-written rule in any later load as in its own
    /// (`check_induction_axiom_names`).
    pub(crate) induction_axioms: HashSet<Symbol>,

    /// WI-657(6): the resolved `anthill.reflect.TupleLiteral` entity symbol, cached
    /// so the typer's `is_tuple_lit` (run per constructor argument during inference)
    /// compares a `Symbol` instead of the 27-char `qualified_name_of(..) ==
    /// "anthill.reflect.TupleLiteral"` string per call. `None` until reflect is
    /// loaded (refreshed at [`crate::kb::typing::type_check_sorts_typed`] start,
    /// where every reflect fact is asserted); `is_tuple_lit` falls back to the exact
    /// string compare when unset, so behaviour is identical either way. The tuple
    /// constructor name the loader stamps is the same `by_qualified_name` canonical
    /// symbol this resolves to (load.rs), so the `Symbol ==` is exact.
    pub(crate) tuple_literal_sym: Option<Symbol>,

    /// WI-20260925-YNCY3 — the interned `resolve::UNROUTED_READ` symbol, cached the first
    /// time a marker slot is read, so `resolve::is_unrouted_read` compares a `Symbol` per
    /// slot rather than hashing the name. An INTERNED name, not a resolved one: it never
    /// changes once minted, so the cache cannot go stale.
    pub(crate) unrouted_read_sym: std::cell::Cell<Option<Symbol>>,

    /// WI-20261124-YFD7F — the interned `resolve::TRUSTED_READ` symbol, the functor of a
    /// marker slot that hands a typed column the dictionary AND the caller's evidence that its
    /// argument conforms. Cached as [`Self::unrouted_read_sym`] is, for the same reason.
    pub(crate) trusted_read_sym: std::cell::Cell<Option<Symbol>>,

    /// The rigid a provider's type parameter is read as when two provisions are ranked
    /// (`typing::head_answers`), one per parameter, minted at the first comparison that
    /// asks and kept. A rigid only has to be a type no provision names, so one serves
    /// every comparison; minting one at each comparison grew the term store at every
    /// dispatch that ranked candidates.
    pub(crate) ranking_rigids: HashMap<Symbol, TermId>,

    /// WI-429: every `RigidTypeProjection` the loader FORMS, with its source
    /// span — the work-list for the end-of-load formation sweep
    /// (`typing::validate_rigid_projection_formations`). A projection stored
    /// in a position the typer never eliminates (an entity field type, a
    /// fact/rule type slot) would otherwise carry a malformed projection
    /// (typo'd member, bare-spec subject) silently. Drained by the sweep at
    /// the end of each load phase.
    pub(crate) rigid_projection_formations: Vec<(TermId, SourceSpan)>,

    /// WI-402 (existential half): the operations whose return type the loader
    /// REWROTE from an existential carrier (`-> C ensures Spec[C, …]` → the spec
    /// with the carrier dropped). The `abstracting_return` (WI-401) gate skips
    /// exactly these — an `ensures` admits the abstract return only when the loader
    /// actually formed the existential, NOT for any op that merely names the return
    /// sort in an `ensures` (that stays the strict escape). Keyed on the op symbol.
    pub(crate) existential_return_ops: std::collections::HashSet<Symbol>,

    /// WI-20260919-9KYPA — (canonical carrier, spec) → the type parameters its DERIVED
    /// conditional provision of that spec rests on (`Eq[List] :- Eq[T]` ⇒
    /// `(List, Eq) → [T]`). Both `PartialEq` and `Eq` are recorded, because the `NonEq`
    /// mirror needs the `PartialEq` list SEPARATELY rather than assuming it equals the
    /// `Eq` one: the two come from independent fixpoints over the same fields, and
    /// `NonEq` REQUIRES `PartialEq`, so the mirror row has to carry the `PartialEq`
    /// conditions verbatim or `check_provider_requires` reports it too weak. Written by
    /// [`eq_derive::derive_conditional_eq`] and read by `eq_derive::run`, which mirrors
    /// each entry into the `NonEq` half (`NonEq[List] :- NonEq[T]`, ONE CLAUSE PER
    /// PARAMETER — a conjunction for `Eq`, a DISJUNCTION for `NonEq`).
    ///
    /// Recorded rather than recomputed because the two passes are separated by the
    /// typer AND by `check_provider_operations` (see [`eq_derive::run`]), and the
    /// candidate filter that produced these carriers — "no equality provision already
    /// names it" — reads the very relation the earlier pass then wrote into. Recomputing
    /// it at `run` would find our own derived rows and answer `spoken_for` for every
    /// carrier, mirroring nothing.
    ///
    /// DERIVED ONLY, and that is the soundness boundary: these carriers' equality is the
    /// STRUCTURAL, field-wise one this module derived, so an argument with no lawful
    /// equality genuinely makes the application unlawful. A carrier whose conditional
    /// `Eq` was WRITTEN (`Pair`) has an `eq` of the author's, which may be total at an
    /// argument its `provides` clause declines to claim — mirroring it would refuse a
    /// key on a guess. `Pair[A = Float, …]` therefore stays the gap §8.3 names.
    /// Each condition is kept as derived, its spec beside its parameter: a field that needs
    /// a parameter lawful (`s: Set[T = F]`, whose `PartialEq` asks `Eq[F]`) conditions the
    /// carrier's `PartialEq` on `Eq[F]`, not on `PartialEq[F]`.
    pub(crate) conditional_eq_conditions:
        std::collections::HashMap<(Symbol, Symbol), Vec<(Symbol, Symbol)>>,
    /// The `eq` and `hash` members the derivation gave composites
    /// (`eq_derive::derived_eq_member_source`, `derived_hash_member_source`, loaded by
    /// `load::load_derived_eq_members`), each by its symbol and its canonical copy. A code
    /// generator realizes a composite's equality itself (`operator==`, `derive`) and emits
    /// none of them; a declaration capturing one, or one capturing a name, is no capture: the
    /// loader wrote it, and no text reads it by its bare name.
    pub(crate) derived_members: std::collections::HashSet<Symbol>,
    /// WI-20260919-HXGXF — canonical carriers whose `anthill.reflect.TypeValue` provision
    /// THIS LOADER DERIVED, so the derived-only refusal can tell its own rows from an
    /// author's.
    ///
    /// The refusal cannot read provenance off the relation: a derived provision fact is
    /// deliberately indistinguishable from a written one (the whole point of deriving is
    /// that the two are the same claim). Reading "everything present before I derive" is
    /// right in the FIRST load phase and wrong in every later one, because the rows
    /// persist — the WI-1103 hazard. MEASURED: without this set a second
    /// `load_phase_inner` over the stdlib reported `HandWrittenTypeValue` for all ~200
    /// carriers the first phase had just derived, failing 126 tests.
    ///
    /// A SET RATHER THAN `mark_derived_provision`, deliberately: that mark is read by
    /// `self_supplied_entries` to decide a derived row adds NO dictionary slot, and these
    /// rows' conditions must become slots — they are what carries the type arguments to
    /// `type_value()`. Reusing it would empty the dictionary this feature exists to read.
    pub(crate) derived_type_value_carriers: std::collections::HashSet<Symbol>,

    // WI-348 (value-fact payoff): the `op_effects` side-table is GONE. A
    // `denoted`-bearing effect label (`Modify[c]`) now lives in the
    // `OperationInfo` fact itself — the loader builds that fact as a *value
    // fact* (a `Value::Node` head carrying a value effects list) and
    // `lookup_operation_info` reads the effects back from the fact. This is
    // the side-table collapse the WI-348 design doc names as the payoff:
    // effects ride in the queryable fact, not a Rust-side map.

    // Entity field type registry: functor symbol → [(field_name, type_term)].
    // Populated during load_entity, used by type_check_sorts.
    entity_field_types: HashMap<Decl, Vec<(Symbol, crate::eval::value::Value)>>,

    // WI-835 — every PARAMETERIZED TYPE INSTANTIATION the author WRITES: see
    // [`ParameterizedSite`] for what one is and which walks record them.
    //
    // RECORDED rather than checked in place because the check needs a COMPLETE
    // `provides` relation: `eq_derive::run` is the last load pass to assert
    // `SortProvidesInfo`, and a Float-composite key's `NonEq` comes from it, so
    // deciding at the lowering would silently pass every derived case.
    //
    // Push-only WITHIN a load; drained ONCE PER LOAD by `load_phase_inner`
    // (`take_parameterized_type_sites`) so a second `load_all` into the same KB
    // re-checks only ITS OWN sites. Leaving them would re-walk and re-report every
    // earlier batch's sites — the reason the sibling `resolved_requires_facts` below
    // exists.
    //
    // THE DRAIN IS THE CALLER'S, not a check's (WI-20260831-V25N3): TWO checks read this
    // batch now — `check_use_site_requires_eq` and `check_written_row_bindings` — and
    // whichever one drained would have left the other silently seeing nothing. The drain
    // hands each the sites it reads ([`WrittenTypeSites`]).
    parameterized_type_sites: Vec<ParameterizedSite>,

    // WI-20260913-KXNEX — every `provides` clause this load has WRITTEN, for
    // `typing::check_provision_names_carrier`. See [`WrittenProvidesClause`] for why
    // the check reads authors' clauses rather than filtering the provision relation.
    //
    // RECORDED rather than checked in place, for the reason its WI-835 neighbour above
    // is but a different one: not a relation that fills later, a DECLARATION that may.
    // Which parameter is a spec's carrier is read off the spec's operations
    // (`spec_carrier_param`), and cross-file mutual recursion (WI-321) lets a provision
    // load before the file declaring those operations does — so deciding at the clause
    // would answer "no carrier parameter" for a spec that has one and pass the very
    // shape the check exists to refuse.
    //
    // Push-only WITHIN a load; drained ONCE by `load_phase_inner`, so a second
    // `load_all` into the same KB re-checks only its own clauses.
    written_provides_clauses: Vec<WrittenProvidesClause>,

    // WI-20260923-ZBWMC — every use of the bare-spec sugar this load NARROWED (or found
    // ambiguous) from a carrier block's provisions, for
    // `typing::check_bare_spec_narrowings`. Recorded rather than checked in place for
    // the reason its KXNEX neighbour above is: the other provisions of the carrier may
    // stand in a file that has not loaded yet. Push-only within a load, drained once by
    // `load_phase_inner` beside it.
    bare_spec_narrowings: Vec<BareSpecNarrowing>,

    // WI-20261005-KSSA4 — every sort name a rule wrote in this load where it types a
    // value, for `typing::check_rule_sort_uses`. Recorded rather than checked in place
    // for its neighbours' reason; push-only within a load, drained once beside them.
    rule_sort_uses: Vec<RuleSortUse>,

    // SortRequiresInfo facts already finalized by resolve_requires_bindings.
    // Keyed by post-reassert RuleId. Lets incremental loads skip stdlib facts.
    resolved_requires_facts: HashSet<RuleId>,

    // WI-20260831-V25N3 — the clause facts `typing::check_written_row_bindings` has
    // ALREADY JUDGED for written effect-row labels, by RuleId.
    //
    // ITS TWO FACT SOURCES WALK THE WHOLE KB, unlike its third — the
    // `parameterized_type_sites` registry is DRAINED per load, so a site is judged in
    // the batch that wrote it and never again. The spec-clause and contract-clause walks
    // have no such boundary, so a `load_all` into a live KB of a CLEAN file into a KB that
    // already holds an offending clause re-reported that clause: MEASURED, a second
    // batch containing one unrelated sort failed with an error about a file it was not
    // given. This is the same per-ROW, cross-phase question `resolved_requires_facts`
    // above answers, keyed the same way.
    //
    // A RE-PRESENTED FILE IS STILL JUDGED, and the claim alone does not deliver that:
    // `assert_fact` / `assert_fact_value` hand back the EXISTING RuleId for a
    // structurally identical live fact (`live_dedup_hit`), so re-loading the very file
    // that wrote the clause lands on the id already in this set. (WI-1049's "a second
    // fact, with a new RuleId" is real but scoped to TYPE-PARAMETER-BEARING operations,
    // where `load_operation` mints a `fresh_var` per declared parameter and THAT is what
    // defeats hash-consing; a `SortProvidesInfo` / `SortRequiresInfo` /
    // `ProvidesConditionInfo` head carries no such var, nor does an `OperationInfo` head
    // for an op declaring no bracket parameters. Believing it cost a load-blocking
    // refusal: MEASURED, the same file re-presented to `load_all` into a live KB came back Ok
    // with zero errors — WI-20260901-EA6KS.)
    //
    // SO THE CLAIM IS DROPPED WHEN THE LOADER RE-PRESENTS THE FACT, and
    // [`Self::note_metadata_fact_presented`] is where: "already judged" has to mean
    // "already judged AND not written again since", and the only event that separates
    // those is an assertion coming from the declaration walk. That is why the drop lives
    // at the loader's three metadata entry points rather than at `assert_fact` itself —
    // `eq_derive::run` re-asserts its derived `SortProvidesInfo` rows on EVERY load
    // through `assert_fact_carrier`, and un-claiming those would re-report a row in a
    // batch that presented nothing, which is the bug this set exists to fix.
    //
    // AND A CHECK-LESS LOAD CLAIMS THE WHOLE RELATION AT ITS RETURN (WI-20260901-47VWX,
    // `typing::claim_written_row_bindings`). Dropping the claim is only half of what such
    // a load does to this set; the other half is the clause facts it CREATES, whose
    // RuleIds were in no earlier snapshot and which therefore stayed unclaimed for the
    // next batch to judge. That half cannot be keyed on the loader's own writers — a
    // forwarded provision is derived by `typing::derive_forwarded_provisions`, above the
    // stop and through `assert_fact_carrier` — so it is keyed on the READER's walk
    // instead. See [`crate::kb::typing::RowBindingRun`].
    judged_row_binding_clauses: HashSet<RuleId>,

    /// WI-1103 — the `SortProvidesInfo` rows [`eq_derive::run`] asserts (a Partial
    /// composite's derived `NonEq` + `PartialEq`). `check_provider_operations` skips
    /// their op-backing walk: a derived `NonEq`'s `nonEqRefl` witness is a PROPAGATED
    /// classification, witnessed by the partial field, not a hand-declared primitive
    /// — `eq_derive`'s module header owns that decision.
    ///
    /// The exemption used to be POSITIONAL — `run` stands after the coverage checks,
    /// so the rows it asserts were never walked. That protects the row being CREATED
    /// and not the row that already EXISTS: the fact persists in the KB, and every
    /// later `load_phase_inner` walks it BEFORE `eq_derive` re-runs, so a KB that
    /// loaded clean could not be loaded into again (`load_stdlib` + `load_all` into a live KB
    /// over the full closure died on WI-664's own derived rows, five of them).
    /// Keyed by RuleId, exactly like the sibling `resolved_requires_facts` above and
    /// for the same reason: the question is per-ROW and crosses phases.
    ///
    /// SCOPE is `run`'s rows ALONE, so this reproduces the placement rather than
    /// widening it. `derive_conditional_eq`'s derived `Eq`/`PartialEq` stand ABOVE the
    /// checks and stay held to them — they introduce no unbacked operation and are
    /// indistinguishable from the hand-written `provides PartialEq[T = X]`.
    unbacked_derived_provisions: HashSet<RuleId>,

    /// WI-1109 — PROVENANCE, not exemption, and the distinction is the whole reason this
    /// is a second map rather than a reuse of the one above. A row
    /// [`typing::derive_forwarded_provisions`] materializes from a forwarding
    /// (`C provides Ord` + `Ord provides WeakOrd` ⇒ `C provides WeakOrd`) is held to
    /// every check a written row is — a concrete `Ord` carrier really does owe a
    /// `compare`, so exempting it would suppress a CORRECT refusal. What it must not do
    /// is report that refusal against text the author never wrote: measured, a concrete
    /// carrier writing `provides Ord[T = MyBox]` and no `compare` was refused for
    /// "provides `WeakOrd` but backs no operation `WeakOrd.compare`", word for word what
    /// a carrier that HAD written `provides WeakOrd` gets. This records which spec the
    /// row came from so the diagnostic can say so.
    derived_provision_origin: std::collections::HashMap<RuleId, Symbol>,

    /// WI-20261006-SZKV7 — what decided each composite's equality AS THE LAST LOAD LEFT
    /// IT, keyed by canonical sort: who supplied its `eq`, and which provisions of
    /// `PartialEq` / `Eq` / `NonEq` were about it ([`eq_derive::EqualitySignature`]).
    /// Written at the end of every load — whether it succeeded or not, except that a
    /// composite the load was REFUSED over keeps its entry — and read at the next one,
    /// which is refused if an entry no longer matches: a composite's equality is closed
    /// by the load that defines it ([`eq_derive::later_equality_refusals`] has the
    /// reason, [`eq_derive::record_equality_signatures`] the rule for a failed load).
    ///
    /// A record of the KB's STATE, not of what a pass did — the same function computes
    /// both sides of the comparison — and scoped: a layer's discard restores it with the
    /// declarations it describes.
    equality_signatures: std::collections::HashMap<Symbol, eq_derive::EqualitySignature>,
    /// The rule slots each refused load filled. Its clauses stay in the knowledge base, and
    /// the clause typing reads every rule a seal does not hold at every load, as one load
    /// over everything would; a refused load's clauses were reported by that load, and a
    /// later one — its corrected retry — is not refused over them again
    /// ([`Self::is_clause_of_a_refused_load`]).
    refused_load_clauses: Vec<std::ops::Range<usize>>,
    /// The rule slots whose guard the loader refused — an introducer no head column names, a
    /// `require` naming no type parameter — and dropped: what the guard would have declared is
    /// reported there, and the clause's calls that needed it are not refused again.
    clauses_with_a_refused_guard: std::collections::HashSet<usize>,
    /// The head columns whose bound the clause's typing inferred rather than the author wrote
    /// (`typing::install_inferred_column_bounds`), by rule slot and column index: their
    /// generated test is the column's own type test, which states no requirement (060.1 §8.1).
    inferred_column_bounds: std::collections::HashSet<(usize, u32)>,

    // Source registry (file names/paths)
    pub(crate) sources: SourceRegistry,

    // Extent-source registry (proposal 057, WI-796/WI-797) — per-functor read
    // owners, successor to the retired `RouteHandler`/`routes` registry. Sources
    // in a `SourceId`-keyed slab, a functor→owner mount table, and materialized
    // per-functor read profiles. Empty by default; populated via
    // `register_extent_owner`. The resolver consults a mount through
    // `SearchStream::gather_extent_rows` and the loader refuses a resident
    // collision (WI-797). See `kb/extent.rs`.
    pub(crate) extents: extent::ExtentRegistry,

    // WI-1122 — the EMBEDDER-supplied half of the `operation_map` host-function
    // table, the open complement of `eval::builtins::HOST_FNS`. Empty by default;
    // populated via `register_host_fn`. It lives HERE, not on the `Interpreter`,
    // because `run_in_bridge_interp` builds a fresh interpreter from the (mem::taken)
    // KB per bridged evaluation and registers builtins on it — the KB is the only
    // thing that survives. See `kb/host_fns.rs` for the full argument.
    pub(crate) host_fns: host_fns::HostFnRegistry,

    // WI-218 / WI-873 — the static-dispatch rewrite table: one entry per
    // classified CALL SITE, holding the rewritten apply term and the spec op the
    // call was spelled with. Read by reflection / proof-record specialization /
    // debug tooling for provenance ("this was originally Spec.op, dispatched to
    // Impl.op"). The interpreter never reads it — post-WI-248 it takes `CallClass`
    // off the `NodeOccurrence` directly.
    //
    // WI-873 REPLACED TWO TERM-KEYED MAPS WITH THIS ONE SITE-KEYED MAP, and the key
    // is the whole fix. `dispatch_rewrites` used to be keyed by an "original apply
    // TermId" that `req_insertion::materialize_apply` SYNTHESIZED as
    // `apply(fn = Ref(functor), args = nil())` — a term naming the functor and
    // nothing else. Terms are hash-consed, so every call site of one spec op in the
    // whole image collapsed to ONE TermId, and the recorders' idempotence guard
    // (`contains_key`) then dropped every site after the first. MEASURED at this
    // ticket: stdlib + one fixture classifies 47 call sites and recorded 16 entries
    // — one per distinct functor — and adding a second fixture that indisputably
    // defers `PartialEq.eq` again left the total at 16, with WHICH sort's rewrite
    // survived varying per process (`op_records` is a `HashMap`).
    //
    // So the key must identify the SITE, not the callee: the operation whose body
    // holds the call, the functor it is spelled with, and its span. See [`CallSite`].
    pub(crate) dispatch_rewrites: HashMap<CallSite, DispatchRewrite>,

    // WI-945 — call sites whose parent-bundle dictionary could not be built because a
    // requirement element is left GENUINELY UNCONSTRAINED (§5.2), parked until every
    // operation body is typed. See `typing::UnsuppliableRequirement` for why the
    // verdict cannot be reached at the call: the σ that names the element lives only
    // there, and whether the callee's body ever READS the slot is answerable only
    // once that body has been classified.
    pub(crate) unsuppliable_requirements: Vec<typing::UnsuppliableRequirement>,

    // WI-20260911-5G28A S2 / WI-20261117-8J8NG — what the routes of the citations typed since
    // the typer run began refused, each at its citation with its file, kept for the run's
    // report. See `typing::route_citation`.
    pub(crate) citation_refusals: Vec<(typing::TypeError, Option<crate::span::SourceId>)>,

    // WI-20261117-8J8NG — a citation typed while the typer run has not yet elaborated the
    // rules it cites, routed once it has: one in a body typed on demand from the rule sweep.
    // See `typing::route_citation`.
    pub(crate) pending_citation_routes: Vec<typing::PendingCitationRoutes>,
    /// WI-20261117-8J8NG — has the typer run elaborated its rules ([`typing::route_citation`])?
    /// `true` outside a run: what the KB holds was elaborated by the run that loaded it.
    pub(crate) rules_elaborated: bool,
    /// WI-20261117-8J8NG — the bodies the typer run in progress types, while it types them
    /// ([`typing::body_readiness`]). `None` outside a run.
    pub(crate) bodies_in_run: Option<typing::BodiesInRun>,

    // WI-226 Cache A — memoized FLATTENED direct `requires` chain per sort.
    // WI-657(12) revived this (WI-230 → WI-657 it was dormant): it now caches the
    // flattened `Rc<Vec<RequiresEntry>>` that `typing::direct_requires_chain_rc`
    // returns — the per-op `set_enclosing_sort` snapshot is then an `Rc` bump, not a
    // fresh Vec + per-entry clone off the (already-cached) `requires_tree`. Derived
    // purely from `requires_tree`, so it MUST be — and is — cleared together with
    // `requires_tree_cache` by `invalidate_requires_chain_cache` whenever
    // `SortRequiresInfo` changes; it can never outlive the tree it flattened. (Note:
    // the `requires_chain_cache_contains` accessor reads `requires_tree_cache`, not
    // this field.)
    pub(crate) requires_chain_cache:
        RefCell<HashMap<Symbol, Rc<Vec<crate::kb::typing::RequiresEntry>>>>,

    // WI-230 — memoized substitution-composed `requires` tree per sort.
    // Each entry is the `Rc<Vec<RequiresNode>>` `requires_tree(kb, S)`
    // returns. Same lifetime as Cache A: fills lazily during typing;
    // invalidated by `invalidate_requires_chain_cache`.
    pub(crate) requires_tree_cache:
        RefCell<HashMap<Symbol, Rc<Vec<crate::kb::typing::RequiresNode>>>>,

    // Memoized synthesized requirement-param names per parent sort —
    // `__req_<spec short name>` in chain order. Same lifetime as the
    // requires caches (derives from the chain); invalidated by
    // `invalidate_requires_chain_cache`. Avoids rebuilding the Vec +
    // collision-disambiguation HashMap on every frame push.
    pub(crate) synth_req_names_cache: RefCell<HashMap<(Symbol, Option<Symbol>), Rc<Vec<Symbol>>>>,

    /// WI-822 LEG 1 — memoized per OPERATION: its own op-scoped `requires` chain
    /// (`typing::op_requires_chain_rc`) and the `__req_*` names of the frame slots
    /// that chain contributes AFTER its parent sort's (`typing::synth_op_req_names`).
    /// Two maps, both keyed by the operation symbol, because the entries are decoded
    /// from `OperationInfo` while the names additionally depend on the parent sort's
    /// chain (a base that collides with a sort slot's is disambiguated on the OP
    /// side, so the sort half's naming is untouched).
    ///
    /// Cleared by `invalidate_requires_chain_cache` alongside the sort-keyed caches:
    /// the names derive from `provider_dict_chain`, so a chain change must drop them
    /// too. The ENTRIES do not (an op's `requires` is fixed at load), but they are
    /// cleared with the rest rather than kept — one lifetime is easier to reason
    /// about than two, and refilling is one `lookup_operation_info`.
    pub(crate) op_requires_chain_cache:
        RefCell<HashMap<Symbol, Rc<Vec<crate::kb::typing::RequiresEntry>>>>,
    pub(crate) synth_op_req_names_cache: RefCell<HashMap<Symbol, Rc<Vec<Symbol>>>>,
    /// WI-822 LEG 1 — the COMPOSED frame chain and its COMPOSED names, per operation:
    /// what `op_dict_entries` / `DictChain::names` hand out for an operation that
    /// writes `requires` of its own. Memoized because both are read PER DISPATCH — the
    /// frame push, the caller-slot strip, the deferred-slot lookup — and each would
    /// otherwise allocate a fresh `Vec` concatenating two memoized halves.
    /// `anthill.prelude.List.member` is on that path in every program that loads the
    /// stdlib. Filled only for the operations that HAVE an op half; the rest return the
    /// sort's own memoized `Rc` and never reach these maps.
    pub(crate) op_dict_chain_cache:
        RefCell<HashMap<Symbol, Rc<Vec<crate::kb::typing::RequiresEntry>>>>,
    pub(crate) op_frame_names_cache: RefCell<HashMap<Symbol, Rc<Vec<Symbol>>>>,
    /// The frame slots a member reads its own requirements from, each beside the spec
    /// operation's slot for the same requirement, per `(spec operation, member)`
    /// (`typing::member_slots_at_spec_op`). Read off the two operations' frame chains at
    /// every dispatch that lands on a member with a requirement of its own, and forgotten
    /// with those chains.
    pub(crate) member_slots_at_spec_op_cache:
        RefCell<HashMap<(Symbol, Symbol), Rc<Vec<(Symbol, Symbol)>>>>,

    /// WI-869 / proposal 066 §7 — memoized DICTIONARY chain per (carrier, provision
    /// layout key): the sort's own `requires` chain followed by that provision's `:-
    /// goals` (`typing::provider_dict_chain`). Only keyed entries live here; the
    /// unkeyed chain is the sort-level `Rc` itself. Cleared by
    /// `invalidate_requires_chain_cache` alongside the two caches above, whose
    /// `requires_tree` it derives from — and, WI-1033, ALSO from
    /// `ProvidesConditionInfo` facts, which nothing retracts or re-asserts after the
    /// load that emits them.
    pub(crate) provider_dict_chain_cache:
        RefCell<HashMap<(Symbol, Symbol), Rc<Vec<crate::kb::typing::RequiresEntry>>>>,
    /// Memoized `typing::provider_dispatch_chain` per (provider, spec): the chain above
    /// followed by the requirements of the third-sort members the provision binds. Cleared
    /// with the chain caches, which it extends.
    pub(crate) provider_dispatch_chain_cache:
        RefCell<HashMap<(Symbol, Symbol), Rc<crate::kb::typing::DispatchLayout>>>,
    /// Proposal 066 §7 — memoized `typing::provision_layout_key` per (carrier, provision)
    /// and `typing::provision_member_of` per operation. Both decode facts
    /// (`ProvidesConditionInfo`, `ProvisionMemberInfo`) and both are read per dispatch —
    /// eval's frame push asks the target's provision every call. Cleared with the chain
    /// caches above, which they key.
    pub(crate) provision_layout_key_cache: RefCell<HashMap<(Symbol, Symbol), Option<Symbol>>>,
    pub(crate) provision_member_cache: RefCell<HashMap<Symbol, Option<Symbol>>>,

    // WI-424 — memoized `(param symbol, canonical Var term)` pairs per
    // parametric sort (`typing::sort_type_params_as_pairs`). Consulted on hot
    // paths (per apply call site in the typer's receiver classification, per
    // value-directed dispatch at eval); the uncached computation walks the
    // whole symbol table + per-param SortAlias scans. A sort's params and
    // their alias facts are fixed at scan/load time, so entries never go
    // stale within a session.
    pub(crate) sort_param_pairs_cache: RefCell<HashMap<Symbol, Rc<Vec<(Symbol, TermId)>>>>,

    // WI-1076 — memoized `typing::spec_carrier_param`: which declared type
    // parameter of a spec its operations RECEIVE ON, i.e. which one is its
    // carrier, or `None` for a self-representing spec that receives on itself.
    // Keyed by CANONICAL sort symbol, so a twin copy of a spec answers with the
    // declaration's own parameters rather than falling through to an empty op
    // list. Cached for the same reason the pairs above are: it is read per
    // provision on the dot-call receiver probe, and computing it builds an
    // `OperationInfoFull` per declared operation.
    //
    // NOT stale-free the way `sort_param_pairs_cache` is, and the difference is
    // real: a sort's type PARAMETERS are fixed at load (059 R3 refuses a binder
    // in a secondary entry), but its OPERATIONS are not — 059 R2 lets a
    // secondary entry add one, which is what `merge_secondary_entry_operations`
    // exists to fold in, and `load_all` into a live KB re-runs that phase on an
    // already-populated KB. That pass therefore CLEARS this map; it is the only
    // writer of a sort's operation list after load, so it is the only
    // invalidation point.
    pub(crate) spec_carrier_param_cache: RefCell<HashMap<Symbol, Option<Symbol>>>,

    // WI-20261005-KSSA4 — memoized `typing::spec_is_self_representing`: does some
    // operation of the sort receive on the sort itself. Derived from the sort's
    // operation list, as the memo above is, and invalidated with it. The subtype
    // relation asks it of every provider it admits at a value position.
    pub(crate) spec_self_representing_cache: RefCell<HashMap<Symbol, bool>>,

    // Proposal 073 §2 — memoized `typing::is_abstract_carrier_sort`: a self-representing
    // sort with no constructors that some sort provides, whose values are instances. Read
    // by eval where it pairs a value, so it is a map read there; cleared with the chain
    // caches, a provision of a later load being what can change it.
    pub(crate) abstract_carrier_cache: RefCell<HashMap<Symbol, bool>>,

    // WI-20260829-N01PY — the `(carrier, spec)` witness-admissibility questions currently
    // IN FLIGHT, and it is a correctness guard rather than a memo.
    //
    // `witness_provides_admissibly` answers a subtype question by calling `resolve`, and
    // `resolve` calls back into the subtype relation when it matches a candidate head
    // (`dispatch_values_match` → `types_compatible`). A provision whose carrier binding is the
    // SPEC ITSELF closes that loop: asking "is `A` a `Sp`" resolves `Sp[C = A]`, whose
    // candidate `SpW provides Sp[C = Sp]` is matched by comparing `A` against `Sp` — which
    // is the question we started from. MEASURED: a stack overflow, where the same program
    // was a clean type error before the leg existed, so the guard is not defensive.
    //
    // A goal already being asked cannot answer itself, so re-entry returns `false` — the
    // same verdict the walk had before, reached without the recursion. `resolve`'s own
    // `stack` cannot serve: it is allocated per `resolve` call, so it cannot see across
    // this boundary.
    //
    // KEYED ON THE ACTUAL'S FULL TYPE, not on its base SORT, and the difference is a
    // suppression bug rather than a nicety (found by /code-review): the question is about
    // the whole type, so a base-keyed set collapses `MappedStream[Source = List[…]]` onto
    // `MappedStream[Source = MappedStream[…]]` and would answer the inner ask `false`
    // because an OUTER ask with the same base is on the stack — silently disabling the
    // feature for a nested combinator chain. The key is the type's STRUCTURE
    // ([`term_view::GoalKey`]), read through the view: a type is asked on the carrier it
    // rides, one that holds a value on an occurrence, and a walk may hand the same type back
    // as a new allocation — so the genuine self-recurrence (the same type meeting the same
    // spec) collides by what the type is, as two hash-consed terms do, and still terminates.
    // A part the view cannot read keys alike in two types; the second is then answered
    // `false` too, the conservative direction.
    //
    // AND `false` IS THE RIGHT ANSWER AT A RE-ENTRY, not merely a safe one: the only way
    // to reach it is for "is this type that spec" to be its own sub-question, and a
    // question is not evidence for itself. Whatever INDEPENDENT provision can answer it is
    // still weighed — in the measured fixture the witness answers and the self-carried
    // rival drops out, which is why that row asserts a VALUE and not just "no crash".
    pub(crate) witness_admissibility_in_flight:
        RefCell<std::collections::HashSet<(term_view::GoalKey, Symbol)>>,

    // WI-226 Cache B — memoized spec-op SLD dispatch results, keyed by
    // `(op_short, SortGoal, scope)`. Saves re-walking `SortProvidesInfo`
    // for repeated spec-op calls at the same (spec, bindings, scope) —
    // common in bodies that call `eq(a, b); eq(c, d); …` at the same T.
    //
    // The scope is captured as `Vec<RequiresEntry>` in the key, so calls
    // from different enclosing sorts don't collide. Within one body the
    // scope is fixed and the key effectively reduces to the goal + op.
    //
    // WI-507: the op's short-name symbol is part of the key. The cached
    // `DispatchOutcome` resolves the impl op via `sort_ops_lookup(impl_sort,
    // op_short)`, so two DIFFERENT carrier-only ops on the SAME carrier
    // (e.g. `clear(s)` and `insert(s, x)` on a `MutableStack`) produce the
    // same goal but must NOT share a memo entry — without `op_short` the
    // first-resolved op poisons the other (`clear` → `MutableStack.insert`).
    //
    // Same lifetime caveat as Cache A: callers asserting new
    // `SortProvidesInfo` post-typing must call
    // `invalidate_resolve_cache`.
    //
    // WI-829: the trailing `bool` records whether the resolution ran with a
    // call-site σ context (`dispatch_spec_op_cached`'s `disambig`). σ makes the
    // scope `FromScope` check σ-precise (a shallow-vs-deep compound frame entry
    // no longer coarse-covers a deeper goal), so the σ-present and σ-less regimes
    // can produce DIFFERENT outcomes for the same `(op, goal, scope)` and must
    // not share a memo entry. Within one regime the result is goal-determined
    // (body-local rigids appear in the goal), so caching stays sound.
    //
    // WI-841: the `Option<InstanceSelection>` is what the CALL SITE explicitly selected
    // for this dispatch (058 §4.5 step 0). Unlike the σ flag beside it, its CONTENT
    // decides the outcome — a pinned goal resolves to the pinned impl — so the selection
    // itself is the key, not merely whether one was present. WI-20261013-0K8WD: the
    // dispatch's own and not the call's whole list, whose other entries are for the
    // requirements the callee names and do not reach this goal.
    pub(crate) resolve_cache: RefCell<
        HashMap<
            (
                Symbol,
                crate::kb::typing::SortGoal,
                Vec<crate::kb::typing::RequiresEntry>,
                bool,
                Option<crate::kb::typing::InstanceSelection>,
                // WI-20260918-CKD4J — the enclosing operation's own `requires`, which
                // answer a conditional provision's SUB-goals and so change the outcome.
                Vec<crate::kb::typing::RequiresEntry>,
            ),
            (
                crate::kb::typing::DispatchOutcome,
                Option<crate::kb::typing::ResolvedRequiresNode>,
            ),
        >,
    >,

    // WI-20260926-QPC89 — memoized resolutions of a GROUND goal in an EMPTY scope
    // (`typing::resolve_in_empty_scope`), keyed by the goal and the rung it was asked at.
    // Those are the routes that hold argument values and no caller dictionary: a rule
    // body's requirement read derives `WeakOrd[T = Int64]` from `cmp(1, 5, ?c)`'s `1`,
    // and a bridged call its frame, and each derived it again at every query (MEASURED:
    // 90 % of such a query). The answer is read off the declarations and the provisions,
    // so it is dropped with the resolve cache at the start of a typer run, and wherever a
    // provision row is filed or unfiled (`typing::file_provision_fact`) — the one way a
    // run changes what a goal resolves to. And at every retract: a key holds `TermId`s it
    // keeps no reference to, and a retract can free a slot that a later term reuses, so a
    // kept key could come to name another goal.
    pub(crate) empty_scope_resolve_cache: RefCell<
        HashMap<
            crate::kb::typing::EmptyScopeKey,
            crate::kb::typing::ResolutionResult,
        >,
    >,

    // WI-20261013-WF14Z — the columns a goal on each relation reads
    // (`typing::rule_goal_columns`), and the cycle of relations each relation is in
    // (`typing::same_rule_goal_cycle`). Read off the clauses as they stand, so dropped with
    // the resolve cache at the start of a typer run and wherever a clause is stored or taken
    // out (`invalidate_rule_goal_columns`).
    pub(crate) rule_goal_columns_memo: RefCell<
        HashMap<Symbol, Option<Rc<Vec<(crate::kb::typing::SlotKey, crate::kb::typing::ColumnType)>>>>,
    >,
    pub(crate) rule_goal_cycle_memo: RefCell<HashMap<Symbol, u32>>,
    // The relations whose goal columns are being read right now, ON THE STACK: every insert
    // is paired with a remove on the way out, and a goal on one of them reads nothing. Not a
    // memo, so not dropped with the two above — a clause stored while a relation is being
    // read must not take the guard away.
    pub(crate) rule_goal_columns_in_flight: RefCell<std::collections::HashSet<Symbol>>,

    // WI-240 — per-impl-sort operations table; see `SortOpsTable`.
    // Built at load time, read by dispatch consumers via
    // `sort_ops_lookup`.
    pub(crate) sort_ops: SortOpsTable,
    // WI-876 — operations a binding block gave a host implementation
    // (`operation_map`). The cache and the two membership indexes derived from it;
    // all three written by `load::build_host_op_mappings`. See `is_host_mapped_op`
    // and `is_interpreter_mapped_op` for why the indexes differ.
    host_mapped_ops: std::collections::HashSet<Symbol>,
    interpreter_mapped_ops: std::collections::HashSet<Symbol>,
    host_op_mappings: Vec<load::HostOperationMapping>,
    // WI-880 — the VALIDATED registration list derived from `host_op_mappings`: each
    // mapping's `host_fn` key already resolved to its function and its arity already
    // checked against the declaration, under BOTH spellings of the operation's symbol.
    //
    // WHY IT IS CACHED, and it is not a micro-optimisation. `register_operation_mappings`
    // runs for EVERY fresh interpreter, and `run_in_bridge_interp` builds one per bridged
    // evaluation — once per SLD goal whose operation must be evaluated, once per `@[simp]`
    // macro fire — where `register_standard_builtins` IS the entire startup cost, the KB
    // being `mem::take`n with no parse and no load. Per crossing it cost, PER MAPPING:
    // three `String` clones in the snapshot (of which `op_qn` and `host_fn` are read only
    // inside the two error arms), a linear scan of the `HOST_FNS` key table, an arity
    // lookup, and a `canonical_sym` qualified-name hash. WI-881 took the stdlib's mapping
    // count from 25 to 50 and this ticket takes it past 60, so the multiplier grows with
    // every carrier that stops being served by a spec-op registration.
    //
    // A mapping this runtime cannot run is cached too, as the reason it cannot, which the
    // entry registered in its place raises at the call: diagnosed once, reported the same
    // at every crossing that reaches it.
    //
    // INVALIDATED BY `set_host_op_mappings`, its sole producer's sole writer, so the
    // cache cannot outlive the mappings it was derived from.
    host_op_registrations:
        std::cell::OnceCell<Vec<(Symbol, crate::eval::builtins::HostRegistration)>>,
    // WI-889 — bodyless `const`s a binding block gave a host value source
    // (`const_map`). Written by `load::build_host_const_mappings`. No membership
    // index alongside it, unlike `host_op_mappings`: a const is a value source read
    // by `force_const`, not a dispatch target the typer routes on.
    host_const_mappings: Vec<load::HostConstMapping>,
    // WI-860 (058 §3.6) — the materialized `default_provider` relation. Written by
    // `defaults::build_default_provider_index` once every `SortProvidesInfo` fact is
    // asserted. `None` on a KB that never ran that pass, which is NOT the same as an
    // empty index and is why this is an `Option`: a bare hand-built KB must not read as
    // "measured, and no carrier has a default". Nothing consumes it yet — 058 rung 2a
    // is WI-861.
    default_providers: Option<defaults::DefaultProviderIndex>,
    // WI-1033 / WI-862 — the per-scope `provides`-CLAUSE counter. A provision's
    // conditions are a conjunction WITHIN one clause and a disjunction ACROSS clauses,
    // so a reader has to know which clause a condition came from, and two clauses of one
    // scope must never share an index or their condition sets merge.
    //
    // ON THE KB, not on the loader, because a scope's clauses can come from MORE THAN
    // ONE FILE and a `Loader` is built per file. Two openers exist today — a sort body
    // (or a 059 R3 secondary entry to it) and a proposal-038 `provides <Carrier>
    // language <L> … end` binding block — and the shipped tree already splits `Float`
    // across `stdlib/` and `anthill-stl/`. A per-file counter restarts at 0 for the
    // second file and hands its first clause the index the first file's already used.
    provides_clause_seen: HashMap<ScopeId, usize>,
    /// Proposal 066 §7.5 — written `provides` clauses per (carrier, provided spec base),
    /// recorded by the loader BY CONTENT — each clause's lowered condition list.
    /// `SortProvidesInfo` cannot answer it: two clauses of one spec write the SAME row,
    /// which the fact store keeps once. Nor can a count or a source location: re-loading
    /// the same files (the idempotency the witness tests pin) re-parses them with new
    /// source ids, and would turn every spec into two alternatives. Two clauses with
    /// the same carrier, spec and conditions ARE one provision. A record also keeps what
    /// a later load's clause is judged by behind a seal ([`ProvisionClause`]).
    provides_clause_counts: HashMap<(Symbol, Symbol), Vec<ProvisionClause>>,
}

/// One recorded `provides` clause ([`KnowledgeBase::record_provides_clause`]).
#[derive(Clone, Debug)]
pub(crate) struct ProvisionClause {
    /// The lowered conditions: with the key, the clause's identity.
    pub(crate) conditions: Vec<crate::eval::value::Value>,
    /// The view it provides, as its provision row holds it.
    pub(crate) spec_view: crate::eval::value::Value,
    /// Where it was written. A derived clause has no site.
    pub(crate) site: Option<crate::span::SourceSpan>,
}

/// WI-20260901-EA6KS — the per-load bookkeeping that belongs to the LOAD CHECKS, taken
/// by [`KnowledgeBase::load_check_marks`] and put back by
/// [`KnowledgeBase::restore_load_check_marks`].
///
/// THE REGISTRY IS WRITTEN BY THE ITEM WALK AND READ ONLY BY A CHECK, and a load with
/// [`LoadOptions { run_typer: false }`](load::LoadOptions) stops before those checks run.
/// (Until WI-20260901-Q68AK that partial shape was a separate `load::load` entry point;
/// folding it into an option changed where the capture lives, not the rule.) Leaving what
/// it wrote in place hands the NEXT batch work it did not do, measured:
/// `parameterized_type_sites` is push-only within a load and drained ONCE by
/// `load_phase_inner`, so a partial load's sites simply waited — the next batch drained
/// them and reported 1 refusal for the earlier file.
///
/// THE CLAIM HALF LEFT THIS STRUCT AT WI-20260901-47VWX, and where it went is the point.
/// It used to snapshot and restore `judged_row_binding_clauses`, which neutralized a
/// claim the partial load DROPPED and was silent about a clause fact it CREATED: a fresh
/// RuleId was never in the snapshot, so restoring left it unclaimed and the next
/// `load_all` of a clean unrelated file judged it and refused, naming a file it was never
/// handed — the very symptom this struct's doc claimed the restore removed. The repair is
/// [`crate::kb::typing::claim_written_row_bindings`], a run of the check's OWN walk that
/// claims and judges nothing, and it subsumes the restore: a clause whose claim the load
/// dropped is a clause in the KB, so the walk re-claims it. A SNAPSHOT WAS THE WRONG
/// SHAPE for that half — it can only put back what was already there — and the site half
/// keeps it because a site registry genuinely is restored to what the load found.
///
/// THE SITE HALF DROPS A REFUSAL for a file loaded partially — the WI-644 use-site
/// `requires Eq` one and the written-row check's own site-sourced one — where before they
/// surfaced in whichever later batch happened to drain the registry. They are not
/// relocated; nothing judges them. That is a real loss and it is the lesser one: the
/// alternative is that a `load_all` into a live KB of a clean unrelated file FAILS, which
/// is the outcome WI-20260831-V25N3 was filed for, and it makes the entry point unusable
/// in exactly the incremental workflow it exists to serve.
///
/// A PARTIAL LOAD COULD IN PRINCIPLE RUN THOSE TWO CHECKS over its own drained sites, and
/// deliberately does not: `check_use_site_requires_eq` reads `eq_derive::run`'s derived
/// `NonEq` rows, which stand BELOW the stop point, so it would answer a Float composite
/// WRONGLY rather than not at all. A false refusal is worse than a missing one.
pub(crate) struct LoadCheckMarks {
    parameterized_type_sites: usize,
    /// WI-20260913-KXNEX — the written-`provides` registry, captured and truncated on
    /// exactly the same terms and for exactly the same reason: it is push-only within a
    /// load, drained BELOW the `run_typer: false` return, and leaving a partial load's
    /// clauses behind hands the next batch a refusal about a file it was never given.
    written_provides_clauses: usize,
    /// WI-20260923-ZBWMC — the bare-spec narrowing registry, on the same terms: drained
    /// beside the written-`provides` one, so it is left behind by the same partial load.
    bare_spec_narrowings: usize,
    /// WI-20261005-KSSA4 — the rule-head bound registry, on the same terms.
    rule_sort_uses: usize,
}

/// WI-709: how a sort application's type arguments failed to fit the sort's declared
/// type params. Produced by [`KnowledgeBase::check_sort_type_args`] and rendered by
/// [`TypeArgProblem::describe`], so the type-position (`LoadError::InvalidTypeArgument`)
/// and value-position (`TypeError::InvalidTypeArgument`) diagnostics read the same.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeArgProblem {
    /// A named type argument keys a param the sort never declares — `Cell[W = Int64]`,
    /// where `Cell` declares only `V`.
    UndeclaredParam { param: String },
    /// More positional type arguments than there are declared params left to bind —
    /// `Cell[Int64, String]`, or any argument at all on a non-parametric sort.
    ExcessPositional { given: usize, free: usize },
    /// WI-764: one param bound TWICE — `Relation[T = A, T = B]`. A type application binds
    /// each param once; two bindings for one slot are two contradictory claims about the
    /// same type, and nothing downstream can pick between them. Caught at the gate that
    /// already validates a type application's named arguments, because every consumer that
    /// later reads bindings by param key resolves one of the two silently: `binding_for_param`
    /// takes the first, so `Relation[T = <right>, T = <wrong>]` checked clean while the
    /// reverse order rejected — a wrong schema accepted, order-dependently.
    ///
    /// A WRITTEN TYPE never carries one (WI-20260929-AAQT5): both type lowerings leave the
    /// second binding out of the type they build ([`KnowledgeBase::fit_type_args`]), for a
    /// sort head and a constructor head alike. The value and term positions still gate on
    /// a `Sort` head ([`KnowledgeBase::check_sort_type_args`]), so a consumer reading a
    /// term built there must not depend on a bindings list being duplicate-free.
    DuplicateParam { param: String },
    /// A `?_` given to a type an operation body builds, written again elsewhere in the
    /// operation (`Duo[L = ?_, R = ?_]`, or `Boom[Reason = ?_]` twice): one variable over
    /// the declaration, tying the places, which a value of a type cannot hold. A `?`, or a
    /// `?_` written once, leaves its slot open there (§8.1).
    VariableArgument,
}

impl TypeArgProblem {
    /// One message, shared by both positions' diagnostics. `head` is the application's
    /// head as written. A constructor's parameters are its sort's
    /// ([`KnowledgeBase::type_arg_owner`]), and the message then says whose they are; any
    /// other head answers for the parameters it declares itself — a spec clause reports
    /// through here of heads no type lowering admits (`provides g[Int64, Bool]`, `g` an
    /// operation with one bracket parameter).
    pub fn describe(&self, kb: &KnowledgeBase, head: Symbol) -> String {
        let sort = kb.qualified_name_of(head);
        let owner = kb.type_arg_owner(head).unwrap_or(head);
        let declared = kb.type_params_of_sort(owner);
        let declares = if declared.is_empty() {
            "declares no type parameters".to_owned()
        } else {
            format!("declares type parameter(s) {}", declared.join(", "))
        };
        // `head` may be a constructor's type face, its owner never is.
        let declares = if owner == head.plain() {
            format!("it {declares}")
        } else {
            format!("its sort `{}` {declares}", kb.qualified_name_of(owner))
        };
        match self {
            TypeArgProblem::UndeclaredParam { param } => {
                format!("`{sort}` has no type parameter named '{param}' — {declares}")
            }
            TypeArgProblem::DuplicateParam { param } => format!(
                "`{sort}` binds the type parameter '{param}' more than once — a type \
                 application binds each parameter once, and two bindings for one slot are \
                 two contradictory claims about the same type"
            ),
            TypeArgProblem::ExcessPositional { given, free } => format!(
                "`{sort}` is over-applied: {given} positional type argument(s) but only \
                 {free} declared type parameter(s) left to bind — {declares}"
            ),
            TypeArgProblem::VariableArgument => format!(
                "`{sort}` is given `?_`, in a type an operation body builds, and the operation \
                 writes that `?_` again: it is one variable tying the places, and a value of a \
                 type holds no variable — write `?` for each slot left open, or the type"
            ),
        }
    }
}

/// WI-20260929-AAQT5 — how the arguments of ONE written type application bind, argument
/// by argument. From [`KnowledgeBase::fit_type_args`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeArgFit {
    /// For each written argument, in source order: the index in `declared` of the
    /// parameter it binds, or `None` for an argument the head has no parameter for — a
    /// name it does not declare, a parameter already bound, a positional with none left.
    pub slots: SmallVec<[Option<usize>; 4]>,
    /// The first argument that does not fit, when one does not.
    pub problem: Option<TypeArgProblem>,
}

/// WI-1046 — one positional slot of a goal CONNECTIVE that does not hold plain data,
/// from [`KnowledgeBase::goal_slot_readings`].
///
/// `tuple_wrapped` says the slot holds a `tuple(g₁, …, gₙ)` CONJUNCTION WRAPPER rather
/// than a single goal — the shape the loader gives a bounded quantifier's body and a
/// discharge's consequent. It rides here rather than being re-derived per reader
/// because a reader that forgets it either walks the wrapper as a goal (whose functor
/// names nothing, so it reports as dangling) or misses the goals inside it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct GoalSlot {
    pub index: usize,
    pub tuple_wrapped: bool,
    pub reading: SlotReading,
}

/// WI-1058 — WHAT the resolver does with a connective's non-data slot. The three
/// readings are not interchangeable, and until this ticket only the first was written
/// down: `assumed_body_functors` re-derived the second from a hand-written
/// `local_name_of(f) == "forall_impl"` test, and the third was written down NOWHERE, so
/// a discharge's BINDER tuple read as data and the typer walked `tuple(?f₁, …)` as a
/// call on a functor that names nothing (measured: 21 of the 323 reports a widened
/// rule-body walk produced).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SlotReading {
    /// A goal the resolver PROVES — a `not` negand, an `or` / `push_choice` branch, a
    /// quantifier body, a discharge's consequent. The only reading
    /// [`KnowledgeBase::goal_arg_slots`] returns, so its three pre-existing readers
    /// (the query walk, the rule-body walk, the loader's boolean routing) are unchanged
    /// by the other two.
    Proved,
    /// A goal the resolver ASSUMES — a discharge's antecedents (`forall_impl`'s arg 1),
    /// which it pushes as `AssumedFact`s for the consequent to discharge against.
    /// Goal-SHAPED (so the typer reads it as a goal) but NOT proved: the predicates it
    /// names are DECLARED by this slot and carry no clause anywhere, which is why
    /// [`KnowledgeBase::undefined_rule_body_goals`] must collect them
    /// ([`KnowledgeBase::assumed_body_functors`]) rather than refuse them.
    Assumed,
    /// The VARIABLES a quantifier / discharge scopes — `forall_impl`'s binder tuple,
    /// `forall_in` / `some_in`'s binder. Neither a goal nor data: there is nothing to
    /// prove and nothing to type.
    Binders,
}

impl KnowledgeBase {
    /// WI-20260924-SNJPR — the sort `sym` names once every type-alias link is followed
    /// (`sort A2 = A`, `sort A = Store[…]` ↦ `Store`), or `None` when `sym` is no alias
    /// with a known head — including an alias whose chain comes back to itself, which the
    /// spec-clause reader refuses by name (`alias_expansion`), and one whose chain ends at
    /// an alias the scan has not resolved yet (its target an import still waiting), which
    /// a reader must wait for rather than read as a sort.
    pub(crate) fn alias_head(&self, sym: Symbol) -> Option<Symbol> {
        let mut cur = *self.alias_heads.get(&sym)?;
        let mut seen = vec![sym];
        while let Some(&next) = self.alias_heads.get(&cur) {
            if seen.contains(&cur) {
                return None;
            }
            seen.push(cur);
            cur = next;
        }
        (!seen.contains(&cur) && !self.scan_alias_decls.contains_key(&cur)).then_some(cur)
    }

    /// WI-20260924-SNJPR — is `sym` a type alias the scan declared (its head resolved or
    /// not yet)?
    pub(crate) fn is_scan_alias(&self, sym: Symbol) -> bool {
        self.alias_heads.contains_key(&sym) || self.scan_alias_decls.contains_key(&sym)
    }

    /// WI-628 — the carrier-`eq` sub-proof depth budget used in production
    /// ([`Self::prove_rule_predicate`]); a `cfg(test)` field overrides it in tests.
    pub(crate) const DEFAULT_SEM_EQ_SUB_DEPTH: usize = 100_000;

    pub fn new() -> Self {
        Self {
            terms: TermStore::new(),
            symbols: SymbolTable::new(),
            #[cfg(test)]
            sem_eq_sub_depth: Self::DEFAULT_SEM_EQ_SUB_DEPTH,
            rules: Vec::new(),
            rules_by_functor: HashMap::new(),
            bodied_rule_counts: HashMap::new(),
            rules_by_label: HashMap::new(),
            derived_labels: HashSet::new(),
            loaded_rule_frontier: None,
            by_domain: HashMap::new(),
            sort_entities: HashMap::new(),
            entity_parent: HashMap::new(),
            sort_info: HashMap::new(),
            discrim: SubstTree::new(),
            fact_dedup: HashMap::new(),
            value_fact_dedup: HashMap::new(),
            builtins: HashMap::new(),
            spec_op_primitives: HashMap::new(),
            entity_fields: HashMap::new(),
            constructor_symbols: HashSet::new(),
            head_name_sites: Vec::new(),
            refused_replacements: HashSet::new(),
            effect_guard_sites: Vec::new(),
            refused_bracket_sites: HashSet::new(),
            sort_goal_declarations: Vec::new(),
            absence_records: HashMap::new(),
            absence_marker_syms: HashMap::new(),
            next_var: 0,
            sort_base_subst: HashMap::new(),
            sort_sort: None,
            entity_of_sort: None,
            guards: Vec::new(),
            guards_by_sort: HashMap::new(),
            term_spans: HashMap::new(),
            functor_spans: HashMap::new(),
            op_records: HashMap::new(),
            op_decl_sites: HashMap::new(),
            op_bodies_refused: HashSet::new(),
            predicate_declarations: HashMap::new(),
            decl_sites: Vec::new(),
            scan_type_decls: Vec::new(),
            last_load: load::LastLoad::default(),
            sealed: std::sync::Arc::new(load::SealedDeclarations::default()),
            scope_text_files: HashMap::new(),
            op_capture_params: HashMap::new(),
            rule_head_captures: HashMap::new(),
            named_requirement_slots: HashMap::new(),
            requirement_sorts: HashMap::new(),
            type_param_canonical_var: HashMap::new(),
            type_param_canonical_vids: HashMap::new(),
            minted_params: HashMap::new(),
            rigid_carriers: HashMap::new(),
            unwritten_slot_names: HashMap::new(),
            pattern_slot_name: None,
            type_value_unwritten: None,
            hk_row_members: HashSet::new(),
            run_time_pattern_slot: None,
            domain_params: HashMap::new(),
            sort_domains: HashMap::new(),
            fill_relations: HashMap::new(),
            domain_jobs: Vec::new(),
            sort_domain_declined: HashMap::new(),
            domain_value_face_declined: HashMap::new(),
            provider_dict_chain_cache: RefCell::new(HashMap::new()),
            provider_dispatch_chain_cache: RefCell::new(HashMap::new()),
            provision_layout_key_cache: RefCell::new(HashMap::new()),
            provision_member_cache: RefCell::new(HashMap::new()),
            sort_alias_index: None,
            alias_targets: HashMap::new(),
            alias_types: HashMap::new(),
            sort_param_defaults: HashMap::new(),
            op_type_param_defaults: HashMap::new(),
            alias_heads: HashMap::new(),
            aliases_applying: HashSet::new(),
            opaque_sorts: HashSet::new(),
            sort_class_cache: RefCell::new((0, HashMap::new())),
            scan_alias_decls: HashMap::new(),
            provides_index: std::cell::RefCell::new(crate::kb::typing::ProvidesIndex::default()),
            sort_info_index: None,
            requires_index: None,
            op_info_index: None,
            const_types: HashMap::new(),
            const_bodies: HashMap::new(),
            const_sources: HashMap::new(),
            const_slot_values: HashMap::new(),
            has_dot_applies: false,
            simp_gate_cache: None,
            simp_guard_depth: 0,
            spec_as_providers_depth: 0,
            gamma_proof_depth: 0,
            type_var_provider_requirements: HashMap::new(),
            eq_connective_sym: None,
            or_connective_sym: None,
            and_connective_sym: None,
            reify_operation_sym: None,
            error_sort_sym: None,
            type_pattern_sym: None,
            sort_goal_info_sym: None,
            runtime_account_syms: [None; RuntimeAccount::ALL.len()],
            induction_axioms: HashSet::new(),
            unify_connective_sym: None,
            neq_sym: None,
            kernel_not_sym: None,
            tuple_literal_sym: None,
            unrouted_read_sym: std::cell::Cell::new(None),
            trusted_read_sym: std::cell::Cell::new(None),
            ranking_rigids: HashMap::new(),
            rigid_projection_formations: Vec::new(),
            existential_return_ops: std::collections::HashSet::new(),
            conditional_eq_conditions: std::collections::HashMap::new(),
            derived_members: std::collections::HashSet::new(),
            derived_type_value_carriers: std::collections::HashSet::new(),
            entity_field_types: HashMap::new(),
            parameterized_type_sites: Vec::new(),
            written_provides_clauses: Vec::new(),
            bare_spec_narrowings: Vec::new(),
            rule_sort_uses: Vec::new(),
            resolved_requires_facts: HashSet::new(),
            judged_row_binding_clauses: HashSet::new(),
            unbacked_derived_provisions: HashSet::new(),
            derived_provision_origin: std::collections::HashMap::new(),
            equality_signatures: std::collections::HashMap::new(),
            refused_load_clauses: Vec::new(),
            clauses_with_a_refused_guard: std::collections::HashSet::new(),
            inferred_column_bounds: std::collections::HashSet::new(),
            sources: SourceRegistry::new(),
            extents: extent::ExtentRegistry::new(),
            host_fns: host_fns::HostFnRegistry::new(),
            unsuppliable_requirements: Vec::new(),
            citation_refusals: Vec::new(),
            pending_citation_routes: Vec::new(),
            rules_elaborated: true,
            bodies_in_run: None,
            dispatch_rewrites: HashMap::new(),
            requires_chain_cache: RefCell::new(HashMap::new()),
            requires_tree_cache: RefCell::new(HashMap::new()),
            synth_req_names_cache: RefCell::new(HashMap::new()),
            op_requires_chain_cache: RefCell::new(HashMap::new()),
            synth_op_req_names_cache: RefCell::new(HashMap::new()),
            op_dict_chain_cache: RefCell::new(HashMap::new()),
            op_frame_names_cache: RefCell::new(HashMap::new()),
            member_slots_at_spec_op_cache: RefCell::new(HashMap::new()),
            sort_param_pairs_cache: RefCell::new(HashMap::new()),
            spec_carrier_param_cache: RefCell::new(HashMap::new()),
            spec_self_representing_cache: RefCell::new(HashMap::new()),
            abstract_carrier_cache: RefCell::new(HashMap::new()),
            witness_admissibility_in_flight: RefCell::new(std::collections::HashSet::new()),
            resolve_cache: RefCell::new(HashMap::new()),
            empty_scope_resolve_cache: RefCell::new(HashMap::new()),
            rule_goal_columns_memo: RefCell::new(HashMap::new()),
            rule_goal_cycle_memo: RefCell::new(HashMap::new()),
            rule_goal_columns_in_flight: RefCell::new(std::collections::HashSet::new()),
            sort_ops: SortOpsTable::default(),
            host_mapped_ops: std::collections::HashSet::new(),
            interpreter_mapped_ops: std::collections::HashSet::new(),
            host_op_mappings: Vec::new(),
            host_op_registrations: std::cell::OnceCell::new(),
            host_const_mappings: Vec::new(),
            default_providers: None,
            provides_clause_seen: HashMap::new(),
            provides_clause_counts: HashMap::new(),
        }
    }

    /// Drop the memoized `requires_chain` results. Called when a new
    /// `SortRequiresInfo` fact is asserted after the cache filled, so
    /// stale chains can't be served. WI-226 / WI-230. Clears both the
    /// flat chain cache and the tree cache.
    ///
    /// WI-1110 — AND WHEN A `SortProvidesInfo` FACT IS ASSERTED. A chain is no longer
    /// built from `requires` alone: a SPEC's `provides` is a CONVERSION and contributes a
    /// self-supplied entry (`typing::self_supplied_entries`), so the provision relation is
    /// a second input to every cached chain. `load.rs` calls this around
    /// `derive_forwarded_provisions` and after `eq_derive::run`, the two load passes that
    /// assert provisions; a third producer owes it the same call.
    ///
    /// WI-1112 — AND IT DROPS [`Self::requires_index`], which is why this takes `&mut
    /// self` where it used to take `&self`. That index answers the same question from the
    /// same relation as the caches beside it, so giving it a SECOND invalidation point to
    /// remember would be a second chance to forget: every producer that already owes this
    /// call now owes nothing new, and any that forgot it was already serving a stale
    /// chain. The index is dropped rather than rebuilt because this is called mid-mutation
    /// (between two provision-asserting passes) — a `None` index makes the consumer scan
    /// the live relation, which is slow and correct; `typing::build_requires_index` puts
    /// it back once the relation is frozen again.
    pub fn invalidate_requires_chain_cache(&mut self) {
        self.requires_index = None;
        self.requires_chain_cache.borrow_mut().clear();
        self.requires_tree_cache.borrow_mut().clear();
        self.synth_req_names_cache.borrow_mut().clear();
        self.provider_dict_chain_cache.borrow_mut().clear();
        self.provider_dispatch_chain_cache.borrow_mut().clear();
        self.provision_layout_key_cache.borrow_mut().clear();
        self.provision_member_cache.borrow_mut().clear();
        self.abstract_carrier_cache.borrow_mut().clear();
        // WI-822 LEG 1: the op-keyed half of the same layout — its names are the
        // sort half's continuation, so it goes stale for exactly the same reasons.
        self.op_requires_chain_cache.borrow_mut().clear();
        self.synth_op_req_names_cache.borrow_mut().clear();
        self.op_dict_chain_cache.borrow_mut().clear();
        self.op_frame_names_cache.borrow_mut().clear();
        self.member_slots_at_spec_op_cache.borrow_mut().clear();
    }

    /// Drop the memoized spec-op SLD dispatch results. Called when a
    /// new `SortProvidesInfo` fact is asserted after the cache filled.
    /// WI-226. And the memoized empty-scope resolutions, for the same reason.
    #[allow(dead_code)]
    pub fn invalidate_resolve_cache(&self) {
        self.resolve_cache.borrow_mut().clear();
        self.invalidate_empty_scope_resolve_cache();
    }

    /// WI-20260926-QPC89 — drop the memoized empty-scope resolutions
    /// ([`Self::empty_scope_resolve_cache`]).
    pub(crate) fn invalidate_empty_scope_resolve_cache(&self) {
        let mut cache = self.empty_scope_resolve_cache.borrow_mut();
        if !cache.is_empty() {
            cache.clear();
        }
    }

    /// WI-20260926-QPC89 — how many empty-scope resolutions are memoized. Test inspector.
    pub fn empty_scope_resolve_cache_len(&self) -> usize {
        self.empty_scope_resolve_cache.borrow().len()
    }

    /// WI-20261013-WF14Z — drop what [`Self::rule_goal_columns_memo`] and
    /// [`Self::rule_goal_cycle_memo`] read off the clauses.
    pub(crate) fn invalidate_rule_goal_columns(&self) {
        let mut columns = self.rule_goal_columns_memo.borrow_mut();
        if !columns.is_empty() {
            columns.clear();
        }
        let mut cycles = self.rule_goal_cycle_memo.borrow_mut();
        if !cycles.is_empty() {
            cycles.clear();
        }
    }

    /// WI-226: number of entries in the resolve cache. Diagnostic /
    /// test inspector — counts how many `(goal, scope)` pairs have
    /// been memoized.
    pub fn resolve_cache_len(&self) -> usize {
        self.resolve_cache.borrow().len()
    }

    /// WI-226 / WI-230: does the `requires_chain` (tree) cache hold an
    /// entry for `sort_sym`? Diagnostic / test inspector —
    /// distinguishes pre-first-call (empty) from post-first-call
    /// (memoized) state. After WI-230 this points at the tree cache,
    /// which is the canonical source of `requires_chain` results.
    pub fn requires_chain_cache_contains(&self, sort_sym: Symbol) -> bool {
        self.requires_tree_cache.borrow().contains_key(&sort_sym)
    }

    /// Record that the call at `site` was rewritten to `rewritten_apply`
    /// (an apply / apply_within term with `fn` and, for the requirement-carrying
    /// forms, a `requirements` channel), and remember `spec_op_sym` as the symbol
    /// the call was spelled with. WI-218: typing-time spec→impl rewrite for static
    /// dispatch. Exposed publicly so tests and out-of-tree elaboration passes can
    /// stage their own term-level rewrites alongside the typer's.
    ///
    /// WI-873 made the key the SITE. Callers used to pass a synthesized "original
    /// apply" term that named only the functor, so one entry per spec op survived
    /// for the whole image; see the [`Self::dispatch_rewrites`] field comment for
    /// the measurement.
    pub fn record_dispatch_rewrite(
        &mut self,
        site: CallSite,
        rewritten_apply: TermId,
        spec_op_sym: Symbol,
    ) {
        self.dispatch_rewrites.insert(
            site,
            DispatchRewrite {
                rewritten: rewritten_apply,
                spec_op: spec_op_sym,
            },
        );
    }

    /// The rewrite recorded for one call site, if any. Also the recorders'
    /// idempotence check, so re-running `req_insertion::run` over a KB that already
    /// holds its rewrites is a no-op — and the reader an out-of-tree pass staging its
    /// own rewrites through [`Self::record_dispatch_rewrite`] needs to ask the same.
    pub fn dispatch_rewrite_at(&self, site: CallSite) -> Option<DispatchRewrite> {
        self.dispatch_rewrites.get(&site).copied()
    }

    /// Iterate every recorded rewrite with its call SITE. The reader for anything
    /// that must attribute a rewrite to the operation it came from — a KB-global
    /// `(term, spec)` pair cannot, since one spec op is called from many bodies.
    pub fn dispatch_rewrites_iter(&self) -> impl Iterator<Item = (CallSite, DispatchRewrite)> + '_ {
        self.dispatch_rewrites.iter().map(|(k, v)| (*k, *v))
    }

    /// Iterate (rewritten_term, original_spec_op) pairs. Useful for
    /// reflection, debug tooling, and tests.
    ///
    /// ONE ITEM PER CALL SITE, so the same `TermId` can appear more than once —
    /// two sites in one sort that defer the same spec op build the same rewritten
    /// term. A reader that wants to attribute a rewrite to its operation wants
    /// [`Self::dispatch_rewrites_iter`]; this one answers only "what was rewritten,
    /// and from what".
    pub fn dispatch_origin_iter(&self) -> impl Iterator<Item = (TermId, Symbol)> + '_ {
        self.dispatch_rewrites
            .values()
            .map(|r| (r.rewritten, r.spec_op))
    }

    /// Register a synthesizing pass by qualified name. Returns a PassId
    /// that can be passed to `the legacy alloc_synthesized helper`'s `by:`
    /// field. Idempotent — re-registering returns the same PassId.
    /// Passes call this at startup (or first use) to obtain their identifier.
    pub fn register_pass(&mut self, qualified_name: &str) -> crate::kb::occurrence::PassId {
        crate::kb::occurrence::PassId::from_symbol(self.symbols.intern(qualified_name))
    }

    /// Has this SortRequiresInfo fact already been finalized
    /// (operations auto-bound) by resolve_requires_bindings?
    pub fn is_requires_resolved(&self, rid: RuleId) -> bool {
        self.resolved_requires_facts.contains(&rid)
    }

    /// Mark a (post-reassert) SortRequiresInfo RuleId as finalized.
    pub fn mark_requires_resolved(&mut self, rid: RuleId) {
        self.resolved_requires_facts.insert(rid);
    }

    /// WI-20260831-V25N3 — claim `rid` for the written-row-label walk, returning `true`
    /// the FIRST time it is seen and `false` afterwards. See
    /// [`Self::judged_row_binding_clauses`] for why the question is per-row.
    ///
    /// IT MEANS "THE WALK SAW THIS CLAUSE", not "the walk had an opinion about it"
    /// (/code-review). Both callers claim at the top of their loop, BEFORE unwrapping the
    /// spec view or asking whether the spec has a row parameter at all — deliberately, so
    /// that a clause with nothing to judge is not re-walked on every later load. The one
    /// case where that reading bites is a KB in which `anthill.prelude.Effect` resolves
    /// but declares NO type parameter: `check_written_row_bindings` then computes
    /// `registered` as `None`, its registered-kind half goes inert, and every clause in
    /// the KB is marked seen while only the `Modify`-target half actually decided. That
    /// is a bootstrap anomaly `check_effect_registration` refuses LOUDLY in the same
    /// load, so the batch fails and there is no later batch to be silently short-changed
    /// — and it is not reachable from a test, which loads the real prelude, so this is
    /// recorded rather than guarded. A guard nothing can drive would be the worse trade.
    ///
    /// IT IS THE ONLY ADDER, and both of its callers are one walk: the judging run and
    /// the `ClaimOnly` run a check-less load makes at its return
    /// ([`crate::kb::typing::RowBindingRun`], WI-20260901-47VWX). That is deliberate —
    /// a second enumerator of "the clauses this check judges" is a census that drifts,
    /// and the first two attempts at the check-less load's claim were exactly that.
    pub(crate) fn claim_row_binding_clause(&mut self, rid: RuleId) -> bool {
        self.judged_row_binding_clauses.insert(rid)
    }

    /// WI-20260901-EA6KS — capture what the LOAD CHECKS have recorded so far, so an
    /// entry point that runs none of them can put it back.
    ///
    /// ONE REGISTRY since WI-20260901-47VWX, not two: see [`LoadCheckMarks`] for what it
    /// is, why leaving it changed is a live fail-open, and why the clause half is a claim
    /// rather than a restore and so cannot live here.
    pub(crate) fn load_check_marks(&self) -> LoadCheckMarks {
        LoadCheckMarks {
            parameterized_type_sites: self.parameterized_type_sites.len(),
            written_provides_clauses: self.written_provides_clauses.len(),
            bare_spec_narrowings: self.bare_spec_narrowings.len(),
            rule_sort_uses: self.rule_sort_uses.len(),
        }
    }

    /// WI-20260901-EA6KS — restore what [`Self::load_check_marks`] captured.
    pub(crate) fn restore_load_check_marks(&mut self, marks: LoadCheckMarks) {
        let LoadCheckMarks {
            parameterized_type_sites,
            written_provides_clauses,
            bare_spec_narrowings,
            rule_sort_uses,
        } = marks;
        // TRUNCATE, not `clear`: the caller may have been handed a KB that already had
        // pending sites, and this restores what it found rather than what it wants.
        //
        // THE PUSH-ONLY WINDOW IS AN ORDERING, NOT A CALLER (/code-review). This used to
        // say the registry cannot shrink because `take_parameterized_type_sites` runs in
        // `load_phase_inner`, "which is exactly the entry point that does NOT capture
        // these marks" — true when the capturer was the separate `load::load`, and FALSE
        // since WI-20260901-Q68AK made `load_phase_inner` itself the capturer. What holds
        // it now is that the `run_typer: false` return sits ABOVE the drain: hoist the
        // drain (or add a second one) above that return and the truncate silently becomes
        // a no-op, leaking this batch's sites into the next load — the cross-batch
        // refusal WI-20260831-V25N3 and WI-20260901-EA6KS were both filed for. The
        // `debug_assert` is the only thing that would say so, and only in debug.
        debug_assert!(
            self.parameterized_type_sites.len() >= parameterized_type_sites,
            "the site registry shrank between capture and restore"
        );
        self.parameterized_type_sites
            .truncate(parameterized_type_sites);
        debug_assert!(
            self.written_provides_clauses.len() >= written_provides_clauses,
            "the written-`provides` registry shrank between capture and restore"
        );
        self.written_provides_clauses
            .truncate(written_provides_clauses);
        debug_assert!(
            self.bare_spec_narrowings.len() >= bare_spec_narrowings,
            "the bare-spec narrowing registry shrank between capture and restore"
        );
        self.bare_spec_narrowings.truncate(bare_spec_narrowings);
        debug_assert!(
            self.rule_sort_uses.len() >= rule_sort_uses,
            "the rule-head bound registry shrank between capture and restore"
        );
        self.rule_sort_uses.truncate(rule_sort_uses);
    }

    /// WI-20260901-EA6KS — the loader's declaration walk has just (re-)presented the
    /// metadata fact `rid`, so drop every "already judged once" mark keyed on it.
    ///
    /// A ground-fact assert DEDUPS: re-loading the file that wrote a clause returns the
    /// RuleId that file's first load minted ([`live_dedup_hit`]), so without this a
    /// re-presented file's load-blocking refusal is lost — measured, and pinned by
    /// `a_later_load_re_reports_a_re_presented_clause_and_not_an_unrelated_one`.
    ///
    /// PRESENTATION, NOT ASSERTION, is the event: called from
    /// [`Self::assert_metadata_fact`], [`Self::assert_metadata_fact_value`] and
    /// [`Self::assert_metadata_fact_carrier`] — whose 21 call sites are ALL in the
    /// loader's item walk — and not from `assert_fact`, which `eq_derive::run` reaches
    /// on every load with rows no file presented. `resolve_requires_bindings` calls it
    /// too, because it retracts and re-asserts THIS batch's `SortRequiresInfo` fact onto
    /// a dedup hit against the previous batch's live one, and so owns where that
    /// presentation ends up (exactly as it owns [`Self::mark_requires_resolved`]).
    ///
    /// ONE SET TODAY. It is spelled as "drop the judged-once marks" rather than as
    /// "un-claim the row-binding walk" because a second per-fact load check keyed the
    /// same way would owe the same drop, and would otherwise quietly not get it.
    pub(crate) fn note_metadata_fact_presented(&mut self, rid: RuleId) {
        self.judged_row_binding_clauses.remove(&rid);
    }

    /// WI-1103 — was this `SortProvidesInfo` row DERIVED by [`eq_derive::run`], i.e.
    /// is it exempt from the provider-coverage op-backing walk? See
    /// [`Self::unbacked_derived_provisions`] for why the exemption is a property of
    /// the row and not of the pass ordering.
    pub(crate) fn is_unbacked_derived_provision(&self, rid: RuleId) -> bool {
        self.unbacked_derived_provisions.contains(&rid)
    }

    /// WI-1103 — record a row [`eq_derive::run`] derived. Called at the assertion,
    /// so the mark and the fact cannot come apart.
    /// WI-1109 — record that `rid` was derived from the carrier's provision of `origin`.
    pub(crate) fn mark_derived_provision(&mut self, rid: RuleId, origin: Symbol) {
        self.derived_provision_origin.insert(rid, origin);
    }

    /// The spec whose forwarding produced `rid`, when it was derived.
    pub(crate) fn derived_provision_origin_of(&self, rid: RuleId) -> Option<Symbol> {
        self.derived_provision_origin.get(&rid).copied()
    }

    pub(crate) fn mark_unbacked_derived_provision(&mut self, rid: RuleId) {
        self.unbacked_derived_provisions.insert(rid);
    }

    /// WI-20261006-SZKV7 — see [`Self::equality_signatures`].
    pub(crate) fn recorded_equality_signatures(
        &self,
    ) -> &std::collections::HashMap<Symbol, eq_derive::EqualitySignature> {
        &self.equality_signatures
    }

    /// Replace the record — called by `eq_derive::record_equality_signatures` alone, at
    /// the end of a load.
    pub(crate) fn set_equality_signatures(
        &mut self,
        signatures: std::collections::HashMap<Symbol, eq_derive::EqualitySignature>,
    ) {
        self.equality_signatures = signatures;
    }

    /// Record the rule slots a refused load filled ([`Self::refused_load_clauses`]).
    pub(crate) fn note_refused_load(&mut self, clauses: std::ops::Range<usize>) {
        if !clauses.is_empty() {
            self.refused_load_clauses.push(clauses);
        }
    }

    /// Record that the loader refused and dropped a guard of `rid`
    /// ([`Self::clauses_with_a_refused_guard`]).
    pub(crate) fn note_refused_guard(&mut self, rid: RuleId) {
        self.clauses_with_a_refused_guard.insert(rid.index());
    }

    /// Record that column `column` of `rid` has a bound its typing inferred
    /// ([`Self::inferred_column_bounds`]).
    pub(crate) fn note_inferred_column_bound(&mut self, rid: RuleId, column: u32) {
        self.inferred_column_bounds.insert((rid.index(), column));
    }

    /// Whether column `column` of `rid`'s bound was inferred ([`Self::inferred_column_bounds`]).
    pub(crate) fn has_inferred_column_bound(&self, rid: RuleId, column: u32) -> bool {
        self.inferred_column_bounds.contains(&(rid.index(), column))
    }

    /// Whether the loader refused a guard of `rid` ([`Self::clauses_with_a_refused_guard`]).
    pub(crate) fn has_a_refused_guard(&self, rid: RuleId) -> bool {
        self.clauses_with_a_refused_guard.contains(&rid.index())
    }

    /// Whether `rid` is a clause a refused load asserted ([`Self::refused_load_clauses`]).
    pub(crate) fn is_clause_of_a_refused_load(&self, rid: RuleId) -> bool {
        self.refused_load_clauses
            .iter()
            .any(|r| r.contains(&rid.index()))
    }

    // ── Source & occurrence access ─────────────────────────────

    pub fn register_source(&mut self, name: String) -> crate::span::SourceId {
        self.sources.register(name)
    }

    pub fn source_name(&self, id: crate::span::SourceId) -> &str {
        self.sources.name(id)
    }

    /// WI-242 — get the value-typed body node for an operation, if the
    /// loader produced one. None for body-less ops (spec declarations).
    pub fn op_body_node(&self, op_sym: Symbol) -> Option<&Rc<NodeOccurrence>> {
        self.op_records.get(&op_sym).and_then(|r| r.body.as_ref())
    }

    /// WI-727 (proposal 056) — the name of `op_sym`'s VARIADIC CAPTURE parameter
    /// (`...args: R`), if it declares one. `None` for the vast majority of ops. Read
    /// by the typer's argument matching to route leftover named arguments into the
    /// capture record. Recorded by the loader ([`Self::record_op_capture_param`]).
    pub fn op_capture_param(&self, op_sym: Symbol) -> Option<Symbol> {
        self.op_capture_params.get(&op_sym).copied()
    }

    /// WI-727 — record `op_sym`'s variadic capture parameter name. Called by the
    /// loader when an operation declares a `...`-marked parameter.
    pub fn record_op_capture_param(&mut self, op_sym: Symbol, param: Symbol) {
        self.op_capture_params.insert(op_sym, param);
    }

    /// WI-1129 (proposal 056 §2.3) — the index among `rid`'s equation-LHS positional
    /// arguments of its VARIADIC CAPTURE variable, if its head was written with a
    /// `...?args` rest pattern. `None` for every ordinary rule. See
    /// [`Self::rule_head_captures`].
    pub fn rule_head_capture(&self, rid: RuleId) -> Option<usize> {
        self.rule_head_captures.get(&rid).copied()
    }

    /// WI-1129 — record `rid`'s rule-head capture position. Called by the loader from
    /// the verdict the CONVERTER reached (`ir::Rule::head_captures`); conformance —
    /// at most one, trailing, on a `@[simp]` equation head — is decided there, once.
    pub fn record_rule_head_capture(&mut self, rid: RuleId, arg_index: usize) {
        self.rule_head_captures.insert(rid, arg_index);
    }

    /// WI-840 (058 §4.7) — record that `owner`'s requirement slot at position `slot`
    /// is NAMED `binder` and demands the spec based at `spec_base`. Called by the
    /// loader for both spellings of the named form: a sort's `requires O: Ord[T]` and
    /// an operation's `requires plus: Monoid[T]`. Appended in source order, so
    /// `named_requirement_slots(owner)` reads back the declaration order. `of_base` is
    /// a sort slot's place among the sort's requirements on that spec
    /// ([`NamedRequirementSlot::of_base`]).
    ///
    /// WI-20261013-50ZMN — A NAME IS PART OF THE CHAIN, so the caches over it are
    /// dropped here as they are where a requirement fact is asserted: a second line
    /// that names a requirement already stated asserts no new fact and makes a second
    /// entry (`typing::collect_sort_requires`).
    pub fn record_named_requirement_slot(
        &mut self,
        owner: Symbol,
        binder: Symbol,
        slot: usize,
        spec_base: Option<Symbol>,
        of_base: Option<usize>,
    ) {
        self.named_requirement_slots
            .entry(Decl::of(owner))
            .or_default()
            .push(NamedRequirementSlot {
                binder,
                slot,
                spec_base,
                of_base,
            });
        self.invalidate_requires_chain_cache();
    }

    /// WI-20261013-0K8WD — put each SORT's named requirement slots at the positions
    /// their requirements have in the sort's chain, once the requirement facts are
    /// final.
    ///
    /// A slot is recorded where its `requires` line is loaded, by the line's place among
    /// the sort's requirements. The chain is read off the `SortRequiresInfo` facts, and
    /// `resolve_requires_bindings` retracts and asserts again every one it completes: a
    /// requirement with bindings moves behind one without. `requires O: Ord[T = E]`
    /// written before a parameterless `requires Marker` is second in the chain and was
    /// recorded first. Every reader of `slot` reads it as the chain's position — the
    /// forward of a slot, a witness's own slot bound in a bracket value, the selection a
    /// call makes for it — and each found the wrong entry there, or none.
    ///
    /// WI-20261013-50ZMN — THE POSITION IS THE ENTRY THAT CARRIES THE NAME. The chain
    /// reads each name onto the requirement its line states (`typing::
    /// collect_sort_requires`, by `of_base`, which the move leaves alone), and two
    /// names of one fact are two entries; so a slot's position is where the chain has
    /// its binder, and no two slots share one. A slot whose name the chain does not
    /// have keeps the position it was recorded at, and its readers' own check of the
    /// entry they find refuses it.
    pub(crate) fn settle_named_requirement_slots(&mut self) {
        let owners: Vec<Decl> = self
            .named_requirement_slots
            .iter()
            .filter(|(_, slots)| slots.iter().any(|slot| slot.of_base.is_some()))
            .map(|(owner, _)| *owner)
            .collect();
        for owner in owners {
            let chain = crate::kb::typing::direct_requires(self, owner.sym());
            let Some(slots) = self.named_requirement_slots.get_mut(&owner) else {
                continue;
            };
            for slot in slots.iter_mut().filter(|slot| slot.of_base.is_some()) {
                if let Some(j) = chain.iter().position(|e| e.binder == Some(slot.binder)) {
                    slot.slot = j;
                }
            }
        }
    }

    /// WI-20261013-50ZMN — record that the sort `owner` names a requirement `binder`
    /// on `sort` ([`Self::requirement_sorts`]). The first record of a name stands: a
    /// later load's scan of the same file writes the same line again.
    pub(crate) fn note_requirement_sort(&mut self, owner: Symbol, binder: Symbol, sort: Symbol) {
        let names = self.requirement_sorts.entry(Decl::of(owner)).or_default();
        if !names.iter().any(|(name, _)| *name == binder) {
            names.push((binder, sort));
        }
    }

    /// The sort the requirement `owner` names `binder` requires, as its line wrote it
    /// ([`Self::requirement_sorts`]).
    pub(crate) fn requirement_sort_named(&self, owner: Symbol, binder: &str) -> Option<Symbol> {
        self.requirement_sorts
            .get(&Decl::of(owner))?
            .iter()
            .find(|(name, _)| self.local_name_of(*name) == binder)
            .map(|(_, sort)| *sort)
    }

    /// WI-840 — `owner`'s NAMED requirement slots in declaration order; empty for the
    /// overwhelmingly common all-anonymous owner.
    pub fn named_requirement_slots(&self, owner: Symbol) -> &[NamedRequirementSlot] {
        self.named_requirement_slots
            .get(&Decl::of(owner))
            .map_or(&[], Vec::as_slice)
    }

    /// WI-954 — publish the canonical logical variable the loader minted for the type
    /// parameter `param_sym`. Takes the [`VarId`], and allocates the `Term` itself, so
    /// the stored value cannot be anything but a `Var::Global` term: the invariant
    /// every reader depends on is enforced by the signature rather than re-tested at
    /// each read (it used to be a `debug_assert` in the typer's alias decoding,
    /// downstream of the loader by a whole phase).
    ///
    /// FIRST WRITE WINS, and that is not tidiness — it is what a RE-LOAD means. A
    /// second load phase over the same file mints fresh variables and re-emits, and
    /// both channels this replaces already keep the first: the alias side never
    /// re-asserts (`load`'s `sort_alias_exists` dedup), and the operation side keeps
    /// the FIRST `OperationInfo` fact per op (`build_op_signatures`' `seen` set —
    /// WI-1049's subject). Overwriting here would make this map the one reader that
    /// answers with the second load's variable while every term already in the KB
    /// still carries the first. MEASURED: with last-wins, four `*_across_loads`
    /// suites disagreed with the ladder on `anthill.kernel.unify.T`.
    pub(crate) fn record_type_param_var(&mut self, param_sym: Symbol, vid: VarId) {
        if self.type_param_canonical_var.contains_key(&param_sym) {
            return;
        }
        let tid = self.alloc(Term::Var(Var::Global(vid)));
        self.type_param_canonical_var.insert(param_sym, tid);
        // The `VarId`-keyed twin, written HERE and nowhere else — see the field's doc.
        // First write wins here too, for the same re-load reason as the map above.
        self.type_param_canonical_vids.entry(vid).or_insert(param_sym);
    }

    /// WI-954 — the canonical `Var::Global` TERM `param_sym` denotes, or `None` when
    /// `param_sym` is not a declared type parameter. See
    /// [`Self::type_param_canonical_var`] for why this is the only channel.
    pub(crate) fn canonical_type_param_var(&self, param_sym: Symbol) -> Option<TermId> {
        self.type_param_canonical_var.get(&param_sym).copied()
    }

    /// WI-20260911-5G28A — is `vid` the canonical variable of some SORT's type parameter
    /// (`sort F = ?`), as opposed to a variable a rule wrote in its own head bound?
    ///
    /// THE TWO LOOK IDENTICAL IN A BOUND and must not be treated alike. `?t` in
    /// `rule r(?x: List[T = ?t])` is a rule-scoped variable: it belongs to this clause,
    /// ties this clause's columns, and opens fresh per firing like every other clause
    /// variable. `F` in `rule keep[T](?x: T, ?y) <=> ?y :- F[T]`, written inside
    /// `sort Lib { sort F = ? }`, is a PROJECTION OFF THE RECEIVER'S INSTANCE (spec §8.1's
    /// "one principle, two engines") — it is decided by whoever instantiates `Lib`, not by
    /// this firing.
    ///
    /// SO AN EQUATION EXCLUDES IT FROM ITS FRAME. An equation is matched against a redex
    /// whose receiver instance is the one to read it off, and a fresh variable per firing
    /// would DECOUPLE the bound from that receiver, so a bound that names the enclosing
    /// sort's parameter would accept anything. Caught by
    /// `wi_pw9a0_rule_tvar_in_bound_test::a_guard_whose_functor_is_a_type_parameter_lowers_
    /// as_that_parameter`, whose bound went from `Var::Global` to a frame `Var::DeBruijn`
    /// the first time this ticket admitted bound variables blindly.
    ///
    /// A RELATIONAL clause ADMITS it (060-implementation §7.3 S3(d),
    /// `load::bound_var_joins_frame`): it is activated, not matched against a receiver, and
    /// its instance reaches it only through what its citation passes — so it opens per
    /// activation and a value pins it. A citation still sees the parameter itself:
    /// `typing::relation_clause_columns` keeps this variable canonical when it opens the
    /// clause's bounds, which is what S1's bracket reads.
    pub(crate) fn is_canonical_type_param_var(&self, vid: VarId) -> bool {
        self.type_param_canonical_vids.contains_key(&vid)
    }

    /// WI-20260923-WN9P8 — the type parameter `vid` is the canonical variable of, or
    /// `None` when it is no parameter's. The reverse of [`Self::canonical_type_param_var`],
    /// written by the same one writer, so the two cannot disagree.
    pub fn type_param_of_canonical_var(&self, vid: VarId) -> Option<Symbol> {
        self.type_param_canonical_vids.get(&vid).copied()
    }

    /// A fresh symbol that reads as `spelled`, recorded as standing for `what`. THE ONE
    /// WRITER of [`Self::minted_params`], so such a name cannot be made without what it
    /// stands for.
    fn mint_param_name(&mut self, spelled: &str, what: MintedParam) -> Symbol {
        let name = self.symbols.intern_unique(spelled);
        self.minted_params.insert(name, what);
        name
    }

    /// WI-20261006-XQGEW — the name of the type parameter the member sugar mints for
    /// `head.member`, reading as `member`.
    pub(crate) fn mint_member_param_name(&mut self, head: Symbol, member: &str) -> Symbol {
        self.mint_param_name(member, MintedParam::Member { head, at: None })
    }

    /// WI-20261020-DNX0E — the name of the member `member` a body's `requires` clause leaves
    /// unwritten (GVGSQ), printed off `head`; `at` is the canonical variable of the type
    /// parameter the scope declares that the instance is at, where it is at one
    /// ([`MintedParam::Member`]).
    pub(crate) fn mint_instance_member_name(
        &mut self,
        head: Symbol,
        member: &str,
        at: Option<VarId>,
    ) -> Symbol {
        self.mint_param_name(member, MintedParam::Member { head, at })
    }

    /// WI-20260911-VNQTR — the name of a type parameter an operation's signature writes
    /// inline as `?written`, reading as `written`.
    pub(crate) fn mint_inline_param_name(&mut self, written: &str) -> Symbol {
        self.mint_param_name(written, MintedParam::Inline)
    }

    /// WI-20260911-VNQTR — the name of the unknown a body check opens for a slot its
    /// signature leaves unwritten inside a parameter's type, where the slot is the sort's
    /// parameter `slot`: reading as its short name (`V`), one per slot
    /// ([`Self::unwritten_slot_names`]).
    pub(crate) fn unwritten_slot_name(&mut self, slot: Symbol) -> Symbol {
        if let Some(name) = self.unwritten_slot_names.get(&slot) {
            return *name;
        }
        let short = crate::kb::typing::short_name_of(self.local_name_of(slot)).to_owned();
        let name = self.mint_param_name(&short, MintedParam::UnwrittenSlot { slot });
        self.unwritten_slot_names.insert(slot, name);
        name
    }

    /// Proposal 071 §1.6 — a fresh open slot of a type pattern, as a type: a rigid under the
    /// name [`MintedParam::PatternSlot`] says it is.
    pub(crate) fn pattern_slot(&mut self) -> TermId {
        let name = self.pattern_slot_name();
        let fresh = self.fresh_var(name);
        self.alloc(Term::Var(Var::Rigid(fresh)))
    }

    /// The name every type pattern's open slot is opened under ([`MintedParam::PatternSlot`]),
    /// minted at the first ask. It is also the `impl` of the evidence the typer builds for
    /// `TypeValue` at such a slot beneath a `TypePattern` (`typing::synth`): a dictionary
    /// whose type is the open slot.
    pub(crate) fn pattern_slot_name(&mut self) -> Symbol {
        match self.pattern_slot_name {
            Some(name) => name,
            None => {
                let name = self.mint_param_name("?", MintedParam::PatternSlot);
                self.pattern_slot_name = Some(name);
                name
            }
        }
    }

    /// The open slot the run asks about — the type of a raise of the unknown type, and what a
    /// pattern's open slot names at run time: one for the KB, minted at the first ask. The run
    /// compares no two open slots, so one term serves every interpreter and every raise, where
    /// a term per ask grew the store at every interpreter built.
    pub(crate) fn run_time_pattern_slot(&mut self) -> TermId {
        if let Some(slot) = self.run_time_pattern_slot {
            return slot;
        }
        let slot = self.pattern_slot();
        self.run_time_pattern_slot = Some(slot);
        slot
    }

    /// Proposal 074 stage 8 (H5) — the `impl` of the dictionary `TypeValue` is answered by at a
    /// parameter a type leaves unwritten (`Option`'s `T`, or one inference left free): its
    /// `type_value()` leaves the parameter unwritten, so `Option`'s dictionary names `Option`.
    /// A name of its own, minted at the first ask; no sort is declared for it.
    pub(crate) fn type_value_unwritten(&mut self) -> Symbol {
        match self.type_value_unwritten {
            Some(name) => name,
            None => {
                let name = self.symbols.intern_unique("Unwritten");
                self.type_value_unwritten = Some(name);
                name
            }
        }
    }

    /// Proposal 074 stage 8 (G1) — `member`, a parameter of a higher-kinded parameter, is
    /// written as a row somewhere (`M[E = {}]`): a row by use.
    pub(crate) fn record_hk_row_member(&mut self, member: Symbol) {
        self.hk_row_members.insert(member);
    }

    /// Was `member` written as a row ([`Self::record_hk_row_member`])?
    pub(crate) fn hk_row_member_written(&self, member: Symbol) -> bool {
        self.hk_row_members.contains(&member)
    }

    /// Is `impl_sort` the `impl` of an unwritten parameter's `TypeValue` evidence
    /// ([`Self::type_value_unwritten`])?
    pub(crate) fn is_type_value_unwritten(&self, impl_sort: Symbol) -> bool {
        self.type_value_unwritten == Some(impl_sort)
    }

    /// Is `vid` a type pattern's open slot ([`Self::pattern_slot`])?
    pub(crate) fn is_pattern_slot(&self, vid: VarId) -> bool {
        self.minted_param(vid.name()) == Some(MintedParam::PatternSlot)
    }

    /// What `name` stands for, where it was minted for a type parameter alone; `None` for
    /// every other symbol — a parameter a bracket or a sort declares, an inference
    /// variable's name.
    pub fn minted_param(&self, name: Symbol) -> Option<MintedParam> {
        self.minted_params.get(&name).copied()
    }

    /// Proposal 074 stage 8 — `rigid` is a body's skolem of the higher-kinded parameter
    /// `param` ([`Self::rigid_carrier`]).
    pub(crate) fn record_rigid_carrier(&mut self, rigid: VarId, param: Symbol) {
        self.rigid_carriers.insert(rigid, param);
    }

    /// The higher-kinded parameter the skolem `rigid` stands for, where it stands for one.
    pub(crate) fn rigid_carrier(&self, rigid: VarId) -> Option<Symbol> {
        self.rigid_carriers.get(&rigid).copied()
    }

    /// WI-20261006-XQGEW — the head `name` was written with, where `name` is the name of
    /// a member's parameter ([`MintedParam::Member`]).
    pub(crate) fn member_param_head(&self, name: Symbol) -> Option<Symbol> {
        match self.minted_param(name) {
            Some(MintedParam::Member { head, .. }) => Some(head),
            _ => None,
        }
    }

    /// WI-743, WI-20260925-SHED7 — does this sort HAVE A DOMAIN: a `SortDomain` whose
    /// `fill` relation the loader derived, found written, or supplied for a primitive?
    /// [`Self::sort_domains`] is the one table that says so.
    pub fn has_sort_domain(&self, sort: Symbol) -> bool {
        self.sort_domains
            .contains_key(&Decl::of(self.canonical_sort_sym(sort)))
    }

    /// WI-20260925-SHED7 — `sort`'s `SortDomain` entry, or `None` when it has no domain.
    pub(crate) fn sort_domain(&self, sort: Symbol) -> Option<&fill_derive::SortDomainEntry> {
        self.sort_domains.get(&Decl::of(self.canonical_sort_sym(sort)))
    }

    /// WI-20260925-SHED7 — record `sort`'s `SortDomain`, and its `fill` relation's way back
    /// to the sort. The ONE writer of both maps, so they cannot disagree.
    pub(crate) fn record_sort_domain(&mut self, sort: Symbol, entry: fill_derive::SortDomainEntry) {
        let canon = self.canonical_sort_sym(sort);
        self.fill_relations.insert(entry.fill, canon);
        self.sort_domains.insert(Decl::of(canon), entry);
    }

    /// WI-20261115-YR3N7 — `sort`'s `SortDomain` entry, to complete while its `fill` is
    /// derived (`fill_derive::run` counts the clauses that read the dictionary as it emits
    /// them).
    pub(crate) fn sort_domain_mut(&mut self, sort: Symbol) -> Option<&mut fill_derive::SortDomainEntry> {
        let canon = self.canonical_sort_sym(sort);
        self.sort_domains.get_mut(&Decl::of(canon))
    }

    /// WI-20261115-YR3N7 — record `face`, the derived value face `<Sort>.domain` over `sort`'s
    /// `fill`, as one of `sort`'s own domain relations ([`Self::fill_relation_sort`]).
    pub(crate) fn record_domain_value_face(&mut self, face: Symbol, sort: Symbol) {
        let canon = self.canonical_sort_sym(sort);
        self.fill_relations.insert(face, canon);
    }

    /// WI-20260925-SHED7 — the sort whose `fill` relation — or derived value face, which
    /// calls it (WI-20261115-YR3N7) — `rel` is, or `None` for any other relation.
    pub(crate) fn fill_relation_sort(&self, rel: Symbol) -> Option<Symbol> {
        self.fill_relations.get(&rel).copied()
    }

    /// WI-20261115-YR3N7 — is `rel` a sort's DERIVED `fill`, one clause per constructor
    /// (`kb::fill_derive`)? Not its value face, nor a written or primitive domain's relation.
    pub(crate) fn is_derived_fill_relation(&self, rel: Symbol) -> bool {
        self.fill_relation_sort(rel)
            .and_then(|s| self.sort_domain(s))
            .is_some_and(|e| e.kind == fill_derive::SortDomainKind::Derived && e.fill == rel)
    }

    /// WI-743 — `sort`'s declared type parameters, recorded when its domain is derived
    /// (see [`Self::domain_params`]). `None` when the sort has none recorded. Cloned,
    /// because the caller is mid-derivation and needs `&mut self` to build terms with them.
    pub(crate) fn domain_params_of(&self, sort: Symbol) -> Option<Vec<fill_derive::DomainParam>> {
        self.domain_params
            .get(&Decl::of(self.canonical_sort_sym(sort)))
            .cloned()
    }

    /// WI-743 — record `sort`'s parameter list for the derivation of its domain. Keyed by
    /// [`Self::canonical_sort_sym`] on BOTH sides, so a sort reached under a second
    /// spelling of its name is the same row.
    pub(crate) fn record_domain_params(
        &mut self,
        sort: Symbol,
        params: Vec<fill_derive::DomainParam>,
    ) {
        let canon = self.canonical_sort_sym(sort);
        self.domain_params.insert(Decl::of(canon), params);
    }

    /// WI-743 — undo [`Self::record_domain_params`] for a sort whose derivation turned
    /// out to be impossible. Pass 1 records before pass 2 builds, because the repair
    /// pass 2 makes needs every sort's parameters — so a sort that only pass 2 can
    /// decline has to be taken back out, and a bound naming it is no longer expanded.
    pub(crate) fn forget_domain_params(&mut self, sort: Symbol) {
        let canon = self.canonical_sort_sym(sort);
        self.domain_params.remove(&Decl::of(canon));
    }

    /// WI-20260911-WT8WG — record that `sort` has a domain but no `<Sort>.domain` value
    /// face, and why. See [`Self::domain_value_face_declined`].
    pub(crate) fn record_domain_value_face_declined(&mut self, sort: Symbol, reason: String) {
        let canon = self.canonical_sort_sym(sort);
        self.domain_value_face_declined.insert(canon, reason);
    }

    /// WI-20260911-WT8WG — why `sort` got no `<Sort>.domain`, or `None` when it got one
    /// (or has no domain at all — [`Self::sort_domain_decline_reason`] answers for that).
    pub fn domain_value_face_decline_reason(&self, sort: Symbol) -> Option<&str> {
        let canon = self.canonical_sort_sym(sort);
        self.domain_value_face_declined
            .get(&canon)
            .map(String::as_str)
    }

    /// WI-743, WI-20260925-SHED7 — record that `sort` has NO domain, and why.
    pub(crate) fn record_sort_domain_declined(&mut self, sort: Symbol, reason: String) {
        let canon = self.canonical_sort_sym(sort);
        // ONE ROW PER SORT, newest reason. A `Vec` accumulated a duplicate row per load
        // batch and the reader found the FIRST, so a sort that declined for a different
        // reason on a later batch reported the older one (`/code-review`).
        self.sort_domain_declined.insert(canon, reason);
    }

    /// WI-743, WI-20260925-SHED7 — why a sort has no domain, or `None` when it has one
    /// (or was never a candidate). The reading face of [`Self::sort_domain_declined`].
    pub fn sort_domain_decline_reason(&self, sort: Symbol) -> Option<&str> {
        let canon = self.canonical_sort_sym(sort);
        self.sort_domain_declined.get(&canon).map(String::as_str)
    }

    /// WI-242 — record the value-typed body node for an operation.
    /// Called by the loader during operation conversion, and by the typer's
    /// `@[simp]`-rewrite write-back. WI-656: writes `record.body` in place, so the
    /// cached signature beside it is undisturbed.
    pub fn set_op_body_node(&mut self, op_sym: Symbol, node: Rc<NodeOccurrence>) {
        self.op_records.entry(op_sym).or_default().body = Some(node);
    }

    /// Proposal 069 §1.1 — record an operation's parameter defaults
    /// ([`op_info::OperationRecord::param_defaults`]). Called by the loader once per
    /// declaration that writes one.
    pub(crate) fn set_op_param_defaults(
        &mut self,
        op_sym: Symbol,
        defaults: Vec<(Symbol, Rc<NodeOccurrence>)>,
    ) {
        self.op_records.entry(op_sym).or_default().param_defaults = defaults;
    }

    /// Proposal 069 §1.1 — the defaults `op_sym` declares for its parameters, in
    /// declaration order; empty when it declares none.
    pub fn op_param_defaults(&self, op_sym: Symbol) -> &[(Symbol, Rc<NodeOccurrence>)] {
        self.op_records
            .get(&op_sym)
            .map_or(&[], |r| r.param_defaults.as_slice())
    }

    /// WI-20261122-517Y5 — record `op_sym`'s contract as its declaration wrote it
    /// ([`op_info::OperationRecord::contract`]). Called by the loader once per declaration it
    /// converts. FIRST-WRITE-WINS, as the signature readers are: a symbol that carries a second
    /// `OperationInfo` fact (a file presented again to a live KB, WI-1049) is answered from
    /// the first by [`op_info::lookup_operation_info`], and the clauses recorded here must be
    /// that fact's own, which [`op_info::OperationContract`] promises a reader.
    pub(crate) fn record_operation_contract(
        &mut self,
        op_sym: Symbol,
        contract: op_info::OperationContract,
    ) {
        self.op_records
            .entry(op_sym)
            .or_default()
            .contract
            .get_or_insert(contract);
    }

    /// WI-20261122-517Y5 — `op_sym`'s contract as its declaration wrote it: each `requires`
    /// and `ensures` clause with its site, the stored clause and its goals, and the `requires`
    /// clauses the loader added ([`op_info::OperationContract`]). `None` when no declaration
    /// of `op_sym` was converted: a symbol that names no operation. A derived member's text
    /// is converted as a declaration, so it answers its (empty) record.
    pub fn operation_contract(&self, op_sym: Symbol) -> Option<&op_info::OperationContract> {
        self.op_records.get(&op_sym)?.contract.as_ref()
    }

    /// WI-20261122-517Y5 — the text `site` covers, exactly as it is written in its source.
    /// `None` when the span is EMPTY — which is how a node with no location is marked
    /// (`empty_span`, `0..0`), so an empty answer would read as text written as nothing — when
    /// the source was registered by name only (no text), or when the span does not lie within
    /// its text on character boundaries. Its location as `path:line:col` is
    /// [`Self::render_site`].
    pub fn source_text(&self, site: crate::span::SourceSpan) -> Option<&str> {
        if site.span.start >= site.span.end {
            return None;
        }
        self.sources
            .text(site.source)?
            .get(site.span.start as usize..site.span.end as usize)
    }

    /// WI-656 — the unified per-operation record (cached signature, body node, defaults,
    /// typed contract conjuncts, contract as written), if this operation has one. Backs `op_info::lookup_operation_info`'s O(1)
    /// fast path.
    pub(crate) fn op_record(&self, op_sym: Symbol) -> Option<&op_info::OperationRecord> {
        self.op_records.get(&op_sym)
    }

    /// Record the typed occurrence of a conjunct of `op_sym`'s contract, keyed by the conjunct
    /// as loaded (`OperationRecord::typed_contract`). A conjunct typed again replaces it.
    pub(crate) fn record_typed_contract_conjunct(&mut self, op_sym: Symbol, loaded: TermId, typed: Rc<NodeOccurrence>) {
        let record = self.op_records.entry(op_sym).or_default();
        match record.typed_contract.iter_mut().find(|(t, _)| *t == loaded) {
            Some(slot) => slot.1 = typed,
            None => record.typed_contract.push((loaded, typed)),
        }
    }

    /// The typed occurrence of the contract conjunct `loaded` of `op_sym`, where the typer
    /// typed a comparison in it.
    pub(crate) fn typed_contract_conjunct(&self, op_sym: Symbol, loaded: TermId) -> Option<Rc<NodeOccurrence>> {
        self.op_records
            .get(&op_sym)?
            .typed_contract
            .iter()
            .find(|(t, _)| *t == loaded)
            .map(|(_, typed)| Rc::clone(typed))
    }

    /// WI-1049 — record WHERE one written `operation <name>` landed on `op_sym`.
    /// Appends, because a second declaration of one name in one scope reaches the
    /// SAME symbol (`SymbolTable::define` merges, WI-926) and the refusal must name
    /// both lines. Called once per `Item::Operation` the loader converts.
    pub(crate) fn record_op_decl_site(&mut self, op_sym: Symbol, site: crate::span::SourceSpan) {
        self.op_decl_sites.entry(op_sym).or_default().push(site);
    }

    /// WI-20260821-6WVJB — record a 061 predicate declaration: the arity its head states
    /// and where it is written. See [`Self::predicate_declarations`].
    pub(crate) fn record_predicate_declaration(&mut self, sym: Symbol, decl: PredicateDeclaration) {
        let rows = self.predicate_declarations.entry(sym).or_default();
        if !rows.contains(&decl) {
            rows.push(decl);
        }
    }

    /// WI-20260821-6WVJB — the declarations of `sym` ([`Self::predicate_declarations`]).
    pub(crate) fn predicate_declarations_of(&self, sym: Symbol) -> &[PredicateDeclaration] {
        self.predicate_declarations.get(&sym).map_or(&[], Vec::as_slice)
    }

    /// WI-20260821-6WVJB — the arity every clause of `functor` has, which a row written at
    /// run time must have too: its declaration's, else its first live clause's. `None` for
    /// a name the rule does not reach (an entity, a kernel meta-sort) and for one with
    /// neither a declaration nor a clause, whose first row then sets it.
    pub(crate) fn established_arity(&self, functor: Symbol) -> Option<usize> {
        use crate::intern::SymbolKind;
        if !(self.has_kind(functor, SymbolKind::Goal)
            || self.has_kind(functor, SymbolKind::Operation))
        {
            return None;
        }
        if let Some(decl) = self.predicate_declarations_of(functor).first() {
            return Some(decl.arity);
        }
        self.rules_by_functor_iter(functor)
            .find_map(|rid| head_functor_and_arity(self, self.rule_head_value(rid)))
            .map(|(_, n)| n)
    }

    /// WI-20260822-59CDQ — every operation THIS load phase declared, with the FIRST
    /// site it was written at. The population of the contract-clause name check
    /// ([`load::check_contract_clause_goals`]), and the span it reports at.
    ///
    /// PER PHASE is what makes it both located and un-duplicated: the log is cleared
    /// at the start of each phase (see [`Self::record_op_decl_site`]), so every
    /// operation is checked exactly once — in the phase that wrote it, where its span
    /// is in hand — rather than re-reported unlocated on every later phase. It is the
    /// same phase scoping [`load::check_rule_body_goals`] states for rule bodies, and
    /// carries the same promise: a name only a LATER phase declares is refused here.
    pub(crate) fn op_decl_sites_iter(
        &self,
    ) -> impl Iterator<Item = (Symbol, crate::span::SourceSpan)> + '_ {
        self.op_decl_sites
            .iter()
            .filter_map(|(s, sites)| sites.first().map(|site| (*s, *site)))
    }

    /// WI-20261010-9BKZ4 — how many operations, sorts and sources the seal holds
    /// ([`load::SealedDeclarations::census`]); `(0, 0, 0)` when nothing is sealed.
    pub fn sealed_census(&self) -> (usize, usize, usize) {
        self.sealed.census()
    }

    /// WI-1049 — operations THIS load phase wrote more than one declaration for,
    /// with their sites in load order. The duplicate refusal's whole input.
    /// WI-20261009-4ZRTG — how many sources are registered. A load registers one for
    /// each file it is handed, in order, so this read BEFORE a load is the id of that
    /// load's first file ([`load::seal_declarations_of`]).
    pub fn source_count(&self) -> usize {
        self.sources.len()
    }

    pub(crate) fn repeated_op_decl_sites(
        &self,
    ) -> impl Iterator<Item = (Symbol, &[crate::span::SourceSpan])> + '_ {
        self.op_decl_sites
            .iter()
            .filter(|(_, sites)| sites.len() > 1)
            .map(|(s, sites)| (*s, sites.as_slice()))
    }

    /// Proposal 039 / WI-084 — the declared type of a term-level constant, if
    /// `const_sym` names one. `None` for any non-const symbol.
    pub fn const_type(&self, const_sym: Symbol) -> Option<&crate::eval::value::Value> {
        self.const_types.get(&const_sym)
    }

    /// Proposal 039 / WI-084 — record a constant's declared type (loader).
    pub fn set_const_type(&mut self, const_sym: Symbol, ty: crate::eval::value::Value) {
        self.const_types.insert(const_sym, ty);
    }

    /// Proposal 039 / WI-084 — the defining-expression body of a term-level
    /// constant, if one was stored. `None` for a bodyless (host-supplied) const.
    pub fn const_body_node(&self, const_sym: Symbol) -> Option<&Rc<NodeOccurrence>> {
        self.const_bodies.get(&const_sym)
    }

    /// Proposal 039 / WI-084 — record a constant's body node (loader).
    pub fn set_const_body_node(&mut self, const_sym: Symbol, node: Rc<NodeOccurrence>) {
        self.const_bodies.insert(const_sym, node);
    }

    /// WI-251 — span for a stored term, if the loader recorded one.
    pub fn term_span(&self, t: TermId) -> Option<crate::span::SourceSpan> {
        self.term_spans.get(&t).copied()
    }

    /// WI-251 — first span recorded for `functor` during load, if any.
    pub fn functor_span(&self, functor: Symbol) -> Option<crate::span::SourceSpan> {
        self.functor_spans.get(&functor).copied()
    }

    /// WI-458 — this rule/fact head's OWN source span, if the loader recorded
    /// one. Unlike [`Self::term_span`] it is keyed by `RuleId`, so a head whose
    /// `TermId` is hash-cons-shared with another rule's head still resolves to
    /// THIS rule's source location. The head-error paths in typing.rs read this.
    /// `site` as a message names it: `path:line:col`, or a source with no path by its
    /// display name (WI-20261121-MVQP8 — a message that names a clause by its label says
    /// where the clause is written).
    pub fn render_site(&self, site: crate::span::SourceSpan) -> String {
        load::render_decl_site(self, site)
    }

    pub fn rule_head_span(&self, id: RuleId) -> Option<crate::span::SourceSpan> {
        self.rules[id.index()].head_span
    }

    /// WI-458 — record a fact/rule head's own source span. First-write-wins: an
    /// `assert_fact` dedup hit hands back an EXISTING RuleId, and the surviving
    /// entry keeps its original (first-loaded) span — the one `RuleEntry` the
    /// duplicates collapsed onto.
    pub fn set_rule_head_span(&mut self, id: RuleId, span: crate::span::SourceSpan) {
        self.rules[id.index()].head_span.get_or_insert(span);
    }

    /// WI-20261121-G8E02 — record where the item that wrote the clause `id` is written, for
    /// a clause whose head is not that text: a `constraint`'s reflection row
    /// (`RuleEntry::item_span` says why it is not the head span). First-write-wins, as
    /// [`Self::set_rule_head_span`].
    pub(crate) fn set_rule_item_span(&mut self, id: RuleId, span: crate::span::SourceSpan) {
        self.rules[id.index()].item_span.get_or_insert(span);
    }

    /// Where the clause `id` is written, for a message that names it (WI-20261121-MVQP8):
    /// its head's span, or the span of the item that wrote it for a clause whose head is not
    /// source text (a `constraint`'s row). `None` for a clause the loader derived.
    pub fn rule_written_site(&self, id: RuleId) -> Option<crate::span::SourceSpan> {
        let entry = &self.rules[id.index()];
        entry.head_span.or(entry.item_span)
    }

    /// WI-5XBBQ — record that this clause was WRITTEN IN THE SOURCE. See
    /// [`ClauseOrigin`] for why the loader has to say so and what reads it.
    ///
    /// Called by `load_fact` / `load_rule` / the constraint path right after the
    /// assert, on the same footing as [`Self::set_rule_head_span`] above. Not idempotent
    /// in the other direction on purpose: a DERIVED clause a source item deduped onto
    /// becomes `Source`, which is both true (the source did assert it) and the
    /// fail-loud direction.
    ///
    /// DEDUP MEANS THE `RuleId` NEED NOT BE NEW, and a layer reader has to know it.
    /// `assert_fact` hands back an EXISTING slot when `(term, clause_kind, domain)` all
    /// match, so a scoped load whose `fact` restates one the BASE already holds marks a
    /// row BELOW the layer's clause mark, and [`Self::layer_source_clauses`] does not
    /// report it. That is not a hole in the answer, because it is not a hole in the KB:
    /// the dedup happened precisely because the clause was already there, so the layer
    /// added nothing for a containment rule to refuse. (Found by review; stated here
    /// rather than worked around, because the alternative — a per-layer clause identity
    /// distinct from `RuleId` — would buy a refusal for a program that changed nothing.)
    pub fn mark_source_clause(&mut self, id: RuleId) {
        self.rules[id.index()].origin = ClauseOrigin::Source;
    }

    /// WI-5XBBQ — who wrote this clause. See [`ClauseOrigin`].
    pub fn clause_origin(&self, id: RuleId) -> ClauseOrigin {
        self.rules[id.index()].origin
    }

    /// WI-5XBBQ — every clause stored at or after `mark` that the SOURCE TEXT wrote,
    /// as `(head functor, head value, is bodied)`.
    ///
    /// `mark` is a layer's pre-load `rules.len()`, so this is exactly what one scoped
    /// load's own files asserted. The [`ClauseOrigin::Derived`] rows in the same range —
    /// every reflect metadata fact the loader banks for a declaration in those files —
    /// are filtered out, and that filter is the whole point: they are structurally
    /// indistinguishable from ones a program typed out.
    ///
    /// RETRACTED SLOTS ARE SKIPPED. Beyond ordinary `retract`, that range can hold the
    /// TOMBSTONES an inner layer's discard left behind
    /// ([`Self::tombstone_layer_rules`]), which are not this layer's clauses.
    pub fn layer_source_clauses(
        &self,
        mark: usize,
    ) -> Vec<(Option<Symbol>, crate::eval::value::Value, bool)> {
        self.rules
            .iter()
            .skip(mark)
            .filter(|e| !e.retracted && e.origin == ClauseOrigin::Source)
            .map(|e| {
                let functor = term_view::TermView::head(&e.head, self).functor_sym();
                (functor, e.head.clone(), !e.body_nodes.is_empty())
            })
            .collect()
    }

    /// WI-5XBBQ — every symbol the LAST DEFINING SCAN wrote a declaration for, in
    /// declaration order, deduped.
    ///
    /// "Last scan" is the whole caveat, and it is why the only caller reads this at the
    /// one instant it means what it says: [`Self::decl_sites`] is cleared at the top of
    /// every `scan_definitions_with_sources`, so a second load overwrites it. `kb_loaded`
    /// copies the answer into the layer's `LayerDelta` the moment its own load returns,
    /// and every later reader asks the delta instead.
    ///
    /// A RULE HEAD IS NOT A DECLARATION (§8.6 / WI-896): a predicate a `rule` brought
    /// into existence has no entry here. It is still a symbol the load MINTED, so the
    /// mint mark sees it — the two halves of "what did this load introduce" answer
    /// different questions and neither subsumes the other.
    pub fn declared_symbols_of_last_scan(&self) -> Vec<Symbol> {
        let mut seen = std::collections::HashSet::new();
        self.decl_sites
            .iter()
            .map(|d| d.sym)
            .filter(|s| seen.insert(*s))
            .collect()
    }

    /// WI-251 — iterate every operation's `(symbol, body NodeOccurrence)`.
    /// Passes (e.g. `req_insertion::run`) that need to scan all bodies
    /// consume this; the iteration order is unspecified.
    pub fn op_bodies_iter(&self) -> impl Iterator<Item = (Symbol, &Rc<NodeOccurrence>)> + '_ {
        // WI-656 — records with no body (body-less spec ops) are skipped, so this
        // yields exactly the former `op_bodies` entries.
        self.op_records
            .iter()
            .filter_map(|(s, r)| r.body.as_ref().map(|b| (*s, b)))
    }

    /// Every operation the typer has text of its own to check in — a body, or a default
    /// a parameter declares (proposal 069 §1.1) — with the first such text: the body,
    /// else the first default.
    pub(crate) fn op_checked_texts_iter(
        &self,
    ) -> impl Iterator<Item = (Symbol, &Rc<NodeOccurrence>)> + '_ {
        self.op_records.iter().filter_map(|(s, r)| {
            r.body
                .as_ref()
                .or_else(|| r.param_defaults.first().map(|(_, d)| d))
                .map(|b| (*s, b))
        })
    }

    /// Proposal 039 / WI-084 — iterate every anthill-bodied constant's
    /// `(symbol, body NodeOccurrence)`. The load-time purity gate consumes this
    /// to reject an effectful const body. Bodyless (host-supplied) consts have
    /// no entry. Iteration order is unspecified.
    pub fn const_bodies_iter(&self) -> impl Iterator<Item = (Symbol, &Rc<NodeOccurrence>)> + '_ {
        self.const_bodies.iter().map(|(s, n)| (*s, n))
    }

    /// Proposal 039 / WI-084 — iterate every constant's `(symbol, declared type
    /// Value)`. Unlike [`Self::const_bodies_iter`], this covers EVERY const
    /// (every const has a declared type), bodied or bodyless. Codegen (WI-533)
    /// consumes this to discover the consts in a sort/namespace scope — consts
    /// emit no scope-member fact, so they are absent from the fact index and
    /// must be found by scanning. Iteration order is unspecified.
    pub fn const_types_iter(
        &self,
    ) -> impl Iterator<Item = (Symbol, &crate::eval::value::Value)> + '_ {
        self.const_types.iter().map(|(s, v)| (*s, v))
    }

    // ── Term allocation ─────────────────────────────────────────

    /// The `TermId` of an already-interned term, without interning or refcounting it
    /// (WI-849 review). For a caller that only needs to NAME a term it already holds
    /// alive through something else; [`Self::alloc`] would inflate the refcount on every
    /// such read.
    ///
    /// WI-20260902-CZJ2N: it REPRODUCES [`Self::alloc`]'s nullary canon, where its doc
    /// used to say "pass the storage form you expect to find". It could not have while
    /// the canon was WI-511's narrow one; now that every non-type nullary `Fn` is stored
    /// as `Ref`, a lookup spelling the un-canonical shape would report ABSENT for a term
    /// that is present — a silent miss, not a caller's mistake.
    pub fn find_term(&self, term: &Term) -> Option<TermId> {
        match self.nullary_canon(term) {
            Some(canon) => self.terms.find(&canon),
            None => self.terms.find(term),
        }
    }

    /// WI-20260902-CZJ2N — ONE STORAGE FORM FOR A NULLARY APPLICATION, wherever the
    /// name has no TYPE reading: `Term::Fn{f, [], []}` is stored as `Term::Ref(f)`, so
    /// `rule holds :- b(1)` and `rule holds() :- b(1)` are ONE term and one predicate,
    /// as §5.3/§8.6 already say in words.
    ///
    /// WHAT IT REPLACES. WI-511 gated the same rewrite on `is_constructor_symbol`, so
    /// the merge reached SORT-NESTED CONSTRUCTORS and nothing else. A nullary
    /// PREDICATE, a nullary OPERATION and an EQUATION FUNCTOR each kept two shapes that
    /// do not unify — measured on the delivered tree: `rule tgtA :- b(1)` answered
    /// `:- tgtA` and not `:- tgtA()`; `:- flag` failed silently while `not(flag)`
    /// SUCCEEDED (a wrong answer, not a missing one); `rule tau <=> 7 @[simp]` matched
    /// no redex. Each on a program that loads clean.
    ///
    /// WHY THE GATE IS NOT SIMPLY GONE, which is what WI-20260902-CZJ2N's own plan
    /// said to do — MEASURED, and the measurement is the reason this paragraph exists.
    /// Removing it outright makes the STDLIB FAIL TO LOAD: 792 symbols change spelling,
    /// and among them the SORTS carry a distinction the type layer depends on. §8.3 and
    /// WI-391/WI-387 make `Ref(S)` the DISPATCH WILDCARD and a nullary `Fn{S}` the
    /// CONCRETE spec identity (`sort_inst_to_value`'s bare-`Simple` arm builds each
    /// deliberately, by the symbol's role), and
    /// [`Self::register_self_sort`] records the same thing from the other side — its
    /// note reports 24 tests failing `expected Type, got WorkItem` when a free-standing
    /// entity's name term was re-spelled. Collapsing the two therefore turns a
    /// `provides`-clause provider into a wildcard, and `anthill.prelude.FiniteCollection`
    /// stops covering its own `requires`.
    ///
    /// AND THEN IT WAS GONE (WI-20260902-JB6RS). Once dispatch read the wildcard off the
    /// symbol's ROLE in either spelling (WI-20260829-7QVD5), removing the gate loaded the
    /// stdlib; what it was then measured holding up was the value/type split — a
    /// constructor's type and its instance one term — which the constructor's TYPE FACE
    /// carries now, as a symbol of its own. The two paragraphs below are the gate's
    /// history; the rule is [`Self::nullary_name_canons_to_ref`]'s.
    ///
    /// SO THE LINE WAS TYPE-HOOD, not constructor-hood. A name with a TYPE reading kept
    /// both spellings and the SLOT decides which it is (which is what §8.6 means by "the
    /// position decides", and what WI-391 recovers from the symbol's kind); a name with
    /// no type reading — a predicate, an operation, an equation functor, a namespace, a
    /// sort-nested constructor — has one term. That subsumes WI-511's gate: a
    /// sort-nested constructor does not carry `SymbolKind::Sort` (only an EPONYMOUS or
    /// free-standing entity does, WI-926), so every symbol WI-511 merged still merges.
    ///
    /// AND IT IS LESS ORDER-DEPENDENT than the gate it replaces, which matters because
    /// the old one's order-dependence is a documented hazard (see
    /// [`Self::register_entity_of`]: `Color` was measured registering under BOTH
    /// spellings in one run). `constructor_symbols` is populated DURING the load, so
    /// `is_constructor_symbol` answers differently before and after a registration;
    /// `SymbolKind::Sort` is stamped in `scan_definitions` pass 1, which completes for
    /// EVERY file before any term is converted.
    ///
    /// A BARE ENTITY IN A LOGICAL POSITION is NOT this function's business. `fact
    /// account` meaning the §8.3 all-fields-fresh pattern is decided at the
    /// logical-position entry points in `load.rs`, where a goal can be told from a data
    /// slot; here there is only a term.
    ///
    /// AN UNRESOLVED FUNCTOR STILL CANONICALIZES TO `Ref`, which is WI-511's behaviour
    /// inherited rather than a decision this ticket makes. Sending it to `Ident`
    /// instead — the promotion `convert_term_inner`'s `Term::Ident` arm makes ("promote
    /// to `Ref` if the symbol resolved") — was tried and BACKED OUT: `register_entity_of`
    /// stores its entity as `Fn{c}` and `is_entity_of` probes `Ref(c)`, and the unit
    /// fixtures reach both through `kb.intern` (an UNRESOLVED symbol), so the two
    /// spellings split again and `kb::tests::is_entity_of_is_carrier_neutral` failed
    /// "zero ⊳ Nat".
    ///
    /// The split it would have closed is not reachable from source: a nullary head
    /// naming nothing is REFUSED before it matters (`rule ..nosuch :- b(1)`,
    /// WI-1075/P85Z7), and `remap_functor` errors on an unresolvable functor. So the
    /// case is a hand-built KB's, and there the pre-existing spelling is the right
    /// answer.
    fn nullary_canon(&self, term: &Term) -> Option<Term> {
        let Term::Fn {
            functor,
            pos_args,
            named_args,
        } = term
        else {
            return None;
        };
        if !pos_args.is_empty() || !named_args.is_empty() {
            return None;
        }
        self.nullary_name_canons_to_ref(*functor)
            .then(|| Term::Ref(*functor))
    }

    /// [`Self::nullary_canon`]'s TEST, without a term to apply it to — "does a nullary
    /// application of `functor` spell the same thing as the bare name". It does, for every
    /// name but three reflect forms (WI-20260902-JB6RS).
    ///
    /// WI-20260904-J0RM4 — split out because the transient query carrier has to make the
    /// same decision and has no `Term` to hand this (`load::nullary_query_canon` builds
    /// an `Expr::Ref` where the interned path allocs a `Fn` and gets a `Ref` back). Two
    /// carriers deciding this by two tests is exactly how one spelling stops matching the
    /// other, which is what the canon exists to prevent.
    pub(crate) fn nullary_name_canons_to_ref(&self, functor: Symbol) -> bool {
        // EVERY NAME'S NULLARY APPLICATION IS ITS BARE NAME, one term (kernel-language.md
        // §6, WI-20260902-JB6RS): `()` picks no reading, the context does (§4.4). A
        // constructor's instance and its TYPE (`Foo[]`, the face) are two terms because
        // they are two symbols, not two spellings; and a sort with no constructor of its
        // name has one reading, which the wildcard is read off by ROLE
        // (WI-20260829-7QVD5). This gate used to exempt every `Sort`-kinded name, and
        // was measured holding up the value/type split, which the faces now carry.
        //
        // The one exception is the three free-standing REFLECT FORMS, the syntax
        // vocabulary a term encodes a collection literal in: `()` is the node
        // `TupleLiteral()`, which the typer reads as the empty tuple and does not read in
        // its bare name (measured: `u(v: (), …)` at a `Unit` field stopped being refused,
        // `ListLiteral()` printed as a bare name). By QUALIFIED name, so a user's own
        // `entity ListLiteral` is an ordinary entity.
        functor.is_type_face()
            || !(self.has_kind(functor, SymbolKind::Sort)
                && self.has_kind(functor, SymbolKind::Entity)
                && {
                    use crate::parse::desugar_target as dt;
                    let qn = self.qualified_name_of(functor);
                    [dt::TUPLE_LITERAL, dt::LIST_LITERAL, dt::SET_LITERAL]
                        .iter()
                        .any(|form| qn == dt::qualified(form))
                })
    }

    /// Allocate a term (hash-consed, refcounted). Applies [`Self::nullary_canon`].
    ///
    /// THE SINGLE FUNNEL, and WI-20260902-CZJ2N made it one: `resolve_qualified_name_term`
    /// used to call `terms.alloc` directly to DODGE the canon, and `execute.rs`'s
    /// synthesized rule head reached it by accident at arity 0. Both route here now — a
    /// canon a caller can step around is a second spelling waiting to happen, which is
    /// exactly what WI-1023 found in the `Map` key path.
    pub fn alloc(&mut self, term: Term) -> TermId {
        match self.nullary_canon(&term) {
            Some(canon) => self.terms.alloc(canon),
            None => self.terms.alloc(term),
        }
    }

    /// Intern a string, returning a Symbol.
    pub fn intern(&mut self, s: &str) -> Symbol {
        self.symbols.intern(s)
    }

    /// Mint a FRESH, distinct Unresolved symbol displaying as `name` (WI-550) —
    /// the alpha-rename of a local binder to a per-binding-site identity. See
    /// [`crate::intern::SymbolTable::intern_unique`].
    pub fn intern_unique(&mut self, name: &str) -> Symbol {
        self.symbols.intern_unique(name)
    }

    /// Define a Resolved symbol in the given scope. Wrapper exposing
    /// `SymbolTable::define` for downstream crates that need to
    /// register synthesized symbols (e.g. anthill-cli's
    /// `dispatch_structured` synthesizing transient step rules).
    /// Idempotent on re-definition: returns the existing symbol if
    /// `short_name` already lives in the scope.
    pub fn define_symbol(
        &mut self,
        short_name: &str,
        qualified_name: &str,
        kind: crate::intern::SymbolKind,
        scope: ScopeId,
    ) -> Symbol {
        self.symbols.define(short_name, qualified_name, kind, scope)
    }

    /// WI-20260904-50B2K part (c) — the next `VarId` index that will be handed out, as a
    /// WATERMARK: every variable minted after this call has `raw() >= ` this, and every
    /// variable that existed before it has `raw() < `.
    ///
    /// PROVENANCE BY ALLOCATION ORDER, which is what [`Self::fresh_var`]'s monotonic
    /// counter already provides and nothing read. The first cut of part (c)'s solution
    /// channel tried to tell a caller's inference variable from a callee's by ENUMERATING
    /// what to exclude, and each round of driving found another population — a declared
    /// type parameter's shared canonical variable, then a callee variable reachable
    /// through a reported VALUE, then dispatch's own value-level variables. A watermark
    /// answers all of them with one question, because none of those is minted during the
    /// walk that takes it.
    pub fn var_watermark(&self) -> u32 {
        self.next_var
    }

    /// Allocate a fresh logic variable id, carrying the display name.
    pub fn fresh_var(&mut self, name: Symbol) -> VarId {
        let id = self.next_var;
        self.next_var += 1;
        VarId::new(id, name)
    }

    /// `sym`'s name WITHIN THE SCOPE THAT DECLARES IT — the key it is filed under in
    /// that scope. `fill` for `Tank.fill`. Pairs with [`Self::qualified_name_of`],
    /// which answers the other half of the same question.
    ///
    /// LOCAL, not SHORT, and the difference is real: it is usually one segment but
    /// need not be. A WI-341 callback place is declared in the OPERATION's scope under
    /// its path relative to that operation, so `anthill.prelude.Monad.flatMap.f._1`
    /// answers `f._1` — the dot keeps it distinct from a sibling callback's `_1` in
    /// the one flat scope map. MEASURED over stdlib + anthill-stl: 53 of 2598 symbols
    /// answer with a dotted name, all of that shape.
    ///
    /// So this is NOT `typing::short_name_of`, which slices the last segment off a
    /// qualified name STRING, nor the language-level `anthill.reflect.short_name`,
    /// which `rsplit`s for the same reason. Those two answer `_1`; this answers
    /// `f._1`. Composing them (`short_name_of(kb.local_name_of(sym))`) is a real and
    /// common idiom — the two are not interchangeable.
    ///
    /// Named `resolve_sym` until WI-956. That read as a sibling of
    /// [`Self::resolve_symbol`] / [`Self::try_resolve_symbol`] — one truncation apart
    /// from it — while running in the OPPOSITE direction: those take a name and answer
    /// a `Symbol`, this takes a `Symbol` and answers a name.
    pub fn local_name_of(&self, sym: Symbol) -> &str {
        self.symbols.local_name(sym)
    }

    /// Get the qualified name for a resolved Symbol.
    /// Returns the short name if the symbol is unresolved.
    pub fn qualified_name_of(&self, sym: Symbol) -> &str {
        match self.symbols.get(sym) {
            SymbolDef::Resolved { qualified_name, .. } => qualified_name,
            SymbolDef::Unresolved { name } => name,
        }
    }

    /// WI-977 — WHAT WE CALL A SCOPE IN A DIAGNOSTIC. Its QUALIFIED name, spec §8.6.
    ///
    /// It lives HERE, next to [`Self::qualified_name_of`], and not in the loader that
    /// first needed it: the question gets ONE answer for every raise site rather than a
    /// helper per site. There were THREE, and they did not agree — `scope_qualified_name`
    /// answered qualified while `Loader::scope_display_name` and an open-coded copy in
    /// `forbid_internal_import` answered LOCAL, so ONE `expect_load_errors` list pinned
    /// both spellings eleven lines apart
    /// (`wi997_declaration_ledger_test::entity_and_sort_siblings_are_refused`:
    /// `in scope 'wi997.sib'` on the duplicate-declaration row, a bare `in scope 'peek'`
    /// on the unresolved-name rows below it).
    /// Qualified is the argument-carrying one — a short `C` does not say WHICH `C` among
    /// sibling scopes, and the reader chasing the diagnostic has only the name to go on.
    ///
    /// TOTAL, and that is [`ScopeId`]'s doing, not a fallback: the owner projection is
    /// total off the symbol, so there is no not-a-scope arm to degrade. It used to
    /// project off the scope's TERM and answered the string `"_unknown"` for every
    /// carrier that was not `Term::Fn` (WI-984 retired that arm at all three sites).
    ///
    /// TOTAL IS NOT THE SAME AS ALWAYS-QUALIFIED, and the difference is load-bearing
    /// rather than a gap: [`Self::qualified_name_of`] answers the SHORT name for a
    /// `SymbolDef::Unresolved` owner, and that arm is exactly how the synthetic global
    /// scope answers [`crate::intern::GLOBAL_SCOPE_NAME`] — `global_scope()` mints it
    /// through `symbols.intern`, which resolves nothing. That is the intended reading
    /// (§8.6: the top-level scope is not a declaration and HAS no qualified name), and
    /// `<global>` collides with no qualified name because it is no identifier (WI-987).
    /// Every other scope owner is `define`d and therefore resolved, so the short arm
    /// is not a silent degrade for them — but a caller minting a scope off a bare
    /// `intern` would get a local name where §8.6 promises a qualified one.
    ///
    /// Scaland holds the same rule at `KnowledgeBase.scopeDisplayName` (WI-962/976).
    pub fn scope_display_name(&self, scope: ScopeId) -> &str {
        self.qualified_name_of(scope.owner())
    }

    /// WI-995 — the file whose text the following resolutions belong to, so an import
    /// written in another file is not read on its behalf. The load entry points set it
    /// per file; the CLI sets it for the source its query text came from. Returns the
    /// previous value.
    pub fn set_asking_file(
        &self,
        file: Option<crate::span::SourceId>,
    ) -> Option<crate::span::SourceId> {
        self.symbols.set_asking_file(file)
    }

    /// WI-995 — start the import-locality audit before a load, so every name
    /// resolution is also answered under the proposed file-local rule and the
    /// disagreements are collected. See [`crate::intern::ImportAudit`]; measurement
    /// mode only (it roughly doubles resolution cost).
    pub fn begin_import_audit(&self) {
        self.symbols.begin_import_audit();
    }

    /// WI-995 — stop the audit and take its findings.
    pub fn take_import_audit(&self) -> Option<crate::intern::ImportAudit> {
        self.symbols.take_import_audit()
    }

    /// WI-995 — import alias entries written by more than one origin, rendered:
    /// `(scope qualified name, imported name, [(origin, target qualified name)])`.
    /// Of two files importing one name into one address the LAST silently wins.
    pub fn contested_import_entries(
        &self,
    ) -> Vec<(String, String, Vec<(crate::intern::ImportOrigin, String)>)> {
        self.symbols
            .contested_import_entries()
            .into_iter()
            .map(|(scope, name, writes)| {
                (
                    self.qualified_name_of(scope.owner()).to_string(),
                    name.to_string(),
                    writes
                        .iter()
                        .map(|(o, sym)| (*o, self.qualified_name_of(*sym).to_string()))
                        .collect(),
                )
            })
            .collect()
    }

    /// WI-995 — `(import alias entries, import parent edges)` the origin tables hold.
    /// The instrument's denominator; see `SymbolTable::import_record_counts`.
    pub fn import_record_counts(&self) -> (usize, usize) {
        self.symbols.import_record_counts()
    }

    /// The qualified names behind a [`ResolveResult::Ambiguous`], for a diagnostic that
    /// names what it could not choose between.
    pub fn candidate_names(&self, candidates: &[Symbol]) -> Vec<String> {
        candidates
            .iter()
            .map(|&sym| self.qualified_name_of(sym).to_string())
            .collect()
    }

    /// The keyword `sym`'s declaration was first written with — for DISPLAY (a
    /// diagnostic). `None` for unresolved symbols.
    ///
    /// NOT a test for what the name may be used as, and the [`KindLabel`] it returns
    /// cannot be compared with a kind (WI-974). One name can play several roles (§6.3:
    /// an eponymous constructor IS its sort, so `Project` is both a `Sort` and an
    /// `Entity`), and this reports only the first-written one. Ask [`Self::has_kind`]
    /// whenever the question is "can this name serve as an X".
    ///
    /// [`KindLabel`]: crate::intern::KindLabel
    pub fn kind_of(&self, sym: Symbol) -> Option<crate::intern::KindLabel> {
        self.symbols.get(sym).written_kind()
    }

    /// The kind the reflect `kind` operation reports for `sym` — its builtin twin in the
    /// resolver reads the same (WI-898). A TYPE FACE is a type, so it reports `Sort`
    /// whatever kinds its declaration carries (WI-20260902-JB6RS): `kind(red[])` is a sort,
    /// `kind(red)` the entity. The plain symbol of a sort that shares its name with an
    /// operation reports `Operation` whichever was written first, because the face takes
    /// every type reading of that name and the plain symbol is only ever the operation
    /// (WI-20261022-7EXEY; user, 2026-10-22). Any other symbol reports the keyword its
    /// declaration was first written with — the table does not see the face, so
    /// [`Self::kind_of`] answers for the declaration.
    pub fn reflect_kind(&self, sym: Symbol) -> Option<crate::intern::KindLabel> {
        if sym.is_type_face() {
            return Some(crate::intern::KindLabel::TYPE_FACE);
        }
        if self.declaration_has_type_face(sym) && !self.has_kind(sym, SymbolKind::Entity) {
            return Some(crate::intern::KindLabel::SORT_NAMED_OPERATION);
        }
        self.kind_of(sym)
    }

    /// Does `sym` play role `kind`? The membership question — insensitive to
    /// which keyword came first, and therefore to source order. Asked of a type face, it
    /// answers as [`Self::kinds`] does.
    pub fn has_kind(&self, sym: Symbol, kind: crate::intern::SymbolKind) -> bool {
        self.kinds(sym).contains(kind)
    }

    /// Every role `sym` plays — for a question about several at once
    /// (`kinds(s).intersects(..)`). Empty for an unresolved symbol.
    ///
    /// A TYPE FACE plays its declaration's roles but one: it is never the OPERATION of its
    /// name (WI-20261022-7EXEY). The table does not see the face, so without this the face
    /// of a sort that shares its name with an operation answered every operation question
    /// — a fact `Pair[T = Int64]` beside `Pair[T = Int64, U = String]` was refused as an
    /// operation written at two arities (MEASURED).
    pub fn kinds(&self, sym: Symbol) -> crate::intern::KindSet {
        let kinds = self.symbols.get(sym).kinds();
        if sym.is_type_face() {
            kinds.without(SymbolKind::Operation)
        } else {
            kinds
        }
    }

    /// The symbol that owns the lexical scope in which `sym` was declared
    /// (`Tank` for `Tank.fill`). `None` only for an UNRESOLVED symbol, which has
    /// no scope at all.
    ///
    /// WI-984 — the `None` used to have a second cause, and it was the common one.
    /// See [`ScopeId`] for the mechanism and the measurement.
    pub fn declaring_scope_symbol(&self, sym: Symbol) -> Option<Symbol> {
        self.symbols.declaring_scope(sym).map(|s| s.owner())
    }

    /// WI-984 — the TOP-LEVEL scope, [`crate::intern::GLOBAL_SCOPE_NAME`]. One
    /// spelling: the incantation was otherwise written 19 times across five files in
    /// two forms (a `make_name_term("_global")` round trip through the term store,
    /// and a bare `intern` + mint), under four different local names.
    ///
    /// WI-987 — and THE spelling, now that it is a name no declaration can take.
    /// While it was `_global` the six remaining `intern("_global")` stragglers (in
    /// `execute`, `flow_derive`, `extent` and `load` ×3) were merely duplicate; a
    /// sentinel is only unspellable if there is ONE of it, so they were folded in here
    /// and this is the sole site that names it. Each asks for `.owner()`, which is what
    /// a clause's `domain: Symbol` slot is — the shape `body_specialize` already used.
    ///
    /// WI-915 — a READ, not a mint: [`crate::intern::SymbolTable::new`] interns the
    /// sentinel once, so this takes `&self` and so does every caller that only asks
    /// (notably [`Self::resolve_name_in_global`]).
    pub fn global_scope(&self) -> ScopeId {
        self.symbols.global_scope()
    }

    /// The type parameters `sort_sym` DECLARES, as their own symbols, in source
    /// order — `sort T = ?` / `sort [F] { … }` inside a sort body, and an operation's
    /// bracket parameters when `sort_sym` is an operation. Empty for anything that
    /// declares none.
    ///
    /// A SORT THAT SHARES ITS NAME WITH AN OPERATION answers as the sort: the two are one
    /// symbol (§4.4), and each declares its parameters in a scope of its own
    /// ([`ScopeId`]). Code that reads the operation's own parameters there asks
    /// [`Self::operation_type_param_sym`].
    ///
    /// Source order, not alphabetical: positional bindings rely on it (`Map[String,
    /// Int]` maps index 0 → `K`, 1 → `V` by the order they were declared).
    ///
    /// WI-954 — THE SCOPE IS THE OWNER'S, ASKED DIRECTLY. This used to find the body
    /// scope by scanning every qualified name in the table for a direct child of
    /// `sort_sym` and taking that child's declaring scope — O(|symbols|) per call, and
    /// `typing` documented paying 51 µs of it four times per defaulted-spec-op probe.
    /// A scope is minted from its owner (WI-984), so the child was only ever a
    /// witness for `scope_id(sort_sym)`; the four `add_type_param` sites write to
    /// exactly that scope. That cost is gone, and with it the reason several callers
    /// order this leg last — see `typing::sort_is_parametric`, which also records the
    /// 24 symbols WI-1042 measured the two spellings disagreeing on and why the
    /// scope-based answer is the right one for each.
    ///
    /// CANONICALIZED FIRST, and that is not incidental tidiness — it is the half of the
    /// old scan that was doing real work. Keying on the qualified NAME bridged a sort's
    /// interned twins for free (WI-617: the same sort interns under several `Symbol`
    /// copies, and `remap_name`'s miss path hands back a bare one). MEASURED: without
    /// this, a top-level `sort List` in the testcase corpus answered `[]` for the twin
    /// the loader reached it by, where the name-keyed scan answered `["T"]`, and its
    /// positional bindings would have stopped mapping. `canonical_sym` is keyed on
    /// exactly the string the old scan used, so the bridge is the same one.
    pub fn type_param_syms_of(&self, sort_sym: Symbol) -> &[Symbol] {
        self.symbols.type_param_syms(self.type_param_scope(sort_sym))
    }

    /// The symbol `owner` declares for its type parameter named `short`, or `None` if
    /// it declares no such parameter. WI-954 — the replacement for rebuilding
    /// `<owner qn>.<short>` and re-resolving it globally, which had to decide where the
    /// owner's name ended (`<ns>.<Sort>.<op>.<T>` has two plausible owners) and could
    /// reach a declaration in another scope entirely. Canonicalized for
    /// [`Self::type_param_syms_of`]' reason — a twin copy of the owner names the same
    /// declarations — and the sort's for a sort of an operation's name, for its reason.
    pub fn type_param_sym_of(&self, owner: Symbol, short: &str) -> Option<Symbol> {
        self.symbols.type_param_sym(self.type_param_scope(owner), short)
    }

    /// The scope [`Self::type_param_syms_of`] reads `sym`'s parameters from: the sort's when
    /// `sym` declares a sort, the operation's when it declares an operation and no sort.
    fn type_param_scope(&self, sym: Symbol) -> ScopeId {
        let owner = self.canonical_sort_sym(sym);
        let def = self.symbols.get(owner);
        if def.has_kind(SymbolKind::Operation) && !def.has_kind(SymbolKind::Sort) {
            self.symbols.operation_scope(owner)
        } else {
            self.symbols.scope_id(owner)
        }
    }

    /// The symbol the operation `op`'s bracket declares for its type parameter named `short` —
    /// its own, also where a sort shares its name ([`Self::type_param_syms_of`]).
    pub fn operation_type_param_sym(&self, op: Symbol, short: &str) -> Option<Symbol> {
        let op = self.canonical_sym(op).plain();
        self.symbols.type_param_sym(self.symbols.operation_scope(op), short)
    }

    /// [`Self::type_param_syms_of`] as short NAMES — what the many callers that only
    /// name a parameter (arity checks, binding-label matching, diagnostics) want.
    pub fn type_params_of_sort(&self, sort_sym: Symbol) -> Vec<String> {
        self.type_param_syms_of(sort_sym)
            .iter()
            .map(|s| self.local_name_of(*s).to_owned())
            .collect()
    }

    /// WI-20260923-N3W68 (#9) — which DECLARED type parameter each POSITIONAL argument of one
    /// application binds: `slots[i]` is the index in `declared` the i-th positional binds, or
    /// `None` past the free parameters (an over-application). `bound_by_name` answers, by
    /// SHORT name, whether the application also binds a declared parameter by name.
    ///
    /// THE LANGUAGE'S RULE, AND ITS ONE OWNER: a positional binds the next declared
    /// parameter NOT ALREADY BOUND BY NAME, in declaration order — `Spec2[T = C, String]`
    /// binds `U = String`, never `T` a second time. [`Self::check_sort_type_args`] decides
    /// arity by it.
    ///
    /// Before this, every site that paired positionals spelled the rule itself — twelve of
    /// them — and the spellings disagreed. Seven skipped the named parameters: the loader's
    /// type-position lowering and its `require[…]` bracket, eval's `finish_sort_type`,
    /// `check_provider_requires`, `normalize_op_requires_entry`,
    /// `goal_from_op_requires_entry` and `written_spec_binds_param`. Five paired by RAW
    /// INDEX: the `provides` / `requires` clause lowering (`sort_inst_to_value`), the
    /// binding-value lowering (`sort_binding_to_value`), `op_requires_entry_carrier_map`,
    /// the WI-359 capture in `resolve_requires_bindings`, and `scan_sort_carrier_bindings`
    /// (which has since stopped pairing at all: it reads the clause lowering's view,
    /// WI-20260923-ZBWMC).
    /// MEASURED on the raw-index side: `provides Spec2[T = C, String]` stored `T` twice and
    /// no `U`, and `provides Spec[T = Map[K = Int64, String]]` diverted the `String` out of
    /// the bindings — both then REFUSED a correct use as a type mismatch — while the same
    /// spellings in a type position meant `U = String` and `V = String`. The eleven that
    /// still pair ask this now. The one pairing that does not is the typer's `resolve_call_type_arg_targets`:
    /// the same rule over a different list — an operation's OWN bracket parameters, up to a
    /// positional limit, with occupancy tracked by index — and its own excess error.
    pub fn positional_param_slots(
        declared: &[String],
        bound_by_name: impl Fn(&str) -> bool,
        positional_count: usize,
    ) -> Vec<Option<usize>> {
        let mut slots = Vec::with_capacity(positional_count);
        let mut next = 0usize;
        for _ in 0..positional_count {
            while next < declared.len() && bound_by_name(&declared[next]) {
                next += 1;
            }
            if next < declared.len() {
                slots.push(Some(next));
                next += 1;
            } else {
                slots.push(None);
            }
        }
        slots
    }

    /// WI-20260923-N3W68 (#9) — the POSITIONAL half of [`Self::check_sort_type_args`], for the
    /// positions whose argument grammar is richer than a type's: a `provides` / `requires`
    /// clause, an operation's `requires`, an instance claim. They may bind OPERATIONS by
    /// name, which the full check would call undeclared parameters, and on a spec with NO
    /// parameters a positional is the WI-407 carrier slot, not an argument. So: an
    /// over-application of a spec that HAS parameters, given the [`Self::positional_param_slots`]
    /// of the application, or `None`.
    pub fn excess_positional(
        declared: &[String],
        slots: &[Option<usize>],
    ) -> Option<TypeArgProblem> {
        (!declared.is_empty() && slots.iter().any(Option::is_none)).then(|| {
            TypeArgProblem::ExcessPositional {
                given: slots.len(),
                free: slots.iter().flatten().count(),
            }
        })
    }

    /// WI-20260923-ZBWMC — the DUPLICATE half of [`Self::check_sort_type_args`], for the
    /// positions [`Self::excess_positional`] serves. Those may bind operations by name as
    /// well as type parameters, so the whole check cannot run there — but a name bound
    /// twice is two contradictory claims whatever it names. Unchecked, the clause loaded,
    /// and the two view decoders read it differently: the term decoder kept both values,
    /// the value decoder read the first one twice, so whether the bare-spec sugar
    /// narrowed from `provides Store[State = WIS, State = WIS2]` turned on whether some
    /// OTHER binding of the clause was denoted (MEASURED).
    pub fn duplicate_named_binding(&self, named: &[Symbol]) -> Option<TypeArgProblem> {
        named.iter().enumerate().find_map(|(i, n)| {
            let short = self.local_name_of(*n);
            named[..i]
                .iter()
                .any(|p| self.local_name_of(*p) == short)
                .then(|| TypeArgProblem::DuplicateParam {
                    param: short.to_owned(),
                })
        })
    }

    /// WI-709: check a sort APPLICATION's type arguments against the sort's DECLARED
    /// type params — the ONE rule both positions a type can be written in must obey.
    ///
    /// A type in TYPE position (`c: Cell[W = Int64]`) and the same type in VALUE
    /// position (`is_modifiable(Cell[W = Int64])`, WI-707) lower through the SAME
    /// canonical builder ([`Self::make_parameterized_type`]) so they hash-cons to one
    /// term; that identity only holds if the two positions also AGREE on which
    /// arguments are admissible. Without this check they did not: the written form
    /// carried a stray `W` binding, an over-applied positional was silently dropped at
    /// load, and eval rejected the same positional at run time — three answers to one
    /// written type. Both callers (the loader's `type_expr_to_child`, the typer's
    /// sort-application arm) run this check, so eval's own guard
    /// (`Interpreter::finish_sort_type`) is a backstop for programmatically-built
    /// calls rather than the only place a typo is heard.
    ///
    /// Loud, per CLAUDE.md's loud-over-silent rule: an undeclared param name is a typo
    /// the author wants to hear about, and dropping it builds a type that silently
    /// means something else.
    ///
    /// `declared` is [`Self::type_params_of_sort`] for the head — passed in, not re-read,
    /// because both callers already hold the list. (It USED to also be a scan of the
    /// symbol table, WI-653; WI-954 made it an owner-scope read, so this is now about
    /// not recomputing rather than about cost.) `named` are the argument keys AS
    /// WRITTEN (short names); `positional_count` the number of positional arguments, each
    /// of which binds the next declared param not already given by name (`Cell[Int64]` ≡
    /// `Cell[V = Int64]`).
    ///
    /// Skipped for a head that plays no `Sort` role (an unresolved name — which already
    /// has its own diagnostic, so piling on would double-report — or a value head, whose
    /// arguments are not sort type-args at all). This keeps the gate identical to the
    /// value-position arm's own firing condition, and that pairing is the point rather
    /// than a coincidence: the classifier decides which applications REACH this check, so
    /// a head it admits and this gate declines is a written type nobody validates.
    ///
    /// WI-20260929-AAQT5 — THE TWO TYPE LOWERINGS DO NOT ASK THROUGH THIS GATE. In a type
    /// position and in a clause's binding value the head is a type whatever it resolves
    /// to, so "not a sort" is no reason to stay silent there: MEASURED, `s: foo[3]` (a
    /// constructor), `s: g[3]` (an operation) and `x: anthill.prelude[Int64]` (a
    /// namespace) loaded clean with the argument gone. They read
    /// [`Self::type_arg_owner`] and [`Self::fit_type_args`] — the rule below, without the
    /// gate — and this method stays what the VALUE and TERM positions ask, where a
    /// bracket on a non-sort head is a call's or a predicate's and not a type's.
    ///
    /// WI-20260824-Q0093 — `has_kind`, because that arm now asks `has_kind`
    /// ([`crate::kb::load::Loader::bare_name_denotes_type`] carries the reason). Found by
    /// `/code-review`, which measured the desync the moment the two spellings differed:
    /// with the classifier widened and this gate still reading the FIRST-declared kind,
    /// `namespace Box … end sort Box … end` followed by
    /// `Box[Zork = String, Zork = Bool, Int64, String]` LOADED CLEAN — an undeclared
    /// param, a duplicate param and two excess positionals, none of them heard, on
    /// exactly the names the widening had newly admitted.
    pub fn check_sort_type_args(
        &self,
        sort_sym: Symbol,
        declared: &[String],
        named: &[Symbol],
        positional_count: usize,
    ) -> Result<(), TypeArgProblem> {
        if !self.has_kind(sort_sym, crate::intern::SymbolKind::Sort) {
            return Ok(());
        }
        let written: SmallVec<[Option<Symbol>; 4]> = named
            .iter()
            .map(|n| Some(*n))
            .chain(std::iter::repeat_n(None, positional_count))
            .collect();
        match self.fit_type_args(declared, &[], &written).problem {
            Some(problem) => Err(problem),
            None => Ok(()),
        }
    }

    /// WI-20260929-AAQT5 — how the arguments of one type application bind, argument by
    /// argument ([`TypeArgFit`]) — the rule [`Self::check_sort_type_args`] decides by,
    /// answered per argument so a lowering can BUILD what the check admitted and nothing
    /// else.
    ///
    /// `declared` are the parameters the head's arguments bind ([`Self::type_arg_owner`]'s,
    /// by short name). `given` are the parameters bound before the written arguments are
    /// read — the ones a type alias fixes (`IntPair[String]` over `sort IntPair = Pair[L =
    /// Int64]`): a written name may not bind one again, and a positional skips it.
    /// `written` is each argument's parameter name as written, `None` for a positional, in
    /// source order.
    ///
    /// A NAME binds the declared parameter of that name, once: an undeclared name, and a
    /// parameter already bound (WI-764 — compared by the SHORT name the argument was
    /// written with, so the two spellings one slot can arrive under never read as two
    /// parameters), bind nothing. A POSITIONAL binds the next declared parameter no name
    /// took ([`Self::positional_param_slots`], that rule's one owner), wherever among the
    /// names it is written; one that finds no parameter binds nothing.
    ///
    /// WHY PER ARGUMENT. The check used to answer yes or no, and each lowering then built
    /// the application from the arguments AS WRITTEN: a refused name stayed in the type
    /// ("the load already failed, so nothing downstream reads it"). The later phases do
    /// read it — MEASURED: `h(s: Buf[W = Int64])` added `expected Buf[W = Int64], got
    /// Buf[T = Int64, …]` at every call, a duplicated `T` read its first value twice
    /// (`Buf[T = Int64, T = Int64]`), and on a constructor of the type meta-language the
    /// stray name was the type's own field: `TypeExtractor.TypeVar[name = Int64]` built
    /// the structural form of a type variable, which
    /// [`Self::make_parameterized_type`] refuses by panicking.
    pub fn fit_type_args(
        &self,
        declared: &[String],
        given: &[Symbol],
        written: &[Option<Symbol>],
    ) -> TypeArgFit {
        let mut problem: Option<TypeArgProblem> = None;
        let mut slots: SmallVec<[Option<usize>; 4]> = SmallVec::from_elem(None, written.len());
        let mut bound: SmallVec<[&str; 4]> =
            given.iter().map(|g| self.local_name_of(*g)).collect();
        for (i, name) in written.iter().enumerate() {
            let Some(name) = name else { continue };
            let short = self.local_name_of(*name);
            match declared.iter().position(|d| d == short) {
                None => {
                    problem.get_or_insert_with(|| TypeArgProblem::UndeclaredParam {
                        param: short.to_owned(),
                    });
                }
                Some(_) if bound.contains(&short) => {
                    problem.get_or_insert_with(|| TypeArgProblem::DuplicateParam {
                        param: short.to_owned(),
                    });
                }
                Some(k) => {
                    slots[i] = Some(k);
                    bound.push(short);
                }
            }
        }
        let positional_count = written.iter().filter(|w| w.is_none()).count();
        let mut free = Self::positional_param_slots(
            declared,
            |d| bound.iter().any(|b| *b == d),
            positional_count,
        )
        .into_iter();
        let mut bound_positionals = 0usize;
        for (slot, _) in slots.iter_mut().zip(written).filter(|(_, w)| w.is_none()) {
            *slot = free.next().flatten();
            bound_positionals += usize::from(slot.is_some());
        }
        if bound_positionals < positional_count {
            problem.get_or_insert(TypeArgProblem::ExcessPositional {
                given: positional_count,
                free: bound_positionals,
            });
        }
        TypeArgFit { slots, problem }
    }

    /// WI-20260929-AAQT5 — the declaration whose type parameters an application of `head`
    /// binds, or `None` when no type argument applies to `head` at all.
    ///
    /// * a name that plays `Sort` — itself: a sort, a type parameter, a free-standing or
    ///   eponymous entity (§6.3: its own sort);
    /// * a CONSTRUCTOR of a sort — that sort. §8.2: "each constructor name is a sort in its
    ///   own right", and its parametric form is `Option.some[T = Int64]`, the constructor
    ///   carrying its sort's parameter and none of its own;
    /// * anything else — an operation, a namespace, a constant, a parameter — `None`.
    ///
    /// A constructor's sort is read off the scope it was DECLARED in, not off
    /// [`Self::strict_parent_sort`]: that index is filled as each sort's BODY loads, so a
    /// type written above its sort, or in a file loaded before it, would be asked before
    /// the answer exists. Pass 1 marks every constructor ([`Self::mark_constructor_symbol`])
    /// and defines it in its sort's scope before any type is lowered.
    pub fn type_arg_owner(&self, head: Symbol) -> Option<Symbol> {
        // The owner is a DECLARATION: a constructor's type face owns what its
        // constructor's declaration owns (WI-20260902-JB6RS).
        let head = head.plain();
        if self.has_kind(head, crate::intern::SymbolKind::Sort) {
            Some(head)
        } else if self.is_constructor_symbol(head) {
            self.declaring_scope_symbol(head)
        } else {
            None
        }
    }

    /// Get the Term for a TermId.
    pub fn get_term(&self, id: TermId) -> &Term {
        self.terms.get(id)
    }

    // ── Rule assertion / retraction ─────────────────────────────

    /// Assert a rule into the KB. The primary method: head + body + metadata.
    /// Facts are rules with an empty body. Uses `insert_pattern` to handle
    /// variables in the head. The term body is materialized to the rule's
    /// occurrence body — the sole stored form — via [`Self::term_body_to_nodes`].
    /// Rules whose vars must close to De Bruijn go through
    /// [`Self::assert_rule_debruijn_with_nodes`] (synthesized / hand-built) or
    /// the loader's native occurrence build; this entry asserts the head + body
    /// as given (ground facts, or callers that closed vars themselves). `label`
    /// says where the clause's citation label comes from ([`ClauseLabel`]).
    pub fn assert_rule(
        &mut self,
        head: TermId,
        body: Vec<TermId>,
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
        label: ClauseLabel,
    ) -> RuleId {
        let body_nodes = self.term_body_to_nodes(&body);
        self.assert_rule_nodes(head, body_nodes, clause_kind, domain, meta, label)
    }

    /// Materialize a term body into the rule's occurrence body (WI-246/WI-372) —
    /// the single `Vec<TermId>` → `Vec<NodeOccurrence>` converter for every
    /// caller that builds a rule from terms (the primary [`Self::assert_rule`]
    /// and the synthesized / hand-built rules routed through
    /// [`Self::assert_rule_debruijn_with_nodes`]). Each atom is a read-only
    /// `materialize_from_handle` walk (De Bruijn / Global leaves preserved as
    /// `Expr::Var`); the term body is neither stored nor incref'd (its `RuleEntry`
    /// field was dropped). The loader builds occurrences natively from the parse
    /// IR and never comes through here. Empty body ⇒ empty occurrence body (a
    /// fact). The occurrence body is the resolver's goal source and the
    /// typer/`simp` view.
    pub fn term_body_to_nodes(&self, body: &[TermId]) -> Vec<Rc<NodeOccurrence>> {
        body.iter()
            .map(|&b| node_occurrence::materialize_from_handle(self, b))
            .collect()
    }

    /// Core rule-insertion epilogue: the occurrence body is already final (in the
    /// rule's stored form). Increfs head/sort/domain/meta, pushes the `RuleEntry`,
    /// and updates the sort / domain / functor / fact-dedup / discrimination
    /// indexes. The single storage path: callers materialize a term body to
    /// occurrences first ([`Self::term_body_to_nodes`]) or supply the loader's
    /// native occurrences, then close to De Bruijn via
    /// [`Self::finalize_rule_debruijn_nodes`] before landing here. Sets
    /// `arity`/`shared_arity`/`globals` to their ground-fact defaults; De Bruijn
    /// callers overwrite them. Labels the clause as `label` says ([`Self::label_clause`]).
    pub fn assert_rule_nodes(
        &mut self,
        head: impl Into<crate::eval::value::Value>,
        body_nodes: Vec<Rc<NodeOccurrence>>,
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
        label: ClauseLabel,
    ) -> RuleId {
        // WI-373: the head is carrier-agnostic — a `Value::Term` for the
        // universal hash-consed case, or a `Value::Node`/`Entity` for a value
        // rule head carrying a denoted occurrence. Every existing caller passes a
        // `TermId` (→ `Value::Term` via `From`), so the term path is unchanged.
        // Builtins always take precedence over rules at resolution time (checked
        // first in step_init), so rules with builtin functors are allowed but
        // effectively shadowed during resolution.
        let head: crate::eval::value::Value = head.into();
        let is_fact = body_nodes.is_empty();
        // The hash-consed head term for the ground-fact dedup index below — only a
        // `Value::Term` head has one; a `Node`/`Entity` head is keyless (a dedup-miss,
        // not unsoundness — WI-348 Phase B). Read before `head` moves into the entry.
        let head_term = match &head {
            crate::eval::value::Value::Term { id: t, .. } => Some(*t),
            _ => None,
        };
        let rule_id = self.push_value_head_entry(head, body_nodes, clause_kind, domain, meta);

        // WI-233: ground-fact dedup index. Inserted only for body-empty entries
        // (rules with a body match structurally via the discrim tree, not
        // exact-equality) AND only for a `Term`-carrier head. We do not overwrite an
        // existing entry; the dedup check in `assert_fact` upstream routes duplicates
        // to the existing RuleId first.
        //
        // WI-472/WI-815: a `Node`/`Entity` value head is deduped instead by
        // [`Self::assert_fact_value`] (via a derived `GoalKey` in `value_fact_dedup`),
        // which is the sole entry point every value-fact producer uses
        // (`assert_fact_carrier` routes value heads there; value RULES have non-empty
        // bodies so `is_fact` is false here). A value head reaching THIS path with an
        // empty body has no current caller; it would be a benign dedup-MISS (stored,
        // just not collapsed) — never unsound — and retract stays symmetric because
        // it re-derives the value key from the head and finds no entry to remove.
        if is_fact {
            if let Some(t) = head_term {
                self.fact_dedup
                    .entry((t, clause_kind, domain))
                    .or_insert(rule_id);
            }
        }
        self.label_clause(rule_id, label);
        rule_id
    }

    /// WI-20261121-G8E02 — give the clause `id` just stored its label, as `label` says:
    /// the one place a clause takes a label, so every entry point that stores one passes
    /// through here with the [`ClauseLabel`] its caller had to state.
    ///
    /// A clause that already has a label keeps it — a fact stored again, deduped onto a
    /// clause that has one: a clause has one citation label, the first
    /// (WI-20261121-MVQP8's rule for a fact written twice). A label the loader gives a
    /// clause it derives names that clause alone: one minted for it
    /// ([`Self::derived_label`]) is its own, and one that is a predicate's name — an
    /// induction principle's, a domain's value face — names the derivation's one clause,
    /// which the derivation stores once. Asked for a clause while it labels another, it is
    /// a loader defect, refused here rather than merged into a citation two clauses answer.
    fn label_clause(&mut self, id: RuleId, label: ClauseLabel) {
        if self.rules[id.index()].label.is_some() {
            return;
        }
        let sym = match label {
            ClauseLabel::Runtime => return,
            ClauseLabel::Written(sym) => sym,
            ClauseLabel::Derived(sym) => {
                if let Some(other) = self.another_clause_labeled(sym, id) {
                    panic!(
                        "WI-20261121-G8E02: the loader labels the clause it derives `{}` and \
                         that label is the label of another clause ({other:?}, beside {id:?}) \
                         — a derived label names exactly one clause",
                        self.qualified_name_of(sym),
                    );
                }
                sym
            }
            ClauseLabel::Content(about) => self.content_label(id, about),
        };
        self.set_rule_label(id, sym);
    }

    /// WI-20261121-G8E02 — does `label` label a live clause? For a derivation whose one
    /// clause is stored once: asked again, it finds the clause there.
    pub(crate) fn has_clause_labeled(&self, label: Symbol) -> bool {
        self.rules_by_label
            .get(&label)
            .is_some_and(|ids| ids.iter().any(|&rid| self.is_rule_alive(rid)))
    }

    /// A live clause other than `id` that `label` labels.
    fn another_clause_labeled(&self, label: Symbol, id: RuleId) -> Option<RuleId> {
        self.rules_by_label
            .get(&label)
            .and_then(|ids| ids.iter().copied().find(|&o| o != id && self.is_rule_alive(o)))
    }

    /// WI-20261121-G8E02 — a label for a clause the loader derives, named `owner.local`
    /// (`derived_label(IntList, "domain-i_cons")` is `….IntList.domain-i_cons`): a
    /// [`SymbolKind::Rule`] of `owner`'s scope, and a FRESH one at every call, so the
    /// label names the one clause it is minted for.
    ///
    /// LISTED NOWHERE ([`crate::intern::SymbolTable::define_unlisted`]): no local of the
    /// scope and no entry of the qualified-name table, so no name resolves to it, and the
    /// clause is reached by it through its symbol (`rules_by_label`). Each listing was
    /// MEASURED wrong — a local made the label a MEMBER of the declaration it is about (a
    /// type alias's `SortAlias` row: the alias "declared both as a type alias and with
    /// members of its own", `wi_rmzqz_host_block_rule_label_test`, `typing::owns_members`),
    /// and a qualified name per derived clause doubled the table
    /// [`Self::sort_has_constructors`] reads whole (the standard library's typer, 193 → 287
    /// ms). And a declaration the source writes under the same name keeps it: the label
    /// takes nothing from the table, so it cannot capture a name.
    pub(crate) fn derived_label(&mut self, owner: Symbol, local: &str) -> Symbol {
        let scope = self.symbols.scope_id(owner);
        let qualified = if scope == self.symbols.global_scope() {
            local.to_owned()
        } else {
            format!("{}.{local}", self.qualified_name_of(owner))
        };
        let sym = self.symbols.define_unlisted(local, &qualified, SymbolKind::Rule, scope);
        self.derived_labels.insert(sym);
        sym
    }

    /// WI-20261121-G8E02 — is `sym` a label the loader minted for a clause it derives
    /// ([`Self::derived_label`])? Such a name is the loader's bookkeeping: no source
    /// declared it.
    pub fn is_derived_label(&self, sym: Symbol) -> bool {
        self.derived_labels.contains(&sym)
    }

    /// WI-20261121-G8E02 — [`ClauseLabel::Content`]'s label for the bodyless clause `id`,
    /// derived about `about`: `<about>.<name>-<HASH>`, `<name>` the last segment of the
    /// predicate its head states (an equation's subject's, as WI-20261121-MVQP8 names a
    /// written equation; the clause kind's where the head names none) and `<HASH>` the
    /// [`crate::parse::LABEL_HASH_CHARS`]-character digest of the clause's kind, its
    /// domain and its stored head — what a clause is ([`Self::assert_fact`]'s dedup key) —
    /// each variable numbered by its first occurrence. The digest reads qualified names,
    /// never a symbol's or a variable's number, so a row has the same name in every load
    /// that stores it.
    ///
    /// The label is the clause's own symbol whatever its name: two clauses that store one
    /// thing up to their variables are two — an abstract sort's `SortInfo` holds a fresh
    /// variable for its definition, and a sort declared again beside the first stores a
    /// second row the first does not dedup (MEASURED, `guardians_test`'s redeclaration
    /// row) — and have two labels, of one name.
    fn content_label(&mut self, id: RuleId, about: Symbol) -> Symbol {
        let entry = &self.rules[id.index()];
        assert!(
            entry.body_nodes.is_empty(),
            "WI-20261121-G8E02: a content label is for a bodyless clause; a bodied one the \
             loader derives is named by its derivation (`ClauseLabel::Derived`)",
        );
        let (head, kind, domain) = (entry.head.clone(), entry.clause_kind, entry.domain);
        let named = match term_view::TermView::head(&head, self) {
            term_view::ViewHead::Functor { functor, .. } if self.has_equational_head(id) => {
                term_view::TermView::pos_arg(&head, self, 0)
                    .and_then(|subject| term_view::TermView::head(&subject, self).functor_sym())
                    .or(Some(functor))
            }
            term_view::ViewHead::Functor { functor, .. } => Some(functor),
            _ => None,
        };
        let name = named
            .and_then(|sym| {
                self.local_name_of(sym)
                    .rsplit('.')
                    .find(|segment| !segment.is_empty())
                    .map(str::to_owned)
            })
            .unwrap_or_else(|| kind.as_str().to_ascii_lowercase());
        use std::fmt::Write as _;
        use term_view::StructToken as T;
        let key = term_view::goal_fingerprint(self, &head, &subst::Substitution::new());
        let mut canonical = format!("{} {}", kind.as_str(), self.qualified_name_of(domain));
        let mut vars: Vec<Var> = Vec::new();
        for token in key.tokens() {
            let _ = match token {
                T::Open(f, pos, named) => {
                    write!(canonical, " ({}/{pos}/{named}", self.qualified_name_of(*f))
                }
                T::NamedKey(k) => write!(canonical, " :{}", self.local_name_of(*k)),
                T::Const(lit) => write!(canonical, " #{lit:?}"),
                T::Ref(s) => write!(canonical, " @{}", self.qualified_name_of(*s)),
                T::Ident(s) => write!(canonical, " ~{}", self.local_name_of(*s)),
                T::Var(v) => {
                    let n = vars.iter().position(|seen| seen == v).unwrap_or_else(|| {
                        vars.push(*v);
                        vars.len() - 1
                    });
                    write!(canonical, " ?{n}")
                }
                T::Bottom => write!(canonical, " ⊥"),
                T::Opaque => write!(canonical, " !"),
            };
        }
        let hash =
            crate::eval::builtins::digest_base32(&canonical, crate::parse::LABEL_HASH_CHARS);
        self.derived_label(about, &format!("{name}-{hash}"))
    }

    /// WI-20261121-G8E02 — the label of the row that replaces the clause `id`, a row stored
    /// again in a new form (its bindings completed, a verdict written): the provenance the
    /// row it replaces had. A row the loader stored is the loader's again, labeled by what
    /// it now stores under the name its label was under; a row a program asserted while it
    /// ran has no label, and neither has its replacement.
    pub(crate) fn label_of_replacement(&self, id: RuleId) -> ClauseLabel {
        let Some(label) = self.rule_label(id) else {
            return ClauseLabel::Runtime;
        };
        let Some(scope) = self.symbols.declaring_scope(label) else {
            panic!("WI-20261121-G8E02: label {label:?} is declared in no scope");
        };
        ClauseLabel::Content(scope.owner())
    }

    /// Store a value head + occurrence body as a `RuleEntry` and index it
    /// carrier-agnostically (WI-348/WI-373) — the shared storage epilogue of
    /// [`Self::assert_rule_nodes`] and [`Self::assert_fact_value`], so the two
    /// cannot drift in how a value head is owned and indexed. Increfs the head's
    /// ground `TermId` leaves (a `Value::Term(t)` yields exactly `[t]`, matching
    /// the old `terms.incref(head)`; a `Node`/`Entity` head increfs its ground
    /// children — symmetric with `retract`'s `release_value_ground`) + meta
    /// (clause kind and domain are `Symbol`s — nothing to refcount), pushes the
    /// entry (arity/shared_arity/globals at
    /// ground-fact defaults — De Bruijn callers overwrite), indexes
    /// `by_clause_kind`/`by_domain`/`rules_by_functor` (functor via the head's
    /// `TermView`, any carrier), and inserts the head into the discrim tree
    /// through its `TermView`. Does NOT touch `fact_dedup` — that key is
    /// `Term`-only and caller-specific.
    fn push_value_head_entry(
        &mut self,
        head: crate::eval::value::Value,
        body_nodes: Vec<Rc<NodeOccurrence>>,
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
    ) -> RuleId {
        let rule_id = RuleId(self.rules.len() as u32);
        self.invalidate_rule_goal_columns();

        // WI-635: collect the stored head's `Var::Global`s ONCE here (assert is
        // cold; the resolver reads the cached list, never re-walking the head). A
        // De Bruijn caller passes an already-closed head (no Globals → empty); a
        // ground fact has no head vars (→ empty); a non-ground arity-0 fact (the
        // loader's omitted-field fills, or a value fact carrying Globals) gets a
        // non-empty list, routing it off the raw-bind fast-path.
        let mut head_vars = Vec::new();
        let mut head_seen = std::collections::HashSet::new();
        self.collect_head_global_vars(&head, &mut head_vars, &mut head_seen);

        self.incref_value_ground(&head);
        if let Some(m) = meta {
            self.terms.incref(m);
        }

        // Top-level functor via the head's `TermView` (any carrier — WI-348).
        // WI-436: a 0-ary constructor head reads as the bare `Ref(c)`; `functor_sym`
        // reads `c` off either spelling so a nullary-constructor fact (`fact none`)
        // is still indexed under its functor symbol, mirroring the discrim tree
        // (which indexes it as `Ref(c)`).
        let head_functor = term_view::TermView::head(&head, self).functor_sym();

        // WI-581 guardrail. Both rule-firing indexes fed below key on this raw
        // head functor symbol with NO by-QN canonicalization: `rules_by_functor`
        // (the enumeration index, fed below) and the discrimination tree
        // (the SLD *resolution* index, queried via `query_view`). The query goal
        // flows from the same producers as the head, so the two sides match only
        // because they carry the *same* symbol. A WI-502 typed-rule / typed-value
        // producer that rekeys or synthesizes a head under a *same-FQN copy* — a
        // scan-time twin interned under a different `u32` for the same qualified
        // name — would index under a divergent symbol and SILENTLY no-match (no
        // fallback). `canonical_sym` bridges exactly those same-FQN copies, so
        // this fires the moment a producer drifts off the canonical symbol.
        //
        // It deliberately does NOT fire on a legitimately *undeclared* predicate
        // (`fact file_extension(...)`, datalog-style ad-hoc test facts): those
        // are bare short-name interns with no `by_qualified_name` entry, so `canonical_sym` returns the
        // identity and they pass. They are sound without being canonical — head
        // and goal bare-intern the same string to the same symbol (`intern_map`
        // dedup), so they agree. Per the CAVEAT on `canonical_sym`, a bare intern
        // is NOT bridged by-QN, so a *bare-head / FQN-goal* asymmetry cannot be
        // distinguished from a benign ad-hoc head at this choke point and is not
        // caught here — the realistic same-FQN-copy drift is.
        if let Some(f) = head_functor {
            debug_assert_eq!(
                self.canonical_sym(f),
                f,
                "WI-581: head functor {:?} ({:?}) is a non-canonical same-FQN \
                 copy of resolved symbol {:?}; resolve it to the canonical symbol \
                 at the producer before the head is stored (a divergent functor \
                 silently no-matches in both rule-firing indexes)",
                f,
                self.qualified_name_of(f),
                self.canonical_sym(f),
            );
            // WI-20260912-1QVWA — THE BUILD-ONCE WINDOW, ENFORCED RATHER THAN DOCUMENTED.
            // `op_info_index` is built once per load phase and `op_info::op_info_fact_rids`
            // takes its bucket arm whenever the index EXISTS, not when the symbol is in it
            // — so an `OperationInfo` fact asserted while the index is live lands in no
            // bucket and its operation reads as UNDECLARED to every keyed reader, with no
            // diagnostic anywhere. `constant` (`fact_monotonicity`, reflect.anthill) closes
            // the RUNTIME door (`Store.persist`/`retract`/`update`) and the loader asserts
            // strictly before the build, so nothing reaches this today; raised by
            // `/code-review` as a prose rule — "a future writer must drop the index" — that
            // nothing held to. THIS is the choke point rather than the three
            // `assert_metadata_fact*` doors the finding named: `assert_fact_carrier` reaches
            // a reflect functor too (a test does exactly that), and one door is one rule.
            // The `is_some()` guard comes first so a load, where the index is `None`
            // throughout, never pays the name resolve. Driven by
            // `wi_1qvwa_op_info_index_tests`'
            // `asserting_an_operation_info_fact_over_a_live_index_is_refused`.
            debug_assert!(
                self.op_info_index.is_none()
                    || self.try_resolve_symbol("anthill.reflect.OperationInfo") != Some(f),
                "WI-20260912-1QVWA: an `anthill.reflect.OperationInfo` fact is being \
                 asserted while `op_info_index` is live, so it will land in no bucket and \
                 `{}` will read as undeclared. Drop the index (`kb.op_info_index = None`) \
                 at the writer, as `load_phase_inner` does.",
                self.qualified_name_of(f),
            );
        }

        // WI-812: capture fact-ness before `body_nodes` is moved into the entry,
        // to bump the `has_bodied_rule` gate below (a bodied rule = non-empty body).
        let is_bodied = !body_nodes.is_empty();
        // WI-20261010-ANK4X — a FACT of the provision relation or of its conditions is
        // filed in the provider index below, once it is stored: here, the one place a
        // clause is stored, so that every producer of either relation is covered by
        // being one. A rule under either functor is a row to no reader, and is not filed.
        let provision_relation = head_functor
            .filter(|_| !is_bodied)
            .and_then(|f| typing::ProvisionRelation::of_functor(self, f));

        self.rules.push(RuleEntry {
            head: head.clone(),
            body_nodes,
            clause_kind,
            domain,
            meta,
            retracted: false,
            arity: 0,
            globals: Vec::new(),
            shared_arity: 0,
            label: None,
            type_bounds: Vec::new(),
            provider_requirements: Vec::new(),
            type_params: Vec::new(),
            head_vars,
            // WI-458: filled by the loader via `set_rule_head_span` once it has
            // this rule's RuleId; a synthesized head keeps `None`.
            head_span: None,
            item_span: None,
            // WI-472: set by `assert_fact_value` after this push, for a deduped
            // Node/Entity fact head. Every other head (rule, un-deduped, or a
            // `Value::Term` fact whose key is the head itself) leaves it `None`.
            // WI-20260903-FCZ3N: filled by the loader via `set_rule_equation_rhs_node`
            // for a bodyless equation whose head came from source text; every other
            // clause keeps `None` and its RHS is re-derived from the head term.
            rhs_node: None,
            // WI-5XBBQ: DERIVED unless the loader says otherwise — see the field.
            origin: ClauseOrigin::Derived,
        });

        self.by_domain.entry(domain).or_default().push(rule_id);
        if let Some(f) = head_functor {
            self.rules_by_functor.entry(f).or_default().push(rule_id);
            // WI-812: one more indexed bodied rule under `f` — bump the O(1)
            // `has_bodied_rule` gate. Paired with the `retract` / `unindex_functor`
            // decrements; a fact leaves the gate untouched.
            if is_bodied {
                self.inc_bodied_rule_count(f);
            }
            // WI-665: recompute the simp gate lazily only when this head is an
            // `eq`/`unify` equation (superseding WI-646's drop-on-any-assert). A
            // head with no functor cannot be one, so skipping the drop there is
            // sound too. See `invalidate_simp_gate_if_connective`.
            self.invalidate_simp_gate_if_connective(f);
        }

        // Discrimination tree index (insert_pattern handles vars in head). The
        // view-driven walk needs `&self` (Node-carrying value heads read the
        // whole KB — WI-348), so run it with the index detached.
        self.with_discrim_detached(move |kb, discrim| {
            discrim.insert_pattern(kb, &head, rule_id);
        });

        if let Some(relation) = provision_relation {
            typing::file_provision_fact(self, relation, rule_id);
        }

        rule_id
    }

    /// Run `f` with the discrimination index moved out of `self`, so a
    /// view-driven walk can read the whole KB (`&self` — Node-carrying value
    /// heads need it, WI-348) without aliasing `&mut self.discrim`. The index
    /// is always swapped back before returning — including when `f`
    /// early-returns — so the KB can never be left holding the empty
    /// placeholder (Phase A review guard #4). A panic inside `f` unwinds past
    /// the restore, but that already aborts the operation loudly.
    fn with_discrim_detached<R>(
        &mut self,
        f: impl FnOnce(&Self, &mut SubstTree<RuleId>) -> R,
    ) -> R {
        // Restore the index on drop — including on unwind — so a panic inside
        // `f` (the discrim ViewHead guards, the insert/remove `expect`s) can
        // never leave the KB holding the empty placeholder (WI-348 review #5).
        struct Restore<'a> {
            kb: &'a mut KnowledgeBase,
            discrim: SubstTree<RuleId>,
        }
        impl Drop for Restore<'_> {
            fn drop(&mut self) {
                self.kb.discrim = std::mem::replace(&mut self.discrim, SubstTree::new());
            }
        }
        let detached = std::mem::replace(&mut self.discrim, SubstTree::new());
        let mut guard = Restore {
            kb: self,
            discrim: detached,
        };
        f(&*guard.kb, &mut guard.discrim)
    }

    // ── Guards ───────────────────────────────────────────────────

    /// Register a guard on the KB (WI-023). The guard is any [`TermView`] — a
    /// hash-consed `TermId` `LogicalQuery` (the loader's form today), a `Value`,
    /// or a `Value::Node` occurrence — stored carrier-agnostically and read back
    /// only through `TermView`, so the engine never assumes a `TermId`. Trigger
    /// sorts are auto-extracted from the structure.
    ///
    /// [`TermView`]: term_view::TermView
    pub fn add_guard<V: term_view::TermView>(&mut self, guard: V) -> ConstraintId {
        self.add_guard_from(guard, GuardSource::Host)
    }

    /// [`add_guard`](Self::add_guard) for a guard that comes from `source` — the loader's
    /// door, for a `constraint` written in a file.
    pub fn add_guard_from<V: term_view::TermView>(
        &mut self,
        guard: V,
        source: GuardSource,
    ) -> ConstraintId {
        use crate::eval::value::Value;
        use crate::kb::persist_subst::BindValue;
        // Own the guard carrier-agnostically. `as_bind_value` captures the whole
        // structure (a `TermId` IS its structure; a `Value`/`Node` clones cheaply)
        // and never yields a `Path` (that variant is for deferred subst leaves).
        let query = match guard.as_bind_value() {
            BindValue::Term(t) => Value::term(t),
            BindValue::Value(v) => v,
            BindValue::Path(_) => unreachable!("TermView::as_bind_value never yields a Path"),
        };
        let trigger_sorts = self.extract_trigger_sorts(&query);
        let id = ConstraintId(self.guards.len() as u32);
        // Keep any hash-consed leaves alive for the guard's lifetime. Guards are
        // never retracted, so this incref is matched by no decref (as before).
        let mut grounds = Vec::new();
        collect_value_ground_terms_into(self, &query, &mut grounds);
        for t in grounds {
            self.terms.incref(t);
        }
        for &s in &trigger_sorts {
            self.guards_by_sort.entry(Decl::of(s)).or_default().push(id.index());
        }
        self.guards.push(Guard {
            id,
            query,
            kind: GuardKind::General,
            trigger_sorts,
            source,
        });
        id
    }

    /// Empty if reflect stdlib not loaded — guard then triggers on no sorts.
    fn extract_trigger_sorts(&mut self, guard: &crate::eval::value::Value) -> Vec<Symbol> {
        let syms = execute::LogicalQuerySymbols::resolve(self);
        let mut out = Vec::new();
        self.collect_trigger_sorts(guard, &syms, &mut out);
        out
    }

    /// Carrier-agnostic structural walk (WI-023): reads the `LogicalQuery` through
    /// [`TermView`](term_view::TermView), so a `TermId` and a `Value::Node`
    /// occurrence carrying the same query extract identical trigger sorts.
    fn collect_trigger_sorts(
        &mut self,
        view: &crate::eval::value::Value,
        syms: &execute::LogicalQuerySymbols,
        out: &mut Vec<Symbol>,
    ) {
        use term_view::{TermView, ViewHead};
        let head = TermView::head(view, self);
        let Some(functor) = head.functor_sym() else {
            return;
        };

        if Some(functor) == syms.pattern_query {
            let inner = TermView::named_arg(view, self, syms.term).map(|c| c.to_value());
            if let Some(inner) = inner {
                if let Some(sort) = self.view_to_trigger_sort(&inner) {
                    if !out.contains(&sort) {
                        out.push(sort);
                    }
                }
            }
            return;
        }

        if Some(functor) == syms.sort_query {
            // WI-632: `sort_query` carries the sort BY REFERENCE (a `Term::Ref`),
            // so the trigger sort is its already-qualified functor symbol — no
            // runtime name-string resolution.
            let sym = TermView::named_arg(view, self, syms.sort)
                .map(|c| c.to_value())
                .and_then(|v| crate::eval::eval::type_value_decl(self, &v));
            if let Some(sym) = sym {
                if !out.contains(&sym) {
                    out.push(sym);
                }
            }
            return;
        }

        // Recurse into every structural child (named then positional). Own each
        // child as a `Value` before recursing so no borrow of `self` is held.
        let pos_arity = match &head {
            ViewHead::Functor { pos_arity, .. } => *pos_arity,
            _ => 0,
        };
        for k in TermView::named_keys(view, self) {
            let child = TermView::named_arg(view, self, k).map(|c| c.to_value());
            if let Some(child) = child {
                self.collect_trigger_sorts(&child, syms, out);
            }
        }
        for i in 0..pos_arity {
            let child = TermView::pos_arg(view, self, i).map(|c| c.to_value());
            if let Some(child) = child {
                self.collect_trigger_sorts(&child, syms, out);
            }
        }
    }

    /// The sort a fact head is FILED UNDER.
    ///
    /// Two arms, because a head need not be a constructor at all:
    /// [`Self::sort_of_constructor`] is total over constructors (a variant's
    /// enclosing sort; for §6.3's wrapped entity, itself), and a plain sort name
    /// heading a fact answers as itself. A constructor never reaches the second
    /// arm.
    ///
    /// The second arm reads the name's own CATEGORIES rather than a separate
    /// sort registration, so a free-standing entity needs nothing registered for
    /// it beyond what its declaration already says. It asks `has_kind`, never
    /// `kind_of`: the latter reports only the first-declared category, and the two
    /// §6.3 spellings declare Sort and Entity in opposite order, so it would make
    /// the answer depend on which keyword was written.
    pub fn sort_of_head(&self, functor: Symbol) -> Option<Symbol> {
        if let Some(sort) = self.sort_of_constructor(functor) {
            return Some(sort);
        }
        // Not a constructor at all — a plain sort name heading a fact answers as
        // itself. (A constructor never reaches here: the relation above is total.)
        self.has_kind(functor, crate::intern::SymbolKind::Sort)
            .then_some(functor.plain())
    }

    fn view_to_trigger_sort(&mut self, view: &crate::eval::value::Value) -> Option<Symbol> {
        let functor = term_view::TermView::head(view, self).functor_sym()?;
        self.sort_of_head(functor)
    }

    /// The sort a fact with this head triggers guards on / is indexed by — its
    /// head functor's parent sort (for a constructor), else the functor itself
    /// as a sort. The runtime-assert (`reflect.KB.assert`) counterpart of the
    /// trigger sort the loader computes for a constraint via
    /// [`view_to_trigger_sort`](Self::view_to_trigger_sort), so an asserted fact
    /// and a registered guard agree on the sort key. `None` when the head names
    /// no sort.
    pub fn fact_trigger_sort(&mut self, head: &crate::eval::value::Value) -> Option<Symbol> {
        self.view_to_trigger_sort(head)
    }

    /// Number of registered guards.
    pub fn guard_count(&self) -> usize {
        self.guards.len()
    }

    /// Each guard written as a `constraint`, with where it is written.
    pub fn guard_sites(&self) -> Vec<(ConstraintId, crate::span::SourceSpan)> {
        self.guards
            .iter()
            .filter_map(|g| match g.source {
                GuardSource::Written { site, .. } => Some((g.id, site)),
                GuardSource::Host => None,
            })
            .collect()
    }

    /// Sorts whose facts re-fire guard `cid`.
    pub fn guard_trigger_sorts(&self, cid: ConstraintId) -> &[Symbol] {
        self.guards
            .get(cid.index())
            .map(|g| g.trigger_sorts.as_slice())
            .unwrap_or(&[])
    }

    /// Assert a fact with guard checking.
    /// Returns Some(rule_id) if all guards pass, None if any guard is violated.
    ///
    /// WI-922: `trigger_sort` and `clause_kind` are two different things and
    /// used to be one parameter. It was read BOTH as the `guards_by_sort` key
    /// (a declared sort, from `fact_trigger_sort` / a guard's `trigger_sorts`)
    /// and as the stored clause's kind. Both callers pass a real sort, so the
    /// guard lookup was the correct reading and every fact asserted here was
    /// filed under a *sort* where every other clause in the KB carries a KIND —
    /// a fourth instance of the conflation WI-922 is about, and one no load-time
    /// census could see, since it fires only on a runtime extent write.
    pub fn assert_checked(
        &mut self,
        term: TermId,
        clause_kind: ClauseKind,
        trigger_sort: Symbol,
        domain: Symbol,
        meta: Option<TermId>,
        label: ClauseLabel,
    ) -> Option<RuleId> {
        let guard_indices: Vec<usize> = self
            .guards_by_sort
            .get(&Decl::of(trigger_sort))
            .cloned()
            .unwrap_or_default();

        if guard_indices.is_empty() {
            return Some(self.assert_fact(term, clause_kind, domain, meta, label));
        }

        // General path: insert tentatively, check guards, retract on failure.
        // Carrier-agnostic: the guard is read through `TermView` (WI-023).
        let rule_id = self.assert_fact(term, clause_kind, domain, meta, label);

        for &idx in &guard_indices {
            let query = self.guards[idx].query.clone();
            // WI-518: `evaluate_guard` resolves the constraint outright — occurrence
            // (`Value::Node`) leaves now resolve through `resolve_goals` like term
            // leaves, so there is no longer a gated outcome to defer here.
            match self.evaluate_guard(&query) {
                Ok(GuardStatus::Holds) => {}
                Ok(GuardStatus::Violated) => {
                    self.retract(rule_id);
                    return None;
                }
                // WI-628: the guard's search truncated at the depth limit, or a goal of it
                // faulted — we cannot CONFIRM this fact preserves the invariant. An integrity
                // guard must never admit a fact it cannot verify, so REJECT
                // (retract) rather than decide from an incomplete search. The
                // load-time path surfaces this loudly as `ConstraintUndecidable`;
                // this per-assert path returns `Option<RuleId>` with no error
                // channel, so it rejects AND emits a loud diagnostic — dropping
                // `reason` silently would make an undecidable rejection read
                // identically to a real `Violated` (the loud-over-silent rule).
                Ok(GuardStatus::Undecidable(reason)) => {
                    let name = self.guards[idx].source.name_suffix();
                    eprintln!(
                        "anthill: integrity constraint{} is not decided ({}) — fact \
                         rejected (an integrity guard must not admit a fact it cannot \
                         verify)",
                        name,
                        reason,
                    );
                    self.retract(rule_id);
                    return None;
                }
                // A guard whose goals the typer refuses at the fact's types cannot confirm
                // the fact keeps the invariant: rejected, and said, as an undecided one is.
                Err(execute::LowerError::QueryRefused(detail)) => {
                    let name = self.guards[idx].source.name_suffix();
                    eprintln!(
                        "anthill: integrity constraint{} is refused where it is read ({}) — \
                         fact rejected (an integrity guard must not admit a fact it cannot \
                         verify)",
                        name,
                        detail,
                    );
                    self.retract(rule_id);
                    return None;
                }
                // WI-513: an unsupported-form lowering error on this per-assert
                // runtime path is an internal invariant violation — the post-load
                // `check_all_guards` pass makes such a constraint load-BLOCKING, so a
                // KB never finishes loading with one registered. Reaching it here
                // means a guard was registered without going through that check (a
                // programmer error, not user input). Retract and surface loudly.
                Err(e) => {
                    self.retract(rule_id);
                    let name = self.guards[idx].source.name_suffix();
                    panic!(
                        "assert_checked: integrity constraint{} uses an unsupported \
                         LogicalQuery form ({}) — should have been rejected as \
                         load-blocking by check_all_guards (WI-513)",
                        name,
                        e,
                    );
                }
            }
        }

        Some(rule_id)
    }

    /// Evaluate every registered guard against the current KB — the WI-023
    /// post-load constraint check. Carrier-agnostic: each guard is read through
    /// [`TermView`](term_view::TermView).
    pub fn check_all_guards(&mut self) -> Vec<GuardCheck> {
        self.check_guards_except(&[])
    }

    /// [`check_all_guards`](Self::check_all_guards) leaving out `skipped`: the guards of
    /// the constraints whose text the load refused (kernel-language §8.4).
    pub fn check_guards_except(&mut self, skipped: &[ConstraintId]) -> Vec<GuardCheck> {
        let mut out = Vec::with_capacity(self.guards.len());
        for idx in 0..self.guards.len() {
            if skipped.contains(&self.guards[idx].id) {
                continue;
            }
            let query = self.guards[idx].query.clone();
            let label = self.guards[idx].source.clone();
            // WI-513: `evaluate_guard` lowers the constraint through the shared
            // carrier-neutral `lower_query`, which surfaces an unsupported
            // LogicalQuery form (unknown ctor / non-goal leaf) loudly as a
            // `LowerError` rather than silently treating it as vacuously true.
            // WI-518: occurrence (`Value::Node`) leaves resolve like term leaves.
            match self.evaluate_guard(&query) {
                Ok(GuardStatus::Holds) => out.push(GuardCheck::Holds),
                Ok(GuardStatus::Violated) => out.push(GuardCheck::Violated(label)),
                // WI-628: a truncated-search verdict is neither Holds nor
                // Violated — route it to a load-BLOCKING error, not a silent pass.
                Ok(GuardStatus::Undecidable(reason)) => {
                    out.push(GuardCheck::Undecidable(label, reason.to_string()))
                }
                Err(execute::LowerError::QueryRefused(detail)) => out.push(GuardCheck::Refused(label, detail)),
                Err(e) => out.push(GuardCheck::Unsupported(label, e.to_string())),
            }
        }
        out
    }

    /// Read a named child of a `LogicalQuery` view as an owned, carrier-agnostic
    /// `Value` (dropping any borrow of `self`).
    fn guard_child(
        &mut self,
        view: &crate::eval::value::Value,
        field: Symbol,
    ) -> Option<crate::eval::value::Value> {
        term_view::TermView::named_arg(view, self, field).map(|c| c.to_value())
    }

    /// Evaluate a `LogicalQuery` guard (read through `TermView`): `Ok(true)` if it
    /// holds, `Ok(false)` if violated, `Err(LowerError)` if the constraint uses a
    /// LogicalQuery form the shared lowerer cannot handle (WI-513 — surfaced loudly
    /// instead of vacuously holding). Carrier-agnostic — occurrence (`Value::Node`)
    /// and term leaves both resolve through `resolve_goals` (WI-518). Quantifier
    /// dispatch compares interned [`LogicalQuerySymbols`] (no per-node `String`).
    fn evaluate_guard(
        &mut self,
        guard: &crate::eval::value::Value,
    ) -> Result<GuardStatus, execute::LowerError> {
        let syms = execute::LogicalQuerySymbols::resolve(self);
        let Some(functor) = term_view::TermView::head(guard, self).functor_sym() else {
            // A bare leaf as a whole guard is not a quantified constraint we
            // enforce — it vacuously holds.
            return Ok(GuardStatus::Holds);
        };
        let f = Some(functor);
        if f == syms.lone_q {
            self.eval_count_guard(guard, &syms, 0, 1)
        } else if f == syms.one_q {
            self.eval_count_guard(guard, &syms, 1, 1)
        } else if f == syms.some_q {
            self.eval_count_guard(guard, &syms, 1, usize::MAX)
        } else if f == syms.no_q {
            self.eval_count_guard(guard, &syms, 0, 0)
        } else if f == syms.forall_q {
            self.eval_forall_guard(guard, &syms)
        } else if f == syms.negation {
            self.eval_negation_guard(guard, &syms)
        } else {
            // Any other constructor — a top-level `pattern_query` / `conjunction`
            // from a NON-quantified constraint, or an unsupported kind — is not
            // ENFORCED (vacuously holds), but we still LOWER it so an unsupported
            // form surfaces as `Err(LowerError)` rather than silently passing
            // (WI-513). `.map(|_| Holds)` discards the goals: we validate the form,
            // we don't run the constraint.
            self.lower_query_with(guard, &syms)
                .map(|_| GuardStatus::Holds)
        }
    }

    /// Evaluate a counting quantifier guard (lone_q, one_q, some_q, no_q).
    ///
    /// **IT COUNTS ANSWERS, NOT PROOFS, AND THAT CHANGED IN WI-FFPGD** — deliberately,
    /// and it is the only consumer outside the relation face whose VERDICT moves.
    /// `resolve_goals_with_truncation` deduplicates by projecting each solution onto
    /// the goal vector, so a body with an existential `?` that matches two rows
    /// agreeing on every goal variable now counts ONE where it counted two, and a
    /// `one_q` over it flips VIOLATED → HOLDS. That is the quantifier's own reading:
    /// `one_q(?x, …)` asks how many `?x` satisfy it, not how many derivations exist.
    ///
    /// It is still not EXACTLY the quantifier's reading, and that gap predates this:
    /// the projection is over `condition ++ body`'s whole goal vector, so a body-local
    /// variable the quantifier does not bind still splits the count. Projecting onto
    /// `syms.var` alone is the precise form; nothing asks for it yet.
    ///
    /// A SECOND, QUIETER EFFECT: `max_solutions` is `max + 1` to detect overflow, and a
    /// dropped duplicate no longer consumes that budget — so declaring VIOLATED now
    /// requires `max + 1` DISTINCT answers and the search explores strictly more of the
    /// tree to find them. More correct, and more likely to reach the depth cap, which
    /// the `truncated` arm below already turns into `Undecidable` rather than a guess.
    fn eval_count_guard(
        &mut self,
        guard: &crate::eval::value::Value,
        syms: &execute::LogicalQuerySymbols,
        min: usize,
        max: usize,
    ) -> Result<GuardStatus, execute::LowerError> {
        let condition = self.guard_child(guard, syms.condition);
        let body = self.guard_child(guard, syms.body);

        let mut goals: Vec<crate::eval::value::Value> = Vec::new();
        if let Some(c) = &condition {
            goals.extend(self.lower_query_with(c, syms)?);
        }
        if let Some(b) = &body {
            // empty_query produces no goals — treat as trivially true
            goals.extend(self.lower_query_with(b, syms)?);
        }

        if goals.is_empty() {
            // No goals means trivially satisfied; count depends on context
            return Ok(GuardStatus::from_holds(min == 0));
        }
        let goals = self.type_query_goals(&goals)?;

        let config = resolve::ResolveConfig {
            // One extra to detect overflow. `saturating_add` guards `some_q`,
            // whose `max` is `usize::MAX` (an unbounded upper bound) — a plain
            // `+ 1` would overflow-panic in debug / wrap to 0 (= unlimited) in
            // release.
            max_solutions: max.saturating_add(1),
            // WI-519: count only DEFINITE solutions — a floundered residual
            // (an undischarged goal) must not inflate the quantifier count.
            residuals: resolve::Residuals::DropAndRecord,
            ..resolve::ResolveConfig::default()
        };
        // `resolve_goals_with_stats`, not `resolve_goals_with_truncation`: the latter
        // returns `(solutions, truncated)` and drops `ResolveStats::errors`, so a fault
        // inside the quantified query never reaches the message below. NOT
        // `resolve_with_stats` — that front door takes a slice and re-binds each goal
        // through `as_bind_value`, which unwraps a spliced occurrence; these goals come
        // from a `LogicalQuery` and must take the path they always took.
        let (solutions, stats) = self.resolve_goals_with_stats(goals, &config);
        let incomplete = guard_search_incomplete(&stats);
        let count = solutions.len();
        // WI-628: a TRUNCATED search UNDERCOUNTS — branches abandoned at the
        // depth limit could hold more solutions — so the true count lies in
        // `[count, ∞)`. So does one that DROPPED a branch no answer settled
        // (KDHQQ): that branch may be a witness. The verdict `min ≤ n ≤ max` is
        // trustworthy only when neither can flip it across that whole interval (n only grows):
        //   - known VIOLATED iff `count > max` (already over; stays over)
        //   - known HOLDS    iff `count ≥ min` AND `max` is unbounded (stays in)
        // Otherwise the depth cut leaves the count UNDECIDED — e.g. a `no_q`
        // (max = 0) that found nothing might have missed a witness, and a
        // `one_q` (max = 1) that found exactly one might have missed a second.
        let known_violated = count > max;
        let known_holds = count >= min && max == usize::MAX;
        if incomplete && !known_violated && !known_holds {
            return Ok(GuardStatus::Undecidable(guard_undecided_reason(
                self,
                "counting-quantifier",
                &stats,
            )));
        }
        Ok(GuardStatus::from_holds(count >= min && count <= max))
    }

    /// Evaluate forall_q(var, condition, body): condition AND body must hold
    /// for all solutions. Equivalent to: no solutions of (condition AND NOT body).
    fn eval_forall_guard(
        &mut self,
        guard: &crate::eval::value::Value,
        syms: &execute::LogicalQuerySymbols,
    ) -> Result<GuardStatus, execute::LowerError> {
        let condition = self.guard_child(guard, syms.condition);
        let body = self.guard_child(guard, syms.body);

        // forall x: P -: Q ≡ no x: P -: not(Q)
        let mut goals: Vec<crate::eval::value::Value> = Vec::new();
        if let Some(c) = &condition {
            goals.extend(self.lower_query_with(c, syms)?);
        }
        if let Some(b) = &body {
            let body_goals = self.lower_query_with(b, syms)?;
            if !body_goals.is_empty() {
                // Negate each body goal: `not(g)`, carrier-faithful (WI-518) — `g`
                // may be a Term or an occurrence Node. Use the QUALIFIED NAF builtin
                // symbol `anthill.kernel.not` (`syms.not`), the SAME symbol the
                // shared lowerer's `negation` arm uses, so `get_builtin_view`
                // classifies the goal as `BuiltinTag::Not` and NAF fires. A bare
                // `intern("not")` is a DIFFERENT, unregistered symbol — `not(g)`
                // would then resolve as an ordinary unmatched predicate (0
                // solutions), so a VIOLATED forall would silently "hold" (the
                // loud-over-silent rule's classic failure). Loud if the kernel's `not`
                // is unavailable, mirroring the `negation` arm.
                let not_sym = syms.not.ok_or(execute::LowerError::NotYetImplemented(
                    "forall body negation without loaded anthill.kernel.not",
                ))?;
                for g in body_goals {
                    goals.push(self.make_goal_value(not_sym, vec![g]));
                }
            }
        }

        if goals.is_empty() {
            return Ok(GuardStatus::Holds);
        }
        let goals = self.type_query_goals(&goals)?;

        // If any DEFINITE solution exists, the forall is violated. WI-519: a
        // floundered residual must NOT count — counting it would report the
        // forall violated on an undecided (undischarged) witness.
        let config = resolve::ResolveConfig {
            max_solutions: 1,
            residuals: resolve::Residuals::DropAndRecord,
            ..resolve::ResolveConfig::default()
        };
        let (solutions, stats) = self.resolve_goals_with_stats(goals, &config);
        // WI-628: a DEFINITE witness (non-empty) violates the forall regardless of
        // truncation; an EMPTY result from a truncated search is UNDECIDED — the
        // violating `(P ∧ not Q)` witness may lie in a branch cut at the depth
        // limit — so it must NOT read as "holds". (step_naf flipped exactly this
        // case from wrongly-VIOLATED to silently-HOLDS via the synthesized
        // `not(Q)`, whose inner truncation now taints this outer search through
        // WI-628(b); `from_emptiness` catches it.) KDHQQ: and so is one whose `not(Q)`
        // was left UNDECIDED — `Q` floundered, or compared by an `eq` nothing defines —
        // which the definite-only search drops.
        Ok(GuardStatus::from_emptiness(
            solutions.is_empty(),
            guard_search_incomplete(&stats),
            || guard_undecided_reason(self, "forall", &stats),
        ))
    }

    /// Evaluate negation(query): the inner query must have no solutions.
    fn eval_negation_guard(
        &mut self,
        guard: &crate::eval::value::Value,
        syms: &execute::LogicalQuerySymbols,
    ) -> Result<GuardStatus, execute::LowerError> {
        let inner = self.guard_child(guard, syms.query);

        if let Some(inner) = &inner {
            let goals = self.lower_query_with(inner, syms)?;
            if goals.is_empty() {
                // negation of empty_query (always true) = false
                return Ok(GuardStatus::Violated);
            }
            let goals = self.type_query_goals(&goals)?;
            let config = resolve::ResolveConfig {
                max_solutions: 1,
                // WI-519: only a DEFINITE inner solution refutes the negation; a
                // floundered residual is undecided, not a refutation.
                residuals: resolve::Residuals::DropAndRecord,
                ..resolve::ResolveConfig::default()
            };
            let (solutions, stats) = self.resolve_goals_with_stats(goals, &config);
            // WI-628: negation holds iff the inner query has no DEFINITE solution;
            // but an empty result from a TRUNCATED search is UNDECIDED (the
            // refuting solution may sit past the depth cut), so it must NOT read as
            // "negation holds". `from_emptiness` owns that truncated-and-empty
            // check so it cannot be forgotten.
            Ok(GuardStatus::from_emptiness(
                solutions.is_empty(),
                guard_search_incomplete(&stats),
                || guard_undecided_reason(self, "negation", &stats),
            ))
        } else {
            Ok(GuardStatus::Holds)
        }
    }

    pub fn assert_fact(
        &mut self,
        term: TermId,
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
        label: ClauseLabel,
    ) -> RuleId {
        // WI-233: O(1) ground-fact dedup. Pre-WI-233 this was a linear
        // scan over every clause sharing the sort, which approached O(N²) total work
        // across many same-sort facts (~180 entries scanned per call
        // on the stdlib load; ~224 per call for the project workitem
        // set). At current N the wins are in the noise (~1-2ms in
        // release) but the algorithmic improvement matters as workitem
        // sets grow.
        // A retracted entry stays in the map, so a re-assert after retract
        // allocates a fresh slot rather than returning the dead RuleId; callers
        // wanting to revive the fact go through `assert_rule` directly.
        // `live_dedup_hit` owns that rule for both indexes.
        let term = self.predicate_head_in_key_order(term);
        if let Some(rid) =
            live_dedup_hit(&self.fact_dedup, &self.rules, &(term, clause_kind, domain))
        {
            self.label_clause(rid, label);
            return rid;
        }
        self.assert_rule(term, vec![], clause_kind, domain, meta, label)
    }

    /// WI-20260821-6WVJB — a predicate's or an operation's fact head with its NAMED
    /// arguments in one order, so `fact r(a: 3, b: 4)` and `fact r(b: 4, a: 3)` are one
    /// hash-consed term and dedup to one row, as two identical spellings do. Matching does
    /// not need it — the tree walks named keys in one order whatever a head holds
    /// (`discrim::walk_named_keys`) — the stored row does: without it the second spelling is
    /// a second row of the same fact.
    ///
    /// Any other head is left as it is. An entity's or a record's arguments are already in
    /// their declared order, and a sort-headed fact's bindings are not a predicate's keys.
    fn predicate_head_in_key_order(&mut self, term: TermId) -> TermId {
        let Term::Fn {
            functor,
            pos_args,
            named_args,
        } = self.get_term(term)
        else {
            return term;
        };
        let functor = *functor;
        if named_args.len() < 2
            || !(self.has_kind(functor, crate::intern::SymbolKind::Goal)
                || self.has_kind(functor, crate::intern::SymbolKind::Operation))
        {
            return term;
        }
        let pos_args = pos_args.clone();
        let written = named_args.clone();
        let mut named = written.clone();
        self.canonicalize_record_named_args(functor, &mut named);
        if named == written {
            return term;
        }
        self.alloc(Term::Fn {
            functor,
            pos_args,
            named_args: named,
        })
    }

    /// Assert a value fact — a fact whose head is carrier-agnostic and may
    /// carry a `Value::Node` (denoted) subterm (WI-348 Phase B). A `Value::Term`
    /// head is an ordinary ground fact and routes to [`Self::assert_fact`]
    /// (hash-consed dedup + refcount). A `Node`/`Entity`-bearing head is stored
    /// directly: indexed by functor via its `TermView` and inserted into the
    /// discrimination tree through the value carrier.
    ///
    /// WI-472: a `Node`/`Entity` head is now ALSO dedup-indexed, closing the
    /// WI-348 Node-head dedup-miss, so two structurally-identical value facts
    /// collapse to one `RuleEntry` exactly as two identical `Term` facts do. Its
    /// key is *derived* — WI-815 makes it the head's carrier-agnostic `GoalKey`
    /// fingerprint in `value_fact_dedup`, where it used to be a materialized
    /// hash-consed `TermId` sharing `fact_dedup`. A head with no usable key falls
    /// back to store-without-dedup. See [`Self::value_fact_dedup_key`].
    pub fn assert_fact_value(
        &mut self,
        head: crate::eval::value::Value,
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
        label: ClauseLabel,
    ) -> RuleId {
        use crate::eval::value::Value;
        if let Value::Term { id: t, .. } = head {
            return self.assert_fact(t, clause_kind, domain, meta, label);
        }
        if let Some(key) = self.value_fact_dedup_key(&head) {
            // Built once and MOVED through both uses: a probe that misses hands its
            // tuple straight to the insert. Nothing clones the key — `retract`
            // re-derives it rather than reading a stash, which is what let the
            // `RuleEntry` field go (WI-815; see `retract`).
            let map_key = (key, clause_kind, domain);
            if let Some(rid) = live_dedup_hit(&self.value_fact_dedup, &self.rules, &map_key) {
                self.label_clause(rid, label);
                return rid;
            }
            // Miss (or the keyed entry is stale-retracted): store + re-key. Use
            // `insert` (not `or_insert`) so a stale retracted key re-points to the
            // fresh live RuleId.
            let rid = self.push_value_head_entry(head, Vec::new(), clause_kind, domain, meta);
            self.value_fact_dedup.insert(map_key, rid);
            self.label_clause(rid, label);
            return rid;
        }
        // No usable key (an `Opaque`-bearing head): store without dedup, as
        // before — a dedup-miss, never unsound (WI-348 Phase B).
        let rid = self.push_value_head_entry(head, Vec::new(), clause_kind, domain, meta);
        self.label_clause(rid, label);
        rid
    }

    /// WI-472/WI-815: the `value_fact_dedup` key for a `Node`/`Entity`-carrier
    /// ground-fact head — its carrier-agnostic [`GoalKey`](term_view::GoalKey)
    /// structural fingerprint, or `None` when that key would not be injective.
    ///
    /// CARRIER-NEUTRAL, AND THAT IS THE POINT (WI-815). This used to MATERIALIZE
    /// the head into a hash-consed `TermId` (`cached_term` / `value_to_term`),
    /// which cost `&mut self` for a pure question, pinned a term-store `+1` for the
    /// KB's life, and inherited `occurrence_to_term`'s goal-position partiality.
    /// [`goal_fingerprint`](term_view::goal_fingerprint) walks ANY carrier through
    /// `TermView` with `&self` and no store allocation — the move the resolver's
    /// `seen_goals` already made (WI-348), reused rather than restated. Full
    /// history in `docs/design/value-facts-carrier-agnostic-resolver.md` §Delivered.
    ///
    /// WHY THE GUARD IS AN INJECTIVITY GUARD. Over-dedup DROPS a fact (returns the
    /// existing RuleId, never storing the duplicate), so the key must be faithful:
    /// two heads may share one only if they ARE the same fact. A `GoalKey` is an
    /// exact `Vec<StructToken>` with derived `Eq`/`Hash`, not a digest, so this
    /// reduces to [`GoalKey::is_opaque_free`](term_view::GoalKey::is_opaque_free) —
    /// `Opaque` being the one token that carries no payload.
    ///
    /// **THE ONE KNOWN HOLE IS CLOSED (WI-1013), and how it was described was wrong
    /// twice.** `occ_head`'s `Expr::Apply` arm dropped `type_args`, so two `Apply`s
    /// differing ONLY there fingerprinted identically with no `Opaque` token and
    /// `is_opaque_free` answered `true` on a key that was not injective. Both
    /// dismissals of it were false. (1) "No producer mints a `type_args`-bearing
    /// `Apply`" (WI-472): the TYPER does, on every field projection — WI-759's
    /// `synthesize_field_access` rewrites `?x.y` into `field_access[Name = …](?x, "y")`,
    /// 23 times in the stdlib alone. (2) "WI-839 is what would make it reachable"
    /// (WI-1013's own filing): WI-839 REFUSED a written bracket at every position
    /// except an operation-body call, so it narrowed the surface rather than widening
    /// it. What kept the hole from costing a dropped FACT here was narrower than
    /// either claim — a value-fact head is built from a fact/rule position, and a
    /// bracket there is a load error. The bracket is a child on both carriers now, so
    /// the question no longer arises. Closing it belonged to `occ_head` (the same
    /// `TermView` layer `Self::incref_value_ground` documents), and that is where it
    /// happened.
    ///
    /// THE OLD `Bottom` REJECTION, MADE TOTAL. Scanning the whole key rather than
    /// the root catches a lossy child nested in an `Entity` (`value_to_term`'s
    /// `Value::Node` arm mapped one to `Bottom` WITHOUT propagating, so such a head
    /// lowered to `Fn{f, [Bottom]}` and passed a root-only check), and it holds in
    /// RELEASE, where the old path's `debug_assert!(false)` did nothing. `Bottom`
    /// itself is no longer rejected and must not be — under `TermView` it is a real
    /// `⊥` leaf (`Expr::Bottom`, WI-520), not a conversion failure, and the shapes
    /// that used to reify to it (`If`/`Let`/`Match`/`Lambda`) now read as their
    /// structural reflect-`Expr` twins (WI-814) and key faithfully.
    ///
    /// `is_cacheable`'s flex-var exclusion is deliberately NOT adopted, though the
    /// ticket proposed sharing that predicate whole. It is the query cache's extra
    /// condition, not an injectivity one: heads holding DIFFERENT `Global` vars get
    /// different `Var` tokens and stay distinct anyway, so adopting it would turn
    /// every var-bearing head (the loader's omitted-field fresh fills) into a dedup
    /// MISS the `TermId` key did not have.
    ///
    /// A THIRD PREDICATE ANSWERS A NEIGHBOURING QUESTION — `discrim::view_is_indexable`,
    /// "does this head carry a discrimination key?", which also rejects `Opaque`. It
    /// is not shared because the two failure modes differ: an unindexable head is
    /// REFUSED (the discrim insert walk panics), whereas an unkeyable head must only
    /// DEGRADE — WI-348's contract is that a head this function cannot key is stored
    /// un-deduped, never rejected.
    ///
    /// THE ORDER IS THIS GUARD FIRST, THE PANIC SECOND — stated because an earlier
    /// draft of this note had it backwards, and the inverted version is exactly the
    /// reasoning that would justify deleting `is_opaque_free` as unreachable.
    /// `assert_fact_value` calls THIS function, and only a head that gets past it
    /// reaches `push_value_head_entry` and the panicking insert. So the degrade
    /// genuinely runs; what makes it unobservable today is that the panic follows it
    /// for the same heads, not that the panic precedes it.
    ///
    /// A `Value::Term` head never reaches here — [`Self::assert_fact_value`] routes
    /// it to [`Self::assert_fact`] first — but no carrier is special-cased: the
    /// fingerprint is total, so any `Opaque`-bearing head degrades to no-dedup (a
    /// MISS: stored, just not collapsed — never unsound) and everything else keys.
    fn value_fact_dedup_key(&self, head: &crate::eval::value::Value) -> Option<term_view::GoalKey> {
        let key = term_view::goal_fingerprint(self, head, &subst::Substitution::new());
        key.is_opaque_free().then_some(key)
    }

    /// Assert a fact `functor(pos…, named…)` from carrier-agnostic `Value`
    /// children, choosing the carrier once (WI-366). If every child is a ground
    /// `Value::Term`, the head is the hash-consed `Term::Fn` and routes to
    /// [`Self::assert_fact`] (dedup + structural sharing); if any child carries a
    /// `Value::Node` (a denoted value-in-type), the head is a `Value::Entity`
    /// value fact via [`Self::assert_fact_value`]. Collapses the
    /// build-Term-or-Entity choice the sort-relation producers (`SortAlias` /
    /// `SortRequiresInfo` / `SortProvidesInfo`) otherwise repeat.
    #[allow(clippy::too_many_arguments)]
    pub fn assert_fact_carrier(
        &mut self,
        functor: Symbol,
        pos: Vec<crate::eval::value::Value>,
        named: Vec<(Symbol, crate::eval::value::Value)>,
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
        label: ClauseLabel,
    ) -> RuleId {
        use crate::eval::value::Value;
        // One source of the carrier decision, shared with [`Self::reify`]: the
        // all-ground head rides as a hash-consed `Term::Fn` (dedup + sharing) and
        // a `Value::Node`-bearing one as a `Value::Entity` value fact. Routing on
        // the assembled carrier keeps the two paths from ever disagreeing.
        match self.fn_value(functor, pos, named) {
            Value::Term { id: term, .. } => {
                self.assert_fact(term, clause_kind, domain, meta, label)
            }
            head => self.assert_fact_value(head, clause_kind, domain, meta, label),
        }
    }

    // ── WI-630: loud invariant guard for loader-emitted *metadata* facts ──────
    //
    // `resolve()` candidate lookup is sort-blind — the discrimination tree keys
    // on structure, not on the fact's sort (CLAUDE.md Representation note) — so a
    // loader metadata fact whose head functor is a *user* entity/rule functor
    // silently unifies with every var-quantified query or constraint over that
    // functor. That was the WI-515 bug: the loader asserted `edge(from: <type>,
    // to: <type>)` (the entity's *own* functor) as an entity "schema fact", and
    // the self-referential constraint `no ?p -: edge(from: ?p, to: ?p)` matched
    // it (`?p = Node` in both slots), spuriously violated on self-loop-free data.
    // WI-515 removed that one fact; this seam enforces the invariant for the
    // *class* so a future emission cannot silently re-create the pollution.
    //
    // Every loader declaration-record emission (EntityInfo, SortInfo,
    // MemberInfo, DescriptionInfo, OperationInfo, OperationImpl, Implementation, ProofRecord,
    // Sort{Provides,Requires}Info, SortAlias) routes through these three seams.
    // The check is a **debug-only tripwire** (`cfg(debug_assertions)`): it fires
    // in dev/test builds if a head functor is not a recognized system-metadata
    // functor, and is compiled out entirely in release. This matches the ticket's
    // "load-time debug check" — the guard protects against a *loader-code*
    // mistake, never user input (user `fact` heads bypass this seam entirely), so
    // it is a development-time invariant, not a runtime validation. In release the
    // seams are thin pass-throughs to the plain `assert_fact*` methods.
    //
    // NOT routed here (correctly): user `fact` heads (`load_fact`), the
    // sort/namespace *existence* facts (head is the sort/namespace's own identity
    // — not a data predicate the user constrains), and the `eq(op(…), body)`
    // operation-definition equations (a *rule*, shielded from structural
    // var-queries by `BuiltinTag::SemEq` dispatch — WI-627).

    /// Functor symbol at the head of a term (`Fn` / `Ref` / `Ident`), or `None`
    /// for a non-functor head (`Var`, `Const`, …). One place for the extraction
    /// the metadata seams and [`Self::emit_entity_info`](crate::kb::load) share.
    pub(crate) fn head_functor(&self, tid: TermId) -> Option<Symbol> {
        match self.get_term(tid) {
            Term::Fn { functor, .. } => Some(*functor),
            Term::Ref(s) | Term::Ident(s) => Some(*s),
            _ => None,
        }
    }

    /// The head functor of goal `view` WHEN it is a concrete name the
    /// KB does not define — no rule or fact indexes it and no declaration of any
    /// kind (sort / entity constructor / operation / const / builtin) names it.
    /// `Some(sym)` is the caller's cue to refuse LOUDLY rather than hand
    /// it to resolution, which answers an undefined predicate with a silent empty
    /// set indistinguishable from a known functor that merely has no matching
    /// facts — reading as "no such fact" when the truth is "that name resolves to
    /// nothing" (WI-754).
    ///
    /// # The ONE head test, for both positions a goal is written in
    ///
    /// WI-1034: a rule BODY atom asks exactly this question and must get exactly
    /// this answer, so this is generic over [`TermView`] rather than taking a
    /// `TermId` — a query pattern rides as a hash-consed term, a rule body rides
    /// as `Rc<NodeOccurrence>` (`rule_body_nodes`), and the two must not grow two
    /// notions of "names nothing". It was `undefined_query_functor` while queries
    /// were its only caller; the `query` in the name is what would have decayed
    /// into a second copy for the loader. What legitimately DOES differ between
    /// the two callers is DESCENT, and that is why they have separate walks —
    /// see [`Self::undefined_rule_body_goals`].
    ///
    /// `None` is returned for the three cases that must NOT be refused:
    ///   * a head with no functor at all (`Var` / `Const` / `Bottom` — a bare
    ///     `?x` or a literal is a legitimate pattern the resolver answers empty);
    ///   * a functor that IS defined;
    ///   * a resolver SCOPING MARKER (`forall_in` / `some_in` / `forall_impl`
    ///     at arity 3, `__size_round_end` at arity 1) — the resolver recognises
    ///     these by their kernel SYMBOL and arity and skolemises / expands them in
    ///     place, so they carry no rule / fact / declaration yet are not unknown. A
    ///     bounded-quantifier query that evaluates to FALSE produces zero
    ///     solutions, and without this arm that empty result would be mis-refused
    ///     as an unknown functor (WI-027). A written marker NAME — `some_in(x)` at
    ///     any arity — is not that symbol and IS reported; the shared
    ///     [`crate::kb::resolve::is_scoping_marker`] predicate keeps the guard and
    ///     the resolver in lockstep.
    ///
    /// The `rules_by_functor` disjunct is load-bearing, not redundant with
    /// `kind_of`: a predicate defined PURELY by facts keeps an `Unresolved`
    /// functor (the loader interns undefined data names as-is), so `kind_of`
    /// alone would misread a fact-only predicate as unknown. Builtins are
    /// `Resolved` operations, so `kind_of` already covers them.
    ///
    /// This is NOT a substitute for actually resolving: a predicate reachable
    /// only through a rule body (an arity-0 proposition) can resolve to a
    /// solution while sitting in neither table, so the CLI resolves FIRST and
    /// consults this only to explain a genuinely empty result — never to refuse
    /// before resolution (WI-754). Every caller that REFUSES on this pairs it with
    /// the discrimination-tree backstop (`browse_program_clauses_matching`), which
    /// is what clears that case.
    pub fn undefined_functor<V: term_view::TermView>(&self, view: &V) -> Option<Symbol> {
        let (sym, pos_arity) = self.goal_head_sym_arity(view)?;
        if crate::kb::resolve::is_scoping_marker(self, sym, pos_arity) {
            return None;
        }
        self.symbol_declares_nothing(sym).then_some(sym)
    }

    /// Is NOTHING declared under `sym` — no `kind_of` role (sort, entity, operation,
    /// const, param, field, …) and no clause indexed by it?
    ///
    /// WI-20260901-92VA4 — extracted from [`Self::undefined_functor`], which is still its
    /// only other caller, so the two cannot disagree about what "declared" means. The
    /// second caller is the operation-body `UnknownApplyFunctor` diagnostic, which appends
    /// the "nothing is declared under that name" census ONLY when this holds: that variant
    /// fires on a WIDER condition than this one (its own doc: "neither a known operation, a
    /// constructor, nor a var-bound arrow type"), so an applied sort `S(1)` or an applied
    /// parameter `n(1)` reaches it with the name perfectly well declared. Saying the census
    /// there would be a false sentence about a name the author can see three lines up —
    /// found by `/code-review`, which drove both.
    ///
    /// Takes a SYMBOL, where `undefined_functor` takes a goal view: the head read
    /// (`goal_head_sym_arity`) and the scoping-marker exemption belong to the goal
    /// question and not to this one.
    pub fn symbol_declares_nothing(&self, sym: Symbol) -> bool {
        self.kinds(sym).is_empty() && self.rules_by_functor_iter(sym).next().is_none()
    }

    /// WI-999 — is the name a NAMESPACE and nothing else? Then a declaration taking it is not
    /// a capture 059 R4 clause 3 governs (amended, WI-999), a rule head reaching it holds no
    /// clause of it (`load::rule_head_ladder_answer`), and it is no goal
    /// ([`Self::namespace_goals`]) — WI-20261029-50361.
    ///
    /// A namespace denotes no value and no type: it can appear only as the head of a
    /// QUALIFIED PATH, so it has no answer for a body to silently get a different one
    /// of. What a capture does to it is break or re-point the path, and MEASURED that
    /// belongs to the dotted ladder rather than to the declaration:
    ///
    /// | written | before WI-1075 | now |
    /// |---|---|---|
    /// | `namespace outer { namespace inner { operation g; sort Box { … inner.g(…) } } }` | resolves to `outer.inner.g` | unchanged |
    /// | + a member `Box.inner` | **loud** `unknown functor` | unchanged |
    /// | + a member `Box.inner`, and a TOP-LEVEL `namespace inner` also exists | loads clean, silently calling the TOP-LEVEL `inner.g` | **loud** — `..inner.g` is how the top-level one is asked for |
    ///
    /// The third row was `load::dotted_absolute` recovering a shadowed head at the bare global
    /// twin, on the strength of a spelling that also meant "resolve me relatively". WI-1075
    /// gave the absolute reading its own spelling and made a bare path purely relative, so
    /// the exclusion above no longer rests on the hazard being rare: with no way to write
    /// the re-rooting, capturing a namespace name can neither break a path silently nor
    /// re-point one. Refusing the declaration would in any case have closed one route into
    /// a defect reachable without any declaration at all — a `let` binder or a labelled
    /// rule shadows a head just as well.
    ///
    /// `has_kind`, not `kind_of`, and the value/type kinds are named rather than
    /// negated: `namespace X` beside `sort X` is ONE symbol carrying both categories
    /// (WI-926/956), and that one IS a type — 059 R2's own secondary-entry shape.
    pub fn is_namespace_only(&self, sym: Symbol) -> bool {
        use crate::intern::SymbolKind;
        self.has_kind(sym, SymbolKind::Namespace)
            && ![
                SymbolKind::Sort,
                SymbolKind::Entity,
                SymbolKind::Operation,
                SymbolKind::Const,
            ]
            .iter()
            .any(|&k| self.has_kind(sym, k))
    }

    /// Every namespace `view` writes AS A GOAL (WI-20261029-50361, kernel-language.md
    /// §5.3): its head, and every goal it proves at any depth — a disjunction's branches
    /// and a quantifier's body too, which the undefined-name walks leave to resolution
    /// because such a branch may fail while its sibling holds. A namespace's never fails:
    /// MEASURED before, `rule q :- zed` inside `namespace probe.zed` and the query
    /// `anthill.prelude` each answered `true`, through the clause a namespace declaration
    /// files under its own name. A discharge's hypotheses are not proved goals and are not
    /// read ([`Self::goal_arg_views`]). `out` dedups.
    pub fn namespace_goals<V: term_view::TermView>(&self, view: &V) -> SmallVec<[Symbol; 4]> {
        let mut out = SmallVec::new();
        self.collect_namespace_goals(view, &mut out);
        out
    }

    fn collect_namespace_goals<V: term_view::TermView>(
        &self,
        view: &V,
        out: &mut SmallVec<[Symbol; 4]>,
    ) {
        if let Some((sym, _)) = self.goal_head_sym_arity(view) {
            if self.is_namespace_only(sym) && !out.contains(&sym) {
                out.push(sym);
            }
        }
        for child in self.goal_arg_views(view) {
            self.collect_namespace_goals(&child, out);
        }
    }

    /// The `(functor symbol, positional arity)` of a GOAL's head, or `None` for a head
    /// with no functor at all (`Var` / `Const` / `Bottom` — a bare `?x` or a literal).
    ///
    /// The one head read for every goal question the KB asks — [`Self::undefined_functor`]
    /// asks "does this name exist", the rule-body walk asks "is this a connective, and
    /// what are its goal children". `ViewHead::functor_sym` is NOT that read: it answers
    /// for `Functor` and `Ref` and NOT for `Ident`, so a BARE UNRESOLVED name — precisely
    /// the shape a rule-body goal that names nothing arrives in — reads as functor-less
    /// through it. That divergence is not hypothetical: the `forall_impl` hypothesis scan
    /// was written on `functor_sym` and silently found no hypotheses, because every
    /// antecedent it was looking for is an `Ident`.
    ///
    /// One behaviour differs from the `Term`-shape read this replaced
    /// (`head_functor` + the retired `head_pos_arity`): a `Term::ParseAux` used to
    /// answer `None` here and now PANICS inside `TermView::head`. That is the
    /// codebase's own stated invariant, not a new exposure — the loader strips
    /// `ParseAux` before allocation (`kb/term.rs`), and both `TermId` views already
    /// assert it, as does `browse_program_clauses_matching`, which every refusing
    /// caller runs over the same term one line later.
    fn goal_head_sym_arity<V: term_view::TermView>(&self, view: &V) -> Option<(Symbol, usize)> {
        match term_view::TermView::head(view, self) {
            term_view::ViewHead::Functor {
                functor: s,
                pos_arity,
                ..
            } => Some((s, pos_arity)),
            // An UNRESOLVED bare name. The resolved spelling (`Ref`) heads as a
            // nullary `Functor` through the arm above since WI-20260902-CZJ2N.
            term_view::ViewHead::Ident(s) => Some((s, 0)),
            _ => None,
        }
    }

    /// Every concrete functor in query pattern `view` that the KB does not define
    /// AND that sits in a position COMMITTED to its truth — the top-level goal, or
    /// anywhere inside a `not` — so refusing it is correct (WI-863). Generalises
    /// [`Self::undefined_functor`] (head only) to catch a nested undefined
    /// predicate whose emptiness NAF would otherwise launder into a WRONG answer:
    /// `not(P)` over an undefined `P` resolves the inner goal to a complete-empty
    /// search, and NAF flips that to a confident `true`, asserting a negation for
    /// a name that does not exist — directly, or a connective deep, `not(P | q)`.
    ///
    /// The walk enters negation scope through `not`, and once inside descends
    /// through every goal connective — a nested `not`, the surface `or` / `and`,
    /// `push_choice`, a bounded quantifier's body — collecting each undefined
    /// functor. It deliberately does NOT descend into a BARE (un-negated)
    /// disjunction or quantifier: an `or` / `push_choice` branch may fail while its
    /// sibling succeeds, and a quantifier body over a possibly-empty collection may
    /// never run, so an undefined name there does not corrupt the (correct) answer
    /// and refusing it would reject a valid query (`push_choice(base(1), absent)`
    /// answers `true`; `forall ?x in []: absent(?x)` is vacuously `true`). `not` is
    /// the one goal context where an undefined functor NECESSARILY falsifies its
    /// negand, so it is the one whose branches are always followed.
    ///
    /// # That tolerance is ABOUT ABSENCE, and does not transfer to an AMBIGUITY
    ///
    /// WI-917 asked whether an AMBIGUOUS name in one of the tolerated positions is
    /// tolerated for the same reason. It is not, and the reason above is what rules
    /// it out: it turns on the branch having no answers to lose. An absent name
    /// genuinely has none, so leaving it to resolution costs nothing. A CONTESTED
    /// name has answers under EITHER reading, and the bare intern the pattern binds
    /// it to (WI-476) has none — so tolerating one silently DROPS solutions, which
    /// is exactly the corruption this paragraph promises does not happen. Measured
    /// on the `wi917` CLI fixture, where `contested917` is a rule in two imported
    /// namespaces and each reading answers one row: `push_choice(never917(),
    /// contested917(?v))` printed that row under either import ALONE, and `no
    /// solutions`, exit 0, no diagnostic, under both.
    ///
    /// So an ambiguity is refused wherever it is written, by the separate
    /// [`Self::ambiguous_query_names`] walk. The two questions stay separate
    /// functions because they have opposite descent rules for one reason: this walk
    /// asks what the SEARCH commits to, and an ambiguity is a defect of the TEXT.
    ///
    /// A DATA slot — a constructor argument, `Widget(id: absent(42))` — is never a
    /// goal and is never walked. Each candidate keeps the head-only exemptions
    /// (scoping marker skipped, defined functor skipped) plus the per-node
    /// discrimination-tree backstop (`browse_program_clauses_matching`, as the
    /// CLI's `report_if_unknown_functor` does for the head): an arity-0
    /// proposition reachable only through a rule body sits in no functor table yet
    /// IS declared, so the tree clears it and resolve-first's known-and-false
    /// results still answer. `ho_apply` (applies a possibly-unbound predicate variable)
    /// is not walked. Neither is `forall_impl` — WI-1046 corrected the reason: the
    /// nested-implication form IS a query surface form (`grammar.js`'s
    /// `_non_name_atom_term`), so "not a `query` surface form" was wrong; what keeps it
    /// out is that its antecedents DECLARE the predicates its consequent proves, and
    /// this walk has no rule to collect those hypotheses from.
    pub fn undefined_query_goal_functors<V: term_view::TermView>(
        &self,
        view: &V,
    ) -> SmallVec<[Symbol; 4]> {
        let mut out = SmallVec::new();
        // The top-level goal commits to its head (WI-754); `under_not` starts
        // false and turns true the moment the walk steps through a `not`.
        self.collect_undefined_goal_functors(view, false, &mut out);
        out
    }

    /// [`Self::undefined_query_goal_functors`] for a goal that is only ever read negated —
    /// an effect guard, which a call refutes by proving `not(G)`. Every branch is followed,
    /// as inside a `not`: a goal that names nothing in one branch of `p(d) | q(d)` makes
    /// the negation provable wherever the other is refuted.
    pub fn undefined_negated_goal_functors<V: term_view::TermView>(
        &self,
        view: &V,
    ) -> SmallVec<[Symbol; 4]> {
        let mut out = SmallVec::new();
        self.collect_undefined_goal_functors(view, true, &mut out);
        out
    }

    /// Recursive worker for [`Self::undefined_query_goal_functors`]. Every node the
    /// walk reaches is in a committed position, so its head is always checked; the
    /// gating is on DESCENT — a bare connective (`under_not` false and head not
    /// `not`) is left to resolution and never entered. `out` dedups. Terminates
    /// because a term / occurrence tree is acyclic and every goal child is a strict
    /// subterm.
    fn collect_undefined_goal_functors<V: term_view::TermView>(
        &self,
        view: &V,
        under_not: bool,
        out: &mut SmallVec<[Symbol; 4]>,
    ) {
        if let Some(sym) = self.undefined_functor(view) {
            // Discrim backstop, per node — an arity-0 proposition reachable only
            // through a rule body is in no functor table but matches the tree.
            // Ord cheap-check first: skip the tree walk for a name already
            // recorded from a sibling branch.
            if !out.contains(&sym) && self.browse_program_clauses_matching(view).is_empty() {
                out.push(sym);
            }
        }
        // Follow goal branches only inside a negation: `not` opens the scope, and
        // once open every connective within it is followed. A bare disjunction /
        // quantifier is left to resolution (see the type-level doc).
        //
        // …EXCEPT a hereditary-Harrop DISCHARGE, which this walk does not enter at all.
        // Its consequent is a goal slot and `goal_arg_slots` says so truthfully — but a
        // discharge INTRODUCES its antecedents as hypotheses, and a predicate that
        // exists only as a hypothesis carries no clause anywhere, so walking in here
        // would refuse `not((forall(?h), hyp(?h) -: hyp(?h)))` on a name the pattern
        // itself declares. The rule-body walk has an exemption for exactly that
        // (`assumed_body_functors`); a query pattern has no rule to collect hypotheses
        // from, so the policy here is not to enter. MEASURED: without this the query
        // above reported `hyp` as an unknown functor. The DESCENT POLICY is the
        // caller's — the shared table only says which slots are goals.
        let entering_not = self.is_negation_functor(view);
        if (under_not || entering_not) && !self.is_discharge_functor(view) {
            for child in self.goal_arg_views(view) {
                self.collect_undefined_goal_functors(&child, true, out);
            }
        } else if self
            .goal_head_sym_arity(view)
            .is_some_and(|(f, arity)| self.is_goal_conjunction(f, arity))
        {
            // A conjunct is as committed as its conjunction ([`Self::is_goal_conjunction`]):
            // a query pattern a typed variable wraps in its type's goals is still committed
            // to the pattern's own head.
            for child in self.goal_arg_views(view) {
                self.collect_undefined_goal_functors(&child, under_not, out);
            }
        }
    }

    /// WI-917: every functor in query pattern `view` whose name the citing scope
    /// `scope` resolves to TWO OR MORE symbols — the pattern position's half of
    /// the load error a reference gets, and the answer to the tolerance question
    /// stated at [`Self::undefined_query_goal_functors`].
    ///
    /// A contested name arrives here as the WI-476 bare intern: the pattern position
    /// has no error channel, so `load::resolve_query_name` gives an ambiguity and an
    /// absence the SAME term (a symbol that heads no clause) and leaves the DIAGNOSIS
    /// to the caller. Re-reading the ladder at `scope` is what tells them apart —
    /// the same re-read the CLI's head reporter does, here extended to every node.
    ///
    /// EVERY node: a bare disjunction branch, a quantifier body, a data slot — the
    /// positions WI-863 leaves to resolution. Where a name sits decides what an
    /// ABSENT one costs, and nothing about what a contested one costs. The data slot
    /// is where the two diverge most sharply: an absent data name's bare intern is
    /// what the FACT's loader produced too, so pattern and fact match; a contested
    /// one's matches neither reading.
    pub fn ambiguous_query_names<V: term_view::TermView>(
        &self,
        view: &V,
        scope: ScopeId,
    ) -> SmallVec<[Symbol; 4]> {
        let mut out = SmallVec::new();
        self.collect_ambiguous_query_names(view, scope, &mut out);
        out
    }

    /// Recursive worker for [`Self::ambiguous_query_names`]. Descent is
    /// unconditional ([`Self::structural_child_views`] — positional and named args
    /// alike), so unlike [`Self::collect_undefined_goal_functors`] there is no gate to
    /// thread. `out` dedups. Terminates because a term / occurrence tree is acyclic and
    /// every child is a strict subterm.
    fn collect_ambiguous_query_names<V: term_view::TermView>(
        &self,
        view: &V,
        scope: ScopeId,
        out: &mut SmallVec<[Symbol; 4]>,
    ) {
        // The SAME candidate test as the undefined walk — a scoping marker and a
        // defined functor are dropped by `undefined_functor`, and the
        // discrimination-tree backstop clears an arity-0 proposition that is declared
        // but sits in no functor table — so the two refusals cannot disagree about
        // which symbols are even askable. Ord ladder-read first: an ambiguity is
        // rare and the tree walk is the expensive half.
        if let Some(sym) = self.undefined_functor(view) {
            let ambiguous = matches!(
                load::resolve_name_in_kb(self, self.local_name_of(sym), scope),
                ResolveResult::Ambiguous(..)
            );
            if ambiguous
                && !out.contains(&sym)
                && self.browse_program_clauses_matching(view).is_empty()
            {
                out.push(sym);
            }
        }
        for child in self.structural_child_views(view) {
            self.collect_ambiguous_query_names(&child, scope, out);
        }
    }

    /// WI-1044 — every SPEC-OP CALL in query pattern `view` whose carrier has two or
    /// more suppliers (058 §4.9), rendered as the shared refusal sentence.
    ///
    /// ## Why a query needs its own face of a refusal that already exists
    ///
    /// A supplier tie is refused where the CALL is: at LOAD for a rule body or an
    /// operation body (WI-1012/WI-1026/WI-1043, which hold the span), and at the CALL
    /// for eval ([`crate::eval::EvalError::AmbiguousSpecOpDispatch`]). A top-level
    /// query is written in NEITHER — it belongs to no rule, so no load pass ever sees
    /// it, and it is decided by the resolver, which has no diagnostic channel at all.
    /// MEASURED before this existed, on the WI-1026 two-supplier fixture with the
    /// `probe` operation and the rule both removed so nothing else could catch it: the
    /// program loaded clean and `Desc.describe(leaf(), ?r)` answered `Int(1)` — the
    /// spec's DEFAULT, definite, with two rival implementations in the program and the
    /// load refusal simply never reached.
    ///
    /// A query's load moment is the moment it is CONVERTED, which is where the caller
    /// asks this — the same "ahead of the run" placement, and for the same reason, as
    /// [`Self::ambiguous_query_names`]: a call with two suppliers has no single reading
    /// for the run to be an answer TO. (An undefined functor waits for resolution
    /// instead, per WI-754, because resolution can still succeed.)
    ///
    /// ## What it asks, and with what
    ///
    /// [`crate::eval::eval::spec_op_dispatch_by_value`] — the SAME owner eval's step-3
    /// override and the resolver's unstamped-call classification read, over the query's
    /// own argument terms as `Value`s. So a query cannot be refused where the
    /// interpreter would answer, or answered where the interpreter would refuse.
    /// Both spec-op halves are asked, each with the supplier reader its own site uses:
    /// [`typing::carrier_override_suppliers`] for a DEFAULTED op (runnable-only) and
    /// [`typing::spec_op_suppliers_for_carrier`] for a BODY-LESS one (unfiltered,
    /// because its ≥2 arm is a coherence question that must not vary with the host
    /// backend). [`typing::spec_op_call_parent`] is the union gate, so the population
    /// admitted here is exactly the population the rule-body walk admits.
    ///
    /// ## Descent
    ///
    /// EVERY node, like [`Self::ambiguous_query_names`] and for its reason: where a
    /// call sits decides what an ABSENT name costs and says nothing about what an
    /// unreadable one costs. A tie in a tolerated position (a bare disjunction branch,
    /// a quantifier body) still has no single reading.
    ///
    /// A carrier the arguments do not determine — an unbound receiver, a variable —
    /// yields no verdict here and is left to the resolver, which declines to reduce
    /// such a call once the search binds it. That is the residue: a tie first seen
    /// mid-search is silent, because there is no moment left to be loud at. It is
    /// narrower than what this closes (a query naming its receiver, which is what a
    /// pattern query is), and it is the same open half WI-938's feedback records for
    /// "make an unreduced call DELAY rather than answer nothing".
    pub fn ambiguous_query_dispatch<V: term_view::TermView>(&self, view: &V) -> Vec<String> {
        let mut out = Vec::new();
        self.collect_ambiguous_query_dispatch(view, &mut out);
        out
    }

    /// Recursive worker for [`Self::ambiguous_query_dispatch`]. Terminates because a
    /// term / occurrence tree is acyclic.
    fn collect_ambiguous_query_dispatch<V: term_view::TermView>(
        &self,
        view: &V,
        out: &mut Vec<String>,
    ) {
        use crate::eval::eval::{spec_op_dispatch_by_value, ValueDirectedDispatch};
        // WI-20260904-J0RM4 — the head read is `ViewHead::Functor`, where this used to
        // match `Term::Fn`. That admits a NULLARY head (a bare `Ref`) the `Fn` match did
        // not, and the widening is inert: an argument-less head gives
        // `spec_call_runtime_carrier` no value to classify, so it returns `None` and the
        // verdict is `NoSupplier` before any supplier is read. Left as the plain head
        // read rather than narrowed to "has arguments", because that narrowing would
        // EXCLUDE the one 0-argument application the term carrier does keep
        // (`Fn{S, [], []}` for a `Sort`-kind name, which `nullary_canon` does not fold)
        // — a distinction that measures nothing here in either direction.
        if let term_view::ViewHead::Functor {
            functor,
            pos_arity,
            ..
        } = term_view::TermView::head(view, self)
        {
            // The union gate first — a name split plus an `OperationInfo` probe, so an
            // ordinary predicate or constructor leaves before any argument is read.
            if typing::spec_op_call_parent(self, functor).is_some() {
                // The op's arg places in DECLARATION order, which is what the carrier
                // classification INDEXES POSITIONALLY.
                //
                // NAMED BINDING FIRST, then the positional at that place — the reverse
                // of `reduce_op_value`'s read, and it is not a second rule: the two
                // orders can disagree only on a term carrying BOTH a positional at place
                // `i` and a named binding for place `i`, which is a duplicate binding
                // and refused at load. The order matters here and not there because this
                // walk sees the GOAL `f(a₁…aₙ, ?r)`, one positional longer than the call
                // `reduce_op_value` runs, so a positional-first read of a partly-named
                // goal would take the RESULT COLUMN for an argument.
                //
                // A STATED LIMIT, MEASURED rather than assumed: a label written in a
                // QUERY PATTERN does not intern to the operation's arg-place symbol
                // (driven — `Desc.describe(x: leaf(), ?r)` yields a named key that is a
                // different `Symbol` from the `x` place), so the named leg does not fire
                // for that spelling and the walk falls back to the positional, reads
                // `?r`, and reports no carrier. That is a MISS and never a wrong verdict.
                // It is left rather than closed because closing it means comparing labels
                // by NAME, which this tree deliberately does not do (§8.6: identity is by
                // resolved symbol) — and because the goal in question cannot answer under
                // any verdict: WI-938's functional-relation hook requires `named_arity:
                // 0`, so a named-arg goal never becomes a call. `TermView::named_arg`,
                // which the fold reads through, compares by symbol identically, so this
                // is the tree's existing rule and not a gap introduced here.
                //
                // ALL-OR-NOTHING, and that is not defensiveness either: skipping a place
                // the pattern does not fill would SHIFT every later argument down one,
                // so `self_receiver_param_index(1)` would read place 2's value. A
                // pattern that does not fill every declared place names no carrier here
                // and is left to resolution.
                let places = self.symbols.arg_places(functor).to_vec();
                let args: Option<Vec<crate::eval::value::Value>> = places
                    .iter()
                    .enumerate()
                    .map(|(i, p)| {
                        // WI-20260904-J0RM4: read through `TermView`, so a query
                        // pattern on the transient occurrence carrier is classified
                        // by exactly the arguments its hash-consed twin would be.
                        // `named_arg` compares by SYMBOL, which is the same
                        // comparison the `named_args.iter().find` it replaces made.
                        view.named_arg(self, *p)
                            .or_else(|| (i < pos_arity).then(|| view.pos_arg(self, i)).flatten())
                            .map(|c| c.to_value())
                    })
                    .collect();
                // Which supplier set counts is the half the op belongs to — the same
                // split `check_apply_iter` makes between its WI-444 block and its
                // WI-210 block.
                let readers: crate::eval::eval::SupplierReader =
                    if typing::defaulted_spec_op_parent(self, functor).is_some() {
                        typing::carrier_override_suppliers
                    } else {
                        typing::spec_op_suppliers_for_carrier
                    };
                if let Some(args) = args {
                    if let ValueDirectedDispatch::Tie {
                        carrier,
                        candidates,
                    } = spec_op_dispatch_by_value(self, functor, &args, readers)
                    {
                        let op_qn = self.qualified_name_of(functor).to_string();
                        out.push(typing::ambiguous_spec_op_dispatch_message(
                            &op_qn,
                            self.qualified_name_of(carrier),
                            &typing::render_suppliers(
                                self,
                                &candidates,
                                typing::short_name_of(&op_qn),
                            ),
                            typing::supplier_tie_repair(self, functor, &candidates),
                            None,
                        ));
                    }
                }
            }
        }
        for child in self.structural_child_views(view) {
            self.collect_ambiguous_query_dispatch(&child, out);
        }
    }

    /// True iff `view`'s head is a hereditary-Harrop DISCHARGE (`forall_impl`) — the one
    /// goal connective [`Self::collect_undefined_goal_functors`] never enters, because
    /// its antecedents DECLARE the predicates its consequent proves (WI-1046).
    fn is_discharge_functor<V: term_view::TermView>(&self, view: &V) -> bool {
        matches!(self.goal_head_sym_arity(view),
                 Some((f, n)) if self.builtin_of(f) == Some(BuiltinTag::ForallImpl)
                     && crate::kb::resolve::is_scoping_marker(self, f, n))
    }

    /// True iff `view`'s head is the negation builtin `not` — the one goal connective
    /// the walk always enters (WI-863).
    ///
    /// Both read the head through [`Self::goal_head_sym_arity`], not
    /// `ViewHead::functor_sym`: that answers for a `Functor` head and NOT for an `Ident`,
    /// and an unresolved bare name is exactly the shape a goal naming nothing arrives in
    /// (the divergence recorded at `goal_head_sym_arity`).
    fn is_negation_functor<V: term_view::TermView>(&self, view: &V) -> bool {
        matches!(self.goal_head_sym_arity(view),
                 Some((f, _)) if self.builtin_of(f) == Some(BuiltinTag::Not))
    }

    /// The children of `view` the resolver evaluates as GOALS — empty for a
    /// plain predicate or data constructor (whose arguments are data, not goals).
    /// The goal connectives: `not`'s negand, the two branches of `push_choice` and
    /// of the surface `or` / `and`, and a bounded quantifier's `tuple(...)` body.
    /// Read for DESCENT only; whether these are followed is gated on negation scope
    /// by [`Self::collect_undefined_goal_functors`].
    fn goal_arg_views<'a, V: term_view::TermView>(
        &'a self,
        view: &'a V,
    ) -> Vec<term_view::ViewItem<'a>> {
        let term_view::ViewHead::Functor {
            functor,
            pos_arity,
            ..
        } = term_view::TermView::head(view, self)
        else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for slot in self.goal_arg_slots(functor, pos_arity) {
            let Some(child) = view.pos_arg(self, slot.index) else {
                continue;
            };
            if slot.tuple_wrapped {
                out.extend(self.tuple_goal_views(child));
            } else {
                out.push(child);
            }
        }
        out
    }

    /// The STRUCTURAL children of `view` — every positional then every named arg, on
    /// whatever carrier it rides. The carrier-neutral peer of `Term::subterms`, for the
    /// two query walks whose descent is unconditional
    /// ([`Self::collect_ambiguous_query_names`], [`Self::collect_ambiguous_query_dispatch`]).
    ///
    /// WI-20260904-J0RM4 — a query pattern is no longer a `TermId`, so `get_term(tid)`
    /// is not available to these walks. Positional arity comes off the HEAD (which every
    /// carrier reports) rather than off a `Term::Fn` match, and the named keys off
    /// `named_keys`, which is the same canonical order the discrimination tree walks.
    fn structural_child_views<'a, V: term_view::TermView>(
        &'a self,
        view: &'a V,
    ) -> Vec<term_view::ViewItem<'a>> {
        let mut out = Vec::new();
        if let term_view::ViewHead::Functor { pos_arity, .. } =
            term_view::TermView::head(view, self)
        {
            for i in 0..pos_arity {
                if let Some(c) = view.pos_arg(self, i) {
                    out.push(c);
                }
            }
        }
        for key in view.named_keys(self) {
            if let Some(c) = view.named_arg(self, key) {
                out.push(c);
            }
        }
        out
    }

    /// The POSITIONAL slots of `functor` the resolver evaluates as GOALS TO PROVE — the
    /// [`SlotReading::Proved`] rows of [`Self::goal_slot_readings`], and nothing else.
    /// Empty for a plain predicate or a data constructor, which is what keeps
    /// `Widget(id: absent(42))` out of every goal walk.
    ///
    /// Three readers, deliberately: the query-pattern walk ([`Self::goal_arg_views`],
    /// WI-863), the rule-body walk ([`Self::body_goal_children`], WI-1034), and the
    /// LOADER's position-directed boolean routing (WI-1046,
    /// `Loader::build_body_atom_occurrence_inner`) — which needs the answer while it is
    /// still BUILDING the body, so it cannot ask either walk. Three hand-written copies
    /// of "which arguments are goals" is how the WI-1034 review found `and` listed as a
    /// conjunction in two of them and nowhere else; the DESCENT POLICY stays with each
    /// caller (a query walk gates on negation scope, the loader does not), only the
    /// recognition is shared.
    ///
    /// The FILTER is the contract: all three refuse or descend on what they find here,
    /// and a discharge's ANTECEDENTS must not be refused (a hypothesis declares its own
    /// predicate) nor its BINDERS descended into. Those two readings joined the table
    /// under WI-1058 and are visible only through [`Self::goal_slot_readings`].
    pub(crate) fn goal_arg_slots(
        &self,
        functor: Symbol,
        pos_arity: usize,
    ) -> SmallVec<[GoalSlot; 2]> {
        self.goal_slot_readings(functor, pos_arity)
            .into_iter()
            .filter(|s| s.reading == SlotReading::Proved)
            .collect()
    }

    /// THE ONE TABLE of which POSITIONAL slots of `functor` the resolver reads as
    /// something other than DATA, what it reads each as ([`SlotReading`]), and whether
    /// the slot holds a `tuple(…)` conjunction WRAPPER rather than a single item. Empty
    /// for a plain predicate or a data constructor.
    ///
    /// Recognised by SYMBOL throughout: the two goal connectives (`anthill.kernel.or` /
    /// `.and`, kernel RULES that `builtin_of` misses — see [`Self::is_goal_connective`])
    /// by their kernel declarations, everything else by builtin tag.
    ///
    /// NEVER BY SHORT NAME, which a USER's own predicate answers. WI-20260826-XED22 moved
    /// the connectives off the name match; WI-20260827-J03AT moved the quantifier markers,
    /// which first needed an identity to compare against — they were minted
    /// `intern("forall_impl")`, a bare symbol the scope of a namespace declaring its own
    /// `forall_impl` captured. They carry kernel addresses now
    /// ([`crate::parse::desugar_target::FORALL_IMPL`] and its peers) and the tags
    /// bootstrap registers on them. MEASURED before: a user `rule forall_impl(?x)` beside
    /// `forall_impl(a, b, c)` answered one bogus `?x = ?_` where the identical program
    /// with the head renamed `zzz` was a load error.
    /// `and` IS HERE, and this doc said the opposite until WI-20260825-P9Y67 — it read
    /// "`and` is deliberately ABSENT: no kernel rule defines it, there is no
    /// `BuiltinTag::And`, and `a & b` lowers to `anthill.prelude.Bool.and` … WI-1046
    /// refuses it at a goal position", while the arm below has been `("or" | "and", 2)`
    /// since WI-20260822-J38JE. That ticket added `kernel.and` over the `push_and`
    /// primitive and retired the refusal, so all three clauses of the old sentence are
    /// false and the one an editor would act on — "refuses it" — is the furthest from
    /// the code. Left standing it sends the next reader to the wrong conclusion at the
    /// table that DECIDES the reading. Found by `/code-review`.
    /// EVERY arm is gated on `pos_arity` as well: a connective is one because of its
    /// symbol AND its shape. The arities are the connectives' own — `or/2` is
    /// `kernel.anthill:48`, the markers are `/3` exactly as
    /// [`crate::kb::resolve::is_scoping_marker`] has them, and the two builtins are at
    /// their declared arities — so a kernel name written at another arity is not read as
    /// the connective here and not expanded by the resolver either.
    ///
    /// WI-1058 added the two non-`Proved` readings, and each replaced a copy that had
    /// already drifted or was missing outright: the discharge's ANTECEDENT slot was
    /// hand-read in [`Self::assumed_body_functors`] off its own
    /// `local_name_of(f) == "forall_impl"` test, and its BINDER slot was described in no
    /// table at all — so the typer's rule-body walk read `tuple(?f₁, …, ?fₙ)` as a call
    /// on an undefined functor. Both now come from here, so a fourth connective is added
    /// in ONE place.
    pub(crate) fn goal_slot_readings(
        &self,
        functor: Symbol,
        pos_arity: usize,
    ) -> SmallVec<[GoalSlot; 3]> {
        let slot = |index, tuple_wrapped, reading| GoalSlot {
            index,
            tuple_wrapped,
            reading,
        };
        // The kernel disjunction RULE (`a | b` lowers to `or(a, b)`, `kernel.anthill:48`),
        // so `builtin_of` would miss it — and its conjunctive PEER, added with `push_and`
        // (WI-20260822-J38JE). Both are rules over a primitive, so both are asked here
        // rather than in the `builtin_of` table below.
        //
        // BY SYMBOL, not by short name (WI-20260826-XED22). This arm read
        // `("or" | "and", 2)` off `local_name_of`, which a USER's own `or` answers — so a
        // local arity-1 `or` was read as the connective at arity 2 and its ARGUMENTS were
        // classified as goals, which skipped the wrong-arity refusal an identically-shaped
        // `zz` already got. See `is_goal_connective`.
        if self.is_goal_connective(functor, pos_arity) {
            return SmallVec::from_slice(&[
                slot(0, false, SlotReading::Proved),
                slot(1, false, SlotReading::Proved),
            ]);
        }
        match (self.builtin_of(functor), pos_arity) {
            // A bounded quantifier binds ONE variable (arg 0, unwrapped) over a
            // COLLECTION (arg 1 — ordinary data, so no row) and evaluates a `tuple(…)`
            // of goals at arg 2 (the loader always wraps it; `resolve::unwrap_tuple_args`
            // reads the same shape). Arity 3 is `is_scoping_marker`'s, so the two cannot
            // disagree.
            (Some(BuiltinTag::ForallIn | BuiltinTag::SomeIn), 3) => SmallVec::from_slice(&[
                slot(0, false, SlotReading::Binders),
                slot(2, true, SlotReading::Proved),
            ]),
            // A hereditary-Harrop discharge: `forall_impl(tuple(binders),
            // tuple(antecedents), tuple(consequent))` — all three wrapped, and all three
            // read differently (`parse/convert.rs`'s lowering builds exactly this, as
            // does the loader's synthesized `<Sort>.induction`).
            (Some(BuiltinTag::ForallImpl), 3) => SmallVec::from_slice(&[
                slot(0, true, SlotReading::Binders),
                slot(1, true, SlotReading::Assumed),
                slot(2, true, SlotReading::Proved),
            ]),
            (Some(BuiltinTag::Not), 1) => {
                SmallVec::from_elem(slot(0, false, SlotReading::Proved), 1)
            }
            (Some(BuiltinTag::PushChoice) | Some(BuiltinTag::PushAnd), 2) => {
                SmallVec::from_slice(&[
                    slot(0, false, SlotReading::Proved),
                    slot(1, false, SlotReading::Proved),
                ])
            }
            // WI-20261121-G8E02 — `SLDProof.of(goal, ?p)`: the goal is a goal, read and checked
            // as one, never computed as a value; the proof after it is data.
            (Some(BuiltinTag::SldProofOf), 2) => {
                SmallVec::from_elem(slot(0, false, SlotReading::Proved), 1)
            }
            // A goal riding in its citation marker (WI-20261102-ATVC1): the goal is proved,
            // the relation and the dictionaries after it are data.
            (Some(BuiltinTag::WithinRequirements), n) if n >= 2 => {
                SmallVec::from_elem(slot(0, false, SlotReading::Proved), 1)
            }
            _ => SmallVec::new(),
        }
    }

    /// Components of a bounded-quantifier body `tid`: the positional args of its
    /// `tuple(...)` wrapper. A body that is not a tuple is treated as a single
    /// goal (the loader wraps every body, so this is defensive) — returned as-is
    /// rather than dropped, so no goal escapes the walk (loud over silent).
    fn tuple_goal_views<'a>(
        &'a self,
        item: term_view::ViewItem<'a>,
    ) -> Vec<term_view::ViewItem<'a>> {
        if let term_view::ViewHead::Functor {
            functor: f,
            pos_arity,
            ..
        } = term_view::TermView::head(&item, self)
        {
            // WI-20260904-J0RM4 — the head read widens exactly as its siblings do, and
            // here the widening is VISIBLE rather than inert, so it is stated: a nullary
            // `Ref(tuple)` matched `_ => [tid]` under the old `Term::Fn`-only test and
            // now takes this arm and answers `[]`. That is the better answer — an empty
            // quantifier body has no goals to walk, where the old reading handed the
            // wrapper itself back as a goal — and it is unreachable from a loader that
            // always wraps a body, which is why the arm below still calls itself
            // defensive.
            if self.local_name_of(f) == "tuple" {
                // The borrow is of the ITEM, which this call consumes — so the children
                // must be materialized before it goes. `ViewItem` is a cheap enum over a
                // `TermId` / a borrowed `Value` / an owned one, so this is the same
                // copy the `pos_args.iter().copied()` it replaces made.
                let kids: Vec<term_view::ViewItem<'a>> = (0..pos_arity)
                    .filter_map(|i| {
                        term_view::TermView::pos_arg(&item, self, i)
                            .map(|c| term_view::ViewItem::Owned(c.to_value()))
                    })
                    .collect();
                return kids;
            }
        }
        vec![item]
    }

    /// WI-20260822-J38JE — is `functor` at `pos_arity` the GOAL CONJUNCTION
    /// (`anthill.kernel.and`, or the `push_and` primitive it is a rule over)?
    ///
    /// Asked by the two walks that decide whether a dead goal is REFUSED or left to
    /// resolution. A conjunct is as committed as its parent — if it can never match,
    /// the whole conjunction can never match — so unlike a bare `or` branch it does not
    /// relax the commitment. MEASURED before `and` had a goal reading at all:
    /// `l(?x), absent(?x)` was refused and `l(?x) & absent(?x)` loaded clean, which
    /// would have made `&` a quieter comma.
    pub(crate) fn is_goal_conjunction(&self, functor: Symbol, pos_arity: usize) -> bool {
        pos_arity == 2
            && (self.kernel_connective_is(functor, "anthill.kernel.and")
                || self.builtin_of(functor) == Some(crate::kb::resolve::BuiltinTag::PushAnd))
    }

    /// Is `functor` the KERNEL declaration named `qn`? A SYMBOL comparison, and the
    /// distinction from `local_name_of(functor) == "and"` is the whole point
    /// (WI-20260826-XED22): a USER's own `and` / `or` answers the short name too.
    ///
    /// `None` when the kernel target is not loaded (a prelude-less KB) — then no functor
    /// is that connective, which is the right answer rather than a fallback.
    ///
    /// Reads the cached symbols rather than `by_qualified_name`: this is a per-goal-node
    /// path (see [`Self::or_connective_sym`]). The cache is refreshed beside
    /// `eq_connective_sym`, and it falls back to the lookup while unset so a KB that has
    /// not reached the refresh behaves identically.
    fn kernel_connective_is(&self, functor: Symbol, qn: &str) -> bool {
        let cached = match qn {
            "anthill.kernel.or" => self.or_connective_sym,
            "anthill.kernel.and" => self.and_connective_sym,
            _ => None,
        };
        match cached {
            Some(sym) => sym == functor,
            None => self.symbols.by_qualified_name.get(qn) == Some(&functor),
        }
    }

    /// Is `functor` at `pos_arity` a GOAL CONNECTIVE — `anthill.kernel.or` or
    /// `anthill.kernel.and`, the two rules over `push_choice` / `push_and`?
    ///
    /// KEYED ON THE SYMBOL, and it used to be keyed on the short name — which a user's
    /// own predicate answers. MEASURED, two identical programs differing only in the
    /// name of the head:
    ///
    ///   rule zz(?x) :- p(?x)   /  rule r(?x) :- zz(p(?x), q(?x))  -> LOAD ERROR,
    ///       "expected a term a clause of `zz` can match (1 positional), got 2 positional"
    ///   rule or(?x) :- p(?x)   /  rule r(?x) :- or(p(?x), q(?x))  -> 0 solutions, exit 0
    ///
    /// The arity check is not missing; it never ran, because the name match classified
    /// the user's arity-1 `or` as the connective and read its ARGUMENTS as goals. The
    /// gate above (`pos_arity == 2`) stops a wrong-arity connective and cannot stop a
    /// right-arity WRONG SYMBOL. Keyed on the symbol, a user's `or` is an ordinary
    /// predicate and gets the same loud refusal `zz` already gets.
    pub(crate) fn is_goal_connective(&self, functor: Symbol, pos_arity: usize) -> bool {
        pos_arity == 2
            && (self.kernel_connective_is(functor, "anthill.kernel.or")
                || self.kernel_connective_is(functor, "anthill.kernel.and"))
    }

    /// WI-20260904-B8ESG — is `functor` one of the equality-family connectives a clause
    /// head can be written with: `eq` (`=`), `unify` (`<=>`), `struct_eq` (`===`) or
    /// `struct_neq` (`!==`)? [`Self::is_equality_connective_functor`] is the `eq`/`unify`
    /// pair the simp gate counts; a head's operands are a subject and a replacement for
    /// all four, which is the question this answers.
    pub(crate) fn is_equality_family_connective(&self, functor: Symbol) -> bool {
        self.is_equality_connective_functor(functor)
            || self.kernel_connective_is(functor, "anthill.kernel.struct_eq")
            || self.kernel_connective_is(functor, "anthill.kernel.struct_neq")
    }

    /// WI-1034 — the span a goal with no source location of its own is reported at,
    /// used only to seed a SYMBOL-only descent (see [`Self::value_span`]). Never
    /// rendered into a diagnostic: the reporting path inherits its parent's real span.
    fn unspanned() -> SourceSpan {
        SourceSpan::new(crate::span::SourceId::from_raw(0), 0, 0)
    }

    /// WI-1034 / WI-895 — every goal in rule `rid`'s BODY whose functor names nothing,
    /// with the goal's own span, so the loader can refuse it and say where. The
    /// rule-body peer of [`Self::undefined_query_goal_functors`], sharing its head test
    /// ([`Self::undefined_functor`] plus the discrimination-tree backstop) AND its
    /// descent rule.
    ///
    /// Such a goal can never match: the name interned to a symbol with no clause, no
    /// operation record and no builtin, so the conjunction it sits in is dead and the
    /// rule silently answers nothing. The kernel spec §5.3 already legislates it — "in
    /// a rule *body* it is not yet refused — it interns bare and silently fails to
    /// match: a known gap (WI-895), not the intended design" — so this is the design
    /// arriving, not a new policy. MEASURED on WI-1026's fixture, which is where
    /// WI-1034 was filed from: `rule answer(?r) :- describe(leaf(), ?r)` loaded clean
    /// and answered `[]` with ONE unambiguous supplier present, indistinguishable from
    /// a dispatch verdict.
    ///
    /// This closes the GOAL-position half of WI-895. An un-imported functor in an
    /// ARGUMENT position — `holds894(ite(true, 10, 20))`, a `@[simp]` redex that never
    /// fires — is a data slot, is not walked here, and stays open; that half's pin is
    /// `wi894_rule_functor_scope_test::a_rule_body_does_not_yet_refuse_an_unimported_functor`.
    ///
    /// # The descent is the query walk's, to the position
    ///
    /// The body's top-level atoms, and everything inside a `not`. A BARE `or` /
    /// `push_choice` branch and a bounded quantifier's body are NOT entered, for the
    /// reason WI-863 states for query patterns and which transfers unchanged: such a
    /// branch may fail while its sibling succeeds, so an unmatched name there does not
    /// corrupt the answer, and refusing it would reject a program that computes the
    /// right one. That is not a hypothetical — `push_choice_test`'s two semantics
    /// fixtures name an undefined branch on purpose, which is exactly the shape WI-863
    /// promised would keep loading.
    ///
    /// The wider reading — every goal position, on the argument that "a typo in an `or`
    /// branch is still a typo" — was implemented and MEASURED first. It reports the
    /// same ZERO over stdlib + rust bindings, + anthill-testcases and + anthill-todo,
    /// so the corpus does not choose between them; the fixtures above do, and one
    /// descent rule for both positions is what keeps the two walks from growing two
    /// answers to one question.
    ///
    /// # The exemptions, and where each lives
    ///
    /// A DATA slot is never walked (a constructor's arguments are data, not goals), so
    /// `Widget(id: absent(42))` is not a candidate. Beyond that:
    ///
    ///   * a resolver SCOPING MARKER (`forall_impl` at arity 3, …) carries no clause
    ///     by design and is dropped inside `undefined_functor`, via the shared
    ///     [`crate::kb::resolve::is_scoping_marker`]. Not hypothetical: the loader
    ///     SYNTHESIZES `forall_impl` for every induction proof, 17 of them in stdlib.
    ///   * a functor that is DECLARED but carries no clause yet — an entity whose
    ///     facts are asserted later in the load — is dropped by `undefined_functor`'s
    ///     `kind_of` disjunct. It needs no ordering promise from the caller.
    ///   * an arity-0 proposition that sits in no functor table is cleared by the
    ///     discrimination-tree backstop, exactly as in the query walk.
    ///   * a functor this rule ASSUMES — see [`Self::assumed_body_functors`].
    ///
    /// Read AFTER the typer, which is what makes the body's dots and `@[simp]` redexes
    /// already rewritten into the `Apply` forms the resolver will actually run
    /// (`type_rule_bodies`, WI-282/WI-1026); an undispatched `DotApply` has no functor
    /// symbol to test and is not a candidate.
    ///
    /// # Carrier-neutral, and why that is not decoration
    ///
    /// The walk carries `(Value, SourceSpan)` rather than `Rc<NodeOccurrence>`. A goal
    /// child is NOT always an occurrence: `occ_view_pos_arg` delegates through
    /// `spliced_value`, so a `Expr::Spliced` connective answers its children as
    /// `ViewItem::Term` / `Value` / `Owned`. An occurrence-only walk drops exactly
    /// those — a `not(…)` interior escaping the check, and, worse,
    /// [`Self::assumed_body_functors`] collecting ZERO hypotheses from a spliced
    /// discharge and so FALSELY REFUSING a legitimate rule. `Value` is `TermView`, so
    /// the head test, the discrim backstop and the descent all read it identically; a
    /// child that carries its own span (an occurrence) contributes it, and any other
    /// carrier inherits its parent's — a degraded location, never a dropped check.
    pub fn undefined_rule_body_goals(&self, rid: RuleId) -> Vec<(Symbol, SourceSpan)> {
        // `Value::node` is the NORMALIZING constructor (WI-1025): a `Spliced` body
        // node unwraps to the value it carries here, rather than riding as a carrier
        // wrapping a carrier that every reader below would have to see through.
        let body: Vec<(crate::eval::Value, SourceSpan)> = self
            .rule_body_nodes(rid)
            .iter()
            .map(|n| (crate::eval::Value::node(Rc::clone(n)), n.span))
            .collect();
        let mut assumed = Vec::new();
        for (goal, _) in &body {
            self.assumed_body_functors(goal, &mut assumed);
        }
        let mut out = Vec::new();
        for (goal, span) in &body {
            // The body's top-level atoms are committed to; `under_not` turns true the
            // moment the walk steps through a `not`, exactly as the query walk's does.
            self.collect_undefined_body_goals(goal, *span, false, &assumed, &mut out);
        }
        out
    }

    /// Every functor this rule body introduces as a HYPOTHESIS — the antecedents of a
    /// `forall_impl(binders, antecedents, consequent)`, the hereditary-Harrop form
    /// `(forall(?x), P(?x) -: Q(?x))` lowers to (spec §5.3).
    ///
    /// An antecedent is a BINDING occurrence: the resolver assumes it into the frame
    /// (`AssumedFact`) and the consequent discharges against it, so a predicate that
    /// exists only as a hypothesis legitimately carries no clause anywhere. Refusing
    /// one would reject the very construct — `t4_assumption_lets_step_case_use_ih`'s
    /// `t4_property` has no rule in the KB, and that IS the test.
    ///
    /// Per RULE, not per scope, and deliberately not narrowed to the goals inside the
    /// discharge: the question this exemption answers is "does this name exist for this
    /// rule", and an antecedent is what makes it exist. WHERE the assumption is in
    /// scope is a different question, owned by the resolver, and
    /// `t4_assumption_does_not_leak_to_next_body_goal` is the test that asks it — a
    /// rule that assumes `false_assumption` inside a discharge and then asks it again
    /// OUTSIDE, which must load (the name exists) and must fail (the scope ended).
    /// Narrowing this to the discharge's interior would refuse that canary and take the
    /// scoping invariant's only driver with it.
    fn assumed_body_functors(&self, goal: &crate::eval::Value, out: &mut Vec<Symbol>) {
        // Head read through `goal_head_sym_arity`, NOT an `Expr` shape match: the SAME
        // connective arrives as an `Apply` when the loader lowered it from source and
        // as a `Constructor` when it was materialized from a term (`forall_impl` names
        // no operation), and a bare antecedent heads as `Ident`, which
        // `ViewHead::functor_sym` does not answer for. A shape match found NOTHING —
        // measured on `t4_assumption_does_not_leak_to_next_body_goal`.
        //
        // WI-1058: WHICH slot holds the antecedents comes from [`Self::goal_slot_readings`],
        // not from a `local_name_of(f) == "forall_impl"` test written here. That test was
        // the second hand-written copy of the discharge's slot layout, and the table this
        // now reads is the one the other copies already share.
        for (antecedent, _) in
            self.goal_children_with_reading(goal, Self::unspanned(), SlotReading::Assumed)
        {
            if let Some((sym, _)) = self.goal_head_sym_arity(&antecedent) {
                if !out.contains(&sym) {
                    out.push(sym);
                }
            }
        }
        // A discharge can be nested inside another goal connective, so the search for
        // hypotheses follows the same goal children the check itself walks.
        for (child, _) in self.body_goal_children(goal, Self::unspanned()) {
            self.assumed_body_functors(&child, out);
        }
    }

    /// Recursive worker for [`Self::undefined_rule_body_goals`]. Every node reached is
    /// in a position COMMITTED to its truth, so its head is tested; the gating is on
    /// DESCENT, and it is [`Self::collect_undefined_goal_functors`]'s gate exactly — a
    /// bare connective (`under_not` false and head not `not`) is left to resolution.
    /// Dedups by symbol so one missing name used five times reports once, keeping the
    /// FIRST span. Terminates because every goal child is a strict sub-structure.
    fn collect_undefined_body_goals(
        &self,
        goal: &crate::eval::Value,
        span: SourceSpan,
        under_not: bool,
        assumed: &[Symbol],
        out: &mut Vec<(Symbol, SourceSpan)>,
    ) {
        if let Some(sym) = self.undefined_functor(goal) {
            // Ordered cheapest-first: the two membership scans before the tree walk,
            // so one missing name used five times costs one walk.
            if !assumed.contains(&sym)
                && !out.iter().any(|(s, _)| *s == sym)
                && self.browse_program_clauses_matching(goal).is_empty()
            {
                out.push((sym, span));
            }
        }
        let head = self.goal_head_sym_arity(goal);
        let entering_not =
            matches!(head, Some((f, _)) if self.builtin_of(f) == Some(BuiltinTag::Not));
        // A CONJUNCTION passes the commitment through instead of opening or relaxing it
        // ([`Self::is_goal_conjunction`]): its conjuncts are exactly as committed as the
        // `and` itself, the way comma-separated atoms are. Descended into at ANY
        // commitment for that reason — including the body's top level, where a bare `or`
        // branch is not.
        let entering_conj = matches!(head, Some((f, a)) if self.is_goal_conjunction(f, a));
        if under_not || entering_not || entering_conj {
            let child_under_not = under_not || entering_not;
            for (child, child_span) in self.body_goal_children(goal, span) {
                self.collect_undefined_body_goals(
                    &child,
                    child_span,
                    child_under_not,
                    assumed,
                    out,
                );
            }
        }
    }

    /// The children of `goal` the resolver evaluates as GOALS, each with the span to
    /// report it at — the occurrence-side peer of [`Self::goal_arg_views`],
    /// recognising the same connectives, and unwrapping the quantifier body's
    /// `tuple(…)` in the same place ([`Self::tuple_goal_children`]) for the same
    /// reason: the wrapper is never held, so its own head is never mistaken for a
    /// goal that names nothing.
    ///
    /// Empty for a plain predicate atom, whose arguments are DATA. That is the
    /// property that keeps `Widget(id: absent(42))` out of the walk, so it is stated
    /// here rather than left to the caller.
    ///
    /// `and` is NOT here, and its absence is measured rather than assumed. The query
    /// walk lists it beside `or` as "the kernel disjunction / conjunction RULES", and
    /// that is FALSE: `kernel.anthill` defines only `or`, there is no `BuiltinTag::And`,
    /// and the surface `a & b` (`parse/pratt.rs`) lowers to `anthill.prelude.Bool.and`
    /// — a boolean OPERATION whose arguments are values. Walking them would be the
    /// same category error as walking a constructor's fields. (Driven: `rule both(?x)
    /// :- p(?x) & q(?x)` with both facts present answers ZERO solutions, so `&` in a
    /// goal position is dead however this walk treats it. That is a real silent-dead-rule
    /// defect of the LOWERING, of exactly WI-1034's class and outside its reach —
    /// **WI-1046**.)
    fn body_goal_children(
        &self,
        goal: &crate::eval::Value,
        span: SourceSpan,
    ) -> Vec<(crate::eval::Value, SourceSpan)> {
        self.goal_children_with_reading(goal, span, SlotReading::Proved)
    }

    /// WI-1058 — [`Self::body_goal_children`] generalised over WHICH
    /// [`SlotReading`] is wanted: `Proved` for the walks that refuse or descend,
    /// `Assumed` for [`Self::assumed_body_functors`]'s hypothesis collection. One
    /// walk rather than two, so the `tuple(…)` unwrapping and the span fallback
    /// cannot drift between the readings.
    fn goal_children_with_reading(
        &self,
        goal: &crate::eval::Value,
        span: SourceSpan,
        reading: SlotReading,
    ) -> Vec<(crate::eval::Value, SourceSpan)> {
        let Some((functor, arity)) = self.goal_head_sym_arity(goal) else {
            return Vec::new();
        };
        let args = self.positional_children(goal, span);
        let mut out = Vec::new();
        for slot in self
            .goal_slot_readings(functor, arity)
            .into_iter()
            .filter(|s| s.reading == reading)
        {
            let Some(child) = args.get(slot.index) else {
                continue;
            };
            if slot.tuple_wrapped {
                // Unwrapped HERE, so the wrapper never reaches the head test — its own
                // functor names nothing and would be reported as a dangling goal. The
                // child's OWN span is threaded in as the components' fallback: it is the
                // nearest real location, and re-deriving it inside answered
                // `unspanned()` for a non-occurrence carrier — a span whose `SourceId(0)`
                // is a REGISTERED file, so the diagnostic named a stdlib file at 1:1
                // instead of degrading to the parent (`positional_children`'s contract).
                out.extend(self.tuple_goal_children(&child.0, child.1));
            } else {
                out.push(child.clone());
            }
        }
        out
    }

    /// Components of a quantifier/discharge body: the positional args of its `tuple(…)`
    /// wrapper. The occurrence-side peer of [`Self::tuple_goal_views`], and returned
    /// as-is when the body is not a tuple for the same reason that one gives — the
    /// loader wraps every body, so this is defensive, and no goal escapes the walk.
    ///
    /// Reached ONLY from the quantifier arm of [`Self::body_goal_children`], never
    /// applied to an arbitrary node. That placement is what stops a user functor whose
    /// local name happens to be `tuple` from having its DATA arguments walked as goals
    /// (and from having its own head skipped) — the walk sees a wrapper only where the
    /// loader put one.
    fn tuple_goal_children(
        &self,
        body: &crate::eval::Value,
        fallback: SourceSpan,
    ) -> Vec<(crate::eval::Value, SourceSpan)> {
        // The wrapper's OWN span when it carries one, else the caller's — never
        // `unspanned()`, whose `SourceId(0)` is a registered file and would mislocate
        // the diagnostic into it at 1:1.
        let span = self.value_span(body).unwrap_or(fallback);
        match self.goal_head_sym_arity(body) {
            Some((f, _)) if self.local_name_of(f) == "tuple" => {
                self.positional_children(body, span)
            }
            _ => vec![(body.clone(), span)],
        }
    }

    /// The positional children of `goal`, in order, each paired with the span to report
    /// it at: its OWN when the child carries an occurrence, else `parent_span`.
    ///
    /// The fallback is what makes this checked rather than skipped. A goal child is not
    /// always an occurrence — `occ_view_pos_arg` delegates through `spliced_value`, so a
    /// `Expr::Spliced` connective answers `ViewItem::Term`/`Value`/`Owned` — and
    /// dropping those would silently disable the check inside a spliced `not(…)` and
    /// silently lose a spliced discharge's hypotheses (which FALSELY REFUSES). A
    /// carrier with no span of its own is reported at its parent's: a degraded
    /// location, which is a diagnostic cost, not a missed defect.
    fn positional_children(
        &self,
        goal: &crate::eval::Value,
        parent_span: SourceSpan,
    ) -> Vec<(crate::eval::Value, SourceSpan)> {
        let Some((_, arity)) = self.goal_head_sym_arity(goal) else {
            return Vec::new();
        };
        (0..arity)
            .filter_map(|i| {
                let item = term_view::TermView::pos_arg(goal, self, i)?;
                let span = match &item {
                    term_view::ViewItem::Node(n) => n.span,
                    _ => parent_span,
                };
                Some((item.to_value(), span))
            })
            .collect()
    }

    /// The span a goal `Value` carries, or a zero span when its carrier has none.
    /// Used where a span is needed to seed a descent that only reads SYMBOLS
    /// ([`Self::assumed_body_functors`], [`Self::tuple_goal_children`]) — no diagnostic
    /// is rendered from it, which is why a zero fallback is honest here and would not
    /// be on the reporting path.
    fn value_span(&self, goal: &crate::eval::Value) -> Option<SourceSpan> {
        match goal {
            crate::eval::Value::Node(occ) => Some(occ.span),
            _ => None,
        }
    }

    /// True iff `qualified_name` names a reserved system-metadata functor — one
    /// the loader is permitted to head a metadata fact with. The reflect and
    /// realization declaration records live under `anthill.reflect.` /
    /// `anthill.realization.`; the kernel meta functors (`SortAlias`, `meta`)
    /// are registered qualified-only in [`load::register_prelude`] with these
    /// bare qualified names.
    #[cfg(debug_assertions)]
    fn is_reserved_metadata_functor_name(qualified_name: &str) -> bool {
        qualified_name.starts_with("anthill.reflect.")
            || qualified_name.starts_with("anthill.realization.")
            || matches!(qualified_name, "SortAlias" | "meta")
    }

    /// WI-630 debug tripwire: panic if `functor` is not a reserved metadata
    /// functor (or is a non-functor head). Compiled out in release — see the
    /// module-level note above.
    #[cfg(debug_assertions)]
    fn check_metadata_head(&self, functor: Option<Symbol>) {
        let ok = functor
            .map(|f| Self::is_reserved_metadata_functor_name(self.qualified_name_of(f)))
            .unwrap_or(false);
        if !ok {
            let shown = functor
                .map(|f| self.qualified_name_of(f))
                .unwrap_or("<non-functor head>");
            panic!(
                "WI-630 invariant violated: loader-emitted metadata fact heads \
                 non-reflect functor `{shown}`. A metadata fact under a user data/rule \
                 functor pollutes every var-quantified query over it (resolve() is \
                 sort-blind — see the WI-515 `edge` schema-fact bug). Head metadata \
                 facts with a reserved `anthill.reflect.*` / `anthill.realization.*` \
                 functor, not a user functor."
            );
        }
    }

    /// WI-630's twin, and the one that catches a SILENTLY UNREACHABLE relation.
    ///
    /// `convert_term_inner`'s named-arg handling gives EVERY term written in source —
    /// fact head, rule head, rule-body goal, CLI pattern — the entity's DECLARED fields,
    /// in DECLARATION ORDER: absent ones are filled (load.rs, "every fact/pattern of a
    /// functor presents the same named slots") and the list is sorted by
    /// `canonicalize_record_named_args`. A loader-emitted head goes through neither: it
    /// is assembled from a hand-written field list and handed to `alloc`, which applies
    /// only the WI-511 nullary-constructor canon and never reorders. Diverge on the SET
    /// or on the ORDER and the facts are still in the KB and still listed by
    /// `rules_by_functor`, but NO goal can reach them.
    ///
    /// ORDER, not just membership, and that is not belt-and-braces: `SubstTree`'s
    /// `insert_walk_args` lays down `DiscrimKey::NamedKey` edges in the HEAD's storage
    /// order while `query_args` descends in the QUERY's, so a head carrying the right
    /// fields in the wrong order is exactly as unreachable as one missing a field, and
    /// by the same silence. (A set-only comparison shipped first and this is the
    /// /code-review finding that corrected it.)
    ///
    /// Both spellings of the failure are silent or misleading: a goal omitting a slot
    /// the head has matches nothing, and naming a slot the declaration lacks is refused
    /// as an unknown field.
    ///
    /// MEASURED: `OperationInfo` shipped an eight-slot head (`type_params`) against a
    /// seven-slot declaration, so all 398 of its facts were unreachable from anthill;
    /// `Implementation` shipped seven of its eight, so a hand-written
    /// `fact Implementation(…)` and a `provides … language rust` block had different
    /// shapes and no goal could see both.
    ///
    /// `None` means the functor declares no entity schema (`SortAlias` / `meta`, which
    /// are registered qualified-only and have no `entity` declaration); there is
    /// nothing to compare, not a violation.
    #[cfg(debug_assertions)]
    fn check_metadata_slots(&self, functor: Symbol, pos_arity: usize, named: &[Symbol]) {
        let Some(declared) = self.entity_field_names(functor) else {
            return;
        };
        // A named tuple's order IS its identity, so `canonicalize_record_named_args`
        // exempts it and the declaration order is not the canon to compare against.
        if self.is_ordered_product_functor(functor) {
            return;
        }
        // Positional args fill the declared fields not given by name, in declaration
        // order — `positional_to_named_plan`'s convention — so they occupy the TAIL of
        // the declared list only when the named ones occupy a prefix. Rather than model
        // that, require what the converter actually produces: the named labels are a
        // PREFIX of the declared fields, in order, and the positional args make up the
        // remainder exactly.
        //
        // THE AGREEING CASE ALLOCATES NOTHING. This runs on every loader-emitted
        // metadata fact — thousands per load — in the build every test uses.
        let agrees = named.len() + pos_arity == declared.len()
            && named
                .iter()
                .zip(declared.iter())
                .all(|(written, expected)| written == expected);
        if agrees {
            return;
        }
        let render = |v: &[Symbol]| {
            v.iter()
                .map(|s| self.local_name_of(*s))
                .collect::<Vec<_>>()
                .join(", ")
        };
        // Render BOTH SEQUENCES rather than a set difference. A difference reads as
        // "(-) / (-)" whenever the two agree on membership — which is every ordering
        // drift, and every positional-arity drift — leaving the tripwire firing with
        // nothing to act on.
        panic!(
            "metadata fact schema drift: `{}` is emitted as [{}]{} but declares [{}]. \
             Every goal a user can write is completed and sorted into the DECLARED \
             order, and the discrimination tree keys on the head's own order, so these \
             facts are unreachable from anthill — silently. Fix the declaration and the \
             emitter together.",
            self.qualified_name_of(functor),
            render(named),
            if pos_arity == 0 {
                String::new()
            } else {
                format!(" plus {pos_arity} positional")
            },
            render(declared),
        );
    }

    /// [`Self::check_metadata_slots`] over a hash-consed head, reading BOTH storage
    /// forms a metadata head can be in.
    ///
    /// `Term::Ref` is not a curiosity to skip: [`Self::alloc`] rewrites a nullary
    /// application of a constructor symbol to `Ref` (WI-511), and every reflect entity
    /// functor IS a constructor symbol — so a head that drifted all the way down to zero
    /// slots arrives here as `Ref`, which is exactly the drift most worth catching. A
    /// `Term::Fn`-only match would skip it, leaving this check narrower than the
    /// `check_metadata_head` it sits beside (that one reads through `head_functor`,
    /// which handles `Ref`).
    #[cfg(debug_assertions)]
    fn check_metadata_slots_of_term(&self, term: TermId) {
        match self.get_term(term) {
            Term::Fn {
                functor,
                pos_args,
                named_args,
            } => {
                let labels: Vec<Symbol> = named_args.iter().map(|(s, _)| *s).collect();
                self.check_metadata_slots(*functor, pos_args.len(), &labels);
            }
            Term::Ref(functor) => self.check_metadata_slots(*functor, 0, &[]),
            _ => {}
        }
    }

    /// [`Self::assert_fact`] for a loader metadata fact (WI-630) — see the
    /// module-level note. Debug-only head tripwires, then delegate.
    ///
    /// A metadata fact is a row the loader derives ABOUT a declaration, `about`, and its
    /// label is [`ClauseLabel::Content`] under it (WI-20261121-G8E02): what the three
    /// metadata entry points take in place of a label.
    pub fn assert_metadata_fact(
        &mut self,
        term: TermId,
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
        about: Symbol,
    ) -> RuleId {
        #[cfg(debug_assertions)]
        {
            self.check_metadata_head(self.head_functor(term));
            self.check_metadata_slots_of_term(term);
        }
        let rid = self.assert_fact(term, clause_kind, domain, meta, ClauseLabel::Content(about));
        self.note_metadata_fact_presented(rid);
        rid
    }

    /// [`Self::assert_fact_value`] for a loader metadata fact (WI-630), about `about`.
    pub fn assert_metadata_fact_value(
        &mut self,
        head: crate::eval::value::Value,
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
        about: Symbol,
    ) -> RuleId {
        #[cfg(debug_assertions)]
        {
            use crate::eval::value::Value;
            let functor = match &head {
                Value::Entity { functor, .. } => Some(*functor),
                Value::Term { id, .. } => self.head_functor(*id),
                _ => None,
            };
            self.check_metadata_head(functor);
            // BOTH carriers, like the functor check above: a value head is a
            // `Value::Entity` when a field is Node-bearing and a `Value::Term` when the
            // caller had a hash-consed head to hand. Any OTHER carrier already panicked
            // in `check_metadata_head` (its `functor` read is `None` for them), so there
            // is no third case to answer here.
            match &head {
                Value::Entity {
                    functor,
                    pos,
                    named,
                } => {
                    let labels: Vec<Symbol> = named.iter().map(|(s, _)| *s).collect();
                    self.check_metadata_slots(*functor, pos.len(), &labels);
                }
                Value::Term { id, .. } => self.check_metadata_slots_of_term(*id),
                _ => {}
            }
        }
        let rid =
            self.assert_fact_value(head, clause_kind, domain, meta, ClauseLabel::Content(about));
        self.note_metadata_fact_presented(rid);
        rid
    }

    /// [`Self::assert_fact_carrier`] for a loader metadata fact (WI-630), about `about`.
    #[allow(clippy::too_many_arguments)]
    pub fn assert_metadata_fact_carrier(
        &mut self,
        functor: Symbol,
        pos: Vec<crate::eval::value::Value>,
        named: Vec<(Symbol, crate::eval::value::Value)>,
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
        about: Symbol,
    ) -> RuleId {
        #[cfg(debug_assertions)]
        {
            self.check_metadata_head(Some(functor));
            let labels: Vec<Symbol> = named.iter().map(|(s, _)| *s).collect();
            self.check_metadata_slots(functor, pos.len(), &labels);
        }
        let rid = self.assert_fact_carrier(
            functor,
            pos,
            named,
            clause_kind,
            domain,
            meta,
            ClauseLabel::Content(about),
        );
        self.note_metadata_fact_presented(rid);
        rid
    }

    /// Incref the ground `TermId` leaves reachable in a value head (WI-348
    /// Phase B), keeping them alive for the rule's lifetime — including those
    /// carried *inside* a `Value::Node` occurrence (e.g. a `denoted` Type's
    /// `TypeChild::Interned`), which the occurrence builders do NOT refcount
    /// themselves (review #1): without this, a hash-consed term shared with a
    /// term-carrier fact would dangle when that fact is retracted. Walks the
    /// head through `TermView` — the same surface the discrimination tree
    /// indexes — so the owned set matches what is searched.
    ///
    /// Known gap (deferred to the value-fact payoff phase): a field key not yet
    /// interned is not surfaced by `TermView` and so is not owned here. Symmetric
    /// with `release_value_ground`, so balanced regardless.
    ///
    /// A CALL's `type_args` used to be named here too, and no longer belongs: WI-1013
    /// made an `Expr::Apply`'s `[T = …]` bracket a `TermView` child, so its ground
    /// leaves are walked and owned like any other. That is inert today rather than a
    /// fix anyone can observe — a value-fact head is built from a fact/rule position
    /// and a bracket there is a load error (WI-839) — but the gap is gone rather than
    /// deferred, and leaving it listed would send the next reader looking for it.
    fn incref_value_ground(&mut self, v: &crate::eval::value::Value) {
        for t in self.collect_value_ground_terms(v) {
            self.terms.incref(t);
        }
    }

    /// Inverse of [`Self::incref_value_ground`], for retract. Collects the same
    /// multiset (the head Value is immutable once stored), so every incref is
    /// matched by exactly one release.
    fn release_value_ground(&mut self, v: &crate::eval::value::Value) {
        for t in self.collect_value_ground_terms(v) {
            self.terms.release(t);
        }
    }

    /// The ground `TermId` leaves reachable in a value, via `TermView` (so a
    /// `Value::Node` occurrence's ground children are included). Read-only; the
    /// caller increfs / releases the result.
    fn collect_value_ground_terms(&self, v: &crate::eval::value::Value) -> Vec<TermId> {
        let mut out = Vec::new();
        collect_value_ground_terms_into(self, v, &mut out);
        out
    }

    /// Mark a rule/fact as retracted. Removes from active indexes, decrements refcounts.
    pub fn retract(&mut self, id: RuleId) {
        self.invalidate_rule_goal_columns();
        self.invalidate_empty_scope_resolve_cache();
        let entry = &mut self.rules[id.index()];
        if entry.retracted {
            return;
        }
        entry.retracted = true;

        let head_val = entry.head.clone();
        let clause_kind = entry.clause_kind;
        let domain = entry.domain;
        let meta = entry.meta;
        // WI-246: body atoms are occurrences with no separate refcount to
        // release; emptiness (fact-ness) reads the occurrence body.
        let is_fact = entry.body_nodes.is_empty();
        let label = entry.label;
        // Remove from indexes
        if let Some(v) = self.by_domain.get_mut(&domain) {
            v.retain(|&rid| rid != id);
        }
        // rules_by_functor via the head's `TermView` functor (any carrier — WI-348).
        // WI-436: `functor_sym` reads a 0-ary constructor's symbol off its bare
        // `Ref(c)` head, so retract removes from the SAME `rules_by_functor` bucket
        // `assert` populated (insert/retract stay symmetric).
        let head_functor = term_view::TermView::head(&head_val, self).functor_sym();
        if let Some(f) = head_functor {
            let removed = if let Some(v) = self.rules_by_functor.get_mut(&f) {
                let before = v.len();
                v.retain(|&rid| rid != id);
                before != v.len()
            } else {
                false
            };
            // WI-812: drop the `has_bodied_rule` gate iff a BODIED rule was actually
            // removed from the bucket. Guarding on `removed` (not just `!is_fact`)
            // keeps the count correct when the rule was already pulled from the
            // bucket by `unindex_functor` (retract then finds nothing to remove).
            if removed && !is_fact {
                self.dec_bodied_rule_count(f);
            }
            // WI-665: a retract flips the simp gate only when the head is an
            // `eq`/`unify` equation — it drops that rule from the bucket
            // `has_directional_rewrite` counts. See
            // `invalidate_simp_gate_if_connective`.
            self.invalidate_simp_gate_if_connective(f);
            // WI-20261010-ANK4X — and a fact of the provision relation or of its
            // conditions leaves the provider index, the other half of the assert
            // path's filing: the index holds live rows and no reader of it asks.
            if is_fact {
                if let Some(relation) = typing::ProvisionRelation::of_functor(self, f) {
                    typing::unfile_provision_fact(self, relation, id);
                }
            }
        }
        if let Some(label_sym) = label {
            if let Some(v) = self.rules_by_label.get_mut(&label_sym) {
                v.retain(|&rid| rid != id);
            }
        }

        // WI-233: ground-fact dedup index. Remove only if this RuleId
        // is the one currently keyed at (head, sort, domain) — a
        // previously-retracted-then-re-asserted fact may have a
        // different RuleId at that key.
        if is_fact {
            // A Term-carrier head keys `fact_dedup` on the head term itself
            // (WI-233); a Node/Entity head keys `value_fact_dedup` on the derived
            // fingerprint. Both removals are rid-guarded by `remove_dedup_entry`.
            // The arms are mutually exclusive: a value head is never `Value::Term`.
            //
            // WI-815: the value key is RE-DERIVED here from the same head, rather
            // than stashed on the `RuleEntry` as WI-472's `Option<TermId>` was.
            // That stash existed because `cached_term` needed `&mut kb`, which
            // retract could not give it at this point; `value_fact_dedup_key` is
            // now `&self`, so the obstacle is gone and with it the reason.
            //
            // WHAT MAKES RE-DERIVING SAFE — stated precisely, because an earlier
            // draft claimed "symmetric by construction" and that is too strong.
            // The key is a function of (head, MUTABLE KB STATE), not of the head
            // alone: `functor_view_head` consults `is_constructor_symbol`,
            // `wrapped_expr_head` / `pattern_head` / `list_literal_functor` consult
            // `try_resolve_symbol`, and `type_node_keys` consults `lookup_symbol` —
            // all of which can answer differently later in a load. So a re-derived
            // key CAN differ from the one inserted.
            //
            // Safety therefore rests on the RID GUARD, not on stability:
            // `remove_dedup_entry` evicts only an entry naming THIS rule, so a
            // drifted key removes nothing and the worst case is an orphan entry
            // pointing at a retracted rule — which `live_dedup_hit` already treats
            // as a miss and `insert` overwrites. Bounded, and the same exposure
            // `remove_ground` ten lines below has had all along (it re-derives the
            // discrim path from this same head), so it is pre-existing rather than
            // introduced here — but it is a leak, not an impossibility. Measured cold: 5 value-fact retracts across
            // the entire 4139-test suite, against ~103k asserts — so a stash would
            // have paid a `GoalKey` deep clone per ASSERT to save five walks.
            match &head_val {
                crate::eval::value::Value::Term { id: head_t, .. } => {
                    remove_dedup_entry(&mut self.fact_dedup, (*head_t, clause_kind, domain), id);
                }
                _ => {
                    if let Some(k) = self.value_fact_dedup_key(&head_val) {
                        remove_dedup_entry(
                            &mut self.value_fact_dedup,
                            (k, clause_kind, domain),
                            id,
                        );
                    }
                }
            }
        }

        // Remove from discrimination tree (before releasing terms). The
        // view-driven walk needs `&self`, so detach the index first (WI-348).
        self.with_discrim_detached(|kb, discrim| {
            discrim.remove_ground(kb, &head_val, &id);
        });

        // Release refcounts (head/sort/domain/meta; the body atoms are
        // occurrences with no term-store refcount of their own — WI-246).
        //
        // WI-815 removed the one exception WI-472 had introduced here: a deduped
        // Node/Entity fact head used to ALSO pin a `+1` on a MATERIALIZED key term
        // (a `Node`'s `cached_term` cache slot, an `Entity`'s `value_to_term`
        // alloc), deliberately not released — pin-for-lifetime, growing by one per
        // retract→re-assert cycle. The key is now a `GoalKey`, which holds no
        // term-store refcount, so "head occurrences hold no term-store refcount"
        // is again true with no exception, and there is nothing for a deferred
        // release queue to reclaim.
        self.release_value_ground(&head_val);
        if let Some(m) = meta {
            self.terms.release(m);
        }
    }

    // ── Sort management ─────────────────────────────────────────

    /// Register a sort NAME with its kind.
    ///
    /// Keyed by `Symbol` like every sibling index. As a `TermId` it carried the
    /// same order-dependent split `sort_entities` did: `register_sort` stored the
    /// spelling `name_to_sort_term` produced at DECLARATION time, while every
    /// probe rebuilt one via `make_name_term_from_sym` — and the WI-511
    /// `Fn{c}`→`Ref(c)` canon is gated on `is_constructor_symbol`, so the two
    /// could differ and `sort_kind` would silently answer `None`.
    pub fn register_sort(&mut self, sort: Symbol, kind: SortKind) {
        self.sort_info.insert(Decl::of(sort), kind);
    }

    /// Record the REFLEXIVE case of belongs-to: `sym` IS its own sort (§6.3's
    /// wrapped entity — `entity E` is `sort E { entity E }`, one symbol).
    ///
    /// Deliberately NOT [`Self::register_entity_of`], which additionally marks the
    /// symbol in `constructor_symbols`. That flag is a different question — it
    /// drives the WI-511 nullary alloc canon (`Fn{c,[],[]}` → `Ref(c)`) — and the
    /// name's own nullary term is also its SCOPE KEY, which `is_sort_scope` matches
    /// only in the `Fn` spelling. Measured: routing this through
    /// `register_entity_of` re-spelled those terms and 24 tests failed with
    /// `expected Type, got WorkItem` — a bare free-standing entity stopped reading
    /// as a type, which is exactly the consequence WI-926 predicted when it
    /// declined to mark the eponymous constructor.
    pub fn register_self_sort(&mut self, sym: Symbol) {
        // Unconditional: the relation's VALUES are plain symbols too, and a face stored
        // here would make every later read miss in silence. A cold path, once per sort.
        assert!(!sym.is_type_face(), "register_self_sort({sym:?}): a type face is not a declaration");
        let children = self.sort_entities.entry(Decl::of(sym)).or_default();
        if !children.contains(&sym) {
            children.push(sym);
        }
        self.entity_parent.insert(Decl::of(sym), sym);
    }

    /// Register an entity-of relationship: entity is a constructor of parent sort.
    /// Updates in-memory indexes (sort_entities, entity_parent).
    /// The loader separately asserts EntityOf(entity, parent) facts in the KB.
    pub fn register_entity_of(&mut self, entity: TermId, parent: TermId) {
        // WI-697 keyed the parent index by the constructor's functor SYMBOL,
        // retiring the Fn{c}/Ref(c) TermId dual-keying there — a symbol has ONE
        // spelling, whereas the WI-511 alloc canon (`Fn{c,[],[]}` → `Ref(c)`,
        // gated on `is_constructor_symbol`) is ORDER-DEPENDENT and leaves the
        // same symbol with two TermId identities pre/post registration.
        //
        // `sort_entities` is now keyed and valued the same way, finishing that
        // job. It was the last TermId-keyed half, and the split was REAL, not
        // hypothetical: `Color` was measured registering as a parent under BOTH
        // `Ref(Color)` and `Fn{Color}` on one suite run — two buckets for one
        // sort, so `sort_children` answered differently depending on
        // which spelling the CALLER happened to hold. With symbols there is one
        // bucket and the dedup below is a plain `contains`.
        //
        // Deliberately NOT `name_term_sym`: that requires a NULLARY name, and the
        // match this replaced accepted `Fn { functor, .. }` at ANY arity. The suite
        // shows only nullary entities and parents here, but "not observed in the
        // suite" is not evidence of unreachability — a parameterized `provides`
        // block reaches the loader through paths the suite never ran, and narrowing
        // on that reasoning is what turned one into a process abort. Taking the
        // functor of an applied term keeps the old reading; a non-functor term is
        // still refused loudly, as before.
        let functor_of = |kb: &Self, t: TermId| -> Symbol {
            match *kb.terms.get(t) {
                Term::Fn { functor, .. } => functor,
                Term::Ref(x) | Term::Ident(x) => x,
                _ => panic!(
                    "register_entity_of: term {t:?} has no functor symbol \
                     (entity and parent must be sort/constructor references)"
                ),
            }
        };
        let entity_sym = functor_of(self, entity);
        let parent_sym = functor_of(self, parent);
        // Unconditional, as in `register_self_sort`: a face stored as a VALUE here would
        // make `constructors_of_sort` answer nothing for that sort, with no error.
        assert!(
            !entity_sym.is_type_face() && !parent_sym.is_type_face(),
            "register_entity_of({entity_sym:?}, {parent_sym:?}): the relation is between declarations, never a type face"
        );
        // WI-719: `register_entity_of` runs TWICE for each prelude constructor
        // (`some`/`none`/`nil`/`cons`) — once at `register_prelude` bootstrap,
        // once when option/list.anthill's sort body loads — and the two calls can
        // pass DIFFERENT TermId spellings of the same constructor. Deduping keeps
        // `sort_children` from double-counting one constructor.
        let children = self.sort_entities.entry(Decl::of(parent_sym)).or_default();
        if !children.contains(&entity_sym) {
            children.push(entity_sym);
        }
        self.constructor_symbols.insert(Decl::of(entity_sym));
        self.entity_parent.insert(Decl::of(entity_sym), parent_sym);
    }

    /// Check if `sub` is an entity of `sup` (1-level entity → parent sort). The
    /// TermId-ergonomic wrapper over [`Self::is_entity_of_view`] for the many
    /// ground-term callers — `TermId` is itself a [`term_view::TermView`], so it
    /// delegates directly (no `Value` wrap).
    pub fn is_entity_of(&self, sub: TermId, sup: TermId) -> bool {
        self.is_entity_of_view(&sub, &sup)
    }

    /// WI-697 — the carrier-neutral core of [`Self::is_entity_of`]: reads both
    /// operands through [`term_view::TermView`] (no reify), so a `Value::Node`
    /// occurrence goal decides without lowering to a term.
    ///
    /// - Reflexive: `views_structurally_equal` — STRUCTURAL, so a parameterized
    ///   `List[Int]` is not conflated with `List[Str]`. (The `Fn{c}`/`Ref(c)` 0-ary
    ///   spellings are ONE TermId since WI-20260902-CZJ2N, so nothing has to
    ///   canonicalize them here.)
    /// - Parent lookup keyed on `sub`'s functor symbol (O(1)), GATED on a NULLARY
    ///   head: the `entity_parent` index
    ///   only ever holds nullary entity terms (`register_entity_of` /
    ///   `name_to_sort_term`), so an APPLIED constructor `Fn{c,[args]}` is NOT an
    ///   entity of its sort here — preserving the pre-WI-697 verdict, which keyed on
    ///   the full nullary `TermId` and so missed the applied form.
    pub(crate) fn is_entity_of_view<A: term_view::TermView, B: term_view::TermView>(
        &self,
        sub: &A,
        sup: &B,
    ) -> bool {
        if term_view::views_structurally_equal(self, sub, sup) {
            return true;
        }
        // WI-20260902-CZJ2N: ONE nullary arm each, where there were two. The
        // `ViewHead::Ref` half is retired — a bare name heads as a nullary `Functor`
        // — so the arity pin alone carries the gate, and the spellings can no longer
        // reach here as different heads.
        let sub_sym = match sub.head(self) {
            term_view::ViewHead::Functor {
                functor: s,
                pos_arity: 0,
                named_arity: 0,
            } => s,
            _ => return false,
        };
        // The stored parent is a NAME; `sup` may arrive in any carrier, so compare
        // the two as SYMBOLS rather than structurally.
        let Some(&parent_sym) = self.entity_parent.get(&Decl::of(sub_sym)) else {
            return false;
        };
        match term_view::TermView::head(sup, self) {
            // AGAINST THE DECLARATIONS (WI-20260902-JB6RS): `sup` may name the parent by
            // its type face, and a constructor's instance is an entity of its OWN type —
            // `red` of `red†` as `Foo` of `Foo†`. Before the faces both held because the
            // two were one term (the structural arm above); this keeps the answer.
            term_view::ViewHead::Functor {
                functor: s,
                pos_arity: 0,
                named_arity: 0,
            } => s.plain() == parent_sym || s.plain() == sub_sym.plain(),
            _ => false,
        }
    }

    /// The sort a constructor BELONGS TO — TOTAL over constructors (WI-925).
    ///
    /// This is what `entity`-wrapping is for: §6.3 wraps a free-standing `entity E`
    /// into `sort E { entity E }` precisely so that every entity has a sort, so the
    /// relation must actually be total or the wrapping buys nothing. For an
    /// eponymous or free-standing entity the sort IS the entity (WI-926: one
    /// symbol), so the edge is REFLEXIVE — `E`'s sort is `E`.
    ///
    /// Prefer this wherever the question is "which sort does this belong to".
    /// [`Self::strict_parent_sort`] is the STRICT (irreflexive) view, for
    /// walkers that climb the chain.
    pub fn sort_of_constructor(&self, functor: Symbol) -> Option<Symbol> {
        self.entity_parent.get(&Decl::of(functor)).copied()
    }

    /// The STRICT parent sort of a constructor — [`Self::sort_of_constructor`]
    /// minus the reflexive case, i.e. the parent that is a *different* symbol.
    /// WI-697: an O(1) lookup into the symbol-keyed index (was an O(n) scan).
    ///
    /// This is the accessor a chain-CLIMBING walker wants, and the single place
    /// the fixpoint is cut. Several walkers recurse `parent(parent(…))` and were
    /// written when "a parent is a sort, never a constructor" made the chain
    /// acyclic by construction; WI-926 made one name both, so that no longer holds
    /// of the stored relation. Returning `None` at the fixpoint keeps every one of
    /// them terminating without each having to re-check `parent == self` — the
    /// alternative being the same guard copied into `sort_provides_admissibly`,
    /// `sort_sym_compatible`, `bare_provider_binding_precise`, and any walker
    /// written later that would simply forget it.
    ///
    /// WI-946 RENAMED this from `constructor_parent_sort`, which named no
    /// restriction and so read as the general belongs-to accessor: five
    /// "which sort does this belong to" readers had reached for it by accident
    /// and each silently answered `None` for an eponymous / free-standing
    /// entity — the shape §6.3 exists to make equivalent to the long form.
    /// The restriction now lives in the name. If you are about to call this,
    /// the question must genuinely be "which DIFFERENT sort is this filed
    /// under"; anything else wants [`Self::sort_of_constructor`].
    pub fn strict_parent_sort(&self, functor: Symbol) -> Option<Symbol> {
        self.entity_parent
            .get(&Decl::of(functor))
            .copied()
            // Against the DECLARATION: an eponymous `Foo` is its own parent, and its type
            // face `Foo†` must not read that as a strict parent (WI-20260902-JB6RS).
            .filter(|&p| p != functor.plain())
    }

    /// All entity-constructor functor symbols whose parent sort is `sort_sym`
    /// (WI-397). Enumerated from the entity→parent index, which holds every
    /// registered entity; the returned symbols are exactly the
    /// [`Self::entity_field_types`] keys (both the index key and the field-types
    /// key come from `remap_name(entity.name)` — `name_to_sort_term` builds the
    /// `entity_parent` key as `Fn{remap_name(..)}`). Used by the projection
    /// eliminator to resolve a field-access receiver's field type.
    pub fn constructors_of_sort(&self, sort_sym: Symbol) -> Vec<Symbol> {
        let sort_sym = sort_sym.plain();
        let mut out = Vec::new();
        // WI-697: the key IS the constructor symbol, and the value is now the
        // parent's NAME, so this is a direct symbol compare. (Symbol keys are
        // unique, so — unlike the former dual-keyed TermId scan — no
        // per-constructor duplicate is produced.)
        for (&entity, &parent_sym) in &self.entity_parent {
            if parent_sym == sort_sym {
                out.push(entity.sym());
            }
        }
        out
    }

    /// Constructors to inspect when resolving a FIELD of `sort_sym`: its entity
    /// variants ([`Self::constructors_of_sort`]) PLUS `sort_sym` itself when it
    /// is a free-standing entity. A top-level `entity Pose(x, y)` is its own
    /// constructor with no parent sort, so `constructors_of_sort` is empty for
    /// it, yet `entity_field_types(Pose)` holds its fields — the same
    /// free-standing-entity case `check_constructor_iter` handles ("the entity
    /// is its own type"). Field lookups that only walked `constructors_of_sort`
    /// thus missed every field of a free-standing entity (WI-490: a `(p).x` on
    /// such a receiver failed dot dispatch). Self is appended (deduped) so a
    /// normal multi-variant sort — whose own symbol carries no
    /// `entity_field_types` — is unaffected.
    pub fn field_constructors_of_sort(&self, sort_sym: Symbol) -> Vec<Symbol> {
        // Constructors are plain symbols; the sort may be named by its type face.
        let sort_sym = sort_sym.plain();
        let mut out = self.constructors_of_sort(sort_sym);
        if self.entity_field_types(sort_sym).is_some() && !out.contains(&sort_sym) {
            out.push(sort_sym);
        }
        out
    }

    /// Does `sort_sym` have any entity constructor — i.e. is it a
    /// constructor-shaped DATA sort rather than an abstract spec? Used by the
    /// provider-info loader (WI-407) to tell `sort QueryableStore { fact Store }`
    /// (Store is an abstract spec → a provider edge) from `sort Holder { fact
    /// Color[..] }` (Color is a data sort with `entity red/green` → a data fact,
    /// NOT a provider edge).
    ///
    /// Reads the SYMBOL TABLE (a direct child symbol of kind `Entity`), not the
    /// runtime `entity_parent` index, ON PURPOSE: `entity_parent` is populated
    /// incrementally as each sort body loads, so a fact processed BEFORE its
    /// referenced sort's body (a forward reference) would see it empty and
    /// misclassify a data sort as a spec. Child symbols are all defined in
    /// `scan_definitions` (pass 1, before any loading), so this answer is
    /// load-order-independent. It MIRRORED [`Self::type_params_of_sort`]'s direct-child
    /// scan; WI-954 replaced that one with an owner-scope read, so this is now the only
    /// direct-child scan left and the argument above stands on its own.
    ///
    /// WI-926 (§6.3): an EPONYMOUS constructor is the sort itself, so it is not a
    /// child symbol and the scan alone would answer `false` for
    /// `sort Project { entity Project(…) }` — misclassifying the commonest data
    /// sort as an abstract spec. Its field-name registration answers instead, and
    /// it is written in the SAME pass-1 scan (`register_entity_field_names_scan`),
    /// so this arm keeps the load-order independence the child scan was chosen for.
    pub fn sort_has_constructors(&self, sort_sym: Symbol) -> bool {
        // A question about the DECLARATION, so a type face answers it as its constructor
        // does (WI-20260902-JB6RS): an eponymous `Foo†` as the sort `Foo`, and a nested
        // `red†` as `red` — true, by the arm below, where the face itself constructs
        // nothing and has no children.
        let sort_sym = sort_sym.plain();
        if self.is_entity_constructor(sort_sym) {
            return true;
        }
        let qn = self.qualified_name_of(sort_sym);
        let prefix = format!("{qn}.");
        self.symbols
            .by_qualified_name
            .iter()
            .any(|(child_qn, &child_sym)| {
                child_qn.starts_with(&prefix)
                && !child_qn[prefix.len()..].contains('.')   // direct child only
                // `has_kind`, NOT `kind_of` — symbol categories are a SET and `kind_of`
                // reports only the FIRST-DECLARED one (`intern.rs`'s `add_kind` is
                // documented order-preserving). A sort whose `entity red` is preceded by
                // an `operation red()` or a `namespace red` answered `Some(Operation)`
                // here and the sort stopped being a DATA sort — which flipped
                // `ProvidesNamesDataSort`, the "nothing is-a a data sort" refusal that
                // several soundness arguments in the typer cite. `/code-review` drove it:
                // declaration ORDER as the only varied axis moved the verdict.
                && self.has_kind(child_sym, SymbolKind::Entity)
            })
    }

    // ── Query ───────────────────────────────────────────────────

    /// Remove `id` from the `rules_by_functor` index without retracting the
    /// rule. WI-581 doc-fix: `rules_by_functor` is the *enumeration* index (what
    /// [`Self::rules_by_functor`] returns), NOT the SLD goal-resolution index —
    /// that is the *discrimination tree* (queried via `query_view`). The rule is
    /// left in the discrim tree and the KB, reachable by `try_resolve_symbol`
    /// (cite-resolution), `by_domain`, [`Self::live_rule_ids`], and
    /// direct `RuleId` access; SLD candidate selection is unaffected (it already
    /// drops equational heads via its `is_equation` filter in `resolve.rs`,
    /// indexed or not).
    ///
    /// What the unindex actually changes is the `rules_by_functor()` enumeration
    /// — notably `simp_rewrite`'s `@[simp]` gather
    /// (`has_simp_equations` and the eq-rule walk read `rules_by_functor(eq)`):
    /// after unindexing the cite-only equations, that bucket holds *only* the
    /// indexed `@[simp]` equations.
    ///
    /// Used for opt-in equational rules per WI-139: equational laws (head is an
    /// `=` / `<=>` application) without a `@[simp]` attribute are
    /// cite-required only and must not drive automatic `@[simp]` rewriting (which
    /// would loop on rules like `add_comm: add(a, b) = add(b, a)`).
    pub fn unindex_functor(&mut self, id: RuleId) {
        let head = self.rule_head(id);
        // WI-812: capture fact-ness before the borrow of `rules_by_functor` — the
        // rule is only unindexed, not retracted, so `is_fact` is still valid.
        let is_fact = self.is_fact(id);
        if let Term::Fn { functor, .. } = *self.terms.get(head) {
            let removed = if let Some(v) = self.rules_by_functor.get_mut(&functor) {
                let before = v.len();
                v.retain(|&rid| rid != id);
                before != v.len()
            } else {
                false
            };
            // WI-812: keep the `has_bodied_rule` gate in step with the bucket. A
            // non-directional equation (the only thing unindexed today, WI-139) is
            // a bodied rule under its `=` / `<=>` head functor, so unindexing it
            // must drop the gate — else `read_facts(eq)` would see a phantom bodied
            // rule. Guarded on `removed` so a later `retract` cannot double-count.
            if removed && !is_fact {
                self.dec_bodied_rule_count(functor);
            }
            // WI-665: defensive. `unindex_functor` is only ever called (WI-139) on
            // NON-directional equations, which the simp gate does NOT count, so this
            // never actually changes THAT gate today — but routing it through the
            // helper keeps the three mutation sites uniform and stays correct if a
            // directional head is ever unindexed. See
            // `invalidate_simp_gate_if_connective`.
            self.invalidate_simp_gate_if_connective(functor);
            // WI-20261010-ANK4X — likewise defensive, and for the same reason: this is a
            // second way out of `rules_by_functor`, which is the provision relation as
            // every walk of it reads it. A fact of that relation taken out of the
            // enumeration here leaves the provider index with it, or the two families
            // of readers would answer differently about one row.
            if removed && is_fact {
                if let Some(relation) = typing::ProvisionRelation::of_functor(self, functor) {
                    typing::unfile_provision_fact(self, relation, id);
                }
            }
        }
    }

    /// All active (non-retracted) rule/fact ids with a given top-level functor
    /// symbol — the *enumeration* index (cf. [`Self::unindex_functor`]). SLD goal
    /// resolution does not consult this; it matches via the discrimination tree.
    pub fn rules_by_functor(&self, sym: Symbol) -> Vec<RuleId> {
        self.rules_by_functor
            .get(&sym)
            .map(|v| {
                v.iter()
                    .copied()
                    .filter(|rid| !self.rules[rid.index()].retracted)
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Borrowing counterpart of [`Self::rules_by_functor`]: the active (non-retracted)
    /// rule/fact ids with top-level functor `sym`, yielded WITHOUT allocating a `Vec`.
    /// Same filter and order as the owned form. For read-only enumeration that reduces
    /// immediately — `.any()` / `.find()` / `.next()` (first / emptiness) — where it also
    /// SHORT-CIRCUITS. NOT usable when the loop body mutates the KB: the shared borrow
    /// this holds would conflict, so those callers keep the owned `rules_by_functor`.
    pub fn rules_by_functor_iter(&self, sym: Symbol) -> impl Iterator<Item = RuleId> + '_ {
        self.rules_by_functor
            .get(&sym)
            .into_iter()
            .flatten()
            .copied()
            .filter(move |rid| !self.rules[rid.index()].retracted)
    }

    /// Snapshot every active, indexed program clause under `sym`.
    pub fn program_clauses_by_functor(&self, sym: Symbol) -> Vec<ProgramClause> {
        self.rules_by_functor_iter(sym)
            .map(|rid| self.program_clause(rid))
            .collect()
    }

    /// Snapshot every active program clause in `domain`, preserving the
    /// historical `by_domain` enumeration order without exposing `RuleId`.
    pub fn program_clauses_by_domain(&self, domain: Symbol) -> Vec<ProgramClause> {
        self.by_domain(domain)
            .into_iter()
            .map(|rid| self.program_clause(rid))
            .collect()
    }

    /// WI-20261011-BVG8M — THE LAWS OF A SPEC: the clauses of every `rule` and
    /// `constraint` item WRITTEN in the spec's sort, in the order the source has them —
    /// one for each head of a rule written with several, under the one label.
    ///
    /// It is what the record of a `requires <SE>` clause STATES (proposal 030,
    /// "Per-clause registration": the conjunction of `SE`'s laws at the clause's
    /// bindings), so it is what a proof under that clause is owed as hypotheses.
    ///
    /// WRITTEN, and so read off the clause's ORIGIN and not off its shape. An
    /// operation's default body is stored in the same sort, as an equation too
    /// (`max(a, b) = if …`), and is no law: a carrier may supply its own `max`, so the
    /// equation does not hold of every provider. The loader derived that clause; the
    /// source wrote a law. A rule with no body and no equation declares its predicate
    /// and stores no clause at all (proposal 061).
    ///
    /// A `fact` is a law when it is an EQUATION: `fact lhs <=> rhs` is the equation
    /// `rule lhs <=> rhs` spells, and the loader reads the two as one. Any other fact
    /// in a spec's sort is a claim about values — an instance, a row — and states
    /// nothing of every provider.
    ///
    /// The spec's OWN laws: not those of a spec it requires or provides in turn.
    pub fn spec_laws(&self, spec: Symbol) -> Vec<SpecLaw> {
        self.by_domain(spec)
            .into_iter()
            .filter(|&rid| self.clause_origin(rid) == ClauseOrigin::Source)
            .filter_map(|rid| {
                let is_equation = self.has_equational_head(rid);
                let is_law = match self.rule_clause_kind(rid) {
                    ClauseKind::Rule | ClauseKind::Constraint => true,
                    ClauseKind::Fact => is_equation,
                    _ => false,
                };
                is_law.then(|| SpecLaw {
                    label: self.rule_label(rid),
                    site: self.rule_written_site(rid),
                    is_equation,
                    clause: self.program_clause(rid),
                })
            })
            .collect()
    }

    /// WI-812: whether `functor` currently has ANY indexed bodied rule (a rule
    /// with a non-empty body). O(1) — a single lookup of the `bodied_rule_counts`
    /// gate maintained at assert / retract / unindex, so [`Self::read_facts`]'s
    /// blanket bodied-rule refusal costs one map read instead of a
    /// `rules_by_functor` bucket scan with a per-row `is_fact`. It separates "is
    /// this functor a pure table?" (this gate) from "which rows match?" (the
    /// discrim query), so the blanket-vs-scoped refusal is a deliberate choice,
    /// not a scan artifact. cf. the cached WI-635 `head_has_vars` / WI-646 simp
    /// gate.
    pub fn has_bodied_rule(&self, functor: Symbol) -> bool {
        self.bodied_rule_counts
            .get(&functor)
            .is_some_and(|&c| c > 0)
    }

    /// WI-812: one more indexed bodied rule under `functor` — bump the
    /// [`Self::has_bodied_rule`] gate. Called from `push_value_head_entry` beside
    /// the `rules_by_functor` push.
    fn inc_bodied_rule_count(&mut self, functor: Symbol) {
        *self.bodied_rule_counts.entry(functor).or_insert(0) += 1;
    }

    /// WI-812: one fewer indexed bodied rule under `functor` — drop the
    /// [`Self::has_bodied_rule`] gate. Called from `retract` / `unindex_functor`
    /// ONLY when a bodied rule was actually removed from the bucket (the caller's
    /// `removed` guard), so the count never underflows: a present entry is ≥ 1
    /// (zero entries are pruned), and an absent entry is a no-op rather than a
    /// wrapping subtraction.
    fn dec_bodied_rule_count(&mut self, functor: Symbol) {
        if let Some(c) = self.bodied_rule_counts.get_mut(&functor) {
            *c -= 1;
            if *c == 0 {
                self.bodied_rule_counts.remove(&functor);
            }
        }
    }

    /// Every active clause of a given kind, as a WALK over all live clauses —
    /// deliberately NOT an index lookup (see the index-declaration comment for
    /// why no index on `clause_kind` is maintained). Linear in the clause count;
    /// its one production caller runs once per Z3 dispatch, where that cost is
    /// dwarfed by spawning the solver.
    pub fn clauses_of_kind(&self, kind: ClauseKind) -> Vec<RuleId> {
        self.live_rule_ids()
            .into_iter()
            .filter(|&rid| self.rule_clause_kind(rid) == kind)
            .collect()
    }

    /// All active rules/facts belonging to a given domain.
    pub fn by_domain(&self, domain: Symbol) -> Vec<RuleId> {
        self.by_domain
            .get(&domain)
            .map(|v| {
                v.iter()
                    .copied()
                    .filter(|rid| !self.rules[rid.index()].retracted)
                    .collect()
            })
            .unwrap_or_default()
    }

    // ── Rule accessors ───────────────────────────────────────────

    fn program_clause(&self, id: RuleId) -> ProgramClause {
        let rule = &self.rules[id.index()];
        ProgramClause {
            head: rule.head.clone(),
            // A goal is read as written: the citation marker it rides in to pass its callee
            // dictionaries (WI-20261102-ATVC1) is the resolver's, as the dictionaries are.
            body_nodes: typing::body_without_goal_markers(self, &rule.body_nodes),
            clause_kind: rule.clause_kind,
            domain: rule.domain,
            meta: rule.meta,
            shared_arity: rule.shared_arity,
            type_bounds: rule.type_bounds.clone(),
            frame_type_params: if rule.type_bounds.is_empty() {
                Vec::new()
            } else {
                // The same reversal `install_rule_type_bounds` keys a bound by: the
                // De Bruijn index of the global at `position` is `len - 1 - position`.
                let len = rule.globals.len();
                rule.globals
                    .iter()
                    .enumerate()
                    .filter_map(|(position, vid)| {
                        self.type_param_of_canonical_var(*vid)
                            .map(|param| ((len - 1 - position) as u32, param))
                    })
                    .collect()
            },
        }
    }

    /// Get the head of a rule/fact as a hash-consed `TermId`. The head is stored
    /// carrier-agnostically (`Value`, WI-348 Phase B); the universal case is
    /// `Value::Term`. This is the **single** term-only head reader (WI-348 folded
    /// the former `head_term_id` helper in here — there is no generic "head →
    /// TermId" operation, since a value-fact head has no `TermId`). **Panics on a
    /// value-fact head** (`Value::Entity` / `Value::Node`): the panic is the
    /// deliberate trip-wire — a value fact must never reach a term-only head
    /// reader; carrier-agnostic readers use `rule_head_value` / `TermView`. (The
    /// `is_equation` bug was exactly such a leak, surfaced by this panic, then fixed.)
    ///
    /// WI-663 migrated every reader that **enumerates arbitrary rules** (the
    /// `rules_by_functor` / `by_domain` scans that read a reflect-fact head's
    /// structure — `SortInfo` / `ProofRecord` / `Modifiable` / entity-ctor walks,
    /// and the `@[simp]`-equation readers `stored_lhs_functor` / `open_equation`)
    /// onto the graceful `fact_head_term` (skip a value head), matching the WI-659
    /// sort-alias skip. So the surviving callers here are **term-only by
    /// construction** — persistence (the persist API keys on `TermId`, so a value
    /// head cannot enter the store; a *silent* skip there would unsoundly drop a
    /// retrieved fact, hence the loud panic is kept), `unindex_functor` (WI-139
    /// equations), the by-`domain` *bodied-rule* readers (facts, incl. value
    /// facts, are pre-skipped), and heads already gated upstream. A value head
    /// reaching one of those is a genuine kernel-invariant violation the panic
    /// should surface loudly.
    pub fn rule_head(&self, id: RuleId) -> TermId {
        match &self.rules[id.index()].head {
            crate::eval::value::Value::Term { id: t, .. } => *t,
            other => panic!(
                "rule_head: head is not a Term carrier — a value fact reached a \
                 term-only head reader (WI-348); read via `rule_head_value` / \
                 `TermView` instead: {}",
                other.type_name(),
            ),
        }
    }

    /// Get the head of a rule as a carrier-agnostic `Value` (WI-348). The
    /// universal case is `Value::Term`; a value fact (e.g. an `OperationInfo`
    /// carrying a `denoted` effect label) carries a `Value::Entity` / `Value::Node`.
    /// Readers that must tolerate both carriers walk this via `TermView` rather
    /// than calling the panicking `rule_head` term-only reader.
    pub fn rule_head_value(&self, id: RuleId) -> &crate::eval::value::Value {
        &self.rules[id.index()].head
    }

    /// The head of a fact as a ground hash-consed `TermId`, or `None` if it is a
    /// value fact (a `Value::Node`/`Value::Entity`-carrying head — WI-348/WI-366).
    /// The carrier-agnostic skip for the term-only readers of the sort-relation
    /// reflect facts (`SortAlias` / `SortRequiresInfo` / `SortProvidesInfo`): a
    /// value head has no `TermId`, so a term-only reader treats `None` as "skip
    /// this fact" — occurrence-based handling is gated effect-expressions-as-types
    /// work (the producer surfaces a diagnostic). Avoids the `rule_head` panic
    /// on a value head.
    pub fn fact_head_term(&self, id: RuleId) -> Option<TermId> {
        match &self.rules[id.index()].head {
            crate::eval::value::Value::Term { id: t, .. } => Some(*t),
            _ => None,
        }
    }

    /// Does `view` — on any carrier — hold a variable `pred` answers for? Walked as
    /// [`Self::collect_vars`] walks, and stops at the first: a yes-or-no question about a
    /// value's variables allocates no list of them.
    pub(crate) fn mentions_var<V: term_view::TermView>(
        &self,
        view: &V,
        pred: &dyn Fn(Var) -> bool,
    ) -> bool {
        if let Some(v) = view.index_var(self) {
            return pred(v);
        }
        self.structural_child_views(view)
            .iter()
            .any(|child| self.mentions_var(child, pred))
    }

    /// Proposal 074 stage 4 (WI-20261113-5CZ9F) — does `view`, on any carrier, name the type
    /// parameter `param` anywhere in it: by name (a bare name or its nullary application), or
    /// as the parameter's canonical variable — inside an arrow, a tuple and an effect row as at
    /// the top. Walked as [`Self::mentions_var`] walks.
    pub(crate) fn view_names_param<V: term_view::TermView>(&self, view: &V, param: Symbol) -> bool {
        let param = self.canonical_sort_sym(param);
        match view.head(self) {
            term_view::ViewHead::Ident(s) | term_view::ViewHead::Functor { functor: s, .. }
                if self.canonical_sort_sym(s) == param =>
            {
                return true;
            }
            term_view::ViewHead::Var(Var::Global(v))
                if self.type_param_of_canonical_var(v).map(|p| self.canonical_sort_sym(p)) == Some(param) =>
            {
                return true;
            }
            _ => {}
        }
        self.structural_child_views(view)
            .iter()
            .any(|child| self.view_names_param(child, param))
    }

    /// Does `view` — on any carrier — hold a `Var::DeBruijn` anywhere in it?
    pub(crate) fn mentions_debruijn<V: term_view::TermView>(&self, view: &V) -> bool {
        self.mentions_var(view, &|v| matches!(v, Var::DeBruijn(_)))
    }

    /// WI-714 — whether `tid` contains ANY `Var::DeBruijn` (recursively). A rule
    /// head slot that is a bare `DeBruijn` is a free column; a slot that is a
    /// COMPOUND term MENTIONING a DeBruijn (`some(?x)`) cannot be spliced verbatim
    /// into a runnable query goal — its raw DeBruijn would unify reflexively-only
    /// (`kb/resolve.rs` `unify_match_values`) and silently yield zero solutions — so
    /// `build_relation_value` / `relation_clause_columns` reject it loudly. A fully
    /// GROUND compound (`pair(1, 2)`, no DeBruijn) is a legitimate filter and passes.
    pub(crate) fn term_mentions_debruijn(&self, tid: TermId) -> bool {
        self.mentions_debruijn(&tid)
    }

    /// The named args of a fact head when it is a ground `Term::Fn`, else `None`
    /// (a value head, or a non-`Fn` term). An owned clone — the carrier-agnostic
    /// skip peer of [`Self::fact_head_term`] for readers that pull named fields
    /// (`sort_ref` / `spec`) off a sort-relation reflect fact.
    pub fn fact_head_named_args(&self, id: RuleId) -> Option<SmallVec<[(Symbol, TermId); 2]>> {
        match self.get_term(self.fact_head_term(id)?) {
            Term::Fn { named_args, .. } => Some(named_args.clone()),
            _ => None,
        }
    }

    /// Whether a rule id refers to a live (non-retracted) rule. Out-of-bounds
    /// ids return false. Use before reading rule fields when the caller
    /// can't guarantee the id was just produced.
    pub fn is_rule_alive(&self, id: RuleId) -> bool {
        self.rules
            .get(id.index())
            .map(|r| !r.retracted)
            .unwrap_or(false)
    }

    /// Whether a rule is a fact — i.e. has an empty body. Backed by the
    /// occurrence body (`body_nodes`), the sole body representation (WI-246).
    pub fn is_fact(&self, id: RuleId) -> bool {
        self.rules[id.index()].body_nodes.is_empty()
    }

    /// WI-635: whether the stored head carries any `Var::Global` (is non-ground),
    /// read off the cached `head_vars` list set at assert — so the resolver's
    /// fact fast-path gate never walks a (potentially large) head per match. A
    /// var-headed arity-0 fact reads `true` and must NOT take the raw-bind
    /// fast-path — it freshens its head vars per match through `with_fresh_vars`
    /// like any bodyless rule, so two goals matching it bind independently rather
    /// than aliasing the fact's persistent VarIds.
    pub fn rule_head_has_vars(&self, id: RuleId) -> bool {
        !self.rules[id.index()].head_vars.is_empty()
    }

    /// WI-246: the rule body atoms as `NodeOccurrence`s (empty for facts) — the
    /// sole body representation. The form the resolver opens as goals and the
    /// typer / `simp_rewrite` walk.
    pub fn rule_body_nodes(&self, id: RuleId) -> &[Rc<NodeOccurrence>] {
        &self.rules[id.index()].body_nodes
    }

    /// WI-282: replace a rule's body atoms with their typer-rewritten form (the
    /// rule-body peer of [`Self::set_op_body_node`]). Used after dot dispatch rewrites a
    /// body's `Expr::DotApply` to its `Apply`/`field_access` form. Dispatch never
    /// changes a body's variable set (the receiver var is reused, the synthesized
    /// field-name is a `Ref` constant), so the rule's `arity`/`globals`/
    /// `shared_arity` stay valid and the head-indexed discrim entry is untouched.
    pub fn set_rule_body_nodes(&mut self, id: RuleId, body_nodes: Vec<Rc<NodeOccurrence>>) {
        // WI-812: the `has_bodied_rule` gate (`bodied_rule_counts`) tracks
        // body-emptiness ONLY at assert / retract / unindex. This is a 1:1 atom
        // rewrite (dispatch never adds/removes atoms), so fact-ness must not flip —
        // assert it loudly, else a future body-emptiness-changing caller would
        // silently desync the gate.
        debug_assert_eq!(
            self.rules[id.index()].body_nodes.is_empty(),
            body_nodes.is_empty(),
            "set_rule_body_nodes must not flip a rule's fact-ness (WI-812 has_bodied_rule \
             gate is not maintained here)",
        );
        self.rules[id.index()].body_nodes = body_nodes;
    }

    /// WI-742 (proposal 060 §2) — PREPEND generated goals to a clause body,
    /// maintaining the WI-812 `has_bodied_rule` gate when the clause was body-less.
    ///
    /// SEPARATE FROM [`Self::set_rule_body_nodes`], which is a 1:1 atom rewrite and
    /// asserts that fact-ness cannot flip. This one is the case that assertion was
    /// written to catch, handled rather than forbidden: `rule p(?x: T) :- true` folds
    /// to an EMPTY body (§6.1 — `true` is the empty conjunction), and the typed head's
    /// generated `domain(?x, T)` guard is what turns it back into a rule. Keeping the
    /// two methods apart is what stops the existing caller's guarantee from being
    /// weakened by this one's need.
    ///
    /// ONLY THE GATE NEEDED MAINTAINING when this was written, measured rather than
    /// assumed: `fact_dedup` / `value_fact_dedup` are filled by `assert_fact*`, not by
    /// `push_value_head_entry`, so a loader-asserted body-less RULE is in neither; and
    /// the resolver's raw-bind fact fast-path is gated on GROUND arity-0, which a
    /// var-headed clause is not. `bodied_rule_counts` was the one index keyed on
    /// fact-ness at assert time; the provider index is a second
    /// ([`Self::clause_became_bodied`]).
    pub(crate) fn prepend_generated_body_goals(
        &mut self,
        id: RuleId,
        goals: Vec<Rc<NodeOccurrence>>,
    ) {
        if goals.is_empty() {
            return;
        }
        let was_fact = self.rules[id.index()].body_nodes.is_empty();
        let mut body = goals;
        body.append(&mut self.rules[id.index()].body_nodes);
        self.rules[id.index()].body_nodes = body;
        if was_fact {
            self.clause_became_bodied(id);
        }
    }

    /// A body-less clause has just gained its first goal: what was keyed on its
    /// fact-ness when it was stored is put right, exactly where the assert would have
    /// put it had the clause arrived bodied. Two indexes are keyed that way —
    /// `bodied_rule_counts` (the WI-812 gate, which counts indexed bodied rules per head
    /// functor) and, since WI-20261010-ANK4X, the provider index, which files a FACT of
    /// the provision relation or of its conditions and to which a rule under either
    /// functor is no row. The two generated-goal doors — the prepend above, the append
    /// below — are the only places a clause's fact-ness changes.
    fn clause_became_bodied(&mut self, id: RuleId) {
        let head = self.rules[id.index()].head.clone();
        if let Some(f) = term_view::TermView::head(&head, self).functor_sym() {
            self.inc_bodied_rule_count(f);
            if let Some(relation) = typing::ProvisionRelation::of_functor(self, f) {
                typing::unfile_provision_fact(self, relation, id);
            }
        }
    }

    /// WI-743 — the APPEND peer of [`Self::prepend_generated_body_goals`], for the
    /// generated goal whose placement is the OTHER end of the body.
    ///
    /// The two placements are not a style choice and the split is measured (settled
    /// design §3): the WI-742 conformance guard is PREPENDED, because in mode (in) it
    /// prunes at the earliest point the binding exists and in mode (out) it only
    /// suspends; the WI-743 member goal is APPENDED, because it GENERATES, and a
    /// generator ahead of the body enumerates a recursive type forever before the body
    /// can prune it — `word(?w) :- domain(?w, List[T = Letter]), ?w <=> [?, ?, ?]` did
    /// not terminate where its twin with the goal last answers 27 and stops.
    ///
    /// Same fact-ness bookkeeping as the prepend, for the same reason: a body-less
    /// clause that gains its first goal here has become bodied, and the WI-812 gate
    /// counts indexed bodied rules per head functor.
    pub(crate) fn append_generated_body_goals(
        &mut self,
        id: RuleId,
        goals: Vec<Rc<NodeOccurrence>>,
    ) {
        if goals.is_empty() {
            return;
        }
        let was_fact = self.rules[id.index()].body_nodes.is_empty();
        self.rules[id.index()].body_nodes.extend(goals);
        if was_fact {
            self.clause_became_bodied(id);
        }
    }

    /// Which syntactic form produced this clause — see [`ClauseKind`] (WI-922).
    pub fn rule_clause_kind(&self, id: RuleId) -> ClauseKind {
        self.rules[id.index()].clause_kind
    }

    /// Get the domain of a rule — the enclosing namespace/sort it was
    /// declared in, as a `Symbol`.
    ///
    /// A domain is a NAME, not a term: a rule belongs to exactly one
    /// namespace-or-sort, which the loader always spells as a bare identifier.
    /// It was a `TermId` (a nullary `Term::Fn` wrapping this very symbol) until
    /// every reader — `by_domain`, the requires-guard in `resolve.rs`, the
    /// `@[simp]` enclosing-sort guard, `anthill-stl`'s clause reader — unwrapped
    /// it back to the functor through a three-arm `Fn | Ref | Ident` match whose
    /// non-name arms silently `continue`d. The shape was measured across the
    /// whole workspace suite before the change: every domain was a nullary `Fn`,
    /// so the unwrap was total and the fallthrough arms were dead. Carrying the
    /// symbol makes that true by type and deletes the four unwraps.
    pub fn rule_domain(&self, id: RuleId) -> Symbol {
        self.rules[id.index()].domain
    }

    /// The symbol a NAME term denotes — the single `TermId → Symbol` bridge for
    /// the SCOPE/DOMAIN positions, where a term is only ever a bare name
    /// (`make_name_term` / `name_to_sort_term` build exactly a nullary
    /// `Term::Fn`; `Ref`/`Ident` are the same name in the carriers the
    /// parse/reflect sides use).
    ///
    /// Panics on anything else. Every caller holds a term IT built from a name
    /// (`make_name_term` / `name_to_sort_term`), so a non-name is an internal
    /// invariant violation, not bad user input.
    ///
    /// Do NOT reach for this on a term that came from USER SYNTAX. A
    /// `provides Stack[T = Int64] … end` spec lowers to a SortView APPLICATION,
    /// and calling this on it turned valid source into a process abort with no
    /// `path:line:col` — the WI-745 convention for anything a user can trigger is
    /// a `LoadError::Located`. Derive the name from the written name instead
    /// (see `load_provides_block`).
    pub fn name_term_sym(&self, term: TermId) -> Symbol {
        match self.terms.get(term) {
            Term::Fn {
                functor,
                pos_args,
                named_args,
            } if pos_args.is_empty() && named_args.is_empty() => *functor,
            Term::Ref(s) | Term::Ident(s) => *s,
            other => panic!(
                "name_term_sym: {term:?} is not a name term ({other:?}) — a scope \
                 or domain must be a bare identifier"
            ),
        }
    }

    /// Get the meta of a rule.
    pub fn rule_meta(&self, id: RuleId) -> Option<TermId> {
        self.rules[id.index()].meta
    }

    // ── Fact accessors (aliases for rule accessors) ──────────────

    /// Get the head term of a fact (alias for `rule_head`).
    pub fn fact_term(&self, id: RuleId) -> TermId {
        self.rule_head(id)
    }

    /// Which syntactic form produced this fact (alias for `rule_clause_kind`).
    pub fn fact_clause_kind(&self, id: RuleId) -> ClauseKind {
        self.rule_clause_kind(id)
    }

    /// Get the domain of a fact (alias for `rule_domain`).
    pub fn fact_domain(&self, id: RuleId) -> Symbol {
        self.rule_domain(id)
    }

    /// Get the meta of a fact (alias for `rule_meta`).
    pub fn fact_meta(&self, id: RuleId) -> Option<TermId> {
        self.rule_meta(id)
    }

    // ── Sort management queries ──────────────────────────────────

    /// WI-240 — look up the runtime target op for a spec op dispatched
    /// onto impl sort `impl_sort`. `op_short` is the spec op's short
    /// name symbol (e.g. `lt`). Returns `S.<op>` when the impl
    /// overrides with a runnable body, the spec op itself when it
    /// relies on the spec's rewrite-rule default, or `None` when the
    /// impl carries no entry for `op_short` (the impl doesn't claim to
    /// provide this spec — the typer rejects such dispatches before
    /// this lookup). Direct table read, no string concatenation.
    pub fn sort_ops_lookup(&self, impl_sort: Symbol, op_short: Symbol) -> Option<Symbol> {
        let key = self.canonical_sort_sym(impl_sort);
        self.sort_ops.by_impl.get(&Decl::of(key))?.get(&op_short).copied()
    }

    /// WI-577 — every target op sort `impl_sort` provides in its `sort_ops`
    /// table (the stored `S.<op>` override or inherited spec-op entry). The bulk
    /// face of [`Self::sort_ops_lookup`] (one key), backing `Dictionary.ops`'s
    /// enumeration — which resolves each target through
    /// [`typing::resolve_op_target`], so the raw (possibly placeholder) entry is
    /// what this returns. Empty vec when the impl carries no row; order is
    /// unspecified (a `HashMap` walk) — the enumeration is a set, not a sequence.
    pub fn sort_ops_for_impl(&self, impl_sort: Symbol) -> Vec<Symbol> {
        let key = self.canonical_sort_sym(impl_sort);
        self.sort_ops
            .by_impl
            .get(&Decl::of(key))
            .map(|m| m.values().copied().collect())
            .unwrap_or_default()
    }

    /// Every `(impl sort, short name, target)` row of the table, the impl sort as it is keyed
    /// (canonical, plain). For `typing::record_members_that_supply_nothing`, which reads the
    /// whole of it once per build.
    pub(crate) fn sort_ops_rows(&self) -> Vec<(Symbol, Symbol, Symbol)> {
        self.sort_ops
            .by_impl
            .iter()
            .flat_map(|(decl, m)| m.iter().map(move |(&short, &op)| (decl.sym(), short, op)))
            .collect()
    }

    /// WI-20261020-NNQ1S — does `carrier`'s own member of `spec_op`'s short name supply
    /// NOTHING to `spec_op` ([`SortOpsTable::supplies_nothing`])? Read by
    /// `typing::carrier_own_op` alone.
    pub(crate) fn own_member_supplies_nothing(&self, carrier: Symbol, spec_op: Symbol) -> bool {
        !self.sort_ops.supplies_nothing.is_empty()
            && self.sort_ops.supplies_nothing.contains(&(
                self.canonical_sort_sym(carrier),
                self.canonical_sym(spec_op),
            ))
    }

    /// WI-20261020-NNQ1S — replace [`SortOpsTable::supplies_nothing`]. Called only by
    /// `typing::record_members_that_supply_nothing`.
    pub(crate) fn set_members_that_supply_nothing(&mut self, pairs: HashSet<(Symbol, Symbol)>) {
        self.sort_ops.supplies_nothing = pairs;
    }

    /// WI-20261126-Q1WE9 — does `witness`'s own member of `spec_op`'s short name supply NOTHING
    /// to `spec_op` at the witness provision `row` ([`SortOpsTable::witness_supplies_nothing`])?
    pub(crate) fn witness_member_supplies_nothing(
        &self,
        witness: Symbol,
        spec_op: Symbol,
        row: RuleId,
    ) -> bool {
        !self.sort_ops.witness_supplies_nothing.is_empty()
            && self.sort_ops.witness_supplies_nothing.contains(&(
                self.canonical_sort_sym(witness),
                self.canonical_sym(spec_op),
                row,
            ))
    }

    /// WI-20261126-Q1WE9 — replace [`SortOpsTable::witness_supplies_nothing`]. Called only by
    /// `typing::record_members_that_supply_nothing`.
    pub(crate) fn set_witness_members_that_supply_nothing(
        &mut self,
        triples: HashSet<(Symbol, Symbol, RuleId)>,
    ) {
        self.sort_ops.witness_supplies_nothing = triples;
    }

    /// WI-240 — record a `(impl_sort, op_short) → target` entry. Called
    /// only by `load::build_sort_ops_table`.
    pub(crate) fn insert_sort_op(&mut self, impl_sort: Symbol, op_short: Symbol, target: Symbol) {
        let key = self.canonical_sort_sym(impl_sort);
        self.sort_ops
            .by_impl
            .entry(Decl::of(key))
            .or_default()
            .insert(op_short, target);
    }

    /// WI-616 — record a `value-head functor → carrier's eq` dispatch
    /// entry. Called only by `load::build_eq_dispatch_index`.
    pub(crate) fn insert_eq_dispatch(&mut self, functor: Symbol, target: Symbol) {
        self.sort_ops.eq_dispatch.insert(functor, target);
    }

    /// The `eq` `carrier`'s equality dispatches to, whatever its values are made of
    /// ([`SortOpsTable::carrier_eq_member`]); `None` for a carrier compared by structure or
    /// with two suppliers.
    pub(crate) fn carrier_eq_member(&self, carrier: Symbol) -> Option<Symbol> {
        self.sort_ops
            .carrier_eq_member
            .get(&self.canonical_sort_sym(carrier))
            .copied()
    }

    /// Forget which members are a carrier's `eq` ([`Self::is_lawful_eq_member`]), ahead of the
    /// load's rebuild of the index, which may give a carrier `Eq`.
    pub(crate) fn clear_eq_members(&mut self) {
        self.sort_ops.eq_members.clear();
        self.sort_ops.eq_carriers.clear();
        self.sort_ops.carrier_eq_member.clear();
    }

    /// Record that `sort` provides `Eq`, and how ([`Self::dictionary_is_lawful`]). Called only
    /// by `load::build_eq_dispatch_index`.
    pub(crate) fn note_eq_carrier(&mut self, sort: Symbol, how: crate::kb::load::CarrierEq) {
        let canon = self.canonical_sort_sym(sort);
        self.sort_ops.eq_carriers.insert(canon, how);
    }

    /// Is every value of the instance `dict` names equal to itself by `Eq`'s law? Its provider
    /// provides `Eq`, or provides it under a condition and every dictionary the provision's
    /// conditions are filled with is such an instance (each such condition in the library is
    /// `Eq` of the sort's parameters, as [`crate::kb::load::EqProviders::type_is_self_equal_by_law`]
    /// reads a type). Read off the dictionary the typer built, never off a value.
    pub(crate) fn dictionary_is_lawful(&self, dict: &crate::eval::dictionary::Dictionary) -> bool {
        use crate::kb::load::CarrierEq;
        match self.sort_ops.eq_carriers.get(&self.canonical_sort_sym(dict.impl_sort())) {
            Some(CarrierEq::Unconditional) => true,
            Some(CarrierEq::Conditional) => {
                (0..dict.arity()).all(|k| dict.sub(k).is_some_and(|sub| self.dictionary_is_lawful(&sub)))
            }
            None => false,
        }
    }

    /// Does the law `eq_refl` answer an equality call classified `class` on identical operands
    /// (kernel-language.md §8.3)? Read off what the typer decided: the member the call is
    /// pinned to and, for a member derived field by field, the dictionary it is entered with.
    /// A member with type parameters of its own keeps the law at an equality call, which the
    /// typer pins to it only at one of its carriers. `false` for a call classified any other
    /// way, whose member is chosen where it runs.
    pub(crate) fn eq_call_law(&self, class: &crate::kb::typing::CallClass) -> bool {
        use crate::kb::typing::{CallClass, CalleeFrame};
        let (member, dict) = match class {
            CallClass::PinNow { impl_op_sym, .. } => (*impl_op_sym, None),
            CallClass::ConcreteApplyWithin {
                fn_target_sym, frame, ..
            } => (
                *fn_target_sym,
                match frame {
                    CalleeFrame::Dict(d) => Some(*d),
                    _ => None,
                },
            ),
            _ => return false,
        };
        match self.eq_law_of_member(member) {
            EqLaw::Always | EqLaw::AtItsCarriers => true,
            EqLaw::Never => false,
            EqLaw::ByItsFields => dict
                .and_then(|d| crate::eval::dictionary::Dictionary::from_view(self, &d))
                .is_some_and(|d| self.dictionary_is_lawful(&d)),
        }
    }

    /// Record `member` as the `eq` of `carrier`, with where the law decides its call there.
    /// A member several carriers share takes the narrowest. Keyed under the symbol and its
    /// canonical copy, so [`Self::eq_law_of_member`] reads the symbol a call holds without
    /// canonicalizing it. Called only by `load::build_eq_dispatch_index`.
    pub(crate) fn note_eq_member(&mut self, carrier: Symbol, member: Symbol, law: EqLaw) {
        let carrier = self.canonical_sort_sym(carrier);
        self.sort_ops.carrier_eq_member.insert(carrier, member);
        let canon = self.canonical_sym(member);
        for key in [member, canon] {
            let entry = self.sort_ops.eq_members.entry(key).or_insert(EqLaw::Always);
            *entry = match (*entry, law) {
                (EqLaw::Never, _) | (_, EqLaw::Never) => EqLaw::Never,
                (EqLaw::AtItsCarriers, EqLaw::ByItsFields)
                | (EqLaw::ByItsFields, EqLaw::AtItsCarriers) => EqLaw::Never,
                (EqLaw::AtItsCarriers, _) | (_, EqLaw::AtItsCarriers) => EqLaw::AtItsCarriers,
                (EqLaw::ByItsFields, _) | (_, EqLaw::ByItsFields) => EqLaw::ByItsFields,
                (EqLaw::Always, EqLaw::Always) => EqLaw::Always,
            };
        }
    }

    /// Is `op` an `eq` or `hash` member the derivation gave a composite
    /// ([`Self::derived_members`])?
    ///
    /// Asked on the paths every `=` takes, so it reads the symbol as given: the set holds
    /// each member under its symbol and its canonical copy.
    pub fn is_derived_member(&self, op: Symbol) -> bool {
        self.derived_members.contains(&op)
    }

    /// Where the law `eq_refl` answers `true` for a call of `op` on identical operands without
    /// running it (kernel-language.md §8.3), as the resolver's semantic equality does
    /// ([`Self::sem_eq_values`], reflexivity): `Never` for an operation that is no carrier's
    /// `eq`. One hash probe of the symbol the call holds.
    pub(crate) fn eq_law_of_member(&self, op: Symbol) -> EqLaw {
        self.sort_ops
            .eq_members
            .get(&op)
            .copied()
            .unwrap_or(EqLaw::Never)
    }

    /// The sort of tuple types (proposal 004's extension), whose derived instances of
    /// `PartialEq` and `Eq` hold one sub-dictionary per component; `None` in a KB without the
    /// prelude.
    pub(crate) fn named_tuple_sort(&self) -> Option<Symbol> {
        self.try_resolve_symbol("anthill.prelude.NamedTuple")
    }

    /// Is `sort` [`Self::named_tuple_sort`]?
    pub(crate) fn is_named_tuple_sort(&self, sort: Symbol) -> bool {
        // The name first: the sort's own is read on every dictionary entered.
        self.local_name_of(sort) == "NamedTuple"
            && self.named_tuple_sort()
            .is_some_and(|n| self.canonical_sort_sym(n) == self.canonical_sort_sym(sort))
    }

    /// Is `op` the `eq` some carrier's equality is dispatched to? The one operation a
    /// call runs by its clauses (eval's `eq_bridge_target`), asked where a call to an
    /// operation with clauses and nothing else is judged. A walk of the index's values:
    /// its caller has already found the operation to be clause-defined, which almost no
    /// call's target is.
    pub(crate) fn is_eq_dispatch_target(&self, op: Symbol) -> bool {
        let op = self.canonical_sym(op);
        self.sort_ops
            .eq_dispatch
            .values()
            .any(|target| self.canonical_sym(*target) == op)
    }

    /// WI-860 — install the materialized `default_provider` relation (058 §3.6).
    /// WI-1033 / WI-862 — THE ONE OWNER of the `provides`-clause numbering, across every
    /// file. Both openers of a provision ask here; see the field's comment for why the
    /// counter cannot live on the per-file `Loader`.
    /// Proposal 066 §7.5 — record one `provides spec` clause of `carrier`, written or
    /// derived: `spec_view` is the view the provision row holds, `site` where it was
    /// written.
    pub(crate) fn record_provides_clause(
        &mut self,
        carrier: Symbol,
        spec: Symbol,
        spec_view: crate::eval::value::Value,
        conditions: Vec<crate::eval::value::Value>,
        site: Option<crate::span::SourceSpan>,
    ) {
        let key = (
            self.canonical_sort_sym(carrier),
            self.canonical_sort_sym(spec),
        );
        // ONE entry per conditions, whoever filed the clause: a written clause and a derived
        // one with the same conditions are one entry. That is what makes a later load's
        // identical restatement of an earlier provision, derived or written, no change to the
        // equality closure (kernel-language §8.3, WI-20261102-YX17K). The entries are keyed by
        // PROVIDER, and the dictionary layout reads the count (`provision_layout_key`). Kept
        // apart, MEASURED: `wi_szkv7_later_equality_test`'s three `…_is_accepted` rows (two
        // restatements, an earlier sort witnessing a later one's equality) are refused and its
        // `…_provision_binding_an_eq_…` reports the derived row changed;
        // and a provider's written clause at another carrier and its own derived row put
        // `wi_hwd8a_…::a_written_sort_domain_at_a_tuple_is_refused`'s SHED7 layout out.
        let known = self.provides_clause_counts.get(&key).is_some_and(|seen| {
            seen.iter().any(|c| {
                c.conditions.len() == conditions.len()
                    && c.conditions
                        .iter()
                        .zip(&conditions)
                        .all(|(a, b)| crate::kb::term_view::views_structurally_equal(self, a, b))
            })
        });
        if !known {
            self.provides_clause_counts.entry(key).or_default().push(ProvisionClause {
                conditions,
                spec_view,
                site,
            });
        }
    }

    /// Every recorded `provides` clause with its (carrier, spec) key, canonical, and its
    /// place among that key's clauses: the keys in symbol order, each key's clauses as
    /// recorded — an order a refusal that names them can be reported in
    /// (`typing::sealed`).
    pub(crate) fn provision_clauses(&self) -> Vec<(Symbol, Symbol, usize, &ProvisionClause)> {
        let mut keys: Vec<(Symbol, Symbol)> = self.provides_clause_counts.keys().copied().collect();
        keys.sort_by_key(|(carrier, spec)| (carrier.index(), spec.index()));
        keys.into_iter()
            .flat_map(|key| {
                self.provides_clause_counts[&key]
                    .iter()
                    .enumerate()
                    .map(move |(place, clause)| (key.0, key.1, place, clause))
            })
            .collect()
    }

    /// How many clauses are recorded for each (carrier, spec): what a seal keeps, to tell
    /// a later load's clause from a sealed one's.
    pub(crate) fn provision_clause_counts(&self) -> HashMap<(Symbol, Symbol), usize> {
        self.provides_clause_counts
            .iter()
            .map(|(key, clauses)| (*key, clauses.len()))
            .collect()
    }

    /// WI-20260919-9KYPA — the PROBE face of
    /// [`typing::provision_is_conditional`]: does `carrier` provide `spec` only under
    /// conditions? `pub` because the distinction is the subject of an acceptance a test
    /// crate has to be able to make — `Eq` ⊥ `NonEq` now admits a CONDITIONAL pair at one
    /// carrier and still refuses an UNCONDITIONAL one, and a test that could not tell the
    /// two apart would assert the admission without the refusal.
    pub fn provision_has_conditions(&self, carrier: Symbol, spec: Symbol) -> bool {
        typing::provision_is_conditional(self, carrier, spec)
    }

    /// Does `carrier` provide `spec` — by a provision of its own, written or derived, or
    /// through one (`typing::sort_provides`, the transitive relation the typer reads)?
    /// For a test that a derivation happened; the typer asks the relation directly.
    pub fn sort_provides(&self, carrier: Symbol, spec: Symbol) -> bool {
        typing::sort_provides(self, carrier, spec)
    }

    /// Proposal 066 §7.5 — how many written clauses of `carrier` provide `spec`.
    pub fn provides_clause_count(&self, carrier: Symbol, spec: Symbol) -> u32 {
        let key = (
            self.canonical_sort_sym(carrier),
            self.canonical_sort_sym(spec),
        );
        self.provides_clause_counts
            .get(&key)
            .map_or(0, |s| s.len() as u32)
    }

    /// WI-20260925-P5G39 — does one of `carrier`'s written clauses provide `spec` with NO
    /// condition? Such a clause makes the provision hold outright, beside any conditioned
    /// ones (`alternative_condition_goals` reads it the same way), so a check of the
    /// provision's contract must also be made assuming nothing. Asked of the clause record
    /// itself rather than as a count difference: two clauses writing the SAME conditions
    /// are one entry there and two groups in `provision_conditions`.
    pub(crate) fn provides_unconditioned_clause(&self, carrier: Symbol, spec: Symbol) -> bool {
        let key = (
            self.canonical_sort_sym(carrier),
            self.canonical_sort_sym(spec),
        );
        self.provides_clause_counts
            .get(&key)
            .is_some_and(|clauses| clauses.iter().any(|c| c.conditions.is_empty()))
    }

    pub(crate) fn next_provides_clause_index(&mut self, scope: ScopeId) -> usize {
        let seen = self.provides_clause_seen.entry(scope).or_insert(0);
        let clause = *seen;
        *seen += 1;
        clause
    }

    /// Called only by `defaults::build_default_provider_index`.
    pub(crate) fn set_default_provider_index(&mut self, index: defaults::DefaultProviderIndex) {
        self.default_providers = Some(index);
    }

    /// WI-860 — the materialized `default_provider` relation, or `None` on a KB whose
    /// load never built it. Callers must NOT read `None` as "no defaults": the two are
    /// different answers, and 058 rung 2a (WI-861) must fall through to tier 3 on the
    /// first while taking the silent answer on an empty second.
    pub fn default_provider_index(&self) -> Option<&defaults::DefaultProviderIndex> {
        self.default_providers.as_ref()
    }

    /// Canonicalize any symbol to the single resolved `Symbol` for its
    /// qualified name. The same logical entity (sort, operation, rule head
    /// functor, …) can be interned under several `Symbol`s — e.g. an
    /// unresolved scan-time copy and the resolved load-time copy;
    /// `by_qualified_name` maps the QN to one canonical resolved symbol.
    ///
    /// CAVEAT: this bridges only *same-FQN* copies. A symbol whose
    /// `qualified_name_of` is a *short* name or a *mis-qualified* string has
    /// no `by_qualified_name` entry under that key, so this falls through to
    /// the identity (`unwrap_or(sym)`) and does NOT bridge it to the
    /// canonical copy. Such a divergence must therefore be fixed at the
    /// *producer* (resolve the functor before it is stored/queried), never
    /// papered over by a `canonical_sym` call at the consumer — see WI-581
    /// and the `push_value_head_entry` guardrail.
    ///
    /// THE FACE IS KEPT (WI-20260902-JB6RS). The map holds declarations, so it answers
    /// the PLAIN copy; a constructor's type face is a different identity over the same
    /// declaration, and canonicalizing it must not turn the type back into the
    /// constructor — a fact headed by `Foo†` is filed under `Foo†`, and the WI-581
    /// guardrail compares a head with its canonical image.
    pub(crate) fn canonical_sym(&self, sym: Symbol) -> Symbol {
        // A name an operation's signature declares is its own image: the map can hold a
        // sort member of the same qualified name for it (`SymbolTable::define`).
        if self.symbols.is_operation_place(sym) {
            return sym;
        }
        let qn = self.qualified_name_of(sym);
        let canon = self
            .symbols
            .by_qualified_name
            .get(qn)
            .copied()
            .unwrap_or(sym.plain());
        if sym.is_type_face() {
            canon.type_face()
        } else {
            canon
        }
    }

    /// Sort-specific alias of [`Self::canonical_sym`]. Used as the `sort_ops`
    /// outer key so a table populated under one copy is found via another at
    /// dispatch. WI-350: also used by the carrier-aware dispatch filter and
    /// the interpreter's value-directed dispatch, which compare sort
    /// identities that may be interned under different copies. WI-581
    /// generalized the body to [`Self::canonical_sym`], since the same
    /// by-QN canonicalization now also serves rule head functors.
    ///
    /// A SORT IS A DECLARATION, so this answers the PLAIN symbol (WI-20260902-JB6RS):
    /// the type `Foo†` and the constructor `Foo` are one sort — the one `Foo` declares —
    /// and every table and comparison keyed through here (`sort_ops`, the provider
    /// index, `same_sort_canonical`) reads them as one, exactly as it did while they
    /// were one symbol.
    pub(crate) fn canonical_sort_sym(&self, sym: Symbol) -> Symbol {
        self.canonical_sym(sym).plain()
    }

    /// Get sort kind info.
    pub fn sort_kind(&self, sort: Symbol) -> Option<SortKind> {
        self.sort_info.get(&Decl::of(sort)).copied()
    }

    /// Iterate sort_info entries (sort name → kind).
    pub fn sort_info_iter(&self) -> impl Iterator<Item = (Symbol, &SortKind)> {
        self.sort_info.iter().map(|(d, k)| (d.sym(), k))
    }

    /// Get the base substitution for a sort (maps all slots to themselves).
    pub fn sort_base_subst(&self, sym: Symbol) -> Option<&[(Symbol, TermId)]> {
        self.sort_base_subst.get(&Decl::of(sym)).map(|v| v.as_slice())
    }

    /// Set the base substitution for a sort.
    pub fn set_sort_base_subst(&mut self, sym: Symbol, subst: Vec<(Symbol, TermId)>) {
        self.sort_base_subst.insert(Decl::of(sym), subst);
    }

    /// Get immediate entity children of a sort.
    pub fn sort_children(&self, sort: Symbol) -> &[Symbol] {
        self.sort_entities
            .get(&Decl::of(sort))
            .map(|v| v.as_slice())
            .unwrap_or(&[])
    }

    /// Record that a load has finished: every rule present now is "as loaded".
    pub(crate) fn mark_loaded(&mut self) {
        self.loaded_rule_frontier = Some(self.rules.len());
    }

    /// Whether `rid` was produced by the last load rather than asserted after it
    /// (see `loaded_rule_frontier`). What a proof's state hash covers: the KB as
    /// loaded is the same in every process that loads the same sources, while what
    /// is asserted afterwards depends on what that process happened to run.
    ///
    /// Panics on a KB no load has finished on — there is no "as loaded" to answer
    /// against, and either answer would misreport silently.
    pub fn is_loaded_rule(&self, rid: RuleId) -> bool {
        let frontier = self
            .loaded_rule_frontier
            .expect("is_loaded_rule: no load has finished on this KB");
        rid.index() < frontier
    }

    // ── Counting ─────────────────────────────────────────────────

    /// Number of active (non-retracted) entries with empty body (ground facts).
    pub fn fact_count(&self) -> usize {
        // WI-246: body-emptiness reads the occurrence body (`body_nodes`), not
        // the term `body` — both have equal arity (assert enforces it), so this
        // is unchanged, but it does not depend on the term body that is being
        // retired.
        self.rules
            .iter()
            .filter(|r| !r.retracted && r.body_nodes.is_empty())
            .count()
    }

    /// Number of active (non-retracted) entries with non-empty body (proper rules).
    pub fn rule_count(&self) -> usize {
        self.rules
            .iter()
            .filter(|r| !r.retracted && !r.body_nodes.is_empty())
            .count()
    }

    /// All live (non-retracted) rule ids — *including* the WI-139 cite-required
    /// equational rules that `unindex_functor` pulled from `rules_by_functor`.
    /// WI-363's op-coverage check enumerates equational definitions this way:
    /// `rule op(args) = rhs` has no functor-index entry, so a `rules_by_functor`
    /// walk would miss it. Returns an owned `Vec` so callers can mutate the KB
    /// (intern, resolve) while iterating.
    pub fn live_rule_ids(&self) -> Vec<RuleId> {
        self.live_rule_ids_iter().collect()
    }

    /// The streaming form of [`Self::live_rule_ids`] — same ids, same order, no Vec.
    /// For a caller that filters down to a handful (WI-898's clause census) and would
    /// otherwise allocate one entry per rule in the KB to discard nearly all of them.
    pub fn live_rule_ids_iter(&self) -> impl Iterator<Item = RuleId> + '_ {
        (0..self.rules.len())
            .map(RuleId::from_index)
            .filter(move |&r| !self.rules[r.index()].retracted)
    }

    /// Live term count in the hash-consed `TermStore`. Diagnostic — used by
    /// 026.1 Q4's acceptance test to verify external-stream scans do not grow
    /// the main term store.
    pub fn term_store_len(&self) -> usize {
        self.terms.len()
    }

    /// WI-20260904-02ERR's acceptance instrument: live `Term::Var(Global)` count. See
    /// [`crate::kb::term::TermStore::global_var_count`] for why this and not
    /// [`Self::term_store_len`].
    pub fn interned_global_var_count(&self) -> usize {
        self.terms.global_var_count()
    }

    /// How many logic variables the KB has minted — the `fresh_var` counter.
    ///
    /// WI-20260904-J0RM4's acceptance instrument, beside [`Self::term_store_len`]. The
    /// two answer DIFFERENT questions and the ticket's own acceptance conflated them:
    /// the store is what LEAKS (a slot per omitted field, held for the KB's lifetime),
    /// while this is a `u32` counter that every query must move — a pattern's variables
    /// have to be distinct from the ones the resolver opens per clause, so a query that
    /// minted none would be unsound. MEASURED on the fixture: conversion +2 and
    /// resolution +2 per query before the change, conversion +2 and resolution +2 after.
    /// What went to zero is the store growth, which was entirely the conversion's.
    pub fn var_counter(&self) -> u32 {
        self.next_var
    }

    // ── Term matching ─────────────────────────────────────────────
    //
    // match_term inserts `target` into a temporary discrimination tree and
    // queries with `pattern`, reusing the real KB indexing infrastructure.

    /// Match `pattern` against `target` using a temporary discrimination tree.
    ///
    /// Variables on the pattern side bind to corresponding subterms of
    /// `target`. Variables on the target side are inserted into the tree
    /// as variable edges and bind when the pattern provides concrete values.
    ///
    /// Returns `Some(subst)` on success, `None` on failure.
    pub fn match_term(&self, pattern: TermId, target: TermId) -> Option<subst::Substitution> {
        self.match_view(pattern, &term_view::TermIdView(target))
    }

    /// Value-aware match: unifies a rule-head pattern (always `TermId`)
    /// against any [`term_view::TermView`] target. For a `TermIdView(t)` target this
    /// is semantically equivalent to `match_term(pattern, t)`; for a
    /// `Value`-backed target it preserves lineage (no promotion into the
    /// `TermStore`). Variable bindings flow into the result substitution
    /// as `Value::Term` for Term targets and the raw `Value` for others.
    pub fn match_view<V: term_view::TermView>(
        &self,
        pattern: TermId,
        target: &V,
    ) -> Option<subst::Substitution> {
        let mut tree = SubstTree::<()>::new();
        tree.insert_pattern(self, &term_view::TermIdView(pattern), ());
        let results = tree.query_resolved(self, target, |_| pattern);
        results
            .into_iter()
            .map(|(_, s)| s)
            .find(|s| !s.is_contradiction())
    }

    /// WI-683 — carrier-neutral peer of [`Self::match_view`]: the PATTERN may itself
    /// ride any carrier (a `Value::Node` occurrence / `Value::Entity`), not only
    /// a hash-consed `TermId`. Inserts the pattern via the already-generic
    /// [`SubstTree::insert_pattern`] and resolves the matched leaf against the
    /// pattern's OWN [`term_view::TermView`] (`resolve_leaf_view`), so a
    /// `Value::Node` `forall_impl` antecedent discharges a goal without being
    /// lowered to a term (`reify_goal_value` retired from the assumed-fact path).
    ///
    /// Same match semantics as `match_view` — the resolution (wildcard) query so
    /// a goal's flex-`Global` var binds to the assumed fact's structure, and
    /// `unify_rebind = false` (a `Value::Term` pattern head therefore resolves
    /// byte-identically to `match_view(reify(pattern), target)`, the pre-WI-683
    /// path). `match_view` stays the fast path for the many term-pattern callers
    /// (reflect matching, external rows, simp).
    pub fn match_view_value_pattern<V: term_view::TermView>(
        &self,
        pattern: &crate::eval::value::Value,
        target: &V,
    ) -> Option<subst::Substitution> {
        let mut tree = SubstTree::<()>::new();
        tree.insert_pattern(self, pattern, ());
        let results = tree.query_resolved_value(self, target, false, |_| pattern.clone());
        results
            .into_iter()
            .map(|(_, s)| s)
            .find(|s| !s.is_contradiction())
    }

    /// One-directional match of a rule-LHS `pattern` against a `target` that may
    /// itself carry flex-`Global` (query) vars — the simp-rewriter's matcher. A
    /// flex-`Global` var on the TARGET side is INERT (matches only a stored
    /// pattern var, never a concrete subterm, and is not self-bound), so the
    /// pattern's vars bind to the target's subterms one-way and a projected
    /// target var rides through unbound (`match(pick(F0,F1), pick(?q,7))` →
    /// `F0↦?q`). This is what `match_view` did WRONG for a var-carrying target
    /// (it ran the resolution wildcard path, which self-binds the target var and
    /// scrambles the match); `match_view` keeps the wildcard behavior for the
    /// assumed-fact / reflect resolution callers, and only the rewriter
    /// (`fire_simp_equation` / the typer) uses this one-directional entry.
    pub fn match_view_oneway<V: term_view::TermView>(
        &self,
        pattern: TermId,
        target: &V,
    ) -> Option<subst::Substitution> {
        let mut tree = SubstTree::<()>::new();
        tree.insert_pattern(self, &term_view::TermIdView(pattern), ());
        let results = tree.query_resolved_mode(self, target, true, |_| pattern);
        results
            .into_iter()
            .map(|(_, s)| s)
            .find(|s| !s.is_contradiction())
    }

    /// Resolver-only candidate selection, generic over the goal representation:
    /// `pattern` is anything
    /// viewable as a term — `TermIdView(TermId)` for the term-goal path, or a
    /// `Value` / `Value::Node` occurrence goal (WI-246), since the matcher
    /// reads the goal only through [`TermView`] and the discrim tree indexes
    /// rule heads structurally. Avoids lowering an occurrence goal to a
    /// hash-consed term just to look up candidates.
    pub(crate) fn query_view<V: term_view::TermView>(
        &self,
        pattern: &V,
    ) -> Vec<(RuleId, subst::Substitution)> {
        let rules = &self.rules;
        let candidates = self
            .discrim
            .query_resolved_value(self, pattern, true, |rid: &RuleId| {
                rules[rid.index()].head.clone()
            });

        let mut results = Vec::new();
        for (rid, tree_subst) in candidates {
            if rules[rid.index()].retracted {
                continue;
            }
            if tree_subst.is_contradiction() {
                continue;
            }
            results.push((rid, tree_subst));
        }
        // CLAUSE ORDER (WI-20260911-SXZ3G). The tree keeps a node's edges in a `HashMap`, so
        // what it returns for a goal with a variable at an indexed position comes in an order
        // that changes from run to run — three facts declared red, green, blue answered in
        // four orders over six runs. Sorted here by `RuleId`, the order the clauses were
        // asserted in, so a relation's answers are a function of the program. Facts (empty
        // body) before rules, each group in clause order: DFS resolution depends on trying
        // ground facts before recursive rules to find base-case solutions first.
        //
        // A DERIVED `fill`'s clauses keep CLAUSE ORDER ALONE (WI-20261115-YR3N7): the
        // derivation writes them in the order generation must take — base constructors first,
        // each group in declaration order (`kb::fill_derive`) — and a nullary constructor's
        // clause is a fact, which the grouping would move ahead of a base constructor declared
        // before it.
        // One candidate has no order to keep, and is nearly every goal: no lookup, no sort.
        if results.len() > 1 {
            let clause_order_alone = pattern
                .head(self)
                .functor_sym()
                .is_some_and(|f| self.is_derived_fill_relation(f));
            results.sort_by_key(|(rid, _)| {
                let rule = !clause_order_alone && !rules[rid.index()].body_nodes.is_empty();
                (rule, rid.index())
            });
        }
        results
    }

    /// Structurally browse active source clauses whose heads match `pattern`.
    ///
    /// Unlike the resolver's crate-private [`Self::query_view`], this returns
    /// immutable clause snapshots and bindings, never resident `RuleId`s. It is
    /// the public inspection API for tools such as `anthill query --match`.
    /// It is not a fact-read API: callers that need data rows must use
    /// [`Self::read_facts`] or [`Self::read_facts_resolved`].
    pub fn browse_program_clauses_matching<V: term_view::TermView>(
        &self,
        pattern: &V,
    ) -> Vec<ProgramClauseMatch> {
        self.query_view(pattern)
            .into_iter()
            .map(|(rid, bindings)| ProgramClauseMatch {
                clause: self.program_clause(rid),
                bindings,
            })
            .collect()
    }

    /// WI-812: the head `Value`s of resident, non-retracted FACTS whose head
    /// matches `pattern` through the discrimination tree — the indexed peer of a
    /// `rules_by_functor` + `bound_matches` scan, for [`Self::read_facts`]'s
    /// SELECTIVE resident reads (a non-empty `selection` on a functor with a
    /// declared field schema).
    ///
    /// It differs from [`Self::query_view`] in two load-bearing ways, both so the
    /// caller can build the query `pattern` under `&self` without minting fresh
    /// vars:
    /// - it returns head **`Value`s, not `(RuleId, Substitution)`** — keeping the
    ///   `read_facts` read shape `RuleId`-free — and
    /// - it goes through [`SubstTree::query_raw`] and DISCARDS the match
    ///   substitution, taking only the matched leaves, so a query var's binding is
    ///   never folded. `read_facts`'s pattern uses distinct synthetic wildcards
    ///   (`selection_query_pattern`), but this discard is what lets it stay `&self`:
    ///   the wildcard ids need not be freshly minted. `query_view` instead folds the
    ///   substitution through `resolve_leaf`, so a repeated binding would drop the
    ///   row as a spurious `is_contradiction`.
    ///
    /// Only FACT heads are returned (a bodied rule under the functor is dropped
    /// here, not refused — `read_facts` gates the blanket bodied-rule refusal
    /// separately and O(1) via [`Self::has_bodied_rule`], BEFORE calling this).
    /// Retracted leaves are filtered, exactly as `query_view` guards (the discrim
    /// tree may still hold a retracted non-ground head).
    ///
    /// In CLAUSE ORDER, as [`Self::query_view`]'s candidates are (WI-20260911-SXZ3G): the
    /// tree's walk is in its `HashMap`'s run-to-run order.
    pub(crate) fn query_fact_heads<V: term_view::TermView>(
        &self,
        pattern: &V,
    ) -> Vec<crate::eval::value::Value> {
        let mut rows: Vec<RuleId> = self
            .discrim
            .query_raw(self, pattern)
            .into_iter()
            .map(|(rid, _)| rid)
            .filter(|rid| {
                !self.rules[rid.index()].retracted && self.rules[rid.index()].body_nodes.is_empty()
            })
            .collect();
        rows.sort_by_key(|rid| rid.index());
        rows.into_iter()
            .map(|rid| self.rules[rid.index()].head.clone())
            .collect()
    }

    // ── Variable-aware operations ─────────────────────────────

    /// Collect all flex `Global` VarIds occurring in `view` (DFS, deduped).
    ///
    /// WI-20260904-J0RM4 — carrier-neutral, because the CLI asks it of a QUERY PATTERN
    /// to name the columns of an answer, and a query pattern is no longer a `TermId`.
    /// The walk is unchanged: a `Global` var is collected, a `DeBruijn` (bound) one is
    /// not, and descent is over structural children — which for the `TermId` carrier is
    /// exactly the `Fn` positional+named recursion it replaces.
    pub fn collect_vars<V: term_view::TermView>(&self, view: &V) -> Vec<VarId> {
        let mut vars = Vec::new();
        let mut seen = std::collections::HashSet::new();
        self.collect_vars_rec(view, &mut vars, &mut seen);
        vars
    }

    fn collect_vars_rec<V: term_view::TermView>(
        &self,
        view: &V,
        vars: &mut Vec<VarId>,
        seen: &mut std::collections::HashSet<u32>,
    ) {
        // `index_var`, NOT `head`: the `TermId` and `Value` carriers override it to read
        // the carrier directly, where `head` CLONES a `Literal` for every `Const` it
        // passes (WI-1023 records that clone as the thing a hot walk must dodge) — and
        // a var-free term is nearly all of what this walk touches. Every var KIND ends
        // the descent, as the `Term::Var(DeBruijn)` arm it replaces did; only a flex
        // `Global` is collected.
        if let Some(v) = view.index_var(self) {
            if let Var::Global(vid) = v {
                if seen.insert(vid.raw()) {
                    vars.push(vid);
                }
            }
            return;
        }
        for child in self.structural_child_views(view) {
            self.collect_vars_rec(&child, vars, seen);
        }
    }

    /// Map a function over the children of an Fn term, returning the same TermId
    /// if nothing changed (avoids unnecessary allocation and hash-consing).
    pub(crate) fn map_fn_children(
        &mut self,
        term: TermId,
        mut f: impl FnMut(&mut Self, TermId) -> TermId,
    ) -> TermId {
        match self.terms.get(term).clone() {
            Term::Fn {
                functor,
                pos_args,
                named_args,
            } => {
                let mut changed = false;
                let new_pos: SmallVec<[TermId; 4]> = pos_args
                    .iter()
                    .map(|&id| {
                        let r = f(self, id);
                        if r != id {
                            changed = true;
                        }
                        r
                    })
                    .collect();
                let new_named: SmallVec<[(crate::intern::Symbol, TermId); 2]> = named_args
                    .iter()
                    .map(|&(sym, id)| {
                        let r = f(self, id);
                        if r != id {
                            changed = true;
                        }
                        (sym, r)
                    })
                    .collect();
                if changed {
                    self.alloc(Term::Fn {
                        functor,
                        pos_args: new_pos,
                        named_args: new_named,
                    })
                } else {
                    term
                }
            }
            _ => term,
        }
    }

    /// Apply a substitution to a term, replacing Var nodes with their bindings.
    /// Returns a new hash-consed TermId.
    ///
    /// **THE `_ => term` BELOW IS A DROP, NOT A CONSERVATIVE NO-OP, AND WHETHER THAT IS
    /// SOUND IS THE CALLER'S QUESTION** (WI-20260903-H054K). Keeping the variable is right
    /// where a free variable MEANS something — a resolver goal has free variables — and
    /// wrong where the surrounding relation reads a leftover var as "matches anything": in
    /// a TYPE position it silently typed a wrong program clean, because the leaf kept was
    /// the throwaway `fresh` global a `@[simp]` equation had been opened against. The
    /// carrier-neutral read is [`subst::Substitution::resolve_as_value`], which sees every
    /// carrier; `node_occurrence::subst_type_term` is the site that moved. It does NOT reuse
    /// [`Self::reify`], the KB's general carrier-neutral σ, and its doc carries the two
    /// measurements for why a type position needs a narrower answer than a goal does.
    ///
    /// NOT σ-application over the resolver's answer links (WI-20260905-N20EZ): a var
    /// whose binding is a `Value::Var` alias or an `Entity` link is KEPT here, and a
    /// kept var in a GOAL is a wildcard at the match. The resolver's goal walk
    /// (`step_init`, `subst_var_leaf`) and the reflect bridge's `apply` / `compose`
    /// read through [`Self::reify`] instead; the callers left here apply a MATCH
    /// substitution whose bindings are terms.
    pub fn apply_subst(&mut self, term: TermId, subst: &subst::Substitution) -> TermId {
        match self.terms.get(term).clone() {
            // Term-world substitution: a non-`Term` carrier (a `Value::Node`)
            // can't be a `Term` child, so a var bound to one stays the var.
            Term::Var(Var::Global(vid)) => match subst.resolve_as_value(vid) {
                Some(crate::eval::value::Value::Term { id: t, .. }) => *t,
                _ => term,
            },
            Term::Var(Var::DeBruijn(_)) => term,
            Term::Fn { .. } => self.map_fn_children(term, |kb, id| kb.apply_subst(id, subst)),
            _ => term,
        }
    }

    // ── Walk / reify ──────────────────────────────────────────────

    /// The end of `vid`'s binding chain under σ, read across every carrier
    /// (WI-20260905-N20EZ). `None` when `vid` is unbound. Otherwise the LAST value
    /// on the chain: a concrete value (a `Term::Fn`, a leaf, a scalar, a `Node`, an
    /// `Entity`), or — when the chain ends at an unbound variable — that variable
    /// in whichever carrier its link arrived on (`Value::Term(Var)` from a term
    /// link, `Value::Var` from an answer link). A self-referential link stops the
    /// chase as the unbound end it is.
    ///
    /// This is what the retired `walk` could not be. `walk` chased in `TermId`
    /// space and RETURNED a `TermId`, so it could not say "this chain ended at var
    /// `w`" without a term for `w` — which is precisely why an answer link's fresh
    /// var used to be interned (one new, undedupable term per clause opened, for
    /// ever). It also STOPPED at any non-`Term` link, so every reader built on it
    /// saw the query var where the chain went on to the fresh one.
    /// [`Self::walk_view`], the resolver's `chase_value` / `vid_resolves_to_var` /
    /// `walk_arg`, and [`Self::reify`] all sit on this one loop. A hop follows any
    /// carrier that NAMES a global var ([`Self::value_global_var`]: a `Term::Var`,
    /// a `Value::Var`, an `Expr::Var` occurrence); a `Rigid`/`DeBruijn` var is a
    /// constant and ends the chase.
    ///
    /// No cycle guard beyond the self-link: σ is kept acyclic by the occurs checks
    /// at every bind site, exactly as `walk` relied on.
    pub fn chase_var<'s>(
        &self,
        vid: VarId,
        subst: &'s subst::Substitution,
    ) -> Option<&'s crate::eval::value::Value> {
        let mut cur = vid;
        let mut last = subst.resolve_as_value(cur)?;
        loop {
            match self.value_global_var(last) {
                Some(w) if w != cur => match subst.resolve_as_value(w) {
                    Some(next) => {
                        cur = w;
                        last = next;
                    }
                    None => return Some(last),
                },
                _ => return Some(last),
            }
        }
    }

    /// Chase a term's var chain through σ carrier-faithfully (WI-277): the term
    /// itself when it is not a bound global var (a `Fn`, a leaf, an unbound var —
    /// to recurse into / inspect), else the chain's end from [`Self::chase_var`] —
    /// a `Value::Term` for a term-shaped result, or a non-term `Value`
    /// (`Value::Node`, `Value::Var`, a literal, …) when a link carries one.
    pub fn walk_view(
        &self,
        term: TermId,
        subst: &subst::Substitution,
    ) -> crate::eval::value::Value {
        use crate::eval::value::Value;
        match self.terms.get(term) {
            Term::Var(Var::Global(vid)) => self
                .chase_var(*vid, subst)
                .map_or_else(|| Value::term(term), Clone::clone),
            _ => Value::term(term),
        }
    }

    /// Deep-reify a term through the substitution to a carrier-agnostic
    /// [`crate::eval::Value`] (WI-348). The carrier-faithful successor of the former
    /// `TermId`-only reify: a var bound to a `Value::Node` (a denoted/occurrence
    /// answer) — or any other non-`Term` value — is returned with its
    /// **identity intact**, never materialized to a `TermId` (which is lossy: it
    /// drops the occurrence's identity/span).
    ///
    /// Reification rebuilds **through `Term::Fn` structure**, chasing each var
    /// child's binding chain: an all-`Term` result rebuilds a hash-consed
    /// `Value::Term(Fn)` (the universal case), a `Fn` with any non-`Term` child
    /// becomes the same `Value::Entity` carrier a value fact uses (assembled by
    /// [`Self::fn_value`]). A var bound to a non-`Term` *carrier* (`Value::Node`
    /// / `Entity` / `Tuple` / scalar) is returned **as-is** — its identity is
    /// the answer; recursing into such a carrier's own children to chase a
    /// nested unbound var is unnecessary until value *rule* heads land
    /// (WI-348 Phase C, no consumer yet). Read an answer binding with this; a
    /// caller that handles a non-`Term` carrier narrows explicitly (`if let
    /// Value::Term(t) = …`) or reads it carrier-agnostically via
    /// [`crate::kb::term_view::TermView`], while one that genuinely demands a
    /// hash-consed term uses [`crate::eval::value::Value::expect_term`] (which
    /// fails loud on a non-`Term` carrier — WI-477).
    pub fn reify(
        &mut self,
        term: TermId,
        subst: &subst::Substitution,
    ) -> crate::eval::value::Value {
        self.reify_on(term, subst, ReifyCarrier::HashConsed)
    }

    /// The shared body of [`Self::reify`] and the `Term` leg of
    /// [`Self::reify_value_transient`] — ONE substitution, parameterized only by the
    /// carrier a σ-moved application is rebuilt on. Written once because the two
    /// differ in nothing else: a rule written twice is an asymmetry waiting.
    fn reify_on(
        &mut self,
        term: TermId,
        subst: &subst::Substitution,
        carrier: ReifyCarrier,
    ) -> crate::eval::value::Value {
        use crate::eval::value::Value;
        // Chase the var chain carrier-faithfully — `walk_view` surfaces a
        // non-`Term` binding (an answer link's `Value::Var` / `Value::Entity`
        // included, N20EZ).
        match self.walk_view(term, subst) {
            Value::Term { id: t, .. } => match self.terms.get(t).clone() {
                Term::Fn {
                    functor,
                    pos_args,
                    named_args,
                } => {
                    // Nothing beneath changed ⇒ the term IS its own reification:
                    // share it rather than re-lower through `fn_value` (which would
                    // re-hash an identical node). `substitute_vars_transient`'s idiom.
                    let mut changed = false;
                    let mut sub = |kb: &mut Self, a: TermId| {
                        let v = kb.reify_on(a, subst, carrier);
                        if !matches!(v, Value::Term { id } if id == a) {
                            changed = true;
                        }
                        v
                    };
                    let pos: SmallVec<[Value; 4]> =
                        pos_args.iter().map(|&id| sub(self, id)).collect();
                    let named: SmallVec<[(Symbol, Value); 2]> = named_args
                        .iter()
                        .map(|&(sym, id)| (sym, sub(self, id)))
                        .collect();
                    if !changed {
                        return Value::term(t);
                    }
                    match carrier {
                        ReifyCarrier::HashConsed => {
                            self.fn_value(functor, pos.into_vec(), named.into_vec())
                        }
                        ReifyCarrier::Transient => Value::Entity {
                            functor,
                            pos: Rc::from(&pos[..]),
                            named: Rc::from(&named[..]),
                        },
                    }
                }
                // Leaf (Const/Ref/Ident/…) or an unbound `Var` — already final.
                _ => Value::term(t),
            },
            // WI-691: a bound non-`Term` carrier. Fully σ-apply it and preserve
            // the carrier — the former `other => other` returned the binding RAW,
            // so a query var bound to a `Node cons(v1, v2)` reified with v1/v2
            // UNRESOLVED even though σ determined them (the WI-690 unfold, which
            // binds a query var to a Node pattern, is the first path to expose
            // this). `reify_value` substitutes a `Node`'s (via
            // `substitute_occurrence`, identity-preserving) / `Entity`'s inner
            // vars, so the answer is fully ground where σ determines it, while a
            // var-free `Node` — e.g. a WI-348 denoted value-in-type binding —
            // rides through with its occurrence identity intact. The carrier is
            // deliberately NOT promoted to a `Term` (that would drop the Node
            // identity `value_fact_full_resolver_search_binds_node_as_value`
            // asserts); an answer stays on the carrier it was proved on.
            //
            // WI-20260904-EMVCB NARROWED THAT SENTENCE BY EXACTLY ONE CASE, and this
            // is not the site that does it. `reify` is shared with the ACCEPT side —
            // `bridge_op_to_eval` walks its operands through `reify_value`, which is
            // the whole of what WI-20260827-3ZNBC established — so a `Const` fold here
            // would undo it. The fold lives at [`Self::answer_binding`], the boundary
            // where a binding is handed OUT; see the argument on
            // `fold_literals`. Everything reaching THIS line keeps its
            // carrier, including a `Const` occurrence still in flight.
            other => self.reify_value_on(&other, subst, carrier),
        }
    }

    /// Assemble a functor application `functor(pos…, named…)` from child
    /// `Value`s into its canonical head carrier (WI-348) — THE CARRIER-NEUTRAL
    /// CONSTRUCTOR, and the **single source** of the `Term`-vs-`Value::Entity`
    /// decision, shared by [`Self::reify`] (rebuilding a reified `Fn`),
    /// [`Self::assert_fact_carrier`] (asserting the result) and the loader's
    /// `contract_goal_as_written` (a contract goal holding a binding's occurrence).
    /// PUBLIC (WI-20261123-MCWNF): a client that rebuilds an application it read
    /// through [`crate::kb::term_view::TermView`] with values put in builds it here,
    /// over children on any carrier, rather than lowering them to terms for
    /// [`Self::make_entity_term`] or writing a `Value::Entity` by hand — either of
    /// which restates this decision outside it. Children that are all LEAVES rebuild a hash-consed
    /// `Value::Term(Fn)` (the universal case — dedup-able, indexes identically);
    /// any other child forces a `Value::Entity`, which cannot hash-cons but reads
    /// back through `TermView` like its term twin.
    ///
    /// THE TEST IS NOT "IS A `Value::Term`" (WI-1016). A `Value::SymbolRef(s)` is
    /// `Term::Ref(s)` with the interning not yet done — [`Self::alloc_from_value`]
    /// lowers it losslessly, and `TermView` cannot tell the two apart. Reading it
    /// as a non-`Term` child would push the whole application onto the
    /// `Value::Entity` path, and that is not a cosmetic difference:
    /// [`Self::assert_fact_value`] keys an `Entity` head in `value_fact_dedup` (a
    /// `GoalKey`) while a `Term` head keys `fact_dedup` (a `TermId`), and the two
    /// key spaces are DISJOINT — so `f(<sym as SymbolRef>)` and `f(<the same sym
    /// as Term::Ref>)` would store as two facts for one logical fact, and neither
    /// dedup would ever see the other (WI-815).
    ///
    /// THE TEST IS NOW `alloc_from_value`'S OWN LEAF SET (WI-1023), asked through
    /// [`Value::lowers_to_leaf_term`] rather than restated here. The hand-written
    /// `Value::Term | SymbolRef` was narrower by five carriers, and the
    /// disjoint-key-space argument above applies verbatim to every one of them —
    /// `f(Value::Int(1))` took the `Entity` path while `f(1)` built as a term keyed
    /// `fact_dedup`. That was unreachable through `assert_fact_carrier`, whose four
    /// callers all pass `Value::term(..)` children, but NOT through the other caller:
    /// [`Self::reify`] hands this whatever σ bound, so a scalar-bound goal var
    /// reified to a `Value::Entity` twin of a perfectly ordinary ground term.
    ///
    /// WHERE THE SET STOPS IS `LEAF`, not "what lowers" — a `Value::Entity` child
    /// lowers too, and admitting it would (a) make this function's `Err` reachable
    /// (`OverArityConstructor`), demoting a broken-invariant panic to a real failure
    /// mode, and (b) change the carrier of every application with a compound child,
    /// which is a different decision from this one. The three axes are recorded at
    /// the predicate.
    ///
    /// This is the one place a `SymbolRef` is deliberately interned. It is not a
    /// transient: the term it becomes is a CHILD of a hash-consed application that
    /// is about to be asserted or answered, and `Term::Ref` is one node per symbol
    /// — the persistent, heavily-shared structure hash-consing is for.
    ///
    /// NAMED ARGUMENTS: A RECORD'S ARE PUT IN ITS DECLARED FIELD ORDER, on either
    /// carrier — the order [`Self::make_entity_term`] gives the same record and the
    /// loader gives a written one, so a caller building one from scratch may name its
    /// fields in any order and gets the term the loader would. EVERY OTHER FUNCTOR'S
    /// ARE TAKEN AS GIVEN (`order_declared_named_args`): an ordered product
    /// (a named tuple), whose order is its identity; and a functor that declares no
    /// fields — a sort's type application, a predicate, `conjunction` — for which this
    /// does NOT do what `make_entity_term` does (re-sort into interning order). A
    /// type application holds its arguments in the order its sort declares its
    /// parameters, and the interning order would move them (measured: at the helper).
    /// So a caller rebuilding what it read keeps the order it read, and one building a
    /// type application from scratch gives its parameters in declared order itself.
    pub fn fn_value(
        &mut self,
        functor: Symbol,
        pos: Vec<crate::eval::value::Value>,
        mut named: Vec<(Symbol, crate::eval::value::Value)>,
    ) -> crate::eval::value::Value {
        use crate::eval::value::Value;
        self.order_declared_named_args(functor, &mut named);
        // `alloc_from_value` is the one owner of every carrier's lowering (it is
        // where `SymbolRef → Term::Ref` is written); restating its arms here would
        // be a second, untied statement of the variant's whole contract — which is
        // exactly how the old two-arm list drifted. It cannot fail for a child
        // `lowers_to_leaf_term` accepted, so the `Err` is a broken invariant —
        // loud, exactly as the `expect_term` it replaces was.
        let all_lower = pos.iter().all(Value::lowers_to_leaf_term)
            && named.iter().all(|(_, v)| v.lowers_to_leaf_term());
        if all_lower {
            let lower = |kb: &mut Self, v: &Value| {
                kb.alloc_from_value(v)
                    .unwrap_or_else(|e| panic!("fn_value: a leaf child did not lower: {e:?}"))
            };
            let pos_args: SmallVec<[TermId; 4]> = pos.iter().map(|v| lower(self, v)).collect();
            let named_args: SmallVec<[(Symbol, TermId); 2]> =
                named.iter().map(|(s, v)| (*s, lower(self, v))).collect();
            Value::term(self.alloc(Term::Fn {
                functor,
                pos_args,
                named_args,
            }))
        } else {
            Value::Entity {
                functor,
                pos: std::rc::Rc::from(pos),
                named: std::rc::Rc::from(named),
            }
        }
    }

    /// Deep-reify a goal [`crate::eval::Value`] through `σ`, carrier-faithfully — the
    /// `Value`-carrier front for [`Self::reify`] (WI-348). A `Value::Term`
    /// deep-substitutes via `reify` (rebuilding through `Term::Fn`); a
    /// `Value::Node` occurrence substitutes via `substitute_occurrence`, which
    /// **preserves the occurrence's identity/span** — it is spliced/rewritten in
    /// place, never rebuilt structurally and never dropped to a bare var; a
    /// scalar / value-level var passes through. Used at the resolver's goal
    /// boundaries that need a σ-applied goal as a `Value` — NAF sub-resolution
    /// and assumed-fact matching — so neither lowers an occurrence goal to a
    /// hash-consed term. It was distinct from `reify_goal_value` (resolve.rs),
    /// the term-only materializer (`Value -> TermId`, no `σ`) — that one is now
    /// DELETED, its last readers having turned out to be reads the view answers,
    /// so this is the only `Value`-in / `Value`-out σ-applier left.
    ///
    /// WI-535: `pub` so the host reflect bridge (`anthill-stl`) realizes its
    /// carrier-faithful `Substitution.apply` / `KB.apply_core_subst` over a
    /// `Value`-carried `Term` through this — an occurrence-carried goal keeps
    /// its identity/span instead of being reified to a bare `TermId`.
    pub fn reify_value(
        &mut self,
        v: &crate::eval::value::Value,
        subst: &subst::Substitution,
    ) -> crate::eval::value::Value {
        self.reify_value_on(v, subst, ReifyCarrier::HashConsed)
    }

    /// [`Self::reify_value`] with the rebuild kept OFF the hash-consed store
    /// (WI-20260906-7YPGM) — the resolver's lazy goal walk, and its only caller.
    /// Same substitution, same answers, same reads through
    /// [`crate::kb::term_view::TermView`]; the only difference is that a σ-moved
    /// application comes back as a `Value::Entity` spine instead of an interned
    /// `Term::Fn`. See [`ReifyCarrier`] for why a goal may not take the interning
    /// form.
    ///
    /// IT IS THE `Value` FRONT AND NOT A `TermId` ONE BECAUSE THE WALK MEMOIZES. It
    /// writes the σ-applied goal back into `goals[0]`, so the NEXT visit to the frame
    /// (a rotation after a delay, a choice-point retry) re-walks whatever the last one
    /// produced — an `Entity` spine, not the `Value::Term` it started as. A
    /// `Term`-only walk with an `other => other` fall-through therefore stopped
    /// applying σ to a goal the moment it first moved, freezing it at the first
    /// visit's σ; this entry point applies σ to EVERY carrier, which is what the
    /// interning walk got for free by always handing back a `Value::Term`. Found by
    /// `/code-review`.
    pub(crate) fn reify_value_transient(
        &mut self,
        v: &crate::eval::value::Value,
        subst: &subst::Substitution,
    ) -> crate::eval::value::Value {
        self.reify_value_on(v, subst, ReifyCarrier::Transient)
    }

    /// The shared body of [`Self::reify_value`] and
    /// [`Self::reify_value_transient`]; see [`ReifyCarrier`].
    fn reify_value_on(
        &mut self,
        v: &crate::eval::value::Value,
        subst: &subst::Substitution,
        carrier: ReifyCarrier,
    ) -> crate::eval::value::Value {
        use crate::eval::value::Value;
        match v {
            Value::Term { id: t, .. } => self.reify_on(*t, subst, carrier),
            Value::Node(occ) => {
                Value::Node(node_occurrence::substitute_occurrence(self, occ, subst))
            }
            // WI-547: a BOUND bare value-level var resolves to its binding
            // (recursively, so a `z → w → …` chain collapses even when σ is not
            // path-compressed) — applying σ means substituting the vars it binds.
            // An UNBOUND var still passes through (the resolver goal boundaries
            // rely on a free value-level var staying free), as does a
            // Rigid/DeBruijn var (not a σ-bound logical var). The term-internal
            // case is already handled by `reify` above. Uses `resolve_as_value`
            // (parent-chain aware, like `reify`/`chase_var`), and guards the
            // degenerate self-binding `vid ↦ vid` — which `compose` can synthesize
            // (`{z↦w} ∘ {w↦z}`) — against unbounded recursion, the same self-link
            // stop `chase_var` / `occurs_in_value` make (and the only cycle guard
            // any of them has: σ is otherwise acyclic by the bind-site occurs checks).
            Value::Var(var) => match var.as_global() {
                Some(vid) => match subst.resolve_as_value(vid) {
                    None => v.clone(),
                    Some(Value::Var(v2)) if v2.as_global() == Some(vid) => v.clone(),
                    Some(bound) => {
                        let bound = bound.clone();
                        self.reify_value_on(&bound, subst, carrier)
                    }
                },
                None => v.clone(),
            },
            // WI-629: a COMPOUND value carrier — a `Value::Entity` (the `not`/`or`
            // wrapper `make_goal_value` synthesizes) or a `Value::Tuple` (only ever
            // a nested child value) — must reify its CHILDREN: applying σ means
            // substituting the vars bound anywhere inside. Without these arms it fell
            // to `other.clone()` and passed through unchanged, so a `not(Entity{…})`
            // NAF inner reified with unbound vars still inside; the sub-resolution
            // (which starts from an EMPTY σ — [`SearchStream::step_naf`] line
            // ~1709) then floundered even after a sibling goal had bound them,
            // making the deep-groundness gate (which reads σ) and the reification
            // disagree.
            Value::Entity {
                functor,
                pos,
                named,
            } => {
                let (pos, named) = self.reify_value_children(pos, named, subst, carrier);
                Value::Entity {
                    functor: *functor,
                    pos,
                    named,
                }
            }
            Value::Tuple { pos, named } => {
                let (pos, named) = self.reify_value_children(pos, named, subst, carrier);
                Value::Tuple { pos, named }
            }
            other => other.clone(),
        }
    }

    /// WI-20260827-2YHZ3 — read one ANSWER binding out of a
    /// [`Solution`](crate::kb::resolve::Solution)'s substitution. `None` iff `var`
    /// is bound by nothing at all; otherwise the binding with σ fully applied.
    ///
    /// **THE ONE-HOP READ IS WRONG, and it fails by TRUNCATING rather than by
    /// erroring.** σ is NOT flat, so an answer var commonly sits behind an
    /// uncompressed link: `?a ↦ Var(F)`, `F ↦ 6`. A bare
    /// [`Substitution::resolve_as_value`](subst::Substitution::resolve_as_value)
    /// returns `Var(F)` there — indistinguishable, to every caller, from an answer
    /// that genuinely bound nothing. Which of the two you get depends on WHICH
    /// PATH bound the var, and that is invisible at the read:
    ///
    ///   * A FACT match binds through `bind_compressed`, which re-points the
    ///     existing answer link `?a ↦ Var(F)` at the value. One hop then suffices,
    ///     and this is the common case — which is exactly why the truncation on the
    ///     other path went unnoticed.
    ///   * A BUILTIN binds through `bind_waking` on the resolver's
    ///     `SuccessWithBindings` merge. No compression, so both links stand. Every
    ///     `<=>`, every arithmetic relation, every resolver `BuiltinTag` lands here.
    ///
    /// So `rule k(?x) :- ?x <=> 6` proved `?x = 6` and REPORTED `?x` unbound, for
    /// as long as its readers asked one hop. Resolution was never wrong: the ground
    /// query `k(6)` answered true and `k(7)` answered nothing throughout, and a
    /// CALLING rule saw the binding — only the projection onto the query was lost.
    ///
    /// Deep, not a top-level chase: a chase alone still reports `B(v: Var(G))` for
    /// `?x <=> B(v: ?y), ?y <=> 6`. [`Self::reify_value`] is the existing owner of
    /// both halves (its own doc states the true invariant — a chain "collapses even
    /// when σ is not path-compressed") and preserves a non-`Term` carrier's identity.
    ///
    /// WI-20260904-EMVCB THEN NARROWED THAT LAST CLAUSE, and this is the site that does
    /// it, so the sentence is corrected here rather than only argued elsewhere: a
    /// LITERAL answer no longer keeps its carrier. A `Value::Node` whose expr is
    /// `Expr::Const`, and (WI-20260907-VM9Q7) a `Value::Term` over `Term::Const`, fold
    /// to the scalar they denote ([`Self::fold_literals`]) — an answer is a value.
    /// Every OTHER occurrence and term still rides through unchanged.
    pub fn answer_binding(
        &mut self,
        var: VarId,
        subst: &subst::Substitution,
    ) -> Option<crate::eval::value::Value> {
        let bound = subst.resolve_as_value(var)?.clone();
        let reified = self.reify_value(&bound, subst);
        Some(self.fold_literals(reified))
    }

    /// WI-20260904-EMVCB — an ANSWER is a value, so a literal in one is folded to its
    /// native scalar carrier.
    ///
    /// **`Value::Node` is the ACCEPTING carrier, not an emitting one.** It exists so a
    /// consumer can be handed a compile-time expression on the carrier the resolver
    /// proved it on — WI-20260827-3ZNBC hands every bridged operand that way, and
    /// WI-20260904-QQPQ2 made the READ side cope with it. What had no owner was the
    /// way BACK: a bridged body that returns its own parameter (`apply1(lambda x -> x,
    /// 2)`), and a bare `?r <=> 2`, both hand the operand's occurrence out as the
    /// answer. `?r` then IS the expression rather than its value.
    ///
    /// WHY ONLY LITERALS, and why here rather than deeper. A literal already HAS a native
    /// carrier, so folding one loses nothing but the span of a `Const` occurrence, and
    /// nothing at all of a `Term::Const` (the store keeps its copy) — every other `Expr`
    /// or `Term` is structure a reader may still need to walk.
    /// And this is the one boundary at which resolution hands a binding OUT. The
    /// argument for folding HERE rather than deeper rests on who calls
    /// [`KnowledgeBase::answer_binding`], so the callers are spelled out — FIVE, and
    /// four of them are emit sites: `materialize_solution` (eval/mod.rs) building a
    /// relation column, `Substitution.lookup` (eval/builtins.rs) answering anthill code
    /// what a var is bound to, the CLI query printer (anthill-cli/src/main.rs), and
    /// `receiver_short_name` (anthill-cpp-gen/src/lib.rs), which reads the answer
    /// carrier-neutrally and so is indifferent to this fold.
    ///
    /// The fifth is NOT an emit site, and an earlier census here omitted it:
    /// `simp_rewrite::guard_verdict` reads a guard's WITNESS and puts it back into σ,
    /// to be spliced into a `@[simp]` rewrite's RHS. So the fold does reach a builder
    /// — and it is harmless there because all it can hand a builder is a native
    /// scalar, which every RHS builder reads as the literal it is
    /// (the occurrence builder lowers it to `Expr::Const` through
    /// `scalar_value_expr`; the term-side `reify` rebuild interns it as a leaf
    /// `Term::Const` through `alloc_from_value`). What must NOT be folded is a carrier a builder reads by
    /// IDENTITY, and the fold leaves every such carrier alone. A census that omits a
    /// caller is not a census.
    ///
    /// Folding any deeper — in `reify_value`, in `builtin_unify`, in `Value::node` —
    /// reaches the ACCEPT side too, which is precisely what the carrier is for.
    /// `reify_value` in particular is shared: `bridge_op_to_eval` walks its operands
    /// through it, and folding there would undo WI-3ZNBC.
    ///
    /// RECURSIVE over `Entity`/`Tuple` children, because an answer is value-shaped all
    /// the way down: `some(2)`'s payload is as much of the answer as a bare `2`.
    ///
    /// ## Both non-native carriers, and what held the second one back
    ///
    /// A literal answer has TWO non-native carriers: the `Value::Node` occurrence a
    /// `?r <=> 2` answers, and the hash-consed `Value::Term` over `Term::Const` a
    /// FACT-matched column rides on (`code(n: ?r)` over `fact code(n: 0)`). EMVCB folded
    /// the first only, so "an answer is a value" held for one spelling of a query and
    /// not the other. WI-20260907-VM9Q7 folds both.
    ///
    /// What blocked the second was a PRINTER, not this fold. Folding the `Term` carrier
    /// had `6.0 / 2.0` print `?r = 3` rather than `3.0`
    /// (`wi863_operator_arithmetic_test::float_division_computes`): the CLI's
    /// `render_value` spelled a native `Value::Float` through Rust's `Display`, and the
    /// hash-consed twin through `write_literal`, which keeps the decimal point. That was
    /// a defect in its own right — `?r <=> 3.0`, which EMVCB already folded, printed
    /// `3` — and it is fixed there: the CLI's answer printer renders a literal through
    /// `write_literal` on every carrier. So `Literal::Float` is NOT refused here; the
    /// per-`Literal` rendering census that says why no other variant needs refusing
    /// either is at `render_value`'s site.
    ///
    /// ONE WALK. [`Self::folded`] answers `None` for an answer with nothing to fold, so
    /// the common case returns the value it was given — no allocation, `Rc` sharing
    /// kept — without a separate read-only pre-pass. The pre-pass this replaced was
    /// re-run at every nested `Entity`/`Tuple` before rebuilding it, so a spine of
    /// depth n cost O(n²); once a fact-matched `Term::Const` leaf counted as foldable,
    /// that stopped being the rare case (/code-review on WI-20260907-VM9Q7).
    fn fold_literals(&self, v: crate::eval::value::Value) -> crate::eval::value::Value {
        self.folded(&v).unwrap_or(v)
    }

    /// [`Self::fold_literals`]' walk: the folded answer, or `None` when nothing in `v`
    /// folds.
    fn folded(&self, v: &crate::eval::value::Value) -> Option<crate::eval::value::Value> {
        use crate::eval::value::Value;
        if let Some(lit) = self.carried_literal(v) {
            return Some(Value::from_literal(lit.clone()));
        }
        let (pos, named) = match v {
            Value::Entity { pos, named, .. } | Value::Tuple { pos, named } => (pos, named),
            _ => return None,
        };
        let new_pos = self.folded_children(pos, |c| c, |_, f| f);
        let new_named = self.folded_children(named, |(_, c)| c, |(s, _), f| (*s, f));
        if new_pos.is_none() && new_named.is_none() {
            return None;
        }
        let pos = new_pos.unwrap_or_else(|| pos.clone());
        let named = new_named.unwrap_or_else(|| named.clone());
        Some(match v {
            Value::Entity { functor, .. } => Value::Entity {
                functor: *functor,
                pos,
                named,
            },
            _ => Value::Tuple { pos, named },
        })
    }

    /// Fold one child slice of a compound answer — `None`, having allocated nothing,
    /// when no child folds. `child` reads an item's value; `rebuild` puts a folded one
    /// back (a named item keeps its label).
    fn folded_children<T: Clone>(
        &self,
        items: &Rc<[T]>,
        child: impl Fn(&T) -> &crate::eval::value::Value,
        rebuild: impl Fn(&T, crate::eval::value::Value) -> T,
    ) -> Option<Rc<[T]>> {
        let (first, folded) = items
            .iter()
            .enumerate()
            .find_map(|(i, it)| self.folded(child(it)).map(|f| (i, f)))?;
        let mut out: Vec<T> = Vec::with_capacity(items.len());
        out.extend_from_slice(&items[..first]);
        out.push(rebuild(&items[first], folded));
        out.extend(
            items[first + 1..]
                .iter()
                .map(|it| match self.folded(child(it)) {
                    Some(f) => rebuild(it, f),
                    None => it.clone(),
                }),
        );
        Some(out.into())
    }

    /// The literal a NON-native carrier of one holds: a `Const` occurrence, or a
    /// hash-consed `Term::Const`. `None` for everything else — including a native
    /// scalar, which is already what [`Self::fold_literals`] would make it.
    ///
    /// NOT `TermView::as_literal`, though that reads the same two carriers: it answers
    /// for the native carriers too, and its `Value::Node` arm goes through `occ_head`,
    /// which is broader than the `Expr::Const` this fold has always been bounded by
    /// (`a_non_const_occurrence_is_not_folded`). The ONE owner of "which carriers
    /// fold" is this function.
    fn carried_literal<'a>(
        &'a self,
        v: &'a crate::eval::value::Value,
    ) -> Option<&'a crate::kb::term::Literal> {
        use crate::eval::value::Value;
        use crate::kb::node_occurrence::Expr;
        match v {
            Value::Node(occ) => match occ.as_expr() {
                Some(Expr::Const(lit)) => Some(lit),
                _ => None,
            },
            Value::Term { id, .. } => match self.get_term(*id) {
                Term::Const(lit) => Some(lit),
                _ => None,
            },
            _ => None,
        }
    }

    /// WI-629: reify (fully σ-apply) the positional + named children of a compound
    /// value carrier (`Value::Entity`/`Tuple`). The child slices borrow from the
    /// caller's `&Value`, not from `self`, so the `&mut self` [`Self::reify_value`]
    /// recursion iterates them directly; named args keep their symbol keys.
    /// NO `changed` SHORT-CIRCUIT, unlike [`Self::reify_on`]'s `Term::Fn` arm — asked
    /// and declined, WI-20260906-7YPGM, so it is not rediscovered as an oversight.
    /// That arm can share because a term child's unchanged reification is always
    /// `Value::term(a)` for the child's own `TermId`, which is one comparison. Here
    /// the children are `Value`s and `Value` has NO `PartialEq` by design (WI-486: no
    /// carrier-blind comparator), so the same test costs a bespoke per-carrier
    /// identity predicate — a hand-written variant list of exactly the kind
    /// `Value::lowers_to_leaf_term`'s doc records going stale, and one whose failure
    /// mode is "reported unchanged when it moved", i.e. a goal σ never reached. That
    /// is the defect class this ticket exists to close, so it is the wrong trade for a
    /// saving nothing has measured: `/code-review` raised it as LOW after this ticket
    /// put an `Entity` on the resolver's memoized re-walk path, and `wi_tests` moved
    /// 365.45 s → 367.47 s across the whole change. The sound version is to have this
    /// walk REPORT whether it moved (a `(Value, bool)` return threaded through
    /// `reify_value_on`), which is a signature change for every caller and wants its
    /// own measurement.
    fn reify_value_children(
        &mut self,
        pos: &Rc<[crate::eval::value::Value]>,
        named: &Rc<[(Symbol, crate::eval::value::Value)]>,
        subst: &subst::Substitution,
        carrier: ReifyCarrier,
    ) -> (
        Rc<[crate::eval::value::Value]>,
        Rc<[(Symbol, crate::eval::value::Value)]>,
    ) {
        use crate::eval::value::Value;
        let mut new_pos: Vec<Value> = Vec::with_capacity(pos.len());
        for c in pos.iter() {
            new_pos.push(self.reify_value_on(c, subst, carrier));
        }
        let mut new_named: Vec<(Symbol, Value)> = Vec::with_capacity(named.len());
        for (s, c) in named.iter() {
            new_named.push((*s, self.reify_value_on(c, subst, carrier)));
        }
        (Rc::from(new_pos), Rc::from(new_named))
    }

    // ── De Bruijn conversion ────────────────────────────────────

    /// Assert a rule with De Bruijn conversion applied, occurrence body supplied
    /// directly (WI-246/WI-372 — the single rule-DeBruijn-assertion path). The
    /// loader builds the occurrences natively from the parse IR; the synthesized
    /// / hand-built callers convert a term body once via
    /// [`Self::term_body_to_nodes`]. The `head` is carrier-agnostic (WI-373):
    /// every existing caller passes a `TermId` (→ `Value::Term`), but it may also
    /// carry a `Value::Node`/`Entity` value head whose vars close to De Bruijn
    /// like a term head's (an `Expr` Node child works; a *denoted* `Type` Node
    /// child still needs the WI-342-P3 Type-occurrence var-walk). The rule's free
    /// vars are collected from the head + occurrence body in the same
    /// first-occurrence order (`collect_value_head_vars` mirrors
    /// `collect_occurrence_global_vars_ordered` mirrors `collect_vars_rec`), then
    /// `finalize_rule_debruijn_nodes` closes head + occurrences.
    pub fn assert_rule_debruijn_with_nodes(
        &mut self,
        head: impl Into<crate::eval::value::Value>,
        body_nodes: Vec<Rc<NodeOccurrence>>,
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
        label: ClauseLabel,
    ) -> RuleId {
        self.assert_rule_debruijn_with_bound_vars(
            head,
            body_nodes,
            &[],
            clause_kind,
            domain,
            meta,
            label,
        )
    }

    /// WI-20260911-5G28A — [`Self::assert_rule_debruijn_with_nodes`] admitting a
    /// rule-head BOUND's own type variables into the frame.
    ///
    /// WHY THEY HAVE TO BE IN IT, measured rather than assumed. `?t` in
    /// `rule my_rule(?x: List[T = ?t], ?res: List[T = ?t])` appears in NEITHER the head
    /// term (the annotation is stripped at load, WI-582's `typed_var` marker) NOR the
    /// body, so neither collector above sees it: measured on b43d9670, that rule's
    /// `globals` were `[x, res]` while the twin `rule p(?x) :- q(?x, ?y)` — whose `?y`
    /// is BODY-ONLY — had `[x, y]`. A body-local variable was already a frame slot and a
    /// bound-local one was not, and the difference was invisible only because nothing
    /// ever BOUND a bound's variable: it stayed a free `Var::Global` shared by every
    /// firing of the rule. The moment the resolver reads a type off the value and binds
    /// it (this ticket's gap 2), that sharing is a leak across calls — one caller's
    /// `?t := Int64` refutes the next caller's `List[T = String]`.
    ///
    /// SO THE ANSWER IS THE ORDINARY ONE, not a new mechanism: a bound's type variable
    /// is a clause variable like any other, it rides the SAME frame, closes to De Bruijn
    /// with the head and the body, and [`Self::with_fresh_vars`] opens it fresh per
    /// resolution. WI-743's derived clause wrote exactly this shape by hand —
    /// `domain_member(?x, List[T = ?T])` (retired by WI-20260925-SHED7), with `?T` an
    /// ordinary clause variable — so this made the WRITTEN spelling reach the frame the
    /// DERIVED one always had.
    ///
    /// The extra vars go in AFTER the head's and the body's, so a rule with no bound
    /// variables (every rule in the corpus before this ticket) collects the identical
    /// list and is byte-identical through this path.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn assert_rule_debruijn_with_bound_vars(
        &mut self,
        head: impl Into<crate::eval::value::Value>,
        body_nodes: Vec<Rc<NodeOccurrence>>,
        bound_vars: &[VarId],
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
        label: ClauseLabel,
    ) -> RuleId {
        let head = head.into();
        let mut vars = Vec::new();
        let mut seen = std::collections::HashSet::new();
        self.collect_value_head_vars(&head, &mut vars, &mut seen);
        for n in &body_nodes {
            node_occurrence::collect_occurrence_global_vars_ordered(self, n, &mut vars, &mut seen);
        }
        for &v in bound_vars {
            if seen.insert(v.raw()) {
                vars.push(v);
            }
        }
        self.finalize_rule_debruijn_nodes(
            head,
            body_nodes,
            vars,
            0,
            clause_kind,
            domain,
            meta,
            label,
        )
    }

    /// WI-635: collect a stored fact/rule head's `Var::Global`s carrier-agnostically
    /// for the `RuleEntry.head_vars` cache — first-occurrence order, deduped via
    /// `seen`. Read by the resolver's fact fast-path gate (`rule_head_has_vars`)
    /// and by `with_fresh_vars`' arity-0 legacy path (which seeds its rename set
    /// from the cache, so the head is never walked per match).
    ///
    /// A `Value::Term` walks via `collect_vars_rec` (the WI-635 population: user
    /// facts whose omitted entity fields the loader fills with fresh Globals). A
    /// `Value::Entity`/`Tuple` head (a value-fact carrier) recurses its children,
    /// so a value fact's Term child — e.g. an `OperationInfo`'s `type_params`
    /// cons-list of Globals — is covered. A `Value::Node` (denoted value-in-type)
    /// is LENIENTLY skipped: its type/effect occurrence cannot be walked without
    /// the type-field kb-threading migration that
    /// `collect_occurrence_global_vars_ordered` still asserts on. That is sound
    /// here — unlike `collect_value_head_vars`, which MUST count every var so the
    /// De Bruijn arity is exact (hence its assert), this cache only drives
    /// freshening/gating, so a missed occurrence var degrades to the pre-WI-635
    /// fast-path behavior for that one var, never a wrong arity. Denoted places
    /// are concrete sort refs in practice (no Globals to miss); widen this to walk
    /// the occurrence once that migration lands.
    fn collect_head_global_vars(
        &self,
        head: &crate::eval::value::Value,
        vars: &mut Vec<VarId>,
        seen: &mut std::collections::HashSet<u32>,
    ) {
        use crate::eval::value::Value;
        match head {
            Value::Term { id: t, .. } => self.collect_vars_rec(t, vars, seen),
            Value::Entity { pos, named, .. } | Value::Tuple { pos, named, .. } => {
                for c in pos.iter() {
                    self.collect_head_global_vars(c, vars, seen);
                }
                for (_, c) in named.iter() {
                    self.collect_head_global_vars(c, vars, seen);
                }
            }
            // Denoted value-in-type: leniently skipped (see the doc comment).
            // Deliberate, not a fall-through.
            Value::Node(_) => {}
            // Scalar leaves (Int/Str/Bool/Unit/…) and any runtime carrier carry no
            // Global head var.
            _ => {}
        }
    }

    /// Collect a rule head's Global `VarId`s in first-occurrence order,
    /// carrier-agnostically (WI-373) — the head twin of
    /// `collect_occurrence_global_vars_ordered` (body). A `Value::Term` walks via
    /// `collect_vars_rec`; a `Value::Node` via the occurrence walker; a
    /// `Value::Entity` recurses pos-then-named, matching the term-head walk order
    /// so head/body De Bruijn indices align.
    pub(crate) fn collect_value_head_vars(
        &self,
        head: &crate::eval::value::Value,
        vars: &mut Vec<VarId>,
        seen: &mut std::collections::HashSet<u32>,
    ) {
        use crate::eval::value::Value;
        match head {
            Value::Term { id: t, .. } => self.collect_vars_rec(t, vars, seen),
            Value::Node(occ) => {
                node_occurrence::collect_occurrence_global_vars_ordered(self, occ, vars, seen)
            }
            // A functor head or an anonymous tuple: recurse into the children
            // (any of which can carry vars), pos before named.
            Value::Entity { pos, named, .. } | Value::Tuple { pos, named, .. } => {
                for c in pos.iter() {
                    self.collect_value_head_vars(c, vars, seen);
                }
                for (_, c) in named.iter() {
                    self.collect_value_head_vars(c, vars, seen);
                }
            }
            // Scalar head children carry no Global vars.
            Value::Int(_)
            | Value::BigInt(_)
            | Value::Float(_)
            | Value::Bool(_)
            | Value::Str(_)
            | Value::Unit => {}
            // A bare value-level var (WI-109) or a runtime carrier
            // (Closure/Stream/…) is not a shape a stored rule head takes —
            // fail loudly rather than silently undercount the rule's arity.
            other => debug_assert!(
                false,
                "WI-373: unexpected value rule-head carrier in var-collection: {}",
                other.type_name(),
            ),
        }
    }

    /// Close a rule head's Global vars to De Bruijn, carrier-agnostically
    /// (WI-373) — the head twin of the body's `node_to_debruijn` close, kept in
    /// lockstep with [`Self::collect_value_head_vars`] (same carriers, same
    /// recursion). A `Value::Term` closes via `term_to_debruijn`; a `Value::Node`
    /// occurrence via `node_to_debruijn`; a `Value::Entity`/`Tuple` recurses into
    /// its children; a scalar has no vars; any other carrier fails loudly.
    fn close_value_head_debruijn(
        &mut self,
        head: crate::eval::value::Value,
        vars: &[VarId],
    ) -> crate::eval::value::Value {
        use crate::eval::value::Value;
        match head {
            Value::Term { id: t, .. } => Value::term(self.term_to_debruijn(t, vars)),
            Value::Node(occ) => Value::Node(node_occurrence::node_to_debruijn(self, &occ, vars)),
            Value::Entity {
                functor,
                pos,
                named,
                ..
            } => {
                let pos: Vec<Value> = pos
                    .iter()
                    .map(|c| self.close_value_head_debruijn(c.clone(), vars))
                    .collect();
                let named: Vec<(Symbol, Value)> = named
                    .iter()
                    .map(|(s, c)| (*s, self.close_value_head_debruijn(c.clone(), vars)))
                    .collect();
                Value::Entity {
                    functor,
                    pos: std::rc::Rc::from(pos),
                    named: std::rc::Rc::from(named),
                }
            }
            Value::Tuple { pos, named, .. } => {
                let pos: Vec<Value> = pos
                    .iter()
                    .map(|c| self.close_value_head_debruijn(c.clone(), vars))
                    .collect();
                let named: Vec<(Symbol, Value)> = named
                    .iter()
                    .map(|(s, c)| (*s, self.close_value_head_debruijn(c.clone(), vars)))
                    .collect();
                Value::Tuple {
                    pos: std::rc::Rc::from(pos),
                    named: std::rc::Rc::from(named),
                }
            }
            // Scalars have no vars to close.
            h @ (Value::Int(_)
            | Value::BigInt(_)
            | Value::Float(_)
            | Value::Bool(_)
            | Value::Str(_)
            | Value::Unit) => h,
            // A bare value-level var or a runtime carrier is not a stored
            // rule-head shape — fail loudly rather than leave a var unclosed.
            h => {
                debug_assert!(
                    false,
                    "WI-373: unexpected value rule-head carrier in De Bruijn close: {}",
                    h.type_name(),
                );
                h
            }
        }
    }

    /// WI-246/WI-372 finalize: the occurrence body is supplied directly (a term
    /// body is materialized first via [`Self::term_body_to_nodes`]). Closes head
    /// + occurrence body to the shared De Bruijn form against `vars` (collected
    /// by the caller from head + occurrences, in first-occurrence order), inserts
    /// via `assert_rule_nodes`, and records arity / shared_arity / globals. The
    /// single rule-DeBruijn-closure path (`assert_rule_debruijn_with_nodes` and
    /// its shared-frame twin both land here).
    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::too_many_arguments)]
    fn finalize_rule_debruijn_nodes(
        &mut self,
        head: impl Into<crate::eval::value::Value>,
        body_nodes: Vec<Rc<NodeOccurrence>>,
        vars: Vec<VarId>,
        shared_arity: u32,
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
        label: ClauseLabel,
    ) -> RuleId {
        let head = head.into();
        let arity = vars.len() as u32;
        // Close head + occurrence body to De Bruijn against the shared `vars`
        // (Global → DeBruijn, including vars inside any TermId pattern/param
        // fields the occurrence carries); ground facts (`vars` empty) keep both
        // as-is. The head close is carrier-agnostic (`close_value_head_debruijn`),
        // mirroring the body's `node_to_debruijn`.
        let (db_head, db_nodes) = if vars.is_empty() {
            (head, body_nodes)
        } else {
            let new_head = self.close_value_head_debruijn(head, &vars);
            let mut out = Vec::with_capacity(body_nodes.len());
            for n in &body_nodes {
                out.push(node_occurrence::node_to_debruijn(self, n, &vars));
            }
            (new_head, out)
        };
        let rule_id = self.assert_rule_nodes(db_head, db_nodes, clause_kind, domain, meta, label);
        let entry = &mut self.rules[rule_id.index()];
        entry.arity = arity;
        entry.shared_arity = shared_arity;
        entry.globals = vars;
        rule_id
    }

    /// Pre-DeBruijn Global VarIds for this rule; the variable at position `p` has De Bruijn
    /// index `len - 1 - p` ([`Self::extend_rule_frame_with_bounds`]). Empty for ground facts. Used by
    /// structured-proof step synthesis (proposal 031) to align step
    /// rule variables with the parent's frame.
    pub fn rule_globals(&self, id: RuleId) -> &[VarId] {
        &self.rules[id.index()].globals
    }

    /// WI-582 — install typed rule-pattern bounds on an already-asserted rule.
    /// Each `(var, bound)` names a HEAD variable (a pre-DeBruijn Global VarId,
    /// as collected by the loader from a `?x: T` annotation) and the type its
    /// eventual binding must conform to. The variable is mapped to its DeBruijn
    /// index via `globals` (set by `finalize_rule_debruijn_nodes`), so the stored
    /// bound is keyed by index — stable across rule firing, where the index
    /// opens to a fresh VarId. A variable absent from `globals` is a loader bug
    /// (a typed annotation on a non-head variable); flag it loudly rather than
    /// silently dropping the bound.
    ///
    /// `pub(crate)`, not `pub` (WI-903): the loader's refusal is what keeps a bound
    /// off a rule no site enforces it on, so the installer must not be reachable
    /// around it from outside the crate.
    pub(crate) fn install_rule_type_bounds(
        &mut self,
        id: RuleId,
        var_bounds: &[(VarId, crate::eval::value::Value)],
    ) {
        let globals = self.rules[id.index()].globals.clone();
        let mut bounds: Vec<(u32, crate::eval::value::Value)> =
            Vec::with_capacity(var_bounds.len());
        for (vid, bound) in var_bounds {
            let vid = *vid;
            // WI-20260911-5G28A — CLOSE THE BOUND TERM TOO, against the same frame the
            // head and the body closed against. A bound's own type variables
            // (`List[T = ?t]`) are frame slots since this ticket
            // (`assert_rule_debruijn_with_bound_vars`), so leaving the stored bound on
            // its pre-close `Var::Global`s would keep exactly the sharing that admitting
            // them to the frame exists to end — the frame would be right and the term
            // still wrong. Every reader opens it back: `typed_pattern_bounds_hold`
            // against the globals its match already opened, the generated body goal
            // through `open_debruijn_node`'s `Spliced` arm, and
            // `typing::relation_clause_columns` per CITATION.
            //
            // A bound with no variables in it (every bound in the corpus before this
            // ticket) closes to itself — the closing walk rebuilds nothing when no
            // child moved — so this is a no-op for them.
            let (bound, _) = node_occurrence::close_value_type(self, bound, &globals);
            match globals.iter().position(|&g| g == vid) {
                // The DeBruijn index is `len - 1 - position` (innermost-is-0), the
                // SAME reversal `term_to_debruijn` / `node_to_debruijn` apply when
                // closing the head. Storing the raw position would key the firing
                // check (`typed_pattern_bounds_hold`, which indexes the opened
                // globals `fresh[db_index]`) to the WRONG variable for any rule
                // with >= 2 vars.
                Some(idx) => bounds.push(((globals.len() - 1 - idx) as u32, bound)),
                None => debug_assert!(
                    false,
                    "WI-582: typed-pattern variable {vid:?} is not a head variable of rule {id:?}"
                ),
            }
        }
        let mut requirements = Vec::new();
        for (position, &vid) in globals.iter().enumerate() {
            for requirement in self
                .type_var_provider_requirements
                .get(&vid)
                .cloned()
                .unwrap_or_default()
            {
                let dictionary_position = globals
                    .iter()
                    .position(|v| *v == requirement.dictionary)
                    .expect("the provider dictionary belongs to the rule frame");
                requirements.push(RuleProviderRequirement {
                    carrier: (globals.len() - 1 - position) as u32,
                    instance: self.term_to_debruijn(requirement.instance, &globals),
                    dictionary: (globals.len() - 1 - dictionary_position) as u32,
                    name: requirement.name,
                });
            }
        }
        self.rules[id.index()].type_bounds = bounds;
        self.rules[id.index()].provider_requirements = requirements;
    }

    /// WI-582 — the typed rule-pattern bounds for `id`: `(debruijn_index,
    /// bound_type)` pairs the firing check reads. Empty for untyped rules.
    pub fn rule_type_bounds(&self, id: RuleId) -> &[(u32, crate::eval::value::Value)] {
        &self.rules[id.index()].type_bounds
    }

    /// Register one explicit provider obligation on a carrier type variable.
    pub(crate) fn add_type_var_provider_requirement(&mut self, carrier: VarId, instance: TermId) {
        if self
            .type_var_provider_requirements
            .get(&carrier)
            .is_some_and(|r| r.iter().any(|r| r.instance == instance))
        {
            return;
        }
        let name = self.intern("provider_dictionary");
        let dictionary = self.fresh_var(name);
        self.type_var_provider_requirements
            .entry(carrier)
            .or_default()
            .push(TypeVarProviderRequirement {
                instance,
                dictionary,
                name: None,
            });
    }

    /// One more provider obligation on `carrier`, kept beside an equal one: a clause's two
    /// guards of one spec at one parameter are two requirements (060.1 §8.5), under `name`
    /// where the clause writes one (§8.6).
    pub(crate) fn add_further_type_var_provider_requirement(
        &mut self,
        carrier: VarId,
        instance: TermId,
        name: Option<Symbol>,
    ) {
        let label = self.intern("provider_dictionary");
        let dictionary = self.fresh_var(label);
        self.type_var_provider_requirements
            .entry(carrier)
            .or_default()
            .push(TypeVarProviderRequirement {
                instance,
                dictionary,
                name,
            });
    }

    /// Name the first obligation on `carrier` — the one its first guard registered as the head's
    /// bound was lowered — `name` (060.1 §8.6, `require up: WeakOrd[A]` as that guard).
    pub(crate) fn name_first_type_var_provider_requirement(&mut self, carrier: VarId, name: Symbol) {
        if let Some(first) = self
            .type_var_provider_requirements
            .get_mut(&carrier)
            .and_then(|r| r.first_mut())
        {
            first.name = Some(name);
        }
    }

    /// 060.1 §8.6 — `carrier`'s obligations read as an operation's `requires` lines are: of one
    /// instance, unnamed ones beside exactly one named are that one requirement; with no name
    /// each is a requirement of its own; under two names, two. Refused, with the account, where
    /// one name is written twice or an unnamed one stands beside two names, which it cannot
    /// state both of.
    pub(crate) fn normalize_type_var_provider_requirement_names(
        &mut self,
        carrier: VarId,
    ) -> Result<(), String> {
        let Some(entries) = self.type_var_provider_requirements.get(&carrier).cloned() else {
            return Ok(());
        };
        let mut kept: Vec<TypeVarProviderRequirement> = Vec::new();
        for (i, entry) in entries.iter().enumerate() {
            let same: Vec<&TypeVarProviderRequirement> =
                entries.iter().filter(|e| e.instance == entry.instance).collect();
            let mut names: Vec<Symbol> = Vec::new();
            for e in &same {
                if let Some(n) = e.name {
                    if names.contains(&n) {
                        return Err(format!(
                            "two requirements are written under the name `{}`",
                            self.local_name_of(n)
                        ));
                    }
                    names.push(n);
                }
            }
            match (names.as_slice(), entry.name) {
                // The one named requirement of the instance, which its unnamed lines state: kept
                // once, at the first of them, under the name.
                ([only], _) => {
                    if entries[..i].iter().all(|e| e.instance != entry.instance) {
                        kept.push(TypeVarProviderRequirement {
                            name: Some(*only),
                            ..*entry
                        });
                    }
                }
                ([_, _, ..], None) => {
                    return Err(format!(
                        "an unnamed requirement stands beside {} named ones of the one instance, \
                         `{}`, and states neither; name it, or drop it",
                        names.len(),
                        names
                            .iter()
                            .map(|n| self.local_name_of(*n))
                            .collect::<Vec<_>>()
                            .join("`, `"),
                    ));
                }
                _ => kept.push(*entry),
            }
        }
        self.type_var_provider_requirements.insert(carrier, kept);
        Ok(())
    }

    /// `carrier`'s obligations, each its instance, the variable its dictionary is read into
    /// and its name (060.1 §8.6).
    pub(crate) fn type_var_provider_requirement_entries(
        &self,
        carrier: VarId,
    ) -> Vec<(TermId, VarId, Option<Symbol>)> {
        self.type_var_provider_requirements
            .get(&carrier)
            .into_iter()
            .flatten()
            .map(|r| (r.instance, r.dictionary, r.name))
            .collect()
    }

    pub(crate) fn type_var_provider_requirements(&self, carrier: VarId) -> Vec<TermId> {
        self.type_var_provider_requirements
            .get(&carrier)
            .into_iter()
            .flatten()
            .map(|r| r.instance)
            .collect()
    }

    pub(crate) fn provider_requirement_frame_vars(&self, carrier: VarId) -> Vec<VarId> {
        let mut vars = Vec::new();
        for r in self
            .type_var_provider_requirements
            .get(&carrier)
            .into_iter()
            .flatten()
        {
            vars.extend(self.collect_vars(&r.instance));
            vars.push(r.dictionary);
        }
        vars
    }

    /// The clause slots holding the dictionaries clause `id` declares — its head introducer's
    /// guards (`rule cmp[A](…) :- WeakOrd[T = A]`, a law over `[A]`, WI-20261117-V0RPW) — which
    /// its calls are woven through. What a test of the weave reads to tell a declared
    /// requirement's read from an inferred one.
    pub fn rule_declared_dictionary_slots(&self, id: RuleId) -> Vec<u32> {
        self.rule_provider_requirements(id).iter().map(|r| r.dictionary).collect()
    }

    pub(crate) fn rule_provider_requirements(&self, id: RuleId) -> &[RuleProviderRequirement] {
        &self.rules[id.index()].provider_requirements
    }

    /// Record the type parameters `id`'s head introduces, in the order written, each by its
    /// name and the frame variable its occurrences share. A variable the frame does not hold
    /// is one no head bound names, which the loader refuses before it asks.
    pub(crate) fn install_rule_type_params(&mut self, id: RuleId, params: &[(Symbol, VarId)]) {
        let globals = &self.rules[id.index()].globals;
        let len = globals.len();
        let closed: Vec<(Symbol, u32)> = params
            .iter()
            .map(|(name, vid)| {
                let position = globals
                    .iter()
                    .position(|g| g == vid)
                    .expect("a declared type parameter is a slot of its clause's frame");
                (*name, (len - 1 - position) as u32)
            })
            .collect();
        self.rules[id.index()].type_params = closed;
    }

    /// The type parameters `id`'s head introduces (`rule cmp[A](…)`), in the order written,
    /// each with the De Bruijn index of its frame slot. Empty for a clause that declares
    /// none.
    pub(crate) fn rule_type_params(&self, id: RuleId) -> &[(Symbol, u32)] {
        &self.rules[id.index()].type_params
    }

    /// Open both type and dictionary slots against the clause's own fresh frame.
    pub(crate) fn open_rule_provider_requirements(&mut self, id: RuleId, fresh: &[VarId]) {
        for r in self.rule_provider_requirements(id).to_vec() {
            let carrier = fresh[r.carrier as usize];
            let dictionary = fresh[r.dictionary as usize];
            let instance = self.term_from_debruijn(r.instance, fresh);
            let requirements = self
                .type_var_provider_requirements
                .entry(carrier)
                .or_default();
            if !requirements
                .iter()
                .any(|e| e.instance == instance && e.name == r.name)
            {
                requirements.push(TypeVarProviderRequirement {
                    instance,
                    dictionary,
                    name: r.name,
                });
            }
        }
    }

    pub(crate) fn rule_bound_has_provider_requirement<V: term_view::TermView>(
        &self,
        id: RuleId,
        bound: &V,
    ) -> bool {
        match bound.head(self) {
            term_view::ViewHead::Var(Var::DeBruijn(i)) => self
                .rule_provider_requirements(id)
                .iter()
                .any(|r| r.carrier == i),
            term_view::ViewHead::Functor { pos_arity, .. } => {
                typing::view_any_child(self, bound, pos_arity, |c| {
                    self.rule_bound_has_provider_requirement(id, c)
                })
            }
            _ => false,
        }
    }

    /// WI-20260911-5G28A — grow an asserted rule's frame by `extra` variables and REPLACE
    /// its bounds, for the one pass that must edit a bound after the assert:
    /// [`load::expand_rule_head_bound_type_params`], which turns an UNWRITTEN type
    /// parameter into a rule-scoped variable and can only run once every file's sorts are
    /// loaded (the parameter list of a sort declared in a later file is not knowable at
    /// `load_rule`).
    ///
    /// PREPENDED, and that is what makes it safe rather than a renumbering. A De Bruijn
    /// index here is `globals.len() - 1 - position`, so inserting at the FRONT moves every
    /// existing variable one position later and leaves its index exactly where it was;
    /// the new variables take the indices above the old top (`old_len`, `old_len + 1`, …).
    /// The already-closed head, body and bound terms therefore stay valid untouched —
    /// appending instead would shift every one of them and silently re-point the head.
    ///
    /// `arity` moves with `globals` because [`Self::with_fresh_vars`] mints exactly
    /// `arity` fresh variables and indexes them by De Bruijn index: a frame that grew
    /// without it would leave the new slots unopened, which is the sharing across firings
    /// that `assert_rule_debruijn_with_bound_vars` exists to prevent.
    pub(crate) fn extend_rule_frame_with_bounds(
        &mut self,
        id: RuleId,
        extra: &[VarId],
        bounds: Vec<(u32, crate::eval::value::Value)>,
    ) {
        let entry = &mut self.rules[id.index()];
        let mut globals = Vec::with_capacity(extra.len() + entry.globals.len());
        globals.extend_from_slice(extra);
        globals.extend_from_slice(&entry.globals);
        entry.globals = globals;
        entry.arity = entry.globals.len() as u32;
        entry.type_bounds = bounds;
    }

    /// WI-20260903-FCZ3N — install this equation's WRITTEN RHS occurrence (see the
    /// `rhs_node` field), closing its Global vars to De Bruijn against the rule's own
    /// `globals` so the stored occurrence is indexed exactly as the head term beside it
    /// is. The loader calls it right after the assert, like `set_rule_head_span` and
    /// `install_rule_type_bounds` — the `RuleId`, and with it `globals`, exists only then.
    ///
    /// `pub(crate)`: the only legitimate writer is the loader, which alone holds the
    /// parse node the occurrence must be built from. A host-asserted equation has no
    /// written RHS and must not get a synthesized stand-in — the term path is the honest
    /// answer for it.
    pub(crate) fn set_rule_equation_rhs_node(&mut self, id: RuleId, occ: Rc<NodeOccurrence>) {
        let globals = self.rules[id.index()].globals.clone();
        let closed = if globals.is_empty() {
            occ
        } else {
            node_occurrence::node_to_debruijn(self, &occ, &globals)
        };
        self.rules[id.index()].rhs_node = Some(closed);
    }

    /// Replace an already-closed RHS after dictionary weaving, preserving its frame.
    pub(crate) fn replace_closed_rule_equation_rhs_node(
        &mut self,
        id: RuleId,
        rhs: Rc<NodeOccurrence>,
    ) {
        self.rules[id.index()].rhs_node = Some(rhs);
    }

    /// WI-20260903-FCZ3N — this equation's WRITTEN RHS occurrence, still De Bruijn-closed
    /// (the firing site opens it against the same `fresh` globals it opened the head
    /// with). `None` when the clause is not a source-written bodyless equation; see the
    /// `rhs_node` field.
    ///
    /// Returns a clone of the `Rc`, not a borrow: every caller is mid-fire and holds
    /// `&mut KnowledgeBase` for the opening walk that immediately follows.
    ///
    /// `pub` READER beside a `pub(crate)` WRITER, the split `rule_type_bounds` /
    /// `install_rule_type_bounds` already uses: only the loader may install one (it alone
    /// holds the parse node), while asking whether a clause kept one is an inspection any
    /// caller may make — and a suite has to, to assert the POPULATION rather than one
    /// fixture (`wi_fcz3n_simp_rhs_occurrence_test::every_fireable_source_equation_keeps_its_rhs_occurrence`).
    pub fn rule_equation_rhs_node(&self, id: RuleId) -> Option<Rc<NodeOccurrence>> {
        self.rules[id.index()].rhs_node.clone()
    }

    /// Resolve a qualified rule name to the first matching `RuleId`.
    /// Convenience for the common pattern of looking up a rule's
    /// metadata (globals, shared_arity, ...) by name. For labeled
    /// multi-head rules see [`Self::rule_ids_by_qn`] — they have
    /// multiple rids sharing one label.
    pub fn rule_id_by_qn(&self, qn: &str) -> Option<RuleId> {
        let sym = self.try_resolve_symbol(qn)?;
        if let Some(ids) = self.rules_by_label.get(&sym) {
            if let Some(&rid) = ids.first() {
                return Some(rid);
            }
        }
        self.rules_by_functor_iter(sym).next()
    }

    /// All rule ids that resolve to `qn` — label-first, then
    /// rules_by_functor fallback. Labeled multi-head rules
    /// (`rule X: H1, H2 :- B`) desugar at load time into N rules
    /// sharing label X; `using X` fans out over this list so each
    /// head contributes its own lifted implication clause. For
    /// unlabeled `qn` the returned ids are the rules whose head's
    /// functor symbol resolves to `qn` (SLD lookup semantics).
    pub fn rule_ids_by_qn(&self, qn: &str) -> Vec<RuleId> {
        self.try_resolve_symbol(qn)
            .map(|sym| self.clause_ids_of(sym))
            .unwrap_or_default()
    }

    /// The SYMBOL-keyed body of [`Self::rule_ids_by_qn`] — label-first, then the
    /// head-functor fallback. Split out (WI-898) so the "which clauses does this
    /// name have?" question has ONE owner: [`Self::has_clauses_under`] asks it as a
    /// predicate, and a caller holding a `Symbol` no longer has to round-trip
    /// through the qualified-name string to reach the same answer.
    pub fn clause_ids_of(&self, sym: Symbol) -> Vec<RuleId> {
        if let Some(ids) = self.rules_by_label.get(&sym) {
            if !ids.is_empty() {
                return ids.clone();
            }
        }
        self.rules_by_functor(sym)
    }

    /// WI-898 — does `sym` OWN CLAUSES? The allocation-free predicate form of
    /// [`Self::clause_ids_of`], asked where only existence matters.
    pub fn has_clauses_under(&self, sym: Symbol) -> bool {
        self.rules_by_label
            .get(&sym)
            .is_some_and(|ids| !ids.is_empty())
            || self.rules_by_functor_iter(sym).next().is_some()
    }

    /// WI-898 — DOES `sym` DENOTE A RELATION? The single question behind every
    /// WI-714 citation position (bare, applied, as an argument, and eval's two
    /// twins), replacing the `matches!(kind, Goal | Rule)` each of them used to
    /// spell for itself.
    ///
    /// IT IS DERIVED, NOT STAMPED, and that is the point. A relation is a name with
    /// CLAUSES INDEXED UNDER IT — that is what makes `relation_columns_across_clauses`
    /// able to answer. `Goal`/`Rule` are the kinds a clause-owning head earns, so
    /// they pass directly. An `EquationFunctor` normally owns none (its clauses sit
    /// under the `eq`/`unify` connective) and so does NOT pass — the WI-898 fix. But a
    /// scope may write one name in BOTH head shapes, and then a predicate clause IS
    /// indexed under it and the relational reading is real; asking the index says so
    /// whatever the mint stamped.
    ///
    /// Deriving replaced a stamp-then-patch first cut, which classified such a name by
    /// which of its two rules pass 3 reached first — MEASURED: the same two rules
    /// swapped answered `EquationFunctor` and `Goal`. Patching that needed a mutable
    /// kind, and a mutable kind is a fact two writers can disagree about; there is no
    /// stamp here to disagree with. The extra index read costs nothing on the common
    /// paths: only an `EquationFunctor` reaches it.
    pub fn cites_a_relation(&self, sym: Symbol) -> bool {
        use crate::intern::SymbolKind;
        // `has_kind`, not `kind_of`: this is the MEMBERSHIP question WI-925 split the
        // two readings for. `kind_of` reports the keyword the declaration opened with,
        // so asking it "is this a relation" would re-create the source-order dependence
        // — the same defect, one level up, that made this function derived rather than
        // stamped in the first place.
        self.has_kind(sym, SymbolKind::Goal)
            || self.has_kind(sym, SymbolKind::Rule)
            || (self.has_kind(sym, SymbolKind::EquationFunctor) && self.has_clauses_under(sym))
    }

    /// Snapshot every active source clause resolved by `qn`: labeled clauses
    /// first, then the head-functor fallback. This is the value-facing peer of
    /// [`Self::rule_ids_by_qn`] for program inspection outside the resolver.
    pub fn program_clauses_by_qn(&self, qn: &str) -> Vec<ProgramClause> {
        self.rule_ids_by_qn(qn)
            .into_iter()
            .filter(|rid| self.is_rule_alive(*rid))
            .map(|rid| self.program_clause(rid))
            .collect()
    }

    /// The clause's citation label. Every clause the loader stores has one
    /// (WI-20261121-G8E02, [`ClauseLabel`]); `None` is a clause asserted while a program
    /// runs, which resolves through `rules_by_functor` on its head.
    pub fn rule_label(&self, id: RuleId) -> Option<Symbol> {
        self.rules[id.index()].label
    }

    /// Tag an already-asserted rule with a citation label so
    /// `rule_id_by_qn(label_qn)` resolves it even when the head's
    /// functor differs from the label (post-proposal-032 unified
    /// head-as-conclusion encoding). Idempotent re-tagging with the
    /// same label is allowed; a different label is a programming bug
    /// and panics.
    ///
    /// PRIVATE since WI-20261121-G8E02: a clause takes its label where it is stored, from
    /// the [`ClauseLabel`] its caller states ([`Self::label_clause`]), and nowhere else.
    fn set_rule_label(&mut self, id: RuleId, label: Symbol) {
        let entry = &mut self.rules[id.index()];
        match entry.label {
            Some(existing) if existing == label => return,
            Some(existing) => {
                panic!("rule {id:?} already labeled {existing:?}, cannot re-tag as {label:?}")
            }
            None => entry.label = Some(label),
        }
        self.rules_by_label.entry(label).or_default().push(id);
    }

    /// Assert a rule using a CALLER-PROVIDED Global VarIds list as the DeBruijn
    /// frame (proposal 031), occurrence body supplied directly (WI-372). The
    /// head + occurrences are reindexed against the collected `vars` rather than
    /// recomputed from the rule's own free vars; any Global VarId NOT in
    /// `seed_globals` is appended in first-seen order. Used by
    /// `dispatch_structured` to synthesize step rules in the parent's variable
    /// frame so shared variable names produce identical DeBruijn indices (and
    /// therefore identical `var_<i>` SMT names) across the parent rule and every
    /// step's cited-rule lift. The shared-frame twin of
    /// [`Self::assert_rule_debruijn_with_nodes`]; a term-bodied caller converts
    /// once via [`Self::term_body_to_nodes`].
    #[allow(clippy::too_many_arguments)]
    pub fn assert_rule_debruijn_with_nodes_in_frame(
        &mut self,
        head: impl Into<crate::eval::value::Value>,
        body_nodes: Vec<Rc<NodeOccurrence>>,
        seed_globals: &[VarId],
        clause_kind: ClauseKind,
        domain: Symbol,
        meta: Option<TermId>,
        label: ClauseLabel,
    ) -> RuleId {
        // `term_to_debruijn` / `node_to_debruijn` map positions in reverse (last
        // entry → DeBruijn 0). Parent's seed must stay at the TAIL so its shared
        // vars retain DeBruijn 0..seed_len-1 (matching the parent's own
        // assignment); step-introduced vars are prepended. Vars are collected
        // from head + occurrences in the SAME first-occurrence order as
        // `assert_rule_debruijn_with_nodes` (so frame alignment is preserved).
        let head = head.into();
        let seen: std::collections::HashSet<u32> = seed_globals.iter().map(|v| v.raw()).collect();
        let mut vars = Vec::new();
        let mut collected = std::collections::HashSet::new();
        self.collect_value_head_vars(&head, &mut vars, &mut collected);
        for n in &body_nodes {
            node_occurrence::collect_occurrence_global_vars_ordered(
                self,
                n,
                &mut vars,
                &mut collected,
            );
        }
        vars.retain(|v| !seen.contains(&v.raw()));
        vars.extend(seed_globals.iter().copied());

        let shared_arity = seed_globals.len() as u32;
        self.finalize_rule_debruijn_nodes(
            head,
            body_nodes,
            vars,
            shared_arity,
            clause_kind,
            domain,
            meta,
            label,
        )
    }

    /// Number of leading DeBruijn slots that are shared with a parent
    /// rule's frame. Zero for ordinary rules; positive for
    /// step rules synthesized via `assert_rule_debruijn_with_nodes_in_frame`.
    pub fn rule_shared_arity(&self, id: RuleId) -> u32 {
        self.rules[id.index()].shared_arity
    }

    /// Convert a single term: replace Global(vid) with DeBruijn(index).
    /// Index is `var_order.len() - 1 - position_in_var_order`. It leaves an already-closed
    /// `Var::DeBruijn` alone, which is what lets a bound be re-closed after the frame was
    /// PREPENDED to, since prepending preserves every existing index.
    fn term_to_debruijn(&mut self, term: TermId, var_order: &[VarId]) -> TermId {
        match self.terms.get(term).clone() {
            Term::Var(Var::Global(vid)) => {
                if let Some(pos) = var_order.iter().position(|v| *v == vid) {
                    let idx = (var_order.len() - 1 - pos) as u32;
                    self.alloc(Term::Var(Var::DeBruijn(idx)))
                } else {
                    term // not in var_order, keep as Global
                }
            }
            Term::Var(Var::DeBruijn(_)) => term,
            Term::Fn { .. } => {
                self.map_fn_children(term, |kb, id| kb.term_to_debruijn(id, var_order))
            }
            _ => term,
        }
    }

    /// Open a de Bruijn term: replace `DeBruijn(i)` with `Global(fresh_vars[i])`.
    /// `fresh_vars`: array of fresh VarIds, indexed by de Bruijn index.
    ///
    /// INTERNS, and a fresh `VarId` makes every var term it mints NEW — so this is
    /// for a term that must be a `TermId` (the occurrence opener's remaining
    /// `TermId`-typed type fields, `open_debruijn_node`). It is NOT on the
    /// answer-link path any more: a link rides [`Self::substitute_vars_transient`]
    /// (WI-20260905-N20EZ), which is the same substitution off the store.
    pub fn term_from_debruijn(&mut self, term: TermId, fresh_vars: &[VarId]) -> TermId {
        match self.terms.get(term).clone() {
            Term::Var(Var::DeBruijn(idx)) => {
                if let Some(&vid) = fresh_vars.get(idx as usize) {
                    self.alloc(Term::Var(Var::Global(vid)))
                } else {
                    term // index out of range, keep as DeBruijn
                }
            }
            Term::Var(Var::Global(_)) => term,
            Term::Fn { .. } => {
                self.map_fn_children(term, |kb, id| kb.term_from_debruijn(id, fresh_vars))
            }
            _ => term,
        }
    }

    /// A NON-INTERNING term substitution (WI-20260905-N20EZ): replace the
    /// variable leaves `leaf` answers for, share everything it leaves alone, and
    /// touch the hash-consed store not at all. A substituted leaf is whatever
    /// `Value` `leaf` returned; a `Fn` with a substituted leaf beneath it is
    /// rebuilt as the `Value::Entity` spine a value fact uses; a `Fn` — or any
    /// leaf — with NO substitution beneath it is returned as the SHARED
    /// `Value::Term` it already is. That last rule is what keeps `Value`'s missing
    /// `Ident` carrier out of the picture: only `Term::Fn` spine nodes are ever
    /// converted, and `Ident` / `Bottom` / `Const` / `Ref` ride through unchanged.
    ///
    /// Why not [`Self::term_from_debruijn`] / [`Self::apply_subst`]: those intern
    /// the result, and a fresh `VarId` makes each var term new, so hash-consing
    /// could never dedup an opened link and the store grew once per link per
    /// clause opened, for ever (MEASURED +1/+2/+2/+2/+3 over the ticket's shapes;
    /// the store is monotone under a scoped-KB layer by design, WI-SPGBP). The
    /// `named` order is the source term's, which is already the canonical order
    /// `Value::Entity` requires.
    pub(crate) fn substitute_vars_transient(
        &mut self,
        term: TermId,
        leaf: &mut dyn FnMut(&mut Self, &Var) -> Option<crate::eval::value::Value>,
    ) -> crate::eval::value::Value {
        use crate::eval::value::Value;
        match self.terms.get(term).clone() {
            Term::Var(v) => leaf(self, &v).unwrap_or(Value::term(term)),
            Term::Fn {
                functor,
                pos_args,
                named_args,
            } => {
                // `map_fn_children`'s idiom: stack buffers and a `changed` flag set
                // in the map, so an untouched node costs no heap allocation and a
                // rebuilt one costs the two `Rc` payloads only.
                let mut changed = false;
                let mut sub = |kb: &mut Self, a: TermId| {
                    let v = kb.substitute_vars_transient(a, leaf);
                    if !matches!(v, Value::Term { id } if id == a) {
                        changed = true;
                    }
                    v
                };
                let pos: SmallVec<[Value; 4]> = pos_args.iter().map(|&a| sub(self, a)).collect();
                let named: SmallVec<[(Symbol, Value); 2]> =
                    named_args.iter().map(|&(s, a)| (s, sub(self, a))).collect();
                if changed {
                    Value::Entity {
                        functor,
                        pos: Rc::from(&pos[..]),
                        named: Rc::from(&named[..]),
                    }
                } else {
                    Value::term(term)
                }
            }
            _ => Value::term(term),
        }
    }

    /// [`Self::substitute_vars_transient`] on every carrier: a term goes through it, a
    /// variable on any carrier is `leaf`'s, an entity or tuple spine is rebuilt only where a
    /// child changed, and an occurrence is `node`'s — the caller's opener; one that hands
    /// back a new `Rc` counts as a change, so its parent spine is rebuilt. A scalar or a
    /// runtime handle (a closure, a stream, a map) holds no variable and rides through as it
    /// is.
    pub(crate) fn substitute_vars_transient_value(
        &mut self,
        v: &crate::eval::value::Value,
        leaf: &mut dyn FnMut(&mut Self, &Var) -> Option<crate::eval::value::Value>,
        node: &mut dyn FnMut(&mut Self, &Rc<NodeOccurrence>) -> Rc<NodeOccurrence>,
    ) -> crate::eval::value::Value {
        self.substituted_value(v, leaf, node).unwrap_or_else(|| v.clone())
    }

    /// The walk of [`Self::substitute_vars_transient_value`]: `None` when nothing in `v`
    /// was substituted, so an untouched spine is shared rather than rebuilt.
    fn substituted_value(
        &mut self,
        v: &crate::eval::value::Value,
        leaf: &mut dyn FnMut(&mut Self, &Var) -> Option<crate::eval::value::Value>,
        node: &mut dyn FnMut(&mut Self, &Rc<NodeOccurrence>) -> Rc<NodeOccurrence>,
    ) -> Option<crate::eval::value::Value> {
        use crate::eval::value::Value;
        if let Some(var) = term_view::TermView::index_var(v, self) {
            return leaf(self, &var);
        }
        // `substitute_vars_transient`'s idiom: stack buffers and a `changed` flag, so an
        // untouched spine costs no heap allocation.
        let mut children = |kb: &mut Self, pos: &[Value], named: &[(Symbol, Value)]| {
            let mut changed = false;
            let mut sub = |kb: &mut Self, c: &Value| match kb.substituted_value(c, leaf, node) {
                Some(out) => {
                    changed = true;
                    out
                }
                None => c.clone(),
            };
            let pos: SmallVec<[Value; 4]> = pos.iter().map(|c| sub(kb, c)).collect();
            let named: SmallVec<[(Symbol, Value); 2]> =
                named.iter().map(|(s, c)| (*s, sub(kb, c))).collect();
            changed.then(|| (Rc::from(&pos[..]), Rc::from(&named[..])))
        };
        match v {
            Value::Term { id } => {
                let out = self.substitute_vars_transient(*id, leaf);
                (!matches!(out, Value::Term { id: same } if same == *id)).then_some(out)
            }
            Value::Node(occ) => {
                let out = node(self, occ);
                (!Rc::ptr_eq(&out, occ)).then(|| Value::Node(out))
            }
            Value::Entity { functor, pos, named } => children(self, pos, named)
                .map(|(pos, named)| Value::Entity { functor: *functor, pos, named }),
            Value::Tuple { pos, named } => {
                children(self, pos, named).map(|(pos, named)| Value::Tuple { pos, named })
            }
            Value::Var(_)
            | Value::Int(_)
            | Value::BigInt(_)
            | Value::Float(_)
            | Value::Bool(_)
            | Value::Str(_)
            | Value::Unit
            | Value::SymbolRef(_)
            | Value::Closure(_)
            | Value::OpRef { .. }
            | Value::Stream(_)
            | Value::Substitution(_)
            | Value::Map(_)
            | Value::Cell(_)
            | Value::Kb(_)
            | Value::FactRef(_)
            | Value::Relation { .. } => None,
        }
    }

    /// `vid`'s chain end when it is CONCRETE — `None` for an unbound var and for a
    /// chain ending at one. The shape every σ-reading gate wants for a value-level
    /// var inside a compound carrier (`value_is_ground`, the open-world-ref reader,
    /// `collect_unbound_vars_value`): recurse into `Some`, treat `None` as "a var".
    pub(crate) fn chase_to_concrete<'s>(
        &self,
        vid: VarId,
        subst: &'s subst::Substitution,
    ) -> Option<&'s crate::eval::value::Value> {
        let end = self.chase_var(vid, subst)?;
        (self.value_global_var(end).is_none()).then_some(end)
    }

    /// Get the arity (number of de Bruijn variables) of a rule.
    pub fn rule_arity(&self, id: RuleId) -> u32 {
        self.rules[id.index()].arity
    }

    // ── Rule classification ─────────────────────────────────────

    /// The canonical equality functor — `anthill.prelude.PartialEq.eq`, the head
    /// symbol every loaded equation (`lhs = rhs`) carries, and the one the loader
    /// builds equation heads with (`load.rs`).
    ///
    /// `@[simp]` firing (`simp_rewrite`) must look up `rules_by_functor` under
    /// *this* symbol, not a freshly-interned bare `eq`: the two differ once the
    /// prelude is registered, so a bare `intern("eq")` finds none of the loaded
    /// `@[simp]` equations (WI-283).
    ///
    /// WI-969 — PANICS on a KB that was never bootstrapped, where this used to
    /// fall back to a bare `intern("eq")`. The fallback had no production
    /// reachability (every real path loads, and every load calls
    /// [`load::register_prelude`]); it existed
    /// so unit tests could skip bootstrap, and it bought that at the price of a
    /// SECOND spelling of the canonical equality head. That second spelling fails
    /// silently in the worst way — a `@[simp]` rule built on it simply never
    /// matches, so the rewrite does not happen and nothing reports why (WI-283 is
    /// that bug). A missing prelude is now a loud, immediate error instead.
    pub fn eq_functor(&mut self) -> Symbol {
        // WI-644 / proposal 004: the `eq`/`neq` ops moved from `Eq` to its base
        // `PartialEq` (Eq is now the lawful marker requiring PartialEq). Equation
        // heads and `@[simp]` lookups key on this symbol.
        self.try_resolve_symbol("anthill.prelude.PartialEq.eq")
            .expect(
                "eq_functor: `anthill.prelude.PartialEq.eq` is unregistered — this KB was \
             never bootstrapped. Load into it (every load entry point bootstraps) or, \
             for a hand-built KB that never loads, call `load::register_prelude` first.",
            )
    }

    /// The structural equality functor, `anthill.kernel.struct_eq` (`===`). Panics on a KB
    /// that was never bootstrapped, as [`Self::eq_functor`] does.
    pub(crate) fn struct_eq_functor(&self) -> Symbol {
        self.try_resolve_symbol("anthill.kernel.struct_eq").expect(
            "struct_eq_functor: `anthill.kernel.struct_eq` is unregistered — this KB was never \
             bootstrapped",
        )
    }

    /// The canonical unification functor — `anthill.kernel.unify`, the head an
    /// `<=>`-spelled equation carries (proposal 049). The bind-side peer of
    /// [`Self::eq_functor`]: equational rule selection (`apply_eq_rules`, the
    /// typer's `try_fire`) queries/scans under BOTH so a migrated `<=>` equation
    /// and a legacy `=` one are both found while WI-526's `=`→`<=>` relabel is
    /// in flight.
    ///
    /// WI-969 — PANICS on a never-bootstrapped KB, for the reasons at
    /// [`Self::eq_functor`]; the bare-`unify` fallback is gone.
    pub fn unify_functor(&mut self) -> Symbol {
        self.try_resolve_symbol("anthill.kernel.unify").expect(
            "unify_functor: `anthill.kernel.unify` is unregistered — this KB was never \
             bootstrapped. Load into it (every load entry point bootstraps) or, for a \
             hand-built KB that never loads, call `load::register_prelude` first.",
        )
    }

    /// WI-627: is `functor` the KB's canonical equality / unification connective
    /// head — the `anthill.prelude.PartialEq.eq` (`=`) or `anthill.kernel.unify` (`<=>`)
    /// symbol every genuine equation carries? Compares RESOLVED SYMBOL IDENTITY,
    /// not the short name: a carrier's OWN `eq` operation (`Set.eq` / `Map.eq` —
    /// the WI-350/WI-444 short-name override the semantic `=`/`eq` dispatch
    /// resolves against) is a DIFFERENT symbol that merely *shares* the short
    /// name, so it is a normal relational op — NOT an equational law to be
    /// unindexed by WI-139 nor dropped from SLD candidates by [`Self::is_equation`].
    /// This is the single source of truth `is_equation` (here) and
    /// [`load::is_equational_head`](crate::kb::load::is_equational_head) both
    /// classify through, so the two can never diverge.
    ///
    /// Reads the cached [`Self::eq_connective_sym`] / [`Self::unify_connective_sym`]
    /// (O(1), no interning — the `&self`-only peer of the `&mut`
    /// [`Self::eq_functor`] / [`Self::unify_functor`]). Each connective is tested
    /// INDEPENDENTLY, by EXACT SYMBOL, so the classification never hinges on both
    /// being defined together.
    ///
    /// WI-969 — an uncached connective answers `false`: a KB with no canonical
    /// equality connective has no equality connective. It used to fall back to
    /// SHORT-NAME matching, which is precisely the `Map.eq` / `Set.eq`
    /// mis-classification WI-627 fixed — a carrier's own `eq` merely SHARES the
    /// short name and is a normal relational op, so matching it here would unindex
    /// it (WI-139) and drop it from SLD candidates. [`Self::cache_connective_syms`]
    /// already documented that arm as the hazard to avoid; now it cannot be taken.
    /// Only a never-bootstrapped KB reaches this branch (the cache is filled by
    /// `register_builtin_tags` and `resolve_builtins`), and `false` is a
    /// DEFINED answer there rather than a guess — the same line the sibling
    /// fallbacks in `eq_functor` / `unify_functor` were removed on.
    pub(crate) fn is_equality_connective_functor(&self, functor: Symbol) -> bool {
        // Two `Symbol` comparisons, always — an uncached connective is `None`, which
        // no `Some(functor)` equals. WI-969: this was a closure over a short name
        // because the uncached case did string work; nothing here reads a name now.
        self.eq_connective_sym == Some(functor) || self.unify_connective_sym == Some(functor)
    }

    /// WI-665: drop the cached simp gate ([`Self::simp_gate_cache`]) only when a
    /// mutation touched the `eq`/`unify` buckets — the ONLY functors
    /// [`super::resolve`]'s `has_directional_rewrite` counts (it scans
    /// `simp_equation_rids`, i.e. those two buckets). A mutation to any other
    /// functor cannot change the gate's value, so leaving the cache intact is
    /// sound and avoids the recompute WI-646 forced on every fact write. The
    /// gate-dependency predicate is exactly [`Self::is_equality_connective_functor`]
    /// — the same one `has_directional_rewrite` classifies through — so the
    /// invalidation can never under-match the computation (the WI-643 stale-gate
    /// class). O(1): the connective syms are cached, so this is two `Symbol`
    /// compares on the common prelude-loaded path.
    fn invalidate_simp_gate_if_connective(&mut self, functor: Symbol) {
        if self.is_equality_connective_functor(functor) {
            self.simp_gate_cache = None;
        }
    }

    /// Is `op` `anthill.prelude.PartialEq.neq` — the one spec operation whose body no carrier
    /// may replace (`LoadError::CarrierSuppliesNeq`)?
    pub fn is_neq_op(&self, op: Symbol) -> bool {
        self.neq_sym
            .is_some_and(|neq| op == neq || self.canonical_sym(op) == neq)
    }

    /// WI-627: (re)resolve and cache the equality-connective symbols read by
    /// [`Self::is_equality_connective_functor`]. Called at the end of
    /// [`Self::register_builtin_tags`] (where `register_builtin_tag` first defines
    /// both) and [`Self::resolve_builtins`] (the builtin-symbol remap hook), so the
    /// cache reflects the final canonical symbols regardless of load order.
    fn cache_connective_syms(&mut self) {
        // WI-644 split: the `eq` op lives on `PartialEq` (Eq is the lawful marker
        // requiring it), so the canonical `=` connective a genuine equation head
        // carries is `PartialEq.eq` (== `eq_functor()`), NOT the pre-split `Eq.eq`.
        // Keying on `Eq.eq` here would resolve to `None`, and the `is_equality_-
        // connective_functor` fallback would revert to SHORT-NAME matching — exactly
        // the mis-classification of a carrier's own `eq` (`Map.eq`/`Set.eq`) that
        // WI-627 fixed.
        self.eq_connective_sym = self.try_resolve_symbol("anthill.prelude.PartialEq.eq");
        self.unify_connective_sym = self.try_resolve_symbol("anthill.kernel.unify");
        self.neq_sym = self.try_resolve_symbol("anthill.prelude.PartialEq.neq");
        self.kernel_not_sym = self.try_resolve_symbol("anthill.kernel.not");
        self.or_connective_sym = self.try_resolve_symbol("anthill.kernel.or");
        self.and_connective_sym = self.try_resolve_symbol("anthill.kernel.and");
        self.reify_operation_sym = self.try_resolve_symbol("anthill.prelude.Error.reify");
        self.error_sort_sym = self.try_resolve_symbol("anthill.prelude.Error");
        self.type_pattern_sym = self.try_resolve_symbol("anthill.reflect.TypePattern");
        self.sort_goal_info_sym = self.try_resolve_symbol("anthill.reflect.SortGoalInfo");
        self.runtime_account_syms =
            RuntimeAccount::ALL.map(|account| self.try_resolve_symbol(account.qualified_name()));
    }

    /// WI-646 — the candidate equational rule ids for `@[simp]` firing:
    /// the `eq` (`=`) bucket plus the `unify` (`<=>`) bucket. ONE helper for the eq+unify
    /// SELECTION that `has_simp_equations`, `try_fire`, `fire_simp_equation` (and
    /// the [`Self::has_directional_rewrite`] gate) all previously spelled inline —
    /// so the gate can never again drift from the fire sites (that drift, an
    /// `eq`-only gate against `eq`+`unify` fire sites, is exactly what caused the
    /// WI-643 regression). Callers still apply their own per-rule filter
    /// (`is_equation` + `@[simp]` / directional) on the returned ids.
    pub(crate) fn simp_equation_rids(&mut self) -> Vec<RuleId> {
        let eq_sym = self.eq_functor();
        let unify_sym = self.unify_functor();
        let mut rids = self.rules_by_functor(eq_sym);
        if unify_sym != eq_sym {
            rids.extend(self.rules_by_functor(unify_sym));
        }
        rids
    }

    /// Check if a rule is an equation: head functor is the canonical `eq` (`=`)
    /// or `unify` (`<=>`, proposal 049) connective with 2 positional args and an
    /// empty body. The classification is **type-independent** — purely the head
    /// shape — so it recognizes a migrated `<=>` equation identically to a legacy
    /// `=` one. WI-627: the connective test is by RESOLVED SYMBOL
    /// ([`Self::is_equality_connective_functor`]), so a carrier's own bodyless
    /// `eq(empty(), empty())` base case (`Map.eq`, a different symbol sharing the
    /// short name) is NOT mistaken for a law and dropped from SLD candidates.
    ///
    /// THE EMPTY BODY IS PART OF THE QUESTION HERE, and stays so
    /// (WI-20260820-8RJK8). This is the UNCONDITIONAL-equation predicate, read by
    /// the resolver's candidate triage (`step_init` / `rule_is_dead`) to mean "this
    /// candidate is a law, not a clause that can resolve the goal", and by the
    /// loader's `=`-spelling refusal (WI-888). A GUARDED equation
    /// (`lhs = rhs :- g`) IS a Horn clause with a body and has always been one of
    /// those candidates; 8RJK8 gave it a second reading — a conditional REWRITE —
    /// without taking the first away. The rewrite reading is
    /// [`Self::has_equational_head`], which is this shape test with the body clause
    /// dropped, and every FIRING site asks that one.
    pub fn is_equation(&self, id: RuleId) -> bool {
        if !self.rules[id.index()].body_nodes.is_empty() {
            return false;
        }
        self.has_equational_head(id)
    }

    /// A guarded `=` law — `isEmpty(?s) = true :- splitFirst(?s) === none`: a live rule with
    /// a body whose head is the `eq` connective. A clause of `eq` that a proof from Γ takes as
    /// a premise (kernel-language.md §5.3).
    pub fn is_guarded_eq_law(&self, id: RuleId) -> bool {
        let entry = &self.rules[id.index()];
        !entry.retracted
            && !entry.body_nodes.is_empty()
            && matches!(
                term_view::TermView::head(&entry.head, self),
                term_view::ViewHead::Functor { functor, pos_arity: 2, .. }
                    if self.eq_connective_sym == Some(functor)
            )
    }

    /// WI-20260820-8RJK8 — the EQUATION-HEAD shape alone: the canonical `eq` (`=`)
    /// or `unify` (`<=>`) connective at 2 positional args, on a live rule. Body-
    /// agnostic, and that is the whole difference from [`Self::is_equation`].
    ///
    /// This is what a FIRING site selects by. An equation's guard is its ordinary
    /// `:- body` (proposal 043 §4.1, `docs/design/constrained-term-substrate.md`
    /// "Conditional rewrite rules"), evaluated post-match against the match
    /// substitution by [`super::simp_rewrite::guard_holds`] — so a non-empty body
    /// no longer disqualifies a rule from being a rewrite, it gives it a
    /// precondition. `@[simp]` remains the ENABLEMENT (WI-881): the tag,
    /// not the body, is what decides whether anything fires.
    pub fn has_equational_head(&self, id: RuleId) -> bool {
        let entry = &self.rules[id.index()];
        if entry.retracted {
            return false;
        }
        // WI-348: the resolver's candidate triage (`resolve.rs` eq/non-eq split)
        // calls this on EVERY matched candidate, so a value-fact head — a
        // `Modify[c]`-effect `OperationInfo`, an entity `FieldInfo`, a
        // value-in-type fact — reaches here and must NOT hit the term-only
        // `rule_head` reader (which panics on a `Value::Entity`/`Value::Node`).
        // Read the head functor + positional arity carrier-agnostically via
        // `TermView`: behaviour-identical for the universal `Value::Term(Fn)` head
        // (same functor symbol, `pos_arity == pos_args.len()`), and a value fact —
        // never `eq`-headed — falls through to `false` as it always should.
        match term_view::TermView::head(&entry.head, self) {
            term_view::ViewHead::Functor {
                functor,
                pos_arity,
                ..
            } => self.is_equality_connective_functor(functor) && pos_arity == 2,
            _ => false,
        }
    }

    /// Instantiate a rule's body with fresh variables, incorporating bindings
    /// from a discrimination tree match.
    ///
    /// The discrim tree's `tree_subst` has a mix of entries:
    /// - **Query vars** → rule-head subterms (concrete values or `Var(rule_vid)`)
    /// - **Rule vars** → concrete query subterms (when query had concrete values)
    ///
    /// This method:
    /// 1. Builds a rename map: for each rule var, use concrete value from
    ///    tree_subst if available, otherwise create a fresh var
    /// 2. Applies rename to rule body → `fresh_body`
    /// 3. Builds `answer_links` mapping query vars to fresh vars (or concrete
    ///    values) based on tree_subst entries
    ///
    /// Returns `(fresh_nodes, answer_links)`: the opened, head-match-renamed
    /// occurrence body (pushed by the resolver as `Value::Node` goals) and
    /// `answer_links` mapping query variables to their fresh counterparts (or
    /// concrete values).
    ///
    /// AN ANSWER LINK IS TRANSIENT (WI-20260905-N20EZ): it is built off the
    /// hash-consed store by [`Self::substitute_vars_transient`] — `Value::Var` for a
    /// fresh leaf, `Value::Entity` for a spine rebuilt above one, the SHARED
    /// `Value::Term` for anything untouched — so no `kb.alloc` happens on this
    /// path. Every reader chases it through [`Self::chase_var`], which follows all
    /// three carriers. The resolver's goal walk σ-applies a link through
    /// [`Self::reify_value_transient`] (WI-20260906-7YPGM), which keeps the rebuild
    /// off the store too, so the WALK enters nothing — including a linked leaf still
    /// UNBOUND when a later `Value::Term` conjunct walks over it, which was that
    /// ticket's residue and was interned (measured +2 per resolve of `[loose(?x, ?y),
    /// simple(?y)]` as `Value::Term` goals; a rule body walks its own vars as
    /// occurrences and paid nothing). Pinned flat in
    /// `wi_7ypgm_goal_walk_flatness_test::the_walk_is_flat_over_an_unbound_link`.
    ///
    /// The head match's own bindings ride as they were bound, on every carrier — a
    /// closure the goal hands a clause included — so a goal that makes a head match
    /// over an `Entity` spine does not put the spine back into the store either.
    pub fn with_fresh_vars(
        &mut self,
        id: RuleId,
        tree_subst: &subst::Substitution,
    ) -> (Vec<Rc<NodeOccurrence>>, subst::Substitution) {
        let arity = self.rules[id.index()].arity;
        // WI-373 gap 3 (delivered): a query var matched against a position
        // INSIDE a value rule head now threads a nested `VarPath` and
        // `extract_value_at_path` descends into the head's `Value::Node` child
        // (the discrim binding-extraction), so the head match enters
        // `tree_subst` carrier-faithfully — no longer an empty/unconstrained
        // answer. The arity > 0 path below never reads the head term (the
        // match is fully encoded in `tree_subst`), so a value rule head no
        // longer needs the term-only `rule_head` reader here. Only the
        // arity == 0 legacy path reads it (for the head's Global vars) — it
        // takes `rule_head` locally, and a value head there stays the LOUD
        // guard (a ground value-headed rule has no head vars to collect; an
        // arity-0 value rule with head vars is WI-342-P3 / gap 1 territory).
        // WI-246: the rule's occurrence body — opened + head-match-renamed, then
        // pushed by the resolver as `Value::Node` goals (and driving the
        // caller-var delay pre-check). The term body (`RuleEntry.body`) is no
        // longer opened/renamed here — it is on no resolution path.
        let body_nodes = self.rules[id.index()].body_nodes.clone();

        // A head match binds on every carrier the goal and the head are written on — a term,
        // an occurrence, an entity spine, a scalar, and a value with no term form at all (a
        // closure an operation returned, a lambda written as an argument). Each binding
        // rides into the clause AS THE VALUE IT IS: a slot the match bound goes into
        // `body_rename`, which `substitute_occurrence` splices on any carrier, and a caller's
        // link is opened by [`Self::substitute_vars_transient_value`], which reads every
        // carrier. Nothing is lowered to a term on the way, so the match's `contradiction`
        // means what it says — the two sides do not unify, or an occurs check failed — and a
        // binding is never the reason a candidate is dropped.
        if arity > 0 {
            // De Bruijn path: allocate N fresh vars, open DeBruijn to Global
            let name_sym = self.intern("_");
            let fresh_vars: Vec<VarId> = (0..arity).map(|_| self.fresh_var(name_sym)).collect();
            self.open_rule_provider_requirements(id, &fresh_vars);

            // Build answer_links (query var → fresh var) and body_rename
            // (fresh var → concrete value from head match).
            //
            // tree_subst contains two kinds of entries:
            // 1. Synthetic VarId(u32::MAX - n): DeBruijn var n matched a
            //    concrete query value. These are substituted directly into
            //    the body via body_rename. NOT added to answer_links — the
            //    fresh var is eliminated from the body, so adding it to the
            //    caller's substitution via bind_compressed would be dead
            //    work (O(n²) scan for nothing).
            // 2. Query VarId: query var matched a subterm of the rule head.
            //    Open any DeBruijn vars in the value to their fresh globals.
            let mut answer_links = subst::Substitution::new();
            let mut body_rename = subst::Substitution::new();
            // Two passes (WI-624): `body_rename` must be COMPLETE before any
            // query-var link is opened. A nonlinear head (`unbox(box(v: ?v), ?v)`)
            // binds the rule var concretely through one occurrence (a synthetic
            // entry) while a query var links to the SAME rule var through
            // another; the link must resolve through `body_rename`, else it
            // dangles on a fresh var the rename-substituted body never binds
            // and the answer leaks an unbound fresh var. (The arity-0 legacy
            // path below always threaded links through its `rename` — this
            // restores that parity for the De Bruijn path.)
            for (ts_vid, bound) in tree_subst.iter() {
                // `u32::MAX - n` decode (`Var::synthetic_debruijn_index`); this
                // is now its sole caller (the former `apply_eq_rules` /
                // `instantiate_eq_rhs` site is gone — `fire_simp_equation` binds
                // head vars via `match_view` instead).
                if let Some(db_index) = Var::synthetic_debruijn_index(*ts_vid, arity) {
                    if let Some(&fresh_vid) = fresh_vars.get(db_index) {
                        body_rename.bind_value(self, fresh_vid, bound.clone());
                    }
                }
            }
            // The link is built OFF the store (N20EZ, see the method doc). The
            // head-match rename is folded into the leaf: a slot the match bound
            // concretely takes that value directly — what a second
            // `apply_subst(opened, &body_rename)` pass used to do — and any other
            // slot becomes its fresh var as a `Value::Var`.
            let mut rename_or_fresh = |_: &mut Self, v: &Var| match v {
                Var::DeBruijn(i) => {
                    // A slot outside the rule's arity is a LOADER bug (the recorded
                    // arity is smaller than the head's highest index). Loud: the old
                    // `term_from_debruijn` kept it as a De Bruijn term, which then
                    // matched as a constant, silently.
                    //
                    // Not a `contradiction`: that flag means the match failed — the
                    // two sides do not unify, or an occurs check — and this is an
                    // invariant violation inside our own loader. No anthill source
                    // can produce a head whose index exceeds the arity recorded for
                    // it, so there is no legitimate program to protect, and dropping
                    // the candidate would turn a loader bug into a silently missing
                    // answer.
                    let f = *fresh_vars.get(*i as usize).unwrap_or_else(|| {
                        panic!(
                            "with_fresh_vars: De Bruijn slot #{i} is outside the rule's \
                             arity {arity} — the loader recorded a smaller arity than \
                             the head uses"
                        )
                    });
                    Some(
                        body_rename
                            .resolve_as_value(f)
                            .cloned()
                            .unwrap_or(crate::eval::value::Value::Var(Var::Global(f))),
                    )
                }
                _ => None,
            };
            // A head subterm on an occurrence (a value head) opens as the body does. The
            // opener keeps an index outside `fresh_vars` as it is where the leaf above
            // panics, so the same loader bug is caught here before it reaches σ.
            let mut open_node = |kb: &mut Self, occ: &Rc<NodeOccurrence>| {
                let opened = node_occurrence::open_debruijn_node(kb, occ, &fresh_vars);
                debug_assert!(
                    !kb.mentions_debruijn(&crate::eval::value::Value::Node(Rc::clone(&opened))),
                    "with_fresh_vars: a head subterm keeps a De Bruijn slot outside the rule's \
                     arity {arity} — the loader recorded a smaller arity than the head uses"
                );
                node_occurrence::substitute_occurrence(kb, &opened, &body_rename)
            };
            for (ts_vid, bound) in tree_subst.iter() {
                let ts_vid = *ts_vid;
                if Var::synthetic_debruijn_index(ts_vid, arity).is_some() {
                    continue;
                }
                let linked =
                    self.substitute_vars_transient_value(bound, &mut rename_or_fresh, &mut open_node);
                // Occurs check: the rename can route the query var's own
                // term back into its link (`p(box(v: g(?q)), ?q)` links
                // ?q → g(?q)); the SLD bind path is not occurs-checked and
                // a cyclic σ overflows reify/fingerprint. Correct
                // semantics is occurs-FAILURE — flag the whole match as
                // contradictory (the resolver drops the candidate, same as
                // a tree_subst contradiction). Resolving through the links
                // built so far also catches mutual cycles
                // (?a → f(?b), ?b → g(?a)). Pure opened links can't cycle
                // (a rule head has no query vars), so the check rides the
                // rename branch only.
                if !body_rename.is_empty() && self.occurs_in_value(ts_vid, &linked, &answer_links) {
                    answer_links.contradiction = true;
                    break;
                }
                answer_links.bind_value(self, ts_vid, linked);
            }

            // Occurrence body: De Bruijn-open with the same fresh vars, then
            // apply the head-match rename via `substitute_occurrence` (replace
            // fresh vars with the concrete head-match values; unmatched fresh
            // vars stay as variables, bound during body resolution).
            // WI-298: thread `self` into the opener so it can remap DeBruijn
            // vars inside the remaining TermId-typed Expr fields
            // (Let.type_annotation, Apply.type_args, ApplyWithin.type_args)
            // via `term_from_debruijn`, mirroring `node_to_debruijn` on the
            // closing side.
            let mut opened_nodes: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(body_nodes.len());
            for n in body_nodes.iter() {
                opened_nodes.push(node_occurrence::open_debruijn_node(self, n, &fresh_vars));
            }
            let final_nodes = if body_rename.bindings.is_empty() {
                opened_nodes
            } else {
                let mut out = Vec::with_capacity(opened_nodes.len());
                for n in &opened_nodes {
                    out.push(node_occurrence::substitute_occurrence(
                        self,
                        n,
                        &body_rename,
                    ));
                }
                out
            };

            (final_nodes, answer_links)
        } else {
            // Legacy path: Global vars (ground facts or rules not yet converted).
            // WI-635: the head's Global vars were collected carrier-agnostically
            // at assert (`head_vars`), so here we neither re-walk the head per
            // match (the workitem fact set is large) nor read the term-only
            // `rule_head`. Dropping that read makes this path carrier-neutral: a
            // value (`Node`/`Entity`) head no longer panics reaching here, and its
            // Globals (e.g. an `OperationInfo`'s `type_params` cons-list) freshen
            // like any other — closing the value-fact half of the same alias
            // hazard. Seed the rename set from the cache, then add the occurrence
            // body's own Globals (empty for a fact; legacy bodies use Global vars,
            // parallel to `body_nodes`).
            let mut all_vars = self.rules[id.index()].head_vars.clone();
            let mut seen: std::collections::HashSet<u32> =
                all_vars.iter().map(|v| v.raw()).collect();
            for n in &body_nodes {
                node_occurrence::collect_occurrence_global_vars(n, &mut all_vars, &mut seen);
            }

            let mut rename = subst::Substitution::new();
            for vid in &all_vars {
                // A head var the match bound to a value — on any carrier — takes it; one
                // bound to a variable is freshened below.
                if let Some(bound) = tree_subst.resolve_as_value(*vid) {
                    if term_view::TermView::index_var(bound, self).is_none() {
                        rename.bind_value(self, *vid, bound.clone());
                        continue;
                    }
                }
                // A transient `Value::Var`, not an interned var term (N20EZ) —
                // this path freshens every omitted-field Global of a fact PER
                // MATCH, and each interned twin was new for ever (MEASURED +2 per
                // `Top(a: ?x)` query against `fact Top(a: 1)`).
                let fresh = self.fresh_var(vid.name());
                rename.bind_value(
                    self,
                    *vid,
                    crate::eval::value::Value::Var(Var::Global(fresh)),
                );
            }

            // Occurrence body: legacy bodies already use Global vars, so just
            // apply the same `rename` via `substitute_occurrence`.
            let mut final_nodes = Vec::with_capacity(body_nodes.len());
            for n in &body_nodes {
                final_nodes.push(node_occurrence::substitute_occurrence(self, n, &rename));
            }

            // Answer links ride the same transient carriers as the De Bruijn
            // path (N20EZ): a head Global's rename — the concrete match or its
            // fresh `Value::Var` — substitutes into the matched head subterm off
            // the store. (Formerly two arms: a bare head var bound only a
            // `Value::Term` rename and silently made NO link for any other, and a
            // compound went through the interning `apply_subst`. Every head var
            // has a rename here, so one substitution covers both.)
            let mut renamed = |_: &mut Self, v: &Var| match v {
                Var::Global(g) => rename.resolve_as_value(*g).cloned(),
                _ => None,
            };
            let mut renamed_node = |kb: &mut Self, occ: &Rc<NodeOccurrence>| {
                node_occurrence::substitute_occurrence(kb, occ, &rename)
            };
            let mut answer_links = subst::Substitution::new();
            for (ts_vid, bound) in tree_subst.iter() {
                let ts_vid = *ts_vid;
                if all_vars.contains(&ts_vid) {
                    continue;
                }
                let linked = self.substitute_vars_transient_value(bound, &mut renamed, &mut renamed_node);
                // The occurs check the De Bruijn path has: a nonlinear Global-var
                // head (`fact p(box(v: ?v), ?v)` queried `p(box(v: g(?q)), ?q)`)
                // renames `?v ↦ g(?q)` and would link `?q ↦ g(?q)` — a cyclic σ
                // that overflowed `reify` (found by /code-review). Occurs-FAILURE:
                // the candidate is dropped.
                if self.occurs_in_value(ts_vid, &linked, &answer_links) {
                    answer_links.contradiction = true;
                    break;
                }
                answer_links.bind_value(self, ts_vid, linked);
            }

            (final_nodes, answer_links)
        }
    }

    // ── Helpers ─────────────────────────────────────────────────

    /// Convenience: allocate a nullary functor term (name with no args).
    /// WI-511: routes through [`Self::alloc`], so a constructor symbol
    /// canonicalizes to `Ref(c)` (a sort / non-constructor name stays `Fn`).
    pub fn make_name_term(&mut self, name: &str) -> TermId {
        let sym = self.symbols.intern(name);
        self.alloc(Term::Fn {
            functor: sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        })
    }

    /// Look up a qualified name and create a NAME term for it — a nullary
    /// application, in whichever spelling [`Self::nullary_canon`] stores.
    /// Falls back to intern() if no resolved symbol exists.
    /// Callers should pass qualified names (e.g. "Color.red", not "red").
    ///
    /// WI-20260902-CZJ2N — ROUTES THROUGH [`Self::alloc`], where it deliberately did
    /// not. The old bypass existed to hand callers "the literal nullary `Term::Fn`"
    /// so they could read the functor back off it; under WI-511's narrow canon that
    /// left a THIRD spelling of a constructor name in the store, which WI-1023 then
    /// had to teach the `Map` key path to tolerate. A canon a caller can step around
    /// is a second spelling waiting to happen, so the bypass is gone and readers take
    /// the functor off the head (`ViewHead::functor_sym`) instead of the shape.
    pub fn resolve_qualified_name_term(&mut self, name: &str) -> TermId {
        let sym = self.resolve_qualified_name_sym(name);
        self.alloc(Term::Fn {
            functor: sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        })
    }

    /// The symbol behind [`Self::resolve_qualified_name_term`] — resolved by
    /// qualified name, or interned if this KB has never seen it. Wanted
    /// directly wherever a name is used as a KEY rather than as a term: a
    /// rule's `domain`, a `by_domain` lookup.
    pub fn resolve_qualified_name_sym(&mut self, name: &str) -> Symbol {
        match self.symbols.by_qualified_name.get(name) {
            Some(&found) => found,
            None => self.symbols.intern(name),
        }
    }

    /// Look up a resolved symbol by qualified name or short name.
    ///
    /// Panics if no resolved symbol is found — all functor names must be
    /// pre-defined in register_prelude() or scan_definitions().
    pub fn resolve_symbol(&self, name: &str) -> Symbol {
        if let Some(found) = self.try_resolve_symbol(name) {
            return found;
        }
        panic!(
            "resolve_symbol: '{}' is not a resolved symbol. \
             Define it in register_prelude() or ensure it is scanned.",
            name
        );
    }

    /// Look up an already-interned symbol by its exact name without
    /// allocating a new one. Unlike `try_resolve_symbol`, this matches
    /// the raw intern key (e.g. a bare op short name like `lt`), not a
    /// qualified name. Returns `None` when the name was never interned.
    /// WI-240 — used by the eval's dispatch table lookup to recover the
    /// short-name symbol `build_sort_ops_table` keyed its entries by.
    pub fn lookup_symbol(&self, name: &str) -> Option<Symbol> {
        self.symbols.lookup(name)
    }

    /// The symbol of the positional label `_{index + 1}`, if it was ever interned.
    pub fn positional_label_symbol(&self, index: usize) -> Option<Symbol> {
        self.symbols.positional_label_symbol(index)
    }

    /// Intern the positional labels `_1` … `_{width}`, each one not yet held.
    pub fn intern_positional_labels(&mut self, width: usize) {
        for index in 0..width {
            if self.positional_label_symbol(index).is_none() {
                self.intern(&crate::intern::positional_label(index));
            }
        }
    }

    /// Look up a resolved symbol by qualified name.
    pub fn try_resolve_symbol(&self, name: &str) -> Option<Symbol> {
        self.symbols.by_qualified_name.get(name).copied()
    }

    /// THE position-directed boolean vocabulary (WI-567) — one row per operator
    /// that has BOTH a value spelling and a goal spelling, and the only place the
    /// correspondence is written down.
    ///
    /// `not` / `or` are POSITION-DIRECTED. A VALUE position — an operation body, and
    /// so an `if` condition — means the dispatched `Bool` value op; a GOAL position
    /// means the resolver primitive (`anthill.kernel.not` NAF, `anthill.kernel.or`
    /// disjunction), which is the only one with resolver behaviour at all. The loader
    /// routes source both ways at load time: [`Self::goal_position_boolean`] backs
    /// `route_body_goal_boolean` (rule-body direction, WI-1046) and
    /// [`Self::value_position_boolean`] backs `redirect_op_body_boolean` (op-body
    /// direction, WI-529). Those two were INDEPENDENTLY HAND-SPELLED mirrors of each
    /// other until WI-567 needed a third reader and made them one row set instead —
    /// two copies of one correspondence is how the directions come to disagree.
    ///
    /// THE THIRD READER is Γ, which needs the same table at a LATER moment than
    /// loading, and is why this lives on the KB rather than on the loader: a
    /// proposal-050 flow fact enters Γ from a VALUE position (`if not(isEmpty(xs))`)
    /// and is matched against goals built in GOAL vocabulary (a guard's
    /// `negate_goal`), so unless the two spellings are reconciled the fact is
    /// structurally unequal to the very goal it is *about* and discharges nothing
    /// (`typing::goal_form`).
    ///
    /// `and` IS HERE NOW (WI-20260822-J38JE). It used to be absent for a stated reason
    /// — "it has no goal reading to route to (§6.6 — goal conjunction is the comma)" —
    /// and the loader REFUSED `a & b` in goal position instead of routing it. That was
    /// a missing primitive described as a design: `not` and `or` each had one to be
    /// redirected to and `and` did not. `anthill.kernel.and` (over the `push_and`
    /// primitive) supplies it, the three are symmetric, and the refusal is gone.
    const POSITION_DIRECTED_BOOLEANS: [(&'static str, &'static str, usize); 3] = [
        // (value spelling, goal spelling, goal-position arity)
        ("anthill.prelude.Bool.not", "anthill.kernel.not", 1),
        ("anthill.prelude.Bool.or", "anthill.kernel.or", 2),
        ("anthill.prelude.Bool.and", "anthill.kernel.and", 2),
    ];

    /// VALUE spelling → GOAL spelling, for a reference in goal position. `None` when
    /// `sym` is not a position-directed boolean at that arity, or when the goal
    /// primitive is not loaded (a prelude-less KB) — the caller then keeps `sym`.
    ///
    /// ARITY-CHECKED, where [`Self::value_position_boolean`] is not: this direction
    /// runs where the arity is known (a goal's argument count), and a user operation
    /// that merely shares the name at another arity must not be rerouted.
    pub(crate) fn goal_position_boolean(&self, sym: Symbol, arity: usize) -> Option<Symbol> {
        let q = |name: &str| self.symbols.by_qualified_name.get(name).copied();
        Self::POSITION_DIRECTED_BOOLEANS
            .iter()
            .find(|(value, _, at)| *at == arity && q(value) == Some(sym))
            .and_then(|(_, goal, _)| q(goal))
    }

    /// GOAL spelling → VALUE spelling, for a reference in value position (an
    /// operation / macro body). `None` when `sym` is not a position-directed boolean,
    /// or when the `Bool` op is not loaded — the caller then keeps `sym`.
    ///
    /// NO ARITY CHECK, deliberately and unlike its inverse: this direction runs at
    /// NAME RESOLUTION (`remap_name_str`), which resolves a name string before any
    /// argument list is in hand. Widening it to take an arity would change which
    /// references load, so the asymmetry is preserved rather than tidied away.
    pub(crate) fn value_position_boolean(&self, sym: Symbol) -> Option<Symbol> {
        let q = |name: &str| self.symbols.by_qualified_name.get(name).copied();
        Self::POSITION_DIRECTED_BOOLEANS
            .iter()
            .find(|(_, goal, _)| q(goal) == Some(sym))
            .and_then(|(value, _, _)| q(value))
    }

    /// GOAL spelling → VALUE spelling for an application in a rule body's or a query's
    /// COMPUTED slot (WI-20261127-ZMT3F, §6.6): an argument of an operation's application, a
    /// comparison's operand among them. ARITY-CHECKED, as [`Self::goal_position_boolean`] is
    /// and for its reason: the walks that ask hold the application, and a kernel name at
    /// another arity is not the connective. `None` when `sym` at `arity` is not one.
    pub(crate) fn computed_slot_boolean(&self, sym: Symbol, arity: usize) -> Option<Symbol> {
        let q = |name: &str| self.symbols.by_qualified_name.get(name).copied();
        Self::POSITION_DIRECTED_BOOLEANS
            .iter()
            .find(|(_, goal, at)| *at == arity && q(goal) == Some(sym))
            .and_then(|(value, _, _)| q(value))
    }

    /// Are the arguments of `functor`'s application at `pos_arity` COMPUTED (§6.6,
    /// WI-20261127-ZMT3F)? `at_goal` is whether the application is a goal, and `in_computed`
    /// whether it stands in a computed slot.
    ///
    /// At a GOAL only a COMPARISON's are ([`Self::is_comparison_functor`]): any other
    /// operation there may be a relation its clauses define — a body-less operation written
    /// by its facts, `Set.contains`'s way — which is known only once every clause is loaded,
    /// and a relation's argument is data whose spelling is its identity. MEASURED with every
    /// operation's goal arguments computed: `operation known(g: Term) -> Bool` beside `fact
    /// known(not(true))` answered NOTHING to `:- known(not(true))`, where it answers true.
    /// Below a goal an operation's application is the call, so in a computed slot its
    /// arguments are computed too, unless a slot is a goal the application proves (a
    /// connective's). Outside one — inside a predicate's argument — it is data, as written.
    pub(crate) fn computes_its_arguments(
        &self,
        functor: Symbol,
        pos_arity: usize,
        at_goal: bool,
        in_computed: bool,
    ) -> bool {
        if at_goal {
            return self.is_comparison_functor(functor);
        }
        in_computed
            && self.has_kind(functor, SymbolKind::Operation)
            && !self.has_kind(functor, SymbolKind::Entity)
            && self.goal_slot_readings(functor, pos_arity).is_empty()
    }

    /// Is `functor` one of the comparisons the infix operators lower to — `=`, `!=`, `<=>`,
    /// `===`, `!==`, `<`, `<=`, `>`, `>=` — whose operands a rule body evaluates (proposal 068
    /// §1.1)? By their addresses, so a user's own `eq` is not one.
    pub(crate) fn is_comparison_functor(&self, functor: Symbol) -> bool {
        use crate::parse::pratt::{
            EQ_FUNCTOR, GTE_FUNCTOR, GT_FUNCTOR, LTE_FUNCTOR, LT_FUNCTOR, NEQ_FUNCTOR,
            STRUCT_EQ_FUNCTOR, STRUCT_NEQ_FUNCTOR, UNIFY_FUNCTOR,
        };
        [
            EQ_FUNCTOR,
            NEQ_FUNCTOR,
            UNIFY_FUNCTOR,
            STRUCT_EQ_FUNCTOR,
            STRUCT_NEQ_FUNCTOR,
            LT_FUNCTOR,
            LTE_FUNCTOR,
            GT_FUNCTOR,
            GTE_FUNCTOR,
        ]
        .iter()
        .any(|address| self.try_resolve_symbol(address.trim_start_matches("..")) == Some(functor))
    }

    /// THE NAME LADDER AT `<global>` — what a HOST-supplied name (an extent owner's
    /// functor, a [`FactRef`](crate::kb::extent::FactRef)'s owner) denotes. The same
    /// question every other position asks, so the same function
    /// (`load::resolve_name_in_kb`) with `<global>` as the scope; spelling it
    /// separately is how a mount comes to take a functor its author never named (WI-908).
    ///
    /// A SHORT name therefore resolves only if it is IN SCOPE at `<global>` — which, for
    /// a host name, means an INVOCATION import (`-i <ns>.*`) put it there. There is no
    /// rung below scope any more: WI-909 emptied `load::PRELUDE_QUALIFIED`, so the
    /// implicit tier this doc used to name (`SortInfo`, `cons`, …) answers nothing. The
    /// absolute rung is dotted-only, per WI-476, so a host that means a particular symbol
    /// spells it in full.
    ///
    /// Driven by `wi908_global_name_ladder_test::
    /// a_short_name_with_no_scope_presence_no_longer_mounts`, which is this row inverted:
    /// a bare `cons` no longer mounts and the qualified name still does.
    pub fn resolve_name_in_global(&self, name: &str) -> ResolveResult {
        let global = self.global_scope();
        crate::kb::load::resolve_name_in_kb(self, name, global)
    }

    /// The ladder's DIAGNOSTIC half at `<global>` (WI-911): for a name
    /// [`Self::resolve_name_in_global`] found `NotFound`, the scope an `internal` symbol it
    /// WOULD denote is declared in — so a KB-external name that exists and is hidden is
    /// refused as hidden, not as absent. Read by every host-name position with an error
    /// channel: an extent mount and a persisted `meta.entity` (WI-912).
    pub fn hidden_internal_in_global(&self, name: &str) -> Option<String> {
        let hidden = crate::kb::load::hidden_dotted_internal(self, name, self.global_scope())?;
        Some(crate::kb::load::internal_declared_in(self, hidden))
    }

    /// Check if a qualified name has a defined symbol in the symbol table.
    pub fn has_qualified_name(&self, name: &str) -> bool {
        self.symbols.by_qualified_name.contains_key(name)
    }

    /// Resolve a qualified name and return its short name (if defined).
    pub fn qualified_short_name(&self, name: &str) -> Option<&str> {
        self.symbols
            .by_qualified_name
            .get(name)
            .map(|&sym| self.symbols.local_name(sym))
    }

    /// WI-930: the term a DECLARATION RECORD names `sym` by — its `Ref`, the form a reflect
    /// `Symbol` is stored in — for every record and every slot of one that names a
    /// declaration. Not [`Self::make_name_term_from_sym`]: that application is the bare name
    /// for every symbol but the three reflect collection forms, whose `TupleLiteral()` is the
    /// empty literal `()`, which a `Symbol` slot refuses.
    pub(crate) fn declaration_name_term(&mut self, sym: Symbol) -> TermId {
        self.alloc(Term::Ref(sym))
    }

    /// Allocate a nullary functor term from an already-interned symbol.
    /// WI-511: routes through [`Self::alloc`], so a constructor symbol
    /// canonicalizes to `Ref(c)` (a sort / non-constructor name stays `Fn`).
    pub fn make_name_term_from_sym(&mut self, sym: Symbol) -> TermId {
        self.alloc(Term::Fn {
            functor: sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        })
    }

    /// Allocate an entity `Term::Fn`, canonicalizing its named args to the
    /// functor's declared field order via [`Self::canonicalize_record_named_args`]. This
    /// is the single funnel for Rust-side entity-term construction (WI-299):
    /// the discrimination matcher (`discrim.rs`) descends named keys
    /// *positionally* and the loader canonicalizes loaded patterns/facts to
    /// declared field order (`load.rs` via `entity_field_names`), so a built
    /// term MUST use that same order or it silently matches zero solutions.
    /// Builders route through here instead of sorting named args ad-hoc by
    /// `Symbol::index()` (interning order), which only *coincidentally* equals
    /// declared order and would break under any change to interning order, with
    /// no error. `pos_args` pass through unchanged (positional order is already
    /// significant). When the functor has no registered field list,
    /// `canonicalize_record_named_args` falls back to interning order — preserving the
    /// prior behavior for anonymous shapes. Over children on any carrier, the
    /// constructor is [`Self::fn_value`], which orders a record's named args the same
    /// way and takes a schema-less functor's as given.
    pub fn make_entity_term(
        &mut self,
        functor: Symbol,
        pos_args: SmallVec<[TermId; 4]>,
        mut named_args: SmallVec<[(Symbol, TermId); 2]>,
    ) -> TermId {
        self.canonicalize_record_named_args(functor, &mut named_args);
        self.alloc(Term::Fn {
            functor,
            pos_args,
            named_args,
        })
    }

    // ── List construction ────────────────────────────────────────

    /// Build a cons-list term from a slice of TermIds — `cons(head:, tail:)` over a
    /// nullary `nil`, the shape every `List[T]` in the term carrier takes.
    ///
    /// THE SINGLE OWNER of the STRICT policy — resolve the prelude `List`
    /// constructors, panicking if they are absent. Three more copies of this loop
    /// existed (`load::build_list`, `load::build_cons_list`,
    /// `node_occurrence::build_list_termid` — the last one's own doc calling itself a
    /// "mirror of `load.rs::build_list`"), and a shape with four constructors is one
    /// edit away from four shapes. Only the symbol POLICY genuinely varied, so that is
    /// all that is left: this function picks its symbols and hands the spine to
    /// [`Self::build_list_with`]. (`term_ser::build_cons_list`, which fell back to a bare
    /// `intern` for a schema-less deserialize, went with that path in WI-20261122-WC18Y:
    /// the codec reads a list only at a declared `List`, and builds it here.)
    ///
    /// The three merged copies allocated `Fn{cons, [(head, x), (tail, acc)]}` RAW,
    /// while the spine goes through [`Self::make_entity_term`] and so canonicalizes
    /// the pair first. That step is a no-op — `cons`'s declared field order IS
    /// `head, tail` — but it is the no-op that cannot rot: a schema-less `cons` falls
    /// back to INTERNING order, and the raw form would then disagree with every rule
    /// pattern the loader built through the canonicalizing path. The `debug_assert`
    /// below is what makes "no-op" a measurement rather than a claim: it stayed silent
    /// across the whole suite, and was verified to FIRE when inverted, so the merge is
    /// byte-preserving and any future reorder is loud.
    ///
    /// A nullary `nil` allocs as the bare `Ref(nil)` via [`Self::alloc`]'s WI-511
    /// canon, which is what lets a built list match a pattern spelled with a bare
    /// `nil` (WI-436) — the reason the occurrence-side `build_occurrence_cons_list`
    /// deliberately does NOT share this code: it follows the bare-pattern convention
    /// on purpose.
    pub fn build_list(&mut self, items: &[TermId]) -> TermId {
        let nil_sym = self.resolve_symbol("anthill.prelude.List.nil");
        let cons_sym = self.resolve_symbol("anthill.prelude.List.cons");
        debug_assert!(
            {
                let (h, t) = (self.intern("head"), self.intern("tail"));
                let mut probe = [(h, ()), (t, ())];
                self.canonicalize_record_named_args(cons_sym, &mut probe);
                probe.iter().map(|(s, _)| *s).eq([h, t])
            },
            "cons(head, tail) must already be canonical — the raw-alloc list builders \
             merged into this function relied on it, so a reorder here means the merge \
             changed stored bytes",
        );
        self.build_list_with(nil_sym, cons_sym, items)
    }

    /// The cons/nil spine, over CALLER-SUPPLIED constructors — the one loop behind
    /// both list-building policies (see [`Self::build_list`] for which they are and
    /// why only the symbol lookup differs).
    ///
    /// Named args go through [`Self::make_entity_term`], so a `cons` with a registered
    /// schema stores its pair in DECLARED order and a schema-less one in interning
    /// order — the same rule every other record builder follows, rather than a
    /// hand-rolled order that only happens to agree.
    pub(crate) fn build_list_with(
        &mut self,
        nil_sym: Symbol,
        cons_sym: Symbol,
        items: &[TermId],
    ) -> TermId {
        let head_sym = self.intern("head");
        let tail_sym = self.intern("tail");
        let mut list = self.alloc(Term::Fn {
            functor: nil_sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        for &item in items.iter().rev() {
            let mut args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
            args.push((head_sym, item));
            args.push((tail_sym, list));
            list = self.make_entity_term(cons_sym, SmallVec::new(), args);
        }
        list
    }

    /// WI-537 / WI-067 / WI-552: the canonical binder-reference reflect-term twin
    /// `var_ref(name: Ref(sym))` (head `Functor{anthill.reflect.Expr.var_ref}`).
    /// The SINGLE home of this shape — `occurrence_to_term`'s `VarRef` arm and the
    /// load-time `wrap_places_as_var_ref` (clause / guarded-effect parameter
    /// occurrences, WI-552) both call here, so the canonical form (which migrated
    /// Ident→Opaque→var_ref across WI-537) has exactly one constructor
    /// (`binder_ref_value` mints the matching `Value::Node` twin). WI-552 retired
    /// the discharge-side normalize pass: a binder is now emitted as `var_ref` at
    /// the producer, not re-typed from a bare `Ref` at the consumer.
    pub fn make_var_ref_term(&mut self, name: Symbol) -> TermId {
        let var_ref = self.resolve_symbol("anthill.reflect.Expr.var_ref");
        let name_ref = self.alloc(Term::Ref(name));
        let k_name = self.intern("name");
        self.alloc(Term::Fn {
            functor: var_ref,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(k_name, name_ref)]),
        })
    }

    // ── Type term constructors (anthill.prelude.Type entities) ───

    /// A reference to a named sort: the bare term `Ref(S)`.
    pub fn make_sort_ref(&mut self, sort_sym: Symbol) -> TermId {
        // WI-361 producer flip: a bare sort is the term `Ref(S)` itself — no
        // `sort_ref(name: Ref(S))` wrapper. The sort symbol IS the functor for
        // discrimination (`rules_by_functor`, discrim top-edge). The deep wrapper has
        // no reader either: `type_head` reads it as `Parameterized { base: sort_ref }`,
        // not as a bare sort — this comment claimed otherwise until WI-20260923-N3W68.
        //
        // A TYPE, so a constructor is named by its type face (WI-20260902-JB6RS):
        // `make_sort_ref(red)` is the variant type `red†`, never the instance `red`.
        let ty = self.type_context_face(sort_sym);
        self.alloc(Term::Ref(ty))
    }

    /// WI-20260829-K0E8T — [`Self::make_sort_ref`]'s READ-ONLY half: the `TermId` of an
    /// ALREADY-INTERNED bare sort ref, or `None`. Delegates to `TermStore::find`, which
    /// is the WI-849 answer to a caller that only wants to NAME a term rather than take
    /// ownership of it: `alloc` bumps the refcount even on a hash-cons HIT, so a caller
    /// that never decrements would inflate the count monotonically and keep the slot from
    /// ever being released.
    ///
    /// It lives HERE, beside its writing twin, because the WI-361 canon — "a bare sort is
    /// the term `Ref(S)` itself, no `sort_ref(name: …)` wrapper" — is a fact about the
    /// shape, and a reader spelling `Term::Ref` for itself would be a second place to
    /// change when that canon moves. One caller today: [`crate::kb::typing`]'s
    /// `WitnessActual::value`, which says at its site why not increffing is sound there.
    pub fn find_sort_ref(&self, sort_sym: Symbol) -> Option<TermId> {
        self.terms.find(&Term::Ref(self.type_context_face(sort_sym)))
    }

    // ── WI-342: Value-carried (occurrence) type builders ───────────────
    //
    // Peers of the `make_*` `TermId` builders above, producing the
    // `Value`-carried form (`Rc<NodeOccurrence>` with `NodeKind::Type` /
    // `NodeKind::EffectExpr`) required once a subtree carries a real `denoted`
    // occurrence (the carrier rule, design doc §2). These do NOT allocate in
    // the `TermStore` — they wrap occurrences — and are NOT yet called from the
    // live loader (dual-path; the `TermId` builders stay the live path until
    // P3 routes `unify_types` onto `TermView`). Ground children ride in
    // `TypeChild::Interned(TermId)`; only the `denoted` spine is occurrence-linked.

    /// `denoted(value: NodeOccurrence)` carried as a Type occurrence
    /// (`TypeNode::Denoted`). `value` is the carried source content — for
    /// `Modify[c]` an `Expr::Ref(c)` occurrence (see [`Self::make_denoted_occ_ref`]).
    /// The SOLE `denoted` builder: every production value-in-type rides as this
    /// `Value::Node` occurrence (WI-366 retired the ground `TermId` `denoted`).
    pub fn make_denoted_occ(
        &self,
        value: Rc<NodeOccurrence>,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_type(node_occurrence::TypeNode::Denoted { value }, span, owner)
    }

    /// Convenience: `denoted(value: Ref(sym))` carried as an occurrence — the
    /// occurrence-form peer of `make_denoted(alloc(Term::Ref(sym)))`, which is
    /// exactly how the loader lowers a value-in-type today (load.rs:5244).
    pub fn make_denoted_occ_ref(
        &self,
        sym: Symbol,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        let value = NodeOccurrence::new_expr(node_occurrence::Expr::Ref(sym), span, owner);
        self.make_denoted_occ(value, span, owner)
    }

    /// `parameterized(base, bindings)` carried as a Type occurrence.
    /// Occurrence peer of [`Self::make_parameterized_type`].
    pub fn make_parameterized_occ(
        &self,
        base: node_occurrence::TypeChild,
        bindings: Vec<(Symbol, node_occurrence::TypeChild)>,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_type(
            node_occurrence::TypeNode::Parameterized { base, bindings },
            span,
            owner,
        )
    }

    /// `named_tuple(fields)` carried as a Type occurrence (WI-342). Occurrence
    /// peer of [`Self::make_named_tuple_type`]; minted when a tuple field's type
    /// is `denoted`-bearing. WI-361: the `(name, type)` children are assembled into
    /// the `Value`-carried `List[NamedTupleElement]` the carrier stores (mirroring the term
    /// form), so the field-type poison rides as `Value::Node` while ground field
    /// types stay `Value::Term`.
    /// WI-20260904-02ERR: build a `TypeChild` for a TYPE VARIABLE, and OWN THE POLICY of
    /// which `Var` kinds are worth interning.
    ///
    /// The carrier rule (WI-20260904-DTY3B): a subtree is interned when it is WORTH
    /// SHARING, not when it is merely CAPABLE of being shared.
    ///
    ///   * `Global` / `Rigid` are minted FRESH PER SITE. They hash-cons with nothing, and
    ///     nothing releases the slot, so interning one is a pure leak — unbounded across
    ///     repeated loads. They ride [`node_occurrence::TypeNode::Var`].
    ///   * `DeBruijn` is the canonical variable of every STORED rule: index 0 is the same
    ///     term in every binder in the KB. That is the heavily-shared, persistent
    ///     structure interning exists for, so it STAYS [`node_occurrence::TypeChild::Interned`].
    ///
    /// This is the ONE place that decision is made; callers pass a `Var` and get back
    /// whichever carrier it earns.
    pub fn type_var_child(
        &mut self,
        v: crate::kb::term::Var,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> node_occurrence::TypeChild {
        use crate::kb::term::Var;
        match v {
            Var::DeBruijn(_) => {
                let t = self.alloc_or_find_var_term(v);
                node_occurrence::TypeChild::Interned(t)
            }
            Var::Global(_) | Var::Rigid(_) => {
                node_occurrence::TypeChild::Node(self.make_type_var_occ(v, span, owner))
            }
        }
    }

    /// WI-20260904-02ERR: the `type_var` occurrence itself. Prefer
    /// [`Self::type_var_child`], which also decides whether this `Var` earns the
    /// occurrence carrier at all.
    pub fn make_type_var_occ(
        &mut self,
        v: crate::kb::term::Var,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_type(node_occurrence::TypeNode::Var(v), span, owner)
    }

    /// Intern a `Term::Var`, reusing the existing id when there is one. The DeBruijn
    /// half of [`Self::type_var_child`]; also the honest name for what
    /// `typing::type_param_var_term` was doing for EVERY var kind before
    /// WI-20260904-02ERR.
    pub fn alloc_or_find_var_term(&mut self, v: crate::kb::term::Var) -> TermId {
        let term = Term::Var(v);
        match self.find_term(&term) {
            Some(t) => t,
            None => self.alloc(term),
        }
    }

    pub fn make_named_tuple_occ(
        &mut self,
        fields: Vec<(Symbol, node_occurrence::TypeChild)>,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        let fields_value = self.build_named_tuple_fields_value(fields);
        NodeOccurrence::new_type(
            node_occurrence::TypeNode::NamedTuple {
                fields: fields_value,
            },
            span,
            owner,
        )
    }

    /// WI-361: assemble a `named_tuple`'s `(name, type)` children into the
    /// `Value`-carried `List[NamedTupleElement]` the [`node_occurrence::TypeNode::NamedTuple`]
    /// carrier stores — the same shape [`Self::make_named_tuple_type`] builds as a
    /// hash-consed term, but in the `Value` world so a poisoned (`Value::Node`) field
    /// type rides as-is and a ground one stays `Value::Term` (no lift). `cons` cells
    /// and `NamedTupleElement` records are `Value::Entity`s ordered by
    /// [`Self::canonicalize_record_named_args`], matching the term form's discrim/eq key so the
    /// two carriers compare cross-carrier.
    fn build_named_tuple_fields_value(
        &mut self,
        fields: Vec<(Symbol, node_occurrence::TypeChild)>,
    ) -> crate::eval::value::Value {
        use crate::eval::value::Value;
        let element_sym = self.resolve_symbol("anthill.prelude.NamedTupleElement");
        let name_key = self.intern("name");
        let type_key = self.intern("type");

        let mut elems: Vec<Value> = Vec::with_capacity(fields.len());
        for (field_name, child) in fields {
            let type_value = node_occurrence::type_child_as_value(&child);
            let name_ref = Value::term(self.alloc(Term::Ref(field_name)));
            let mut named = vec![(name_key, name_ref), (type_key, type_value)];
            self.canonicalize_record_named_args(element_sym, &mut named);
            elems.push(Value::Entity {
                functor: element_sym,
                pos: Rc::from(Vec::new()),
                named: Rc::from(named),
            });
        }
        // The `cons`/`nil` spine reuses the shared `Value`-list builder (its
        // `[head, tail]` order is canonical, matching `canonicalize_record_named_args`).
        crate::kb::load::build_value_list(self, elems)
    }

    /// `arrow(param, result, effects)` carried as a Type occurrence.
    /// Occurrence peer of [`Self::make_arrow_type`]. `param` is the arrow's `A`
    /// ([`node_occurrence::TypeNode::Arrow`]); no parameter count stands beside it.
    ///
    /// `binders` is the arrow's own places ([`node_occurrence::TypeNode::Arrow`]): built
    /// by [`Self::make_arrow_binders`] where the arrow is formed, handed on as found
    /// where one is rebuilt, `None` where the type names no parameter of its own.
    pub fn make_arrow_occ(
        &mut self,
        param: node_occurrence::TypeChild,
        result: node_occurrence::TypeChild,
        effects: node_occurrence::TypeChild,
        binders: Option<crate::eval::value::Value>,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_type(
            node_occurrence::TypeNode::Arrow {
                param,
                result,
                effects,
                binders,
            },
            span,
            owner,
        )
    }

    /// An arrow's own places by position, as [`node_occurrence::TypeNode::Arrow`] carries
    /// them: each a `denoted` occurrence of the binder — what a row label over it holds —
    /// or, at a position that binds no single name, the positional label `_i`, which no
    /// label names.
    pub fn make_arrow_binders(
        &mut self,
        slots: &[Option<Symbol>],
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> crate::eval::value::Value {
        use crate::eval::value::Value;
        let elems: Vec<Value> = slots
            .iter()
            .enumerate()
            .map(|(i, slot)| match slot {
                Some(binder) => Value::Node(self.make_denoted_occ_ref(*binder, span, owner)),
                None => {
                    let label = self.intern(&crate::intern::positional_label(i));
                    Value::term(self.alloc(Term::Ref(label)))
                }
            })
            .collect();
        crate::kb::load::build_value_list(self, elems)
    }

    /// WI-1083 — `poly_type(binders, body)` carried as a Type occurrence: a
    /// UNIVERSALLY quantified type, ∀ by construction (nothing stores the
    /// quantifier — see the `PolyType` entity doc in
    /// `stdlib/anthill/prelude/sort.anthill`).
    ///
    /// NO `make_poly_type_type` TERM PEER, unlike every builder around it, and that
    /// is deliberate rather than missing: the body is an arrow and
    /// `make_arrow_value` mints one unconditionally as an occurrence (WI-470), so a
    /// hash-consed spelling of this node could never be the primary form and a
    /// second builder would only be a shape for the two to disagree over. The one
    /// place the term shape exists is `type_node_to_term`'s lowering, which builds
    /// it through the shared entity funnel.
    ///
    /// `binders` is a `Value`-carried `List[Term]` of the bound VARIABLES, mirroring
    /// [`Self::make_named_tuple_occ`]'s `fields` — the caller builds it with
    /// [`crate::kb::load::build_value_list`].
    /// `&mut` FOR THE CHILD-KEY INTERN, which is load-bearing rather than incidental:
    /// the reader side resolves `binders` / `body` through `lookup_symbol`, which
    /// answers `None` for a string this KB has never interned — and `extract_type`
    /// would then report a perfectly well-formed ∀ as `Error`, silently. Interning at
    /// the MINT makes that unrepresentable instead of leaving it to whether the stdlib
    /// declaration happens to have been loaded (the failure mode `extract_callable_type`
    /// works around for `param`/`result`/`effects` from the reader side).
    pub fn make_poly_type_occ(
        &mut self,
        binders: crate::eval::value::Value,
        context: crate::eval::value::Value,
        body: node_occurrence::TypeChild,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        self.intern("binders");
        self.intern("context");
        self.intern("body");
        NodeOccurrence::new_type(
            node_occurrence::TypeNode::PolyType {
                binders,
                context,
                body,
            },
            span,
            owner,
        )
    }

    /// `effects_rows(effects_expr: EffectExpression)` carried as a Type
    /// occurrence. Occurrence peer of [`Self::make_effects_rows_type`].
    pub fn make_effects_rows_occ(
        &self,
        effects_expr: node_occurrence::TypeChild,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_type(
            node_occurrence::TypeNode::EffectsRows { effects_expr },
            span,
            owner,
        )
    }

    /// EffectExpression `present(label)` carried as an occurrence.
    pub fn make_present_occ(
        &self,
        label: node_occurrence::TypeChild,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_effect_expr(
            node_occurrence::EffectExprNode::Present { label },
            span,
            owner,
        )
    }

    /// EffectExpression `guarded(label, guard)` carried as an occurrence — minted
    /// when the guarded effect's `label` is `denoted`-bearing (a `Value::Node`).
    /// `guard` is the `Value`-carried `List[reflect.Term]` the
    /// [`node_occurrence::EffectExprNode::Guarded`] carrier stores (build it with
    /// [`crate::kb::load::build_value_list`] over the goal `Value`s — a ground goal
    /// rides as `Value::Term`, a poisoned one as `Value::Node`).
    pub fn make_guarded_occ(
        &self,
        label: node_occurrence::TypeChild,
        guard: crate::eval::value::Value,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_effect_expr(
            node_occurrence::EffectExprNode::Guarded { label, guard },
            span,
            owner,
        )
    }

    /// EffectExpression `absent(label)` carried as an occurrence.
    pub fn make_absent_occ(
        &self,
        label: node_occurrence::TypeChild,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_effect_expr(
            node_occurrence::EffectExprNode::Absent { label },
            span,
            owner,
        )
    }

    /// EffectExpression `merge(left, right)` carried as an occurrence.
    pub fn make_merge_occ(
        &self,
        left: node_occurrence::TypeChild,
        right: node_occurrence::TypeChild,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_effect_expr(
            node_occurrence::EffectExprNode::Merge { left, right },
            span,
            owner,
        )
    }

    /// EffectExpression `open(tail)` carried as an occurrence.
    pub fn make_open_occ(
        &self,
        tail: node_occurrence::TypeChild,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_effect_expr(node_occurrence::EffectExprNode::Open { tail }, span, owner)
    }

    /// EffectExpression `empty_row` carried as an occurrence.
    pub fn make_empty_row_occ(
        &self,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_effect_expr(node_occurrence::EffectExprNode::EmptyRow, span, owner)
    }

    /// Convenience: sort_ref from a name string (resolves or interns the name).
    ///
    /// WI-913: the resolution is [`Self::resolve_name_in_global`], not the absolute
    /// `by_qualified_name` lookup it used. A bare `Modify` / `Error` denoted NOTHING
    /// absolutely and fell straight to `intern`, minting a bare global symbol beside
    /// the `anthill.prelude.Modify` the KB already had — WI-894's collapse, arrived at
    /// from the other side. Driven by `wi913_host_name_ladder_test::
    /// make_sort_ref_by_name_prefers_the_ladder_over_a_bare_intern`.
    ///
    /// The `intern` fallback STAYS, narrowed rather than deleted: the signature has no
    /// failure channel (`-> TermId`), and callers use it to name a sort the KB may not
    /// carry yet. It now runs only for a name the ladder could not resolve, so it can
    /// no longer twin a name the KB CAN denote. An `Ambiguous` name interns too —
    /// deliberately, since picking a candidate here would be the silent wrong-symbol
    /// choice §8.6 forbids, and this position cannot report.
    ///
    /// COST, measured because the typer names a literal's sort through here and that
    /// LOOKS like a per-literal hot path: the ladder is 4–8x the old hash lookup per
    /// call (41 → 190 ns for `Int64`, 53 → 461 ns for a dotted name; paired,
    /// in-process, min of 7). It runs 83 TIMES in a full stdlib + `anthill-stl` load,
    /// so the whole change is ~11 µs. Cold, not hot — counted, not assumed.
    pub fn make_sort_ref_by_name(&mut self, name: &str) -> TermId {
        match self.try_make_sort_ref_by_name(name) {
            Some(tid) => tid,
            None => {
                let sym = self.intern(name);
                self.make_sort_ref(sym)
            }
        }
    }

    /// [`Self::make_sort_ref_by_name`] WITHOUT the intern fallback — `None` when the
    /// name denotes nothing at `<global>`.
    ///
    /// For a caller that must not receive a phantom: the infallible form mints an
    /// Unresolved sort out of an unknown name, which a typer arm then reads as a real
    /// type. Such a caller used to write a PRE-CHECK — resolve the name itself, error,
    /// then call the infallible form — and that is two lookups asking one question,
    /// which is only safe while they ask it the same way. WI-913 made them differ (the
    /// call took the name ladder while the guard stayed on `try_resolve_symbol`), so a
    /// name the guard admitted could still reach `intern`. Handing the caller the
    /// resolution's own verdict removes the second question rather than re-aligning it
    /// (CLAUDE.md: make illegal state unrepresentable over check logic).
    pub fn try_make_sort_ref_by_name(&mut self, name: &str) -> Option<TermId> {
        match self.resolve_name_in_global(name) {
            crate::intern::ResolveResult::Found(s) => Some(self.make_sort_ref(s)),
            crate::intern::ResolveResult::Ambiguous(..)
            | crate::intern::ResolveResult::NotFound => None,
        }
    }

    /// `parameterized(base: <type>, bindings: List[TypeBinding])`.
    pub fn make_parameterized_type(
        &mut self,
        base: TermId,
        bindings: &[(Symbol, TermId)],
    ) -> TermId {
        // WI-361 producer flip: term-backed — the base sort IS the functor and the
        // bindings ARE the named args (`List[T = Int]` = `Fn{List, named:[(T, …)]}`),
        // with no `parameterized(base, bindings: List[TypeBinding])` wrapper. The base
        // sort is the discriminating functor (native `rules_by_functor`/discrim
        // selectivity, produced directly). `base` is a sort reference `Ref(S)` (post
        // make_sort_ref flip), read via the reader.
        //
        // WI-20260924-F3FYJ — OR THE DECLARED BOTTOM SORT. `type_head` classifies
        // `anthill.prelude.Nothing` as the bottom rather than a sort reference, so
        // `extract_sort_ref_sym` refused it and this `expect` fired — yet the loader applies
        // it when the source does (`Nothing[X = Int64]`), reports the arguments
        // (`check_sort_type_args`, since it IS a sort) and keeps building, as it does after
        // every refusal. MEASURED: `provides Store[State = Nothing[X = 3]]`, the ground
        // `Nothing[X = Int64]` in a binding, a signature and an alias target each crashed
        // the loader instead of reporting. NOTHING WIDER: a read that admitted any bare head
        // built `TypeExtractor.TypeVar[name = Int64]` — the structural form of a type
        // variable — and a signature parameter typed as that FORGED variable loaded clean
        // (MEASURED). The loader no longer hands one over (WI-20260929-AAQT5): a
        // constructor's arguments bind its sort's parameters, `TypeExtractor` declares
        // none, and an argument that binds nothing is refused where it is written and not
        // built. So this `expect` is a builder contract again, not a path a written
        // program reaches.
        let view = crate::kb::term_view::TermIdView(base);
        let base_sym = crate::kb::typing::extract_sort_ref_sym(self, &view)
            .or_else(|| crate::kb::typing::bottom_sort_sym(self, &view))
            .expect("make_parameterized_type: base must be a sort reference");
        if bindings.is_empty() {
            // A parameterized type with no bindings IS the bare sort (`List[]` ≡
            // `List`) — emit `Ref(S)`, never a degenerate no-arg `Fn{S}` (which
            // `type_head` classifies as `Error`, losing the base sort). Mirrors the
            // inference's own empty-bindings guard; also covers an over-applied
            // non-parametric sort whose stray bindings were dropped at load.
            return self.alloc(Term::Ref(base_sym));
        }
        let named_args: SmallVec<[(Symbol, TermId); 2]> = bindings.iter().copied().collect();
        self.make_entity_term(base_sym, SmallVec::new(), named_args)
    }

    /// `arrow(param: <type>, result: <type>, effects: <effects_rows Type>)`.
    ///
    /// WI-307 v1a row-substrate: `effects` is the singular
    /// `effects_rows(EffectExpression)` Type — not `List[Type]`. The caller
    /// still passes a flat `&[TermId]` of effect labels for ergonomics; we
    /// canonicalize internally (sort by `typing::effect_atom_order_key`, dedup, fold into
    /// a right-associated `merge`-chain ending in `empty_row` for closed
    /// rows or `open(tail)` when a `Var::Global` is present). Mixing concrete
    /// labels and a row-tail `Var::Global` in one list is the documented row
    /// shape: `effects { Modify[c], E }` lowers to
    /// `[Modify[c]-term, Var(E)-term]`
    /// → `merge(present(Modify[c]), open(?E))`.
    ///
    /// At most one `Var::Global` is expected (the row tail). Additional
    /// Var::Global past the first are folded as if they were extra labels —
    /// the canonical form still parses, but row unification will treat them
    /// as duplicate tails (semantically nonsensical, but representable).
    /// Var::DeBruijn and Var::Rigid fall through to the labels arm (per
    /// code-review #6) — their unification semantics aren't row-tail.
    ///
    /// **Bootstrap dependency** (code-review #13) — beyond the
    /// `anthill.prelude.TypeExtractor.Arrow` symbol made_arrow_type
    /// needs, this function now also requires
    /// `anthill.prelude.TypeExtractor.EffectsRows` and the five
    /// `anthill.prelude.EffectExpression.{empty_row, present, absent, open,
    /// merge}` entity symbols. All six are pre-registered by
    /// `kb::load::register_stdlib_scopes` (the same path that registers
    /// `TypeExtractor.Arrow`); a KB constructed without `register_prelude` panics
    /// at the first builder call with a clear `resolve_symbol` message
    /// rather than silently producing malformed terms.
    pub fn make_arrow_type(&mut self, param: TermId, result: TermId, effects: &[TermId]) -> TermId {
        let effects_rows_term = self.build_canonical_effects_rows(effects);
        self.make_arrow_from_effects_rows(param, result, effects_rows_term)
    }

    /// Build `arrow(param, result, effects)` from an ALREADY-canonical
    /// `effects_rows(EffectExpression)` Type — the `effects` child is a row, not a
    /// raw label list, so it must NOT be re-canonicalized.
    /// [`Self::make_arrow_type`] canonicalizes a raw label list, then calls this.
    pub(crate) fn make_arrow_from_effects_rows(
        &mut self,
        param: TermId,
        result: TermId,
        effects_rows: TermId,
    ) -> TermId {
        self.make_arrow_from_effects_rows_binders(param, result, effects_rows, None)
    }

    /// [`Self::make_arrow_from_effects_rows`] with the arrow's own `binders`
    /// ([`node_occurrence::TypeNode::Arrow`]) — the occurrence→term lowering
    /// (`type_node_to_term`) has the exact list the occurrence carried and transplants it.
    pub(crate) fn make_arrow_from_effects_rows_binders(
        &mut self,
        param: TermId,
        result: TermId,
        effects_rows: TermId,
        binders: Option<TermId>,
    ) -> TermId {
        let arrow_sym = self.resolve_symbol("anthill.prelude.TypeExtractor.Arrow");
        let param_key = self.intern("param");
        let result_key = self.intern("result");
        let effects_key = self.intern("effects");

        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((effects_key, effects_rows));
        named_args.push((param_key, param));
        named_args.push((result_key, result));
        if let Some(binders) = binders {
            named_args.push((self.intern("binders"), binders));
        }
        self.make_entity_term(arrow_sym, SmallVec::new(), named_args)
    }

    // ── EffectExpression builders (WI-307 v1a) ──────────────────────────

    /// EffectExpression `empty_row` — the closed empty row `{}` (pure).
    pub fn make_effect_expression_empty_row(&mut self) -> TermId {
        let sym = self.resolve_symbol("anthill.prelude.EffectExpression.empty_row");
        self.alloc(Term::Fn {
            functor: sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        })
    }

    /// WI-337: bootstrap-safe variant of the
    /// `make_effects_rows_type(make_effect_expression_empty_row())` pair.
    /// Returns `None` when the EffectExpression / `effects_rows` symbols
    /// are not yet registered (i.e. before [`load::register_prelude`] has
    /// run). The panicking variants are convenient for the typer hot
    /// path — `make_arrow_type` and friends require the symbols already
    /// — but `arrow_compatible` / `unify_arrow` can be reached at
    /// bootstrap time on a malformed legacy arrow term that has only one
    /// of `param`/`result`/`effects` populated, in which case the typer
    /// should degrade gracefully rather than crash. The caller decides
    /// the soundness-preserving fallback (typically "reject the missing
    /// side" so the check returns false without claiming compatibility).
    pub fn try_make_empty_effects_rows(&mut self) -> Option<TermId> {
        let empty_sym = self.try_resolve_symbol("anthill.prelude.EffectExpression.empty_row")?;
        let rows_sym = self.try_resolve_symbol("anthill.prelude.TypeExtractor.EffectsRows")?;
        let empty = self.alloc(Term::Fn {
            functor: empty_sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        let expr_key = self.intern("effects_expr");
        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((expr_key, empty));
        Some(self.make_entity_term(rows_sym, SmallVec::new(), named_args))
    }

    /// EffectExpression `present(label: Type)` — a single present effect.
    pub fn make_effect_expression_present(&mut self, label: TermId) -> TermId {
        let sym = self.resolve_symbol("anthill.prelude.EffectExpression.present");
        let label_key = self.intern("label");
        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((label_key, label));
        self.make_entity_term(sym, SmallVec::new(), named_args)
    }

    /// EffectExpression `guarded(label: Type, guard: List[reflect.Term])` — a
    /// CONDITIONAL present effect (proposal 048 / WI-478). `guard` is an
    /// already-assembled `List[reflect.Term]` term (build it with [`Self::build_list`]
    /// over the guard's goal terms); the degenerate empty guard is the bare
    /// `present(label)` (not produced here). Conservatively present until discharge
    /// (WI-067).
    pub fn make_effect_expression_guarded(&mut self, label: TermId, guard: TermId) -> TermId {
        let sym = self.resolve_symbol("anthill.prelude.EffectExpression.guarded");
        let label_key = self.intern("label");
        let guard_key = self.intern("guard");
        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((label_key, label));
        named_args.push((guard_key, guard));
        self.make_entity_term(sym, SmallVec::new(), named_args)
    }

    /// EffectExpression `absent(label: Type)` — `-e` absence guarantee.
    /// Unused in v1a (presence-only); reserved for v1b's `lacks` constraints.
    pub fn make_effect_expression_absent(&mut self, label: TermId) -> TermId {
        let sym = self.resolve_symbol("anthill.prelude.EffectExpression.absent");
        let label_key = self.intern("label");
        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((label_key, label));
        self.make_entity_term(sym, SmallVec::new(), named_args)
    }

    /// EffectExpression `open(tail: Type)` — a row variable tail, carrying
    /// the tail `Type` (a `Term::Var` for an unbound row, or a resolved row
    /// type after substitution).
    pub fn make_effect_expression_open(&mut self, tail: TermId) -> TermId {
        let sym = self.resolve_symbol("anthill.prelude.EffectExpression.open");
        let tail_key = self.intern("tail");
        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((tail_key, tail));
        self.make_entity_term(sym, SmallVec::new(), named_args)
    }

    /// EffectExpression `merge(left, right)` — union of two expressions.
    /// The canonical row form right-folds present labels into this:
    /// `merge(present(l₁), merge(present(l₂), …, tail))`.
    pub fn make_effect_expression_merge(&mut self, left: TermId, right: TermId) -> TermId {
        let sym = self.resolve_symbol("anthill.prelude.EffectExpression.merge");
        let left_key = self.intern("left");
        let right_key = self.intern("right");
        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((left_key, left));
        named_args.push((right_key, right));
        self.make_entity_term(sym, SmallVec::new(), named_args)
    }

    /// Wrap an EffectExpression in the `effects_rows(effects_expr: …)` Type
    /// entity — the bridge from EffectExpression to Type position
    /// (WI-320 substrate). Use this when storing a row in any Type-typed
    /// slot (e.g. `arrow.effects`, `EffectsRuntime[Effects = …]`).
    pub fn make_effects_rows_type(&mut self, expr: TermId) -> TermId {
        let sym = self.resolve_symbol("anthill.prelude.TypeExtractor.EffectsRows");
        let expr_key = self.intern("effects_expr");
        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((expr_key, expr));
        self.make_entity_term(sym, SmallVec::new(), named_args)
    }

    /// Build a canonical `effects_rows(EffectExpression)` Type from a flat
    /// `&[TermId]` of effect-list elements — the surface representation the
    /// loader and the typer already produce (mixed `Term::Fn` concrete labels
    /// and at most one `Term::Var` row-tail).
    ///
    /// **Canonical form** (so two arrow types with the same effects in
    /// different source order hash-cons to the same TermId):
    ///   - sort labels by `type_display_name` (stable across runs);
    ///   - dedup adjacent identical labels (rows are sets, idempotent);
    ///   - right-fold into `merge(present(l₁), merge(present(l₂), …, tail))`
    ///     where `tail` is `open(?ρ)` if a Var was present, else `empty_row`.
    ///
    /// An empty input list with no tail yields `effects_rows(empty_row)` — the
    /// closed pure row.
    /// WI-441: the row-tail Var a term denotes — the term itself for a bare
    /// `Var::Global` / `Var::Rigid`, the `SortAlias` target Var for a `Ref(S.E)`
    /// (a sort-level row param referenced from an op signature, which lowers as a
    /// Ref). `None` for anything else (a label, a ground type, a `DeBruijn`).
    ///
    /// WI-516: `Var::Rigid` counts as a row tail. An effect-set-valued type param
    /// is rigidified (Skolemized) while an operation body is checked, so a forced/
    /// performed captured effect — a `@ Eff` row whose tail is the op's `Eff`
    /// param — surfaces in the body's inferred effect list as a bare `Var::Rigid`.
    /// Re-canonicalizing that list (here, and at the arrow-occ build site
    /// typing.rs `make_*_occ`) MUST fold it as `open(tail)`, NOT `present(label)`:
    /// a rigid set-valued var is a row VARIABLE, not a single concrete label.
    /// This matches the decompose side (`row_tail_termid` / `effects_rows_to_flat_list`),
    /// which already treat any/bare `Var` as a tail. `Var::DeBruijn` (rule-side,
    /// pre-binder-open; proposal 025 Skolems are minted as Rigid, not DeBruijn)
    /// stays excluded — it never reaches a typed op-signature effect row.
    pub(crate) fn row_tail_var_of(&self, t: TermId) -> Option<TermId> {
        use crate::kb::term::{Term as T, Var as V};
        let is_tail_var = |v: &V| matches!(v, V::Global(_) | V::Rigid(_));
        match self.get_term(t) {
            T::Var(v) if is_tail_var(v) => Some(t),
            T::Ref(sym) => {
                let target = crate::kb::typing::resolve_sort_alias(self, *sym)?;
                match self.get_term(target) {
                    T::Var(v) if is_tail_var(v) => Some(target),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub fn build_canonical_effects_rows(&mut self, effects: &[TermId]) -> TermId {
        // Partition into atoms (`present(label)` / `absent(label)`) and
        // row-tail Var::Global. At most one tail var is expected; if
        // multiple Global vars appear, all-but-the-first are stuffed
        // into the atoms list (canonical form still parses; row
        // unification surfaces the malformed shape).
        //
        // WI-307 code-review #6 / WI-516: `Var::Global` and `Var::Rigid`
        // qualify as row tails (see `row_tail_var_of`). A rigid arises when an
        // effect-set type param is Skolemized during op-body checking; it is a
        // row VARIABLE and folds as `open(tail)`. `Var::DeBruijn` (rule-side,
        // pre-binder-open) stays excluded — it has different unification
        // semantics and never reaches a typed op-signature effect row; it falls
        // through to the atoms arm, where row unification surfaces it as a
        // schema-shape failure rather than a silent mis-classification.
        //
        // WI-327: pre-built `present` / `absent` atoms (e.g. `-E` from
        // surface grammar lowered via `make_effect_expression_absent`)
        // are recognized by their functor symbols and kept as-is. Bare
        // labels are still wrapped in `present(label)`. Mixed input is
        // sorted by display name with the wrapper applied so canonical
        // form is stable regardless of how each atom arrived.
        use crate::kb::term::Term;
        let absent_sym = self.try_resolve_symbol("anthill.prelude.EffectExpression.absent");
        let present_sym = self.try_resolve_symbol("anthill.prelude.EffectExpression.present");
        // WI-478: a `guarded(label, guard)` atom (a ground guarded effect) is, like
        // `present`/`absent`, already a complete EffectExpression atom — keep it
        // as-is rather than wrapping the whole `guarded(…)` Fn in `present(…)`.
        let guarded_sym = self.try_resolve_symbol("anthill.prelude.EffectExpression.guarded");
        let mut atoms: Vec<TermId> = Vec::new();
        // WI-441: ALL row-tail Vars are collected — a row UNION (`{SourceEffects,
        // TransformEffects}`, the lazy combinators' merge row) folds each as its own
        // `open(…)`. (Pre-WI-441 only the first Var became the tail; the rest were stuffed into
        // the atoms list and wrapped `present(var)` — a malformed shape decompose read as a
        // present LABEL.)
        let mut tail_vars: Vec<TermId> = Vec::new();
        for &e in effects {
            // WI-441: a SORT-level row param referenced in a written row lowers
            // as `Ref(S.E)` (it is not a type param of the CURRENT scope) — its
            // `SortAlias` target Var is the row tail every other reader binds.
            let row_var = self.row_tail_var_of(e);
            match self.get_term(e) {
                _ if row_var.is_some() => {
                    let v = row_var.expect("checked is_some");
                    if !tail_vars.contains(&v) {
                        tail_vars.push(v);
                    }
                }
                Term::Fn { functor, .. }
                    if Some(*functor) == absent_sym
                        || Some(*functor) == present_sym
                        || Some(*functor) == guarded_sym =>
                {
                    // Pre-built EffectExpression atom (WI-327 `-E` →
                    // `absent(E)`, any prior `present(E)` wrapper, or a WI-478
                    // `guarded(label, guard)`). Keep as-is.
                    atoms.push(e);
                }
                _ => {
                    // Bare label — wrap in present().
                    let wrapped = self.make_effect_expression_present(e);
                    atoms.push(wrapped);
                }
            }
        }
        // Canonical ordering, then dedup. WI-20260904-B1KFS — keyed by
        // `effect_atom_order_key`, NOT by `type_display_name`: an atom now DISPLAYS as
        // its label, so `present(A)` and `absent(A)` render one string, and a shared key
        // leaves their order to the INPUT order (`sort_by_cached_key` is stable) — which
        // would canonicalize `{A, -A}` and `{-A, A}` to two different, non-unifying
        // terms. The key is the generic `name[k = v, …]` rendering — INJECTIVE on the
        // atom, which is what this sort needs; it is NOT the old string byte-for-byte,
        // so the atom order within a row may differ from before (harmless: a canonical
        // form needs one representative, not the same one it had last release).
        atoms.sort_by_cached_key(|&t| crate::kb::typing::effect_atom_order_key(self, t));
        atoms.dedup();

        // Right-fold: innermost tail first (additional tails as open(…)
        // merges), then merge() walking back through the sorted atom list.
        let mut acc = match tail_vars.first() {
            Some(&tail) => self.make_effect_expression_open(tail),
            None => self.make_effect_expression_empty_row(),
        };
        for &extra_tail in tail_vars.iter().skip(1) {
            let o = self.make_effect_expression_open(extra_tail);
            acc = self.make_effect_expression_merge(o, acc);
        }
        for &atom in atoms.iter().rev() {
            acc = self.make_effect_expression_merge(atom, acc);
        }
        self.make_effects_rows_type(acc)
    }

    /// `type_var(name: <sym>)` — a type variable for inference.
    ///
    /// WI-963 — why a TERM, and why a bare `Var` is not enough. Asked twice; the answer
    /// is checkable, so it lives here and is DRIVEN by
    /// `typing::wi963_type_var_representation_tests` — read those before deleting any
    /// of this as speculation. The whole-system control is recorded there too: making
    /// this function return a bare `Var::Global` stops the stdlib from loading.
    ///
    /// A type is a term in the DECLARED reflect vocabulary — `entity TypeVar(name:
    /// Symbol)` beside `SortRef` / `Parameterized` / the arrow, in
    /// `stdlib/anthill/prelude/sort.anthill` — and `typing::type_head` dispatches on
    /// the functor's qualified name.
    ///
    /// WI-1079 CORRECTED WHAT THIS PARAGRAPH USED TO SAY. It read: "`Var` is not in that
    /// vocabulary … a bare logic var in type position classifies as `TypeHead::Error`. It
    /// would not be an UNKNOWN type, it would be a MALFORMED one." The first half was a true
    /// description of the CODE and a false one of the LANGUAGE, and the code has since moved:
    /// a logic variable now classifies as `TypeHead::FlexVar` / `TypeHead::Skolem` and reifies
    /// as the matching stdlib entity. A skolem is an opaque CONSTANT, not a malformed term.
    ///
    /// WHAT SURVIVES IS THE DISTINCTION, and it is why this function still exists: a
    /// `type_var` is neither of those forms. It is the PLACEHOLDER for a type that has no
    /// name — an un-annotated lambda binder (`?param`), a carrier the effect lowering could
    /// not read (`?_`) — and it carries a name and NO identity, where a variable carries an
    /// `id` that is its identity. Three forms, three questions.
    ///
    /// The semantics differ where it matters. A `Var::Global` is a LOGIC variable:
    /// unification BINDS it, and the discrimination tree reads a flex `Global` as a
    /// wildcard edge matching any subterm. A `type_var` is INERT — compatible-with-
    /// anything in the unify/subtype dispatch WITHOUT committing (the M6 flounder
    /// posture on `typing::fresh_type_var`). With a logic var the first unification
    /// turns "this type is undetermined" into "it is now `Int64`" and propagates that
    /// to every occurrence of the same `VarId`; WI-384 states the same at its site
    /// ("a `type_var` WILDCARD (not a bare logic `Var`)").
    ///
    /// Hash-consing it is right, not incidental: the result is keyed by NAME, and every
    /// caller passes one of ~7 literals (`?_`, `?T`, `?param`, …), so the store holds
    /// about seven of these in total — nominal identity, which is what the CLAUDE.md
    /// representation note reserves interning FOR. A `Var::Global` would instead carry a
    /// distinct `VarId` per site, so two undetermined types would not be structurally
    /// equal and each site would have to allocate a fresh var.
    ///
    /// Not a hot path, so do not "optimize" the `resolve_symbol` here: measured at 6
    /// calls for a full stdlib + host-bindings load and type-check, unchanged by a 200×
    /// driver on the unbound-param path (WI-960, rejected on that measurement).
    pub fn make_type_var(&mut self, name: Symbol) -> TermId {
        let type_var_sym = self.resolve_symbol("anthill.prelude.TypeExtractor.TypeVar");
        let name_key = self.intern("name");
        let name_val = self.alloc(Term::Ref(name));
        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((name_key, name_val));
        self.make_entity_term(type_var_sym, SmallVec::new(), named_args)
    }

    /// `denoted(value: <term>)` — a value-in-type carried faithfully as a hash-consed
    /// term. The term twin of `TypeNode::Denoted` (WI-390 re-introduced this after
    /// WI-366 retired the ground builder), so a `denoted` round-trips through the
    /// term store. `value` is the ground/qualified reference structure; a local-binder
    /// value rides a `Positioned` internal (see [`Self::make_positioned`]).
    pub fn make_denoted(&mut self, value: TermId) -> TermId {
        let denoted_sym = self.resolve_symbol("anthill.prelude.TypeExtractor.Denoted");
        let value_key = self.intern("value");
        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((value_key, value));
        self.make_entity_term(denoted_sym, SmallVec::new(), named_args)
    }

    /// `expr_carried(value: <term>, member: Ref(<sym>))` — the term twin of an
    /// expression-carried type projection `s.T` / `s.Self` (WI-376). `value` is the
    /// receiver occurrence's term (a ground `Ref(s)` for a param/local receiver);
    /// `member` is the projected type-member name, carried as `Ref(sym)` exactly as
    /// [`Self::make_type_var`] carries its `name`. The type-member sibling of
    /// [`Self::make_denoted`]. (A *compound* receiver — `(expr).T` — would instead
    /// ride a `TypeNode::ExprCarried` Node carrier; that surface does not parse yet.)
    pub fn make_expr_carried(&mut self, value: TermId, member: Symbol) -> TermId {
        let expr_carried_sym = self.resolve_symbol("anthill.prelude.TypeExtractor.ExprCarried");
        let value_key = self.intern("value");
        let member_key = self.intern("member");
        let member_val = self.alloc(Term::Ref(member));
        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((value_key, value));
        named_args.push((member_key, member_val));
        self.make_entity_term(expr_carried_sym, SmallVec::new(), named_args)
    }

    /// `rigid_type_projection(sort: Ref(<decl>), var: <subject>, member: Ref(<sym>))` —
    /// the TYPE-receiver projection `P.Key` / `MemStore.Key` (WI-428, design §5.3): the
    /// type-keyed sibling of [`Self::make_expr_carried`]. `subject` is the projection's
    /// receiver TERM — `Ref(P)` for a rigid type-parameter, `Ref(S)` for a concrete
    /// sort, or an application of `decl_sort` for the member of that instance; `decl_sort` is
    /// the sort whose `requires` chain lends the subject its members (= the subject itself
    /// for a concrete-sort subject — the discriminator the eliminator uses). Every slot is a
    /// term, so the projection always hash-conses (no Node carrier).
    pub fn make_rigid_projection(
        &mut self,
        decl_sort: Symbol,
        subject: TermId,
        member: Symbol,
    ) -> TermId {
        let functor = self.resolve_symbol("anthill.prelude.TypeExtractor.RigidTypeProjection");
        let sort_key = self.intern("sort");
        let var_key = self.intern("var");
        let member_key = self.intern("member");
        let sort_val = self.alloc(Term::Ref(decl_sort));
        let member_val = self.alloc(Term::Ref(member));
        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((sort_key, sort_val));
        named_args.push((var_key, subject));
        named_args.push((member_key, member_val));
        self.make_entity_term(functor, SmallVec::new(), named_args)
    }

    /// Occurrence twin of [`Self::make_expr_carried`] for a COMPOUND receiver
    /// (`a.b.T`): the receiver is a field-access `Expr` occurrence (a `DotApply`
    /// chain over the value path) that cannot hash-cons, so the whole projection
    /// rides a [`node_occurrence::TypeNode::ExprCarried`] Node carrier rather than a
    /// ground term. `receiver` is that field-path occurrence; `member` the projected
    /// type-member name, carried as a ground `Ref` child exactly as the term form
    /// does — so `TermView` reads `value` / `member` identically across carriers, and
    /// `extract_type` yields the same `TypeExtractor::ExprCarried`. WI-397.
    pub fn make_expr_carried_occ(
        &mut self,
        receiver: std::rc::Rc<node_occurrence::NodeOccurrence>,
        member: Symbol,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> std::rc::Rc<node_occurrence::NodeOccurrence> {
        let member_ref = self.alloc(Term::Ref(member));
        node_occurrence::NodeOccurrence::new_type(
            node_occurrence::TypeNode::ExprCarried {
                value: node_occurrence::TypeChild::Node(receiver),
                member: node_occurrence::TypeChild::Interned(member_ref),
            },
            span,
            owner,
        )
    }

    /// Positioned(pos, internal) — a local-binder reference (a lambda parameter /
    /// `let`-local, scope-local and not globally unique) carried with its absolute
    /// binding-site identity `pos`, so two distinct locals with the same surface name
    /// don't collide as one hash-consed term. WI-390: `Positioned` is leaf-only (it
    /// wraps a binder leaf, never a compound) and unifies structurally as an ordinary
    /// `Term::Fn`; the type-level alpha-equivalence reading is deferred.
    pub fn make_positioned(&mut self, pos: TermId, internal: TermId) -> TermId {
        let positioned_sym = self.resolve_symbol("anthill.reflect.Positioned");
        let pos_key = self.intern("pos");
        let internal_key = self.intern("internal");
        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((pos_key, pos));
        named_args.push((internal_key, internal));
        self.make_entity_term(positioned_sym, SmallVec::new(), named_args)
    }

    /// `named_tuple(fields: List[NamedTupleElement])`.
    pub fn make_named_tuple_type(&mut self, fields: &[(Symbol, TermId)]) -> TermId {
        let named_tuple_sym = self.resolve_symbol("anthill.prelude.TypeExtractor.NamedTuple");
        let element_sym = self.resolve_symbol("anthill.prelude.NamedTupleElement");
        let fields_key = self.intern("fields");
        let name_key = self.intern("name");
        let type_key = self.intern("type");

        let field_terms: Vec<TermId> = fields
            .iter()
            .map(|(field_name, field_type)| {
                let name_ref = self.alloc(Term::Ref(*field_name));
                let mut args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
                args.push((name_key, name_ref));
                args.push((type_key, *field_type));
                self.make_entity_term(element_sym, SmallVec::new(), args)
            })
            .collect();

        let fields_list = self.build_list(&field_terms);

        let mut named_args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named_args.push((fields_key, fields_list));
        self.make_entity_term(named_tuple_sym, SmallVec::new(), named_args)
    }

    /// The bottom type: the declared sort `anthill.prelude.Nothing`, the one term a written
    /// `Nothing` is, so a bottom the typer puts in a type compares equal to a written one.
    pub fn make_nothing_type(&mut self) -> TermId {
        let nothing_sym = self.resolve_symbol("anthill.prelude.Nothing");
        self.alloc(Term::Ref(nothing_sym))
    }

    // ── Name-level substitution ──────────────────────────────────

    /// Replace all occurrences of `from` with `to` throughout a term's structure.
    /// Returns a new hash-consed TermId (may be the same if no replacement occurred).
    pub fn subst_term(&mut self, term: TermId, from: TermId, to: TermId) -> TermId {
        if term == from {
            return to;
        }
        self.map_fn_children(term, |kb, id| kb.subst_term(id, from, to))
    }

    /// Apply multiple substitutions (from → to) to a term.
    pub fn subst_term_multi(&mut self, mut term: TermId, bindings: &[(TermId, TermId)]) -> TermId {
        for &(from, to) in bindings {
            term = self.subst_term(term, from, to);
        }
        term
    }

    // ── Entity field registry ──────────────────────────────────

    /// Register the ordered field names for an entity functor.
    ///
    /// FIELD NAMES ARE EXPECTED DISTINCT (WI-808) and this does NOT check it — the rule
    /// is enforced at the syntax layer, in `convert_entity`, which is the only place a
    /// user-written entity comes from (`register_entity_field_names_scan` maps that
    /// `Entity`'s own fields). It is stated here because the other callers are SYNTHETIC
    /// kernel entities built in Rust with hardcoded field vectors, which the parse guard
    /// cannot see: they are distinct today, and a future one that is not would reintroduce
    /// the defect silently — `x.f`, a named argument, and a rule pattern all resolve a
    /// field name to its FIRST match, so the later field becomes unaddressable by name.
    /// No check here because there is no span or error channel at this layer to report
    /// against; the constraint belongs to whoever writes the vector.
    pub fn register_entity_fields(&mut self, functor: Symbol, fields: Vec<Symbol>) {
        self.entity_fields.insert(Decl::of(functor), fields);
    }

    /// Look up the ordered field names for an entity functor.
    pub fn entity_field_names(&self, functor: Symbol) -> Option<&[Symbol]> {
        self.entity_fields.get(&Decl::of(functor)).map(|v| v.as_slice())
    }

    /// WI-20260911-073GH — [`Self::entity_field_names`] FOR A FUNCTOR AS WRITTEN IN
    /// SOURCE. `None` when the written name RESOLVED TO NOTHING, whatever schema its
    /// bare intern happens to carry.
    ///
    /// THE RULE, in one sentence: a name that denotes nothing is not an entity
    /// application. The plain reader above cannot say that, because
    /// `register_entity_field_names_scan` registers each entity's schema under its bare
    /// interned SHORT NAME as well as its resolved symbol — and that bare symbol is the
    /// loader's LAST RUNG, what `remap_name_str_inner` interns for a name nothing in
    /// scope answers (WI-476). It is scope-less and global, so without this gate the
    /// schema of an entity the citing file cannot see, did not import and did not name
    /// decides what a written term MEANS. MEASURED on two files, the second importing
    /// nothing from the first:
    ///
    /// ```text
    ///   A: namespace p.bits { sort Bit { entity t; entity zz }
    ///                         sort Boxed { entity ff(a: Int64) } }
    ///   B: namespace p.u    { fact holdsF(ff(1))   fact holdsG(gg(1)) }
    ///
    ///   before: holdsF → ff(a: 1)   -- the positional→named desugar ran under A's fields
    ///           holdsG → gg(1)      -- CONTROL: `gg` matches no entity anywhere
    ///           fact holds(zz(1))   -- and the 0-FIELD spelling was the loud form:
    ///                                  "constructor 'zz' given 1 positional argument(s)"
    ///   after:  holdsF → ff(1)      -- left positional, like its control
    /// ```
    ///
    /// The silent row is the worse one: `ff(1)` and `ff(a: 1)` are different terms, and a
    /// rule pattern written one way stops matching a fact stored the other (WI-433's own
    /// reason for existing). The loud row is where this ticket started — an applied
    /// PARAMETER named `f` was read as an over-arity constructor, which the operation
    /// scope and the binder frames fixed at the BINDER surface; this closes the class the
    /// other way round, for every written name that resolves to nothing.
    ///
    /// ONLY THE THREE WRITTEN-NAME WALKS USE IT — `convert_term_inner`, the occurrence
    /// walk, and `convert_query_term_expecting`. Everything else reading a schema reads
    /// the functor of an ALREADY-BUILT term or value (runtime `alloc_from_value`, the
    /// codegens, `term_ser`), where the symbol came from a resolved constructor rather
    /// than from a name the loader just failed to resolve, and where the deliberate
    /// bare-short-name registration is what those readers want.
    pub(crate) fn written_entity_field_names(&self, functor: Symbol) -> Option<&[Symbol]> {
        if !self.symbols.is_resolved(functor) {
            return None;
        }
        self.entity_field_names(functor)
    }

    /// The field-TYPE twin of [`Self::written_entity_field_names`], under the same rule
    /// and for the same reason: a hint taken from a stranger's schema types a written
    /// argument against a declaration the author never named.
    pub(crate) fn written_entity_field_types(
        &self,
        functor: Symbol,
    ) -> Option<&[(Symbol, crate::eval::value::Value)]> {
        if !self.symbols.is_resolved(functor) {
            return None;
        }
        self.entity_field_types(functor)
    }

    /// Register entity field types: functor → [(field_name, type)]. WI-342: the
    /// field type is carrier-agnostic — a `denoted`-bearing field type (a
    /// value-in-type / dependent field) rides as `Value::Node`, a ground field
    /// type as `Value::Term`.
    pub fn register_entity_field_types(
        &mut self,
        functor: Symbol,
        fields: Vec<(Symbol, crate::eval::value::Value)>,
    ) {
        self.entity_field_types.insert(Decl::of(functor), fields);
    }

    /// Look up the field types for an entity functor (carrier-agnostic `Value`).
    pub fn entity_field_types(
        &self,
        functor: Symbol,
    ) -> Option<&[(Symbol, crate::eval::value::Value)]> {
        self.entity_field_types.get(&Decl::of(functor)).map(|v| v.as_slice())
    }

    /// Iterate all functor symbols that have registered field types.
    pub fn entity_field_type_functors(&self) -> impl Iterator<Item = Symbol> + '_ {
        self.entity_field_types.keys().map(|d| d.sym())
    }

    /// WI-835 — record one written parameterized type instantiation, for the
    /// post-load use-site checks. Called from the type lowerings, and from `convert_term`
    /// at a bracket nested in an operation's `requires` ([`SiteOrigin`]); see
    /// [`ParameterizedSite`] and the `parameterized_type_sites` field comment.
    /// A site with no bindings is not recorded — there is nothing to
    /// check, and `make_parameterized_type` collapses an empty binding list to a
    /// bare `Ref(base)` anyway (`List[]` ≡ `List`, and the over-applied
    /// non-parametric case), so recording one would bank an entry every reader
    /// must then discard.
    pub(crate) fn record_parameterized_type_site(&mut self, site: ParameterizedSite) {
        if site.bindings.is_empty() {
            return;
        }
        self.parameterized_type_sites.push(site);
    }

    /// WI-20260904-B8ESG — record one name written in a clause head — a compound's
    /// functor, or a paren-less dotted name (WI-20260825-6RRVA) — with where and in which
    /// part of the head, for the post-load undefined-name check. The loader cannot take the
    /// verdict itself: whether a name declares anything is only settled once every file has
    /// loaded, since a predicate defined purely by FACTS keeps an `Unresolved` functor until
    /// its clauses land. Same record-now-decide-later split, and the same draining
    /// ownership, as [`Self::record_parameterized_type_site`] just above.
    pub(crate) fn record_head_name_site(&mut self, site: HeadNameSite) {
        self.head_name_sites.push(site);
    }

    /// WI-20260904-B8ESG — take the recorded head-name sites, leaving the registry
    /// empty. DRAINING for the reason its WI-835 neighbour is: a later `load_all` into
    /// this KB must judge only its own sites, not re-report every batch before it.
    pub(crate) fn take_head_name_sites(&mut self) -> Vec<HeadNameSite> {
        std::mem::take(&mut self.head_name_sites)
    }

    /// Mark the equations whose replacement holds the refused site `at` (an undefined name
    /// in the right-hand side), so the typer does not fire them ([`Self::replacement_refused`]).
    pub(crate) fn refuse_replacement(&mut self, at: crate::span::SourceSpan) {
        for rid in self.simp_equation_rids() {
            let Some(rhs) = self.rule_equation_rhs_node(rid) else {
                continue;
            };
            if rhs.span.source == at.source
                && rhs.span.span.start <= at.span.start
                && at.span.end <= rhs.span.span.end
            {
                self.refused_replacements.insert(rid);
            }
        }
    }

    /// Was `rid`'s replacement refused at load ([`Self::refuse_replacement`])?
    pub(crate) fn replacement_refused(&self, rid: RuleId) -> bool {
        self.refused_replacements.contains(&rid)
    }

    /// Record one goal of an effect guard (`eq(b, 0)` in `Error[D] :- eq(b, 0)`), for the
    /// post-load undefined-name check. Recorded where the guard is lowered, which is the one
    /// place a guarded atom is built, so every row a guard can be written in reaches it: an
    /// operation's own row, a function type's row, a binding of a row parameter. Decided
    /// after the load, as [`Self::record_head_name_site`] is, because a predicate a
    /// later file defines is not declared yet when the signature is lowered.
    pub(crate) fn record_effect_guard_site(&mut self, site: EffectGuardSite) {
        self.effect_guard_sites.push(site);
    }

    /// Take the recorded effect-guard goals, leaving the registry empty — draining, so a
    /// later `load_all` into this KB judges only its own guards.
    pub(crate) fn take_effect_guard_sites(&mut self) -> Vec<EffectGuardSite> {
        std::mem::take(&mut self.effect_guard_sites)
    }

    /// Proposal 062 — record one goal a sort declares, for the post-load check of the goal
    /// as written: what it names, and the verdict of a goal over none of the sort's
    /// parameters, which is decided once, at the declaration. After the load, because a
    /// relation the goal calls may be declared by a later file.
    pub(crate) fn record_sort_goal_declaration(&mut self, decl: SortGoalDeclaration) {
        self.sort_goal_declarations.push(decl);
    }

    /// Take the recorded sort goals, leaving the registry empty — draining, so a later
    /// `load_all` into this KB judges only its own declarations.
    pub(crate) fn take_sort_goal_declarations(&mut self) -> Vec<SortGoalDeclaration> {
        std::mem::take(&mut self.sort_goal_declarations)
    }

    /// WI-835 — take the recorded sites, leaving the registry empty. DRAINING, so
    /// a later `load_all` into this KB checks only its own sites instead
    /// of re-walking (and re-reporting) every batch loaded before it. Handed out as
    /// [`WrittenTypeSites`], so a check is given the sites it reads.
    pub(crate) fn take_parameterized_type_sites(&mut self) -> WrittenTypeSites {
        WrittenTypeSites {
            sites: std::mem::take(&mut self.parameterized_type_sites),
        }
    }

    /// WI-20260913-KXNEX — record one written `provides` clause, for the post-load
    /// carrier check. Same record-now-decide-later split, and the same draining
    /// ownership, as [`Self::record_parameterized_type_site`] above.
    pub(crate) fn record_written_provides_clause(&mut self, clause: WrittenProvidesClause) {
        self.written_provides_clauses.push(clause);
    }

    /// WI-20260913-KXNEX — take the recorded clauses, leaving the registry empty.
    /// DRAINING, so a later `load_all` into this KB judges only its own clauses instead
    /// of re-reporting every batch before it.
    pub(crate) fn take_written_provides_clauses(&mut self) -> Vec<WrittenProvidesClause> {
        std::mem::take(&mut self.written_provides_clauses)
    }

    /// WI-20260923-ZBWMC — record one narrowed (or block-ambiguous) use of the bare-spec
    /// sugar, for the post-load check against the carrier's every provision. Same
    /// record-now-decide-later split, and the same draining ownership, as
    /// [`Self::record_written_provides_clause`] above.
    pub(crate) fn record_bare_spec_narrowing(&mut self, narrowing: BareSpecNarrowing) {
        self.bare_spec_narrowings.push(narrowing);
    }

    /// WI-20260923-ZBWMC — take the recorded uses, leaving the registry empty. DRAINING,
    /// for the reason [`Self::take_written_provides_clauses`] is.
    pub(crate) fn take_bare_spec_narrowings(&mut self) -> Vec<BareSpecNarrowing> {
        std::mem::take(&mut self.bare_spec_narrowings)
    }

    /// WI-20261005-KSSA4 — record one sort name a rule wrote where it types a value,
    /// for the post-load check. The split and the draining ownership of
    /// [`Self::record_bare_spec_narrowing`].
    pub(crate) fn record_rule_sort_use(&mut self, written: RuleSortUse) {
        self.rule_sort_uses.push(written);
    }

    /// WI-20261005-KSSA4 — take the recorded names, leaving the registry empty.
    pub(crate) fn take_rule_sort_uses(&mut self) -> Vec<RuleSortUse> {
        std::mem::take(&mut self.rule_sort_uses)
    }

    /// Check if a functor symbol is a constructor (entity with a parent sort).
    /// O(1) lookup via pre-built index populated by register_entity_of.
    pub fn is_constructor_symbol(&self, functor: Symbol) -> bool {
        // A constructor's TYPE FACE is a type, never a constructor (WI-20260902-JB6RS).
        // Every caller but a few asks this of a term's HEAD, where answering `true` for
        // a face would build an instance from a type; one that asks about the
        // DECLARATION says so, with `functor.plain()`.
        !functor.is_type_face() && self.constructor_symbols.contains(&Decl::of(functor))
    }


    /// WI-20260823-4GBQV — is `sym` a CONSTRUCTOR that a `Modify` TARGET REFUSES? Since
    /// WI-20260902-JB6RS, every one: a field-bearing one (a function, naming no slot until
    /// applied), an EPONYMOUS one (its own sort, WI-926), and a nullary one, which 4GBQV
    /// read as an ambient place and which is its type now (no ambient places).
    ///
    /// It is stated negatively rather than as "does this name a place". The typer asks this
    /// of an ARGUMENT, whose symbol is very often a binder the symbol table carries no
    /// declared kind for — a `match`-bound pattern variable, a lambda binder, a
    /// `with_fresh_vars` rename. Asking those "are you a value place?" answers NO, so the
    /// positive form refused 250 working tests, `wi506…::pattern_bound_form_still_works`
    /// (`match c case wrap(r) -> Cell.set(r, …)`) among them. Asking instead "are you a
    /// constructor this slot refuses?" answers NO for every binder, which is the safe
    /// direction: an unknown name stays admitted and the ordinary undeclared-effect check
    /// still has the last word.
    ///
    /// WHAT IT BUYS. The effect re-key must not mint a label the DECLARATION cannot spell:
    /// `set(wrap, n)` and `set(Slot, n)` re-keyed `Modify[target]` onto a field-bearing and
    /// an eponymous constructor, producing `Modify[T = wrap]` / `Modify[T = Slot]` — whose
    /// only lawful declaration is a load error, so the program was unwritable and neither
    /// message said so. Found by `/code-review` probing the loader's admission set against
    /// the typer's; no fixture reached it.
    pub fn is_unplaceable_constructor(&self, sym: Symbol) -> bool {
        // EVERY constructor, since WI-20260902-JB6RS retired the ambient resource: a
        // nullary one used to be the exception, read as a place where its type was
        // expected.
        self.symbols
            .get(sym)
            .has_kind(crate::intern::SymbolKind::Entity)
    }

    /// WI-720: mark a functor SYMBOL as a constructor, WITHOUT the parent-sort /
    /// field registration [`Self::register_entity_of`] additionally performs.
    /// `scan_definitions` pass 1 calls this for every sort-nested `entity`, so
    /// `is_constructor_symbol` — and with it the order-dependent alloc/discrim
    /// `Fn{c,[],[]}`→`Ref(c)` canon ([`Self::alloc`]) — is settled before ANY
    /// fact/rule body converts. Because pass 1 defines every name across every
    /// file before any body loads, this makes the canon load-order-independent
    /// for EVERY constructor (WI-719 pre-registered only the four prelude ones).
    /// The parent/field indexes (`entity_parent`, `sort_entities`) are still
    /// populated later by `register_entity_of` when the sort body loads.
    pub fn mark_constructor_symbol(&mut self, functor: Symbol) {
        self.constructor_symbols.insert(Decl::of(functor));
    }

    /// WI-352 — whether `sym` is an operation's reserved `result` binder
    /// (`<op>.result`, proposal 041), by its **symbol kind**. WI-341 first
    /// moved this off a spelling match (`rsplit('.') == "result"`) onto symbol
    /// identity; WI-351 used a `PlaceRole` side-table; WI-352 makes the kind
    /// itself carry the truth, so this is exactly `kind == OpResult`. Keeps
    /// `Cell.new.result` masking (WI-314) unchanged.
    pub(crate) fn is_result_binder(&self, sym: Symbol) -> bool {
        self.kinds(sym).is_place(crate::intern::SymbolKind::OpResult)
    }

    /// Proposal 055 §2 — does `sym`, written in a value position, denote a TYPE VALUE
    /// whatever surface it was written in — does it name ONLY a type? A type face, or a
    /// SORT whose name has no data reading: no constructor of its name (§6.3) and no
    /// operation (WI-20261022-7EXEY). Such a name has no construction or call reading, so
    /// a bare `Cell` is a type, and an application `Cell[…]` — or, from a term that carries
    /// no surface, `Fn{Cell, …}` — is a type application, while `Cell(…)` is refused where
    /// it is written (kernel-language.md §4.4). A name that has a data reading answers
    /// `false` for its plain symbol, which is that reading (an eponymous sort's instance,
    /// a sort-named operation's call), and `true` for its face, which is its type.
    ///
    /// ONE PREDICATE for the producers that record the classification without a bracket to
    /// read — the walks' bare names (`Loader::bare_name_denotes_type`) and the `@[simp]`
    /// RHS built from a term (`simp_rewrite::substitute_to_occurrence`) — for eval's arms
    /// that read a term with no mark, and for the refusal of such a sort applied as a call
    /// (WI-20260824-JM6ZW). `has_kind`, not `kind_of`: WI-20260824-Q0093's
    /// namespace-before-sort row. A PREDICATE of a sort's name cannot be declared (a
    /// body-less `rule S(?x)` beside `sort S` is refused), and a rule head that resolves
    /// to the sort mints none — it applies the sort, and is refused.
    ///
    /// It was two predicates until 7EXEY, this one and `names_only_a_type`, which also
    /// excluded an operation: a sort-named operation had no face, so its plain symbol was
    /// the type bare and the operation applied, and the two questions differed on it.
    pub fn is_type_value_head(&self, sym: Symbol) -> bool {
        // A face is a type, nested (`red†`, no `Sort` kind) or not (WI-20260902-JB6RS).
        sym.is_type_face()
            || (self.has_kind(sym, SymbolKind::Sort)
                && !self.declaration_has_type_face(sym)
                && !self.is_entity_constructor(sym))
    }

    /// Does `sym` have a reading in a TYPE context (kernel-language.md §4.4): is it a sort,
    /// a constructor (a sort in its own right, §6.3), or a face? Such a name written where
    /// a type goes is that type, whatever else it names, and never a value place.
    pub fn has_type_reading(&self, sym: Symbol) -> bool {
        let kinds = self.kinds(sym);
        sym.is_type_face() || kinds.contains(SymbolKind::Sort) || kinds.contains(SymbolKind::Entity)
    }

    /// WI-20261022-7EXEY — does the declaration `decl` get a TYPE FACE, a second identity
    /// for its type reading beside the plain symbol, which keeps its data reading? Exactly
    /// a sort whose NAME HAS A DATA READING too (kernel-language.md §4.4): every constructor
    /// (`Entity` — nested, eponymous or free-standing; WI-20260902-JB6RS), and a sort that
    /// shares its name with an operation (`Sort` + `Operation`, WI-751's pair). A sort with
    /// no data reading of its name (`Int64`, `Cell`, a spec) has one identity, the plain
    /// symbol, and is never given the bit.
    ///
    /// `Entity` IS "has a constructor of its name" for every declaration the loader makes:
    /// scan pass 1 stamps it on all three shapes, and `register_prelude` defines its
    /// constructors with it. It is read rather than `is_constructor_symbol` because the
    /// kind is stamped before any term is built, where that registry fills during the load
    /// (order-dependent, see [`Self::nullary_canon`]). A hand-built KB that registers a
    /// constructor without the kind gets no face for it. `Operation` is stamped in pass 1
    /// too, so the answer is the same whichever of the pair was written first.
    ///
    /// THE ONE PLACE that decides which declarations mint a face: [`Self::type_context_face`]
    /// and [`Self::type_face_of`] both ask it.
    fn declaration_has_type_face(&self, decl: Symbol) -> bool {
        let kinds = self.kinds(decl);
        kinds.contains(SymbolKind::Entity)
            || (kinds.contains(SymbolKind::Sort) && kinds.contains(SymbolKind::Operation))
    }

    /// WI-20260902-JB6RS — the symbol a TYPE CONTEXT names `sym` by: its type face for a
    /// declaration that has one ([`Self::declaration_has_type_face`]), `sym` unchanged
    /// otherwise (a sort with no data reading of its name, a face already). Every producer
    /// of a type term goes through here — [`Self::make_sort_ref`] and the loader's
    /// type-context lowerings.
    ///
    /// A constructor's BARE name in a data context is its instance, not this
    /// (kernel-language.md §4.4): its type there is written `Foo[]`, so `fact p(Foo)` is not
    /// found by `:- p(Foo[])`. A sort-named operation's bare name there is the operation,
    /// and its type is written `Positive[]` the same way (WI-20261022-7EXEY).
    pub fn type_context_face(&self, sym: Symbol) -> Symbol {
        if sym.is_type_face() {
            return sym;
        }
        if self.declaration_has_type_face(sym) {
            sym.type_face()
        } else {
            sym
        }
    }

    /// WI-20261022-7EXEY — the symbol a BINDING of a bracket on `head` names `sym` by: a
    /// bracket's binding is a type context (kernel-language.md §4.4), so its type face — but
    /// a name that is an OPERATION as well takes the face only at a TYPE-PARAMETER slot, and
    /// is the operation at any other (`Combiner[T = Tag, combine = tagCombine]`). The slot
    /// decides, not the value, and by WI-974's one test ([`is_type_param_binding`], which
    /// `spec_binding_texts` and the provision readers ask): a sort that shares its name with
    /// an operation is either, and only the key says which was bound. `key` is `None` for a
    /// positional binding, which takes the next type parameter (§5.1).
    ///
    /// The ONE rule for the four producers of a bracket's binding — the clause and query
    /// converters, and the two body walks. The slot is read only for a value that is an
    /// operation and has a face to give, which is rare: a name with no face is itself, and
    /// any other face is its type at every slot.
    ///
    /// [`is_type_param_binding`]: crate::kb::typing::is_type_param_binding
    pub fn binding_type_face(&self, head: Symbol, key: Option<Symbol>, sym: Symbol) -> Symbol {
        let face = self.type_context_face(sym);
        if face == sym || !self.has_kind(sym, SymbolKind::Operation) {
            return face;
        }
        match key {
            Some(key)
                if !crate::kb::typing::is_type_param_binding(
                    self,
                    key,
                    self.qualified_name_of(head.plain()),
                ) =>
            {
                sym
            }
            _ => face,
        }
    }

    /// WI-20260902-JB6RS — the TYPE FACE of `sym`'s declaration, when that declaration has
    /// one ([`Self::declaration_has_type_face`]); the declaration's own symbol otherwise.
    ///
    /// The guarded way to a face, and the only one outside `intern`: only a declaration
    /// whose name has a data reading as well as its type gets a second identity, and a
    /// sort with no data reading of its name (`Int64`, `Cell`) has exactly one, which is
    /// why this never puts the bit on one (kernel-language.md §4.4). Idempotent: a face
    /// maps to itself.
    pub fn type_face_of(&self, sym: Symbol) -> Symbol {
        let decl = sym.plain();
        if self.declaration_has_type_face(decl) {
            decl.type_face()
        } else {
            decl
        }
    }

    /// A free-standing entity: declared at namespace level (registered fields)
    /// with no parent sort, so it is not a constructor. A bare reference to one
    /// denotes the entity as a type rather than a construction.
    pub fn is_free_standing_entity(&self, functor: Symbol) -> bool {
        // A question about the DECLARATION — the face of a free-standing entity is its
        // type, which is what the callers read a bare one as (WI-20260902-JB6RS).
        let functor = functor.plain();
        self.entity_field_types(functor).is_some() && !self.is_constructor_symbol(functor)
    }

    /// Does an APPLICATION of `functor` construct an entity value? True for a
    /// sort-nested constructor ([`Self::is_constructor_symbol`]) and for an
    /// entity that is its own type — a free-standing `entity E(…)` and, since
    /// WI-926 (§6.3), an eponymous `sort E { entity E(…) }`, which is the same
    /// declaration written the long way. The shared answer is the declared FIELD
    /// SCHEMA: a symbol that has one is constructible, whatever route declared it.
    ///
    /// Read the schema by NAMES, not types: names are registered in
    /// `scan_definitions` pass 1 and types during the load, so this stays
    /// load-order-independent.
    ///
    /// APPLIED position only. A BARE reference does NOT share this reading — a
    /// bare eponymous/free-standing entity name denotes the entity as a *type*
    /// (`check_bare_ref`'s `is_free_standing_entity` arm and its eval twin), which
    /// is why those sites keep the narrower `is_constructor_symbol` test.
    ///
    /// RESOLVED symbols only, and that guard is load-bearing (measured): the field
    /// registry is ALSO keyed under the bare-interned SHORT name — the second key
    /// `register_entity_field_names_scan` writes for sugar-generated facts — so an
    /// UNRESOLVED symbol would answer `true` for any name whose last segment
    /// happens to match some entity's. That is short-name IDENTITY matching, which
    /// WI-672 eliminated. Without the guard, an out-of-scope bare `box(value: 1)`
    /// (an unresolved name, which must reach the typer's scoping diagnostic)
    /// silently constructed `Box.box` instead.
    pub fn is_entity_constructor(&self, functor: Symbol) -> bool {
        // An application of a constructor's TYPE FACE is a type application
        // (`Foo[X = Int64]`), never a construction (WI-20260902-JB6RS).
        if functor.is_type_face() {
            return false;
        }
        if self.is_constructor_symbol(functor) {
            return true;
        }
        !self.kinds(functor).is_empty() && self.entity_field_names(functor).is_some()
    }

    // ── Builtin dispatch ────────────────────────────────────────

    /// Bind one fully-qualified stdlib operation name to its [`BuiltinTag`].
    /// Creates a resolved definition if the name isn't already defined.
    /// Derives the proper scope from the namespace prefix of the qualified name.
    ///
    /// WI-968 — named for the tag, because
    /// [`Interpreter::register_builtin`](crate::eval::Interpreter::register_builtin)
    /// binds a host Rust fn under the bare name. `pub(crate)`: the only caller is
    /// [`Self::register_builtin_tags`], and `BuiltinTag` is a closed enum, so this
    /// is no extension point.
    pub(crate) fn register_builtin_tag(&mut self, qualified_name: &str, tag: BuiltinTag) {
        self.register_builtin_tag_as(qualified_name, tag, SymbolKind::Operation);
    }

    /// [`Self::register_builtin_tag`] for a builtin the stdlib declares as a RELATION — a
    /// body-less `rule p(?a, ?b)` (proposal 061), which may declare a name only of a kind a
    /// rule declares. Minted an operation, the stdlib's declaration would be refused as a
    /// second one at the address.
    fn register_builtin_relation_tag(&mut self, qualified_name: &str, tag: BuiltinTag) {
        self.register_builtin_tag_as(qualified_name, tag, SymbolKind::Goal);
    }

    fn register_builtin_tag_as(&mut self, qualified_name: &str, tag: BuiltinTag, kind: SymbolKind) {
        let sym = self.bootstrap_symbol(qualified_name, kind);
        self.builtins.insert(sym, tag);
    }

    /// Record `tag` as the primitive that runs a carrier's host-mapped member of the spec
    /// operation `qualified_name` ([`Self::spec_op_primitive_of`]). The spec operation is no
    /// builtin.
    fn register_spec_op_primitive(&mut self, qualified_name: &str, tag: BuiltinTag) {
        let sym = self.bootstrap_symbol(qualified_name, SymbolKind::Operation);
        self.spec_op_primitives.insert(sym, tag);
    }

    /// The primitive that runs a carrier's host-mapped member of the spec operation `spec_op`
    /// (`PartialOrd.gt` ↦ [`BuiltinTag::Gt`]), which [`load::derive_carrier_builtin_tags`]
    /// gives that member.
    pub(crate) fn spec_op_primitive_of(&self, spec_op: Symbol) -> Option<BuiltinTag> {
        self.spec_op_primitives.get(&spec_op).copied()
    }

    /// The symbol of a bootstrap registration's qualified name, minted in its namespace's
    /// scope when the name is not yet defined.
    fn bootstrap_symbol(&mut self, qualified_name: &str, kind: SymbolKind) -> Symbol {
        if let Some(&resolved) = self.symbols.by_qualified_name.get(qualified_name) {
            resolved
        } else {
            let short = qualified_name.rsplit('.').next().unwrap_or(qualified_name);
            // Find scope from namespace prefix (e.g. "anthill.reflect.typing" for
            // "anthill.reflect.typing.is_entity_of")
            let ns_sym_opt = if let Some(dot_pos) = qualified_name.rfind('.') {
                let ns_prefix = &qualified_name[..dot_pos];
                self.symbols.by_qualified_name.get(ns_prefix).copied()
            } else {
                None
            };
            let scope = if let Some(ns_sym) = ns_sym_opt {
                self.symbols.scope_id(ns_sym)
            } else {
                panic!(
                    "register_builtin_tag: namespace prefix for '{}' not found. \
                     Call register_prelude() first to create the namespace hierarchy.",
                    qualified_name
                )
            };
            self.symbols.define(short, qualified_name, kind, scope)
        }
    }

    /// WI-879 — bind an ALREADY-RESOLVED operation symbol to a [`BuiltinTag`], for the
    /// POST-LOAD derivation ([`load::derive_carrier_builtin_tags`]) that reads the
    /// `operation_map` facts. [`Self::register_builtin_tag`] cannot serve it: that one
    /// starts from a qualified-name STRING and MINTS a symbol when the name is unknown,
    /// which is right for bootstrap (the stdlib op it names may not be loaded yet) and
    /// wrong here — the derivation only ever tags an operation the loader already
    /// resolved and kind-checked, so a mint would mean the derivation had invented a name.
    ///
    /// UNDER BOTH SPELLINGS, matching what `eval`'s `build_host_op_registrations` does
    /// with the same mappings and for the same reason: one qualified name can be interned
    /// under several `Symbol`s, and the resolver's builtin lookup ([`Self::builtin_of`])
    /// is a RAW map hit, so whichever spelling reaches a goal must find the tag. This is
    /// the post-load peer of what [`Self::resolve_builtins`] does for the pre-load
    /// registrations — and it cannot rely on that pass, which ran long before the facts
    /// this derivation reads existed.
    pub(crate) fn register_builtin_tag_sym(&mut self, sym: Symbol, tag: BuiltinTag) {
        let canon = self.canonical_sym(sym);
        if canon != sym {
            self.builtins.insert(canon, tag);
        }
        self.builtins.insert(sym, tag);
    }

    /// Register the builtin TAGS — each entry binds a fully-qualified stdlib
    /// operation name to the [`BuiltinTag`] the resolver dispatches on. No host
    /// code is bound here.
    ///
    /// WI-967 — a STEP OF BOOTSTRAP, not a peer of it.
    /// [`load::register_prelude`] is its ONE
    /// caller and owns the ordering (this needs the namespace hierarchy
    /// `register_stdlib_scopes` creates — [`Self::register_builtin_tag`] panics
    /// without it). A caller-side call is therefore always redundant; 218 were
    /// deleted under WI-967, every one of them sitting beside a `register_prelude`
    /// or a load entry point that had already run it.
    ///
    /// `pub(crate)` SO THEY CANNOT COME BACK. It was `pub`, which is what let the
    /// redundant line spread to 172 files; narrowing it makes the whole class
    /// unrepresentable outside this crate instead of merely documented. If you are
    /// reaching for it, you want `register_prelude`.
    ///
    /// WI-968 — `builtin_tag`, not `builtin`, because
    /// [`crate::eval::builtins::register_standard_builtins`] claims the other half
    /// of that word: a free function binding host fns on an `Interpreter`, re-run
    /// per fresh interpreter. It kept the shared name — it is the one with call
    /// sites throughout the suite while this has exactly one, and being a free
    /// function it is also the only one of the two that can be imported bare and
    /// misread. This side now says which registry it writes.
    pub(crate) fn register_builtin_tags(&mut self) {
        self.register_builtin_tag("anthill.reflect.nonvar", BuiltinTag::NonVar);
        self.register_builtin_tag("anthill.reflect.ground", BuiltinTag::Ground);
        self.register_builtin_tag("anthill.reflect.qualified_name", BuiltinTag::QualifiedName);
        self.register_builtin_tag("anthill.reflect.short_name", BuiltinTag::ShortName);
        self.register_builtin_tag("anthill.reflect.lookup_symbol", BuiltinTag::LookupSymbol);
        self.register_builtin_tag("anthill.kernel.not", BuiltinTag::Not);
        self.register_builtin_tag(
            "anthill.reflect.typing.is_entity_of",
            BuiltinTag::IsEntityOf,
        );
        self.register_builtin_tag(
            "anthill.reflect.typing.extract_sort_ref",
            BuiltinTag::ExtractSort,
        );
        // WI-860 (058 §3.6), WI-20261122-CXR5B — a provision's carrier, behind
        // `provision_carrier`, `own_provision`, `self_provides` and `default_provider`.
        self.register_builtin_tag(
            "anthill.reflect.typing.provision_carrier_of",
            BuiltinTag::ProvisionCarrierOf,
        );
        self.register_builtin_tag(
            "anthill.reflect.typing.own_provision_carrier_of",
            BuiltinTag::OwnProvisionCarrierOf,
        );
        self.register_builtin_tag(
            "anthill.reflect.resolve_sort_instantiation_param",
            BuiltinTag::ResolveSortInstParam,
        );
        self.register_builtin_tag("anthill.reflect.scope", BuiltinTag::Scope);
        self.register_builtin_tag("anthill.reflect.kind", BuiltinTag::Kind);
        self.register_builtin_tag("anthill.reflect.feed.provenance", BuiltinTag::Provenance);
        // Proposal 050.1 — the memory relations, answered by the memory half of Γ.
        self.register_builtin_relation_tag("anthill.memory.memory_alias", BuiltinTag::MemoryAlias);
        self.register_builtin_relation_tag(
            "anthill.memory.memory_maybe_connected",
            BuiltinTag::MemoryMaybeConnected,
        );
        self.register_builtin_tag(dt::qualified(dt::FIELD_ACCESS), BuiltinTag::FieldAccess);
        self.register_builtin_tag(dt::qualified(dt::HO_APPLY), BuiltinTag::HoApply);
        // Resolver primitives (proposal 033 / 033.1 / 049)
        self.register_builtin_tag("anthill.kernel.push_choice", BuiltinTag::PushChoice);
        self.register_builtin_tag("anthill.kernel.push_and", BuiltinTag::PushAnd);
        self.register_builtin_tag(
            crate::parse::desugar_target::qualified(crate::parse::desugar_target::CUT),
            BuiltinTag::Cut,
        );
        self.register_builtin_tag("anthill.kernel.unify", BuiltinTag::Unify);
        // The resolver's markers — the four scoping markers and a citation's
        // `__within_requirements`. No `.anthill` file declares them: these lines define the
        // addresses the converter mints (the resolver, for the last two), as they define
        // `find_dictionary`'s, and the tag is what every reader keys on.
        self.register_builtin_tag(
            crate::parse::desugar_target::qualified(crate::parse::desugar_target::FORALL_IMPL),
            BuiltinTag::ForallImpl,
        );
        self.register_builtin_tag(
            crate::parse::desugar_target::qualified(crate::parse::desugar_target::FORALL_IN),
            BuiltinTag::ForallIn,
        );
        self.register_builtin_tag(
            crate::parse::desugar_target::qualified(crate::parse::desugar_target::SOME_IN),
            BuiltinTag::SomeIn,
        );
        self.register_builtin_tag(crate::kb::resolve::SIZE_ROUND_END, BuiltinTag::SizeRoundEnd);
        self.register_builtin_tag(
            crate::kb::resolve::WITHIN_REQUIREMENTS,
            BuiltinTag::WithinRequirements,
        );
        // WI-300 — rule-body requirement guard. A rule-body `requires(X)` desugars
        // (converter) to `find_dictionary(X)`; the typer sweep rewrites the argument
        // to carry spec X's base symbol plus the rule vars that ground its
        // type-parameters. Guard tier: checks `provides` at the current binding,
        // suspends-as-residual on an under-determined carrier.
        self.register_builtin_tag(
            crate::parse::desugar_target::qualified(crate::parse::desugar_target::FIND_DICTIONARY),
            BuiltinTag::FindDictionary,
        );
        // WI-742 (proposal 060 §2) — the generated typed-head guard. NOT a
        // `desugar_target`: the converter never mints it, so it is not part of the
        // set `desugar_target::ALL` obliges a reader to cover. The TYPER mints it
        // (`typing::install_typed_head_domain_goals`) from the type bound the loader
        // already installed, which is why the name is looked up rather than written.
        self.register_builtin_tag(crate::kb::typing::TYPE_DOMAIN_GOAL, BuiltinTag::TypeDomain);
        // WI-20260925-SHED7 — the type test in front of a typed head's body, beside its fill.
        // Minted by the typer only. See [`BuiltinTag::TypeDomainGuard`].
        self.register_builtin_tag(
            crate::kb::typing::TYPE_DOMAIN_GUARD,
            BuiltinTag::TypeDomainGuard,
        );
        // WI-20260911-5G28A S3 — the typed-head sweep's metacall: run the domain a
        // `SortDomain` dictionary names. Minted by the typer, never by the converter, like
        // `TYPE_DOMAIN_GOAL` above. See [`BuiltinTag::ApplyDomain`].
        self.register_builtin_tag(
            crate::kb::typing::APPLY_DOMAIN_GOAL,
            BuiltinTag::ApplyDomain,
        );
        // WI-20260925-SHED7 — the sub-dictionary selector a derived `fill` clause writes in
        // `apply_domain`'s operand. Never a goal; see [`BuiltinTag::DomainSub`].
        self.register_builtin_tag(crate::kb::fill_derive::DOMAIN_SUB, BuiltinTag::DomainSub);
        // Arithmetic and comparison. WI-616 (proposal 051 Phase 2): `=`/`eq`
        // is the SEMANTIC `PartialEq` op, for a goal no member answers; `neq` is a
        // body in the spec and has no tag. `===` (struct_eq, WI-615) and its negation `!==`
        // (struct_neq) are the structural `builtin_struct_eq`: total,
        // carrier-agnostic, never dispatch.
        // WI-644 / proposal 004: eq/neq live on PartialEq, gt/lt/gte/lte on
        // PartialOrd (the partial bases); Eq/Ord are the lawful/total markers.
        self.register_builtin_tag("anthill.prelude.PartialEq.eq", BuiltinTag::SemEq);
        // What a scalar carrier's own `eq` runs (`Int64.eq` ↦ `ScalarEq`). `PartialEq.eq`
        // keeps `SemEq` for a goal no type reaches.
        self.register_spec_op_primitive("anthill.prelude.PartialEq.eq", BuiltinTag::ScalarEq);
        self.register_builtin_tag("anthill.kernel.struct_eq", BuiltinTag::StructEq);
        self.register_builtin_tag("anthill.kernel.struct_neq", BuiltinTag::StructNeq);
        self.register_spec_op_primitive("anthill.prelude.PartialOrd.gt", BuiltinTag::Gt);
        self.register_spec_op_primitive("anthill.prelude.PartialOrd.lt", BuiltinTag::Lt);
        self.register_spec_op_primitive("anthill.prelude.PartialOrd.gte", BuiltinTag::Gte);
        self.register_spec_op_primitive("anthill.prelude.PartialOrd.lte", BuiltinTag::Lte);
        // WI-879 — THE FOUR ABOVE STAY, AND NOTHING PER-CARRIER JOINS THEM. The spec-op
        // entries are load-bearing and are not a leftover: a bare `gt(?x, 5)` written in
        // any namespace but a scalar carrier's own resolves to `PartialOrd.gt`, so
        // deleting them would take the comparison off every generic caller. What went is
        // the CARRIER half — the `&'static str` array WI-876 and WI-880 spelled out here
        // (`Int64.gt`, `String.lte`, `Float.add`: sixteen comparisons and nine arithmetic
        // entries) and the two `Int64.div` / `Int64.mod` lines that sat below it. Those
        // twenty-seven rows are now DERIVED by [`load::derive_carrier_builtin_tags`] from the
        // `operation_map` facts their binding blocks emit — the same facts the evaluator's
        // registration reads. This function keeps only what is genuinely BOOTSTRAP: the
        // SPEC ops and the kernel primitives, whose names the resolver knows a priori.
        //
        // A CARRIER MEMBER'S TAG IS NEVER A FREE CHOICE, which is what makes the mirror
        // sound rather than merely convenient: the member OVERRIDES a spec op that already
        // has one, and the primitive behind that tag is carrier-POLYMORPHIC (one
        // `builtin_cmp` for all four ordered carriers, one `builtin_arith` for the three
        // numeric ones). What the hand-written array added was a sync with four `.anthill`
        // files in another crate — and one gap it silently carried: `BigInt.div`,
        // `Float.div` and `BigInt.mod` were MISSING, so a rule-body `Float.div(?x, 2.0,
        // ?r)` stopped computing while `Int64.div` answered. That is WI-863's shape, and it
        // is the class of defect a hand-written list keeps producing.
        //
        // "IT RUNS BEFORE `load_all`" was only ever a reason for THIS function not to read
        // facts, never a reason for the list to be written by hand.
        //
        // WHAT WI-879 ALSO FIXED, because it is the other half of the same claim: the four
        // tags above said the resolver can compare, and on a STRING pair it could not —
        // `builtin_cmp` read numeric operands only and returned `Failure`, so a rule-body
        // `PartialOrd.gt("b", "a")` yielded no solutions while eval answered `true`. It now
        // reads every ORDERED LITERAL (kb/resolve.rs `value_ord`), and an operand pair it
        // still cannot compare is undecided-and-loud rather than a silent false.
        // WI-20260825-1WBZT — `add` / `sub` / `mul` are SPEC operations on their OPERATOR'S
        // OWN CATEGORY (`Additive`, `Multiplicative` —
        // `stdlib/anthill/prelude/arithmetic.anthill`), and the category op is what `+`
        // `-` `*` resolve to (`PRELUDE_QUALIFIED`, kb/load.rs). They were `Numeric.*`
        // until then; the tag has to follow the DECLARATION, because a tag keyed on a
        // name nothing declares stops computing in a rule-body query (WI-863) with
        // nothing said anywhere.
        self.register_builtin_tag("anthill.prelude.Additive.add", BuiltinTag::Add);
        self.register_builtin_tag("anthill.prelude.Additive.sub", BuiltinTag::Sub);
        self.register_builtin_tag("anthill.prelude.Multiplicative.mul", BuiltinTag::Mul);
        // WI-20260824-VT8CF — `div` / `mod` are SPEC operations, on `Divisible` and
        // `EuclideanDomain` respectively, and the SPEC op is what the `/` `div` `%`
        // `mod` operators resolve to (`PRELUDE_QUALIFIED`, kb/load.rs). Registering the
        // tag there is what keeps a rule-body query computing them (WI-863).
        //
        // THE BUILTINS WERE ALREADY CARRIER-POLYMORPHIC and only the KEYS were not:
        // `builtin_arith`'s `Div` fills the Int, BigInt AND Float slots, and `Mod` fills
        // Int and BigInt with the float slot already `None` — Divisible over three
        // carriers, EuclideanDomain over two, which is exactly the tower the specs now
        // declare. Keyed on `Int64.div` the resolver would answer a FLOAT division under
        // a name the typer had just refused for float operands.
        //
        // A QUALIFIED `Int64.div(a, b)` written by hand never goes through the operator
        // tier, so the carrier member needs a tag of its own or it stops computing in a
        // query — and WI-879 DERIVES those (`Int64.div`, `BigInt.div`, `Float.div`,
        // `Int64.mod`, `BigInt.mod`) from `Divisible.div` / `EuclideanDomain.mod` below,
        // through each carrier's own `operation_map` entry. The two lines that used to
        // spell `Int64.div` / `Int64.mod` here are gone with the rest of the carrier list.
        //
        // `divExact` STAYS, and is the one that says why the derivation is a mirror and
        // not a sweep of the `operation_map`: it is an Int64-only ALIAS (a stdlib rule
        // rewrites it to `div`) declared by no spec, so there is no spec-op tag to mirror
        // and the derivation correctly gives it none. It is also deliberately kept out of
        // `PRELUDE_QUALIFIED` — no operator mints a bare `divExact`.
        self.register_builtin_tag("anthill.prelude.Divisible.div", BuiltinTag::Div);
        self.register_builtin_tag("anthill.prelude.EuclideanDomain.mod", BuiltinTag::Mod);
        self.register_builtin_tag("anthill.prelude.Int64.divExact", BuiltinTag::Div);
        // Conversions
        self.register_builtin_tag("anthill.prelude.BigInt.to_bigint", BuiltinTag::ToBigInt);
        self.register_builtin_tag("anthill.prelude.BigInt.to_int", BuiltinTag::ToInt);

        // Occurrence builtins (stubs — full implementations in future phases)
        self.register_builtin_tag(
            "anthill.reflect.occurrence_term",
            BuiltinTag::OccurrenceTerm,
        );
        self.register_builtin_tag(
            "anthill.reflect.occurrence_span",
            BuiltinTag::OccurrenceSpan,
        );
        self.register_builtin_tag(
            "anthill.reflect.occurrence_owner",
            BuiltinTag::OccurrenceOwner,
        );
        self.register_builtin_tag(
            "anthill.reflect.sub_occurrences",
            BuiltinTag::SubOccurrences,
        );
        self.register_builtin_tag("anthill.reflect.operation_body", BuiltinTag::OperationBody);
        // WI-627: cache the equality-connective symbols now that they're defined.
        self.cache_connective_syms();
    }

    /// Re-resolve builtins after scan_definitions().
    /// If scan_definitions created a new resolved symbol for a builtin's
    /// qualified name (from .anthill source), remap the builtin to use it.
    pub fn resolve_builtins(&mut self) {
        let builtins = std::mem::take(&mut self.builtins);
        self.builtins = self.remapped_to_defined_symbols(builtins);
        let primitives = std::mem::take(&mut self.spec_op_primitives);
        self.spec_op_primitives = self.remapped_to_defined_symbols(primitives);
        // WI-20261121-G8E02 — a builtin relation declared in a SORT's scope cannot be minted at
        // bootstrap, where only the namespaces exist (`bootstrap_symbol`): it is bound here, to
        // the symbol the stdlib's declaration defined, once the names are.
        for (qualified, tag) in SORT_SCOPED_BUILTIN_RELATIONS {
            if let Some(&sym) = self.symbols.by_qualified_name.get(*qualified) {
                self.register_builtin_tag_sym(sym, *tag);
            }
        }
        // WI-627: a builtin's canonical symbol may have been remapped above;
        // re-sync the equality-connective cache to the final symbols.
        self.cache_connective_syms();
    }

    /// A bootstrap table keyed by the symbols the registrations minted, re-keyed by the
    /// symbol each qualified name resolves to now ([`Self::resolve_builtins`]).
    fn remapped_to_defined_symbols(
        &self,
        table: HashMap<Symbol, BuiltinTag>,
    ) -> HashMap<Symbol, BuiltinTag> {
        table
            .into_iter()
            .map(|(old_sym, tag)| {
                let qualified = match self.symbols.get(old_sym) {
                    SymbolDef::Resolved { qualified_name, .. } => qualified_name.as_str(),
                    SymbolDef::Unresolved { name } => name.as_str(),
                };
                let sym = self
                    .symbols
                    .by_qualified_name
                    .get(qualified)
                    .copied()
                    .unwrap_or(old_sym);
                (sym, tag)
            })
            .collect()
    }

    /// True iff `sym` is a registered resolver builtin (`anthill.prelude.PartialEq.eq`,
    /// `Numeric.add`, …). WI-363: a spec op that maps to a builtin is backed by
    /// the host primitive, not an anthill body/rule — so the op-provision check
    /// must treat it as satisfied.
    pub fn is_builtin(&self, sym: Symbol) -> bool {
        self.builtins.contains_key(&sym)
    }

    /// WI-876 — does `sym` name an operation a binding block gave a HOST
    /// implementation (an `operation_map` entry), IN ANY LANGUAGE? Such a member is
    /// deliberately body-LESS in anthill — its body is the host artifact's — so a
    /// reader asking "does an implementation exist?" must count it, or it reads as
    /// unimplemented. Populated by `load::build_host_op_mappings`.
    ///
    /// Language-AGNOSTIC, matching the cache it is built from: the question is about
    /// the PROGRAM, and a cpp-only mapping still means the author supplied an
    /// implementation. The LOAD CHECK (`typing::op_is_executable`) is the reader that
    /// wants this. Eval must not — see [`Self::is_interpreter_mapped_op`].
    ///
    /// Sits on the dispatch path, so the two cheap answers come first: no mappings at
    /// all — every KB that loads no binding block — and then the RAW symbol, which is
    /// the common case because [`Self::set_host_op_mappings`] canonicalizes on insert.
    /// Canonicalizing here hashes the operation's whole qualified name, so it is left
    /// to the miss.
    pub fn is_host_mapped_op(&self, sym: Symbol) -> bool {
        if self.host_mapped_ops.is_empty() {
            return false;
        }
        self.host_mapped_ops.contains(&sym)
    }

    /// WI-886 — [`Self::is_host_mapped_op`] NARROWED TO `lang == "rust"`: does this
    /// process's interpreter have a host implementation registered for `sym`?
    ///
    /// The two questions were one index while every `operation_map` in the tree named
    /// rust functions, and WI-876's own doc on `set_host_op_mappings` states the
    /// invariant the merged index broke as soon as a second language appeared:
    /// "this predicate promises the INTERPRETER has an implementation, and the
    /// interpreter's builtin map is a RAW `Symbol` lookup". `register_operation_mappings`
    /// registers `lang == "rust"` entries and skips the rest, so a cpp-only mapping
    /// made the promise for an operation eval has nothing for — `carrier_override_op`
    /// would select it as a carrier's own implementation and skip the spec default
    /// that would have worked. WI-886 gives cpp-gen real `operation_map` data, which
    /// is what makes that live.
    ///
    /// The language is [`load::INTERPRETER_LANG`], which is also what
    /// `builtins::register_operation_mappings` filters by — one owner, because the two
    /// agreeing IS this predicate's promise.
    pub fn is_interpreter_mapped_op(&self, sym: Symbol) -> bool {
        if self.interpreter_mapped_ops.is_empty() {
            return false;
        }
        self.interpreter_mapped_ops.contains(&sym)
    }

    /// Proposal 027.4 — `Error.reify`, the one operation the interpreter backs with a FRAME
    /// it installs by symbol (`Interpreter::enter_reify_boundary`) rather than with a body,
    /// a builtin or a host function. No `operation_map` names it, so no mapping reader says
    /// the interpreter can run it: the resolver's rule-body gates ask
    /// [`Self::is_reify_operation`] to treat a call of it as one the bridge runs, and the
    /// interpreter's `ErrorLayer` resolves its boundary symbol here, so the two cannot name
    /// different operations.
    pub(crate) fn reify_operation(&self) -> Option<Symbol> {
        self.reify_operation_sym
    }

    /// `anthill.prelude.Error`, the effect sort a raise performs, resolved once with the
    /// other connectives; `None` for a KB without the prelude.
    pub(crate) fn error_sort_sym(&self) -> Option<Symbol> {
        self.error_sort_sym
    }

    /// `anthill.reflect.SortGoalInfo` (proposal 062), resolved once with the other
    /// connectives; `None` for a KB without the reflect library.
    pub(crate) fn sort_goal_info_sym(&self) -> Option<Symbol> {
        self.sort_goal_info_sym
    }

    /// `anthill.reflect.TypePattern`, resolved once with the other connectives; `None` for a
    /// KB without the prelude.
    pub(crate) fn type_pattern_sym(&self) -> Option<Symbol> {
        self.type_pattern_sym
    }

    /// Is `f` [`Self::reify_operation`]? One comparison: it is asked on the resolver's
    /// per-goal gates.
    pub(crate) fn is_reify_operation(&self, f: Symbol) -> bool {
        self.reify_operation_sym == Some(f)
    }

    /// Which of the runtime's accounts the constructor `f` is, if it is one of them.
    pub fn runtime_account_of(&self, f: Symbol) -> Option<RuntimeAccount> {
        let f = self.canonical_sym(f);
        RuntimeAccount::ALL
            .into_iter()
            .zip(self.runtime_account_syms)
            .find_map(|(account, sym)| (sym == Some(f)).then_some(account))
    }

    /// WI-1122 — register a host function this EMBEDDER supplies, under the `key` its
    /// `operation_map` clauses spell. The open complement of `eval::builtins::HOST_FNS`:
    /// an embedder binding a carrier of its own could not name its own functions at
    /// all before this, because the function half of WI-876's registry was a `const`
    /// slice compiled into anthill-core while the data half was open to any
    /// `.anthill` file.
    ///
    /// `arity` is the number of arguments `f` accepts, and it is not decoration: it is
    /// checked against the operation's DECLARED arity by the same code that checks a
    /// built-in entry (`builtins::register_operation_mappings`), which is the whole
    /// reason an embedder entry carries it. WI-876 measured what its absence costs —
    /// a mapping that loads clean, passes `anthill check`, and dies at the first call.
    ///
    /// `f` is any `Fn + 'static`, so it may CLOSE OVER the embedder's own state — a
    /// client, a token, a repo handle. That is not a convenience: a host binding a
    /// carrier of its own generally needs configuration to do it, and a bare `fn`
    /// pointer would force every embedder into a `static`/thread-local.
    ///
    /// CALL THIS BEFORE LOAD, not merely before the embedder's own interpreter — and
    /// this is ENFORCED, not merely documented: `set_host_op_mappings` seals the
    /// registry when the loader builds its mapping cache, after which this returns
    /// [`host_fns::HostFnRegError::AfterLoad`]. The enforcement is there because the
    /// unenforced failure is SILENT in release: load itself builds interpreters (a
    /// `@[simp]` macro fire crosses `run_in_bridge_interp`), the scratch build fails with
    /// an `EvalError::Internal`, and both bridge callers `debug_assert!` on `Internal`
    /// and then residualize — so a debug build asserts while a release build merely
    /// declines to expand the macro or answer the rule, on a program that loaded clean.
    ///
    /// Registering before load is also what makes `is_interpreter_mapped_op` honest: it
    /// promises at typing time that this process's interpreter has an implementation for
    /// a rust mapping, and it answers off the mapping's LANGUAGE — it cannot check that
    /// the key resolves to anything.
    ///
    /// A collision — with a key this runtime ships, or with one already registered
    /// here — is REFUSED, not ordered by precedence. See [`host_fns::HostFnRegError`].
    pub fn register_host_fn<F>(
        &mut self,
        key: &str,
        arity: usize,
        f: F,
    ) -> Result<(), host_fns::HostFnRegError>
    where
        F: Fn(
                &mut crate::eval::Interpreter,
                &[crate::eval::value::Value],
            ) -> Result<crate::eval::value::Value, crate::eval::EvalError>
            + 'static,
    {
        self.host_fns.register(
            key,
            arity,
            host_fns::HostFnImpl::Dynamic(std::sync::Arc::new(f)),
        )
    }

    /// WI-1122 — the embedder table, for `builtins::host_fn_by_key`'s fallback leg.
    pub(crate) fn host_fn_registry(&self) -> &host_fns::HostFnRegistry {
        &self.host_fns
    }

    /// WI-876 — the cached `operation_map` entries, in load order. Read by the host
    /// runtime's builtin registration, which needs the host function name as well
    /// as the operation. See `load::build_host_op_mappings` for why it is cached.
    pub fn host_op_mappings(&self) -> &[load::HostOperationMapping] {
        &self.host_op_mappings
    }

    /// WI-880 — the VALIDATED registration list for [`Self::host_op_mappings`], derived
    /// ONCE per KB and handed to every interpreter built over it. See the field for the
    /// measurement that motivates it.
    ///
    /// `build` owns the derivation because it is the RUNTIME's: resolving a `host_fn`
    /// key needs `eval::builtins::HOST_FNS`, a closed table private to that module, and
    /// checking the arity needs the host function's. This side owns only the lifetime —
    /// the cell, and its invalidation by [`Self::set_host_op_mappings`].
    ///
    /// `build` runs AT MOST ONCE per KB, so it must be a pure function of the KB. It is:
    /// the mappings, the two host-function registries and the operations' declared
    /// arities are all fixed by the time the loader writes the mappings, and the
    /// embedder table is `seal`ed in that same call.
    pub(crate) fn host_op_registrations(
        &self,
        build: impl FnOnce() -> Vec<(Symbol, crate::eval::builtins::HostRegistration)>,
    ) -> &[(Symbol, crate::eval::builtins::HostRegistration)] {
        self.host_op_registrations.get_or_init(build)
    }

    /// WI-889 — the cached `const_map` entries, in load order. Read by the rust
    /// runtime's `register_const_mappings` (which registers the `lang == "rust"`
    /// value sources) and by cpp-gen's `HostConstTable` (which keeps the `lang ==
    /// "cpp"` expressions). See `load::build_host_const_mappings` for why it is cached.
    pub fn host_const_mappings(&self) -> &[load::HostConstMapping] {
        &self.host_const_mappings
    }

    /// Replace the const-mapping cache. Sole caller: `load::build_host_const_mappings`.
    /// No membership index to rebuild — a const is a `force_const` value source, not a
    /// dispatch target — so this is a plain store, unlike `set_host_op_mappings`.
    pub(crate) fn set_host_const_mappings(&mut self, mappings: Vec<load::HostConstMapping>) {
        self.host_const_mappings = mappings;
    }

    /// Replace the host-mapping cache and the TWO membership indexes derived from it.
    /// Sole caller: `load::build_host_op_mappings`.
    /// BOTH SPELLINGS of each mapped operation are indexed — the symbol
    /// `try_resolve_symbol` returned and its canonical twin — because one qualified
    /// name can be interned under several `Symbol`s, and the reader that consumes this
    /// (`typing::op_is_interpretable`, on the dispatch path) may be handed either. The
    /// eq-dispatch index keys under both spellings for the same reason.
    ///
    /// A LOOKUP-ONLY fallback would be wrong here: the interpreter-side predicate
    /// promises the INTERPRETER has an implementation, and the interpreter's builtin
    /// map is a RAW `Symbol` lookup. Answering `true` for a spelling that map does not
    /// hold would select a carrier override the evaluator then cannot find, skipping a
    /// spec default that would have worked. So the two are populated in step —
    /// `register_operation_mappings` registers under both spellings too.
    ///
    /// WI-886 — and for the same reason the LANGUAGE must split them: the interpreter
    /// registers `lang == "rust"` entries only, so a cpp mapping belongs in the
    /// program-wide index and NOT in the interpreter's.
    pub(crate) fn set_host_op_mappings(&mut self, mappings: Vec<load::HostOperationMapping>) {
        // WI-880 — the validated registration list is derived from these, so it dies
        // with them. `OnceCell::take` rather than a field assignment so that adding a
        // field to this struct cannot silently skip the invalidation.
        self.host_op_registrations.take();
        // WI-1122 — the loader has now decided which host_fn keys the program demands,
        // so the embedder's table can no longer grow: a later entry would not be seen by
        // interpreters load itself already built. Sealing here rather than at `load_all`
        // keeps the seal with the thing that makes it true.
        self.host_fns.seal();
        let mut index = std::collections::HashSet::new();
        let mut interp_index = std::collections::HashSet::new();
        for m in &mappings {
            let Some(sym) = m.op else { continue };
            let canon = self.canonical_sym(sym);
            index.insert(sym);
            index.insert(canon);
            if m.lang == load::INTERPRETER_LANG {
                interp_index.insert(sym);
                interp_index.insert(canon);
            }
        }
        self.host_mapped_ops = index;
        self.interpreter_mapped_ops = interp_index;
        self.host_op_mappings = mappings;
    }

    /// Is `s` the prelude `Bool` sort, compared by SHORT name (robust to how
    /// `Bool` is qualified / re-exported)? The single definition of "this sort
    /// is `Bool`" shared by the resolver's goal-routing gate
    /// ([`Self::bare_bodied_bool_relation`]) and the typer's static goal check
    /// (`check_rule_body_goal_readings`), so the two cannot drift on how `Bool` is
    /// recognized. A hypothetical user sort also named `Bool` is treated
    /// identically by both — harmless: it merely lets a bare goal route to
    /// `= true` rather than being flagged, never a wrong answer.
    pub(crate) fn sort_sym_is_bool(&self, s: Symbol) -> bool {
        self.local_name_of(s).rsplit('.').next() == Some("Bool")
    }

    /// Check if a goal term's functor is a registered builtin.
    /// Returns `Some(tag)` if so, `None` otherwise.
    pub fn get_builtin(&self, goal: TermId) -> Option<BuiltinTag> {
        self.get_builtin_view(&term_view::TermIdView(goal))
    }

    /// `get_builtin` generic over the goal representation — classifies a goal
    /// by the builtin table from the functor read through [`term_view::TermView`], so a
    /// `Value::Node` occurrence goal (WI-246) is dispatched without lowering.
    pub fn get_builtin_view<V: term_view::TermView>(&self, goal: &V) -> Option<BuiltinTag> {
        match goal.head(self) {
            term_view::ViewHead::Functor {
                functor: sym, ..
            } => self.builtin_of(sym),
            _ => None,
        }
    }

    /// The builtin tag registered for `functor`, read by SYMBOL — the functor-keyed
    /// face of [`Self::get_builtin_view`], for a caller that holds a head symbol and
    /// no goal to view (WI-730's row-lambda compiler classifies a candidate predicate
    /// head before it builds the atom). One table, read in one place.
    pub fn builtin_of(&self, functor: Symbol) -> Option<BuiltinTag> {
        self.builtins.get(&functor).copied()
    }

    /// WI-865 — file the reason `sym` records an absence. See [`Self::absence_records`].
    ///
    /// `pub(crate)` and called from exactly one place
    /// ([`crate::kb::typing::absence_marker_sym`]), which is what keeps the key a
    /// function of the value: a second minter could intern a marker name and file a
    /// record that does not render to it, and the two would then disagree silently.
    pub(crate) fn record_absence(&mut self, sym: Symbol, rec: crate::kb::typing::AbsenceRecord) {
        self.absence_marker_syms.insert(rec.clone(), sym);
        self.absence_records.insert(sym, rec);
    }

    /// WI-865 — the marker already minted for `rec`, if any. The mint side of
    /// [`Self::absence_records`]; see [`crate::kb::typing::absence_marker_sym`] for
    /// why re-minting takes this route rather than re-rendering the name.
    pub(crate) fn absence_marker_for(
        &self,
        rec: &crate::kb::typing::AbsenceRecord,
    ) -> Option<Symbol> {
        self.absence_marker_syms.get(rec).copied()
    }

    /// WI-865 — the reason `sym` records, if it is a marker this KB minted.
    ///
    /// `None` for every ordinary provider symbol (the overwhelming case, one hash
    /// lookup on the dispatch path) AND for a marker built outside
    /// [`crate::kb::typing::absence_marker_sym`] — a hand-interned one in a test, say.
    /// That second case is why identity is decided by [`crate::kb::typing::
    /// is_absence_marker`] on the NAME and not by this table's membership: a marker
    /// with no record must still be refused, just without the reason. Two questions,
    /// two channels — "is this a marker" and "why".
    pub(crate) fn absence_record(&self, sym: Symbol) -> Option<&crate::kb::typing::AbsenceRecord> {
        self.absence_records.get(&sym)
    }
}

impl Default for KnowledgeBase {
    fn default() -> Self {
        Self::new()
    }
}

impl TermSource for KnowledgeBase {
    type Id = TermId;
    fn term(&self, id: TermId) -> &Term {
        self.terms.get(id)
    }
    fn sym_name(&self, sym: Symbol) -> &str {
        self.symbols.local_name(sym)
    }
    fn qualified_name(&self, sym: Symbol) -> &str {
        self.qualified_name_of(sym)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use smallvec::SmallVec;
    use term::Literal;

    // ── WI-969: a KB without the prelude ─────────────────────────
    //
    // A bare `KnowledgeBase::new()` is still constructible and still a defined
    // configuration — these are its smoke tests. What changed in WI-969 is what
    // it does when asked for kernel vocabulary it does not have: `eq_functor` /
    // `unify_functor` used to invent a bare `intern("eq")` / `intern("unify")`,
    // a SECOND spelling of the canonical head that no loaded KB can ever
    // produce. Its failure mode was the worst kind — a `@[simp]` rule built on
    // the bare spelling simply never matched, so the rewrite silently did not
    // happen (WI-283). Now the KB says so.
    //
    // CONTROL: `bootstrapped_kb_resolves_the_canonical_equality_head` below is
    // the other half — without it these two would also pass if the accessors
    // panicked unconditionally. Both `#[should_panic]` tests fail (they stop
    // panicking) if the `unwrap_or_else` fallbacks are restored.

    #[test]
    #[should_panic(expected = "never bootstrapped")]
    fn bare_kb_eq_functor_is_loud() {
        let mut kb = KnowledgeBase::new();
        kb.eq_functor();
    }

    #[test]
    #[should_panic(expected = "never bootstrapped")]
    fn bare_kb_unify_functor_is_loud() {
        let mut kb = KnowledgeBase::new();
        kb.unify_functor();
    }

    #[test]
    fn bare_kb_does_not_classify_a_short_named_eq_as_the_connective() {
        // WI-969 — the CONTROL for the removed SHORT-NAME arm, and the only test
        // that fails if it comes back. With no canonical connective cached, an
        // `eq`-NAMED head is not the equality connective; the deleted fallback
        // compared short names and answered `true` here. The same comparison, on a
        // loaded KB whose cache had not been filled, would classify a carrier's own
        // `Map.eq`/`Set.eq` as an equational law — unindexing it (WI-139) and
        // dropping it from SLD candidates. That is the WI-627 bug.
        let mut kb = KnowledgeBase::new();
        let domain = kb.intern("test");
        let eq_named = kb.intern("eq");
        let one = kb.alloc(Term::Const(Literal::Int(1)));
        let head = kb.alloc(Term::Fn {
            functor: eq_named,
            pos_args: SmallVec::from_slice(&[one, one]),
            named_args: SmallVec::new(),
        });
        let rid = kb.assert_fact(head, ClauseKind::Fact, domain, None, ClauseLabel::Runtime);
        assert!(
            !kb.is_equation(rid),
            "a bare `eq`-NAMED head is not the canonical equality connective"
        );
    }

    #[test]
    fn bootstrapped_kb_resolves_the_canonical_equality_head() {
        let mut kb = KnowledgeBase::new();
        crate::kb::load::register_prelude(&mut kb);

        // The accessors return the QUALIFIED symbols, and `intern` of the short
        // name is a DIFFERENT symbol — the distinction the deleted fallback
        // erased, and the reason a bare `intern("eq")` found none of the loaded
        // `@[simp]` equations.
        let eq = kb.eq_functor();
        assert_eq!(
            Some(eq),
            kb.try_resolve_symbol("anthill.prelude.PartialEq.eq")
        );
        assert_ne!(
            eq,
            kb.intern("eq"),
            "the qualified head and a bare `eq` must stay distinct"
        );

        let unify = kb.unify_functor();
        assert_eq!(Some(unify), kb.try_resolve_symbol("anthill.kernel.unify"));
        assert_ne!(unify, kb.intern("unify"));
    }

    #[test]
    fn reify_value_chases_and_guards_var_bindings() {
        // WI-547: a bound bare `Value::Var` chases through σ (z → w → Int64(7));
        // a self-binding `s ↦ Value::Var(s)` (which `compose` can synthesize)
        // returns the var unchanged instead of recursing forever; an unbound var
        // passes through.
        use crate::eval::value::Value;
        use term::Var;
        let mut kb = KnowledgeBase::new();
        let (vz, vw, vs, vfree, seven) = {
            let z = kb.intern("z");
            let vz = kb.fresh_var(z);
            let w = kb.intern("w");
            let vw = kb.fresh_var(w);
            let s = kb.intern("s");
            let vs = kb.fresh_var(s);
            let fr = kb.intern("free");
            let vfree = kb.fresh_var(fr);
            let seven = kb.alloc(Term::Const(Literal::Int(7)));
            (vz, vw, vs, vfree, seven)
        };
        let mut subst = subst::Substitution::new();
        subst.bindings.insert(vz, Value::Var(Var::Global(vw))); // z → w
        subst.bindings.insert(vw, Value::term(seven)); // w → 7
        subst.bindings.insert(vs, Value::Var(Var::Global(vs))); // s → s (cycle)

        // z chases z → w → 7.
        match kb.reify_value(&Value::Var(Var::Global(vz)), &subst) {
            Value::Term { id: t, .. } => {
                assert!(matches!(kb.get_term(t), Term::Const(Literal::Int(7))))
            }
            other => panic!("z should chase to Int64(7), got {other:?}"),
        }
        // Self-binding terminates and returns the var.
        match kb.reify_value(&Value::Var(Var::Global(vs)), &subst) {
            Value::Var(v) => assert_eq!(v.as_global(), Some(vs)),
            other => panic!("self-binding should pass through as the var, got {other:?}"),
        }
        // Unbound var passes through.
        match kb.reify_value(&Value::Var(Var::Global(vfree)), &subst) {
            Value::Var(v) => assert_eq!(v.as_global(), Some(vfree)),
            other => panic!("unbound var should pass through, got {other:?}"),
        }
    }

    #[test]
    fn reify_sigma_applies_a_node_binding_wi691() {
        // WI-691: a query var bound to a `Value::Node` carrying inner logic vars
        // must reify to the FULLY σ-applied answer. The former `reify` non-Term
        // arm returned the Node binding RAW (`other => other`), so the inner vars
        // stayed unresolved even though σ determined them — the gap the WI-690
        // unfold (which binds a query var to a Node pattern) first exposed. The
        // fix routes a non-Term binding through `reify_value`.
        use crate::eval::value::Value;
        use term::Var;
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("pair");
        let a_vid = {
            let n = kb.intern("a");
            kb.fresh_var(n)
        };
        let v1 = {
            let n = kb.intern("v1");
            kb.fresh_var(n)
        };
        let v2 = {
            let n = kb.intern("v2");
            kb.fresh_var(n)
        };
        let a_term = kb.alloc(Term::Var(Var::Global(a_vid)));
        let one = kb.alloc(Term::Const(Literal::Int(1)));
        let two = kb.alloc(Term::Const(Literal::Int(2)));
        // A Node binding carrying inner logic vars: pair(?v1, ?v2) as a Value::Node.
        let v1t = kb.alloc(Term::Var(Var::Global(v1)));
        let v2t = kb.alloc(Term::Var(Var::Global(v2)));
        let inner = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_slice(&[v1t, v2t]),
            named_args: SmallVec::new(),
        });
        let node = node_occurrence::materialize_from_handle(&kb, inner);
        let mut subst = subst::Substitution::new();
        subst.bindings.insert(a_vid, Value::Node(node)); // ?a ↦ Node pair(?v1, ?v2)
        subst.bindings.insert(v1, Value::term(one)); // ?v1 ↦ 1
        subst.bindings.insert(v2, Value::term(two)); // ?v2 ↦ 2

        let val = kb.reify(a_term, &subst);
        // Lower whatever carrier the answer rides to its Term twin and check the
        // inner vars are resolved (before the fix these stayed `Var` leaves).
        let t = node_occurrence::value_to_term(&mut kb, &val).expect("answer lowers to a term");
        match kb.get_term(t).clone() {
            Term::Fn {
                functor, pos_args, ..
            } => {
                assert_eq!(functor, f, "functor preserved");
                assert!(
                    matches!(kb.get_term(pos_args[0]), Term::Const(Literal::Int(1))),
                    "?v1 must resolve to 1, got {:?}",
                    kb.get_term(pos_args[0]),
                );
                assert!(
                    matches!(kb.get_term(pos_args[1]), Term::Const(Literal::Int(2))),
                    "?v2 must resolve to 2, got {:?}",
                    kb.get_term(pos_args[1]),
                );
            }
            other => panic!("reify(?a) must be ground pair(1, 2), got {other:?}"),
        }
    }

    // WI-922: `assert_and_query_by_sort` lived here. Its whole subject was the
    // retired `by_sort` index (assert a fact, look it up by its sort key), so it
    // is deleted rather than ported — there is no replacement question to ask.
    // `assert_fact`'s surviving indexing is pinned by `value_fact_is_indexed_and_
    // queryable` (rules_by_functor + discrim) and `retract_removes_from_index`.
    // See the index-declaration comment for why no `rules_by_sort` replaces it.

    #[test]
    fn make_entity_term_orders_named_by_declared_field_not_interning() {
        // WI-299: `make_entity_term` must order named args by the functor's
        // DECLARED field order, not by `Symbol::index()` (interning order). We
        // intern the fields in the REVERSE of their declared order so the two
        // orders disagree; an ad-hoc `s.index()` sort would mis-order the term
        // and silently miss the loader-canonicalized pattern in the (positional)
        // discrimination matcher.
        let mut kb = KnowledgeBase::new();

        // Intern `second` BEFORE `first`, so index(second) < index(first) — the
        // OPPOSITE of the declared `[first, second]` order registered below.
        let second = kb.intern("second");
        let first = kb.intern("first");
        assert!(
            second.index() < first.index(),
            "test setup: interning order must invert declared order"
        );

        let functor = kb.intern("Pair");
        kb.register_entity_fields(functor, vec![first, second]);

        let v1 = kb.alloc(Term::Const(Literal::Int(1)));
        let v2 = kb.alloc(Term::Const(Literal::Int(2)));
        let mut named: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named.push((second, v2));
        named.push((first, v1));
        let term = kb.make_entity_term(functor, SmallVec::new(), named);

        match kb.terms.get(term) {
            Term::Fn { named_args, .. } => {
                let order: Vec<Symbol> = named_args.iter().map(|(s, _)| *s).collect();
                assert_eq!(
                    order,
                    vec![first, second],
                    "named args must follow declared field order, not interning order"
                );
            }
            other => panic!("expected Term::Fn, got {other:?}"),
        }

        // With NO registered field list, `make_entity_term` falls back to
        // interning order (anonymous shape) — preserving prior behavior.
        let anon = kb.intern("Anon");
        let mut named2: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
        named2.push((first, v1));
        named2.push((second, v2));
        let anon_term = kb.make_entity_term(anon, SmallVec::new(), named2);
        match kb.terms.get(anon_term) {
            Term::Fn { named_args, .. } => {
                let order: Vec<Symbol> = named_args.iter().map(|(s, _)| *s).collect();
                // `second` was interned first, so it sorts first under the fallback.
                assert_eq!(order, vec![second, first]);
            }
            other => panic!("expected Term::Fn, got {other:?}"),
        }
    }

    #[test]
    fn value_fact_node_head_indexes_queries_and_preserves_node_identity() {
        // WI-348 Phase B: a fact whose head carries a `Value::Node` (denoted)
        // is stored, indexed (rules_by_functor / discrim), queried back, and
        // — crucially — a variable query binds the SAME occurrence (Node identity
        // preserved through the answer via the carrier-faithful resolve).
        use crate::eval::value::Value;
        use crate::intern::Symbol;
        use crate::kb::load::register_prelude;
        use crate::span::{SourceId, SourceSpan};
        use std::rc::Rc;
        use term::Var;

        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb); // interns Type.denoted etc. for occ_head
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 10);

        let f_sym = kb.intern("op_with_denoted");
        let c_sym = kb.intern("c");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");

        // Head: f(denoted(value: Ref(c))) — the positional arg is a Node.
        let denoted_occ = kb.make_denoted_occ_ref(c_sym, span, None);
        let head = Value::Entity {
            functor: f_sym,
            pos: Rc::from(vec![Value::Node(Rc::clone(&denoted_occ))]),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };

        let rid = kb.assert_fact_value(head, sort, domain, None, ClauseLabel::Runtime);

        // Indexed by top-level functor (via the head's TermView).
        assert_eq!(kb.rules_by_functor(f_sym), vec![rid]);

        // Query f(?x): the value fact matches; ?x binds the Node by identity.
        let xv = kb.fresh_var(c_sym);
        let var_t = kb.alloc(Term::Var(Var::Global(xv)));
        let query = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_elem(var_t, 1),
            named_args: SmallVec::new(),
        });
        let results = kb.query_view(&query);
        assert_eq!(results.len(), 1, "value fact should be found by f(?x)");
        assert_eq!(results[0].0, rid);
        match results[0].1.resolve_as_value(xv) {
            Some(Value::Node(occ)) => assert!(
                Rc::ptr_eq(&occ, &denoted_occ),
                "?x must bind the SAME occurrence — Node identity preserved",
            ),
            other => panic!("?x should bind a Value::Node, got {other:?}"),
        }

        // Retract removes it from the active indexes.
        kb.retract(rid);
        assert!(
            kb.rules_by_functor(f_sym).is_empty(),
            "retracted value fact left in rules_by_functor"
        );
        assert!(
            kb.query_view(&query).is_empty(),
            "retracted value fact still queryable"
        );
    }

    #[test]
    fn value_fact_named_node_args_resolve_by_key() {
        // WI-348 Phase B (review #4): a value head with NAMED args — one a Node,
        // one a ground term — resolves each query var to the child keyed by NAME
        // (not by position), and the Node arg keeps occurrence identity. Exercises
        // the carrier-faithful `extract_value_at_path` Named arm that the
        // positional-only happy-path test never touched.
        use crate::eval::value::Value;
        use crate::intern::Symbol;
        use crate::kb::load::register_prelude;
        use crate::span::{SourceId, SourceSpan};
        use std::rc::Rc;
        use term::Var;

        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 10);

        let f_sym = kb.intern("op_named");
        let c_sym = kb.intern("c");
        // `alpha` interned before `beta` → canonical (Symbol-index) order [alpha, beta].
        let alpha = kb.intern("alpha");
        let beta = kb.intern("beta");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");

        let denoted_occ = kb.make_denoted_occ_ref(c_sym, span, None);
        let beta_t = kb.alloc(Term::Const(Literal::Int(7)));
        let head = Value::Entity {
            functor: f_sym,
            pos: Rc::from(Vec::<Value>::new()),
            named: {
                let n: Vec<(Symbol, Value)> = vec![
                    (alpha, Value::Node(Rc::clone(&denoted_occ))),
                    (beta, Value::term(beta_t)),
                ];
                Rc::from(n)
            },
        };

        let rid = kb.assert_fact_value(head, sort, domain, None, ClauseLabel::Runtime);

        // Query f(alpha: ?x, beta: ?y).
        let xv = kb.fresh_var(c_sym);
        let yv = kb.fresh_var(c_sym);
        let xt = kb.alloc(Term::Var(Var::Global(xv)));
        let yt = kb.alloc(Term::Var(Var::Global(yv)));
        let query = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(alpha, xt), (beta, yt)]),
        });
        let results = kb.query_view(&query);
        assert_eq!(results.len(), 1, "named-arg value fact should be found");
        assert_eq!(results[0].0, rid);

        // alpha → the Node (by key); beta → the Int term (by key).
        match results[0].1.resolve_as_value(xv) {
            Some(Value::Node(occ)) => assert!(
                Rc::ptr_eq(&occ, &denoted_occ),
                "alpha must bind the SAME occurrence",
            ),
            other => panic!("alpha should bind the Node, got {other:?}"),
        }
        assert_eq!(
            results[0].1.resolve_as_value(yv).map(|v| v.expect_term()),
            Some(beta_t),
            "beta must bind its ground term by key, not by position",
        );
    }

    #[test]
    fn value_fact_full_resolver_search_binds_node_as_value() {
        // WI-348: drive a value-fact head through the FULL SLD resolver
        // (`kb.resolve`, not just `kb.query` — so it exercises the resolver's
        // per-candidate triage, the path `is_equation` sits on) and confirm the
        // answer binds the query var to the Node *as a `Value`*, occurrence
        // identity intact. The substitution result is carrier-agnostic — a
        // `Value`, NOT a `TermId`: materializing the Node to a term would be lossy
        // and is never needed (consumers read the binding via `resolve_as_value`).
        use crate::eval::value::Value;
        use crate::intern::Symbol;
        use crate::kb::load::register_prelude;
        use crate::span::{SourceId, SourceSpan};
        use std::rc::Rc;
        use term::Var;

        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 10);

        let f_sym = kb.intern("vf");
        let c_sym = kb.intern("c");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");

        // Value fact: vf(Node(denoted(c))) — a Node-carrying head.
        let denoted_occ = kb.make_denoted_occ_ref(c_sym, span, None);
        let head = Value::Entity {
            functor: f_sym,
            pos: Rc::from(vec![Value::Node(Rc::clone(&denoted_occ))]),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };
        kb.assert_fact_value(head, sort, domain, None, ClauseLabel::Runtime);

        // SEARCH via the full resolver (not `kb.query`): vf(?x).
        let xv = kb.fresh_var(c_sym);
        let xt = kb.alloc(Term::Var(Var::Global(xv)));
        let goal = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let config = resolve::ResolveConfig {
            max_solutions: 4,
            ..resolve::ResolveConfig::default()
        };
        let solutions = kb.resolve(&[goal], &config);
        assert_eq!(
            solutions.len(),
            1,
            "the value fact must be found by the full resolver"
        );

        // ?x binds the Node *as a Value*, identity preserved through the answer
        // substitution — the carrier-agnostic substitution result.
        match solutions[0].subst.resolve_as_value(xv) {
            Some(Value::Node(occ)) => assert!(
                Rc::ptr_eq(&occ, &denoted_occ),
                "?x must bind the SAME occurrence through the full resolver",
            ),
            other => panic!("?x should bind the Node through resolve, got {other:?}"),
        }

        // WI-348: `reify` is now carrier-agnostic — reading the answer binding
        // through it preserves the Node identity (the former `TermId`-only reify
        // SILENTLY dropped it, leaving `?x` unbound: this is the gap this test
        // now closes). The bare var reifies to the Node itself; the whole goal
        // `vf(?x)` reifies to a `Value::Entity` carrying that same Node in its
        // child slot (the `Fn`-with-a-non-`Term`-child carrier).
        let subst = solutions[0].subst.clone();
        match kb.reify(xt, &subst) {
            Value::Node(occ) => assert!(
                Rc::ptr_eq(&occ, &denoted_occ),
                "reify(?x) must yield the SAME occurrence, identity intact",
            ),
            other => panic!("reify(?x) should yield the Node, got {other:?}"),
        }
        match kb.reify(goal, &subst) {
            Value::Entity {
                functor,
                pos,
                named,
                ..
            } => {
                assert_eq!(functor, f_sym, "reify(vf(?x)) keeps the functor");
                assert!(named.is_empty(), "vf has no named args");
                match &pos[..] {
                    [Value::Node(occ)] => assert!(
                        Rc::ptr_eq(occ, &denoted_occ),
                        "reify(vf(?x)) must carry the SAME occurrence in its child slot",
                    ),
                    other => panic!("reify(vf(?x)) pos should be [Node], got {other:?}"),
                }
            }
            other => panic!("reify(vf(?x)) should be a Value::Entity, got {other:?}"),
        }
    }

    #[test]
    fn value_fact_dedup_keeps_distinct_node_answers() {
        // WI-348: the answer-dedup now keys on a carrier-agnostic structural
        // fingerprint (`goal_fingerprint`) instead of a materialized
        // `TermId`. Two solutions that bind the query var to
        // STRUCTURALLY-DISTINCT `Value::Node` answers must therefore stay
        // distinct — the former key dropped the Node to the bare var, collapsing
        // both to one key and silently losing a genuine answer.
        use crate::eval::value::Value;
        use crate::intern::Symbol;
        use crate::kb::load::register_prelude;
        use crate::span::{SourceId, SourceSpan};
        use std::rc::Rc;
        use term::Var;

        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb); // interns the `denoted` field key `value`
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 10);

        let f_sym = kb.intern("vf");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");

        // Two value facts with structurally-distinct Node heads:
        // vf(denoted(c1)), vf(denoted(c2)).
        for name in ["c1", "c2"] {
            let c = kb.intern(name);
            let occ = kb.make_denoted_occ_ref(c, span, None);
            let head = Value::Entity {
                functor: f_sym,
                pos: Rc::from(vec![Value::Node(occ)]),
                named: Rc::from(Vec::<(Symbol, Value)>::new()),
            };
            kb.assert_fact_value(head, sort, domain, None, ClauseLabel::Runtime);
        }

        // Query vf(?x): both facts match, two distinct Node answers.
        let xv = kb.fresh_var(f_sym);
        let xt = kb.alloc(Term::Var(Var::Global(xv)));
        let goal = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let config = resolve::ResolveConfig {
            max_solutions: 8,
            ..resolve::ResolveConfig::default()
        };
        let solutions = kb.resolve(&[goal], &config);

        // The dedup fingerprints the Node structure, so it keeps both — it does
        // NOT collapse them to one var key (the pre-WI-348 materialize-to-`TermId` bug).
        assert_eq!(
            solutions.len(),
            2,
            "distinct Node answers must NOT be deduped to one"
        );

        let nodes: Vec<_> = solutions
            .iter()
            .filter_map(|s| match s.subst.resolve_as_value(xv) {
                Some(Value::Node(occ)) => Some(Rc::clone(occ)),
                _ => None,
            })
            .collect();
        assert_eq!(nodes.len(), 2, "both answers bind ?x to a Node");
        assert!(
            !Rc::ptr_eq(&nodes[0], &nodes[1]),
            "the two Node answers are distinct occurrences, kept distinct by the structural key",
        );
    }

    #[test]
    fn wi472_node_head_fact_dedup() {
        // WI-472: two structurally-identical Node/Entity-headed ground facts must
        // dedup to ONE RuleEntry via the derived key — closing the WI-348
        // Node-head fact-dedup-miss (where both inserted). WI-815 changed WHAT that
        // key is (a `GoalKey` fingerprint, not a materialized `TermId`); this test
        // is unchanged, and is the port's control that dedup still happens.
        // Also checks a distinct structure stays distinct and assert/retract/
        // re-assert behaves.
        use crate::eval::value::Value;
        use crate::intern::Symbol;
        use crate::kb::load::register_prelude;
        use crate::span::{SourceId, SourceSpan};
        use std::rc::Rc;

        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb); // interns the `denoted` field key `value`
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 10);

        let f_sym = kb.intern("vf");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");

        // Build an Entity head `vf(denoted(c))`. The child occurrence is a FRESH
        // `Rc` each call (verified below), so two same-name heads are Rc-distinct
        // but structurally identical — the case that dedup must collapse.
        let entity_head = |kb: &mut KnowledgeBase, name: &str| {
            let c = kb.intern(name);
            let occ = kb.make_denoted_occ_ref(c, span, None);
            Value::Entity {
                functor: f_sym,
                pos: Rc::from(vec![Value::Node(occ)]),
                named: Rc::from(Vec::<(Symbol, Value)>::new()),
            }
        };

        // (1) Two identical Entity heads dedup to one RuleId (the fix): pre-WI-472
        //     this inserted two entries.
        let h1a = entity_head(&mut kb, "c1");
        let h1b = entity_head(&mut kb, "c1");
        if let (Value::Entity { pos: p1, .. }, Value::Entity { pos: p2, .. }) = (&h1a, &h1b) {
            if let (Value::Node(o1), Value::Node(o2)) = (&p1[0], &p2[0]) {
                assert!(
                    !Rc::ptr_eq(o1, o2),
                    "the two child occurrences are distinct Rc allocations"
                );
            }
        }
        let r1 = kb.assert_fact_value(h1a, sort, domain, None, ClauseLabel::Runtime);
        let r2 = kb.assert_fact_value(h1b, sort, domain, None, ClauseLabel::Runtime);
        assert_eq!(
            r1, r2,
            "structurally-identical Entity heads must dedup to one RuleEntry"
        );

        // (2) A structurally-distinct head gets its own RuleId (no over-dedup) —
        //     the invariant `value_fact_dedup_keeps_distinct_node_answers` guards
        //     at the query level, here at the RuleId level.
        let h2 = entity_head(&mut kb, "c2");
        let r3 = kb.assert_fact_value(h2, sort, domain, None, ClauseLabel::Runtime);
        assert_ne!(r1, r3, "a structurally-distinct Entity head must NOT dedup");

        // (3) assert / retract / re-assert. After retract the dedup entry is removed
        //     (rid-guarded), so a re-assert of the same structure allocates a FRESH
        //     RuleId (mirrors the Term-head re-assert-after-retract behavior)…
        kb.retract(r1);
        let h3 = entity_head(&mut kb, "c1");
        let r4 = kb.assert_fact_value(h3, sort, domain, None, ClauseLabel::Runtime);
        assert_ne!(
            r1, r4,
            "re-assert after retract allocates a fresh RuleEntry"
        );
        // …and re-asserting that revived head once more dedups to it.
        let h4 = entity_head(&mut kb, "c1");
        let r5 = kb.assert_fact_value(h4, sort, domain, None, ClauseLabel::Runtime);
        assert_eq!(r4, r5, "re-assert after revival dedups to the live RuleId");

        // (4) A BARE `Node` head (a `denoted(c)` directly, no Entity wrapper) dedups
        //     too — pre-WI-815 through `cached_term`'s per-occurrence memo, now
        //     through the same `GoalKey` walk the `Entity` arm uses.
        let c = kb.intern("bare");
        let n1 = Value::Node(kb.make_denoted_occ_ref(c, span, None));
        let n2 = Value::Node(kb.make_denoted_occ_ref(c, span, None));
        let sort2 = ClauseKind::Fact;
        let b1 = kb.assert_fact_value(n1, sort2, domain, None, ClauseLabel::Runtime);
        let b2 = kb.assert_fact_value(n2, sort2, domain, None, ClauseLabel::Runtime);
        assert_eq!(b1, b2, "structurally-identical bare Node heads dedup");
    }

    /// `functor(<n>)` as a value head, in the two shapes WI-815's lossy-key tests
    /// compare: `opaque = false` gives the head an `Int(n)` occurrence child,
    /// `opaque = true` gives it a `Value::OpRef` naming a per-`n` symbol — a
    /// NATIVE CARRIER, which views as the payload-free `ViewHead::Opaque`.
    ///
    /// ONE builder for both so the carrier swap is provably the ONLY difference
    /// between subject and control. Two hand-written fixtures could drift on
    /// functor arity, named args or child span, and the tests' whole claim is that
    /// nothing else differs.
    ///
    /// WI-1014 RE-POINTED THIS. The opaque subject used to be `Expr::SetLit`,
    /// which was opaque BY OMISSION — `occ_head` simply had no arm for it — and
    /// WI-1014 gave it one, so a set literal now decomposes and these two tests
    /// would have started failing at their central assert. That is the right
    /// failure mode and the wrong subject: a test about what happens to a
    /// payload-free key must not rest on a form that was only waiting for someone
    /// to write its arm.
    ///
    /// THE FIRST REPLACEMENT WAS `Value::OpRef`, AND IT WAS THE SAME MISTAKE —
    /// recorded rather than quietly swapped, because the reasoning is the point.
    /// It was justified as "a native carrier, not structural data, the same
    /// reason `Stream` / `Map` / `Cell` are". But an `OpRef` is not a handle: it
    /// is `{op: Symbol, dict, named}`, a PURE VALUE carrying a symbol. MEASURED:
    /// `views_structurally_equal` on one `OpRef` against ITSELF is `false`, and
    /// two `OpRef`s naming DIFFERENT ops share one `goal_fingerprint` — the exact
    /// pair of symptoms that made `SetLit` the wrong subject. It was opaque by
    /// omission too, and WI-1019 gave it a structural head, so it would ALSO have
    /// started failing here had it stayed the subject.
    ///
    /// `Value::FactRef` is the subject that actually qualifies, and the argument
    /// is the type's OWN CONTRACT rather than a claim about its carrier: it is a
    /// "KB-session-scoped locator" whose doc says it "never exposes a resident
    /// `RuleId`". A structural view would have to expose exactly what the type
    /// promises not to, so no future arm can decompose it without changing what
    /// `FactRef` IS. Two distinct rows are two distinct values a payload-free
    /// head cannot tell apart, which is the hazard these tests are about.
    ///
    /// WI-1019 CONFIRMED THAT CHOICE by asking the question generally: what a
    /// reference is spelled IN is what decides. An `OpRef` names its target with a
    /// `Symbol`, which has a `Value` carrier and means the same to every reader;
    /// a `FactRef` locates its row by a private slot index with no `Value` carrier
    /// at all. So this subject is opaque by NATURE, not by omission — the property
    /// these tests need and the one `SetLit` and `OpRef` both lacked.
    fn wi815_head(
        kb: &mut KnowledgeBase,
        functor: Symbol,
        n: i64,
        opaque: bool,
    ) -> crate::eval::value::Value {
        use crate::kb::node_occurrence::{Expr, NodeOccurrence};
        use crate::kb::term::Literal;
        use crate::span::{SourceId, SourceSpan};
        let child = if opaque {
            // Distinct row per `n`: the two subjects differ in a way that is REAL
            // and that an `Opaque` head cannot report — which is the hazard.
            crate::eval::value::Value::FactRef(crate::kb::extent::FactRef::resident(
                RuleId::from_raw(n as u32),
            ))
        } else {
            let span = SourceSpan::new(SourceId::from_raw(0), 0, 10);
            crate::eval::value::Value::Node(NodeOccurrence::new_expr(
                Expr::Const(Literal::Int(n)),
                span,
                None,
            ))
        };
        crate::eval::value::Value::Entity {
            functor,
            pos: Rc::from(vec![child]),
            named: Rc::from(Vec::<(Symbol, crate::eval::value::Value)>::new()),
        }
    }

    /// A `FactRef` is an IDENTITY, not a shape: equal to itself, distinguishing
    /// two rows, and presenting no structure at all.
    ///
    /// WI-1019 REPLACED an `OpRef` test here. That one pinned WI-1014's stopgap,
    /// which existed because an `OpRef` measured as not equal to ITSELF — but the
    /// missing thing was a SHAPE, not an equality: an `OpRef` is two symbols and a
    /// dictionary, all three already `Value`-carried, so it now views structurally
    /// and never reaches the `(Opaque, Opaque)` arm. Its claims moved to
    /// `wi1019_native_carrier_view_test`, which needs a loaded KB to resolve the
    /// declared sort; a `FactRef` needs no symbols precisely BECAUSE it presents
    /// nothing, which is why this half stays a bare-KB unit test.
    ///
    /// The `FactRef` line the old test carried — "STILL not equal to itself" —
    /// was a pinned DEFECT. It is now a pinned property, and the difference is
    /// that `FactRef` is opaque BY NATURE rather than by omission: it locates its
    /// row by a private slot index (`RuleId` / `RowKey`) with no `Value` carrier,
    /// so there is nothing to present (proposal 005).
    ///
    /// CONTROL, MEASURED by deleting the `(Opaque, Opaque)` arm in
    /// `views_structurally_equal`: the equal-to-itself assert fails. The `!…`
    /// asserts pass either way BY DESIGN — without the arm everything is unequal
    /// — so only the positive case distinguishes the fix, and the negatives are
    /// what stop it from being "return true". The key assert fails if `Opaque`
    /// ever becomes payload-bearing, which is what would silently start deduping
    /// two distinct rows onto one key (WI-815).
    #[test]
    fn a_factref_is_an_identity_not_a_shape() {
        use crate::eval::value::Value;
        use term_view::{TermView, ViewHead};
        let kb = KnowledgeBase::new();
        let fr = |n: u32| Value::FactRef(crate::kb::extent::FactRef::resident(RuleId::from_raw(n)));

        assert!(
            matches!(fr(1).head(&kb), ViewHead::Opaque),
            "a FactRef presents no structure",
        );
        assert!(
            term_view::views_structurally_equal(&kb, &fr(1), &fr(1)),
            "a row reference is equal to itself",
        );
        assert!(
            !term_view::views_structurally_equal(&kb, &fr(1), &fr(2)),
            "and two distinct rows are not equal",
        );
        assert!(
            !term_view::goal_fingerprint(&kb, &fr(1), &crate::kb::subst::Substitution::new())
                .is_opaque_free(),
            "its key stays coarse, so fact dedup DECLINES it rather than merging \
             two rows — the coarseness is the safety, not a defect",
        );
    }

    /// WI-815 — A LOSSY KEY MUST DEGRADE TO NO DEDUP, NEVER COLLAPSE DISTINCT
    /// HEADS. Fact dedup drops the duplicate (returns the existing `RuleId`), so a
    /// key two DIFFERENT facts share does not merely lose precision — it silently
    /// discards one of them. This drives the guard at the key, which is where it
    /// lives; `wi815_an_opaque_bearing_head_cannot_be_stored_at_all` records why
    /// it cannot be driven one level up, at the fact.
    ///
    /// The subject is an `Opaque`-bearing head, so `f(setlit[1])` and
    /// `f(setlit[2])` produce the SAME `GoalKey`. That equality is ASSERTED below
    /// rather than assumed — it IS the hazard, and without it the test measures
    /// nothing.
    ///
    /// WHAT FAILS IF THE GUARD IS BACKED OUT — MEASURED, by deleting the
    /// `is_opaque_free()` filter from `value_fact_dedup_key` and re-running the
    /// workspace: this test fails (the key comes back `Some`, and the two heads
    /// then share it), and it is the ONLY one of 4140 that does. Nothing else drove the
    /// filter, which is why it is here — the same gap WI-1010's
    /// `an_unrunnable_own_member_is_not_a_supplier` was written to close.
    ///
    /// WHAT THIS IS A CONTROL FOR: the GUARD, not the port off `cached_term`. The
    /// port's controls are `wi472_node_head_fact_dedup` (dedup still happens, and
    /// part 3 here) and the compile itself.
    ///
    /// AND A CLAIM THIS COMMENT USED TO MAKE, WHICH WAS FALSE — corrected because it
    /// misdescribes the pre-change behaviour of this very fixture. It said an
    /// `Opaque`-bearing head "got no key before WI-815 either, because `value_to_term`
    /// returned `Err` on an opaque child". `value_to_term`'s `Value::Node` arm is
    /// `Ok(occurrence_to_term(..))` and cannot return `Err`; and WI-559 gave
    /// `Expr::SetLit` a real reifier, so this fixture's head had a VALID, injective
    /// key before the change and deduped correctly. After it, the head is `Opaque`
    /// and gets none. Both store two facts, so the test passes either way — but for
    /// opposite reasons, and "dedup behaviour unchanged, key for key" has this
    /// exception, which a hit-counting instrument could not see. WI-1014 re-points
    /// this fixture at a subject that is opaque BY NATURE.
    ///
    /// WHY THE GUARD IS THE WHOLE KEY AND NOT THE ROOT. The old check was
    /// `matches!(root, Term::Bottom)`, and it was asymmetric: for a BARE `Node`
    /// head `occ_build_fn` propagates a non-goal child with `?`, so the root really
    /// did become `Bottom` — but `value_to_term`'s `Value::Node` arm calls
    /// `occurrence_to_term`, which maps such a child to `Term::Bottom` WITHOUT
    /// propagating, so `Entity{f, [Node(<non-goal>)]}` lowered to `Fn{f, [Bottom]}`
    /// whose root is a `Fn` — and the guard passed it. Scanning the token sequence
    /// removes the asymmetry, and removes it in RELEASE, where the old path's
    /// `debug_assert!(false)` did nothing.
    #[test]
    fn wi815_a_lossy_key_degrades_to_no_dedup() {
        let mut kb = KnowledgeBase::new();
        crate::kb::load::register_prelude(&mut kb);
        let f_sym = kb.intern("vf815");
        let domain = kb.intern("test");
        let kind = ClauseKind::Fact;

        // (1) THE HAZARD, asserted: two DISTINCT heads share one fingerprint,
        //     because the token standing for their differing child is payload-free.
        let sigma = subst::Substitution::new();
        let h1 = wi815_head(&mut kb, f_sym, 1, true);
        let h2 = wi815_head(&mut kb, f_sym, 2, true);
        let k1 = term_view::goal_fingerprint(&kb, &h1, &sigma);
        let k2 = term_view::goal_fingerprint(&kb, &h2, &sigma);
        assert_eq!(
            k1, k2,
            "an Opaque child erases the difference — this is the hazard"
        );
        assert!(
            !k1.is_opaque_free(),
            "so the key is lossy and must not be used"
        );

        // (2) THE GUARD: `value_fact_dedup_key` therefore answers `None` for both,
        //     which is what keeps the shared key from ever reaching the index.
        assert!(
            kb.value_fact_dedup_key(&h1).is_none() && kb.value_fact_dedup_key(&h2).is_none(),
            "a lossy key must degrade to no-dedup",
        );

        // (3) THE OTHER SIDE OF THE SAME RULE — the guard must not swallow heads it
        //     CAN key, and the port must still dedup. Same builder, `opaque = false`,
        //     so the SetLit wrapper is the only difference between (1)/(2) and this:
        //     an identical pair collapses to one entry and a distinct one does not,
        //     which is what makes "reject Opaque" different from "reject everything
        //     with a child". Without this, deleting the dedup entirely would satisfy
        //     (2) just as well.
        let g_sym = kb.intern("vg815");
        assert!(
            {
                let h = wi815_head(&mut kb, g_sym, 1, false);
                kb.value_fact_dedup_key(&h).is_some()
            },
            "the same head keys fine once its child is payload-bearing",
        );
        let hg1 = wi815_head(&mut kb, g_sym, 1, false);
        let hg1b = wi815_head(&mut kb, g_sym, 1, false);
        let hg2 = wi815_head(&mut kb, g_sym, 2, false);
        let p1 = kb.assert_fact_value(hg1, kind, domain, None, ClauseLabel::Runtime);
        let p2 = kb.assert_fact_value(hg1b, kind, domain, None, ClauseLabel::Runtime);
        let p3 = kb.assert_fact_value(hg2, kind, domain, None, ClauseLabel::Runtime);
        assert_eq!(p1, p2, "identical keyable heads still dedup");
        assert_ne!(p1, p3, "and distinct ones still do not");
    }

    /// WI-815 — A NAMED TUPLE'S COMPONENT ORDER IS ITS IDENTITY, and the dedup key
    /// must not sort it away. REGRESSION TEST: WI-815 shipped this defect and a
    /// review caught it by DRIVING; it is fixed at `fingerprint_into`.
    ///
    /// The old key ran `value_to_term` -> `canonicalize_record_named_args`, which
    /// deliberately EXEMPTS an ORDERED PRODUCT (`is_ordered_product_functor`,
    /// i.e. `anthill.reflect.TupleLiteral`) because "a tuple's component source
    /// order IS its identity" (WI-788). `fingerprint_into` sorted unconditionally,
    /// so two DIFFERENT tuples produced ONE `GoalKey` — and fact dedup DROPS the
    /// duplicate, so the second tuple was silently discarded.
    ///
    /// WHAT FAILS IF THE FIX IS BACKED OUT — MEASURED, not predicted: remove the
    /// `ordered_product` guard from `fingerprint_into` and part (1) fails with both
    /// asserts (equal keys, and `assert_fact_value` returning the SAME RuleId for
    /// two distinct tuples). Remove the duplicate-label guard and part (2) fails
    /// the same way.
    ///
    /// WHY THE CORPUS DID NOT CATCH IT, recorded because the delivery claimed
    /// "dedup behaviour unchanged, key for key" on an instrument that could not see
    /// this: the instrumentation COUNTED keys and hits, and no `TupleLiteral`-headed
    /// value fact exists in the tree (0 of 103451). A hit count cannot detect a key
    /// that is wrong in a population of size zero — only driving the shape can.
    #[test]
    fn wi815_a_named_tuples_component_order_is_its_identity() {
        use crate::eval::value::Value;

        let mut kb = KnowledgeBase::new();
        crate::kb::load::register_prelude(&mut kb);
        let tl = kb.resolve_symbol(dt::qualified(dt::TUPLE_LITERAL));
        let domain = kb.intern("test");
        let kind = ClauseKind::Fact;
        let sigma = subst::Substitution::new();
        let lit = |kb: &mut KnowledgeBase, n: i64| Value::Term {
            id: kb.alloc(Term::Const(crate::kb::term::Literal::Int(n))),
        };

        // (1) ORDER. `(x: 1, y: 2)` and `(y: 2, x: 1)` are two different tuples.
        let (x, y) = (kb.intern("xcomp"), kb.intern("ycomp"));
        let (one, two) = (lit(&mut kb, 1), lit(&mut kb, 2));
        let tuple = |named: Vec<(Symbol, Value)>| Value::Entity {
            functor: tl,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(named),
        };
        let h1 = tuple(vec![(x, one.clone()), (y, two.clone())]);
        let h2 = tuple(vec![(y, two.clone()), (x, one.clone())]);
        assert_ne!(
            term_view::goal_fingerprint(&kb, &h1, &sigma),
            term_view::goal_fingerprint(&kb, &h2, &sigma),
            "component order is identity for an ordered product — the keys must differ",
        );
        let r1 = kb.assert_fact_value(h1, kind, domain, None, ClauseLabel::Runtime);
        let r2 = kb.assert_fact_value(h2, kind, domain, None, ClauseLabel::Runtime);
        assert_ne!(r1, r2, "two distinct tuples must stay TWO facts, not one");

        // …while a NON-ordered-product functor still sorts, so the two carriers of
        // one record agree. This is the control that the guard is scoped to ordered
        // products and did not simply disable sorting.
        let rec = kb.intern("wi815rec");
        let a = Value::Entity {
            functor: rec,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(vec![(x, one.clone()), (y, two.clone())]),
        };
        let b = Value::Entity {
            functor: rec,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(vec![(y, two.clone()), (x, one.clone())]),
        };
        assert_eq!(
            term_view::goal_fingerprint(&kb, &a, &sigma),
            term_view::goal_fingerprint(&kb, &b, &sigma),
            "an ordinary record still canonicalizes, so field order is NOT identity",
        );

        // (2) DUPLICATE LABEL. `named_arg` resolves by symbol and returns the FIRST
        //     match, so a repeated label makes the second component unreadable. The
        //     key must degrade rather than conflate; producers refuse duplicates
        //     (WI-805/808/809), but this primitive must not rely on that.
        let d = kb.intern("dupx");
        let three = lit(&mut kb, 3);
        let g1 = tuple(vec![(d, one.clone()), (d, two.clone())]);
        let g2 = tuple(vec![(d, one.clone()), (d, three.clone())]);
        let kg1 = term_view::goal_fingerprint(&kb, &g1, &sigma);
        assert!(
            !kg1.is_opaque_free(),
            "a repeated label makes the key unusable"
        );
        let q1 = kb.assert_fact_value(g1, kind, domain, None, ClauseLabel::Runtime);
        let q2 = kb.assert_fact_value(g2, kind, domain, None, ClauseLabel::Runtime);
        assert_ne!(
            q1, q2,
            "duplicate-label heads must not collapse into one fact"
        );

        // (3) A NATIVE TUPLE. `Value::Unit` and an EMPTY `Value::Tuple` are one value,
        //     `()`, and read as its rule twin `TupleLiteral()` (WI-20261011-7G99A): one
        //     key, under a named functor, so dedup keys them as one fact. A tuple of
        //     components keys as its `TupleLiteral` twin, its order kept.
        let unit_key = term_view::goal_fingerprint(&kb, &Value::Unit, &sigma);
        let empty_tuple = Value::Tuple {
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };
        assert_eq!(
            unit_key,
            term_view::goal_fingerprint(&kb, &empty_tuple, &sigma),
            "Unit and an empty Tuple are one value",
        );
        assert!(
            kb.value_fact_dedup_key(&Value::Unit).is_some()
                && kb.value_fact_dedup_key(&empty_tuple).is_some(),
            "and it keys under the tuple's functor",
        );
        let native = |named: Vec<(Symbol, Value)>| Value::Tuple {
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(named),
        };
        let n1 = native(vec![(x, one.clone()), (y, two.clone())]);
        let n2 = native(vec![(y, two.clone()), (x, one.clone())]);
        assert_eq!(
            term_view::goal_fingerprint(&kb, &n1, &sigma),
            term_view::goal_fingerprint(&kb, &tuple(vec![(x, one.clone()), (y, two.clone())]), &sigma),
            "a native tuple keys as its `TupleLiteral` twin",
        );
        assert_ne!(
            term_view::goal_fingerprint(&kb, &n1, &sigma),
            term_view::goal_fingerprint(&kb, &n2, &sigma),
            "and its component order is its identity",
        );
    }

    /// WI-815 — A HEAD THAT PROMISES N NAMED CHILDREN AND SUPPLIES FEWER MUST NOT
    /// KEY. The named twin of `pos_arg`'s `None` guard, driven on the live case.
    ///
    /// `type_node_head` returns a HARDCODED `named_arity` per form (`ExprCarried`
    /// → 2, `Arrow` → 4), while `type_node_keys` is
    /// `short_keys.iter().filter_map(|k| kb.lookup_symbol(k))` — it comes up SHORT
    /// whenever one of those names is not interned. That is not hypothetical: it is
    /// the state of an ORDINARY `register_prelude` KB, MEASURED — the qualified
    /// `anthill.prelude.TypeExtractor.ExprCarried` resolves (so the head really does
    /// announce arity 2) and `value` is interned, but `member` is NOT. So the key
    /// list holds ONE key for a head promising TWO, and two `ExprCarried` types
    /// differing only in `member` fingerprinted IDENTICALLY with nothing marking the
    /// loss — and the same head keys differently before and after that name is
    /// interned, making identity LOAD-ORDER-DEPENDENT.
    ///
    /// WHAT FAILS IF BACKED OUT — MEASURED, by deleting the
    /// `keys.len() != named_arity` guard and re-running: the `is_opaque_free` assert
    /// fails, because the short key list then yields a perfectly usable key for two
    /// types the view cannot tell apart, and fact dedup would drop one of them.
    ///
    /// Found by `/code-review` on the WI-815 follow-up, in the same family as the
    /// ordered-product and duplicate-label holes.
    #[test]
    fn wi815_a_short_named_key_list_cannot_key() {
        use crate::eval::value::Value;
        use crate::kb::node_occurrence::{NodeOccurrence, TypeChild, TypeNode};
        use crate::span::{SourceId, SourceSpan};

        let mut kb = KnowledgeBase::new();
        crate::kb::load::register_prelude(&mut kb);
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 4);

        // THE PRECONDITION, asserted rather than assumed — this test measures
        // nothing if the KB happens to intern both names.
        assert!(
            kb.try_resolve_symbol("anthill.prelude.TypeExtractor.ExprCarried")
                .is_some(),
            "the head must really announce a functor with arity 2",
        );
        assert!(kb.lookup_symbol("value").is_some(), "`value` is interned");
        assert!(
            kb.lookup_symbol("member").is_none(),
            "`member` is NOT — this asymmetry is the whole subject",
        );

        let carried = |kb: &mut KnowledgeBase, member: &str| {
            let v = kb.intern("shared_value");
            let m = kb.intern(member);
            Value::Node(NodeOccurrence::new_type(
                TypeNode::ExprCarried {
                    value: TypeChild::Interned(kb.alloc(Term::Ident(v))),
                    member: TypeChild::Interned(kb.alloc(Term::Ident(m))),
                },
                span,
                None,
            ))
        };
        let a = carried(&mut kb, "alpha_member");
        let b = carried(&mut kb, "beta_member");
        let sigma = subst::Substitution::new();
        let ka = term_view::goal_fingerprint(&kb, &a, &sigma);

        // THE HAZARD: the view cannot distinguish them, because the key it names
        // `member` by was never emitted.
        assert_eq!(
            ka,
            term_view::goal_fingerprint(&kb, &b, &sigma),
            "differing only in `member`, these share one key — the hazard",
        );
        // THE GUARD: so the key must not be usable.
        assert!(
            !ka.is_opaque_free(),
            "a head promising more named children than the view supplies must degrade",
        );
        assert!(
            kb.value_fact_dedup_key(&a).is_none(),
            "and fact dedup must refuse it"
        );
    }

    /// WI-815 — ONE OCCURRENCE, THREE CARRIERS, ONE KEY. A `Spliced` leaf carries a
    /// `Value`, and every `TermView` impl that can reach an occurrence must view
    /// through to it.
    ///
    /// `occ_head` delegates to the carried value internally, so the HEAD announced
    /// the value's functor and arity from every carrier. The CHILD readers did not:
    /// only the `Rc<NodeOccurrence>` impl checked `spliced_value`, while
    /// `Value::Node(occ)` and `ViewItem::Node(occ)` went straight to the `occ_*`
    /// helpers — which return OCCURRENCE children, and a `Spliced` leaf has none. So
    /// one occurrence answered differently depending on which carrier reached it: a
    /// head promising one child, and no child supplied.
    ///
    /// That is the WI-425 cross-carrier miss — a WRONG ANSWER, not a precision loss
    /// — and WI-815 made it load-bearing by keying fact dedup on the same walk.
    /// Found by `/code-review`; fixed by moving the delegation into shared
    /// `occ_view_*` owners all three impls call, so a carrier cannot forget.
    ///
    /// WHAT FAILS IF BACKED OUT — MEASURED: revert `Value::Node`'s arms to the bare
    /// `occ_*` helpers and part (1) fails (the two carriers disagree) and part (2)
    /// fails (two distinct spliced values collapse to one key).
    #[test]
    fn wi815_a_spliced_occurrence_keys_the_same_through_every_carrier() {
        use crate::eval::value::Value;
        use crate::kb::node_occurrence::{Expr, NodeOccurrence};
        use crate::span::{SourceId, SourceSpan};

        let mut kb = KnowledgeBase::new();
        crate::kb::load::register_prelude(&mut kb);
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 4);
        let g = kb.intern("wi815spliced");
        let sigma = subst::Substitution::new();

        let spliced = |kb: &mut KnowledgeBase, n: i64| {
            let lit = kb.alloc(Term::Const(crate::kb::term::Literal::Int(n)));
            let carried = Value::Entity {
                functor: g,
                pos: Rc::from(vec![Value::Term { id: lit }]),
                named: Rc::from(Vec::<(Symbol, Value)>::new()),
            };
            NodeOccurrence::new_expr(Expr::Spliced(carried), span, None)
        };
        let o1 = spliced(&mut kb, 1);
        let o2 = spliced(&mut kb, 2);

        // (1) THE SAME occurrence, read through the occurrence carrier and through
        //     `Value::Node`, must produce the SAME key.
        let via_occ = term_view::goal_fingerprint(&kb, &o1, &sigma);
        let via_value = term_view::goal_fingerprint(&kb, &Value::Node(Rc::clone(&o1)), &sigma);
        assert_eq!(
            via_occ, via_value,
            "an occurrence must key identically whichever carrier reaches it (WI-425)",
        );

        // (2) …and the key must still SEE the carried value, so two different
        //     splices stay different. Without the delegation both keyed as a bare
        //     head with no children.
        assert_ne!(
            via_value,
            term_view::goal_fingerprint(&kb, &Value::Node(Rc::clone(&o2)), &sigma),
            "distinct carried values must not collapse to one key",
        );

        // (3) and the key is usable — the delegation supplies the child the head
        //     promised, so the arity guard does not have to degrade it.
        assert!(
            via_value.is_opaque_free(),
            "a spliced occurrence with its child supplied keys cleanly",
        );
    }

    /// A `Value::SymbolRef` is INDISTINGUISHABLE from its `Term::Ref` twin —
    /// the whole claim the variant rests on, driven at each level that could
    /// disagree rather than asserted.
    ///
    /// CONTROL — which assertion fails when which piece is backed out, MEASURED
    /// by removing each:
    ///  - (1) fails if `Value::head`'s `SymbolRef` arm goes (it falls to the
    ///    `Opaque` group): the query stops matching a fact it must match, 0
    ///    solutions instead of 1. This is the assertion that would also catch a
    ///    future `functor_view_head` detour re-spelling the head.
    ///  - (2) fails if `value_symbol` is reverted to the `carrier_term` +
    ///    `Term::Ref | Term::Ident` match it replaced — that route is `None` for
    ///    every carrier but `Term`/`Node`, so it answers "not a symbol".
    ///  - (3) fails if `alloc_from_value`'s arm goes (`UnsupportedVariant`).
    ///  - (4) passes either way BY DESIGN. It pins that the OLD carrier still
    ///    answers, which is what makes (1)/(2) cross-carrier AGREEMENT claims
    ///    rather than a swap — without it, deleting the `Term` support entirely
    ///    would leave this test green.
    #[test]
    fn a_symbol_ref_value_is_indistinguishable_from_its_term_twin() {
        use crate::eval::value::Value;

        let mut kb = KnowledgeBase::new();
        crate::kb::load::register_prelude(&mut kb);
        let p = kb.intern("symref_p");
        let foo = kb.intern("symref_foo");
        let bar = kb.intern("symref_bar");
        let domain = kb.intern("test");

        // The fact is stored the CLASSICAL way: a hash-consed `p(Ref(foo))`.
        // Nothing about the storage side knows the new carrier exists.
        let foo_ref = kb.alloc(Term::Ref(foo));
        let head = kb.alloc(Term::Fn {
            functor: p,
            pos_args: SmallVec::from_elem(foo_ref, 1),
            named_args: SmallVec::new(),
        });
        kb.assert_fact_value(
            Value::Term { id: head },
            ClauseKind::Fact,
            domain,
            None,
            ClauseLabel::Runtime,
        );

        let config = resolve::ResolveConfig::default();
        let query = |sym: Symbol| Value::Entity {
            functor: p,
            pos: Rc::from(vec![Value::SymbolRef(sym)]),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };

        // (1) A goal carrying the symbol as `Value::SymbolRef` MATCHES the fact
        //     that stored it as `Term::Ref` — through the discrimination tree,
        //     which is where a head-spelling disagreement would surface.
        assert_eq!(
            kb.resolve_goals(vec![query(foo)], &config).len(),
            1,
            "a SymbolRef goal must match its own Term::Ref twin in the index",
        );
        // …and the match is on the SYMBOL, not on "any symbol": a different one
        // must not match, or (1) would pass for a carrier that keys nothing.
        assert_eq!(
            kb.resolve_goals(vec![query(bar)], &config).len(),
            0,
            "a different symbol must not match — (1) must be discriminating",
        );

        // (2) The by-content reader answers the same symbol off either carrier.
        assert_eq!(kb.value_symbol(&Value::SymbolRef(foo)), Some(foo));
        assert_eq!(
            kb.value_symbol(&Value::SymbolRef(foo)),
            kb.value_symbol(&Value::Term { id: foo_ref }),
            "one symbol, one answer, whichever carrier is asked",
        );

        // (3) …and it lowers back to exactly that `TermId` — hash-consing makes
        //     this an identity check, not a structural one.
        assert_eq!(
            kb.alloc_from_value(&Value::SymbolRef(foo))
                .expect("SymbolRef lowers"),
            foo_ref,
            "the round-trip is lossless: SymbolRef(s) → Term::Ref(s)",
        );

        // (4) The interned carrier still works — see the CONTROL note.
        let term_query = Value::Entity {
            functor: p,
            pos: Rc::from(vec![Value::Term { id: foo_ref }]),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };
        assert_eq!(
            kb.resolve_goals(vec![term_query], &config).len(),
            1,
            "the pre-existing carrier is untouched",
        );
    }

    /// WI-815 — THE TWO DEDUP KEY SPACES ARE DISJOINT, and that is a decision.
    ///
    /// `fact_dedup` keys a `Value::Term` head on its hash-consed `TermId`;
    /// `value_fact_dedup` keys a `Node`/`Entity` head on its `GoalKey`. Nothing
    /// bridges them, so a `Term` head and a structurally-identical value head are
    /// TWO facts. Pre-WI-815 they were one: the value key was materialized into a
    /// `TermId` and landed in the same map.
    ///
    /// Measured to cost nothing (zero cross-carrier dedup hits corpus-wide — see
    /// `docs/design/value-facts-carrier-agnostic-resolver.md` §Delivered), but a
    /// measurement of one moment is not a guard. The direction of travel in this
    /// subsystem (WI-348 / WI-621) is moving producers from `Term` heads to value
    /// heads, so a producer could one day flip a fact's carrier and silently stop
    /// deduping against its twin. This test is what makes that visible: it fails
    /// if someone unifies the key spaces, and its EXISTENCE is the record that the
    /// asymmetry is intended rather than an oversight.
    ///
    /// Sound in the only direction that matters: a split can lose a dedup (the
    /// duplicate is stored) but can never collapse two distinct facts into one.
    #[test]
    fn wi815_the_two_key_spaces_are_disjoint() {
        use crate::eval::value::Value;

        let mut kb = KnowledgeBase::new();
        crate::kb::load::register_prelude(&mut kb);
        let f = kb.intern("vf815disjoint");
        let domain = kb.intern("test");
        let kind = ClauseKind::Fact;

        // `f(1)` twice over: once all-ground (a hash-consed `Term` head), once with
        // the same child carried as an occurrence (an `Entity` head).
        let one = kb.alloc(Term::Const(crate::kb::term::Literal::Int(1)));
        let term_head = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(one, 1),
            named_args: SmallVec::new(),
        });
        let value_head = wi815_head(&mut kb, f, 1, false);

        let r_term = kb.assert_fact_value(
            Value::Term { id: term_head },
            kind,
            domain,
            None,
            ClauseLabel::Runtime,
        );
        let r_value = kb.assert_fact_value(value_head, kind, domain, None, ClauseLabel::Runtime);
        assert_ne!(
            r_term, r_value,
            "the carriers key different spaces, so this is TWO facts — if this ever \
             becomes one, the key spaces were unified and that is a semantic change",
        );

        // …and each still dedups WITHIN its own space, so the split is a split and
        // not a broken index.
        let r_term2 = kb.assert_fact_value(
            Value::Term { id: term_head },
            kind,
            domain,
            None,
            ClauseLabel::Runtime,
        );
        let vh2 = wi815_head(&mut kb, f, 1, false);
        let r_value2 = kb.assert_fact_value(vh2, kind, domain, None, ClauseLabel::Runtime);
        assert_eq!(r_term, r_term2, "Term heads still dedup among themselves");
        assert_eq!(
            r_value, r_value2,
            "value heads still dedup among themselves"
        );
    }

    /// WI-815 — WHY THE LOSSY-KEY GUARD CANNOT BE DRIVEN AT THE FACT LEVEL, pinned
    /// rather than asserted in prose.
    ///
    /// The ticket asked for a test that two structurally-distinct `Opaque`-bearing
    /// heads "stay separate facts". They cannot be facts at all: `assert_fact_value`
    /// stores through `push_value_head_entry`, whose discrimination-tree insert
    /// walks EVERY positional and named child (`insert_walk_args`) and PANICS on an
    /// `Opaque` head — a deliberate loud refusal that predates WI-815 ("no fact/rule
    /// form in use today produces an opaque stored head; fail loudly
    /// rather than silently mis-index"). So the refusal that actually fires is
    /// louder than the dedup guard — though NOT earlier: `assert_fact_value` calls
    /// `value_fact_dedup_key` first and only then `push_value_head_entry`, so the
    /// guard runs and degrades, and the panic follows for the same head. (An earlier
    /// draft of this comment claimed the panic came first. That is the reasoning
    /// which would retire the guard as unreachable, so it is corrected rather than
    /// quietly dropped.)
    ///
    /// That makes `is_opaque_free()` defence-in-depth, and it stays for a reason the
    /// panic does not cover: the two failure modes are not equivalent. The discrim
    /// panic is loud; a lossy dedup key silently DROPS a fact. If a future carrier
    /// or a widened discrim keying makes such a head storable, the dedup path must
    /// already be correct — it must not be the thing that has to be remembered.
    ///
    /// This test also bounds the claim: it will start failing the moment such a
    /// head becomes storable, which is exactly when
    /// `wi815_a_lossy_key_degrades_to_no_dedup` should grow its fact-level half.
    #[test]
    #[should_panic(expected = "opaque head")]
    fn wi815_an_opaque_bearing_head_cannot_be_stored_at_all() {
        let mut kb = KnowledgeBase::new();
        crate::kb::load::register_prelude(&mut kb);
        let f_sym = kb.intern("vf815panic");
        let domain = kb.intern("test");
        let head = wi815_head(&mut kb, f_sym, 1, true);
        kb.assert_fact_value(head, ClauseKind::Fact, domain, None, ClauseLabel::Runtime);
    }

    /// WI-922: this was `entity_of_query_includes_children`, and its first half
    /// asserted the retired `by_sort` index's one-level entity-child union —
    /// `by_sort(Nat)` returning a fact filed under the CONSTRUCTOR `zero`.
    ///
    /// That union was already dead in production and this test was its only
    /// cover, because it manufactured its own subject: nothing files a clause
    /// under a constructor symbol. The one path that keys on a declared sort is
    /// `assert_checked_persistent` -> [`Self::fact_trigger_sort`] ->
    /// `view_to_trigger_sort`, which returns `strict_parent_sort(functor)`
    /// — the PARENT, never the child. So the union could only ever fire on a
    /// key a test wrote by hand. Deleted with the index; the `is_entity_of`
    /// half, which is about the entity registry and not the clause index,
    /// survives here.
    #[test]
    fn register_entity_of_is_readable_by_is_entity_of() {
        let mut kb = KnowledgeBase::new();
        let nat = kb.make_name_term("Nat");
        let zero = kb.make_name_term("zero");

        let nat_sym = kb.name_term_sym(nat);
        kb.register_sort(nat_sym, SortKind::Sort);
        kb.register_entity_of(zero, nat);

        // is_entity_of (the TermId-ergonomic wrapper over the carrier-neutral core)
        assert!(kb.is_entity_of(zero, nat));
        assert!(!kb.is_entity_of(nat, zero));
    }

    /// WI-697 — `is_entity_of` reads its operands through `TermView` (no reify),
    /// keys the parent index by the constructor SYMBOL (retiring the Fn/Ref
    /// dual-keying), and keeps the reflexive check STRUCTURAL (not symbol-eq).
    #[test]
    fn is_entity_of_is_carrier_neutral() {
        use crate::eval::value::Value;
        let mut kb = KnowledgeBase::new();
        let nat = kb.make_name_term("Nat");
        let zero = kb.make_name_term("zero"); // Fn{zero} — succ not yet a constructor
        kb.register_sort(kb.name_term_sym(nat), SortKind::Sort);
        kb.register_entity_of(zero, nat);

        // Term carriers via the ergonomic wrapper — reflexive / positive / negative.
        assert!(kb.is_entity_of(nat, nat), "reflexive");
        assert!(kb.is_entity_of(zero, nat), "zero ⊳ Nat");
        assert!(!kb.is_entity_of(nat, zero), "Nat ⋫ zero");

        // Carrier-neutral core: a `Value::Node` operand resolves with NO reification
        // — the whole point of WI-697.
        let zero_node = Value::Node(crate::kb::node_occurrence::materialize_from_handle(
            &kb, zero,
        ));
        let nat_node = Value::Node(crate::kb::node_occurrence::materialize_from_handle(
            &kb, nat,
        ));
        assert!(
            kb.is_entity_of_view(&zero_node, &Value::term(nat)),
            "Node sub ⊳ Term sup"
        );
        assert!(
            kb.is_entity_of_view(&zero_node, &nat_node),
            "Node sub ⊳ Node sup"
        );
        assert!(
            !kb.is_entity_of_view(&nat_node, &zero_node),
            "Node Nat ⋫ Node zero"
        );

        // Cross-spelling — AND THE GADGET NO LONGER PRODUCES TWO SPELLINGS, which is
        // the point WI-20260902-CZJ2N makes about the gate it replaced. This block
        // registered `succ` BETWEEN two identical `make_name_term` calls precisely
        // because WI-511's canon was gated on `is_constructor_symbol`, which the
        // registration FLIPS: the same source text minted `Fn{succ}` before and
        // `Ref(succ)` after, and `register_entity_of`'s own doc reports `Color` being
        // filed under both spellings in one suite run. The gate is `has_kind(Sort)`
        // now, which `succ` never acquires, so both calls answer ONE TermId and the
        // order-dependence is gone. The symbol keying still carries the lookup, which
        // is what the two `is_entity_of` rows below assert.
        let succ_fn = kb.make_name_term("succ");
        kb.register_entity_of(succ_fn, nat); // now succ IS a constructor
        let succ_ref = kb.make_name_term("succ");
        assert_eq!(
            succ_fn, succ_ref,
            "the spelling no longer depends on WHEN the symbol was registered"
        );
        assert!(kb.is_entity_of(succ_fn, nat), "Fn{{succ}} spelling");
        assert!(kb.is_entity_of(succ_ref, nat), "Ref(succ) spelling");

        // Reflexive is STRUCTURAL, not symbol-eq: same head, different args ⇒ NOT
        // equal (symbol-eq would wrongly conflate them — the List[Int]/List[Str] case).
        let box_sym = kb.intern("box");
        let box_zero = kb.alloc(term::Term::Fn {
            functor: box_sym,
            pos_args: smallvec::SmallVec::from_elem(zero, 1),
            named_args: smallvec::SmallVec::new(),
        });
        let box_nat = kb.alloc(term::Term::Fn {
            functor: box_sym,
            pos_args: smallvec::SmallVec::from_elem(nat, 1),
            named_args: smallvec::SmallVec::new(),
        });
        assert!(
            kb.is_entity_of(box_zero, box_zero),
            "structurally identical"
        );
        assert!(
            !kb.is_entity_of(box_zero, box_nat),
            "same head, diff args ⇒ not equal"
        );

        // Nullary gate: an APPLIED constructor `succ(zero)` is NOT an entity of its
        // sort — the parent lookup fires only for a bare constructor identity, as
        // the pre-WI-697 TermId-keyed index (nullary keys only) did.
        let succ_sym = kb.intern("succ");
        let succ_applied = kb.alloc(term::Term::Fn {
            functor: succ_sym,
            pos_args: smallvec::SmallVec::from_elem(zero, 1),
            named_args: smallvec::SmallVec::new(),
        });
        assert!(
            !kb.is_entity_of(succ_applied, nat),
            "applied succ(zero) ⋫ Nat (nullary-gated)"
        );
    }

    #[test]
    fn value_rule_head_node_stored_and_read_back() {
        // WI-373 slice 1: the carrier-agnostic storage epilogue `assert_rule_nodes`
        // (converged with `assert_fact_value`) stores a RULE head — with a body,
        // not just a fact — that carries a `Value::Node` denoted occurrence, and
        // `rule_head_value` reads it back with the occurrence identity intact.
        // (DeBruijn-*closing* a denoted head is gated on WI-342 P3 — the
        // Type-occurrence var-walk — so this exercises the no-var storage path.)
        use crate::eval::value::Value;
        use crate::intern::Symbol;
        use crate::kb::load::register_prelude;
        use crate::span::{SourceId, SourceSpan};
        use std::rc::Rc;

        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 10);

        let vf = kb.intern("vf");
        let cond = kb.intern("cond");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");

        // Head vf(denoted(c1)) — a ground Value::Entity carrying a Node child.
        let c1 = kb.intern("c1");
        let denoted = kb.make_denoted_occ_ref(c1, span, None);
        let head = Value::Entity {
            functor: vf,
            pos: Rc::from(vec![Value::Node(Rc::clone(&denoted))]),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };

        // A ground body atom, so this is a rule (non-empty body), not a fact.
        let cond_goal = kb.alloc(Term::Fn {
            functor: cond,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        let body_nodes = kb.term_body_to_nodes(&[cond_goal]);

        let rid = kb.assert_rule_nodes(head, body_nodes, sort, domain, None, ClauseLabel::Runtime);

        match kb.rule_head_value(rid) {
            Value::Entity { functor, pos, .. } => {
                assert_eq!(*functor, vf);
                match &pos[0] {
                    Value::Node(occ) => assert!(
                        Rc::ptr_eq(occ, &denoted),
                        "the denoted occurrence must survive storage with identity intact",
                    ),
                    other => panic!("head child should be the Node, got {other:?}"),
                }
            }
            other => panic!("value rule head should be a Value::Entity, got {other:?}"),
        }
    }

    #[test]
    fn value_head_debruijn_var_in_occurrence_indexes_like_term() {
        // WI-373: a De Bruijn var carried INSIDE an occurrence value head now
        // keys a var-edge in the discrimination tree, the same as a term head's
        // De Bruijn var — `occ_index_var` surfaces `Expr::Var` of any kind,
        // mirroring `TermIdView`'s `Term::Var(v) => Some(v)`. Before this fix the
        // insert read `Opaque` and panicked ("value-fact keying unimplemented").
        use crate::eval::value::Value;
        use crate::intern::Symbol;
        use crate::kb::load::register_prelude;
        use std::rc::Rc;
        use term::Var;

        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);

        let vf = kb.intern("vf");
        let g = kb.intern("g");
        let cond = kb.intern("cond");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");

        // An occurrence `g(DeBruijn(0))` — the shape a stored value rule head's
        // child takes after De Bruijn closure.
        let xv = kb.fresh_var(vf);
        let xt = kb.alloc(Term::Var(Var::Global(xv)));
        let g_term = kb.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let g_global = node_occurrence::materialize_from_handle(&kb, g_term);
        let g_db = node_occurrence::node_to_debruijn(&mut kb, &g_global, &[xv]);

        let head = Value::Entity {
            functor: vf,
            pos: Rc::from(vec![Value::Node(g_db)]),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };
        let cond_goal = kb.alloc(Term::Fn {
            functor: cond,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        let body_nodes = kb.term_body_to_nodes(&[cond_goal]);

        // Indexes without panicking (the De Bruijn var routes to a var-edge)...
        let rid = kb.assert_rule_nodes(head, body_nodes, sort, domain, None, ClauseLabel::Runtime);

        // ...and the head is discoverable by a query on its functor.
        let yv = kb.fresh_var(vf);
        let yt = kb.alloc(Term::Var(Var::Global(yv)));
        let query = kb.alloc(Term::Fn {
            functor: vf,
            pos_args: SmallVec::from_elem(yt, 1),
            named_args: SmallVec::new(),
        });
        let found = kb.query_view(&query);
        assert!(
            found.iter().any(|(r, _)| *r == rid),
            "the De Bruijn-bearing value head must be indexed + queryable",
        );
    }

    #[test]
    fn value_rule_head_with_var_asserts_closes_and_indexes() {
        // WI-373: a var-bearing value rule head asserts via the carrier-agnostic
        // De Bruijn path — `collect_value_head_vars` finds the var inside the Expr
        // Node child (arity 1), `close_value_head_debruijn` closes it, and gap-2
        // discrim keying indexes it (queryable). RESOLVING such a head is loudly
        // gated on the binding-extraction half of gap 3 (see `with_fresh_vars`).
        use crate::eval::value::Value;
        use crate::intern::Symbol;
        use crate::kb::load::register_prelude;
        use std::rc::Rc;
        use term::Var;

        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);

        let vf = kb.intern("vf");
        let g = kb.intern("g");
        let thing = kb.intern("thing");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");

        // Head vf(g(?x)) — g(?x) carried as an Expr Node; body thing(?x).
        let xv = kb.fresh_var(vf);
        let xt = kb.alloc(Term::Var(Var::Global(xv)));
        let g_x = kb.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let g_occ = node_occurrence::materialize_from_handle(&kb, g_x);
        let head = Value::Entity {
            functor: vf,
            pos: Rc::from(vec![Value::Node(g_occ)]),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };
        let thing_x = kb.alloc(Term::Fn {
            functor: thing,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let body_nodes = kb.term_body_to_nodes(&[thing_x]);

        // Closure: collect the var inside the Node + close to De Bruijn + index.
        let rid = kb.assert_rule_debruijn_with_nodes(
            head,
            body_nodes,
            sort,
            domain,
            None,
            ClauseLabel::Runtime,
        );
        assert_eq!(
            kb.rule_arity(rid),
            1,
            "?x inside the Node is the rule's one var"
        );

        // Discoverable by a query on its functor (gap-2 keying).
        let yv = kb.fresh_var(vf);
        let yt = kb.alloc(Term::Var(Var::Global(yv)));
        let g_y = kb.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(yt, 1),
            named_args: SmallVec::new(),
        });
        let query = kb.alloc(Term::Fn {
            functor: vf,
            pos_args: SmallVec::from_elem(g_y, 1),
            named_args: SmallVec::new(),
        });
        assert!(
            kb.query_view(&query).iter().any(|(r, _)| *r == rid),
            "the var-bearing value rule head must be indexed + queryable",
        );
    }

    #[test]
    fn value_rule_head_with_var_resolves_and_binds_nested() {
        // WI-373 gap 3 (binding extraction): RESOLVE against a var-bearing value
        // rule head. Rule  vf(g(?x)) :- thing(?x)  with head carried as a
        // Value::Node, plus fact thing("active"). A query vf(g(?y)) must bind the
        // NESTED ?y to the rule's head var, run the body, and answer ?y="active".
        // Before the nested binding-extraction this yielded an empty tree_subst
        // (?y unconstrained — a silent wrong answer) and `with_fresh_vars`
        // loud-guarded the value head; now it resolves carrier-faithfully.
        use crate::eval::value::Value;
        use crate::intern::Symbol;
        use crate::kb::load::register_prelude;
        use crate::kb::resolve::ResolveConfig;
        use std::rc::Rc;
        use term::Var;

        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);

        let vf = kb.intern("vf");
        let g = kb.intern("g");
        let thing = kb.intern("thing");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");

        // Fact thing("active").
        let active = kb.alloc(Term::Const(Literal::String("active".into())));
        let thing_active = kb.alloc(Term::Fn {
            functor: thing,
            pos_args: SmallVec::from_elem(active, 1),
            named_args: SmallVec::new(),
        });
        kb.assert_fact(thing_active, sort, domain, None, ClauseLabel::Runtime);

        // Rule vf(g(?x)) :- thing(?x), head g(?x) carried as a Value::Node.
        let xv = kb.fresh_var(vf);
        let xt = kb.alloc(Term::Var(Var::Global(xv)));
        let g_x = kb.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let g_occ = node_occurrence::materialize_from_handle(&kb, g_x);
        let head = Value::Entity {
            functor: vf,
            pos: Rc::from(vec![Value::Node(g_occ)]),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };
        let thing_x = kb.alloc(Term::Fn {
            functor: thing,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let body_nodes = kb.term_body_to_nodes(&[thing_x]);
        kb.assert_rule_debruijn_with_nodes(
            head,
            body_nodes,
            sort,
            domain,
            None,
            ClauseLabel::Runtime,
        );

        let config = ResolveConfig::default();

        // Query vf(g(?y)) → 1 solution with ?y = "active".
        let yv = kb.fresh_var(vf);
        let yt = kb.alloc(Term::Var(Var::Global(yv)));
        let g_y = kb.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(yt, 1),
            named_args: SmallVec::new(),
        });
        let q_var = kb.alloc(Term::Fn {
            functor: vf,
            pos_args: SmallVec::from_elem(g_y, 1),
            named_args: SmallVec::new(),
        });
        let sols = kb.resolve(&[q_var], &config);
        assert_eq!(
            sols.len(),
            1,
            "vf(g(?y)) should resolve through the value rule head"
        );
        let bound = kb.reify(yt, &sols[0].subst).expect_term();
        assert_eq!(
            bound, active,
            "nested ?y must bind to \"active\", got {:?}",
            bound
        );

        // Query vf(g("active")) → succeeds (body thing("active") holds).
        let g_active = kb.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(active, 1),
            named_args: SmallVec::new(),
        });
        let q_ok = kb.alloc(Term::Fn {
            functor: vf,
            pos_args: SmallVec::from_elem(g_active, 1),
            named_args: SmallVec::new(),
        });
        assert_eq!(
            kb.resolve(&[q_ok], &config).len(),
            1,
            "vf(g(\"active\")) should hold"
        );

        // Query vf(g("missing")) → fails (no thing("missing")).
        let missing = kb.alloc(Term::Const(Literal::String("missing".into())));
        let g_missing = kb.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(missing, 1),
            named_args: SmallVec::new(),
        });
        let q_no = kb.alloc(Term::Fn {
            functor: vf,
            pos_args: SmallVec::from_elem(g_missing, 1),
            named_args: SmallVec::new(),
        });
        assert_eq!(
            kb.resolve(&[q_no], &config).len(),
            0,
            "vf(g(\"missing\")) should fail"
        );
    }

    /// WI-20260905-N20EZ: `walk_view` follows a `Value::Var` link — what an answer
    /// link is now — to the chain's end. FAILS when `walk_view` is put back on a
    /// `Value::Term`-only chase: it then returns the alias `Value::Var(f)` where the
    /// end is `7`.
    #[test]
    fn walk_view_chases_a_value_var_link_to_its_end() {
        use crate::eval::value::Value;
        let mut kb = KnowledgeBase::new();
        let n = kb.intern("n");
        let (q, f) = (kb.fresh_var(n), kb.fresh_var(n));
        let q_term = kb.alloc(Term::Var(Var::Global(q)));
        let seven = kb.alloc(Term::Const(Literal::Int(7)));
        let mut s = subst::Substitution::new();
        s.bind_value(&kb, q, Value::Var(Var::Global(f))); // the answer link
                                                          // Unbound end: the var comes back on the link's own carrier.
        assert!(matches!(kb.walk_view(q_term, &s), Value::Var(Var::Global(w)) if w == f));
        assert!(kb.chase_var(f, &s).is_none());
        s.bind_value(&kb, f, Value::term(seven)); // the body binds the fresh var
        assert_eq!(kb.walk_view(q_term, &s).expect_term(), seven);
        assert_eq!(kb.chase_var(q, &s).map(|v| v.expect_term()), Some(seven));
    }

    /// WI-20260905-N20EZ: the link builder shares every untouched subterm and
    /// interns nothing. FAILS if it is routed back through `term_from_debruijn` /
    /// `apply_subst`: the store grows, and the untouched child is a rebuilt id.
    #[test]
    fn substitute_vars_transient_shares_untouched_subterms_and_interns_nothing() {
        use crate::eval::value::Value;
        let mut kb = KnowledgeBase::new();
        let (f, g, b) = (kb.intern("f"), kb.intern("g"), kb.intern("b"));
        let one = kb.alloc(Term::Const(Literal::Int(1)));
        let db0 = kb.alloc(Term::Var(Var::DeBruijn(0)));
        let g1 = kb.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(one, 1),
            named_args: SmallVec::new(),
        });
        // f(g(1), b: #0)
        let head = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(g1, 1),
            named_args: SmallVec::from_slice(&[(b, db0)]),
        });
        let fresh = kb.fresh_var(f);
        let before = kb.term_store_len();
        let mut leaf = |_: &mut KnowledgeBase, v: &Var| match v {
            Var::DeBruijn(0) => Some(Value::Var(Var::Global(fresh))),
            _ => None,
        };
        let out = kb.substitute_vars_transient(head, &mut leaf);
        assert_eq!(kb.term_store_len(), before, "nothing interned");
        match out {
            Value::Entity {
                functor,
                pos,
                named,
            } => {
                assert_eq!(functor, f);
                assert!(
                    matches!(pos[0], Value::Term { id } if id == g1),
                    "an untouched child is the SHARED term, not a rebuilt one"
                );
                assert!(matches!(
                    named[0],
                    (s, Value::Var(Var::Global(w))) if s == b && w == fresh
                ));
            }
            other => panic!("expected an Entity spine, got {other:?}"),
        }
        // A subterm with nothing beneath it to substitute is the shared term itself.
        assert!(matches!(
            kb.substitute_vars_transient(g1, &mut leaf),
            Value::Term { id } if id == g1
        ));
    }

    #[test]
    fn with_fresh_vars_carries_a_synthetic_non_term_binding() {
        // WI-636: a synthetic `u32::MAX - n` head-match entry bound to a NON-Term
        // Value (a scalar) must reach `body_rename` and substitute into the body.
        // An `iter_terms` walk narrows to `Value::Term` and SILENTLY drops it,
        // leaving the body running on an unbound fresh var (the head-match
        // constraint lost). Build rule `p(?x) :- q(?x)`, hand-feed "DeBruijn 0
        // matched scalar 5" as a `Value::Int` synthetic entry, and assert the
        // opened body is `q(5)` — not `q(?fresh)`. Passes with WI-20261023-W2JP7's
        // change backed out as well, by design: the lowering it removed gave a scalar
        // a term form.
        use crate::eval::value::Value;
        use term::Var;

        let mut kb = KnowledgeBase::new();
        let p = kb.intern("p");
        let q = kb.intern("q");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("d");

        // Rule p(?x) :- q(?x), arity 1 (closed to De Bruijn on assert).
        let xv = kb.fresh_var(p);
        let xt = kb.alloc(Term::Var(Var::Global(xv)));
        let head = kb.alloc(Term::Fn {
            functor: p,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let body_q = kb.alloc(Term::Fn {
            functor: q,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let body_nodes = kb.term_body_to_nodes(&[body_q]);
        let rid = kb.assert_rule_debruijn_with_nodes(
            head,
            body_nodes,
            sort,
            domain,
            None,
            ClauseLabel::Runtime,
        );
        assert_eq!(kb.rule_arity(rid), 1, "?x is the rule's one head var");

        // tree_subst: synthetic entry (DeBruijn 0 → scalar 5) as a NON-Term Value.
        let mut tree_subst = subst::Substitution::new();
        tree_subst.bind_value(&kb, Var::DeBruijn(0).as_vid(), Value::Int(5));

        let (fresh_nodes, _links) = kb.with_fresh_vars(rid, &tree_subst);
        assert_eq!(fresh_nodes.len(), 1, "one body atom q(?x)");

        // Body must be q(5): the scalar reached body_rename and substituted in.
        let body_term = node_occurrence::occurrence_to_term(&mut kb, &fresh_nodes[0]);
        let five = kb.alloc(Term::Const(Literal::Int(5)));
        let expected = kb.alloc(Term::Fn {
            functor: q,
            pos_args: SmallVec::from_elem(five, 1),
            named_args: SmallVec::new(),
        });
        assert_eq!(
            body_term, expected,
            "synthetic scalar head-match must substitute into the body (q(5)), \
             not be dropped as an unbound fresh var",
        );
    }

    #[test]
    fn with_fresh_vars_reifies_synthetic_entity_with_scalar_children() {
        // WI-636: an `Entity` operand with reifiable (scalar) children — the
        // common shape the WI-625 eq/neq bridge feeds into a rule-backed `eq`
        // head match — reifies faithfully and fires the rule, instead of being
        // dropped by the old `iter_terms` narrowing. Head `p(?x)`, body `q(?x)`,
        // synthetic entry (DeBruijn 0 → `mk(1, 2)` as a `Value::Entity`); assert
        // the opened body is `q(mk(1, 2))` and the candidate is NOT dropped.
        use crate::eval::value::Value;
        use std::rc::Rc;
        use term::Var;

        let mut kb = KnowledgeBase::new();
        let p = kb.intern("p");
        let q = kb.intern("q");
        let mk = kb.intern("mk");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("d");

        let xv = kb.fresh_var(p);
        let xt = kb.alloc(Term::Var(Var::Global(xv)));
        let head = kb.alloc(Term::Fn {
            functor: p,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let body_q = kb.alloc(Term::Fn {
            functor: q,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let body_nodes = kb.term_body_to_nodes(&[body_q]);
        let rid = kb.assert_rule_debruijn_with_nodes(
            head,
            body_nodes,
            sort,
            domain,
            None,
            ClauseLabel::Runtime,
        );

        let entity = Value::Entity {
            functor: mk,
            pos: Rc::from(vec![Value::Int(1), Value::Int(2)]),
            named: Rc::from(Vec::<(crate::intern::Symbol, Value)>::new()),
        };
        let mut tree_subst = subst::Substitution::new();
        tree_subst.bind_value(&kb, Var::DeBruijn(0).as_vid(), entity);

        let (fresh_nodes, links) = kb.with_fresh_vars(rid, &tree_subst);
        assert!(
            !links.is_contradiction(),
            "a reifiable Entity must NOT drop the candidate"
        );
        assert_eq!(fresh_nodes.len(), 1);

        let body_term = node_occurrence::occurrence_to_term(&mut kb, &fresh_nodes[0]);
        let one = kb.alloc(Term::Const(Literal::Int(1)));
        let two = kb.alloc(Term::Const(Literal::Int(2)));
        let mk_12 = kb.alloc(Term::Fn {
            functor: mk,
            pos_args: SmallVec::from_slice(&[one, two]),
            named_args: SmallVec::new(),
        });
        let expected = kb.alloc(Term::Fn {
            functor: q,
            pos_args: SmallVec::from_elem(mk_12, 1),
            named_args: SmallVec::new(),
        });
        assert_eq!(
            body_term, expected,
            "Entity with scalar children must reify into the body"
        );
    }

    #[test]
    fn with_fresh_vars_carries_a_carrier_with_no_term_form() {
        // WI-20261023-W2JP7: a head-match binding with no term form — here `mk(<a
        // relation>)`, an Entity carrying a runtime handle; a closure is the case a
        // program meets — rides into the body as the value it is. It used to mark the
        // match contradictory, dropping a candidate that matches, in silence. FAILS with
        // the lowering of every binding put back, and with it put back at a clause's slot
        // alone; passes with it put back at a fact's variable or a caller's link, which
        // this rule's match does not reach (measured).
        use crate::eval::value::Value;
        use std::rc::Rc;
        use term::Var;
        use term_view::{TermView, ViewHead};

        let mut kb = KnowledgeBase::new();
        let p = kb.intern("p");
        let q = kb.intern("q");
        let mk = kb.intern("mk");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("d");

        let xv = kb.fresh_var(p);
        let xt = kb.alloc(Term::Var(Var::Global(xv)));
        let head = kb.alloc(Term::Fn {
            functor: p,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let body_q = kb.alloc(Term::Fn {
            functor: q,
            pos_args: SmallVec::from_elem(xt, 1),
            named_args: SmallVec::new(),
        });
        let body_nodes = kb.term_body_to_nodes(&[body_q]);
        let rid = kb.assert_rule_debruijn_with_nodes(
            head,
            body_nodes,
            sort,
            domain,
            None,
            ClauseLabel::Runtime,
        );

        let relation = Value::Relation {
            query: Rc::new(Value::Unit),
            columns: Rc::from(vec![]),
        };
        let entity = Value::Entity {
            functor: mk,
            pos: Rc::from(vec![relation]),
            named: Rc::from(Vec::<(crate::intern::Symbol, Value)>::new()),
        };
        let mut tree_subst = subst::Substitution::new();
        tree_subst.bind_value(&kb, Var::DeBruijn(0).as_vid(), entity);

        let (fresh_nodes, links) = kb.with_fresh_vars(rid, &tree_subst);
        assert!(!links.is_contradiction(), "a binding is no contradiction");
        assert_eq!(fresh_nodes.len(), 1, "one body atom q(?x)");
        let body = Value::Node(Rc::clone(&fresh_nodes[0]));
        assert!(matches!(body.head(&kb), ViewHead::Functor { functor, .. } if functor == q));
        let arg = body.pos_arg(&kb, 0).expect("q has its argument");
        assert!(
            matches!(arg.head(&kb), ViewHead::Functor { functor, .. } if functor == mk),
            "the body's argument is the bound `mk(…)`, not a fresh variable",
        );
    }

    #[test]
    fn prove_rule_predicate_holds_over_an_operand_with_no_term_form() {
        // The path the WI-625 eq/neq bridge drives — `prove_rule_predicate` builds an
        // Entity goal from raw ground operands and resolves it through
        // `with_fresh_vars`. An operand carrying a value with no term form matches
        // `pr(?a, ?b) :- marker` as any other does (WI-20261023-W2JP7); it used to drop
        // the candidate, so the predicate read as refuted. A tuple operand lowers to its
        // `TupleLiteral(_1: …)` term (WI-20261011-7G99A) and holds too. FAILS with the
        // lowering of every binding put back, and with it put back at a clause's slot
        // alone; passes with it put back at a fact's variable or a caller's link
        // (measured).
        use crate::eval::value::Value;
        use crate::kb::resolve::PredicateProof;
        use std::rc::Rc;
        use term::Var;

        let mut kb = KnowledgeBase::new();
        crate::kb::load::register_prelude(&mut kb);
        kb.intern_positional_labels(2);
        let pr = kb.intern("pr");
        let marker = kb.intern("marker");
        let mk = kb.intern("mk");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("d");

        // Fact `marker` + rule `pr(?a, ?b) :- marker` (arity 2 → De Bruijn path).
        let marker_t = kb.alloc(Term::Fn {
            functor: marker,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        kb.assert_fact(marker_t, sort, domain, None, ClauseLabel::Runtime);
        let av = kb.fresh_var(pr);
        let at = kb.alloc(Term::Var(Var::Global(av)));
        let bv = kb.fresh_var(pr);
        let bt = kb.alloc(Term::Var(Var::Global(bv)));
        let head = kb.alloc(Term::Fn {
            functor: pr,
            pos_args: SmallVec::from_slice(&[at, bt]),
            named_args: SmallVec::new(),
        });
        let body_nodes = kb.term_body_to_nodes(&[marker_t]);
        kb.assert_rule_debruijn_with_nodes(
            head,
            body_nodes,
            sort,
            domain,
            None,
            ClauseLabel::Runtime,
        );

        let under_mk = |child: Value| Value::Entity {
            functor: mk,
            pos: Rc::from(vec![child]),
            named: Rc::from(Vec::<(crate::intern::Symbol, Value)>::new()),
        };

        let relation = Value::Relation {
            query: Rc::new(Value::Unit),
            columns: Rc::from(vec![]),
        };
        let proof = kb.prove_rule_predicate(pr, vec![under_mk(relation), Value::Int(0)]);
        assert!(
            matches!(proof, PredicateProof::Proved),
            "an operand with no term form matches the head: {proof:?}",
        );

        let tuple = Value::Tuple {
            pos: Rc::from(vec![Value::Int(1), Value::Int(2)]),
            named: Rc::from(Vec::<(crate::intern::Symbol, Value)>::new()),
        };
        let proof = kb.prove_rule_predicate(pr, vec![under_mk(tuple), Value::Int(0)]);
        assert!(
            matches!(proof, PredicateProof::Proved),
            "a tuple operand holds: {proof:?}",
        );
    }

    #[test]
    fn retract_removes_from_index() {
        let mut kb = KnowledgeBase::new();
        let sort = ClauseKind::Fact;
        let domain = kb.intern("d");
        let term = kb.alloc(Term::Const(Literal::Int(42)));

        let fid = kb.assert_fact(term, sort, domain, None, ClauseLabel::Runtime);
        // WI-922: probes `by_domain`, not the retired `by_sort`. A `Const` head
        // has no functor, so `rules_by_functor` never held this fact — the domain
        // index is the one retract must be shown to maintain for it.
        assert_eq!(kb.by_domain(domain).len(), 1);

        kb.retract(fid);
        assert_eq!(kb.by_domain(domain).len(), 0);
    }

    #[test]
    fn match_term_const() {
        let mut kb = KnowledgeBase::new();
        let a = kb.alloc(Term::Const(Literal::Int(42)));
        let b = kb.alloc(Term::Const(Literal::Int(42)));
        let c = kb.alloc(Term::Const(Literal::Int(99)));

        assert!(kb.match_term(a, b).is_some());
        assert!(kb.match_term(a, c).is_none());
    }

    #[test]
    fn match_term_var_binds() {
        let mut kb = KnowledgeBase::new();
        let x_sym = kb.intern("x");
        let vid = kb.fresh_var(x_sym);
        let var_term = kb.alloc(Term::Var(Var::Global(vid)));
        let target = kb.alloc(Term::Const(Literal::Int(42)));

        let s = kb.match_term(var_term, target).expect("should match");
        assert_eq!(
            s.resolve_as_value(vid).map(|v| v.expect_term()),
            Some(target)
        );
    }

    #[test]
    fn match_term_var_consistency() {
        // ?x matches first arg, then must match same value in second arg
        let mut kb = KnowledgeBase::new();
        let x_sym = kb.intern("x");
        let vid = kb.fresh_var(x_sym);
        let var_term = kb.alloc(Term::Var(Var::Global(vid)));

        let f_sym = kb.intern("f");
        let val = kb.alloc(Term::Const(Literal::Int(1)));

        // Pattern: f(?x, ?x)
        let pattern = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_slice(&[var_term, var_term]),
            named_args: SmallVec::new(),
        });

        // Target: f(1, 1) — should match
        let target_ok = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_slice(&[val, val]),
            named_args: SmallVec::new(),
        });
        assert!(kb.match_term(pattern, target_ok).is_some());

        // Target: f(1, 2) — should fail (inconsistent binding for ?x)
        let val2 = kb.alloc(Term::Const(Literal::Int(2)));
        let target_bad = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_slice(&[val, val2]),
            named_args: SmallVec::new(),
        });
        assert!(kb.match_term(pattern, target_bad).is_none());
    }

    #[test]
    fn match_term_nonlinear_is_matching_not_unification() {
        // WI-633 boundary: a nonlinear pattern var `?x` in `f(?x, ?x)` MATCHES
        // only structurally-IDENTICAL target subterms. Against `f(some(?a),
        // some(?b))` with DISTINCT target vars, matching must FAIL — `match_term`
        // (and its `match_view` core, which drives the typer's simp_rewrite and
        // hypothesis discharge) is one-directional: it must NOT unify the two
        // target subterms by binding `?a := ?b`. The SLD resolution path unifies
        // instead (`resolve_leaf` `unify_rebind = true`); this locks that
        // `match_view` stays on `unify_rebind = false`. A regression here would
        // silently mis-fire nonlinear `@[simp]` rules (Map.get / Set.member) on
        // distinct-key redexes, dropping the equality constraint.
        let mut kb = KnowledgeBase::new();
        let x_sym = kb.intern("x");
        let vid = kb.fresh_var(x_sym);
        let var_term = kb.alloc(Term::Var(Var::Global(vid)));
        let f_sym = kb.intern("f");
        let some_sym = kb.intern("some");
        let pattern = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_slice(&[var_term, var_term]),
            named_args: SmallVec::new(),
        });

        let mk_some = |kb: &mut KnowledgeBase, name: &str| {
            let a_sym = kb.intern(name);
            let av = kb.fresh_var(a_sym);
            let avt = kb.alloc(Term::Var(Var::Global(av)));
            kb.alloc(Term::Fn {
                functor: some_sym,
                pos_args: SmallVec::from_elem(avt, 1),
                named_args: SmallVec::new(),
            })
        };
        let some_a = mk_some(&mut kb, "a");
        let some_b = mk_some(&mut kb, "b");
        // Target: f(some(?a), some(?b)), ?a ≠ ?b — distinct but UNIFIABLE.
        let target_distinct = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_slice(&[some_a, some_b]),
            named_args: SmallVec::new(),
        });
        assert!(
            kb.match_term(pattern, target_distinct).is_none(),
            "nonlinear pattern must MATCH (structural identity), not UNIFY distinct target vars"
        );

        // Same structure at both positions (some(?a), some(?a)) → matches.
        let target_same = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_slice(&[some_a, some_a]),
            named_args: SmallVec::new(),
        });
        assert!(
            kb.match_term(pattern, target_same).is_some(),
            "identical target subterms at the repeated position must match"
        );
    }

    #[test]
    fn match_term_fn_structure() {
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("f");
        let g = kb.intern("g");
        let val = kb.alloc(Term::Const(Literal::Int(1)));

        let term_f = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(val, 1),
            named_args: SmallVec::new(),
        });
        let term_g = kb.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(val, 1),
            named_args: SmallVec::new(),
        });

        // Same functor + args → matches
        assert!(kb.match_term(term_f, term_f).is_some());
        // Different functor → fails
        assert!(kb.match_term(term_f, term_g).is_none());
    }

    #[test]
    fn match_view_against_value_entity() {
        // Pattern `Account(?x)` (TermId) matched against a runtime
        // `Value::Entity { functor: Account, pos: [Value::Str("A001")] }`.
        // Proves the Q2 goal: rule-head patterns can unify with
        // non-TermId Value targets without promoting them into TermStore.
        use crate::eval::value::Value;

        let mut kb = KnowledgeBase::new();
        let f = kb.intern("Account");
        let x_sym = kb.intern("x");
        let xv = kb.fresh_var(x_sym);
        let var_x = kb.alloc(Term::Var(Var::Global(xv)));
        let pattern = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(var_x, 1),
            named_args: SmallVec::new(),
        });

        let value_target = Value::Entity {
            functor: f,
            pos: vec![Value::Str("A001".into())].into(),
            named: Vec::new().into(),
        };

        let subst = kb
            .match_view(pattern, &value_target)
            .expect("match should succeed");
        // ?x's binding is the Value (not a TermId) — lineage preserved.
        match subst.resolve_as_value(xv) {
            Some(Value::Str(s)) => assert_eq!(s, "A001"),
            other => panic!("expected Value::Str, got {other:?}"),
        }
        // resolve() returns None because the binding isn't a TermId.
        assert!(!matches!(
            subst.resolve_as_value(xv),
            Some(Value::Term { .. })
        ));
    }

    #[test]
    fn match_view_binds_target_var_but_oneway_does_not() {
        // Regression guard (simp-rewriter convergence). `match_view` is the
        // WILDCARD matcher: a flex-`Global` var on the TARGET side binds to the
        // pattern's concrete subterm. This is load-bearing for assumed-fact
        // (WI-108 / Γ) discharge — `match_view(ground_fact, &goal)` must bind the
        // goal's query var, e.g. discharge subgoal `even(?y)` by hypothesis
        // `even(2)` binding `?y = 2`. `match_view_oneway` (the simp rewriter's
        // matcher) instead treats the target var as INERT and does NOT match.
        // Flipping `match_view` itself to one-way silently broke hypothesis
        // discharge (a var goal no longer discharged by a ground fact).
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("even");
        let two = kb.alloc(Term::Const(crate::kb::term::Literal::Int(2)));
        let pattern = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(two, 1),
            named_args: SmallVec::new(),
        });
        let y_sym = kb.intern("y");
        let yv = kb.fresh_var(y_sym);
        let var_y = kb.alloc(Term::Var(Var::Global(yv)));
        let target = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(var_y, 1),
            named_args: SmallVec::new(),
        });

        // Wildcard `match_view`: the target's `?y` binds to the pattern's `2`.
        let subst = kb
            .match_view(pattern, &term_view::TermIdView(target))
            .expect("wildcard match_view binds the target var");
        assert_eq!(
            kb.reify(var_y, &subst).expect_term(),
            two,
            "match_view must bind the target's ?y to the ground pattern's 2",
        );

        // One-directional `match_view_oneway`: the target var is inert → no match.
        assert!(
            kb.match_view_oneway(pattern, &term_view::TermIdView(target))
                .is_none(),
            "match_view_oneway must NOT bind a target var (the hypothesis-discharge break)",
        );
    }

    #[test]
    fn match_view_binds_vars_to_nested_value_entities() {
        // Pattern `Pair(?x, ?y)` matched against a runtime
        // `Pair(Entity{ inner(a: 1, b: "hi") }, Tuple(2, Entity{ leaf }))`.
        // Proves variables capture non-trivial structured Values out of
        // Substitution — the core WI-045/Q1 contract for external-source
        // bindings that must not be promoted to TermId.
        use crate::eval::value::Value;

        let mut kb = KnowledgeBase::new();
        crate::kb::load::register_prelude(&mut kb);
        kb.intern_positional_labels(2);
        let pair = kb.intern("Pair");
        let inner = kb.intern("Inner");
        let leaf = kb.intern("Leaf");
        let a_field = kb.intern("a");
        let b_field = kb.intern("b");

        let x_sym = kb.intern("x");
        let y_sym = kb.intern("y");
        let xv = kb.fresh_var(x_sym);
        let yv = kb.fresh_var(y_sym);
        let var_x = kb.alloc(Term::Var(Var::Global(xv)));
        let var_y = kb.alloc(Term::Var(Var::Global(yv)));
        let pattern = kb.alloc(Term::Fn {
            functor: pair,
            pos_args: SmallVec::from_slice(&[var_x, var_y]),
            named_args: SmallVec::new(),
        });

        let inner_val = Value::Entity {
            functor: inner,
            pos: Vec::new().into(),
            named: vec![(a_field, Value::Int(1)), (b_field, Value::Str("hi".into()))].into(),
        };
        let leaf_val = Value::Entity {
            functor: leaf,
            pos: Vec::new().into(),
            named: Vec::new().into(),
        };
        let nested_tuple = Value::Tuple {
            pos: vec![Value::Int(2), leaf_val.clone()].into(),
            named: Vec::new().into(),
        };
        let target = Value::Entity {
            functor: pair,
            pos: vec![inner_val.clone(), nested_tuple.clone()].into(),
            named: Vec::new().into(),
        };

        let subst = kb
            .match_view(pattern, &target)
            .expect("match should succeed");

        match subst.resolve_as_value(xv) {
            Some(Value::Entity { functor, named, .. }) => {
                assert_eq!(*functor, inner);
                assert_eq!(named.len(), 2);
                assert!(named
                    .iter()
                    .any(|(k, v)| *k == a_field && matches!(v, Value::Int(1))));
                assert!(named
                    .iter()
                    .any(|(k, v)| *k == b_field && matches!(v, Value::Str(s) if s == "hi")));
            }
            other => panic!("expected Value::Entity(Inner) for ?x, got {other:?}"),
        }

        match subst.resolve_as_value(yv) {
            Some(Value::Tuple { pos, .. }) => {
                assert_eq!(pos.len(), 2);
                assert!(matches!(pos[0], Value::Int(2)));
                match &pos[1] {
                    Value::Entity { functor, .. } => assert_eq!(*functor, leaf),
                    other => panic!("expected nested Leaf entity, got {other:?}"),
                }
            }
            other => panic!("expected Value::Tuple for ?y, got {other:?}"),
        }

        // Both variables bind to non-Term Values → resolve() returns None.
        assert!(!matches!(
            subst.resolve_as_value(xv),
            Some(Value::Term { .. })
        ));
        assert!(!matches!(
            subst.resolve_as_value(yv),
            Some(Value::Term { .. })
        ));
    }

    #[test]
    fn match_view_binds_vars_to_node_occurrence_children() {
        // WI-276: a `@[simp]` rule LHS `add(?a, ?b)` (TermId pattern) matches a
        // reflect Expr occurrence `Value::Node(add(1, 2))` and binds ?a/?b to
        // the child occurrences (identity preserved, not promoted to TermId).
        // This is the substrate that lets the typer-phase rewriting engine
        // (proposal 043) fire simp rules over expression occurrences.
        use crate::eval::value::Value;
        use crate::kb::node_occurrence::{Expr, NodeOccurrence};
        use crate::kb::term::Literal;
        use crate::span::{SourceId, SourceSpan};
        use std::rc::Rc;

        let mut kb = KnowledgeBase::new();
        let add = kb.intern("add");
        let a_sym = kb.intern("a");
        let b_sym = kb.intern("b");
        let av = kb.fresh_var(a_sym);
        let bv = kb.fresh_var(b_sym);
        let var_a = kb.alloc(Term::Var(Var::Global(av)));
        let var_b = kb.alloc(Term::Var(Var::Global(bv)));
        let pattern = kb.alloc(Term::Fn {
            functor: add,
            pos_args: SmallVec::from_slice(&[var_a, var_b]),
            named_args: SmallVec::new(),
        });

        let span = SourceSpan::new(SourceId::from_raw(0), 0, 10);
        let child_a = NodeOccurrence::new_expr(Expr::Const(Literal::Int(1)), span, None);
        let child_b = NodeOccurrence::new_expr(Expr::Const(Literal::Int(2)), span, None);
        let add_occ = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: add,
                pos_args: vec![Rc::clone(&child_a), Rc::clone(&child_b)],
                named_args: vec![],
                type_args: vec![],
            },
            span,
            None,
        );
        let target = Value::Node(add_occ);

        let subst = kb
            .match_view(pattern, &target)
            .expect("match should succeed");

        match subst.resolve_as_value(av) {
            Some(Value::Node(occ)) => {
                assert!(matches!(occ.as_expr(), Some(Expr::Const(Literal::Int(1)))));
                assert!(
                    Rc::ptr_eq(&occ, &child_a),
                    "?a should bind the same Rc child"
                );
            }
            other => panic!("expected Value::Node for ?a, got {other:?}"),
        }
        match subst.resolve_as_value(bv) {
            Some(Value::Node(occ)) => {
                assert!(matches!(occ.as_expr(), Some(Expr::Const(Literal::Int(2)))));
                assert!(
                    Rc::ptr_eq(&occ, &child_b),
                    "?b should bind the same Rc child"
                );
            }
            other => panic!("expected Value::Node for ?b, got {other:?}"),
        }
        // Non-Term bindings → narrowing to a term returns None (lineage preserved).
        assert!(!matches!(
            subst.resolve_as_value(av),
            Some(Value::Term { .. })
        ));
        assert!(!matches!(
            subst.resolve_as_value(bv),
            Some(Value::Term { .. })
        ));
    }

    #[test]
    fn wi342_value_carried_modify_c_arrow_reads_through_termview() {
        // WI-342 P1+P2 slice. Build a real `(Cell) -> Unit ! {-Modify[c]}` arrow
        // as a Value-carried occurrence spine: the `denoted(c)` carries an
        // Rc<NodeOccurrence>, so the carrier rule poisons every container up to
        // `arrow` — each is `NodeKind::Type` / `NodeKind::EffectExpr`, while
        // ground children (param/result/sort_ref/empty_row) stay hash-consed
        // `TermId`. Assert it reads back through `TermView` with the SAME functor
        // surface as its `Term::Fn` twin, and that the `denoted` is reached
        // (Rep A: via the type-specific `as_type` walk for `bindings`) carrying
        // the identity-bearing occurrence the producer built.
        use crate::kb::load::register_prelude;
        use crate::kb::node_occurrence::{Expr, TypeChild, TypeNode};
        use crate::kb::term_view::{TermView, ViewHead, ViewItem};
        use crate::span::{SourceId, SourceSpan};

        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 10);

        let c_sym = kb.intern("c");
        let modify_sym = kb.intern("Modify");
        let t_sym = kb.intern("T");
        let param_ty = kb.make_sort_ref_by_name("Cell");
        let result_ty = kb.make_sort_ref_by_name("Unit");

        // `modify_base` and `empty_row_tid` are ground children the Value-carried
        // spine reuses below. WI-366: the former ground "TermId twin" of the whole
        // arrow (built via the retired `make_denoted`) is gone — production never
        // builds a ground `denoted`, so the cross-carrier identity comparison it
        // fed was dead-path; the Value-form reads below stand on their own.
        let modify_base = kb.make_sort_ref(modify_sym);
        let empty_row_tid = kb.make_effect_expression_empty_row();

        let arrow_sym = kb.resolve_symbol("anthill.prelude.TypeExtractor.Arrow");
        let effects_rows_sym = kb.resolve_symbol("anthill.prelude.TypeExtractor.EffectsRows");
        let merge_sym = kb.resolve_symbol("anthill.prelude.EffectExpression.merge");
        let absent_sym = kb.resolve_symbol("anthill.prelude.EffectExpression.absent");

        let param_key = kb.intern("param");
        let result_key = kb.intern("result");
        let effects_key = kb.intern("effects");
        let effects_expr_key = kb.intern("effects_expr");
        let left_key = kb.intern("left");
        let right_key = kb.intern("right");
        let label_key = kb.intern("label");

        // ── Value-carried spine (the new producer builders). ──
        let denoted_occ = kb.make_denoted_occ_ref(c_sym, span, None);
        let param_occ = kb.make_parameterized_occ(
            TypeChild::Interned(modify_base),
            vec![(t_sym, TypeChild::Node(Rc::clone(&denoted_occ)))],
            span,
            None,
        );
        let absent_occ = kb.make_absent_occ(TypeChild::Node(Rc::clone(&param_occ)), span, None);
        let merge_occ = kb.make_merge_occ(
            TypeChild::Node(Rc::clone(&absent_occ)),
            TypeChild::Interned(empty_row_tid),
            span,
            None,
        );
        let effects_rows_occ =
            kb.make_effects_rows_occ(TypeChild::Node(Rc::clone(&merge_occ)), span, None);
        let arrow_occ = kb.make_arrow_occ(
            TypeChild::Interned(param_ty),
            TypeChild::Interned(result_ty),
            TypeChild::Node(Rc::clone(&effects_rows_occ)),
            None,
            span,
            None,
        );

        let functor_of = |h: &ViewHead| match h {
            ViewHead::Functor { functor, .. } => Some(*functor),
            _ => None,
        };

        // Carrier identity: the Value-form arrow head is the `Arrow` functor.
        let head = arrow_occ.head(&kb);
        assert_eq!(functor_of(&head), Some(arrow_sym));
        assert!(
            matches!(
                head,
                ViewHead::Functor {
                    named_arity: 3,
                    pos_arity: 0,
                    ..
                }
            ),
            "arrow exposes param/result/effects, got {head:?}",
        );

        // arrow.param / arrow.result are ground (no denoted) → hash-consed Terms.
        let p = arrow_occ.named_arg(&kb, param_key).expect("arrow.param");
        assert!(
            matches!(p, ViewItem::Term(t) if t == param_ty),
            "param ground, got {p:?}"
        );
        let r = arrow_occ.named_arg(&kb, result_key).expect("arrow.result");
        assert!(
            matches!(r, ViewItem::Term(t) if t == result_ty),
            "result ground, got {r:?}"
        );

        // Walk the poisoned spine through `TermView`, functor by functor.
        let eff = arrow_occ
            .named_arg(&kb, effects_key)
            .expect("arrow.effects");
        assert_eq!(functor_of(&eff.head(&kb)), Some(effects_rows_sym));

        let merge_v = eff
            .named_arg(&kb, effects_expr_key)
            .expect("effects_rows.effects_expr");
        assert_eq!(functor_of(&merge_v.head(&kb)), Some(merge_sym));

        // merge.left is poisoned (Node → absent); merge.right is the ground
        // `empty_row` (Term), proving ground subtrees stay hash-consed.
        let left = merge_v.named_arg(&kb, left_key).expect("merge.left");
        assert_eq!(functor_of(&left.head(&kb)), Some(absent_sym));
        let right = merge_v.named_arg(&kb, right_key).expect("merge.right");
        assert!(
            matches!(right, ViewItem::Term(t) if t == empty_row_tid),
            "merge.right is the ground empty_row Term, got {right:?}",
        );

        let paramd = left.named_arg(&kb, label_key).expect("absent.label");
        // WI-361: the parameterized carrier mirrors the term-backed `Fn{Modify, T}`
        // — its head functor IS the base sort `Modify` (no `parameterized` wrapper)
        // and the binding `T` reads as a named arg, so `TermView` reads the carrier
        // and its `Term::Fn` twin identically.
        assert_eq!(functor_of(&paramd.head(&kb)), Some(modify_sym));
        assert!(
            matches!(
                paramd.head(&kb),
                ViewHead::Functor {
                    named_arity: 1,
                    pos_arity: 0,
                    ..
                }
            ),
            "parameterized exposes its single binding T as a named arg, got {:?}",
            paramd.head(&kb),
        );

        // The binding value `T = denoted(c)` is reached as the named arg `T`,
        // carrying the identity-bearing occurrence (the poison source) — not a
        // hash-consed Term.
        let t_arg = paramd
            .named_arg(&kb, t_sym)
            .expect("parameterized.T binding");
        let ViewItem::Node(denoted_seen) = &t_arg else {
            panic!("binding value is the poisoned denoted Node, got {t_arg:?}");
        };
        assert!(
            Rc::ptr_eq(denoted_seen, &denoted_occ),
            "denoted Rc identity preserved"
        );

        // Storage is unchanged (`TypeNode::Parameterized { base, bindings }`); the
        // Rc identity of the carrier occurrence is preserved through the view.
        let ViewItem::Node(param_seen) = &paramd else {
            panic!("parameterized read as a Node occurrence, got {paramd:?}");
        };
        assert!(
            Rc::ptr_eq(param_seen, &param_occ),
            "view preserves Rc identity"
        );
        let TypeNode::Denoted { value } = denoted_seen.as_type().expect("denoted is a Type node")
        else {
            panic!("expected Denoted");
        };
        assert!(
            matches!(value.as_expr(), Some(Expr::Ref(s)) if *s == c_sym),
            "denoted carries the source Ref(c) occurrence, got {:?}",
            value.as_expr(),
        );
        // The carried occurrence is NOT a hash-consed Ref — it is an
        // identity-bearing NodeOccurrence (the whole point of the carrier rule).
        assert!(
            value.as_type().is_none() && value.as_expr().is_some(),
            "denoted value is an Expr-kind occurrence",
        );
    }

    #[test]
    fn match_term_equals_match_view_of_termidview() {
        // For TermId-backed targets, match_term and match_view produce
        // structurally-equivalent substitutions. Proves the wrapper is
        // semantically transparent on the fast path.
        use crate::kb::term_view::TermIdView;

        let mut kb = KnowledgeBase::new();
        let f = kb.intern("pair");
        let x_sym = kb.intern("x");
        let xv = kb.fresh_var(x_sym);
        let var_x = kb.alloc(Term::Var(Var::Global(xv)));
        let lit = kb.alloc(Term::Const(Literal::Int(7)));
        let pattern = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_slice(&[var_x, lit]),
            named_args: SmallVec::new(),
        });
        let a = kb.alloc(Term::Const(Literal::Int(3)));
        let target = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_slice(&[a, lit]),
            named_args: SmallVec::new(),
        });

        let via_term = kb.match_term(pattern, target).expect("match_term");
        let via_view = kb
            .match_view(pattern, &TermIdView(target))
            .expect("match_view");

        assert_eq!(
            via_term.resolve_as_value(xv).map(|v| v.expect_term()),
            via_view.resolve_as_value(xv).map(|v| v.expect_term())
        );
        assert_eq!(
            via_term.resolve_as_value(xv).map(|v| v.expect_term()),
            Some(a)
        );
    }

    #[test]
    fn subst_term_replaces_name() {
        let mut kb = KnowledgeBase::new();
        let t = kb.make_name_term("T");
        let int = kb.make_name_term("Int64");

        // Build Option(T) = Fn("Option", pos_args=[Fn("T",[])], named_args=[])
        let option_sym = kb.intern("Option");
        let option_t = kb.alloc(Term::Fn {
            functor: option_sym,
            pos_args: SmallVec::from_elem(t, 1),
            named_args: SmallVec::new(),
        });

        let result = kb.subst_term(option_t, t, int);
        match kb.get_term(result) {
            Term::Fn {
                functor, pos_args, ..
            } => {
                assert_eq!(*functor, option_sym);
                assert_eq!(pos_args.len(), 1);
                assert_eq!(pos_args[0], int);
            }
            other => panic!("expected Fn, got {:?}", other),
        }
    }

    #[test]
    fn subst_term_identity() {
        let mut kb = KnowledgeBase::new();
        let t = kb.make_name_term("T");
        let int = kb.make_name_term("Int64");
        let string = kb.make_name_term("String");

        // Substituting a name that doesn't appear should return the same term
        let result = kb.subst_term(t, int, string);
        assert_eq!(result, t);
    }

    #[test]
    fn subst_term_nested() {
        let mut kb = KnowledgeBase::new();
        let t = kb.make_name_term("T");
        let int = kb.make_name_term("Int64");

        // Build pair(T, T)
        let pair_sym = kb.intern("pair");
        let pair_tt = kb.alloc(Term::Fn {
            functor: pair_sym,
            pos_args: SmallVec::from_slice(&[t, t]),
            named_args: SmallVec::new(),
        });

        let result = kb.subst_term(pair_tt, t, int);
        match kb.get_term(result) {
            Term::Fn { pos_args, .. } => {
                // Both args should now be Int
                for &id in pos_args.iter() {
                    assert_eq!(id, int);
                }
            }
            other => panic!("expected Fn, got {:?}", other),
        }
    }

    #[test]
    fn query_by_pattern() {
        let mut kb = KnowledgeBase::new();
        let fact_sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        let parent_sym = kb.intern("parent");

        // Assert parent("alice", "bob") and parent("bob", "charlie")
        let alice = kb.alloc(Term::Const(Literal::String("alice".into())));
        let bob = kb.alloc(Term::Const(Literal::String("bob".into())));
        let charlie = kb.alloc(Term::Const(Literal::String("charlie".into())));

        let fact1 = kb.alloc(Term::Fn {
            functor: parent_sym,
            pos_args: SmallVec::from_slice(&[alice, bob]),
            named_args: SmallVec::new(),
        });
        let fact2 = kb.alloc(Term::Fn {
            functor: parent_sym,
            pos_args: SmallVec::from_slice(&[bob, charlie]),
            named_args: SmallVec::new(),
        });

        kb.assert_fact(fact1, fact_sort, domain, None, ClauseLabel::Runtime);
        kb.assert_fact(fact2, fact_sort, domain, None, ClauseLabel::Runtime);

        // Query: parent(?x, "bob") — should find only fact1
        let x_sym = kb.intern("x");
        let vid = kb.fresh_var(x_sym);
        let var_x = kb.alloc(Term::Var(Var::Global(vid)));
        let pattern = kb.alloc(Term::Fn {
            functor: parent_sym,
            pos_args: SmallVec::from_slice(&[var_x, bob]),
            named_args: SmallVec::new(),
        });

        let results = kb.query_view(&pattern);
        assert_eq!(results.len(), 1);
        let (_, ref s) = results[0];
        assert_eq!(
            s.resolve_as_value(vid).map(|v| v.expect_term()),
            Some(alice)
        );
    }

    #[test]
    fn query_view_matches_via_value_node_goal() {
        // WI-246: a `Value::Node` occurrence goal finds the same candidate(s)
        // as the equivalent `TermId` goal — the matcher reads the goal only
        // through `TermView`, so an occurrence goal needs no lowering to a
        // hash-consed term to be looked up in the discrim tree.
        use crate::eval::value::Value;
        let mut kb = KnowledgeBase::new();
        let fact_sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        let parent_sym = kb.intern("parent");
        let alice = kb.alloc(Term::Const(Literal::String("alice".into())));
        let bob = kb.alloc(Term::Const(Literal::String("bob".into())));
        let charlie = kb.alloc(Term::Const(Literal::String("charlie".into())));
        let fact1 = kb.alloc(Term::Fn {
            functor: parent_sym,
            pos_args: SmallVec::from_slice(&[alice, bob]),
            named_args: SmallVec::new(),
        });
        let fact2 = kb.alloc(Term::Fn {
            functor: parent_sym,
            pos_args: SmallVec::from_slice(&[bob, charlie]),
            named_args: SmallVec::new(),
        });
        kb.assert_fact(fact1, fact_sort, domain, None, ClauseLabel::Runtime);
        kb.assert_fact(fact2, fact_sort, domain, None, ClauseLabel::Runtime);

        // Goal `parent(?x, "bob")` built as a term, then materialized to an
        // occurrence and queried as a `Value::Node` — must match fact1 only,
        // binding ?x → "alice", identically to the `TermId` query.
        let x_sym = kb.intern("x");
        let vid = kb.fresh_var(x_sym);
        let var_x = kb.alloc(Term::Var(Var::Global(vid)));
        let pattern = kb.alloc(Term::Fn {
            functor: parent_sym,
            pos_args: SmallVec::from_slice(&[var_x, bob]),
            named_args: SmallVec::new(),
        });
        let term_hits = kb.query_view(&pattern);

        let occ = node_occurrence::materialize_from_handle(&kb, pattern);
        let node_hits = kb.query_view(&Value::Node(occ));

        assert_eq!(node_hits.len(), 1, "Value::Node goal matches one fact");
        assert_eq!(
            node_hits.len(),
            term_hits.len(),
            "same candidate count as TermId goal"
        );
        assert_eq!(node_hits[0].0, term_hits[0].0, "same matched rule/fact");
        assert_eq!(
            node_hits[0]
                .1
                .resolve_as_value(vid)
                .map(|v| v.expect_term()),
            Some(alice),
            "?x bound to \"alice\" via the occurrence goal",
        );
    }

    #[test]
    fn assert_rule_with_body() {
        let mut kb = KnowledgeBase::new();
        let rule_sort = ClauseKind::Rule;
        let domain = kb.intern("test");
        let parent_sym = kb.intern("parent");
        let grandparent_sym = kb.intern("grandparent");

        let x_sym = kb.intern("x");
        let y_sym = kb.intern("y");
        let z_sym = kb.intern("z");
        let vx = kb.fresh_var(x_sym);
        let vy = kb.fresh_var(y_sym);
        let vz = kb.fresh_var(z_sym);
        let var_x = kb.alloc(Term::Var(Var::Global(vx)));
        let var_y = kb.alloc(Term::Var(Var::Global(vy)));
        let var_z = kb.alloc(Term::Var(Var::Global(vz)));

        // grandparent(?x, ?z) :- parent(?x, ?y), parent(?y, ?z)
        let head = kb.alloc(Term::Fn {
            functor: grandparent_sym,
            pos_args: SmallVec::from_slice(&[var_x, var_z]),
            named_args: SmallVec::new(),
        });
        let b1 = kb.alloc(Term::Fn {
            functor: parent_sym,
            pos_args: SmallVec::from_slice(&[var_x, var_y]),
            named_args: SmallVec::new(),
        });
        let b2 = kb.alloc(Term::Fn {
            functor: parent_sym,
            pos_args: SmallVec::from_slice(&[var_y, var_z]),
            named_args: SmallVec::new(),
        });

        let rid = kb.assert_rule(head, vec![b1, b2], rule_sort, domain, None, ClauseLabel::Runtime);

        // body should have two atoms
        assert_eq!(kb.rule_body_nodes(rid).len(), 2);
        assert_eq!(kb.rule_head(rid), head);

        // fact_count should be 0, rule_count should be 1
        assert_eq!(kb.fact_count(), 0);
        assert_eq!(kb.rule_count(), 1);
    }

    #[test]
    fn query_rules_filters_facts() {
        let mut kb = KnowledgeBase::new();
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        let f_sym = kb.intern("f");

        // Assert a ground fact f(1)
        let v1 = kb.alloc(Term::Const(Literal::Int(1)));
        let fact_term = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_elem(v1, 1),
            named_args: SmallVec::new(),
        });
        kb.assert_fact(fact_term, sort, domain, None, ClauseLabel::Runtime);

        // Assert a rule f(?x) :- g(?x)
        let x_sym = kb.intern("x");
        let vx = kb.fresh_var(x_sym);
        let var_x = kb.alloc(Term::Var(Var::Global(vx)));
        let rule_head = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_elem(var_x, 1),
            named_args: SmallVec::new(),
        });
        let g_sym = kb.intern("g");
        let body_lit = kb.alloc(Term::Fn {
            functor: g_sym,
            pos_args: SmallVec::from_elem(var_x, 1),
            named_args: SmallVec::new(),
        });
        kb.assert_rule(rule_head, vec![body_lit], sort, domain, None, ClauseLabel::Runtime);

        // candidate selection should find both
        let q_sym = kb.intern("q");
        let qv = kb.fresh_var(q_sym);
        let var_q = kb.alloc(Term::Var(Var::Global(qv)));
        let pattern = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_elem(var_q, 1),
            named_args: SmallVec::new(),
        });
        let candidates = kb.query_view(&pattern);
        assert_eq!(candidates.len(), 2);

        // The resolver sees one fact and one bodied rule.
        assert_eq!(
            candidates
                .iter()
                .filter(|(rid, _)| !kb.is_fact(*rid))
                .count(),
            1,
        );
    }

    #[test]
    fn apply_subst_replaces_vars() {
        let mut kb = KnowledgeBase::new();
        let f_sym = kb.intern("f");
        let x_sym = kb.intern("x");
        let vid = kb.fresh_var(x_sym);
        let var_x = kb.alloc(Term::Var(Var::Global(vid)));
        let val = kb.alloc(Term::Const(Literal::Int(42)));

        let term = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_elem(var_x, 1),
            named_args: SmallVec::new(),
        });

        let mut s = subst::Substitution::new();
        s.bind(&kb, vid, val);
        let result = kb.apply_subst(term, &s);

        match kb.get_term(result) {
            Term::Fn { pos_args, .. } => {
                assert_eq!(pos_args[0], val);
            }
            other => panic!("expected Fn, got {:?}", other),
        }
    }

    #[test]
    fn collect_vars_finds_all() {
        let mut kb = KnowledgeBase::new();
        let f_sym = kb.intern("f");
        let x_sym = kb.intern("x");
        let y_sym = kb.intern("y");
        let vx = kb.fresh_var(x_sym);
        let vy = kb.fresh_var(y_sym);
        let var_x = kb.alloc(Term::Var(Var::Global(vx)));
        let var_y = kb.alloc(Term::Var(Var::Global(vy)));

        let term = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_slice(&[var_x, var_y, var_x]),
            named_args: SmallVec::new(),
        });

        let vars = kb.collect_vars(&term);
        assert_eq!(vars.len(), 2);
        assert!(vars.contains(&vx));
        assert!(vars.contains(&vy));
    }

    #[test]
    fn retract_releases_body_terms() {
        let mut kb = KnowledgeBase::new();
        let sort = ClauseKind::Rule;
        let domain = kb.intern("test");
        let f_sym = kb.intern("f");
        let g_sym = kb.intern("g");

        let val = kb.alloc(Term::Const(Literal::Int(99)));
        let head = kb.alloc(Term::Fn {
            functor: f_sym,
            pos_args: SmallVec::from_elem(val, 1),
            named_args: SmallVec::new(),
        });
        let body_lit = kb.alloc(Term::Fn {
            functor: g_sym,
            pos_args: SmallVec::from_elem(val, 1),
            named_args: SmallVec::new(),
        });

        let rid = kb.assert_rule(head, vec![body_lit], sort, domain, None, ClauseLabel::Runtime);
        assert_eq!(kb.rule_count(), 1);

        kb.retract(rid);
        assert_eq!(kb.rule_count(), 0);
        assert_eq!(kb.fact_count(), 0);
    }
}

/// WI-518: a guard riding an occurrence (`Value::Node`) leaf now RESOLVES through
/// `resolve_goals`, carrier-neutrally, exactly as a term leaf does — the WI-514
/// gate (which used to report such a guard `Gated` / refuse the assertion / panic)
/// has dissolved. These tests are the spike turned into regressions: an occurrence
/// self-loop constraint `no edge(?p, ?p)` lowered through the new `Vec<Value>` path
/// matches real self-loop facts, excludes non-self-loops, and enforces at both the
/// post-load `check_all_guards` pass and the per-assert runtime path.
#[cfg(test)]
mod wi518_occurrence_guard_resolution_tests {
    use super::*;
    use crate::eval::value::Value;
    use crate::intern::Symbol;
    use crate::kb::node_occurrence::{Expr, NodeOccurrence};
    use crate::span::{SourceId, SourceSpan};
    use smallvec::SmallVec;
    use std::rc::Rc;

    fn span() -> SourceSpan {
        SourceSpan::new(SourceId::from_raw(0), 0, 0)
    }

    /// Register a `LogicalQuery` constructor symbol under its qualified name
    /// (`anthill.reflect.LogicalQuery.<short>`) and return it — mirroring the
    /// loader's `logical_query_ctor`. WI-513: the guard engine dispatches by the
    /// interned qualified `LogicalQuerySymbols`, so a guard built in a bare KB must
    /// use the SAME qualified symbol `LogicalQuerySymbols::resolve` will look up
    /// (an `intern("no_q")` short name would not match). Field-key symbols
    /// (`condition`/`body`/`term`/…) stay short-name interned — both sides intern
    /// them identically.
    fn lq_ctor(kb: &mut KnowledgeBase, short: &str) -> Symbol {
        let qn = format!("anthill.reflect.LogicalQuery.{short}");
        let root_scope = kb.global_scope();
        kb.symbols
            .define(short, &qn, SymbolKind::Operation, root_scope)
    }

    /// Build `no_q(condition: pattern_query(term: <leaf>), body: empty_query)` — a
    /// quantified guard around `leaf` (the top level is a quantifier so
    /// `evaluate_guard` descends into the shared lowerer). The leaf is any goal
    /// `Value`: a `Value::Term` for the hash-consed case, a `Value::Node` for an
    /// occurrence goal.
    fn no_q_guard(kb: &mut KnowledgeBase, leaf: Value) -> Value {
        let no_q = lq_ctor(kb, "no_q");
        let condition = kb.intern("condition");
        let body = kb.intern("body");
        let pattern_query = lq_ctor(kb, "pattern_query");
        let term = kb.intern("term");
        let empty_query = lq_ctor(kb, "empty_query");

        let pq = Value::Entity {
            functor: pattern_query,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(vec![(term, leaf)]),
        };
        let empty = Value::Entity {
            functor: empty_query,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };
        Value::Entity {
            functor: no_q,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(vec![(condition, pq), (body, empty)]),
        }
    }

    /// The occurrence goal `edge(?p, ?p)` — a self-loop pattern carrying a SHARED
    /// `Value::Node` variable across both positional slots, as a `denoted`
    /// occurrence would. This is the leaf the WI-514 gate used to refuse; WI-518
    /// resolves it.
    fn edge_self_loop_occurrence(kb: &mut KnowledgeBase) -> Value {
        let edge = kb.intern("edge");
        let p = kb.intern("p");
        let vid = kb.fresh_var(p);
        let var_occ = NodeOccurrence::new_expr(Expr::Var(Var::Global(vid)), span(), None);
        let ctor = NodeOccurrence::new_expr(
            Expr::Constructor {
                name: edge,
                pos_args: vec![var_occ.clone(), var_occ],
                named_args: Vec::new(),
                from_projection: false,
                recv_type: None,
                type_args: Vec::new(),
            },
            span(),
            None,
        );
        Value::Node(ctor)
    }

    /// Assert a ground `edge(from, to)` fact (both args nullary atoms).
    fn assert_edge(kb: &mut KnowledgeBase, domain: Symbol, from: &str, to: &str) -> RuleId {
        let edge = kb.intern("edge");
        let from_t = kb.make_name_term(from);
        let to_t = kb.make_name_term(to);
        let fact = kb.alloc(Term::Fn {
            functor: edge,
            pos_args: SmallVec::from_slice(&[from_t, to_t]),
            named_args: SmallVec::new(),
        });
        kb.assert_fact(fact, ClauseKind::Fact, domain, None, ClauseLabel::Runtime)
    }

    /// The spike: a `no edge(?p, ?p)` guard whose condition is an OCCURRENCE leaf
    /// resolves through `resolve_goals` and is VIOLATED by a real self-loop fact
    /// (`edge(n1, n1)`) — never reported `Gated`. The shared `?p` is what makes
    /// the match a genuine self-loop check, not a blanket `edge` match.
    #[test]
    fn occurrence_self_loop_guard_violated_by_self_loop() {
        let mut kb = KnowledgeBase::new();
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        assert_edge(&mut kb, domain, "n1", "n1"); // a self-loop
        assert_edge(&mut kb, domain, "n2", "n3"); // not a self-loop

        let leaf = edge_self_loop_occurrence(&mut kb);
        let query = no_q_guard(&mut kb, leaf);
        let src = test_guard_source(&mut kb, "no_self_loop");
        kb.add_guard_from(query, src);

        assert_eq!(
            kb.check_all_guards(),
            vec![GuardCheck::Violated(test_guard_source(&mut kb, "no_self_loop"))],
            "an occurrence self-loop leaf must RESOLVE and be violated by edge(n1, n1)",
        );
    }

    /// The exclusion half: with only a NON-self-loop fact (`edge(n2, n3)`), the same
    /// occurrence guard `no edge(?p, ?p)` resolves to zero matches and HOLDS — the
    /// shared `?p` correctly excludes `edge(n2, n3)`.
    #[test]
    fn occurrence_self_loop_guard_holds_without_self_loop() {
        let mut kb = KnowledgeBase::new();
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        assert_edge(&mut kb, domain, "n2", "n3"); // not a self-loop

        let leaf = edge_self_loop_occurrence(&mut kb);
        let query = no_q_guard(&mut kb, leaf);
        let src = test_guard_source(&mut kb, "no_self_loop");
        kb.add_guard_from(query, src);

        assert_eq!(
            kb.check_all_guards(),
            vec![GuardCheck::Holds],
            "an occurrence self-loop leaf must exclude edge(n2, n3) and hold",
        );
    }

    /// The per-assert runtime path (the one that USED to panic on an occurrence
    /// guard): with the `no edge(?p, ?p)` guard wired to the `Graph` sort,
    /// `assert_checked` of a self-loop fact resolves the occurrence guard, finds the
    /// just-inserted self-loop, and REJECTS the fact (returns `None`) — enforcing
    /// the invariant rather than panicking.
    #[test]
    fn occurrence_guard_enforced_at_assert_checked() {
        let mut kb = KnowledgeBase::new();
        // WI-922: the guard TRIGGER SORT and the clause KIND are separate
        // arguments now; this test used one value for both.
        let trigger_sort = kb.intern("Graph");
        let domain = kb.intern("test");

        let leaf = edge_self_loop_occurrence(&mut kb);
        let query = no_q_guard(&mut kb, leaf);
        let src = test_guard_source(&mut kb, "no_self_loop");
        let cid = kb.add_guard_from(query, src);
        // The synthetic occurrence query carries no resolvable trigger sort, so wire
        // the guard to the asserted fact's sort by hand (the per-assert lookup keys
        // on `guards_by_sort`).
        kb.guards_by_sort
            .entry(Decl::of(trigger_sort))
            .or_default()
            .push(cid.index());

        let edge = kb.intern("edge");
        let n1 = kb.make_name_term("n1");
        let self_loop = kb.alloc(Term::Fn {
            functor: edge,
            pos_args: SmallVec::from_slice(&[n1, n1]),
            named_args: SmallVec::new(),
        });
        let rid = kb.assert_checked(
            self_loop,
            ClauseKind::Fact,
            trigger_sort,
            domain,
            None,
            ClauseLabel::Runtime,
        );
        assert!(
            rid.is_none(),
            "asserting a self-loop under `no edge(?p, ?p)` must be rejected (None), not panic",
        );
    }

    /// A term-leaf guard is unaffected: `no_q` with no matching facts holds.
    /// Guards against the carrier-neutral port regressing ordinary term constraints.
    #[test]
    fn term_leaf_guard_still_evaluates() {
        let mut kb = KnowledgeBase::new();
        // A hash-consed TermId leaf (a nullary `widget` atom) — never matched by
        // any fact, so `no_q` holds.
        let widget = kb.intern("widget");
        let leaf_term = kb.alloc(Term::Fn {
            functor: widget,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        let query = no_q_guard(&mut kb, Value::term(leaf_term));
        let src = test_guard_source(&mut kb, "term_constraint");
        kb.add_guard_from(query, src);

        assert_eq!(
            kb.check_all_guards(),
            vec![GuardCheck::Holds],
            "a term-leaf `no_q` with no matching facts must hold",
        );
    }

    /// `lower_logical_query`'s RECURSIVE `conjunction` arm threads goal `Value`s
    /// carrier-neutrally: a term leaf on the left, an occurrence leaf on the right.
    /// Both must lower and resolve — with a matching `flag()` fact and a self-loop
    /// `edge(n1, n1)`, the conjunction succeeds and the `no_q` is violated. (The
    /// WI-514 gate used to refuse the whole conjunction for the occurrence leaf.)
    #[test]
    fn conjunction_with_occurrence_leaf_resolves() {
        let mut kb = KnowledgeBase::new();
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        assert_edge(&mut kb, domain, "n1", "n1");
        // A nullary `flag()` fact for the term-leaf side.
        let flag = kb.intern("flag");
        let flag_fact = kb.alloc(Term::Fn {
            functor: flag,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        kb.assert_fact(flag_fact, sort, domain, None, ClauseLabel::Runtime);

        let no_q = lq_ctor(&mut kb, "no_q");
        let condition = kb.intern("condition");
        let body = kb.intern("body");
        let conjunction = lq_ctor(&mut kb, "conjunction");
        let left = kb.intern("left");
        let right = kb.intern("right");
        let pattern_query = lq_ctor(&mut kb, "pattern_query");
        let term = kb.intern("term");
        let empty_query = lq_ctor(&mut kb, "empty_query");

        // Left: a hash-consed `flag()` term leaf.
        let flag_leaf = kb.alloc(Term::Fn {
            functor: flag,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        let pq_term = Value::Entity {
            functor: pattern_query,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(vec![(term, Value::term(flag_leaf))]),
        };
        // Right: the occurrence self-loop leaf.
        let pq_occ = Value::Entity {
            functor: pattern_query,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(vec![(term, edge_self_loop_occurrence(&mut kb))]),
        };
        let conj = Value::Entity {
            functor: conjunction,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(vec![(left, pq_term), (right, pq_occ)]),
        };
        let empty = Value::Entity {
            functor: empty_query,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };
        let query = Value::Entity {
            functor: no_q,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(vec![(condition, conj), (body, empty)]),
        };
        let src = test_guard_source(&mut kb, "conj_constraint");
        kb.add_guard_from(query, src);

        assert_eq!(
            kb.check_all_guards(),
            vec![GuardCheck::Violated(test_guard_source(&mut kb, "conj_constraint"))],
            "a conjunction mixing a term leaf and an occurrence leaf must resolve and be violated",
        );
    }
}

/// WI-628 (deferred half): the EAGER constraint / quantifier guards must not read
/// an `is_empty()` / short count from a DEPTH-TRUNCATED search as a verdict. A
/// `loop(?x) :- loop(?x)` recursion never terminates, so any guard resolving
/// `loop(a)` TRUNCATES at the default depth budget — the empty result is UNDECIDED,
/// and `check_all_guards` must report `GuardCheck::Undecidable` (which the loader
/// routes to a load-BLOCKING `ConstraintUndecidable`), NOT a silent `Holds`.
/// Contrast fixtures over a COMPLETE empty search confirm the flag does not
/// over-trigger. The `forall` `not(body)` truncation path (piece a) is covered at
/// the resolve layer by
/// `wi628_naf_truncation_propagates_to_outer_stream_under_definite_only`.
#[cfg(test)]
mod wi628_guard_truncation_tests {
    use super::*;
    use crate::eval::value::Value;
    use crate::intern::Symbol;
    use smallvec::SmallVec;
    use std::rc::Rc;

    /// Register a `LogicalQuery` ctor under its qualified name (mirrors the loader
    /// / the wi518 `lq_ctor`, so `LogicalQuerySymbols::resolve` finds it).
    fn lq_ctor(kb: &mut KnowledgeBase, short: &str) -> Symbol {
        let qn = format!("anthill.reflect.LogicalQuery.{short}");
        let root_scope = kb.global_scope();
        kb.symbols
            .define(short, &qn, SymbolKind::Operation, root_scope)
    }

    /// Assert `loop(?x) :- loop(?x)` — a non-terminating recursion that TRUNCATES at
    /// the depth budget for any ground `loop(_)` query (it never refutes).
    fn assert_loop_rule(kb: &mut KnowledgeBase, domain: Symbol) {
        let loop_sym = kb.intern("loop");
        let x = kb.intern("x");
        let vx = kb.fresh_var(x);
        let var_x = kb.alloc(Term::Var(Var::Global(vx)));
        let head = kb.alloc(Term::Fn {
            functor: loop_sym,
            pos_args: SmallVec::from_elem(var_x, 1),
            named_args: SmallVec::new(),
        });
        let body = kb.alloc(Term::Fn {
            functor: loop_sym,
            pos_args: SmallVec::from_elem(var_x, 1),
            named_args: SmallVec::new(),
        });
        kb.assert_rule(head, vec![body], ClauseKind::Rule, domain, None, ClauseLabel::Runtime);
    }

    /// A `Value::Term` leaf `functor(atom)` where `atom` is a nullary name term.
    fn unary_leaf(kb: &mut KnowledgeBase, functor: &str, atom: &str) -> Value {
        let f = kb.intern(functor);
        let a = kb.make_name_term(atom);
        let t = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(a, 1),
            named_args: SmallVec::new(),
        });
        Value::term(t)
    }

    fn pattern_query(kb: &mut KnowledgeBase, leaf: Value) -> Value {
        let pq = lq_ctor(kb, "pattern_query");
        let term = kb.intern("term");
        Value::Entity {
            functor: pq,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(vec![(term, leaf)]),
        }
    }

    fn entity(kb: &mut KnowledgeBase, short: &str, named: Vec<(Symbol, Value)>) -> Value {
        let f = lq_ctor(kb, short);
        Value::Entity {
            functor: f,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(named),
        }
    }

    /// `negation(query: pattern_query(term: leaf))`.
    fn negation_guard(kb: &mut KnowledgeBase, leaf: Value) -> Value {
        let query = kb.intern("query");
        let pq = pattern_query(kb, leaf);
        entity(kb, "negation", vec![(query, pq)])
    }

    /// `no_q(condition: pattern_query(term: leaf), body: empty_query)`.
    fn no_q_guard(kb: &mut KnowledgeBase, leaf: Value) -> Value {
        let condition = kb.intern("condition");
        let body = kb.intern("body");
        let pq = pattern_query(kb, leaf);
        let empty = entity(kb, "empty_query", Vec::new());
        entity(kb, "no_q", vec![(condition, pq), (body, empty)])
    }

    /// `forall_q(condition: pattern_query(term: leaf))` — no body, so no synthesized
    /// `not(...)`; the CONDITION goals drive the (truncating) search.
    fn forall_condition_guard(kb: &mut KnowledgeBase, leaf: Value) -> Value {
        let condition = kb.intern("condition");
        let pq = pattern_query(kb, leaf);
        entity(kb, "forall_q", vec![(condition, pq)])
    }

    /// Assert `check_all_guards` yielded exactly one `Undecidable(label, reason)`.
    fn expect_undecidable(checks: &[GuardCheck], label: &str) {
        match checks {
            [GuardCheck::Undecidable(GuardSource::Written { label: l, .. }, detail)] => {
                assert_eq!(
                    l.as_str(),
                    label,
                    "undecidable finding carries the source label"
                );
                assert!(
                    detail.contains("undecidable"),
                    "reason should name the undecidability: {detail}"
                );
            }
            other => panic!("expected [Undecidable(Some({label:?}), _)], got {other:?}"),
        }
    }

    fn loop_kb() -> (KnowledgeBase, Symbol) {
        let mut kb = KnowledgeBase::new();
        let domain = kb.intern("test");
        assert_loop_rule(&mut kb, domain);
        (kb, domain)
    }

    #[test]
    fn negation_guard_over_truncated_search_is_undecidable() {
        let (mut kb, _domain) = loop_kb();
        let leaf = unary_leaf(&mut kb, "loop", "a");
        let guard = negation_guard(&mut kb, leaf);
        let src = test_guard_source(&mut kb, "no_loop");
        kb.add_guard_from(guard, src);
        expect_undecidable(&kb.check_all_guards(), "no_loop");
    }

    #[test]
    fn negation_guard_over_complete_empty_search_holds() {
        // Contrast: `g(a)` is undefined, so its search COMPLETES empty — the
        // negation holds DEFINITELY and must NOT be flagged undecidable, even
        // though the KB also contains the truncating `loop` rule (no over-trigger).
        let (mut kb, _domain) = loop_kb();
        let leaf = unary_leaf(&mut kb, "g", "a");
        let guard = negation_guard(&mut kb, leaf);
        let src = test_guard_source(&mut kb, "no_g");
        kb.add_guard_from(guard, src);
        assert_eq!(kb.check_all_guards(), vec![GuardCheck::Holds]);
    }

    #[test]
    fn no_q_count_guard_over_truncated_search_is_undecidable() {
        // `no_q` (min=0, max=0) that found nothing might have missed a witness in a
        // branch cut at the depth limit — undecidable, not a silent hold.
        let (mut kb, _domain) = loop_kb();
        let leaf = unary_leaf(&mut kb, "loop", "a");
        let guard = no_q_guard(&mut kb, leaf);
        let src = test_guard_source(&mut kb, "no_loop_count");
        kb.add_guard_from(guard, src);
        expect_undecidable(&kb.check_all_guards(), "no_loop_count");
    }

    #[test]
    fn forall_guard_over_truncated_condition_is_undecidable() {
        let (mut kb, _domain) = loop_kb();
        let leaf = unary_leaf(&mut kb, "loop", "a");
        let guard = forall_condition_guard(&mut kb, leaf);
        let src = test_guard_source(&mut kb, "forall_loop");
        kb.add_guard_from(guard, src);
        expect_undecidable(&kb.check_all_guards(), "forall_loop");
    }
}

/// WI-913 — the invariant the host-name routing rests on. Its own module because it
/// loads the stdlib AND `anthill-stl` (which `kb::tests` does not) and because what
/// it asserts is a property of the whole symbol population, not of a fixture.
#[cfg(test)]
mod wi913_host_name_ladder_tests {
    use super::*;
    use crate::intern::SymbolKind;

    /// WI-913 — THE POPULATION CHECK that makes routing the host-name positions
    /// through [`KnowledgeBase::resolve_name_in_global`] safe rather than merely
    /// plausible.
    ///
    /// Those positions used to read `by_qualified_name` directly, so every dotted
    /// name a load produces was reachable by definition. The ladder is a different
    /// question: since WI-1075 an unmarked dotted path is the RELATIVE reading, and
    /// it also refuses fields and `internal` names. So the routing is only sound if
    /// the two agree over the names a real KB holds — and "the suite is green" cannot
    /// say that, because no fixture names more than a handful.
    ///
    /// MEASURED over stdlib + `anthill-stl`: 2638 dotted qualified names, of which
    /// 441 the ladder does not reach — 436 fields (`resolve_dotted_in_kb`'s
    /// `not_a_field`, applied to the whole ladder by WI-1075) and 5 `internal` (its
    /// `VisibleOnly` pass). ZERO otherwise, and zero that resolve to a DIFFERENT
    /// symbol. This asserts that residue: a name that goes missing for any other
    /// reason is a capability the routing dropped silently.
    ///
    /// An operation's place is a third reason (WI-20261023-GJVVW): a parameter, a type
    /// parameter, `result` or a callback's place is named by a path inside its operation
    /// only, and `<global>` is inside none. MEASURED 2026-10-25: of 3013 dotted names,
    /// 474 fields, 14 `internal`, 1208 operation places.
    ///
    /// Deliberately not asserting the counts themselves — the stdlib grows, and a
    /// count would fail for the wrong reason. The claim is the CLASSIFICATION.
    #[test]
    fn wi913_every_dotted_name_is_reachable_or_explained() {
        let kb = crate::kb::test_support::load_stdlib(None);
        let global = kb.global_scope();
        let dotted: Vec<(String, Symbol)> = kb
            .symbols
            .by_qualified_name
            .iter()
            .filter(|(n, _)| n.contains('.'))
            .map(|(n, s)| (n.clone(), *s))
            .collect();
        assert!(
            dotted.len() > 1000,
            "premise: a stdlib + anthill-stl load carries a real population of dotted \
             names, got {}",
            dotted.len(),
        );

        let mut unexplained: Vec<String> = Vec::new();
        let mut wrong_symbol: Vec<String> = Vec::new();
        for (name, expected) in &dotted {
            match crate::kb::load::resolve_name_in_kb(&kb, name, global) {
                crate::intern::ResolveResult::Found(sym) if sym == *expected => {}
                crate::intern::ResolveResult::Found(sym) => {
                    wrong_symbol.push(format!("{name} -> {}", kb.qualified_name_of(sym)))
                }
                crate::intern::ResolveResult::Ambiguous(..) => {
                    unexplained.push(format!("{name} (ambiguous)"))
                }
                crate::intern::ResolveResult::NotFound => {
                    let is_field = kb.has_kind(*expected, SymbolKind::Field);
                    let visible = kb.symbols.internal_visible_from(*expected, global);
                    let is_place = kb.symbols.is_operation_place(*expected);
                    if !is_field && visible && !is_place {
                        unexplained.push(format!("{name} kinds={:?}", kb.kinds(*expected)));
                    }
                }
            }
        }
        unexplained.sort();
        wrong_symbol.sort();
        assert!(
            wrong_symbol.is_empty(),
            "the ladder bound a dotted name to a DIFFERENT symbol than its own \
             qualified-name entry: {wrong_symbol:?}",
        );
        assert!(
            unexplained.is_empty(),
            "a dotted name is unreachable at <global> for a reason other than being a \
             field, `internal` or an operation's place — the host-name positions lost it \
             silently: \
             {unexplained:?}",
        );
    }
}

/// WI-20260902-JB6RS step 1 — a constructor's TYPE FACE answers every question about its
/// DECLARATION exactly as the constructor does; only term identity tells them apart.
#[cfg(test)]
mod jb6rs_type_face_reads_the_declaration_tests {
    //! The fixture mints the faces through the guarded entry point,
    //! [`KnowledgeBase::type_face_of`], over the three shapes a
    //! constructor is declared in: sort-nested (`Colour.red`, `Colour.green`), eponymous
    //! (`sort Foo … entity Foo(…) … end`) and free-standing (`entity Bar(…)`).
    //!
    //! BACKED OUT, each half alone:
    //!  * `Decl::of` keeping the bit (`Decl(sym)`): every declaration-keyed read misses
    //!    for a face — the field, parent, children and kind rows fail.
    //!  * `strict_parent_sort` comparing against `functor` unmasked: the eponymous
    //!    `Foo†` reports `Foo` as a strict parent of itself.
    //!  * `canonical_sym` dropping the face: its row fails; `canonical_sort_sym`
    //!    returning the face: the row after it fails.
    //!  * `named_requirement_slots` or `requirement_sort_named` missing for a face (as
    //!    when their tables were keyed by `Symbol`): `Foo`'s named-slot rows fail;
    //!    `sort_has_constructors` reading the face itself: `red`'s data-sort row fails.
    //! The plain-sort rows pass either way, BY DESIGN: a sort with no constructor of its
    //! name never gets a face, and that is what they pin.
    use super::*;
    use crate::kb::term::Term;

    const SRC: &str = "namespace jb6rs.faces
  import anthill.prelude.{Int64, Ord}
  enum Colour
    entity red
    entity green(v: Int64)
  end
  sort Foo
    sort X = ?
    requires O: Ord[X]
    entity Foo(a: X)
  end
  entity Bar(n: Int64)
end
";

    fn field_names(kb: &KnowledgeBase, s: Symbol) -> Option<Vec<Symbol>> {
        kb.entity_field_types(s).map(|v| v.iter().map(|(f, _)| *f).collect())
    }

    fn sorted(mut v: Vec<Symbol>) -> Vec<Symbol> {
        v.sort_by_key(|s| s.to_bits());
        v
    }

    #[test]
    fn a_type_face_answers_what_its_declaration_answers() {
        let mut kb = crate::kb::test_support::load_stdlib(Some(SRC));
        let sym = |kb: &KnowledgeBase, qn: &str| {
            kb.try_resolve_symbol(qn).unwrap_or_else(|| panic!("{qn} resolves"))
        };
        let colour = sym(&kb, "jb6rs.faces.Colour");
        for qn in [
            "jb6rs.faces.Colour.red",
            "jb6rs.faces.Colour.green",
            "jb6rs.faces.Foo",
            "jb6rs.faces.Bar",
        ] {
            let c = sym(&kb, qn);
            let face = kb.type_face_of(c);
            assert!(face.is_type_face() && face != c, "{qn}: a constructor has a type face");
            assert_eq!(kb.type_face_of(face), face, "{qn}: idempotent");

            assert_eq!(kb.sort_kind(face), kb.sort_kind(c), "{qn}: sort_kind");
            assert_eq!(kb.sort_of_constructor(face), kb.sort_of_constructor(c), "{qn}: parent");
            assert_eq!(kb.strict_parent_sort(face), kb.strict_parent_sort(c), "{qn}: strict parent");
            assert_eq!(field_names(&kb, face), field_names(&kb, c), "{qn}: field types");
            assert_eq!(kb.entity_field_names(face), kb.entity_field_names(c), "{qn}: field names");
            assert!(!kb.is_constructor_symbol(face), "{qn}: a type face is never a constructor");
            assert_eq!(kb.is_constructor_symbol(face.plain()), kb.is_constructor_symbol(c), "{qn}: its declaration is");
            assert_eq!(kb.is_free_standing_entity(face), kb.is_free_standing_entity(c), "{qn}: free-standing");
            assert_eq!(kb.type_arg_owner(face), kb.type_arg_owner(c), "{qn}: type-arg owner");
            assert_eq!(kb.sort_of_head(face), kb.sort_of_head(c), "{qn}: trigger sort");
            assert_eq!(kb.sort_children(face), kb.sort_children(c), "{qn}: children");
            assert_eq!(kb.sort_has_constructors(face), kb.sort_has_constructors(c), "{qn}: a data sort");
            let binders = |kb: &KnowledgeBase, s: Symbol| {
                kb.named_requirement_slots(s).iter().map(|slot| slot.binder).collect::<Vec<_>>()
            };
            assert_eq!(binders(&kb, face), binders(&kb, c), "{qn}: named requirement slots");
            assert_eq!(
                kb.requirement_sort_named(face, "O"),
                kb.requirement_sort_named(c, "O"),
                "{qn}: the sort a named requirement requires"
            );
            assert_eq!(
                sorted(kb.field_constructors_of_sort(face)),
                sorted(kb.field_constructors_of_sort(c)),
                "{qn}: field constructors"
            );
            assert_eq!(kb.type_param_syms_of(face), kb.type_param_syms_of(c), "{qn}: type params");
            assert_eq!(kb.canonical_sym(face), face, "{qn}: canonicalizing keeps the face");
            assert_eq!(kb.canonical_sort_sym(face), c, "{qn}: the sort is the declaration");

            // And the relation a type term reaches through its head.
            let face_t = kb.alloc(Term::Ref(face));
            let c_t = kb.alloc(Term::Ref(c));
            let parent = kb.sort_of_constructor(c).expect("a constructor has a parent");
            let parent_t = kb.alloc(Term::Ref(parent));
            assert_eq!(kb.is_entity_of(face_t, parent_t), kb.is_entity_of(c_t, parent_t), "{qn}: entity-of");
            // An instance is an entity of its OWN type, nested or not — `red` of `red†`
            // as `Foo` of `Foo†` (BACKED OUT: drop the `sub_sym` arm in
            // `is_entity_of_view`, and the nested rows fail while `Foo` and `Bar` pass
            // through their self-parent).
            assert!(kb.is_entity_of(c_t, face_t), "{qn}: an instance is of its own type");
        }

        // The eponymous constructor is its own parent, and so is not a strict child of
        // itself through either face.
        let foo = sym(&kb, "jb6rs.faces.Foo");
        assert_eq!(kb.strict_parent_sort(kb.type_face_of(foo)), None);
        // What makes the named-slot rows above a measurement and not `[] == []`.
        assert!(!kb.named_requirement_slots(foo).is_empty(), "the fixture's `Foo` names a requirement slot");
        // The nested one names its enum, through either face.
        let red = sym(&kb, "jb6rs.faces.Colour.red");
        assert_eq!(kb.sort_of_constructor(kb.type_face_of(red)), Some(colour));
        assert_eq!(kb.constructors_of_sort(colour).len(), 2);

        // A sort with no constructor of its name has ONE face.
        for qn in ["jb6rs.faces.Colour", "anthill.prelude.Int64"] {
            let s = sym(&kb, qn);
            assert_eq!(kb.type_face_of(s), s, "{qn}: no constructor, no second face");
        }
    }

    /// Step 2 — a constructor's type and its instance are NEVER ONE TERM, through every
    /// reader that decides by matching: the store, the structural comparator, the
    /// discrimination tree with unify, the map key and the printer. Measured at
    /// HEAD before the faces: `fact held(Foo[X = Int64])` WAS found by
    /// `:- held(Foo(X: ?v))` — the two shared a functor and, here, a label.
    ///
    /// BACKED OUT:
    ///  * the face arm of `nullary_name_canons_to_ref`: `Fn{Foo†}` and `Ref(Foo†)` are
    ///    two terms (the eponymous and free-standing rows; `red†` has no `Sort` kind
    ///    and canonicalizes either way);
    ///  * the face guard of `is_entity_constructor`, or the face arm of
    ///    `is_type_value_head`: the predicate rows;
    ///  * the face arms of the printer: the print rows.
    /// The identity rows (store, comparator, tree, map key) pass with or without this
    /// step's code, BY DESIGN — they are what step 0's bit buys, and fail only if
    /// `Symbol`'s equality stopped seeing it.
    #[test]
    fn a_type_face_and_its_constructor_are_never_one_term() {
        use crate::eval::map_arena::MapKey;
        use crate::eval::value::Value;
        use crate::kb::term::Var;
        use crate::persistence::print::TermPrinter;
        use smallvec::SmallVec;

        let mut kb = crate::kb::test_support::load_stdlib(Some(SRC));
        let sym = |kb: &KnowledgeBase, qn: &str| kb.try_resolve_symbol(qn).unwrap_or_else(|| panic!("{qn}"));
        let fn0 = |kb: &mut KnowledgeBase, f: Symbol| {
            kb.alloc(Term::Fn { functor: f, pos_args: SmallVec::new(), named_args: SmallVec::new() })
        };
        let unary = |kb: &mut KnowledgeBase, f: Symbol, a: TermId| {
            kb.alloc(Term::Fn { functor: f, pos_args: SmallVec::from_elem(a, 1), named_args: SmallVec::new() })
        };
        let held = kb.intern("jb6rs.held");
        let domain = kb.intern("jb6rs");
        let config = resolve::ResolveConfig { max_solutions: 4, ..resolve::ResolveConfig::default() };

        for qn in ["jb6rs.faces.Colour.red", "jb6rs.faces.Foo", "jb6rs.faces.Bar"] {
            let c = sym(&kb, qn);
            let face = kb.type_face_of(c);
            let face_ref = kb.alloc(Term::Ref(face));
            let c_ref = kb.alloc(Term::Ref(c));

            // The store: the face's two nullary spellings are one term, the type; the
            // constructor's are not that term in either spelling.
            assert_eq!(fn0(&mut kb, face), face_ref, "{qn}: `Foo[]` is the bare type");
            assert_ne!(face_ref, c_ref, "{qn}");
            assert_ne!(face_ref, fn0(&mut kb, c), "{qn}");
            assert!(!term_view::views_structurally_equal(&kb, &face_ref, &c_ref), "{qn}: comparator");
            assert_ne!(
                MapKey::of_value(&kb, &Value::term(face_ref)),
                MapKey::of_value(&kb, &Value::term(c_ref)),
                "{qn}: map key"
            );

            // The predicates: an application of the face is a type, never a construction.
            assert!(!kb.is_entity_constructor(face), "{qn}: a face constructs nothing");
            assert!(kb.is_type_value_head(face), "{qn}: a face heads a type value");

            // The tree and unify: a fact over the type is not found by the instance, nor
            // the reverse, and a variable binds the type itself.
            let fact = unary(&mut kb, held, face_ref);
            let rid = kb.assert_fact(fact, ClauseKind::Fact, domain, None, ClauseLabel::Runtime);
            let by_instance = unary(&mut kb, held, c_ref);
            assert!(kb.resolve(&[by_instance], &config).is_empty(), "{qn}: the instance does not find the type");
            let by_type = unary(&mut kb, held, face_ref);
            assert_eq!(kb.resolve(&[by_type], &config).len(), 1, "{qn}: the type finds itself");
            kb.retract(rid);
            let fact = unary(&mut kb, held, c_ref);
            let rid = kb.assert_fact(fact, ClauseKind::Fact, domain, None, ClauseLabel::Runtime);
            let by_type = unary(&mut kb, held, face_ref);
            assert!(kb.resolve(&[by_type], &config).is_empty(), "{qn}: the type does not find the instance");
            kb.retract(rid);
        }

        // The measured collision: a type and an instance pattern with ONE label.
        let foo = sym(&kb, "jb6rs.faces.Foo");
        let foo_face = kb.type_face_of(foo);
        let int64 = sym(&kb, "anthill.prelude.Int64");
        let x = kb.intern("X");
        let int64_ref = kb.alloc(Term::Ref(int64));
        let ty = kb.alloc(Term::Fn {
            functor: foo_face,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_elem((x, int64_ref), 1),
        });
        let fact = unary(&mut kb, held, ty);
        kb.assert_fact(fact, ClauseKind::Fact, domain, None, ClauseLabel::Runtime);
        let v = kb.fresh_var(x);
        let vt = kb.alloc(Term::Var(Var::Global(v)));
        let pattern = kb.alloc(Term::Fn {
            functor: foo,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_elem((x, vt), 1),
        });
        let goal = unary(&mut kb, held, pattern);
        assert!(kb.resolve(&[goal], &config).is_empty(), "`held(Foo(X: ?v))` does not find `held(Foo[X = Int64])`");

        // The printer writes a type as DATA with the bracket, and the instance bare.
        let printer = TermPrinter::new(&kb);
        assert_eq!(printer.print_term(fact), "jb6rs.held(Foo[X = Int64])");
        let red = sym(&kb, "jb6rs.faces.Colour.red");
        let red_face = kb.type_face_of(red);
        let red_face_ref = kb.alloc(Term::Ref(red_face));
        let red_ref = kb.alloc(Term::Ref(red));
        let printer = TermPrinter::new(&kb);
        assert_eq!(printer.print_term(red_face_ref), "red[]");
        assert_eq!(printer.print_term(red_ref), "red");
    }
}
