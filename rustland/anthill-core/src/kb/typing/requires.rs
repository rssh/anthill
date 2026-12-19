//! The requires chain: `RequiresEntry`/`RequiresNode`, dictionary chains and layouts,
//! provision conditions, conversions, and obligation checking.

use super::*;

// ── Requires chain ─────────────────────────────────────────────

/// A direct requires entry: sort A requires spec B with the given SortView.
///
/// WI-662: `spec` is carrier-faithful — a ground spec rides as `Value::Term`, a
/// denoted-bearing binding (`requires Foo[E = Modify[c]]`) as a `Value::Node`
/// occurrence. The pre-WI-662 `TermId` field could not carry the latter, so the
/// producers (`direct_requires`, `op_requires_entries`) silently dropped
/// effect-bearing `requires` clauses; they now flow through and the readers
/// decode the spec via `TermView` (ground path unchanged, denoted path new).
#[derive(Clone, Debug)]
pub struct RequiresEntry {
    /// The base sort symbol of the required spec (e.g., Eq in `requires Eq[T=Int]`).
    pub required_sort: Symbol,
    /// The full SortView spec value (carries bindings like T=Int, combine=add).
    pub spec: Value,
    /// WI-1110 — where this slot's dictionary COMES FROM. See [`SupplySource`].
    pub supply: SupplySource,
    /// WI-20261013-50ZMN — the NAME the declaration gives this requirement: `Plus` of
    /// `requires Plus: Mon[T]`, the bare name a bracket key and
    /// [`NamedRequirementSlot::binder`](crate::kb::NamedRequirementSlot) both spell.
    /// `None` for a requirement no line names.
    ///
    /// IT IS PART OF WHICH REQUIREMENT THE ENTRY IS. Two entries of one frame that
    /// require one sort at the same bindings are ONE requirement where at most one of
    /// them has a name, and TWO where each has a name of its own
    /// ([`requirements_are_named_apart`]): `requires Plus: Mon[T]` beside `requires
    /// Times: Mon[T]` is two dictionaries, and neither the spec term nor the goal a
    /// body forms tells them apart. So the name rides on the entry, into the tree, the
    /// frame's slot names and the key of the memo ([`RequiresEntry::eq`]).
    pub binder: Option<Symbol>,
}

/// WI-20261013-50ZMN — do two entries carry two DIFFERENT names? Where they also
/// require one sort at bindings no goal tells apart, that is what makes them two
/// requirements; an entry with no name is the requirement any entry beside it states.
pub(crate) fn requirements_are_named_apart(a: &RequiresEntry, b: &RequiresEntry) -> bool {
    matches!((a.binder, b.binder), (Some(x), Some(y)) if x != y)
}

/// Does a frame hold two entries under two names at all? The question asked before any
/// pair of them is compared: nearly every frame names no requirement, or one.
pub(super) fn names_two_requirements<'a>(
    entries: impl IntoIterator<Item = &'a RequiresEntry>,
) -> bool {
    let mut names = entries.into_iter().filter_map(|entry| entry.binder);
    names
        .next()
        .is_some_and(|first| names.any(|other| other != first))
}

/// One entry of a frame over the chain of the sort it requires — a node of the tree
/// [`requires_tree`] gives a sort's own requirements, for an entry that is not read off
/// a sort's facts: an operation's own, or one of a frame taken whole. Its children are
/// composed into the entry's scope through the entry's bindings, so a path beneath it
/// is the `requirement_at_sort` projection into its dictionary.
pub(super) fn requires_node(kb: &mut KnowledgeBase, entry: &RequiresEntry) -> RequiresNode {
    let child_subst = build_child_subst_map(kb, entry);
    let mut visited: Vec<Symbol> = Vec::new();
    RequiresNode {
        entry: entry.clone(),
        sub_requires: build_requires_tree(kb, entry.required_sort, &child_subst, &mut visited),
    }
}

/// WI-1110 — a chain entry's SUPPLY SOURCE: who fills the slot.
///
/// The two clauses that put a spec in a sort's chain answer different questions, and
/// before this they were spelled as one thing (`requires`) plus a separate, searchable
/// provider row (`provides`) that meant something a spec cannot mean.
///
///   `requires A[T]`  the `A` dictionary is PASSED IN — an inbound slot the caller fills.
///   `provides A[T]`  on a SPEC: the `A` dictionary is BUILT FROM SELF. "We know how to
///                    obtain an `A` from a `B`" — a CONVERSION, which is what `B <: A`
///                    means operationally.
///
/// A CARRIER's `provides` is a different clause with the same keyword and is NOT
/// represented here: `Int64 provides Ord[T = Int64]` is a fact about the world and
/// belongs in the searchable provider table. A SPEC's `provides` is a conversion and
/// belongs in the chain. Putting a conversion in the provider table is what made `Ord`
/// answer every `WeakOrd` goal (WI-1110's measurement) and is what forced `Ord` to
/// carry `requires WeakOrd` as well, closing a cycle over one edge written twice.
///
/// At DICTIONARY-CONSTRUCTION time the two are deliberately identical — both are slots,
/// both are filled by resolving the spec at the goal's bindings, and a self-supplied
/// slot is answered by the provider's own DERIVED row
/// ([`derive_forwarded_provisions`]). The distinction is read in exactly one place, and
/// it is a SEARCH question: [`collect_provides_candidates`] must not offer a conversion
/// as a provider. Recorded on the entry rather than recomputed there so the two readers
/// cannot drift, and so a diagnostic can say which clause put the slot there.
///
/// THAT IDENTITY WAS A CHOICE AND WI-1111 DECIDED IT: SEARCH STAYS. The alternative was
/// real and is written down here rather than lost — "built from self" literally says the
/// slot is a PROJECTION of the dictionary already held, not a goal (an `Ord[Int64]`
/// dictionary IS a `WeakOrd[Int64]` one plus a law), and filling it by SEARCH is why the
/// same edge is traversed both ways: the conversion says `PartialEq` comes from `Eq`, the
/// chain says `Eq` CONTAINS `PartialEq`. That round trip IS the `construction is cyclic`
/// the candidate exclusion breaks, and a projected slot would start no search, so the
/// cycle would not exist. What does NOT follow — and this is the measurement that decided
/// it — is that the exclusion would not be needed either.
///
///   * THE EXCLUSION ANSWERS A QUESTION NO SLOT-FILLING CHANGE CAN. A conversion is a row
///     in the provider relation whatever fills the slot, so at an ABSTRACT element it is
///     still offered and still the ONLY candidate: WI-1110 measured `WeakOrd[T = <rigid>]`
///     returning `[Ord]` alone with the skip removed, and `wi1110`'s
///     `a_weakord_dispatch_with_no_requires_is_refused` is the driver that fails without
///     it. Projection removes one traversal of the edge; it does not remove the row.
///     WI-1111 then measured that the exclusion had FOUR reachable holes — a renaming
///     forwarding, a permuting one, a derived spec-to-spec row, and an opless
///     multi-parameter floor — each of which loaded clean and trapped at eval. It needed
///     COMPLETING, which is the opposite of needing removing.
///   * THE EAGER ROWS HAVE A SECOND READER A LAZY EDGE CANNOT SERVE.
///     `build_sort_ops_table` inherits a forwarded spec's operations onto every carrier
///     that gained a row (kb/load.rs, at the `build_sort_ops_table (derived-provision
///     delta)` mark) — it is what makes `WeakOrd.compare` dispatch on a carrier that wrote
///     only `provides Ord`. Driven by
///     `q5_the_derived_row_is_what_makes_the_operation_dispatch`.
///   * AND THE SLOT IS FILLED BY THOSE SAME ROWS, so a projection would add a third path
///     without retiring either of the first two. Driven, with a REVERSED order so the
///     answer names which dictionary arrived, by
///     `q5_the_self_supplied_slot_carries_the_carriers_own_dictionary`.
///   * THE LAYOUT COUNT IS 1 AND THE VALUE FLOWS THROUGH IT
///     (`q5_the_conversion_slot_is_one_slot_and_the_value_flows_through_it`, cross-checked
///     against what `resolve` bundles). Making it 0 means teaching `DictLayout::slots_for`,
///     `synth_req_names` and eval's frame push to project — three sites, to remove a slot
///     that measurably works.
///
/// So `SupplySource` stays a LABEL read at the two places that must tell a conversion from
/// a membership claim, not a decision about how a slot is filled. Reopen it only with a
/// measurement that beats these four.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SupplySource {
    /// Written `requires` — the caller supplies the dictionary.
    Required,
    /// Written `provides` on a SPEC — the provider supplies it from itself.
    SelfSupplied,
    /// WI-20260921-EE0EP — SYNTHESIZED, not written: a named requirement slot the
    /// PARAMETER named here leaves unwritten (`s: MySet[T = String]` over
    /// `enum MySet requires O: WeakOrd[T]`). The dictionary is the ARGUMENT'S OWN —
    /// the caller holds the argument's type with the slot pinned, so this slot is
    /// filled by READING that type, never by re-resolving the spec. §3.4's "omitting
    /// a named slot means ANY provider" with the channel §3.9 leaves open.
    ///
    /// The `Symbol` is the PARAMETER, which is what makes the fill possible: at the
    /// call site it keys `param_arg_types`, and two parameters of one carrier stay
    /// apart (the coarse-gate defect [`build_op_scoped_dicts`] records for the
    /// projection channel, where `b` and `c` could not be told apart).
    FromParam {
        /// The parameter whose argument type carries the witness.
        param: Symbol,
        /// The slot's BINDER on the carrier (`O`), which is the key to read in that
        /// argument's type. Recorded rather than re-derived: the spec cannot name it —
        /// one carrier may declare two slots of one spec (058 §3.3's `OA`/`OB`).
        binder: Symbol,
        /// Another unwritten slot, `(parameter, binder)`, that states this one's requirement,
        /// and which the collision screen therefore gave no slot of its own
        /// ([`op_requires_chain_rc`]): `twoOp[A](p: CBox[T = A], q: CBox[T = A])` holds `p`'s
        /// `O`, contested by `q`'s; `s: Semi[T = Int64]` holds `s`'s `OA`, contested by its
        /// `OB`. A read this entry answers is a read the other answers too, and nothing in it
        /// says which, so it is refused rather than answered from this one
        /// ([`contested_account`]).
        contested: Option<(Symbol, Symbol)>,
    },
    /// Proposal 073 §2 — SYNTHESIZED, not written: the parameter `param` is typed at a spec
    /// over a parameter (`x: Additive`), so its value is an instance of the spec at the
    /// carrier its type fixes, and the slot is that value. The entry is the spec at the
    /// parameter's own members (`Additive[T = x.T]`), so a call at `x.T` reads it; the frame
    /// takes it from the argument where the operation is entered, and a call site supplies
    /// nothing for it ([`param_instance_requires`]).
    Instance {
        /// The parameter whose value is the instance.
        param: Symbol,
    },
    /// WI-20261130-C77F3 — a provision's SLOT CONDITION (`provides Set[T = T] :- O:
    /// Ord[T]`): the dictionary is the one the provider the carrier binds at its named
    /// requirement slot `slot` holds for the spec, and only that provider's. Its goal is
    /// asked AT that provider ([`requirement_goal`] makes it the goal's carrier), never
    /// searched: `SortedSet[T = String, O = ByLength]` does not meet `O: Ord[T]` because
    /// `String` has an `Ord`.
    SlotWitness {
        /// The providing sort's parameter the named slot is (`SortedSet.O`).
        slot: Symbol,
    },
}

impl SupplySource {
    /// WI-20260922-ATFGH — the `(parameter, binder)` whose ARGUMENT TYPE carries this
    /// slot's witness, for a slot whose evidence exists ONLY in a type. `None` for a slot
    /// that is answered by resolving its spec.
    ///
    /// THE QUESTION A ROUTE WITH NO TYPES MUST ASK FIRST. The host entry, the SLD bridge
    /// and value-directed dispatch all fill a frame from ground argument VALUES
    /// ([`resolve_bridge_requirements`]), and a value carries its sort and none of its
    /// type arguments (058 §4.7). For a slot this answers `Some` for, the search at those
    /// values may answer only when it has ONE answer — the value's construction had to
    /// choose a provider of the goal, so a unique one is exact — and never by a RANKING
    /// among several ([`DefaultRung::Unranked`]: neither 058 §3.2's default nor
    /// specificity): "which provider does the search prefer" is not "which one did this
    /// value's construction choose". MEASURED: with the default consulted, the host entry
    /// built `String`'s own ordering for a set constructed at `ByLength`.
    ///
    /// EXHAUSTIVE ON PURPOSE. The property is "the witness lives in a type", not "the
    /// slot was synthesized": a match on the variant would let the next supply kind that
    /// reads a type inherit the default in silence, which is the hole this closes.
    pub(crate) fn witness_in_argument_type(self) -> Option<(Symbol, Symbol)> {
        match self {
            SupplySource::FromParam { param, binder, .. } => Some((param, binder)),
            // A slot condition's provider is read off the CARRIER's type at the dispatch, not
            // off an argument's: a frame entered with no type to read it from answers it as
            // a requirement, by the search.
            SupplySource::Required
            | SupplySource::SelfSupplied
            | SupplySource::Instance { .. }
            | SupplySource::SlotWitness { .. } => None,
        }
    }
}

/// A kb-free identity for a `RequiresEntry.spec`, so `RequiresEntry` can key the
/// `resolve_cache` scope (mod.rs) without `Value` gaining a structural `Eq`/`Hash`
/// (WI-486 deliberately routes value equality through `views_structurally_equal`,
/// which needs a `kb`). A ground `Value::Term` keys by its hash-cons `TermId`
/// (exact, alloc-free). A denoted spec (`Value::Entity` / `Value::Node`) has no
/// hash-cons id and MUST NOT be keyed by `Debug`, for TWO independent reasons,
/// BOTH still live. (1) The derived `Debug` prints the `span`, so
/// structurally-identical specs at different spans would never collide. (2) It also
/// prints INTERIOR-MUTABLE state, so a live map key's hash would mutate in place —
/// an unsound `HashMap` key. `NodeOccurrence` and `NodeKind` both
/// `#[derive(Debug)]`, and `NodeKind::Expr` holds FOUR `RefCell` channels the typer
/// fills in AFTER an entry is already in `resolve_cache`: `classification`,
/// `op_dicts`, `inferred_type`, `lowered_receiver`.
///
/// A WI-815 edit narrowed this to "only the span half is still live", on the
/// grounds that the `Cell<(KbId, TermId)>` `term_cache` had been deleted. That was
/// WRONG and is corrected here rather than dropped: `term_cache` was never the only
/// interior-mutable thing `Debug` printed, and a maintainer trusting the narrowed
/// claim could reintroduce a `Debug`-derived key for these arms — the `Other(String)`
/// arm below already keys by `format!("{other:?}")`, so the pattern is one arm away.
///
/// Key it instead by ALLOCATION identity — the `Rc` data
/// pointer(s), stable under interior mutation. Same-`Rc` clones (the requires-chain
/// caches hand back clones of one allocation) collide correctly; two distinct
/// allocations key distinctly (a sound false MISS = a recompute, never a false
/// HIT). Total and reflexive. WI-662.
///
/// ONE KEY FOR EVERY TYPE THAT KEYS THE MEMO: a [`SortGoal`]'s bindings ride the same
/// carriers a spec does, and are identified the same way.
#[derive(PartialEq, Eq, Hash, Debug)]
pub(super) enum ValueIdentity {
    Term(TermId),
    /// `Rc` data pointer(s): a `Value::Node` occurrence (second field 0), or a
    /// `Value::Tuple`'s `pos`+`named` slice pointers.
    Ptr(usize, usize),
    /// A `Value::Entity`: its functor and its `pos`+`named` slice pointers. The functor
    /// is part of it — two applications may share their children.
    Entity(Symbol, usize, usize),
    /// A variable on the value carrier: itself.
    Var(Var),
    /// Any other carrier — a scalar, a bare symbol; never an interior-mutable one.
    Other(String),
}

pub(super) fn value_identity_key(v: &Value) -> ValueIdentity {
    match v {
        Value::Term { id, .. } => ValueIdentity::Term(*id),
        Value::Node(occ) => ValueIdentity::Ptr(Rc::as_ptr(occ) as usize, 0),
        Value::Tuple { pos, named, .. } => {
            ValueIdentity::Ptr(pos.as_ptr() as usize, named.as_ptr() as usize)
        }
        Value::Entity {
            functor,
            pos,
            named,
        } => ValueIdentity::Entity(*functor, pos.as_ptr() as usize, named.as_ptr() as usize),
        Value::Var(var) => ValueIdentity::Var(*var),
        other => ValueIdentity::Other(format!("{other:?}")),
    }
}

impl PartialEq for RequiresEntry {
    fn eq(&self, other: &Self) -> bool {
        self.required_sort == other.required_sort
            && self.binder == other.binder
            && value_identity_key(&self.spec) == value_identity_key(&other.spec)
    }
}

impl Eq for RequiresEntry {}

impl std::hash::Hash for RequiresEntry {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.required_sort.hash(state);
        self.binder.hash(state);
        value_identity_key(&self.spec).hash(state);
    }
}

/// WI-230 — tree-shaped declaration of a sort's `requires` chain. Each
/// node holds one `RequiresEntry` plus a recursive `Vec` of sub-entries
/// (the required spec's *own* `requires`, transitively). Substitution
/// is composed top-down so each node's `entry.spec` carries the
/// *root-scoped* view of bindings — Eq in `Wi222Outer requires Ord
/// requires Eq` reads `T = Wi222Outer.T` directly, not `T = Ord.T`.
///
/// This mirrors the runtime arena's `RequirementSlot` tree shape (slot
/// = node, sub-handles = sub_requires) and the typer's
/// `ResolvedRequiresNode::Conditional { sub_resolutions }`. All three layers
/// now share one tree skeleton; consumers can walk them by the same
/// recursion.
#[derive(Clone, Debug)]
pub struct RequiresNode {
    pub entry: RequiresEntry,
    pub sub_requires: Vec<RequiresNode>,
}

impl RequiresNode {
    /// Walk the tree and accumulate every node's entry into a flat list
    /// (pre-order). Back-compat for callers that consumed the old
    /// `Vec<RequiresEntry>` shape; new code should walk the tree directly.
    pub fn flatten_into(&self, out: &mut Vec<RequiresEntry>) {
        out.push(self.entry.clone());
        for sub in &self.sub_requires {
            sub.flatten_into(out);
        }
    }
}

/// WI-230 flatten helper for a forest of top-level nodes (the shape
/// `requires_tree` returns).
pub fn flatten_requires_tree(nodes: &[RequiresNode]) -> Vec<RequiresEntry> {
    let mut out = Vec::new();
    for node in nodes {
        node.flatten_into(&mut out);
    }
    out
}

/// The requirement by which `spec`'s own contract asks for `spec` again at a LARGER type —
/// a binding that strictly holds one of `spec`'s parameters (`Desc2 requires Desc2[T =
/// List[T = T]]`, directly or through another spec's contract) — rendered as it would be
/// written, or `None`. No resolution of such a spec ends: each answer of it asks again at a
/// larger type, so it is refused where it is declared (user, 2026-10-17), and a goal of it
/// is answered by no provision. Read off the cached requires tree, which is rooted at
/// `spec`'s own parameters and records an entry for a spec already on its path.
pub(crate) fn growing_self_requirement(kb: &mut KnowledgeBase, spec: Symbol) -> Option<String> {
    let canon = kb.canonical_sort_sym(spec);
    let params: Vec<Symbol> = kb.type_param_syms_of(canon).to_vec();
    if params.is_empty() {
        return None;
    }
    let tree = requires_tree(kb, canon);
    let mut stack: Vec<&RequiresNode> = tree.iter().collect();
    while let Some(node) = stack.pop() {
        stack.extend(node.sub_requires.iter());
        if kb.canonical_sort_sym(node.entry.required_sort) != canon {
            continue;
        }
        let Some((_, bindings)) = unwrap_spec_view_value(kb, &node.entry.spec) else {
            continue;
        };
        for (key, value) in &bindings {
            if binding_grows_past(kb, value, &params) {
                return Some(format!(
                    "`requires {}[{} = {}]`",
                    short_name_of(kb.qualified_name_of(canon)),
                    kb.local_name_of(*key),
                    format_value_for_goal(kb, value)
                ));
            }
        }
    }
    None
}

/// Does the binding `value` STRICTLY hold one of `params` — mention it below its own head,
/// as `List[T = T]` holds `T` — rather than being one of them, or holding none? Read through
/// the view, so a binding on any carrier answers, one written through an alias as the type
/// it stands for.
fn binding_grows_past(kb: &KnowledgeBase, value: &Value, params: &[Symbol]) -> bool {
    fn is_param<V: TermView>(kb: &KnowledgeBase, view: &V, params: &[Symbol]) -> bool {
        let named = |s: Symbol| params.iter().any(|p| kb.canonical_sym(*p) == kb.canonical_sym(s));
        if let Some(var) = view.index_var(kb) {
            return match var {
                Var::Global(v) => kb.type_param_of_canonical_var(v).is_some_and(named),
                _ => false,
            };
        }
        match view.head(kb) {
            ViewHead::Ident(s)
            | ViewHead::Functor {
                functor: s,
                pos_arity: 0,
                named_arity: 0,
            } => named(s),
            _ => false,
        }
    }
    fn holds_param<V: TermView>(kb: &KnowledgeBase, view: &V, params: &[Symbol]) -> bool {
        is_param(kb, view, params)
            || kb
                .structural_child_views(view)
                .iter()
                .any(|c| holds_param(kb, c, params))
    }
    !is_param(kb, value, params)
        && kb
            .structural_child_views(value)
            .iter()
            .any(|c| holds_param(kb, c, params))
}

/// Collect the full transitive requires chain for a sort.
/// Returns all (required_sort_sym, spec_term) pairs reachable from `sort_sym`.
///
/// WI-230: now a thin wrapper over `requires_tree` + `flatten_requires_tree`.
/// Substituted bindings flow through (each entry's spec is root-scoped),
/// which differs from the pre-WI-230 behavior of returning each entry
/// in its *declaring* sort's view. Consumers that compared bindings via
/// `dispatch_values_match` continue to work — the equivalence is
/// preserved under symmetric matching with type-param wildcards.
///
/// Takes `&mut KnowledgeBase` because substitution composition may
/// allocate freshly-substituted `Term::Fn` nodes. Consumers that only
/// read `required_sort` (and never compare bindings) should use
/// [`transitive_required_sorts`] instead — it doesn't substitute and so
/// preserves the `&KnowledgeBase` signature.
pub fn requires_chain(kb: &mut KnowledgeBase, sort_sym: Symbol) -> Vec<RequiresEntry> {
    let tree = requires_tree(kb, sort_sym);
    flatten_requires_tree(&tree)
}

/// WI-239 — a sort's **direct** `requires` entries: the top-level
/// `requires_tree` nodes' entries, substitution-composed/root-scoped
/// (same per-entry form `requires_chain` produces, but without the
/// transitive descent and without the pre-order duplication of shared
/// subtrees).
///
/// This is the tree-native requirement ABI: under the names model a
/// body reads only its DIRECT requires by `__req_<spec>` name; a
/// transitive require lives inside a direct requirement's tree-shaped
/// dict value, reached at runtime via `requirement_at_sort`. The
/// duplication the flat chain suffers — `requires Eq, Ord` with
/// `Ord requires Eq` flattening to `[Eq, Ord, Eq]` — does not
/// arise here: the result is exactly `[Eq, Ord]`.
///
/// Consumers that must remain transitive (resolution-tree subgoals are
/// recursive per-level, obligation checks, the `sort_refines` reach
/// relation) use `requires_chain` / `transitive_required_sorts` instead.
pub fn direct_requires_chain(kb: &mut KnowledgeBase, sort_sym: Symbol) -> Vec<RequiresEntry> {
    (*direct_requires_chain_rc(kb, sort_sym)).clone()
}

/// WI-657(12): the flattened direct `requires` chain as a shared `Rc`, memoized on
/// the (previously dormant) `requires_chain_cache`. `set_enclosing_sort` runs once
/// per op-body in `check_operation_bodies` and stored the chain by VALUE, rebuilding
/// a fresh `Vec` + cloning every `RequiresEntry` off the already-cached
/// `requires_tree` each time; caching the flattened `Rc` makes the per-op snapshot an
/// `Rc` bump. Shares the `requires_tree` cache's lifetime exactly — both are cleared
/// together by `invalidate_requires_chain_cache` whenever `SortRequiresInfo` changes,
/// so the flattened chain can never outlive the tree it was flattened from.
/// WI-20260921-28TAT — does a `requires` clause naming `required` put a DICTIONARY SLOT
/// in the chain, or is it a REFINEMENT declaration?
///
/// ONE KEYWORD, TWO RELATIONS, and until this predicate they were conflated. Both are
/// written `requires X` on a sort and both ride the same `SortRequiresInfo` fact:
///
///   `sort Narrow requires Boom`   `Narrow <: Boom` — a REFINEMENT. It is read by
///                                 [`sort_refines`], through `transitive_required_sorts`,
///                                 and that is the whole of its meaning.
///   `sort C requires Eq[T]`       a SPEC DEMAND — an inbound dictionary slot the
///                                 caller fills, read by every dispatch site.
///
/// A DEMAND NAMES A SORT ANOTHER SORT MAY PROVIDE: one with a type parameter, through which
/// the clause selects the provider, and — since proposal 074 stage 3 (WI-20261113-Q2C01) — a
/// sort with a dictionary and no parameter (`requires Ticker`), which has one type, and whose
/// provider is chosen there as any provider at one type is: the one with no conditions, the
/// default, one a bracket names, or — for a MODULE, which nothing provides — the module itself,
/// the dictionary of its own bodies, as a module's requirement was answered before the stage. A
/// sort with no type parameter and values of its own (`NonMonotonicStore provides Store`,
/// whose operations receive on `Store`) gives a clause nothing to select one by: a call of its
/// operation is answered by its receiver's own sort. And nothing but itself provides a sort
/// with constructors, with a parameter or without (kernel-language.md §5.1), and a data sort
/// has no dictionary of its operations: a goal at one — an operation's `requires Red`
/// (WI-20261107-FDJ0E) — is discharged as the sort provides itself, a leaf. A SORT's `requires`
/// naming one, the refinement `sort Narrow requires Box[V = Int64]`, is refused at load since
/// proposal 074 stage 5 (WI-20261113-DY84V). MEASURED before stage 3, when `requires Ticker`
/// was a refinement too: `use() requires Ticker = Ticker.now()` loaded and died
/// `OperationBodyMissing`, its caller building `Dictionary(impl: Ticker)`.
///
/// WHAT THE CONFLATION COST, measured. `sort Narrow requires Boom` put an unfillable
/// `Boom` slot in `Narrow`'s dictionary chain, so building ANY dictionary whose impl is
/// `Narrow` failed with `no impl provides test.reify.Boom` — advice the author cannot
/// act on, since `Boom` is a closed ADT and `provides Boom[…]` is not a thing that can
/// be written. It surfaced through `TypeValue[T = Narrow]` (WI-20260921-28TAT's reify
/// boundary) only because nothing had asked for a dictionary at a refinement sort
/// before; `Narrow provides Eq` would have failed identically. The cost was not confined
/// to the diagnostic: an unresolved op-scoped dep is a SILENTLY absent slot, so the
/// boundary simply stopped narrowing.
///
/// FILTERED HERE, on the DICTIONARY side alone. `transitive_required_sorts` — which
/// [`sort_refines`] and [`check_obligations`] read — is built from the tree by its own
/// path and is deliberately left whole. (`sort Narrow requires Boom` over a data sort `Boom`,
/// the case measured above, is refused at load since proposal 074 stage 5; the fixture's
/// boundary refines a constructor-less sort now.)
///
/// 077 S3b.6b++ — ONE SEARCH (decided with the user 2026-12-15, "Yes, one search"): every
/// `requires` of a sort with no constructors searches for a provider, a sort with no type
/// parameter and no operation (`requires Base`, `requires anthill.cli.Main`) as well. The
/// exception above, which answered such a requirement with the sort itself and no search, is
/// gone: the reason it was written for, a data sort no provider can supply, is refused at load.
pub(crate) fn clause_is_dispatchable(kb: &KnowledgeBase, required: Symbol) -> bool {
    !sort_is_data(kb, kb.canonical_sort_sym(required))
}

pub fn direct_requires_chain_rc(
    kb: &mut KnowledgeBase,
    sort_sym: Symbol,
) -> Rc<Vec<RequiresEntry>> {
    if let Some(cached) = kb.requires_chain_cache.borrow().get(&sort_sym) {
        return cached.clone();
    }
    let tree = requires_tree(kb, sort_sym);
    let chain: Vec<RequiresEntry> = tree.iter().map(|n| n.entry.clone()).collect();
    let rc = Rc::new(chain);
    kb.requires_chain_cache
        .borrow_mut()
        .insert(sort_sym, rc.clone());
    rc
}

/// Proposal 066 §7 (WI-20260919-1Z3E7) — **THE** layout key of a carrier's dictionary
/// chain: which provision's conditions follow the sort-level `requires`.
///
/// `Some(P)` exactly when the carrier provides `P` through ONE written clause and that
/// clause has conditions; `None` otherwise — the sort-level chain alone. The key is
/// NORMALIZED here, once, so that every chain of a carrier with no conditional
/// provision is literally the sort-level chain (one `Rc`, one set of names), whatever
/// provision a caller asked about: nothing outside the conditional carriers can observe
/// that layouts became per provision.
///
/// TWO OR MORE CLAUSES OF ONE SPEC ARE ALTERNATIVES (WI-1033), and no body reads their
/// conditions — a `where` block is refused on such a spec (§7.5) — so they contribute
/// no slot. Whether one of them holds is decided at the dispatch
/// ([`alternative_condition_goals`]), not by a slot.
pub(crate) fn provision_layout_key(
    kb: &KnowledgeBase,
    sort: Symbol,
    provision: Option<Symbol>,
) -> Option<Symbol> {
    let p = provision?;
    if let Some(hit) = kb.provision_layout_key_cache.borrow().get(&(sort, p)) {
        return *hit;
    }
    // 077 S3b, the `SortDomain` step — a provision made at the call has no clause: it is laid out
    // by the conditions its domain reads ([`made_domain_conditions`]).
    let key = if domain_made_at_the_call(kb, sort, p) {
        kb.sort_domain(sort)
            .is_some_and(|e| !e.conditions.is_empty())
            .then(|| kb.canonical_sort_sym(p))
    } else if kb.provides_clause_count(sort, p) > 1 {
        None
    } else {
        let p_canon = kb.canonical_sort_sym(p);
        provision_conditions(kb, sort)
            .iter()
            .any(|g| kb.canonical_sort_sym(g.provided) == p_canon && !g.conditions.is_empty())
            .then_some(p_canon)
    };
    kb.provision_layout_key_cache
        .borrow_mut()
        .insert((sort, p), key);
    key
}

/// Proposal 066 §7 — the entries of `sort`'s chain under layout key `key`
/// ([`provision_layout_key`], already normalized): the sort-level `requires`
/// (`direct_requires_chain`), then — for `Some(P)` — the conditions of `P`'s one clause,
/// deduplicated against what is already placed (a condition restating a sort-level
/// `requires` is that same slot). Memoized per `(sort, key)`; for `None` it is the
/// sort-level `Rc` itself.
///
/// This replaced WI-869's ONE chain per carrier — every provision's conditions in one
/// slot set, with a per-dispatch strictness mask leaving a sibling's slots
/// `Unavailable`. A layout per provision is what makes a `where` block the
/// dictionary-holder it reads as: its members' frame holds exactly their evidence, and
/// a dispatch through a provision builds exactly that frame.
pub(super) fn provider_dict_chain(
    kb: &mut KnowledgeBase,
    sort_sym: Symbol,
    key: Option<Symbol>,
) -> Rc<Vec<RequiresEntry>> {
    let base = direct_requires_chain_rc(kb, sort_sym);
    let Some(p) = key else {
        return base;
    };
    if let Some(cached) = kb.provider_dict_chain_cache.borrow().get(&(sort_sym, p)) {
        return cached.clone();
    }
    let mut entries: Vec<RequiresEntry> = (*base).clone();
    // 077 S3b, the `SortDomain` step — a provision made at the call is laid out by the conditions
    // its domain reads, as the row stored for it was.
    if domain_made_at_the_call(kb, sort_sym, p) {
        for condition in &made_domain_conditions(kb, sort_sym) {
            if let Some(entry) = condition_requires_entry(kb, sort_sym, condition, &entries) {
                entries.push(entry);
            }
        }
    }
    for prov in provision_conditions(kb, sort_sym) {
        if !same_sort_canonical(kb, prov.provided, p) {
            continue;
        }
        for condition in &prov.conditions {
            if let Some(entry) = condition_requires_entry(kb, sort_sym, condition, &entries) {
                entries.push(entry);
            }
        }
    }
    let rc = Rc::new(entries);
    kb.provider_dict_chain_cache
        .borrow_mut()
        .insert((sort_sym, p), rc.clone());
    rc
}

/// The chain entry a provision's `condition` lays out beside `placed`, or `None` where one of
/// `placed` already is it — shared by the layout ([`provider_dict_chain`]) and the
/// alternatives (`alternative_condition_goals`), so the two read a condition one way.
///
/// A plain condition is a requirement (`SupplySource::Required`) and restates an entry of the
/// same spec. A slot condition is `SupplySource::SlotWitness` (WI-20261130-C77F3) and restates
/// only the named slot it is about: `O: WeakOrd[T]` beside `requires O: WeakOrd[T]` is that
/// slot, pinned to the same provider, while beside an anonymous `requires WeakOrd[T]` it is a
/// question that requirement does not answer.
pub(super) fn condition_requires_entry(
    kb: &KnowledgeBase,
    provider: Symbol,
    condition: &ProvisionCondition,
    placed: &[RequiresEntry],
) -> Option<RequiresEntry> {
    let spec = condition.spec();
    // Loud, not a skip: the loader refuses a condition whose spec has no readable base
    // (`load_provides_clause`), so reaching here is an internal disagreement between the two
    // decoders.
    let Some(required_sort) = spec_base_functor(kb, spec) else {
        debug_assert!(
            false,
            "WI-869: a `provides … :- …` condition of `{}` has no readable spec head, so it \
             conditions nothing",
            kb.qualified_name_of(provider),
        );
        return None;
    };
    // Dedup STRUCTURALLY (`views_structurally_equal`, WI-486's single owner), not through
    // `RequiresEntry`'s own `PartialEq` — that one is the `resolve_cache` key and prefers a
    // false miss, and a false miss here is a DUPLICATED SLOT the namer cannot split.
    let same_spec = |e: &RequiresEntry| {
        e.required_sort == required_sort && crate::kb::term_view::views_structurally_equal(kb, &e.spec, spec)
    };
    let supply = match condition {
        ProvisionCondition::Spec(_) => {
            if placed
                .iter()
                .any(|e| !matches!(e.supply, SupplySource::SlotWitness { .. }) && same_spec(e))
            {
                return None;
            }
            SupplySource::Required
        }
        &ProvisionCondition::AtSlot { slot, .. } => {
            let short = short_name_of(kb.local_name_of(slot));
            let restated = placed.iter().any(|e| {
                same_spec(e)
                    && match e.supply {
                        SupplySource::SlotWitness { slot: other } => other == slot,
                        _ => e.binder.is_some_and(|b| kb.local_name_of(b) == short),
                    }
            });
            if restated {
                return None;
            }
            SupplySource::SlotWitness { slot }
        }
    };
    Some(RequiresEntry {
        required_sort,
        spec: spec.clone(),
        // A per-provision condition is inbound, like every `:- goals` tail.
        supply,
        binder: None,
    })
}

/// The chain the provider half of a dictionary of `spec` at `provider` is laid out by: the
/// provider's chain under the provision ([`provider_dict_entries`], the frame of the
/// provision's own members), followed by the requirements of the members of a third sort the
/// provision binds ([`bound_member_requirements_of_row`]), each one the chain does not
/// already hold.
/// A frame is a prefix of it, so a member of the provision reads its slots where they stand
/// and the members' requirements are read only by a dispatch landing on such a member
/// ([`bound_member_slots`]).
///
/// They are owed whichever clause of the provision holds, so alternatives lay them out too.
/// A provider binding one spec's operations at two applications is refused as an ambiguous
/// instance; where the relation holds two rows of the provision nonetheless, a member's
/// requirements may differ between them, and none is laid out.
pub(crate) fn provider_dispatch_chain(
    kb: &mut KnowledgeBase,
    provider: Symbol,
    spec: Symbol,
) -> Rc<Vec<RequiresEntry>> {
    Rc::clone(&provider_dispatch_layout(kb, provider, spec).chain)
}

/// [`provider_dispatch_chain`], with where each bound member's frame sits in it.
pub(crate) struct DispatchLayout {
    pub(crate) chain: Rc<Vec<RequiresEntry>>,
    /// Each member of a third sort the provision binds, with where its frame sits in the
    /// chain.
    members: Vec<(Symbol, BoundMemberFrame)>,
    /// WI-20261217-R4G9V — the slot holding the provider's own instance, where the provider
    /// is a spec whose provision holds only where it does (`:- Cmp[T]`, written or written by
    /// [`condition_spec_provisions_on_their_provider`]): the members it supplies run with it.
    instance: Option<usize>,
}

fn provider_dispatch_layout(
    kb: &mut KnowledgeBase,
    provider: Symbol,
    spec: Symbol,
) -> Rc<DispatchLayout> {
    if let Some(cached) = kb.provider_dispatch_chain_cache.borrow().get(&(provider, spec)) {
        return cached.clone();
    }
    let frame = provider_dict_entries(kb, provider, Some(spec)).entries_rc();
    let rows = provision_rows(kb, provider, spec);
    let mut chain: Vec<RequiresEntry> = Vec::new();
    let mut members = Vec::new();
    if let [row] = rows.as_slice() {
        for bound in bound_member_requirements_of_row(kb, row) {
            if chain.is_empty() {
                chain = (*frame).clone();
            }
            let mut at = Vec::with_capacity(bound.entries.len());
            for entry in bound.entries {
                let i = match position_in_chain(kb, &chain, &entry) {
                    Some(i) => i,
                    None => {
                        chain.push(entry);
                        chain.len() - 1
                    }
                };
                at.push(i);
            }
            let frame = match bound.kind {
                BoundMemberKind::SpecOperation => {
                    let [i] = at.as_slice() else {
                        unreachable!("an operation of a spec owes one requirement, its instance")
                    };
                    BoundMemberFrame::Instance(*i)
                }
                BoundMemberKind::SortMember | BoundMemberKind::SpecBody => BoundMemberFrame::Chain(at),
            };
            members.push((kb.canonical_sym(bound.member), frame));
        }
    }
    let chain = if chain.len() > frame.len() {
        Rc::new(chain)
    } else {
        frame
    };
    let instance = (!same_sort_canonical(kb, provider, spec))
        .then(|| chain.iter().position(|e| same_sort_canonical(kb, e.required_sort, provider)))
        .flatten();
    let layout = Rc::new(DispatchLayout { chain, members, instance });
    kb.provider_dispatch_chain_cache
        .borrow_mut()
        .insert((provider, spec), layout.clone());
    layout
}

/// Where `chain` holds `entry`: the same required sort at bindings structurally equal
/// (`views_structurally_equal`, WI-486's single owner — `RequiresEntry`'s own `PartialEq`
/// is the `resolve_cache` key and prefers a false miss, and a miss here is a duplicated
/// slot the namer cannot split).
fn position_in_chain(
    kb: &KnowledgeBase,
    chain: &[RequiresEntry],
    entry: &RequiresEntry,
) -> Option<usize> {
    chain.iter().position(|e| {
        e.required_sort == entry.required_sort
            && crate::kb::term_view::views_structurally_equal(kb, &e.spec, &entry.spec)
    })
}

/// A spec operation a provision binds to a member of a third sort, and what that member's
/// frame reads there.
pub(crate) struct BoundMemberRequirements {
    /// The spec operation's short name, as the binding key writes it.
    pub(crate) op: String,
    /// The bound operation, or the spec operation whose body in the spec the provision
    /// takes.
    pub(crate) member: Symbol,
    /// What `member` is, and so what `entries` hold.
    pub(crate) kind: BoundMemberKind,
    /// What the member's frame reads, at the types the provision gives the member's
    /// parameters: per [`BoundMemberKind`].
    pub(crate) entries: Vec<RequiresEntry>,
    /// Parameters of the member's sort that its signature does not fix at the provision
    /// and that an entry names: the requirement would be owed at a type nothing chooses.
    pub(crate) unfixed: Vec<Symbol>,
    /// A parameter of the member's sort the provision's types fix to two different types,
    /// with the two: no call of the member takes both.
    pub(crate) conflicting: Option<(Symbol, Value, Value)>,
}

/// What a member a provision takes from elsewhere is, which decides what its frame reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundMemberKind {
    /// A member of a sort that is no spec it must be an instance of (`LeafDesc.describeLeaf`):
    /// it runs by itself, and `entries` are its sort's chain ([`op_owner_dict_entries`]),
    /// entry for entry.
    SortMember,
    /// An operation of a spec — a third one, neither the provision's spec nor its provider
    /// (`Cmp.above`, bound by `Cmp provides Rel[T = T, rel = Cmp.above]` and carried to
    /// `Pt`'s derived row): the binding is the call `Cmp.above(a, b)` at the provision's
    /// types, which runs on that spec's instance there, so `entries` is that one
    /// requirement, `Cmp[T = Pt]`, and the member is entered through its dictionary. Which
    /// members are such is [`defaulted_call_owes_an_instance`]'s: every operation of a spec
    /// with an abstract member.
    SpecOperation,
    /// The spec's own operation, run by its body in the spec, and `entries` are that
    /// operation's own `requires` ([`spec_body_requirements_of_row`]).
    SpecBody,
}

/// Where a bound member's frame sits in a provision's dispatch chain
/// ([`provider_dispatch_chain`]), per [`BoundMemberKind`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BoundMemberFrame {
    /// The slots holding each entry of the member's sort's chain, in that chain's order.
    Chain(Vec<usize>),
    /// The slot holding the dictionary of the spec the member is an operation of, which
    /// the member is entered through.
    Instance(usize),
}

impl BoundMemberFrame {
    fn offset(self, by: usize) -> BoundMemberFrame {
        match self {
            BoundMemberFrame::Chain(at) => BoundMemberFrame::Chain(at.into_iter().map(|i| by + i).collect()),
            BoundMemberFrame::Instance(i) => BoundMemberFrame::Instance(by + i),
        }
    }
}

/// The rows of the relation by which `provider` provides `spec`.
fn provision_rows(kb: &KnowledgeBase, provider: Symbol, spec: Symbol) -> Vec<ProvidesRow> {
    let spec_canon = kb.canonical_sort_sym(spec);
    provides_rows_of_provider(kb, provider)
        .filter(|row| kb.canonical_sort_sym(row.spec_base) == spec_canon)
        .collect()
}

/// The members a provision row binds in a third sort — neither the provider nor the spec —
/// whose frame reads requirement slots, each with its requirements at the provision's binding:
/// `Leaf provides Desc[T = Leaf, describe = LeafDesc.describeLeaf]`, with `LeafDesc requires
/// Tag[G = L]`, gives `describeLeaf` with `Tag[G = Leaf]`. The
/// binding is the call `lambda (x: Leaf) -> LeafDesc.describeLeaf(x)`, typed at the
/// provision (proposal 073 §6.3), so the provision's dictionary carries what that call
/// passes, as it carries the provision's conditions.
///
/// An operation of a spec ([`BoundMemberKind::SpecOperation`]) is the same call, and what it
/// passes is that spec's instance at those types: `Cmp provides Rel[T = T, rel = Cmp.above]`,
/// carried to `Pt`'s derived row, gives `above` with `Cmp[T = Pt]`. Before (WI-20261217-R4G9V)
/// such a member read nothing from the dictionary and was entered with the dictionary of `Rel`
/// in place of its own, so its call of `Cmp.cmp` dispatched through the wrong spec's
/// dictionary — a frame-push arity error where `Rel`'s and `Cmp`'s chains differ in length,
/// and a right answer by accident where they do not.
///
/// A row derived through a spec's provision takes the members that spec writes for it as if
/// it bound them ([`derived_members_of_row`]).
///
/// The member's type parameters are read where the spec operation's parameters, at the
/// provision's bindings, meet the member's. Each entry is written in the provider's own
/// parameters, as a condition is, so a dispatch instantiates it at the goal's.
pub(super) fn bound_member_requirements_of_row(
    kb: &mut KnowledgeBase,
    row: &ProvidesRow,
) -> Vec<BoundMemberRequirements> {
    let bindings = row.bindings(kb);
    let spec = row.spec_base;
    let spec_qn = kb.qualified_name_of(spec).to_string();
    let mut bound: Vec<(String, Symbol)> = bindings
        .iter()
        .filter(|(k, _)| !is_type_param_binding(kb, *k, &spec_qn))
        .filter_map(|(k, v)| {
            let member = binding_op_symbol(kb, v)?;
            Some((short_name_of(kb.qualified_name_of(*k)).to_string(), member))
        })
        .collect();
    let written = bound.len();
    let derived = derived_members_of_row(kb, row, &bound);
    bound.extend(derived);
    if bound.is_empty() {
        return Vec::new();
    }
    let sigma = spec_param_sigma(kb, spec, &bindings);
    let mut out = Vec::new();
    for (i, (op, member)) in bound.into_iter().enumerate() {
        let Some(owner) = impl_parent_of_op(kb, member) else {
            continue;
        };
        if same_sort_canonical(kb, owner, row.provider) || same_sort_canonical(kb, owner, spec) {
            continue;
        }
        let kind = if defaulted_call_owes_an_instance(kb, member, owner) {
            BoundMemberKind::SpecOperation
        } else {
            BoundMemberKind::SortMember
        };
        let chain = op_owner_dict_entries(kb, member);
        if chain.is_empty() && kind == BoundMemberKind::SortMember {
            continue;
        }
        // A key naming no operation of the spec is refused where the provision's coverage
        // is checked, and binds nothing here.
        let Some(spec_op) = kb.try_resolve_symbol(&format!("{spec_qn}.{op}")) else {
            continue;
        };
        let (Some(spec_info), Some(member_info)) = (
            crate::kb::op_info::lookup_operation_info(kb, spec_op),
            crate::kb::op_info::lookup_operation_info(kb, member),
        ) else {
            debug_assert!(
                false,
                "a provision of `{spec_qn}` binds `{op}` to `{}`, and one of the two has no \
                 operation record",
                kb.qualified_name_of(member),
            );
            continue;
        };
        let owner_params: Vec<Symbol> = kb.type_param_syms_of(owner).to_vec();
        let mut at_member: Vec<(Symbol, Value)> = Vec::new();
        let mut conflicting = None;
        let pairs = spec_info
            .params
            .iter()
            .map(|(_, t)| t)
            .zip(member_info.params.iter().map(|(_, t)| t))
            .chain(std::iter::once((&spec_info.return_type, &member_info.return_type)));
        for (spec_ty, member_ty) in pairs {
            let at = sigma_subst_type(kb, spec_ty, &sigma);
            bind_member_params(
                kb,
                &owner_params,
                member_ty,
                &at,
                &mut at_member,
                &mut conflicting,
            );
        }
        // A member the derivation supplies runs at the provider's own row of its sort, which
        // the derivation reads through (`V provides Mid[T = Int64, U = String]`): a parameter
        // of the sort the member's signature does not mention is fixed there. Read off the
        // signature alone, `Mid requires Sz[T = U]` was owed at no one type.
        if i >= written {
            if let [source] = provision_rows(kb, row.provider, owner).as_slice() {
                for (key, value) in source.bindings(kb) {
                    let Some(&p) = owner_params
                        .iter()
                        .find(|p| kb.local_name_of(**p) == kb.local_name_of(key))
                    else {
                        continue;
                    };
                    if !at_member.iter().any(|(q, _)| *q == p) {
                        at_member.push((p, value));
                    }
                }
            }
        }
        let mut unfixed: Vec<Symbol> = Vec::new();
        if kind == BoundMemberKind::SpecOperation {
            unfixed.extend(
                owner_params
                    .iter()
                    .filter(|p| !at_member.iter().any(|(q, _)| q == *p))
                    .copied(),
            );
            let spec = sort_view_value(kb, owner, at_member.iter().cloned())
                .expect("`anthill.reflect.SortView` resolves wherever a provision was loaded");
            out.push(BoundMemberRequirements {
                op,
                member,
                kind,
                entries: vec![RequiresEntry {
                    required_sort: owner,
                    spec,
                    supply: SupplySource::Required,
                    binder: None,
                }],
                unfixed,
                conflicting,
            });
            continue;
        }
        let mut entries = Vec::with_capacity(chain.len());
        for e in chain.entries() {
            for &p in &owner_params {
                if !unfixed.contains(&p)
                    && !at_member.iter().any(|(q, _)| *q == p)
                    && value_names_param(kb, &e.spec, p)
                {
                    unfixed.push(p);
                }
            }
            entries.push(RequiresEntry {
                required_sort: e.required_sort,
                spec: sigma_subst_type(kb, &e.spec, &at_member),
                supply: SupplySource::Required,
                binder: None,
            });
        }
        out.push(BoundMemberRequirements {
            op,
            member,
            kind,
            entries,
            unfixed,
            conflicting,
        });
    }
    out
}

/// The members a row derived through a spec's provision runs for the spec's operations it does
/// not bind: each operation whose implementation at the row's provider is the member the
/// derivation supplies — of that spec, or of one its own derived row is derived through
/// ([`member_of_the_derivation`], as [`resolve_op_target_at`] answers it at the row's
/// application) — with the operation's short name. `Mid provides Sp2[T = T]` beside `Mid.name(x:
/// T) = Sz[T = T].tagOf() + 50`, with `Mid requires Sz[T]`, gives `V`'s derived `Sp2[T = Int64]`
/// `name` and `Mid.name`, whose frame reads `Sz[T = Int64]`: the dictionary carries it, as it
/// carries a bound member's. Before, it carried nothing, and a dispatch of `Sp2.name` through
/// `Dictionary.instance[Sp2[T = Int64]]()` failed at run time ("landed on `Mid.name`, whose
/// parent `Mid` is neither the spec nor the provider of the dictionary").
///
/// Laid out where the walk takes it, and nowhere else, so the layout holds the frame of the
/// member a dispatch enters: where `V` writes its own `name`, the walk answers that, and nothing
/// is laid out for `Mid.name`. Where the walk refuses (a tie, or a provider supplying the
/// operation apart at its applications), nothing is laid out either: the dispatch raises that
/// refusal itself, at load where the typer builds the dictionary and at run time otherwise.
fn derived_members_of_row(
    kb: &KnowledgeBase,
    row: &ProvidesRow,
    bound: &[(String, Symbol)],
) -> Vec<(String, Symbol)> {
    if kb.derived_provision_origin_of(row.rid).is_none() {
        return Vec::new();
    }
    let application = SpecApplication::of_view(kb, row.spec_base, &row.spec_view);
    crate::kb::op_requirements::operations_of_sort(kb, row.spec_base)
        .into_iter()
        .filter_map(|op| {
            let short = short_op_name(kb, op).to_string();
            if bound.iter().any(|(b, _)| *b == short) {
                return None;
            }
            let short_sym = kb.lookup_symbol(&short)?;
            let member = member_of_the_derivation(kb, row.provider, row.spec_base, op, short_sym, Some(&application))
                .ok()
                .flatten()?;
            let entered = resolve_op_target_at(kb, row.provider, op, Some(&application)).ok()?;
            (kb.canonical_sym(entered) == kb.canonical_sym(member)).then_some((short, member))
        })
        .collect()
}

/// Are the `requires` written on `op`, an operation with a body in its spec, owed by the
/// provision that takes that body rather than by its call? They are where each is written over
/// the spec's parameters alone, which the provision fixes: `PartialOrd.gt(a: T, b: T) requires
/// WeakOrd[T]`. One that names a type parameter of the operation is the call's, since only the
/// call fixes it and the call may select its provider (`Desc.solo[Tagger = Loud](x, "s")`
/// over `solo[U](x: T, y: U) requires Tagger[T = U]`), and then all of them are.
pub(crate) fn spec_body_requires_are_the_provisions(kb: &mut KnowledgeBase, op: Symbol) -> bool {
    if defaulted_spec_op_parent(kb, op).is_none() {
        return false;
    }
    let own: Vec<RequiresEntry> = op_dict_entries(kb, op).op_entries().to_vec();
    if own.is_empty() {
        return false;
    }
    let Some(info) = crate::kb::op_info::lookup_operation_info(kb, op) else {
        return false;
    };
    let op_qn = kb.qualified_name_of(op).to_string();
    let op_params: Vec<Symbol> = info
        .type_params
        .iter()
        .flat_map(|(name, _)| {
            let scoped = kb.try_resolve_symbol(&format!("{op_qn}.{}", kb.local_name_of(*name)));
            std::iter::once(*name).chain(scoped)
        })
        .collect();
    own.iter()
        .all(|e| !op_params.iter().any(|&p| value_names_param(kb, &e.spec, p)))
}

/// Does the caller hold an instance of `spec` — a `requires` of its operation or of its sort,
/// a condition its clause declares, or the sort the clause is written in, each with what it
/// requires? A call of an operation of `spec` is then a call through a dictionary of `spec`,
/// and owes the requirements of a body written in the spec none of its own
/// ([`spec_body_requires_are_the_provisions`]): `bigger[A](a: A, b: A) requires PartialOrd[T
/// = A] = PartialOrd.gt(a, b)` owes no `WeakOrd[T = A]`. A call through nothing it holds is
/// the body's own call and owes them, as any call of an operation does.
pub(super) fn caller_holds_spec(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    held: &[HeldSpecView],
    spec: Symbol,
) -> bool {
    let reaches = |s: Symbol| {
        same_sort_canonical(kb, s, spec)
            || transitive_required_sorts(kb, s)
                .iter()
                .any(|r| same_sort_canonical(kb, *r, spec))
    };
    let chain = env.enclosing_frame_chain();
    chain.entries.iter().any(|e| reaches(e.required_sort))
        || held.iter().any(|h| reaches(h.spec_sort))
        || env.rule_domain().is_some_and(reaches)
}

/// The operations of the spec a provision row provides whose body in the spec the provider
/// takes — it writes no member for them, binds none, and no witness supplies one
/// ([`resolve_op_target`] answers the spec operation itself) — and which declare a `requires`
/// of their own, each with those requirements at the provision's binding: `Pt provides
/// PartialOrd[T = Pt]`, writing no `gt`, takes `PartialOrd.gt`'s body and owes its
/// `WeakOrd[T = Pt]`. Such a `requires` is the body's condition, owed by the provision and
/// checked where the provision is written, and not by a call through its dictionary.
///
/// NOT LAID OUT IN THE DICTIONARY, as a bound member's frame is: in the ordering tower it would
/// hold itself. `PartialOrd[T = Pair]`'s would carry `WeakOrd[T = Pair]`, whose own half carries
/// `PartialOrd[T = Pair]` (`WeakOrd` requires it) — measured, the load reported the cycle for
/// every carrier that provides both and writes `compare` alone. The body's slot is filled when
/// the body is entered, as an operation's own `requires` is.
pub(super) fn spec_body_requirements_of_row(
    kb: &mut KnowledgeBase,
    row: &ProvidesRow,
) -> Vec<BoundMemberRequirements> {
    let spec = row.spec_base;
    if same_sort_canonical(kb, spec, row.provider) {
        return Vec::new();
    }
    let ops: Vec<Symbol> = crate::kb::op_requirements::operations_of_sort(kb, spec)
        .into_iter()
        .filter(|&op| kb.op_body_node(op).is_some())
        .collect();
    if ops.is_empty() {
        return Vec::new();
    }
    let bindings = row.bindings(kb);
    let sigma = spec_param_sigma(kb, spec, &bindings);
    let spec_params: Vec<Symbol> = kb.type_param_syms_of(spec).to_vec();
    let mut out = Vec::new();
    for op in ops {
        if !spec_body_requires_are_the_provisions(kb, op)
            || resolve_op_target(kb, row.provider, op).ok() != Some(op)
        {
            continue;
        }
        let own: Vec<RequiresEntry> = op_dict_entries(kb, op).op_entries().to_vec();
        let mut unfixed: Vec<Symbol> = Vec::new();
        let entries = own
            .iter()
            .map(|e| {
                for &p in &spec_params {
                    if !unfixed.contains(&p)
                        && !sigma.iter().any(|(q, _)| *q == p)
                        && value_names_param(kb, &e.spec, p)
                    {
                        unfixed.push(p);
                    }
                }
                RequiresEntry {
                    required_sort: e.required_sort,
                    spec: sigma_subst_type(kb, &e.spec, &sigma),
                    supply: SupplySource::Required,
                    binder: None,
                }
            })
            .collect();
        out.push(BoundMemberRequirements {
            op: short_name_of(kb.qualified_name_of(op)).to_string(),
            member: op,
            kind: BoundMemberKind::SpecBody,
            entries,
            unfixed,
            conflicting: None,
        });
    }
    out
}

/// Bind each of `owner_params` that `member_ty` names to what `at` holds in its place: a
/// parameter met at a leaf takes the whole of `at` there, an application of one sort on both
/// sides is read argument by argument. A parameter met twice at two different types is
/// recorded in `conflicting`, its first binding kept.
fn bind_member_params(
    kb: &KnowledgeBase,
    owner_params: &[Symbol],
    member_ty: &Value,
    at: &Value,
    out: &mut Vec<(Symbol, Value)>,
    conflicting: &mut Option<(Symbol, Value, Value)>,
) {
    let param = view_ref_symbol(kb, member_ty)
        .or_else(|| match member_ty.head(kb) {
            ViewHead::Var(Var::Global(vid)) => kb.type_param_of_canonical_var(vid),
            _ => None,
        })
        .filter(|p| owner_params.contains(p));
    if let Some(p) = param {
        match out.iter().find(|(q, _)| *q == p) {
            None => out.push((p, at.clone())),
            Some((_, first)) => {
                if conflicting.is_none()
                    && !crate::kb::term_view::views_structurally_equal(kb, first, at)
                {
                    *conflicting = Some((p, first.clone(), at.clone()));
                }
            }
        }
        return;
    }
    let (Some((mf, member_args)), Some((af, at_args))) =
        (parametric_view_parts(kb, member_ty), parametric_view_parts(kb, at))
    else {
        return;
    };
    if !same_sort_canonical(kb, mf, af) {
        return;
    }
    for (k, m) in &member_args {
        let k_short = short_name_of(kb.qualified_name_of(*k));
        if let Some((_, a)) = at_args
            .iter()
            .find(|(ak, _)| short_name_of(kb.qualified_name_of(*ak)) == k_short)
        {
            bind_member_params(kb, owner_params, m, a, out, conflicting);
        }
    }
}

/// Where `provider`'s dispatch chain under `spec` ([`provider_dispatch_chain`]) holds the
/// frame of `member`, a member of a third sort the provision binds ([`BoundMemberFrame`]).
/// `None` where the chain lays no such member out.
pub(crate) fn bound_member_slots(
    kb: &mut KnowledgeBase,
    provider: Symbol,
    spec: Symbol,
    member: Symbol,
) -> Option<BoundMemberFrame> {
    let member_canon = kb.canonical_sym(member);
    provider_dispatch_layout(kb, provider, spec)
        .members
        .iter()
        .find(|(m, _)| *m == member_canon)
        .map(|(_, at)| at.clone())
}

/// Proposal 066 §7 — the operation-scoped half of the diagnostic
/// [`TypeError::ProvisionConditionOutOfScope`]: the provisions of `op_sym`'s carrier
/// holding a `spec_sort` condition that `op_sym`'s own chain does not — the evidence
/// the body would have had, written in one of those provisions' `where` blocks. Empty
/// leaves the refusal as it was.
pub(crate) fn hidden_conditions_over(
    kb: &mut KnowledgeBase,
    op_sym: Symbol,
    spec_sort: Symbol,
) -> SmallVec<[Symbol; 2]> {
    let mut out: SmallVec<[Symbol; 2]> = SmallVec::new();
    let Some(sort) = impl_parent_of_op(kb, op_sym) else {
        return out;
    };
    let own = op_dict_entries(kb, op_sym);
    let spec_canon = kb.canonical_sort_sym(spec_sort);
    for prov in provision_conditions(kb, sort) {
        let over_spec = prov.conditions.iter().any(|c| {
            spec_base_functor(kb, c.spec()).is_some_and(|b| kb.canonical_sort_sym(b) == spec_canon)
        });
        let visible = own
            .entries()
            .iter()
            .any(|e| kb.canonical_sort_sym(e.required_sort) == spec_canon);
        if over_spec && !visible && !out.contains(&prov.provided) {
            out.push(prov.provided);
        }
    }
    out
}

/// Proposal 066 §7.5 — a `where` block belongs to a spec the carrier provides through
/// ONE written clause. Two clauses of one spec are two alternatives (WI-1033), and a
/// member is still named `Carrier.op`: a block on one of them would back that member
/// for its clause only (§7.3), leaving the other clause unbacked, and a block on each
/// would declare `Carrier.op` twice. Members per clause is blocks-as-instances work,
/// recorded as 066's direction. Counted from the loader's clause record
/// ([`KnowledgeBase::provides_clause_count`]), not from `SortProvidesInfo` rows: two
/// clauses of one spec write one row, and a DERIVED row is no clause at all.
pub(super) fn check_member_blocks_have_one_clause(kb: &KnowledgeBase, errors: &mut Vec<LoadError>) {
    let Some(entity) = kb.try_resolve_symbol("anthill.reflect.ProvisionMemberInfo") else {
        return;
    };
    let mut reported: Vec<(Symbol, Symbol)> = Vec::new();
    for rid in kb.rules_by_functor(entity) {
        if !kb.is_fact(rid) {
            continue;
        }
        let head = kb.rule_head_value(rid);
        let Some(op) = crate::kb::op_info::head_field_term(kb, head, "operation")
            .and_then(|t| crate::kb::load::sort_ref_functor(kb, t))
        else {
            continue;
        };
        let (Some(carrier), Some(spec)) = (impl_parent_of_op(kb, op), provision_member_of(kb, op))
        else {
            continue;
        };
        let (carrier, spec) = (kb.canonical_sort_sym(carrier), kb.canonical_sort_sym(spec));
        let clauses = kb.provides_clause_count(carrier, spec);
        if clauses > 1 && !reported.contains(&(carrier, spec)) {
            reported.push((carrier, spec));
            errors.push(LoadError::Other {
                message: format!(
                    "`{carrier}` provides `{spec}` in {clauses} clauses, and one of them has a \
                     `where` block: a block member backs only its own clause, so the other \
                     clauses would have no `{member}`. Alternative provisions of one spec \
                     cannot carry member blocks yet (proposal 066 §7.5)",
                    carrier = kb.qualified_name_of(carrier),
                    spec = kb.qualified_name_of(spec),
                    member = kb.qualified_name_of(op).rsplit('.').next().unwrap_or(""),
                ),
            });
        }
    }
}

/// Proposal 066 §7.3 — the provision `carrier.op_short` is a block member of, when that
/// is NOT `spec`: the carrier's operation of this name belongs to another provision and
/// cannot back `spec`'s. `None` when the carrier has no such operation, or it is written
/// outside every block, or in `spec`'s own block.
pub(super) fn foreign_block_member(
    kb: &KnowledgeBase,
    carrier_qn: &str,
    op_short: &str,
    spec: Symbol,
) -> Option<Symbol> {
    let op = kb.try_resolve_symbol(&format!("{carrier_qn}.{op_short}"))?;
    let owner = provision_member_of(kb, op)?;
    (kb.canonical_sort_sym(owner) != kb.canonical_sort_sym(spec)).then_some(owner)
}

/// Proposal 066 — the provision `op_sym` is a member of: the base sort of the spec
/// whose `where` block it is written in (`ProvisionMemberInfo`), or `None` for an
/// operation written anywhere else.
fn provision_member_of(kb: &KnowledgeBase, op_sym: Symbol) -> Option<Symbol> {
    if let Some(hit) = kb.provision_member_cache.borrow().get(&op_sym) {
        return *hit;
    }
    let found = provision_member_of_uncached(kb, op_sym);
    kb.provision_member_cache.borrow_mut().insert(op_sym, found);
    found
}

fn provision_member_of_uncached(kb: &KnowledgeBase, op_sym: Symbol) -> Option<Symbol> {
    let entity = kb.try_resolve_symbol("anthill.reflect.ProvisionMemberInfo")?;
    let op_canon = kb.canonical_sort_sym(op_sym);
    for rid in kb.rules_by_functor(entity) {
        if !kb.is_fact(rid) {
            continue;
        }
        let head = kb.rule_head_value(rid);
        let (Some(op), Some(provided)) = (
            crate::kb::op_info::head_field_term(kb, head, "operation"),
            crate::kb::op_info::head_field_term(kb, head, "provided"),
        ) else {
            continue;
        };
        let (Some(op), Some(provided)) = (
            crate::kb::load::sort_ref_functor(kb, op),
            crate::kb::load::sort_ref_functor(kb, provided),
        ) else {
            debug_assert!(
                false,
                "066: a `ProvisionMemberInfo` row with an unreadable field"
            );
            continue;
        };
        if kb.canonical_sort_sym(op) == op_canon {
            return Some(provided);
        }
    }
    None
}

/// WI-1033 — one carrier's conditional provisions, read from the
/// `ProvidesConditionInfo` FACTS the loader emits. Grouped per provision (keyed by the
/// provided spec's base sort) and in fact order, which is the same referent
/// [`direct_requires`] uses for the sort-level half — they are separate per-functor
/// scans, so they cannot interleave.
///
/// Grouped per CLAUSE — the `clause` field — and NOT per provided base. The first cut
/// merged by base and it was WRONG for the one reader that refuses: a provision's
/// conditions are a CONJUNCTION within a clause and a DISJUNCTION across clauses, so
/// `provides Lo[D] :- SA[P]` beside `provides Lo[D] :- SB[Q]` is two ways for `Lo[D]`
/// to hold, and merging them demanded both. MEASURED: adding the second clause — which
/// can only WIDEN where `Lo[D]` holds — turned a clean load into a
/// `ProvisionConditionsTooWeak` refusal.
///
/// Proposal 066 §7 reads these groups two ways: a spec provided through ONE clause
/// lays that clause's conditions out as slots ([`provider_dict_chain`]); a spec with
/// several clauses has them decided as alternatives at the dispatch
/// ([`alternative_condition_goals`]).
pub(crate) fn provision_conditions(
    kb: &KnowledgeBase,
    sort_sym: Symbol,
) -> Vec<ProvisionConditions> {
    // WI-20260920-E3DC5: the canonical-`sort_ref` bucket of `provides_index`. This
    // predicate answers about ONE sort and is asked ~877 times per stdlib load; without
    // a bucket each of those walked the whole relation, so its cost was
    // `calls × relation` and grew with any pass that adds conditioned provisions.
    provision_conditions_among(kb, sort_sym, condition_rids_by_carrier(kb, sort_sym))
}

/// [`provision_conditions`] by a walk of EVERY condition fact: the definition the
/// bucket's answer is held to. It was the arm taken while the index was dropped; nothing
/// takes it now but the tests that hold the bucket to it.
#[cfg(test)]
pub(crate) fn provision_conditions_scanned(
    kb: &KnowledgeBase,
    sort_sym: Symbol,
) -> Vec<ProvisionConditions> {
    let every = kb
        .try_resolve_symbol("anthill.reflect.ProvidesConditionInfo")
        .map(|relation| kb.rules_by_functor(relation))
        .unwrap_or_default();
    provision_conditions_among(kb, sort_sym, every)
}

/// The groups of `sort_sym`'s conditions among `rids`: its bucket, or — for
/// [`provision_conditions_scanned`] — the whole relation.
fn provision_conditions_among(
    kb: &KnowledgeBase,
    sort_sym: Symbol,
    rids: Vec<crate::kb::RuleId>,
) -> Vec<ProvisionConditions> {
    let mut out: Vec<ProvisionConditions> = Vec::new();
    for rid in rids {
        // [`decoded_condition_row`] — the shared decode, so this predicate and the bucket
        // it now reads through cannot answer about different sets of facts.
        let Some((owner, provided_base, condition)) = decoded_condition_row(kb, rid) else {
            continue;
        };
        // The bucket's own key, read again off the decoded row — and what scopes the
        // answer to one sort where the rids are the whole relation (the scanned form).
        if !same_sort_canonical(kb, owner, sort_sym) {
            continue;
        }
        let head = kb.rule_head_value(rid);
        // The clause index is what separates two provisions of one spec at one
        // application; without it they merge and their conditions read as a conjunction.
        let clause = crate::kb::op_info::head_field_term(kb, head, "clause")
            .and_then(|t| match kb.get_term(t) {
                Term::Const(Literal::Int(n)) => Some(*n),
                _ => None,
            })
            .unwrap_or(-1);
        match out
            .iter_mut()
            .find(|g| g.clause == clause && same_sort_canonical(kb, g.provided, provided_base))
        {
            Some(g) => g.conditions.push(condition),
            None => out.push(ProvisionConditions {
                provided: provided_base,
                clause,
                conditions: vec![condition],
            }),
        }
    }
    out
}

/// WI-20260919-9KYPA — does `carrier` provide `spec` only UNDER CONDITIONS?
///
/// The question separates a partial LEAF (`Float`, a `Partial` composite — an
/// unconditional `NonEq`) from a carrier that is partial only at some arguments
/// (`NonEq[List] :- NonEq[T]`). Two readers need that separation and would be wrong
/// without it, each measured:
///
///  * [`check_eq_noneq_exclusive`] — a conditional `Eq` beside a conditional `NonEq` is
///    not a contradiction (they hold at different arguments), while an unconditional
///    claim on either side does contradict the other.
///  * `eq_derive::noneq_provider_sorts` — the `Partial` fixpoint's SEED. A conditional
///    `NonEq` is not a partial leaf, and seeding from one made every composite with a
///    `List` field `Partial` on the second load phase (the rows persist), which then
///    collided with those composites' own `provides Eq`.
///
/// COARSE, deliberately and identically for both: "has a clause with conditions", not
/// "has no clause without them". A carrier mixing an unconditional clause with a
/// conditional one for the SAME spec reads as conditional. Nothing writes that today,
/// and the two readers have to agree — a split where one calls such a carrier a leaf and
/// the other does not is exactly the disagreement `EqClassification`'s comment forbids.
pub(crate) fn provision_is_conditional(kb: &KnowledgeBase, carrier: Symbol, spec: Symbol) -> bool {
    let spec_canon = kb.canonical_sort_sym(spec);
    provision_conditions(kb, carrier)
        .iter()
        .any(|g| kb.canonical_sort_sym(g.provided) == spec_canon && !g.conditions.is_empty())
}

/// WI-1033 — one conditional provision's goals, decoded out of its
/// `ProvidesConditionInfo` facts. The in-memory shape [`provision_conditions`] hands
/// [`provider_dict_chain`]; the facts are the record.
pub(crate) struct ProvisionConditions {
    /// Base sort of the spec this provision provides — the key a chain is laid out by.
    pub(crate) provided: Symbol,
    /// Which `provides` clause of the carrier, in source order. Two clauses may provide
    /// one spec, and their condition lists are ALTERNATIVES.
    pub(crate) clause: i64,
    /// The conditions of THIS clause, in fact order. A conjunction.
    pub(crate) conditions: Vec<ProvisionCondition>,
}

/// WI-869 — does a body owned by `sort` READ requirement slots, i.e. must a call
/// into it thread a dictionary? The gate every "does this callee need a dict" test
/// asks, in ONE place because there are three of them and they must agree with what
/// [`synth_req_names`] names.
///
/// Was spelled `!requires_chain(s).is_empty()` — the TRANSITIVE chain, whose
/// emptiness is the direct chain's (transitive ⊇ direct, and it is built by
/// descending from direct), so the swap changes nothing for a sort with no
/// conditional provision. It changes everything for one that has ONLY conditional
/// provisions: `Pair` declares no sort-level `requires` at all, so the old test said
/// "needs no dictionary" and its bodies got an EMPTY frame while reading the slots
/// its provisions' `:- goals` put there.
///
/// Proposal 066 §7: asked of the OPERATION, because the owner half of its frame is its
/// sort's chain under the provision it is a member of — a `Pair.fst` outside every
/// block reads nothing, `Pair.eq` in the `PartialEq` block reads two slots.
pub(crate) fn op_reads_requirement_slots(kb: &mut KnowledgeBase, op: Symbol) -> bool {
    !op_owner_dict_entries(kb, op).is_empty()
}

/// WI-1033 — a chain a dictionary is LAID OUT by, carrying the sort whose slot NAMES
/// it goes with. THE type that makes the layout invariant enforceable rather than
/// merely written down.
///
/// The invariant is "a producer that zips entries against `__req_*` names must take
/// both from ONE chain", and WI-869 broke it four times by repointing the namer while
/// four producers kept reading `direct_requires_chain`. Three were invisible to a green
/// suite. A newtype over the entries ALONE would not have caught them — no site *passes*
/// a chain to the namer, each one *calls* it with a `Symbol` and the namer re-derives —
/// so the fix is that the chain OWNS its namer: [`Self::names`] answers for the same
/// `owner` [`Self::entries`] was built from, and a caller cannot spell one without the
/// other.
///
/// EXACTLY WHAT THAT BUYS, stated precisely because a looser version of this comment
/// said "come from the same value" and "`provider_dict_entries` is the only way to make
/// one", and both were false. `names()` RE-DERIVES from `owner` through the memoized
/// `provider_dict_chain`; it agrees with `entries` because both memos are cleared
/// together by `invalidate_requires_chain_cache`, which has no production caller — a
/// `DictChain` snapshot held across a pass (`req_insertion::chain_for`,
/// `TypingEnv.enclosing`) is therefore stable, and would need re-examining if
/// invalidation ever ran mid-pass. And `unnamed`/`empty` are constructors too; what no
/// constructor offers is a chain whose entries and names come from DIFFERENT sorts.
///
/// `owner: None` is the no-enclosing-sort case: names empty, so every `name_at` is
/// `None`.
///
/// WI-822 LEG 1 — A CHAIN MAY ALSO BE KEYED BY AN OPERATION. An op-scoped `requires`
/// (WI-448/WI-562, written on the operation rather than its sort) contributes frame
/// slots too, and they are that OPERATION's, not its sort's: two members of one sort
/// have different op chains, so a per-sort layout cannot hold them. The layout is
/// therefore `owner`'s chain FOLLOWED BY `op`'s own — the sort half keeps its indices
/// and its names, which is what lets every sort-keyed reader stay correct while the
/// op half is appended (see [`op_dict_entries`]).
#[derive(Clone)]
pub struct DictChain {
    pub(super) owner: Option<Symbol>,
    /// WI-822 LEG 1 — the OPERATION whose own op-scoped chain occupies the entries
    /// after the first [`Self::sort_len`]. `None` for a plain sort chain, which is
    /// every chain of an operation that writes no `requires` of its own.
    pub(super) op: Option<Symbol>,
    /// How many leading entries belong to `owner`. Equals `entries.len()` whenever
    /// `op` is `None`, so the split is structural rather than a convention two
    /// readers must keep.
    pub(super) sort_len: usize,
    pub(super) entries: Rc<Vec<RequiresEntry>>,
    /// Proposal 066 §7 — the provision whose conditions follow `owner`'s sort-level
    /// `requires` ([`provision_layout_key`], normalized: `None` is the sort-level chain,
    /// which is every chain of a carrier with no conditional provision). Part of the
    /// OWNER, not an annotation: [`Self::names`] answers for `(owner, provision)`.
    pub(super) provision: Option<Symbol>,
    /// Proposal 073 §2 — a lambda body's chain: the entries its parameters typed at a spec
    /// over a parameter add after the chain it is written in ([`Self::with_instance_binders`]).
    /// `None` for every chain that is not a lambda body's.
    pub(super) locals: Option<LambdaLocals>,
}

/// [`DictChain::locals`]: where a lambda body's own entries start, and the names of the whole
/// chain's slots, the declared ones and then the lambda's, computed once where the chain is
/// built. No operation or sort names the lambda's, so they are read by name only: a call
/// covered by one reads its dictionary as `var_ref(name)` ([`DictChain::local_name_at`]).
#[derive(Clone)]
pub struct LambdaLocals {
    first: usize,
    names: Rc<Vec<Symbol>>,
}

impl DictChain {
    /// The chain of a call with no enclosing sort.
    pub fn empty() -> Self {
        DictChain::unnamed(Vec::new())
    }

    /// A chain whose slots have NO NAMES — a caller with no enclosing sort, and the
    /// synthetic callers the projection tests build.
    ///
    /// Every [`Self::name_at`] answers `None`, so a projection that needs a name falls
    /// through instead of indexing a naming that belongs to a different list: through
    /// this constructor a wrong chain yields no dictionary rather than a mis-indexed
    /// one. That claim was written before it was true — the `FromScope` path named its
    /// slot from a separately-passed `caller_sort` and would happily have indexed the
    /// other list; `emit_tree_as_projection` takes the chain now, which is what closed
    /// the last of the three naming paths.
    pub fn unnamed(entries: Vec<RequiresEntry>) -> Self {
        let sort_len = entries.len();
        DictChain {
            owner: None,
            op: None,
            sort_len,
            entries: Rc::new(entries),
            provision: None,
            locals: None,
        }
    }

    pub fn entries(&self) -> &[RequiresEntry] {
        &self.entries
    }

    /// Proposal 066 §7 — the provision layout key of the owner half (see the field).
    pub fn provision(&self) -> Option<Symbol> {
        self.provision
    }

    /// The sort whose chain the prefix is — `None` for an unnamed chain.
    pub fn owner(&self) -> Option<Symbol> {
        self.owner
    }

    /// WI-822 LEG 1 — how many leading entries are the OWNER SORT's. Slots at or
    /// past it are the operation's own (see the type doc). Every sort-keyed
    /// producer — a dictionary's [`DictLayout`], `expand_dispatching_dict`'s
    /// `slots_for` slice — fills exactly this prefix.
    pub fn sort_len(&self) -> usize {
        self.sort_len
    }

    /// The op-scoped tail: the entries this chain's OPERATION contributed, or empty
    /// for a plain sort chain.
    pub fn op_entries(&self) -> &[RequiresEntry] {
        &self.entries[self.sort_len..]
    }

    /// The shared `Rc` — for a consumer that stores the chain (a per-op-body snapshot)
    /// rather than reading it once.
    pub fn entries_rc(&self) -> Rc<Vec<RequiresEntry>> {
        Rc::clone(&self.entries)
    }

    /// The `__req_<spec>` frame-slot names for THIS chain, index for index.
    ///
    /// WI-822 LEG 1: the owner sort's names then the operation's own, which is the
    /// order [`Self::entries`] is in. The two halves are named by two functions on
    /// purpose — `synth_req_names_of` must keep answering the SAME list for a sort
    /// whether or not some member of it also writes `requires`, since every
    /// sort-keyed producer (a dictionary's layout, `expand_dispatching_dict`) names
    /// its slots from it. A collision between the halves is therefore resolved on
    /// the OP side (see [`synth_op_req_names_of`]).
    pub fn names(&self, kb: &mut KnowledgeBase) -> Rc<Vec<Symbol>> {
        match &self.locals {
            None => self.declared_names(kb),
            Some(locals) => Rc::clone(&locals.names),
        }
    }

    /// The names of the entries the owner and the operation declare — every entry but a
    /// lambda body's own ([`Self::locals`]).
    fn declared_names(&self, kb: &mut KnowledgeBase) -> Rc<Vec<Symbol>> {
        match (self.owner, self.op) {
            (Some(o), None) => synth_req_names_of(kb, o, self.provision),
            (owner, Some(op)) => {
                // Memoized: this is a per-dispatch read (the op-scoped frame push, the
                // caller-slot strip, the deferred-slot lookup), and concatenating two
                // memoized halves on every one of them is the whole cost.
                if let Some(cached) = kb.op_frame_names_cache.borrow().get(&op) {
                    return cached.clone();
                }
                let mut out: Vec<Symbol> = match owner {
                    Some(o) => (*synth_req_names_of(kb, o, self.provision)).clone(),
                    None => Vec::new(),
                };
                out.extend_from_slice(&synth_op_req_names_of(kb, op));
                let rc = Rc::new(out);
                kb.op_frame_names_cache.borrow_mut().insert(op, rc.clone());
                rc
            }
            (None, None) => Rc::new(Vec::new()),
        }
    }

    /// Slot `idx`'s name; `None` iff out of range.
    pub fn name_at(&self, kb: &mut KnowledgeBase, idx: usize) -> Option<Symbol> {
        self.names(kb).get(idx).copied()
    }

    /// Proposal 073 §2 — slot `idx`'s name where it is a lambda body's own entry
    /// ([`Self::locals`]), which no operation's chain names: a call that reads it reads it by
    /// this name. `None` for every other slot.
    pub fn local_name_at(&self, idx: usize) -> Option<Symbol> {
        let locals = self.locals.as_ref()?;
        (idx >= locals.first).then(|| locals.names.get(idx).copied()).flatten()
    }

    /// Proposal 073 §2 — this chain, followed by `entries`, the requirements a lambda's
    /// parameters typed at a spec over a parameter stand for (each `SupplySource::Instance`),
    /// and the name of each one's slot. A name is the spec's slot name and the entry's place in
    /// the chain, `__req_additive@3`, so a lambda written in another lambda's body names its
    /// own apart from the outer one's, and from every operation's slot.
    pub(super) fn with_instance_binders(
        &self,
        kb: &mut KnowledgeBase,
        entries: Vec<RequiresEntry>,
    ) -> (DictChain, Vec<Symbol>) {
        let mut all: Vec<RequiresEntry> = (*self.entries).clone();
        let mut all_names: Vec<Symbol> = (*self.names(kb)).clone();
        debug_assert_eq!(all_names.len(), all.len(), "a chain names each of its slots");
        let first = match &self.locals {
            Some(outer) => outer.first,
            None => all.len(),
        };
        let mut names: Vec<Symbol> = Vec::with_capacity(entries.len());
        for entry in entries {
            let name = format!("{}@{}", req_slot_base(kb, entry.required_sort), all.len());
            let name = kb.intern(&name);
            names.push(name);
            all_names.push(name);
            all.push(entry);
        }
        let chain = DictChain {
            entries: Rc::new(all),
            locals: Some(LambdaLocals {
                first,
                names: Rc::new(all_names),
            }),
            ..self.clone()
        };
        (chain, names)
    }
}

impl std::ops::Deref for DictChain {
    type Target = [RequiresEntry];
    fn deref(&self) -> &[RequiresEntry] {
        &self.entries
    }
}

/// The dictionary chain of `sort_sym` under `provision` — the ONLY constructor of a
/// non-empty [`DictChain`], and the drop-in for the `direct_requires_chain_rc` reads
/// that are dictionary LAYOUT rather than a sort's declared contract.
///
/// Proposal 066 §7: `provision` is the provision the chain is laid out FOR — the
/// provided spec of a dispatch, or the provision whose `where` block an operation is
/// written in ([`op_owner_provision`]); `None` is the sort-level chain, the frame of an
/// operation outside every block. Normalized through [`provision_layout_key`], so a
/// carrier with no conditional provision answers the sort-level `Rc` for any of them.
/// WI-20261001-80ZV8 — a caller's chain AT THE CALLER'S INSTANCE: every reference to a type
/// parameter in the body's scope replaced by the body's rigid for it.
///
/// A clause is stored against the declared parameter (`requires Tag[T = T]` holds `T`'s own
/// symbol), and a cover reads it through the CALL's substitution ([`sigma_class`]). From
/// another sort that is the caller's own parameter either way — σ binds the CALLEE's
/// variables, and the caller's canonicalize to their rigids. In a call INTO THE CALLER'S OWN
/// SORT the two are one variable, and σ's binding of it is the callee's instance: a sibling
/// call at `T = D` read the caller's `Tag[T = T]` as `Tag[T = D]`, which then "covered" the
/// callee's requirement and forwarded the caller's dictionary for it (MEASURED: `tagIn(other)`
/// over an `other: Box[T = D]` inside `sort Box requires Tag[T = T]` answered with the
/// caller's provider, with or without a `requires Tag[T = D]` on the calling operation).
/// Spelled in rigids, a clause is the caller's whatever σ says — a rigid is where the chase
/// ends.
///
/// The chain's NAMES and layout are its owner's and do not move; only what each entry is
/// ABOUT is restated.
///
/// PER CALL, NOT ONCE ON THE ENVIRONMENT, although every clause of a body could be stated
/// this way: a rigid is minted per body check and must not outlive it (WI-1059), and the
/// environment's chain is what a `DeferToRequirement` class copies its matched entry from
/// — a class that is stored on the occurrence and read after the pass. Here the restated
/// chain goes to a dictionary build and is dropped with it.
pub(super) fn chain_at_callers_instance(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
) -> DictChain {
    let entries: Vec<RequiresEntry> = chain
        .entries()
        .iter()
        .map(|entry| RequiresEntry {
            required_sort: entry.required_sort,
            // On whichever carrier the clause rides ([`rewrite_type_leaves`]): a parameter
            // beneath a type that holds a value is restated as any other is. A rigid is
            // where the chase ends, and stays.
            spec: rewrite_type_leaves(kb, &entry.spec, &|kb, leaf| {
                let (vid, is_rigid) = elem_var_step(kb, leaf)?;
                if is_rigid {
                    return None;
                }
                param_rigids
                    .iter()
                    .find(|(canonical, _)| *canonical == vid)
                    .map(|(_, rigid)| Value::term(*rigid))
            })
            .unwrap_or_else(|| entry.spec.clone()),
            supply: entry.supply,
            binder: entry.binder,
        })
        .collect();
    DictChain {
        entries: Rc::new(entries),
        ..chain.clone()
    }
}

pub fn provider_dict_entries(
    kb: &mut KnowledgeBase,
    sort_sym: Symbol,
    provision: Option<Symbol>,
) -> DictChain {
    let key = provision_layout_key(kb, sort_sym, provision);
    let entries = provider_dict_chain(kb, sort_sym, key);
    let sort_len = entries.len();
    DictChain {
        owner: Some(sort_sym),
        op: None,
        sort_len,
        entries,
        provision: key,
        locals: None,
    }
}

/// Proposal 066 §7 — the provision whose `where` block `op_sym` is written in, as the
/// `provision` argument of [`provider_dict_entries`]: the owner half of the
/// operation's frame. `None` for an operation outside every block.
pub fn op_owner_provision(kb: &KnowledgeBase, op_sym: Symbol) -> Option<Symbol> {
    provision_member_of(kb, op_sym)
}

/// Proposal 066 §7.4 — the normalized layout key of `op_sym`'s owner half.
pub(super) fn callee_frame_key(kb: &mut KnowledgeBase, op_sym: Symbol) -> Option<Symbol> {
    op_owner_dict_entries(kb, op_sym).provision()
}

/// Proposal 066 §7.4 — may a callee OF THE CALLER'S OWN SORT, laid out under
/// `callee_key`, read the caller's frame as its own (WI-418's same-sort inherit)? Yes
/// when its chain is the sort-level one — the prefix every chain of the sort shares,
/// named alike in each — or the caller's own. Otherwise the callee's provision holds
/// conditions the caller's frame does not, and it needs a dictionary of its own.
pub(super) fn frame_serves_callee(caller: &DictChain, callee_key: Option<Symbol>) -> bool {
    callee_key.is_none() || callee_key == caller.provision()
}

/// Proposal 066 §7 — the OWNER half of `op_sym`'s frame: its sort's chain under the
/// provision it is a member of. Empty for a free operation.
pub fn op_owner_dict_entries(kb: &mut KnowledgeBase, op_sym: Symbol) -> DictChain {
    match impl_parent_of_op(kb, op_sym) {
        Some(s) => {
            let p = op_owner_provision(kb, op_sym);
            provider_dict_entries(kb, s, p)
        }
        None => DictChain::empty(),
    }
}

/// WI-822 LEG 1 — **THE** frame layout of an OPERATION: its parent sort's dictionary
/// chain followed by the operation's OWN op-scoped `requires` (WI-448/WI-562).
///
/// An op-scoped `requires` had no frame slot at all before this: [`synth_req_names`]
/// is keyed by the parent SORT, so `List.member requires Eq[T]` named nothing and the
/// requirement was served by VALUE-DIRECTED dispatch instead — correctly, wherever a
/// receiver value can direct it (WI-817's relay chain computes its 551 with no
/// dictionary anywhere, and still does). It cannot be served where NO value can: a
/// spec op with no receiver argument (`zero() -> T`) whose two providers therefore
/// tie, which was refused AT LOAD while its sort-level twin loaded and was right.
/// That asymmetry is what this chain closes.
///
/// CONTAINMENT, and it is the property everything else rests on: for an operation
/// that writes no `requires` of its own this returns [`provider_dict_entries`]'
/// value VERBATIM — the same `Rc`, the same `owner`, `op: None`, so `names()` is the
/// same memoized list. Only an op that actually declares `requires` gains slots, and
/// only after its sort's, so no sort-keyed index or name moves.
pub fn op_dict_entries(kb: &mut KnowledgeBase, op_sym: Symbol) -> DictChain {
    // `impl_parent_of_op`, NOT the Sort-kind-filtered `impl_parent_sort_of_op`, because
    // this must name the SAME owner every other producer of this frame names:
    // `TypingEnv::set_enclosing_sort` (through the loader's `parent_sym`),
    // `seed_entry_requirements`, `expand_dispatching_dict` and `start_apply_same_sort`'s
    // inherit test all read the unfiltered parent. A namespace-level `requires` is a
    // real chain — `load_requires_decl` asserts `SortRequiresInfo` with the NAMESPACE as
    // its `sort_ref` — so the kind filter would drop slots those producers do fill, and
    // would then not count their bases when disambiguating an op slot's name.
    let sort = impl_parent_of_op(kb, op_sym);
    let base = match sort {
        // Proposal 066 §7: the owner half is the chain of the provision whose block the
        // operation is written in — the sort-level chain outside every block.
        Some(s) => {
            let p = op_owner_provision(kb, op_sym);
            provider_dict_entries(kb, s, p)
        }
        // A free operation with no parent segment at all: no sort half, but it may
        // still write its own `requires`, and those slots are as real as any.
        None => DictChain::empty(),
    };
    let op_entries = op_requires_chain_rc(kb, op_sym);
    if op_entries.is_empty() {
        return base;
    }
    let sort_len = base.entries.len();
    // The cache read is its OWN statement: a `match` over `borrow()` holds the guard
    // across both arms, and the miss arm's `borrow_mut()` then panics `RefCell already
    // borrowed` — which is exactly what it did, on 3681 tests.
    let cached = kb.op_dict_chain_cache.borrow().get(&op_sym).cloned();
    let entries = match cached {
        Some(hit) => hit,
        None => {
            let mut v: Vec<RequiresEntry> = (*base.entries).clone();
            v.extend(op_entries.iter().cloned());
            let rc = Rc::new(v);
            kb.op_dict_chain_cache
                .borrow_mut()
                .insert(op_sym, rc.clone());
            rc
        }
    };
    DictChain {
        owner: base.owner,
        op: Some(op_sym),
        sort_len,
        entries,
        provision: base.provision,
        locals: None,
    }
}

/// WI-20260923-32XFQ — the bindings an op-scoped `requires` entry's BARE APPLICATION
/// writes (`Desc[MT]`, `Monoid[T = HT]` — the shape `push_op_requires_clause_term`
/// stores): its NAMED type-parameter bindings, keyed as written, and each POSITIONAL
/// paired with the SHORT NAME of the declared parameter it fills. The one decode under
/// [`goal_from_op_requires_entry`] and [`normalize_op_requires_entry`], which spelled it
/// line for line and differ only in how they key a positional — a bare interned short name
/// for the goal, the spec's registered parameter symbol for the `SortView`.
///
/// Positionals fill the parameters no named binding took, in declaration order —
/// `KnowledgeBase::positional_param_slots`, the rule's one owner. Every positional is read
/// on the carrier it rides; pairing is by POSITION, so one left out would shift every later
/// value onto the wrong parameter. `None`, and the caller decodes nothing, in the one case
/// a pairing would be FABRICATED:
///   * MORE positionals than the spec has free parameters: not a spec application at
///     all. Reached from real source, so not a `debug_assert` — MEASURED on
///     `wi840_named_requires_slot_test`'s `operation div[neq](…) requires neq(b, 0)`,
///     where a type parameter named `neq` CAPTURES the head of the operation's own value
///     precondition, so [`is_value_precondition_clause`] sees a `Sort`-kinded functor
///     and does not filter the clause. That program is refused at load by WI-840's own
///     collision check (and an over-applied spec clause by the op-contract gate in
///     `convert_term`).
///
/// A third copy, in `check_provider_requires`, reads the view's raw term and keys σ by
/// short name — it reads a provision's `SortView`, not an op clause, and stays its own.
#[allow(clippy::type_complexity)]
pub(super) fn op_requires_application_bindings(
    kb: &KnowledgeBase,
    entry: &RequiresEntry,
) -> Option<(SmallVec<[(Symbol, Value); 2]>, Vec<(String, Value)>)> {
    let spec_qn = kb.qualified_name_of(entry.required_sort);
    // Each binding on the carrier it rides: a clause that holds a value says its parameter
    // as plainly as one that is a term.
    let bindings: SmallVec<[(Symbol, Value); 2]> = view_named_children(kb, &entry.spec)
        .into_iter()
        .filter(|(key, _)| is_type_param_binding(kb, *key, spec_qn))
        .collect();
    let pos_arity = match entry.spec.head(kb) {
        ViewHead::Functor { pos_arity, .. } => pos_arity,
        _ => 0,
    };
    let mut positional: Vec<(String, Value)> = Vec::new();
    if pos_arity > 0 {
        let declared = kb.type_params_of_sort(entry.required_sort);
        let slots = KnowledgeBase::positional_param_slots(
            &declared,
            |d| bindings.iter().any(|(k, _)| kb.local_name_of(*k) == d),
            pos_arity,
        );
        let slots = slots.into_iter().collect::<Option<Vec<usize>>>()?;
        positional = view_pos_children(kb, &entry.spec, pos_arity)
            .into_iter()
            .zip(slots)
            .map(|(val, i)| (declared[i].clone(), val))
            .collect();
    }
    Some((bindings, positional))
}

/// WI-822 LEG 1 — re-spell an OP-SCOPED `requires` entry in the SORT-level shape, so
/// the composed chain has ONE entry shape and every chain predicate reads it.
///
/// [`RequiresEntry::spec`] has two shapes, and this is the fork
/// [`goal_from_op_requires_entry`]'s doc documented without owning: a SORT-level
/// requirement's spec is `SortView(Base, T = …)`, while `push_op_requires_clause_term`
/// stores an op-scoped clause as the BARE APPLICATION the author wrote (`Desc[MT]`,
/// `Monoid[T = HT]`), whose head IS the spec base. `unwrap_spec_view` answers
/// `(functor, no bindings)` for a bare one — and "no bindings" is a WILDCARD to every
/// reader that consumes it, so an unnormalized op entry would cover ANY dep of its
/// spec in `entries_cover`, resolve to a binding-free goal in Strategy 3, and
/// substitute nothing under `substitute_spec_via_subst`. MEASURED before this: the
/// three op-scoped WI-817 witnesses each built a `var_ref` forward against a caller
/// slot that no call site had filled, and died `var_ref(__req_desc) unbound`.
///
/// NORMALIZED HERE, at the chain composition, and NOT at the producer. The producer
/// fix is the wider one that doc names, and it would move every OTHER reader of
/// `op_requires_entries` at the same time — `op_requires_covers`' carrier map,
/// `goal_from_op_requires_entry`, `callee_requirement_slots`,
/// `requirement_ranges_over_owner_tparams` — each of which decodes the bare shape on
/// purpose today. The chain is the one place the two shapes must be interchangeable,
/// because it is the one place they are indexed and named together.
///
/// Positionals fill the parameters no named binding took, in declaration order —
/// the same rule [`goal_from_op_requires_entry`] applies, and the stdlib's own
/// spelling (`requires Eq[T]`) is positional. A clause with more positionals than the
/// spec has free parameters leaves the entry AS WRITTEN: the slot still exists and is
/// still named, so nothing desynchronizes, but it carries the bare shape and reads as
/// binding-free — loud in debug, since a clause the loader accepted should decode here.
pub(super) fn normalize_op_requires_entry(kb: &mut KnowledgeBase, entry: &RequiresEntry) -> RequiresEntry {
    if kb.try_resolve_symbol("anthill.reflect.SortView").is_none() {
        // No `anthill.reflect` in this KB — nothing reads a `SortView` either.
        return entry.clone();
    }
    // Already sort-shaped: nothing to do. `unwrap_spec_view_value` cannot answer this —
    // it reports `(functor, no bindings)` for a BARE application too, which is the very
    // shape being normalized — so the test is on the HEAD FUNCTOR being `SortView`.
    // Total and cheap, so a future producer that emits the normalized shape (the wider
    // fix `goal_from_op_requires_entry`'s doc names) passes straight through here.
    if matches!(
        entry.spec.head(kb),
        ViewHead::Functor { functor: f, .. } if is_sort_view_functor(kb, f)
    ) {
        return entry.clone();
    }
    // Undecodable (see [`op_requires_application_bindings`]): leave it as written rather
    // than pair positionals with the WRONG parameter names, which would be a fabricated
    // binding.
    let Some((bindings, positional)) = op_requires_application_bindings(kb, entry) else {
        return entry.clone();
    };
    // WI-20261003-QGVB1 — a binding written `?` is a slot left unwritten, which this clause's
    // shape holds as no binding.
    let mut bindings: SmallVec<[(Symbol, Value); 2]> =
        bindings_written(kb, &bindings).into_iter().collect();
    let spec_qn = kb.qualified_name_of(entry.required_sort).to_string();
    for (name, val) in positional {
        // The spec's OWN parameter symbol, which is what a `SortView`'s named args
        // are keyed by and what a substitution into one matches on. A BARE
        // `intern` is not a substitute for it — an interned name is not the
        // registered qualified one, so such a key matches nothing in
        // `is_type_param_binding` and the binding would be silently inert. If the
        // spec's parameter cannot be named, leave the entry as written, which is
        // what every other undecodable case here does.
        let Some(key) = kb.try_resolve_symbol(&format!("{spec_qn}.{name}")) else {
            return entry.clone();
        };
        bindings.push((key, val));
    }
    let spec = sort_view_value(kb, entry.required_sort, bindings)
        .expect("`anthill.reflect.SortView` resolved above");
    RequiresEntry {
        required_sort: entry.required_sort,
        spec,
        supply: entry.supply,
        binder: entry.binder,
    }
}

/// The spec view `SortView(spec, …bindings)`: a requirement's `spec` as every reader decodes
/// it, the bindings keyed by the spec's own parameter symbols. The hash-consed view where
/// every binding is a term; a binding that holds a value puts the view on the value
/// carrier, read through `TermView` alike. `None` with no `anthill.reflect` in the KB.
pub(super) fn sort_view_value(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    bindings: impl IntoIterator<Item = (Symbol, Value)>,
) -> Option<Value> {
    let sort_view = kb.try_resolve_symbol("anthill.reflect.SortView")?;
    let base_ref = kb.alloc(Term::Ref(spec));
    Some(kb.fn_value(
        sort_view,
        vec![Value::term(base_ref)],
        bindings.into_iter().collect(),
    ))
}

/// WI-822 LEG 1 — `op_sym`'s OWN op-scoped `requires` entries **that are dictionary
/// slots**, memoized. The decode itself is [`op_requires_entries`]; this is the read
/// every per-call-site and per-frame-push consumer takes, where re-walking
/// `OperationInfo` (which clones params, return type, effects, …) to answer
/// `is_empty()` for the overwhelmingly common requires-free operation is the whole
/// cost.
///
/// VALUE PRECONDITIONS ARE NOT SLOTS, and the filter is not an optimization. One
/// `requires` keyword writes two different things (§5.4 / WI-539): a spec
/// requirement (`Zeroable[HT]`, whose head resolves to a Sort) and a goal over the
/// operation's own PARAMETERS (`neq(b, 0)`, `gt(a, b)`, `known(x)`). Only the first
/// is evidence a caller can supply; the second is proved against Γ at the call site
/// and has no dictionary at all. MEASURED without the filter: `PartialOrd.gt`'s
/// `requires gt(a, b)` was read as a spec application binding TWO positionals over
/// `gt`'s ZERO type parameters, and 20 tests died on the resulting slot. The same
/// filter, the same predicate, as [`callee_requirement_slots`]' — the other list of
/// "what can a caller name".
/// WI-20260921-EE0EP — the chain entries a PARAMETER's carrier leaves UNWRITTEN, so the
/// caller can hand over the ARGUMENT's own dictionary instead of the call being refused.
///
/// THE DEFECT THIS CLOSES. `operation has(s: MySet[T = String], x: String) = MySet.contains(s, x)`
/// over `enum MySet requires O: WeakOrd[T]` was a LOAD ERROR: the body's `contains` needs
/// `MySet`'s `O` dictionary, the signature declares no slot to carry one, and WI-1094
/// refused rather than construct a rival for a value that already chose
/// (`ErasedRequirementSlot`). §3.9 left two repairs — forward the value's own dictionary,
/// or refuse — and WI-1094 shipped the refusal because forwarding had no channel. This is
/// the channel, and it is the ORDINARY op-scoped one: a synthesized entry per unwritten
/// slot, in the op half, filled at the call from the argument's type.
///
/// WHY THE ARGUMENT'S TYPE IS ENOUGH, which is the measurement that makes this cheap
/// rather than a new representation. WI-1059's `rigidify_unwritten_sort_params` mints the
/// slot for the BODY as the projection `s.O` and leaves the call-side `OperationInfo`
/// slot FLEXIBLE — so at every call the argument's own type binds it, with no bracket
/// written. MEASURED (`probe_no_bracket_written_slot`): the same program with the slot
/// DECLARED runs and the two rival orderings disagree, at no call-site bracket at all.
/// So nothing has to be recovered from the VALUE, and nothing added to the dictionary's
/// shape; the caller already holds what the callee is missing.
///
/// [`SupplySource::FromParam`] keys the entry to the PARAMETER rather than to the spec,
/// and that is load-bearing in two directions: the fill reads that parameter's argument
/// type, and two parameters over one carrier at different providers stay apart.
///
/// WHAT IS DELIBERATELY NOT HERE. A slot written CONCRETE, or written as one of this
/// signature's own declared parameters (058 §7.1's form, which already forwards), is not
/// an unwritten slot and gets no entry. An EXISTENTIAL RETURN is not reached at all: it is
/// a return, not a parameter, so there is no argument whose type could name a provider —
/// that one stays refused (WI-1063), which is WI-EE0EP decision (c).
pub(super) fn param_derived_requires(kb: &mut KnowledgeBase, op_sym: Symbol) -> Vec<RequiresEntry> {
    let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, op_sym) else {
        return Vec::new();
    };
    let params: Vec<(Symbol, Value)> = rec.params.clone();
    let mut out: Vec<RequiresEntry> = Vec::new();
    for (pname, pty) in params {
        // ONLY a type APPLICATION carries bindings to read; a bare `Ref(S)` leaves every
        // slot unwritten and is handled by the same walk, through `Parameterized`'s empty
        // binding list only when the loader materialized one. A bare reference that never
        // materializes reaches `SortRef` and is skipped — its slots are unwritten too, but
        // nothing here can say at WHAT bindings the spec should be demanded, and guessing
        // is the construction this ticket exists to avoid.
        let (carrier, written) = match extract_type(kb, &pty) {
            TypeExtractor::Parameterized { base, bindings } => (base, bindings),
            _ => continue,
        };
        let slots = kb.named_requirement_slots(carrier).to_vec();
        if slots.is_empty() {
            continue;
        }
        // The carrier's own chain, whose INDEX is the slot's declaration position
        // (`dict_chain_index_of_named_slot` argues that identity; this reads the same one).
        let chain = provider_dict_entries(kb, carrier, None);
        for slot in slots {
            // WRITTEN? Two spellings count as written and neither may take an entry: a
            // concrete or author-written binding, and 058 §7.1's own-parameter form. What
            // is NOT written is an absent binding, or the WI-1059 PROJECTION the rigidify
            // pass fills in — `s.O` is the slot's NAME, not a supply, which is exactly the
            // asymmetry this ticket was filed on.
            let unwritten = match written.iter().find(|(k, _)| *k == slot.binder) {
                None => true,
                Some((_, v)) => is_self_projection_of(kb, v, pname, slot.binder),
            };
            if !unwritten {
                continue;
            }
            // THE VERIFIED INDEX, through the typer's one owner of it. A raw
            // `entries().get(slot.slot)` was the first cut and is exactly what
            // [`dict_chain_index`]'s own doc refuses: the declaration order and the
            // dictionary order coincide BY CONSTRUCTION, and where they drift, pinning the
            // wrong slot "resolves a real goal with a real provider and computes the wrong
            // answer". Here the damage would be a synthesized entry demanding some OTHER
            // spec, under which `param_slot_witness` then pins the argument's witness — a
            // wrong dictionary built out of a right reading. `None` skips (no channel, so
            // the call keeps WI-1094's refusal) rather than raising: this runs while the
            // CHAIN is being built, with no call site to report at, which is precisely the
            // caller `dict_chain_index` exists for.
            let Some(entry) =
                dict_chain_index(kb, carrier, &slot).and_then(|i| chain.entries().get(i).cloned())
            else {
                continue;
            };
            // The spec AT THE PARAMETER'S OWN BINDINGS ([`slot_spec_at_bindings`]).
            let Some(spec) = slot_spec_at_bindings(kb, carrier, &entry.spec, &written) else {
                continue;
            };
            out.push(RequiresEntry {
                required_sort: entry.required_sort,
                spec,
                supply: SupplySource::FromParam {
                    param: pname,
                    binder: slot.binder,
                    contested: None,
                },
                // The carrier's name for it, not one this operation gives: the entry is
                // told from its neighbours by the parameter it is read off.
                binder: None,
            });
        }
    }
    out
}

/// Proposal 073 §2 — the requirement each parameter typed at a spec over a parameter stands
/// for: `x: Additive` is `Additive[T = x.T]`, the spec at the parameter's own members, which
/// the parameter's value supplies ([`SupplySource::Instance`]). A call at `x.T` in the body
/// reads it as it reads a written `requires`: it is in the operation's chain, and among the
/// clauses that license a call (`TypingEnv::set_enclosing_op`). In the written clause's
/// shape, before normalization.
///
/// Proposal 074 stage 9 (WI-20261113-0FTHQ): and, after every parameter's entry at its
/// members, the entry at the types a parameter's type writes ([`param_written_entry`]),
/// supplied by the same parameter, so a call at `Leaf` reads `t: Tag[T = Leaf]` as a call at
/// `t.T` does. Appended after all of them, so the slots of the members' entries keep their
/// places; the frame fills both from the one argument (`eval::instance_param_slots`).
pub(super) fn param_instance_requires(kb: &mut KnowledgeBase, op_sym: Symbol) -> Vec<RequiresEntry> {
    let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, op_sym) else {
        return Vec::new();
    };
    let params: Vec<(Symbol, Value)> = rec.params.clone();
    let mut out: Vec<RequiresEntry> = params
        .iter()
        .filter_map(|(pname, pty)| param_member_entry(kb, *pname, pty))
        .collect();
    for (pname, pty) in &params {
        if let Some(entry) = param_written_entry(kb, op_sym, *pname, pty) {
            out.push(entry);
        }
    }
    out
}

/// Every entry [`param_instance_requires`] gives the one parameter `pname` typed `pty`: at its
/// members, then at the types its type writes where it writes them. Read one parameter at a
/// time by the count of what an operation is handed (`handed_dictionaries_at_call`), which
/// must see two parameters of one type as two, where the chain keeps one entry per spec.
pub(super) fn param_instance_entries(
    kb: &mut KnowledgeBase,
    op_sym: Symbol,
    pname: Symbol,
    pty: &Value,
) -> Vec<RequiresEntry> {
    param_member_entry(kb, pname, pty)
        .into_iter()
        .chain(param_written_entry(kb, op_sym, pname, pty))
        .collect()
}

/// The spec a parameter typed `pty` is typed at, canonical, with the bindings its type
/// writes, where it is a sort with a dictionary — one over a parameter, or one with a
/// dictionary and no parameter (proposal 074 stage 3, `c: Ticker`); `None` otherwise.
fn param_instance_spec(kb: &mut KnowledgeBase, pty: &Value) -> Option<(Symbol, Vec<(Symbol, Value)>)> {
    let (spec, written) = match extract_type(kb, pty) {
        TypeExtractor::SortRef(s) => (s, Vec::new()),
        TypeExtractor::Parameterized { base, bindings } => (base, bindings),
        _ => return None,
    };
    if spec_over_parameter(kb, spec).is_none() && !is_parameterless_dictionary_sort(kb, spec) {
        return None;
    }
    Some((kb.canonical_sort_sym(spec), written))
}

/// The entry at the parameter's own members, `Additive[T = x.T]` for `x: Additive` — exactly
/// the clause the author would write, so one written the same is this entry: the spec applied
/// to the receiver `Ref` of each of the parameter's members, keyed by its short name, whatever
/// the parameter's type writes there. A sort with no parameter is the bare sort, the
/// parameter's provider (`c: Ticker`). Normalized where the chain is built.
fn param_member_entry(kb: &mut KnowledgeBase, pname: Symbol, pty: &Value) -> Option<RequiresEntry> {
    let (spec, _) = param_instance_spec(kb, pty)?;
    let recv = kb.alloc(Term::Ref(pname));
    let mut bindings: Vec<(Symbol, TermId)> = Vec::new();
    for short in kb.type_params_of_sort(spec) {
        let member = kb.intern(&short);
        bindings.push((member, kb.make_expr_carried(recv, member)));
    }
    let base = kb.make_sort_ref(spec);
    let applied = Value::term(if bindings.is_empty() {
        base
    } else {
        kb.make_parameterized_type(base, &bindings)
    });
    Some(RequiresEntry {
        required_sort: spec,
        spec: applied,
        supply: SupplySource::Instance { param: pname },
        binder: None,
    })
}

/// Proposal 074 stage 9 (WI-20261113-0FTHQ) — the entry at the types a parameter's type
/// writes, where it writes one for every parameter of the spec: `t: Tag[T = Leaf]` is
/// `Tag[T = Leaf]`, as a lambda binder's entry is its written type
/// ([`lambda_instance_requires`]), and a call at `Leaf` reads it — the dictionary the
/// operation is handed (kernel-language §8.2, "Which dictionary a call uses"). At its members
/// alone a call at `Leaf` read none, and the provider chosen at load answered in its place:
/// MEASURED before the stage, `viaParam(t: Tag[T = Leaf]) = Tag.tag(leaf(k: 0))` handed
/// `Alt`'s dictionary answered `Leaf`'s 1.
///
/// A binding that names one of the operation's own type parameters (`t: Tag[T = X]` in
/// `f[X]`) is that parameter as a clause names it, `<op>.X`: in the signature it is the
/// parameter's flexible variable, which as the entry would match a call at any type.
/// MEASURED before the stage, `f[X](t: Tag[T = X], x: X) = Tag.tag(x)` was refused, "missing
/// `requires Tag[T = …]`", the dictionary it is handed read nowhere. `None` where a binding is
/// unwritten, the parameter's own member, or of any other shape (a type holding a variable
/// inside it): the members' entry stands alone.
fn param_written_entry(
    kb: &mut KnowledgeBase,
    op_sym: Symbol,
    pname: Symbol,
    pty: &Value,
) -> Option<RequiresEntry> {
    let (spec, written) = param_instance_spec(kb, pty)?;
    let shorts = kb.type_params_of_sort(spec);
    if shorts.is_empty() {
        return None;
    }
    let tparams: Vec<(Symbol, Var)> = crate::kb::op_info::lookup_operation_info(kb, op_sym)
        .map(|rec| rec.type_params.clone())
        .unwrap_or_default();
    let op_qn = kb.qualified_name_of(op_sym).to_string();
    // CARRIER-NEUTRAL: a fixed binding is kept as the value it is, a term or the occurrence a
    // type alias rides (`ANTHILL_TEST_NODE_CARRIER=1` puts every sort a parameter's type names
    // on one). MEASURED with the term carrier alone read here: under that control T13 answered
    // 1 again and two parameters at one type loaded, the entry silently missing.
    let mut at_types: Vec<(Symbol, Value)> = Vec::new();
    let mut names_a_type_parameter = false;
    for short in &shorts {
        let (key, v) = written
            .iter()
            .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == short.as_str())
            .cloned()?;
        if is_self_projection_of(kb, &v, pname, key) {
            return None;
        }
        let at = if type_is_fixed(kb, &v) {
            v
        } else if let TypeExtractor::FlexVar { id, .. } = extract_type(kb, &v) {
            let (name, _) = tparams
                .iter()
                .find(|(_, var)| matches!(var, Var::Global(g) if g.raw() == id))?;
            let sym = kb.try_resolve_symbol(&format!("{op_qn}.{}", kb.local_name_of(*name)))?;
            names_a_type_parameter = true;
            Value::term(kb.make_sort_ref(sym))
        } else {
            return None;
        };
        at_types.push((kb.intern(short), at));
    }
    // Every binding fixed: the type as written is the entry, on whatever carrier it rides.
    let spec_value = if !names_a_type_parameter {
        pty.clone()
    } else {
        Value::Entity {
            functor: spec,
            pos: Vec::new().into(),
            named: at_types.into(),
        }
    };
    Some(RequiresEntry {
        required_sort: spec,
        spec: spec_value,
        supply: SupplySource::Instance { param: pname },
        binder: None,
    })
}

/// Proposal 073 §2 — the requirement each binder of a lambda's parameter typed at a spec over
/// a parameter stands for, as [`param_instance_requires`] gives an operation's: the binder's
/// type in `env`, which the typer reads at the binder's own members (`x: Additive` is bound at
/// `Additive[T = x.T]`). A type that leaves a parameter of the spec unbound stands for no
/// instance, and a call at it is refused as before.
pub(super) fn lambda_instance_requires(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    param: &Rc<NodeOccurrence>,
) -> Vec<RequiresEntry> {
    let mut out: Vec<RequiresEntry> = Vec::new();
    for binder in lambda_binder_slots(param).into_iter().flatten() {
        let Some(ty) = env.lookup_var(binder) else {
            continue;
        };
        let (spec, bindings) = match extract_type(kb, &ty) {
            TypeExtractor::SortRef(s) => (s, Vec::new()),
            TypeExtractor::Parameterized { base, bindings } => (base, bindings),
            _ => continue,
        };
        if spec_over_parameter(kb, spec).is_none() && !is_parameterless_dictionary_sort(kb, spec) {
            continue;
        }
        let every_bound = kb.type_params_of_sort(spec).iter().all(|short| {
            bindings
                .iter()
                .any(|(k, _)| short_name_of(kb.local_name_of(*k)) == short.as_str())
        });
        if !every_bound {
            continue;
        }
        out.push(RequiresEntry {
            required_sort: kb.canonical_sort_sym(spec),
            spec: ty,
            supply: SupplySource::Instance { param: binder },
            binder: None,
        });
    }
    out
}

/// Why a read a contested slot answers names no dictionary ([`SupplySource::FromParam`]'s
/// `contested`): the slot `param`'s `binder` and the one that contests it, `other` — another
/// parameter's, or another slot of the same parameter's carrier at the same type.
pub(super) fn contested_account(
    kb: &KnowledgeBase,
    param: Symbol,
    binder: Symbol,
    other: (Symbol, Symbol),
) -> String {
    let (other_param, other_binder) = other;
    let both = if other_param == param {
        format!(
            "`{}`'s slots `{}` and `{}` answer it, two slots of one carrier at one type",
            kb.local_name_of(param),
            kb.local_name_of(binder),
            kb.local_name_of(other_binder),
        )
    } else {
        format!(
            "`{}`'s slot `{}` and `{}`'s answer it, two parameters of one carrier",
            kb.local_name_of(param),
            kb.local_name_of(binder),
            kb.local_name_of(other_param),
        )
    };
    format!(
        "{both}, and the read names neither — read it through a call on the parameter it means, \
         or name the slot (`requires {}: …`) and write that name in the parameter's type",
        kb.local_name_of(binder)
    )
}

/// The spec a named slot's chain entry states at a type of its carrier, `carrier[bindings]`:
/// `WeakOrd[T = MySet.T]` under `MySet[T = String]` is `WeakOrd[T = String]`. Same composition
/// [`build_child_subst_map`] does one level up, keyed off the CARRIER's qualified parameter
/// names.
///
/// EVERY WRITTEN ARGUMENT GOES IN, ON THE CARRIER IT RIDES — one that holds a value
/// (`MySet[T = Buf[N = 3]]`) as plainly as a term. A key that names no parameter of the
/// carrier drops the WHOLE slot (`None`), not just that binding: with it left out the spec
/// would be PARTIALLY substituted, still naming the carrier's own parameter (`WeakOrd[T =
/// MySet.T]` where the type means `WeakOrd[T = String]`), and a reader would pin a witness
/// under a spec the type never meant — a wrong dictionary built out of a right reading.
pub(super) fn slot_spec_at_bindings(
    kb: &mut KnowledgeBase,
    carrier: Symbol,
    spec: &Value,
    bindings: &[(Symbol, Value)],
) -> Option<Value> {
    let mut map: HashMap<Symbol, Value> = HashMap::new();
    let carrier_qn = kb.qualified_name_of(carrier).to_string();
    for (short_sym, value) in bindings {
        let short = kb.local_name_of(*short_sym).to_string();
        let q = kb.try_resolve_symbol(&format!("{carrier_qn}.{short}"))?;
        map.insert(q, value.clone());
    }
    Some(substitute_in_spec(kb, spec, &map))
}

pub(crate) fn op_requires_chain_rc(
    kb: &mut KnowledgeBase,
    op_sym: Symbol,
) -> Rc<Vec<RequiresEntry>> {
    if let Some(cached) = kb.op_requires_chain_cache.borrow().get(&op_sym) {
        return cached.clone();
    }
    // Nor an operation's: an effect row's anchor holds no slot ([`direct_requires_chain_rc`]).
    let raw: Vec<RequiresEntry> = op_requires_entries(kb, op_sym)
        .into_iter()
        .filter(|e| {
            !is_value_precondition_clause(kb, &e.spec) && !is_effects_runtime(kb, e.required_sort)
        })
        .collect();
    // NORMALIZED HERE, once per operation, so the re-spelling is not redone at every
    // frame push and every call-site build: [`normalize_op_requires_entry`] allocates
    // a `SortView` term per entry, and this read is on the per-dispatch path.
    let mut entries: Vec<RequiresEntry> = raw
        .iter()
        .map(|e| normalize_op_requires_entry(kb, e))
        .collect();
    // WI-20260921-EE0EP — the synthesized slots, AFTER the written ones and never among
    // them: the order IS the frame's slot order, so an entry the author wrote keeps the
    // index it had before this ticket and a synthesized one can only be appended.
    //
    // AND A CHAIN THAT ALREADY HOLDS AUTHOR-WRITTEN SLOTS IS SYNTHESIZED INTO, which it
    // was not when this ticket shipped. The early return here declined that case because
    // `whole_frame` was conditional and could not be admitted for a mixed chain;
    // WI-20260921-3G1YT made it unconditional and the reason lapsed. Driven by
    // `wi_ee0ep_param_dictionary_test::a_mixed_chain_takes_the_channel_too`.
    //
    // SCREENED AGAINST WHAT ALREADY COVERS, and this screen is the difference between a
    // fix and a silent wrong answer. The body reads a GOAL (`WeakOrd[T = String]`), not a
    // parameter: where a second entry covers the same goal, the forward takes the first
    // and the call runs on a dictionary that is not this parameter's. MEASURED both ways —
    // an author's own anonymous `requires WeakOrd[T = String]` beside `s: MySet[T = String]`
    // read `false` where `s`'s `ByLength` says `true`, and two parameters of one carrier
    // are the same collision between two synthesized slots. It is the coarse-gate defect
    // [`build_op_scoped_dicts`] records for the projection channel (`b.E` answered out of
    // `c`'s slot), reached from the other side.
    //
    // REFUSED RATHER THAN RANKED. Ranking would need the READ to say which parameter it
    // means, which is decision (d) — the `s.O` spelling — and is a separate ticket.
    // Dropping the entry leaves WI-1094's refusal exactly where it was
    // ([`param_supplied_slot`] then finds no slot, so the call is refused rather than
    // forwarded), and every such program was refused before this ticket too — so nothing
    // that loads today stops loading.
    //
    // COMPARED AFTER NORMALIZATION, which is not a detail: a declared clause and a
    // chain-derived one spell one spec differently (`normalize_op_requires_entry` is what
    // makes them comparable), and screening before it MEASURED as missing the collision
    // entirely — the anonymous-`requires` program loaded and answered wrong.
    // THE SCREEN READS THE WHOLE FRAME, SORT HALF INCLUDED, and leaving the sort half out
    // was MEASURED as re-opening the exact wrong answer WI-1094 closed: `Loose requires
    // WeakOrd[LT]` is declared on the SORT, so an op-only screen added a second covering
    // entry, the forward took the sort-level one — an anonymous dictionary that records
    // nothing about the argument — and the program LOADED and answered **3** where the
    // value's own `Descending` says **7**.

    let sort_half: Vec<RequiresEntry> = match impl_parent_of_op(kb, op_sym) {
        Some(parent) => {
            let provision = op_owner_provision(kb, op_sym);
            provider_dict_entries(kb, parent, provision)
                .entries()
                .to_vec()
        }
        None => Vec::new(),
    };
    for d in param_derived_requires(kb, op_sym) {
        let dn = normalize_op_requires_entry(kb, &d);
        // ASKED WITH THE PREDICATE THE FORWARD ITSELF USES, so the screen and the thing it
        // screens for cannot drift. `views_structurally_equal` was the first cut and
        // MEASURED WRONG: a declared clause and a chain-derived one for ONE spec are two
        // distinct hash-consed terms that RENDER IDENTICALLY
        // (`anthill.prelude.WeakOrd[T = anthill.prelude.String]` both, different `TermId`),
        // so the compare said "different", the entry was appended, and the program loaded
        // and answered out of the wrong slot. `requires_entry_covers_goal` is what
        // [`resolve`] asks when it picks a forward — if it says an existing entry covers
        // this goal, that entry is exactly what the body's read would take.
        //
        // A COLLISION WITH ANOTHER PARAMETER'S SLOT ONLY is recorded on the slot kept: the
        // user's decision of 2026-09-22 refuses two parameters of one carrier, and a call
        // that needs the dropped parameter's slot is refused for it (`AmbiguousWithFrame`),
        // but a bare read the kept slot answers was answered from the first parameter —
        // `WeakOrd.compare(a, b)` over `q`'s fields in `twoOp[A](p: CBox[T = A], q: CBox[T =
        // A])` compared by `p`'s order. Marked, the resolver refuses that read.
        let Some(goal) = goal_from_requires_entry(kb, &dn) else {
            // No decodable goal: nothing can be said about a collision, so the
            // conservative direction is to add no channel and keep today's refusal.
            continue;
        };
        let is_param_slot = |e: &RequiresEntry| matches!(e.supply, SupplySource::FromParam { .. });
        // Of the goal's spec alone: `requires_entry_covers_goal` compares bindings, and two
        // specs both have a `T` (its precondition, which every other caller checks). Unchecked,
        // `requires SortDomain[T = A]` covered `b`'s `WeakOrd[T = A]` slot in `cite[A](b: Box[T
        // = A])`, and the frame held no slot of `b`'s (077 S3.5d, MEASURED).
        let covers = |kb: &mut KnowledgeBase, e: &RequiresEntry| {
            e.required_sort == goal.spec_sort && requires_entry_covers_goal(kb, e, &goal, None)
        };
        let covered_otherwise = entries
            .iter()
            .filter(|e| !is_param_slot(e))
            .chain(sort_half.iter())
            .any(|e| covers(kb, e));
        if covered_otherwise {
            continue;
        }
        let contested = entries.iter().position(|e| is_param_slot(e) && covers(kb, e));
        match contested {
            Some(i) => {
                if let (
                    SupplySource::FromParam {
                        contested: slot @ None,
                        ..
                    },
                    SupplySource::FromParam { param, binder, .. },
                ) = (&mut entries[i].supply, dn.supply)
                {
                    *slot = Some((param, binder));
                }
            }
            None => entries.push(dn),
        }
    }
    // Proposal 073 §2 — a parameter typed at a spec over a parameter is an instance, and its
    // slot is appended last. One the author also wrote as this very requirement is the
    // written one, which the caller supplies.
    let instances: Vec<RequiresEntry> = param_instance_requires(kb, op_sym)
        .iter()
        .map(|d| normalize_op_requires_entry(kb, d))
        .collect();
    // Proposal 074 stage 6 (WI-20261113-FCMJA; kernel-language §8.2): A CLAUSE WRITTEN AT A
    // PARAMETER'S OWN MEMBER THAT THE PARAMETER'S DICTIONARY HOLDS IS SUPPLIED FROM IT, and is
    // no slot of its own: under `x: Num`, `Num` stating `requires TypeValue[T = T]`, the
    // clause `requires TypeValue[T = x.T]` is `x`'s `TypeValue` sub-dictionary. A call at it
    // reads `x`'s entry through its chain, a call site supplies nothing for it, and a function
    // value needs nothing its use would ground. MEASURED before the stage: `[ni(), nf()].map(
    // tOf)` was refused "cannot be supplied for `tOf` used as a function value"; and since
    // stage 9 a direct call of `tOf` was refused too, the clause and `x` counted as two
    // dictionaries. A clause at another type stays the caller's, beside the parameter, and so
    // does a NAMED clause (`requires tv: TypeValue[T = x.T]`): its name is a type parameter of
    // the operation a call binds (058 §3.4), and with its slot gone nothing bound it, each call
    // refused "expected a type for 'tv'" (MEASURED, review). A call through the name reads that
    // slot; an unnamed call is not answered by it (§5.4), so it reads `x`'s.
    entries.retain(|e| {
        !(matches!(e.supply, SupplySource::Required)
            && e.binder.is_none()
            && instances
                .iter()
                .any(|inst| clause_held_by_instance(kb, e, inst)))
    });
    for dn in instances {
        if !entries
            .iter()
            .any(|e| views_structurally_equal(kb, &e.spec, &dn.spec))
        {
            entries.push(dn);
        }
    }
    let rc: Rc<Vec<RequiresEntry>> = Rc::new(entries);
    kb.op_requires_chain_cache
        .borrow_mut()
        .insert(op_sym, rc.clone());
    rc
}

/// Proposal 074 stage 6 — is the written `clause` one the parameter `inst` stands for holds:
/// a binding of it projects off that parameter (`TypeValue[T = x.T]` beside `x: Num`), and the
/// parameter's entry holds it beneath, as a forward reads one ([`held_for`]).
fn clause_held_by_instance(kb: &mut KnowledgeBase, clause: &RequiresEntry, inst: &RequiresEntry) -> bool {
    let SupplySource::Instance { param } = inst.supply else {
        return false;
    };
    let Some((_, bindings)) = unwrap_spec_view_value(kb, &clause.spec) else {
        return false;
    };
    let off_param = bindings.iter().any(|(_, v)| match extract_type(kb, v) {
        TypeExtractor::ExprCarried { value, .. } => extract_sort_ref_sym(kb, &value) == Some(param),
        _ => false,
    });
    off_param && held_for(kb, clause, inst, None).is_some()
}

/// `__req_<spec short name, lowercased>` — a requirement slot's BASE name, before any
/// disambiguating suffix. See [`name_slots`].
fn req_slot_base(kb: &KnowledgeBase, required_sort: Symbol) -> String {
    let mut s = String::from("__req_");
    push_short_lc(kb, required_sort, &mut s);
    s
}

/// WI-20260923-32XFQ — name one run of requirement slots, the rule all three namers
/// (the sort level, a provision's conditions, an operation's own chain) spelled for
/// themselves. Each entry's base ([`req_slot_base`]) is counted into `counts` — which may
/// already hold the bases of the slots named BEFORE this run, and the run then yields to
/// them — and a base counted more than once is suffixed: `_<marker><hash-cons id>` for a
/// ground spec, `_<marker>d<idx_offset + position>` for a denoted one (WI-662: no
/// hash-cons id; the chain position is stable across the typer and eval passes, which
/// both come through these cached namers). Two requirements of the run that are one spec
/// term under two names ([`requirements_are_named_apart`]) share that id, and each adds
/// `_n<its name>` (WI-20261013-50ZMN): under one slot name the frame held one dictionary
/// for both — MEASURED, `biFold[plus = Sum, times = Product](2, 3, 4)` answered 24 and
/// the two swapped 9, both calls through `times`.
///
/// THE STRINGS ARE AN ABI: eval frames read slots BY THESE NAMES, so the three markers
/// (`""`, `"c"`, `"o"`) and the two formats reproduce exactly what each namer wrote.
/// Interned in slot order, as before.
fn name_slots(
    kb: &mut KnowledgeBase,
    entries: &[RequiresEntry],
    counts: &mut HashMap<String, usize>,
    marker: &str,
    idx_offset: usize,
) -> Vec<Symbol> {
    let bases: Vec<String> = entries
        .iter()
        .map(|e| req_slot_base(kb, e.required_sort))
        .collect();
    for b in &bases {
        *counts.entry(b.clone()).or_default() += 1;
    }
    let mut out: Vec<Symbol> = Vec::with_capacity(entries.len());
    for (k, (entry, base)) in entries.iter().zip(bases.iter()).enumerate() {
        let name = if counts[base.as_str()] > 1 {
            match &entry.spec {
                Value::Term { id, .. } => {
                    let mut name = format!("{base}_{marker}{}", id.raw());
                    // WI-20261013-50ZMN — two requirements told apart by their NAMES
                    // alone are one spec term, so the id is one too; each takes its
                    // name after it.
                    let twin = entries.iter().any(|other| {
                        requirements_are_named_apart(entry, other)
                            && matches!(&other.spec, Value::Term { id: o, .. } if o == id)
                    });
                    if let Some(binder) = entry.binder.filter(|_| twin) {
                        name.push_str("_n");
                        name.push_str(kb.local_name_of(binder));
                    }
                    name
                }
                _ => format!("{base}_{marker}d{}", idx_offset + k),
            }
        } else {
            base.clone()
        };
        out.push(kb.intern(&name));
    }
    out
}

/// WI-822 LEG 1 — the `__req_<spec>` names of the slots `op_sym`'s OWN chain
/// contributes, in chain order. The CONTINUATION of `synth_req_names_of(parent)`,
/// never a replacement for it.
///
/// Disambiguation is the whole subtlety. A base (`__req_desc`) that occurs twice
/// must be split, and the sort half's naming is FIXED — every sort-keyed producer
/// re-derives it from the sort alone and would not see an op's influence — so a
/// collision is always resolved on the OP side: the sort slot keeps `__req_desc` and
/// the op slot becomes `__req_desc_<spec hash-cons id>`. Op-vs-op collisions split
/// the same way, by the same content-derived key `synth_req_names_of` uses, so a
/// name stays a pure function of `(kb, op)`.
fn synth_op_req_names_of(kb: &mut KnowledgeBase, op_sym: Symbol) -> Rc<Vec<Symbol>> {
    if let Some(cached) = kb.synth_op_req_names_cache.borrow().get(&op_sym) {
        return cached.clone();
    }
    let op_entries = op_requires_chain_rc(kb, op_sym);
    // The sort half's bases, so an op slot that collides with one is the side that
    // moves. Empty for a namespace-level operation.
    let mut counts: HashMap<String, usize> = HashMap::new();
    // The same parent [`op_dict_entries`] composes with — see there.
    if impl_parent_of_op(kb, op_sym).is_some() {
        let sort_chain = op_owner_dict_entries(kb, op_sym);
        for entry in sort_chain.entries() {
            *counts
                .entry(req_slot_base(kb, entry.required_sort))
                .or_default() += 1;
        }
    }
    // MARKED `_o`, where the sort half's namer writes the bare id. Without the
    // marker an op slot could mint a name the sort half ALREADY minted: the sort
    // namer suffixes by hash-cons id whenever its own chain has two same-base
    // entries, and an op-scoped clause normalizes to a `SortView` that may hash-
    // cons to the very same `TermId` (`requires Desc[T = HT]` written on the sort
    // and on one of its members). Two slots under one name, and `find_requirement`
    // takes the first — silently the other instance's dictionary.
    //
    // THE `_o<id>` FORM IS NOT ITSELF COLLISION-FREE, and stays that way on
    // purpose (asked of it by the WI-1092 review, then re-derived): two OP
    // entries can mint this same name, but only by sharing a base AND a
    // hash-cons id — and a shared id IS structural identity, i.e. the same
    // requirement written twice. Identical entries substitute to one concrete
    // goal, hence one resolved tree and one dictionary, so first-wins hands the
    // second slot exactly what resolving it again would have produced. What
    // makes two slots want DIFFERENT dictionaries is a difference in the spec
    // term — another type-param binding, an operation binding — and every such
    // difference is a different `TermId`, which this suffix already separates.
    // Position would separate the names without separating anything real.
    //
    // WI-20261013-50ZMN — OR A DIFFERENCE IN THEIR NAMES, which the term does not
    // hold: `requires plus: Mon[T], times: Mon[T]` is one `TermId` and two
    // requirements, a provider each. Those two add their names to the id
    // ([`name_slots`]); an entry stated again under no name is still the case
    // above.
    //
    // A denoted spec (WI-662) has no hash-cons id, so it takes its op-chain position,
    // `_od` and not `_o`, so a position cannot collide with a `TermId` of the same
    // numeric value.
    let out = name_slots(kb, &op_entries, &mut counts, "o", 0);
    let rc = Rc::new(out);
    kb.synth_op_req_names_cache
        .borrow_mut()
        .insert(op_sym, rc.clone());
    rc
}

/// Synthesize the requirement-param name for each entry of
/// `parent_sort`'s **direct** `requires` chain (WI-239). Returns
/// `Rc<Vec<Symbol>>` in chain order — index `k` is direct-require slot
/// `k`. Memoized on `synth_req_names_cache`; invalidated alongside
/// `requires_chain` caches when new `SortRequiresInfo` facts are
/// asserted.
///
/// The name is `__req_<spec short name, lowercased>`; chain entries that
/// share that base (two-of-the-same-spec, or two specs with the same
/// short name) are disambiguated by the entry's hash-consed `spec`
/// TermId — content-derived, never positional, so the name stays a pure
/// function of `(kb, parent_sort)`. Both the IR emitter (`req_insertion`)
/// and eval's frame-push call this, so they compute identical names. The
/// Self slot (`__req_self`) is not part of the chain — frame-push and
/// the emitter handle it separately.
///
/// WI-239: walks the DIRECT requires (top-level `requires_tree` nodes),
/// not the flattened transitive chain. The flat chain duplicated shared
/// subtrees — `requires Eq, Ord` with `Ord requires Eq` flattened
/// to `[Eq, Ord, Eq]`, yielding a benign `__req_eq` name collision —
/// whereas the direct chain is exactly `[Eq, Ord]`. A transitive
/// require is not a frame slot under this model; it lives inside a direct
/// requirement's tree-shaped dict value, reached via `requirement_at_sort`.
///
/// Uses `direct_requires_chain` (always substitution-composed) so the
/// names are deterministic across the typer and eval passes.
/// WI-1033: PRIVATE, and reached through [`DictChain::names`]. Public it was one half
/// of a pair a caller could take from two different chains — which is exactly what
/// WI-869 did, four times.
///
/// WI-822 LEG 1: STILL KEYED BY THE SORT ALONE, and that is load-bearing rather than
/// a leftover. An operation's own `requires` adds slots AFTER these
/// ([`op_dict_entries`]), and its names come from [`synth_op_req_names_of`] — because
/// this list is re-derived from the sort by producers that never see an operation
/// (`dict_layout`'s halves, `expand_dispatching_dict`'s frame slice), so a member
/// writing `requires` must not be able to rename its sort's slots. MEASURED: naming
/// the composed list in one pass renames the sort half on a base collision, and the
/// reader then looks for `__req_zeroable_c` in a frame the producer filled with
/// `__req_zeroable` (`wi822_op_scoped_supply_test::
/// a_colliding_op_slot_name_does_not_move_the_sort_slot`).
fn synth_req_names_of(
    kb: &mut KnowledgeBase,
    parent_sort: Symbol,
    // Proposal 066 §7 — the chain's normalized layout key ([`DictChain::provision`]).
    provision: Option<Symbol>,
) -> Rc<Vec<Symbol>> {
    if let Some(cached) = kb
        .synth_req_names_cache
        .borrow()
        .get(&(parent_sort, provision))
    {
        return cached.clone();
    }
    // THE SORT-LEVEL HALF IS NAMED ALONE, exactly as it was before provisions had
    // layouts of their own, so it carries ONE set of names in every chain of the
    // carrier: a frame handed between two bodies of the carrier (the same-sort inherit,
    // a member calling a helper) is read by name, and a sort-level slot that renamed
    // itself per provision would vanish from the reader's view.
    let sort_level = direct_requires_chain_rc(kb, parent_sort);
    // A ground spec takes its hash-cons id, unchanged from the pre-WI-662 field; a
    // denoted one (WI-662) its chain position.
    let mut counts: HashMap<String, usize> = HashMap::new();
    let mut out = name_slots(kb, &sort_level, &mut counts, "", 0);
    // THE PROVISION'S CONDITIONS, named after it — so a collision is resolved on THEIR
    // side, as the op half resolves one ([`synth_op_req_names_of`]). Marked `_c` so a
    // condition can never mint a name the sort-level namer minted by its own suffix rule.
    let full = provider_dict_chain(kb, parent_sort, provision);
    let conditions = &full[sort_level.len()..];
    out.extend(name_slots(
        kb,
        conditions,
        &mut counts,
        "c",
        sort_level.len(),
    ));
    let rc = Rc::new(out);
    kb.synth_req_names_cache
        .borrow_mut()
        .insert((parent_sort, provision), rc.clone());
    rc
}

/// WI-857 — **THE** layout of a requirement dictionary's bundled sub-requirements.
/// One owner, because a producer and three consumers must agree on it, and before
/// this ticket they did not: the producer bundled the PROVIDER's `requires` chain
/// while `expand_dispatching_dict` named the frame from whatever chain the
/// dispatched target's parent declared and `requirement_at_sort` indexed the SPEC's
/// — so a carrier-keyed provision (`fact Ord[T = Int64]`, whose provider
/// `Int64` declares no `requires`) produced an arity-0 dictionary where two spec
/// slots were wanted, and every spec with a non-empty chain died at eval.
///
/// A dictionary for spec `S` supplied by provider `P` bundles, in this order:
///
/// 1. **the spec half** — `direct_requires_chain(S)` at the goal's bindings. This
///    is `S`'s own contract: what `requirement_at_sort(chain, slot = k)` indexes
///    (WI-239 — a transitively-required spec lives inside its direct requirement's
///    value, and `k` indexes the required spec's OWN chain), and what a body owned
///    by `S` itself reads when dispatch lands on the spec's op because `P`
///    contributes no member.
/// 2. **the provider half** — [`provider_dict_chain`]`(P)` at the matched impl
///    substitution: `P`'s conditional evidence, which `P`'s own member body reads.
///    WI-869 widened this from `direct_requires_chain(P)` to include `P`'s
///    conditional provisions' `:- goals`; the two coincide for a `P` that declares
///    none, and they are the same read [`synth_req_names`] names.
///
/// The spec half is the PREFIX so that reader — a projection path computed from
/// `requires_tree`, where a node's children are the required spec's chain — needs no
/// offset and no knowledge of the provider.
///
/// `P == S` contributes ONE list, not two. Two shapes reach that: a sort that
/// provides its own spec, and — the load-bearing one — a **parent-bundle**
/// dictionary (`build_dispatching_dict_from_chain`, WI-415), which is not a spec
/// instance at all but the frame bundle of a directly-called op's parent sort, so
/// its "spec" and its provider are the same sort and its single list is that sort's
/// chain, exactly as before this ticket. WI-869 reads that single list off the
/// **provider** rather than the spec, which is what `dict_sub_goals` actually
/// produces there (it skips the spec half entirely and emits only
/// `candidate_provider_sub_goals`); the two differ only when the same sort is reached
/// through two interned copies, and the provider is the one the sub-goals came from.
#[derive(Clone, Copy, Debug)]
pub struct DictLayout {
    pub(super) spec: Symbol,
    pub(super) provider: Symbol,
    /// Proposal 066 §7 — the provision the SELF case's one list is laid out for (see
    /// [`dict_layout`]); a dispatch's provider half is laid out for `spec` itself.
    pub(super) self_provision: Option<Symbol>,
    pub(super) spec_len: usize,
    pub(super) provider_len: usize,
}

/// The `EffectsRuntime` kind-anchor that every effect-row parameter (`effects E = ?`)
/// synthesizes as a `requires` entry. It marks the parameter as a row and is satisfied by
/// the effect-row machinery, never by a carrier `fact`.
///
/// It holds NO DICTIONARY SLOT: an effect row is typed and has nothing at run time, the
/// effect handlers being the interpreter's (`Interpreter::effect_handlers`; proposal 073
/// §6.3). The requires tree leaves it out where it is built ([`build_requires_tree`]), as
/// does an operation's chain ([`op_requires_chain_rc`]), so every layout reader — the
/// resolver's halves, the projections, the bridge, the frame names — sees one list. Until
/// then the slot was kept as a constant leaf so the positions agreed, filled on entry from
/// nothing (WI-857, WI-20260830-DQD5W). What reads the anchor reads the declared `requires`
/// (`direct_requires`): which parameters are rows ([`sort_param_is_effect_row`],
/// `effect_row_params_of_spec`), and the provision checks that exempt it.
pub(crate) fn effects_runtime_sym(kb: &KnowledgeBase) -> Option<Symbol> {
    kb.try_resolve_symbol("anthill.prelude.EffectsRuntime")
}

/// True iff `spec` is the [`effects_runtime_sym`] kind-anchor. Via
/// [`same_sort_canonical`], NOT raw `==`: this replaced a qualified-NAME comparison
/// in `build_dep_projection`, which bridged a differently-interned copy of the
/// anchor sort, and a raw symbol compare would silently stop recognizing one — the
/// anchor would lose its slot and the dictionary would again come out shorter than
/// the chain it is indexed by.
pub(crate) fn is_effects_runtime(kb: &KnowledgeBase, spec: Symbol) -> bool {
    effects_runtime_sym(kb).is_some_and(|er| same_sort_canonical(kb, spec, er))
}

/// WI-866 — raise unless a PRODUCED layout is the one [`dict_layout`] predicts for the
/// same `(spec, provider)`. THE one owner of that comparison, because two producers
/// must state the invariant identically: `dict_sub_goals` (the resolver's sub-goal
/// list) and `build_dispatching_dict_from_chain` (the WI-415 parent bundle, whose
/// slots the IR emitter turns into the runtime dictionary a frame is pushed with).
///
/// ALWAYS ON, unlike the pre-WI-866 `debug_assert_eq!` this replaced, and for the
/// reason that assert was the wrong instrument: its violation is a WRONG-SLOT READ,
/// not a crash, so switching it off in release switches off the only thing that would
/// ever notice. `dict_layout` reads two memoized chains and compares two symbols, so
/// what release pays is a pair of cache hits per dictionary built.
///
/// A PANIC, AND THAT IS A DECISION — recorded here because a reviewer will ask, and
/// because the answer could change. Loud is not in question; the mechanism is. The
/// alternative is an internal-error arm on [`ResolutionResult`], which would let a
/// hosting process report instead of die. It is NOT taken, on two grounds. (1) The
/// condition is programmer error, not input: both halves are built 1:1 with the very
/// chains the prediction counts — `provider_requires_subgoals` emits one goal per
/// `direct_requires_chain` entry and `candidate_provider_sub_goals` one per
/// `provider_dict_chain` entry, each KEEPING the slot on its unreadable-head branch
/// rather than dropping it — so no KB can part them and only an edit to one of those
/// functions can. (2) `ResolutionResult` is a SEMANTIC verdict (no provider, a tie, a
/// cycle) that 27 match arms in the typer and three test files translate into
/// user-facing prose; a mechanism failure none of them can act on would have to be
/// given an arm at every one. The same trade is settled the same way, for the same
/// kind of inconsistent-KB condition, at [`crate::kb::term_view`]'s reflect-key reads.
///
/// AND IT IS THE OPPOSITE ANSWER TO THE ONE ITS NEIGHBOUR GIVES — not an
/// inconsistency but the rule, which is WHOSE MISTAKE THIS CAN BE:
///
///  * `expand_dispatching_dict` checks the same property of a runtime dictionary VALUE
///    and returns `EvalError::Internal`, because a HOST can hand it a wrong-shaped one.
///    That is data, and data gets reported.
///  * This check's two sides are BOTH computed here, from the same memoized chains, on
///    inputs no caller supplies. Nothing outside the typer can part them. A panic says
///    that; an error variant would ask every caller to handle a case none of them can
///    cause or repair.
///
/// If a future edit gives either half an input a caller controls, the answer moves with
/// it — the rule decides, not this precedent.
pub(super) fn check_against_prediction(kb: &mut KnowledgeBase, produced: DictLayout, what: &str) {
    let predicted = dict_layout(
        kb,
        produced.spec,
        produced.provider,
        produced.self_provision,
    );
    if let Some(why) = produced.divergence_from(kb, &predicted) {
        panic!(
            "WI-866: {what} for `{}` supplied by `{}` — {why}",
            kb.qualified_name_of(produced.spec),
            kb.qualified_name_of(produced.provider),
        );
    }
}

/// Compute [`DictLayout`] for a dictionary of `spec` supplied by `provider`.
pub fn dict_layout(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    provider: Symbol,
    // Proposal 066 §7 — the provision the SELF case is laid out for: a WI-415 parent
    // bundle is the frame of the operation it is built for, so this is that operation's
    // owner provision ([`op_owner_provision`]). Read ONLY when `spec == provider`; a
    // dispatch's provider half is laid out for `spec`, the provision dispatched.
    self_provision: Option<Symbol>,
) -> DictLayout {
    // Proposal 073 §2 — a provider reaching `spec` only through a sort with abstract values
    // that provides it for its carriers (`Box provides Mid`, `Mid provides Top[C = Self]`)
    // answers it with its own instance of that sort (`carrier_own_instance_goal`): the
    // dictionary is laid out as that sort's at the provider.
    let spec = spec_reached_through_abstract_provision(kb, spec, provider).unwrap_or(spec);
    // WI-869: BOTH halves come from the chain the dictionary is actually laid out by.
    // The self case (a self-provision, or a parent bundle) is the provider's own
    // dictionary chain: `dict_sub_goals` skips the spec half entirely there and emits
    // only `candidate_provider_sub_goals`, so counting the spec's DECLARED chain would
    // be short by the provision conditions that half produces.
    if same_sort_canonical(kb, spec, provider) {
        let n = provider_dict_entries(kb, provider, self_provision).len();
        return DictLayout {
            spec,
            provider,
            self_provision,
            spec_len: n,
            provider_len: 0,
        };
    }
    let spec_len = direct_requires_chain_rc(kb, spec).len();
    let provider_len = provider_dispatch_chain(kb, provider, spec).len();
    DictLayout {
        spec,
        provider,
        self_provision: None,
        spec_len,
        provider_len,
    }
}

impl DictLayout {
    /// WI-866 — the layout a PRODUCER actually built, from the lengths of the two
    /// half-lists it emitted. [`dict_layout`] is the same shape PREDICTED from the
    /// two sorts alone, for the consumers that hold no goal (`expand_dispatching_dict`
    /// at the frame push, `own_sort_dictionary`); this is the one derived from the
    /// list itself, so the NUMBER has the same single source the ORDER does.
    ///
    /// FOLDS THE SELF CASE, exactly as [`dict_layout`] does, so a produced and a
    /// predicted layout are directly comparable. `dict_sub_goals` emits the whole list
    /// from `candidate_provider_sub_goals` there — it skips the spec half outright —
    /// and so hands in `(0, n)`, while `dict_layout` counts the same one list as
    /// `(n, 0)`. Two encodings of ONE list, both right for their own reader; folding
    /// picks the layout's, which is what [`Self::slots_for`] indexes by. The
    /// PRODUCER's split point does not fold and is not this — see
    /// [`DictSubGoals::provider_half_start`].
    pub(super) fn from_halves(
        kb: &KnowledgeBase,
        spec: Symbol,
        provider: Symbol,
        // See [`dict_layout`]'s parameter of the same name.
        self_provision: Option<Symbol>,
        spec_len: usize,
        provider_len: usize,
    ) -> DictLayout {
        if same_sort_canonical(kb, spec, provider) {
            return DictLayout {
                spec,
                provider,
                self_provision,
                spec_len: spec_len + provider_len,
                provider_len: 0,
            };
        }
        DictLayout {
            spec,
            provider,
            self_provision: None,
            spec_len,
            provider_len,
        }
    }

    /// WI-866 — how `self` (a PRODUCED layout) differs from `predicted`
    /// ([`dict_layout`]'s), or `None` when they agree. The bridge between the two
    /// faces of one layout, and the ONLY thing that ties them together — see
    /// [`check_against_prediction`], the one caller that raises on a `Some`.
    ///
    /// BOTH HALVES, not just [`Self::arity`]. The pre-WI-866 assert compared totals,
    /// which is blind to the divergence that actually reads the wrong slots: a
    /// produced `(2, 3)` against a predicted `(3, 2)` passes an arity check, passes
    /// `expand_dispatching_dict`'s own arity guard, passes its `slots.len() ==
    /// names.len()` guard — and hands the callee's frame a slice of the dictionary
    /// that belongs to the other half.
    ///
    /// LENGTHS ONLY, because the two symbols cannot differ: `check_against_prediction`
    /// derives `predicted` from `self`'s OWN `(spec, provider)`, so comparing them
    /// would be checking the compiler. An earlier draft compared them
    /// `same_sort_canonical`ly and documented a guard nothing could trip.
    pub(super) fn divergence_from(
        &self,
        kb: &KnowledgeBase,
        predicted: &DictLayout,
    ) -> Option<String> {
        if self.spec_len == predicted.spec_len && self.provider_len == predicted.provider_len {
            return None;
        }
        Some(format!(
            "produced {} but `dict_layout` predicts {}",
            self.describe(kb),
            predicted.describe(kb),
        ))
    }

    /// How many sub-requirements a well-formed dictionary of this shape bundles.
    pub fn arity(&self) -> usize {
        self.spec_len + self.provider_len
    }

    /// The dictionary slots whose names are `synth_req_names(owner)` — the frame
    /// slice for an operation owned by `owner`. `None` when `owner` is neither the
    /// spec nor the provider: [`resolve_op_target`] can land on a THIRD sort (a
    /// same-short-name default the carrier merely inherits, or a WI-431
    /// instance-fact binding whose target lives elsewhere), and this dictionary
    /// says nothing about such an owner's chain. Harmless when that owner declares
    /// no `requires`; the caller must be loud when it does.
    pub(crate) fn slots_for(&self, kb: &KnowledgeBase, owner: Symbol) -> Option<Range<usize>> {
        // Spec first: when spec == provider the two halves are one list and the
        // spec arm answers for both.
        if same_sort_canonical(kb, owner, self.spec) {
            Some(0..self.spec_len)
        } else if same_sort_canonical(kb, owner, self.provider) {
            Some(self.spec_len..self.arity())
        } else {
            None
        }
    }

    /// Where the dictionary holds the frame of `member`, a member of a third sort the
    /// provision binds ([`bound_member_slots`]), as slots of the whole dictionary. `None`
    /// where the provision binds no such member, and for a self-provider's one list.
    pub(crate) fn bound_member_slots(
        &self,
        kb: &mut KnowledgeBase,
        member: Symbol,
    ) -> Option<BoundMemberFrame> {
        if same_sort_canonical(kb, self.spec, self.provider) {
            return None;
        }
        Some(bound_member_slots(kb, self.provider, self.spec, member)?.offset(self.spec_len))
    }

    /// WI-20261217-R4G9V — the slot of the dictionary holding its provider's own instance, where
    /// the provider is a spec whose provision holds only where it does (`Cmp provides Rel[T = T,
    /// rel = Cmp.above]`, conditioned on `Cmp[T]`): `Rel`'s dictionary at `Pt` holds `Pt`'s `Cmp`
    /// there, and a member of `Cmp` dispatched through it runs with that one. `None` for every
    /// other provider, and for a self-provider's one list.
    pub(crate) fn provider_instance_slot(&self, kb: &mut KnowledgeBase) -> Option<usize> {
        if same_sort_canonical(kb, self.spec, self.provider) {
            return None;
        }
        provider_dispatch_layout(kb, self.provider, self.spec)
            .instance
            .map(|i| self.spec_len + i)
    }

    /// Render the two halves for the arity diagnostic — a bare "expected N" cannot
    /// say WHICH half is short, which is the whole difficulty this layout resolves.
    pub fn describe(&self, kb: &KnowledgeBase) -> String {
        // `dict_layout` forces `provider_len = 0` for a self-provider, so ONE list is
        // exactly the same-sort case — tested canonically, like `slots_for`, so two
        // interned copies of one sort do not render as two halves.
        if same_sort_canonical(kb, self.spec, self.provider) {
            return format!(
                "{} slot(s) — `{}`'s own requires chain",
                self.arity(),
                kb.qualified_name_of(self.spec),
            );
        }
        format!(
            "{} slot(s) — {} for spec `{}`'s requires chain then {} for provider `{}`'s",
            self.arity(),
            self.spec_len,
            kb.qualified_name_of(self.spec),
            self.provider_len,
            kb.qualified_name_of(self.provider),
        )
    }
}

/// Append `sym`'s short name (last dotted segment), lowercased with
/// non-alphanumeric characters mapped to `_`, to `out` — for building
/// identifier-safe synthesized names.
fn push_short_lc(kb: &KnowledgeBase, sym: Symbol, out: &mut String) {
    let name = kb.local_name_of(sym);
    let short = name.rsplit('.').next().unwrap_or(name);
    for ch in short.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push('_');
        }
    }
}

/// Every sort `sort_sym` reaches through `requires`, transitively — each ONCE, in
/// first-reached depth-first order. The reader for the questions that are about WHICH
/// specs a sort refines: [`sort_refines`], [`check_obligations`], requirement coverage
/// (`op_requirements`), the loader's `capture_is_excused`. None of them reads a binding; a
/// reader that needs the bindings wants [`requires_chain`], whose entries are substituted
/// into `sort_sym`'s own scope.
///
/// WI-20260923-N3W68 (#8) — THIS WAS `requires_chain_flat`, and it returned
/// [`RequiresEntry`]s computed TWO WAYS, chosen by whether [`requires_tree`] had already run
/// for `sort_sym`: the flattened tree (bindings substituted; a sort reached along two paths
/// walked, and listed, once per PATH) or an unsubstituted walk with a global visited set
/// (raw bindings; a shared sub-requirement's subtree walked once). One question, two
/// answers, decided by cache warmth. MEASURED with a probe comparing the two lengths
/// wherever the cache was warm: they differed 14072 times across the workspace suite, and
/// `check_obligations`, which reported one obligation per ENTRY, grew with the cache.
/// Every source consumer read `required_sort` alone, which is why nothing else noticed.
/// Returning the sorts, deduplicated, makes the two paths one answer by construction: both
/// are a depth-first pre-order over the same `direct_requires` lists, and they differ only
/// in how far a REVISIT is re-walked — which adds nothing a first visit had not.
///
/// `&KnowledgeBase` because the function is read-only (WI-326 / WI-339): the tree cache is
/// the fast path when warm, and without it the walk reads `direct_requires` itself and
/// leaves the cache alone.
pub fn transitive_required_sorts(kb: &KnowledgeBase, sort_sym: Symbol) -> Vec<Symbol> {
    let mut out: Vec<Symbol> = Vec::new();
    if let Some(cached) = kb.requires_tree_cache.borrow().get(&sort_sym) {
        collect_tree_sorts(cached, &mut out);
        return out;
    }
    let mut visited: Vec<Symbol> = Vec::new();
    collect_required_sorts(kb, sort_sym, &mut out, &mut visited);
    out
}

/// [`transitive_required_sorts`]' warm path: the cached tree's sorts, pre-order, deduplicated.
fn collect_tree_sorts(nodes: &[RequiresNode], out: &mut Vec<Symbol>) {
    for node in nodes {
        if !out.contains(&node.entry.required_sort) {
            out.push(node.entry.required_sort);
        }
        collect_tree_sorts(&node.sub_requires, out);
    }
}

/// [`transitive_required_sorts`]' cold path: the walk over `direct_requires`, each sort's
/// own requirements read once.
fn collect_required_sorts(
    kb: &KnowledgeBase,
    sort_sym: Symbol,
    out: &mut Vec<Symbol>,
    visited: &mut Vec<Symbol>,
) {
    if visited.contains(&sort_sym) {
        return;
    }
    visited.push(sort_sym);
    for entry in direct_requires(kb, sort_sym) {
        // As the tree leaves the anchor out ([`build_requires_tree`]), so the two paths agree.
        if is_effects_runtime(kb, entry.required_sort) {
            continue;
        }
        if !out.contains(&entry.required_sort) {
            out.push(entry.required_sort);
        }
        collect_required_sorts(kb, entry.required_sort, out, visited);
    }
}

/// WI-230 — build the substitution-composed `requires` tree for
/// `sort_sym`. Top-level memoized on `kb.requires_tree_cache`: first
/// call walks `SortRequiresInfo` and substitutes; subsequent calls
/// for the same sort return the same `Rc<Vec<RequiresNode>>` from cache.
pub fn requires_tree(kb: &mut KnowledgeBase, sort_sym: Symbol) -> Rc<Vec<RequiresNode>> {
    if let Some(cached) = kb.requires_tree_cache.borrow().get(&sort_sym) {
        return cached.clone();
    }
    let mut visited: Vec<Symbol> = Vec::new();
    let nodes = build_requires_tree(kb, sort_sym, &HashMap::new(), &mut visited);
    let rc = Rc::new(nodes);
    kb.requires_tree_cache
        .borrow_mut()
        .insert(sort_sym, rc.clone());
    rc
}

/// WI-230 internal: recursive tree builder. Threads a substitution map
/// (`subst`) from parent into the child level — at each step, the
/// child's raw spec gets its `Ref(<parent's-param-qualified>)` atoms
/// rewritten to whatever the parent bound them to. Returns the list
/// of top-level RequiresNodes (one per direct `requires` of `sort_sym`).
pub(super) fn build_requires_tree(
    kb: &mut KnowledgeBase,
    sort_sym: Symbol,
    subst: &HashMap<Symbol, Value>,
    visited: &mut Vec<Symbol>,
) -> Vec<RequiresNode> {
    if visited.contains(&sort_sym) {
        // Cycle break — return empty so siblings still get walked.
        return Vec::new();
    }
    visited.push(sort_sym);

    let raw_entries = direct_requires(kb, sort_sym);
    let mut nodes = Vec::with_capacity(raw_entries.len());
    for raw in raw_entries {
        // An effect row's `EffectsRuntime` anchor is no requirement a dictionary holds: the
        // row is typed and has nothing at run time, its handlers being the interpreter's
        // (proposal 073 §6.3). It marks the parameter as a row, which is read off the
        // declared `requires` ([`sort_param_is_effect_row`]).
        if is_effects_runtime(kb, raw.required_sort) {
            continue;
        }
        let substituted_spec = substitute_in_spec(kb, &raw.spec, subst);
        let entry = RequiresEntry {
            required_sort: raw.required_sort,
            spec: substituted_spec,
            supply: raw.supply,
            binder: raw.binder,
        };
        let child_subst = build_child_subst_map(kb, &entry);
        let sub_requires = build_requires_tree(kb, raw.required_sort, &child_subst, visited);
        nodes.push(RequiresNode {
            entry,
            sub_requires,
        });
    }

    visited.pop();
    nodes
}

/// WI-230 internal: walk `SortRequiresInfo` for one sort and return
/// its direct (non-transitive) requires entries. Same logic as the
/// pre-WI-230 `collect_requires` but without the recursive descent —
/// the tree builder owns recursion.
/// WI-662: the base sort symbol a `requires` SortView spec describes, read
/// carrier-agnostically via [`TermView`] so a denoted `Value::Node` spec decodes
/// identically to a ground `Value::Term`. Mirrors the arms `direct_requires`
/// previously matched on the hash-consed spec term: a `SortView(base, …)`
/// application (positional arg 0 is the base sort), or a bare nullary sort.
pub(crate) fn spec_base_functor(kb: &KnowledgeBase, spec: &impl TermView) -> Option<Symbol> {
    match spec.head(kb) {
        ViewHead::Functor { pos_arity, .. } if pos_arity > 0 => {
            match spec.pos_arg(kb, 0)?.head(kb) {
                ViewHead::Functor { functor, .. } => Some(functor),
                _ => None,
            }
        }
        ViewHead::Functor {
            functor,
            pos_arity: 0,
            named_arity: 0,
        } => Some(functor),
        _ => None,
    }
}

pub(crate) fn direct_requires(kb: &KnowledgeBase, sort_sym: Symbol) -> Vec<RequiresEntry> {
    let mut out = Vec::new();
    // NOT A `return` ON AN UNREGISTERED `SortRequiresInfo`, and the difference is
    // WI-1110's: the conversion half below reads `SortProvidesInfo` and has nothing to do
    // with this functor, so bailing on a KB that registered one reflect relation and not
    // the other would silently drop every self-supplied slot — conversions would be
    // offered as providers again and the cycle WI-1110 removes would come back with no
    // diagnostic. WI-1112: the `if let` that used to say this is now inside
    // `requires_rids_by_sort` (its `rids_or_scan` fallback resolves the functor and
    // answers empty when it is absent), so the property is unchanged and stated once.
    collect_sort_requires(kb, sort_sym, &mut out);

    // WI-1110 — AND THE SPEC'S OWN CONVERSIONS, which are chain entries too.
    //
    // ONE EDGE, ONE SLOT. A sort that writes BOTH `requires A[T]` and `provides A[T = T]`
    // names one relation twice, and two equal entries are a slot `synth_req_names` cannot
    // name apart (its disambiguator keys on the spec's hash-cons id, so it cannot tell
    // them apart either). The `requires` spelling placed first keeps the slot; the
    // conversion adds nothing to the LAYOUT and is already recorded in the provider
    // relation, which is where its other reader looks.
    //
    // MATCHED BY SPEC BASE AND CARRIER BINDING, not by `views_structurally_equal`: the
    // two clauses are loaded through different paths and their bindings carry DIFFERENT
    // SYMBOLS for the same parameter (`resolve_requires_bindings` re-keys a `requires`
    // spec by the required spec's own param symbols), so a structural comparison —
    // which compares keys by symbol — never fires. That is why the sibling
    // `is_identity_forwarding` compares LOCAL NAMES, and why this does too. Driven by
    // `a_sort_writing_both_clauses_gets_one_slot`.
    for entry in self_supplied_entries(kb, sort_sym) {
        let Some((_, conv_bindings)) = unwrap_spec_view_value(kb, &entry.spec) else {
            continue;
        };
        if out.iter().any(|e| {
            same_sort_canonical(kb, e.required_sort, entry.required_sort)
                && unwrap_spec_view_value(kb, &e.spec).is_some_and(|(_, req)| {
                    conv_bindings.iter().all(|(ck, _)| {
                        req.iter()
                            .any(|(rk, _)| kb.local_name_of(*rk) == kb.local_name_of(*ck))
                    })
                })
        }) {
            continue;
        }
        out.push(entry);
    }
    out
}

/// WI-20261013-0K8WD — the place a `requires` line about to be asserted for `sort` takes
/// among the requirements the sort has STATED so far ([`stated_sort_requires`]), as
/// `(position, of_base)`: its position among all of them, and among those on `base` —
/// the line's own sort.
///
/// A line that states again a requirement already there — the same sort at the same
/// bindings — asserts the fact that is there, so it takes that one's place. Whether the
/// two lines are then one requirement or two is decided by their names, where the chain
/// is read ([`collect_sort_requires`]); the place is which FACT a line states, and
/// `requires Plus: Mon[T]` followed by `requires Times: Mon[T]` state one.
///
/// THE SAME REQUIREMENT AS [`stated_sort_requires`] COUNTS IT: the same sort, and a spec
/// that reads the same through the view. Compared by identity — a term's id, an
/// occurrence's address — the line was the fact that is there only where both were
/// terms. A binding written through a type alias rides an occurrence, each line its own,
/// and the second of two such lines was placed one past the end while its fact was the
/// first one's: MEASURED under `ANTHILL_TEST_NODE_CARRIER=1`, `requires A: Mon[T =
/// Int64]` beside `requires B: Mon[T = Int64]` lost `B` ("a requirement slot whose
/// position … could not be established"), and beside a third line at other bindings `B`
/// named that line's requirement.
///
/// The caller reads the live relation: it drops `requires_index` first, which a later
/// load inherits from the load before it.
pub(crate) fn place_of_requirement(
    kb: &KnowledgeBase,
    sort: Symbol,
    base: Option<Symbol>,
    spec: &Value,
) -> (usize, usize) {
    let stated = stated_sort_requires(kb, sort);
    let position = stated
        .iter()
        .position(|e| {
            base == Some(e.required_sort)
                && crate::kb::term_view::views_structurally_equal(kb, &e.spec, spec)
        })
        .unwrap_or(stated.len());
    let of_base = stated[..position]
        .iter()
        .filter(|e| base.is_some_and(|b| same_sort_canonical(kb, e.required_sort, b)))
        .count();
    (position, of_base)
}

/// The `SortRequiresInfo` half of [`direct_requires`] — the requirements written on
/// `sort_sym`, in fact order.
///
/// WI-20261013-50ZMN — A REQUIREMENT, NOT A FACT. The facts hold a sort required at
/// some bindings once, however many lines state it ([`stated_sort_requires`]): the head
/// is a hash-consed term, and a second line asserts the first one's. What the lines add
/// is NAMES, recorded beside the facts (`KnowledgeBase::named_requirement_slots`), and
/// two lines that each give a name of their own are two requirements
/// ([`requirements_are_named_apart`]): `requires Plus: Mon[T]` beside `requires Times:
/// Mon[T]` is two entries here, in the order the names were written, each a dictionary
/// slot of its own. One name, or none, is one entry — a line with no name states the
/// requirement the line beside it names.
///
/// A name is found by the coordinate its line was recorded at (`of_base`,
/// [`place_of_requirement`]): which of the sort's facts on the required sort the line
/// states, the one thing `resolve_requires_bindings` leaves alone when it moves them.
pub(super) fn collect_sort_requires(
    kb: &KnowledgeBase,
    sort_sym: Symbol,
    out: &mut Vec<RequiresEntry>,
) {
    let stated = stated_sort_requires(kb, sort_sym);
    let named = sort_named_requirement_slots(kb, sort_sym);
    if named.is_empty() {
        out.extend(stated);
        return;
    }
    for (j, entry) in stated.iter().enumerate() {
        // The coordinate a named line was recorded at (`place_of_requirement`): which
        // of the sort's stated requirements on this sort the line states.
        let of_base = stated[..j]
            .iter()
            .filter(|e| same_sort_canonical(kb, e.required_sort, entry.required_sort))
            .count();
        let mut names = named.iter().filter(|slot| {
            slot.of_base == Some(of_base)
                && slot
                    .spec_base
                    .is_some_and(|base| same_sort_canonical(kb, base, entry.required_sort))
        });
        match names.next() {
            None => out.push(entry.clone()),
            Some(first) => {
                for slot in std::iter::once(first).chain(names) {
                    out.push(RequiresEntry {
                        binder: Some(slot.binder),
                        ..entry.clone()
                    });
                }
            }
        }
    }
}

/// The named requirement slots recorded for the SORT `sort_sym`, under the symbol the
/// loader recorded them at or its canonical one.
fn sort_named_requirement_slots(
    kb: &KnowledgeBase,
    sort_sym: Symbol,
) -> &[crate::kb::NamedRequirementSlot] {
    match kb.named_requirement_slots(sort_sym) {
        [] => kb.named_requirement_slots(kb.canonical_sort_sym(sort_sym)),
        named => named,
    }
}

/// The `requires` clauses written on `sort_sym` as its FACTS hold them, in fact order:
/// one entry for each sort required at distinct bindings, whatever names its lines
/// gave it. [`collect_sort_requires`] makes the sort's requirements of these.
///
/// WI-1112 — THE SORT INDEX, not `rules_by_functor`, for the reason its sibling
/// `self_supplied_entries` already gives about the provider index: this runs once per
/// node of the requires TREE (the per-sort `requires_chain_cache` memo sits ABOVE the
/// recursion, so it does not cover this), which made the raw scan O(chain-nodes ×
/// |SortRequiresInfo|). MEASURED with the two arms ALTERNATING in one process (min of 5
/// pairs, warmup dropped, stdlib + host bindings, 3148 calls per load): debug 69.4 ms →
/// 1.55 ms, taking the whole load 657.8 ms → 586.2 ms; release 7.4 ms → 0.17 ms, load
/// 85.9 ms → 67.1 ms. `self_supplied_entries` beside it, untouched by the change, moved
/// 10.8 → 10.2 ms and 0.8 → 0.8 ms — the control that says the rest is not machine drift.
/// `rids_or_scan` still falls back to the scan when
/// `requires_index` is `None`, which is the state across every load-time window in which
/// the relation (or the provision relation the other half reads) can still change.
pub(super) fn stated_sort_requires(kb: &KnowledgeBase, sort_sym: Symbol) -> Vec<RequiresEntry> {
    let mut out: Vec<RequiresEntry> = Vec::new();
    for rid in requires_rids_by_sort(kb, sort_sym) {
        if !kb.is_fact(rid) {
            continue;
        }
        // WI-662: read the head carrier-agnostically. A value-fact SortRequiresInfo
        // (denoted-bearing spec, e.g. `requires Foo[E = Modify[c]]`) now flows
        // through — the spec rides as a `Value::Node` on `RequiresEntry.spec`
        // rather than being skipped for want of a `TermId` (the pre-WI-662 gap
        // that silently excluded effect-bearing sort-level requires).
        let head = kb.rule_head_value(rid);

        // Check that this SortRequiresInfo is for our sort. `sort_ref` is always a
        // ground SortView of the enclosing (resolved) sort. WI-672: compare by
        // `canonical_sort_sym`, not `same_symbol` — canonical identity keeps a fact for
        // anthill.cli.Main distinct from one about anthill.todo.Main without any
        // last-segment matching (spec §8.6).
        let Some(sort_ref_tid) = crate::kb::op_info::head_field_term(kb, head, "sort_ref") else {
            continue;
        };
        // WI-20260923-N3W68 (#11) — decoded by `sort_ref_functor`, as every provides-side
        // reader decodes the same field, and NOT by a `Term::Fn` shape test. The field is
        // `make_name_term_from_sym(owner)`, which applies the WI-511 / CZJ2N canon: `Fn` for
        // a `SymbolKind::Sort` owner, `Ref` for any other — so the shape test was an unnamed
        // "is the owner a sort" read (the convention in `rustland/CLAUDE.md`). And the owner
        // need not be one: a `requires` in a NAMESPACE body is legal (kernel-language.md,
        // "Requires declaration") and emits its fact scoped to the namespace, whose `Ref`
        // this scan and `build_requires_index` both skipped — a declared requirement no
        // reader could see, with no diagnostic. MEASURED: `namespace N … requires
        // Spec[T = Int64] … end` loaded clean and `direct_requires(N)` answered nothing.
        // No corpus writes one (a probe on the skip fired zero times across the workspace
        // suite).
        let Some(sr_functor) = crate::kb::load::sort_ref_functor(kb, sort_ref_tid) else {
            continue;
        };
        if !same_sort_canonical(kb, sr_functor, sort_sym) {
            continue;
        }

        // Extract the spec (SortView) carrier-faithfully and the base sort it
        // describes. `head_field_value` yields a `Value::Term` for a ground spec
        // and a `Value::Node` for a denoted-bearing one, preserving occurrence.
        let Some(spec_value) = crate::kb::op_info::head_field_value(kb, head, "spec") else {
            continue;
        };
        let Some(base_functor) = spec_base_functor(kb, &spec_value) else {
            continue;
        };

        // ONE REQUIREMENT, ONE SLOT, however each clause spelled it. Two clauses of one
        // spec at the same bindings are one fact where both are terms — the store holds a
        // term once — but a clause with a binding written through a type alias rides
        // another carrier, and is a second fact of the requirement its written-out twin
        // states. Compared through the view, so the first clause written keeps the slot
        // whichever spelling it has. MEASURED: `requires Show[T = Money]` beside `requires
        // Show[T = Int64]` gave the sort two slots, where either spelling twice gives one.
        if out.iter().any(|e| {
            e.required_sort == base_functor
                && crate::kb::term_view::views_structurally_equal(kb, &e.spec, &spec_value)
        }) {
            continue;
        }

        out.push(RequiresEntry {
            required_sort: base_functor,
            spec: spec_value,
            supply: SupplySource::Required,
            binder: None,
        });
    }
    out
}

/// WI-1110 — is this `provides` row a CONVERSION (a spec's, [`SupplySource::SelfSupplied`])
/// rather than a claim of membership (a carrier's, which belongs in the provider table)?
///
/// THE QUESTION IS WHERE THE TARGET'S CARRIER CAME FROM. A spec that constrains an
/// external thing has a CARRIER PARAMETER — `WeakOrd`'s `T`, `PartialEq`'s `T`,
/// `Iterable`'s `C` — and [`spec_carrier_param_or_sole`] is the typer's one owner of
/// which parameter that is. A row binding that parameter to one of the SUBJECT'S OWN
/// type parameters says "whatever satisfies me at this parameter satisfies the target at
/// it": a conversion between two constraints on one thing, and exactly what `B <: A`
/// means operationally. A row binding it to a concrete sort — `Int64 provides
/// Ord[T = Int64]`, `Set provides Eq[T = Set]`, `Pair provides Ord[Pair] :- …`,
/// `Stream provides Iterable[C = Stream, …]` — says "THIS thing is a target", which is a
/// fact about the world.
///
/// A SELF-REPRESENTING spec has no carrier parameter and so is never a conversion
/// target. That is not an exemption bolted on, it is the same sentence: `Stream`,
/// `FiniteStream` and `LogicalStream` ARE their own carriers (WI-614's
/// [`spec_is_self_representing`], read here through the ladder), so `LogicalStream
/// provides Stream[T = T, E = E]` binds Stream's ELEMENT and EFFECT rows and says
/// nothing about a carrier — it is the membership claim "a LogicalStream is a Stream",
/// and value-directed dispatch reaches `Stream.splitFirst` on a `Relation` THROUGH it.
/// MEASURED: reading those rows as conversions (the first cut, which keyed on
/// [`is_identity_forwarding`] — bindings alone) put a slot in `Relation`'s,
/// `FiniteStream`'s and `LogicalStream`'s dictionaries and broke six tests across
/// wi210/wi224/wi411/wi474, element threading included.
///
/// AND THE ROW'S SHAPE IS NOT ENOUGH — a PARAMETRIC WITNESS has it too. `sort AnyM {
/// sort E = ?  provides Monoid[T = E]  operation combine(a: E, b: E) = 99 }` (wi841)
/// binds Monoid's carrier to its own type parameter exactly as `Ord` binds WeakOrd's,
/// and it is not a conversion: `AnyM` IS a Monoid dictionary, it carries `combine`.
/// MEASURED — with the shape test alone, `AnyM`'s own `Monoid[T = E]` slot resolved by
/// search straight back to `AnyM` and all three wi841 selection tests failed with
/// `construction is cyclic: Monoid[T = Int64] -> Monoid[T = Int64]`.
///
/// So there are two questions and the predicate asks both. What is the row ABOUT — an
/// abstract parameter (conversion) or the subject itself (membership)? And can the
/// subject ANSWER it — does it supply the target's operations? A subject that supplies
/// none of them is not a dictionary for the target and the row cannot be a witness;
/// there is nothing left for it to mean but "hold one of me and you can obtain one of
/// those". `Ord` declares no operation at all, which is why its whole content is a
/// relation between two constraints.
///
/// RELATION TO THE DERIVATION'S PREDICATE, which is NOT the same one and must not be
/// made so. [`forwarded_rows_to_derive`] keys on [`forwarding_param_map`], a strictly
/// WIDER set (every conversion is a parameter forwarding; the Stream family and `AnyM`
/// are parameter forwardings and not conversions). The direction that has to hold is
/// `conversion ⟹ derived-through`: a row this excludes from the provider search
/// ([`collect_provides_candidates`]) must have its carriers' direct rows materialized,
/// or the exclusion would delete an answer instead of relocating it. The converse is
/// deliberately false — a Stream-family row keeps BOTH its derived rows and its search
/// role.
pub(super) fn provision_is_conversion<V: TermView>(
    kb: &KnowledgeBase,
    subject: Symbol,
    target: Symbol,
    bindings: &[(Symbol, V)],
) -> bool {
    if same_sort_canonical(kb, subject, target) {
        return false;
    }
    // A PARAMETER FORWARDING FIRST, WHICH IS THE DERIVATION'S OWN PREDICATE, and this
    // conjunct is what makes the ticket's invariant true BY CONSTRUCTION rather than by
    // assertion: `conversion ⟹ derived-through`. A row this predicate accepts is excluded
    // from the provider search, so its carriers' own rows must be materialized by
    // [`forwarded_rows_to_derive`] — and that reads [`forwarding_param_map`]. A first
    // cut asked only about the CARRIER binding and was therefore NOT a subset of it: a
    // MIXED row (`provides Sp[T = A, U = Concrete]`) passed here and derived nothing, so
    // the answer would have been DELETED rather than relocated. WI-1109 also excluded a
    // RENAMED forward (`sort Ord2 { sort E = ?  provides WeakOrd[T = E] }`) for the same
    // reason; WI-1111 taught the derivation to translate instead, so a rename is now
    // derived-through and belongs on this side of the line — measured, the exclusion was
    // costing the rename an eval-time `OperationBodyMissing` rather than an answer.
    //
    // It also closes the OP-BINDING channel, which the operation test below cannot see.
    // A provision may supply the target's operations by BINDING them
    // (`provides Monoid[T = E, combine = myCombine]`, WI-431) instead of by declaring a
    // same-named member; `supplies_any_operation_of` reads only the declaration channel
    // and would call such a witness a conversion. A parameter forwarding has no binding
    // whose value is not a type parameter, so no op binding can hide inside one.
    //
    // And it is the CHEAP test, which matters: this runs for every provision row of every
    // sort whose chain is built, and both questions below are walks —
    // `spec_carrier_param_or_sole` falls through to `spec_is_self_representing`, which is
    // not memoized, and `supplies_any_operation_of` walks two operation surfaces.
    if !is_param_forwarding(kb, subject, target, bindings) {
        return false;
    }
    // AND THE TARGET MUST BE A CONSTRAINT ON SOMETHING, NOT A THING IN ITS OWN RIGHT. A
    // SELF-REPRESENTING spec is the latter: `Stream`, `FiniteStream` and `LogicalStream`
    // ARE their own carriers, so `LogicalStream provides Stream[T = T, E = E]` binds
    // Stream's ELEMENT and EFFECT rows and is the membership claim "a LogicalStream is a
    // Stream" — which value-directed dispatch reaches on a `Relation` (WI-714 / WI-495 /
    // WI-496). MEASURED: reading those three rows as conversions put a slot in their
    // dictionaries and broke six tests across wi210/wi224/wi411/wi474, element threading
    // included.
    //
    // WI-1111 SPLITS THE `None`, and does it INSIDE the `else` rather than ahead of the
    // question, which matters for two separate reasons.
    //
    // THE MEANING. `spec_carrier_param_or_sole` answers `None` for TWO different reasons
    // and only one of them belongs here — the "one name, two questions" shape. One is
    // SELF-REPRESENTING (above). The other is "no operation names a carrier AND there is
    // not exactly one parameter to be it", which is an OPLESS MULTI-PARAMETER spec:
    // `sort Mid { sort T = ?  sort E = ?  provides Low[T = T, E = E] }`. Conflated,
    // `Top provides Mid[T = T, E = E]` was no conversion, so `Top` stayed in the search
    // and — MEASURED — answered `Low[T = Car, E = Int64]` and the mirrored
    // `Low[T = Bool, E = Car]` with `["Top"]` ALONE, a spec declaring no operation offered
    // as the sole answer to a goal nothing provides. Split, `Mid` is what it looks like: a
    // constraint with two parameters and no members of its own. MEASURED over stdlib +
    // host bindings: ZERO rows change class, so the corpus cannot witness it and
    // `an_opless_multi_parameter_floor_is_still_a_conversion` is the only driver.
    //
    // AND THE ORDER IS THE POINT, not a formatting choice. Asking
    // `spec_is_self_representing` FIRST — as a first cut did — reaches a NON-MEMOIZED
    // walk of the target's whole operation surface on every provision row of every chain
    // build, where `spec_carrier_param_or_sole`'s rung 1 is MEMOIZED and answers `Some`
    // for the overwhelming majority. MEASURED on 525 identical tests: the eager form cost
    // ~1 %, and this shape gives it back. It also keeps the change a strict WIDENING —
    // every row that was a conversion before still is, and only the `None` arm gains
    // members — where the eager form silently NARROWED the class for a target that is
    // both self-representing and names a rung-1 parameter (`Set.insert(s: Set, x: T)`),
    // a population the CONJUNCT2-NEW inventory did not count because it only counted the
    // widening direction.
    let Some(carrier_param) = spec_carrier_param_or_sole(kb, target) else {
        return !spec_is_self_representing(kb, kb.canonical_sort_sym(target))
            && !supplies_any_operation_of(kb, subject, target);
    };
    // WHEN THE TARGET DOES NAME A CARRIER PARAMETER, THE ROW MUST BIND IT: a row
    // forwarding only the ELEMENT parameters says nothing about the carrier and converts
    // nothing.
    let carrier_name = kb.local_name_of(carrier_param);
    let about_a_parameter = bindings
        .iter()
        .any(|(name, _)| kb.local_name_of(*name) == carrier_name);
    about_a_parameter && !supplies_any_operation_of(kb, subject, target)
}

/// WI-1110 — is THIS ROW of `subject provides target[…]` a CONVERSION? Asked of the
/// CHAIN, where [`self_supplied_entries`] has already decided it and written the answer
/// on the entry, AND of the row's own bindings.
///
/// ONE OWNER OF THE PREDICATE, and the two readers below are why that matters: they must
/// agree with the chain or the ticket's own invariant breaks — a row excluded from the
/// provider search ([`collect_provides_candidates`]) and a provision excused from the
/// load check ([`check_provider_requires`]) must be exactly a row that put a slot in the
/// subject's chain, or an obligation is dropped with nothing carrying it. Re-deriving the
/// predicate at each site would let them disagree; reading [`SupplySource`] cannot.
///
/// The chain is memoized, so this is a hash lookup and a walk of a two-or-three element
/// vector — cheaper than the operation-surface comparison the predicate itself does, and
/// the candidate loop runs it per provision row.
///
/// PER ROW, NOT PER (subject, target) PAIR, and the difference is a soundness one: one
/// sort may write a conversion AND a concrete membership claim for the SAME spec —
/// `sort S { sort T = ?  provides A[T = T]  provides A[T = Concrete] }`. The pair reading
/// dropped BOTH from dispatch and excused BOTH from the load check, deleting a real
/// answer. So [`chain_has_conversion`] says "this sort has a conversion to `target`" and
/// [`row_forwards_a_param`] says "and this row is it": a conversion entry is a PARAMETER
/// forwarding by construction ([`provision_is_conversion`]), so a row binding anything
/// else is a different row. Driven by
/// `a_conversion_does_not_hide_a_sibling_concrete_row`, which fails `got []` with the
/// pair reading restored.
///
/// TWO ENTRY POINTS BECAUSE THE TWO READERS HOLD THE BINDINGS DIFFERENTLY — a decoded row
/// keys by `Symbol`, a `Provision`'s σ by short-name `String` — and the row test must run
/// on `&KnowledgeBase` BEFORE the chain lookup takes it mutably. Sharing the two halves
/// rather than the signature is what keeps the answer one answer. Since WI-1111 widened
/// the shape half from an identity to a MAP, neither entry point reads the key any more;
/// the two signatures survive because the CALLERS still differ.
///
/// WI-1111 — AND A DERIVED ROW IS ASKED THROUGH ITS ORIGIN, at the one caller that has
/// the `RuleId` to ask with. See [`collect_provides_candidates`]'s second skip: the chain
/// deliberately holds no entry for a derived row ([`self_supplied_entries`]), so this
/// function answers `false` for one, and a two-floor conversion tower materializes
/// exactly such a row with a spec as its carrier.
///
/// WI-1111 REVIEWED WHETHER THIS SKIP SHOULD EXIST AT ALL, and the answer is YES — the
/// question being whether a self-supplied slot filled by PROJECTION rather than by search
/// would dissolve it along with the cycle it was introduced to break. It would not: a
/// conversion is a row in the provider relation however the slot is filled, so at an
/// abstract element it is still the only candidate offered and the vacuous dispatch still
/// resolves. The full argument, with its four measurements, is at [`SupplySource`]. What
/// WI-1111 did instead was COMPLETE the skip over the shapes the search can actually
/// reach — a renaming forwarding, a permuting one, a derived spec-to-spec row and an
/// opless multi-parameter floor — each of which loaded clean and trapped at eval with
/// `OperationBodyMissing`. `wi1111_provision_chain_search_test` drives all four.
pub(super) fn is_conversion_edge_at<V: TermView>(
    kb: &KnowledgeBase,
    subject: Symbol,
    target: Symbol,
    bindings: &[(Symbol, V)],
) -> bool {
    if !bindings.is_empty() && bindings.iter().all(|(_, v)| row_forwards_a_param(kb, v)) {
        chain_has_conversion(kb, subject, target)
    } else {
        false
    }
}

/// [`is_conversion_edge_at`] over a `Provision`'s σ, which keys by the spec's type-param
/// SHORT NAME (see `Provision::sigma`).
pub(super) fn is_conversion_edge_named(
    kb: &mut KnowledgeBase,
    subject: Symbol,
    target: Symbol,
    bindings: &[(String, Value)],
) -> bool {
    if !bindings.is_empty() && bindings.iter().all(|(_, v)| row_forwards_a_param(kb, v)) {
        chain_has_conversion(kb, subject, target)
    } else {
        false
    }
}

/// One binding of a row, tested for the shape a conversion has: the value is a type
/// parameter. The per-binding half of [`forwarding_param_map`], which the whole-row form
/// there applies the same way.
fn row_forwards_a_param<V: TermView>(kb: &KnowledgeBase, value: &V) -> bool {
    type_param_local_name(kb, value).is_some()
}

/// Does `subject` declare a CONVERSION to `target` — i.e. did [`self_supplied_entries`]
/// classify one of its `provides` clauses one?
///
/// ASKED OF [`self_supplied_entries`] DIRECTLY, NOT OF THE CHAIN (WI-1111 review), and
/// the difference is a hole the chain reading had. `direct_requires`' "one edge, one
/// slot" dedup drops the conversion entry when the sort ALSO writes `requires A[T]` —
/// the shape its own comment sanctions and `a_sort_writing_both_clauses_gets_one_slot`
/// pins — keeping the `requires` one, whose supply is `Required`. Reading the chain then
/// found no `SelfSupplied` entry, so [`is_conversion_edge_at`] answered `false` and the
/// spec went back into the provider search: WI-1110's headline defect, reachable through
/// the one shape it explicitly allows. MEASURED — `Low[T = Car]` offered
/// `["High", "Car"]` with the `requires` written and `["Car"]` without it. Driven by
/// `a_sort_writing_both_clauses_is_still_not_a_candidate`.
///
/// STILL ONE OWNER, which is what WI-1110's `SupplySource` doc asks for: the deciding
/// predicate is [`provision_is_conversion`] either way, and this now reads the function
/// that applies it rather than a LAYOUT derived from it. The layout may legitimately
/// collapse two spellings of one edge; the question "is this row a conversion" may not.
pub(super) fn chain_has_conversion(kb: &KnowledgeBase, subject: Symbol, target: Symbol) -> bool {
    let target_canon = kb.canonical_sort_sym(target);
    self_supplied_entries(kb, subject)
        .iter()
        .any(|e| kb.canonical_sort_sym(e.required_sort) == target_canon)
}

/// WI-1110 — does `subject` DECLARE an operation of `target`'s surface, i.e. is it (at
/// least partly) a dictionary for it? By operation SHORT NAME, which is the same
/// identity `find_operation_in_scope` and `build_sort_ops_table` use to decide that a
/// carrier's member backs a spec op.
fn supplies_any_operation_of(kb: &KnowledgeBase, subject: Symbol, target: Symbol) -> bool {
    // BORROWED, NOT OWNED (WI-1111), AND TIGHTENED HERE BECAUSE HERE IS WHERE THE PER-ROW
    // USE BEGAN. `local_name_of` hands back a `&str` into the symbol table and `kb` is
    // borrowed immutably for the whole call, so the short names need no `String`. WI-1110
    // put this function on a per-provision-row path — `direct_requires` reads the
    // provision relation for every chain build, and every row reaching
    // [`provision_is_conversion`]'s last conjunct lands here — where before it was asked
    // once per question.
    //
    // NOT TODAY'S BOTTLENECK, and the number is here so nobody re-derives it: MEASURED
    // over a stdlib load, 62 calls totalling 0.4 ms, against `direct_requires`' own
    // 97 ms. A first cut of this comment claimed this was where WI-1109/WI-1110's 11 %
    // and 18 % phase costs landed; instrumenting the load REFUTED that. The cost was in
    // the sibling half — `collect_sort_requires` scanned the whole `SortRequiresInfo`
    // relation per call, ~3000 times per load, because `SortRequiresInfo` was the one
    // reflect relation with no `SymbolKeyedFactIndex` while `SortProvidesInfo`,
    // `SortInfo` and `SortAlias` all had one.
    //
    // WI-1112 GAVE IT ONE (`requires_index`), which is why the paragraph above is in the
    // past tense: that half is now 1.55 ms of a 586 ms debug load, and THIS function's
    // 0.4 ms is no longer being compared against a 70 ms neighbour. The reading that
    // still holds is the one it was written for — a per-row path whose cost is real but
    // small — so do not read the old ratio as licence to put work here.
    //
    // The allocation goes anyway: it buys nothing on a path that is now per row.
    let target_ops: Vec<&str> =
        crate::kb::op_requirements::operations_of_sort(kb, kb.canonical_sort_sym(target))
            .iter()
            .map(|&op| short_op_name(kb, op))
            .collect();
    if target_ops.is_empty() {
        return false;
    }
    crate::kb::op_requirements::operations_of_sort(kb, kb.canonical_sort_sym(subject))
        .iter()
        .any(|&op| target_ops.contains(&short_op_name(kb, op)))
}

/// The last dotted segment of an operation's local name — the identity
/// `find_operation_in_scope` and `build_sort_ops_table` use to decide that a carrier's
/// member backs a spec op.
pub(super) fn short_op_name(kb: &KnowledgeBase, op: Symbol) -> &str {
    kb.local_name_of(op).rsplit('.').next().unwrap_or("")
}

/// WI-1110 — `sort_sym`'s SELF-SUPPLIED chain entries: the slots its own `provides`
/// clauses put there, read from the same `SortProvidesInfo` facts the provider table
/// reads.
///
/// THE PREDICATE IS [`provision_is_conversion`], and a CONDITIONAL row contributes
/// nothing, for the reason [`forwarded_rows_to_derive`] gives about the derivation: a
/// `:- goals` tail rides in separate `ProvidesConditionInfo` facts, so reading the row
/// alone would make a conditional edge an unconditional slot.
fn self_supplied_entries(kb: &KnowledgeBase, sort_sym: Symbol) -> Vec<RequiresEntry> {
    let mut out = Vec::new();
    let mut conditioned: Option<Vec<Symbol>> = None;
    // THE CARRIER INDEX, not `rules_by_functor` — this runs once per SORT and the
    // provision relation is the largest in the KB, so the raw scan is O(sorts x
    // provisions). MEASURED: the scanning form took a stdlib load from 0.10 s to 0.18 s,
    // an 80 % regression on the whole load. Until WI-20261010-ANK4X the read fell back
    // to that scan whenever `provides_index` was dropped, which was the state during the
    // derivation pass — and in that window the per-fact carrier filter (inside
    // [`provides_rows_of_provider`]) was what kept a row belonging to ANOTHER carrier
    // out: without it `Ord provides WeakOrd[T = T]`, read while querying an unrelated
    // `Foo`, handed `Foo` a self-supplied slot it never declared (WI-660/WI-672).
    for row in provides_rows_of_provider(kb, sort_sym) {
        let base = row.spec_base;
        if !provision_is_conversion(kb, sort_sym, base, &row.bindings(kb)) {
            continue;
        }
        // Decoded lazily: the overwhelming majority of sorts have no conversion at all,
        // and this walks every `ProvidesConditionInfo` fact.
        let conds = conditioned.get_or_insert_with(|| {
            provision_conditions(kb, sort_sym)
                .into_iter()
                .map(|c| c.provided)
                .collect()
        });
        if conds.iter().any(|c| same_sort_canonical(kb, *c, base)) {
            continue;
        }
        // A DERIVED ROW IS NOT A WRITTEN CLAUSE, and only a written one puts a slot in a
        // chain. `derive_forwarded_provisions` walks a tower transitively, so a
        // two-conversion tower (`A provides B[T = T]`, `B provides C[T = T]`) makes it
        // assert `A provides C[T = T]` — a row whose carrier is itself a spec and whose
        // shape is a conversion's. Reading it back here would give `A` a SECOND slot for
        // a dictionary already reachable inside its first, changing `DictLayout::slots_for`,
        // `synth_req_names` and every projection path through `A`. `mark_derived_provision`
        // records exactly which rows the pass minted (WI-1109's provenance channel), so
        // this asks it rather than guessing from the shape.
        if kb.derived_provision_origin_of(row.rid).is_some() {
            continue;
        }
        out.push(RequiresEntry {
            required_sort: base,
            spec: row.spec_view.clone(),
            supply: SupplySource::SelfSupplied,
            binder: None,
        });
    }
    out
}

/// WI-20260923-32XFQ — rewrite `t`'s LEAVES. `leaf` answers `Some(new)` for a term it
/// rewrites — `Some(t)` keeps one whole and stops the descent there — and `None` to descend:
/// a `Fn` is rebuilt through [`KnowledgeBase::map_fn_children`] (hash-cons identity kept when
/// nothing below changed), anything else is kept.
///
/// The one walk under the TERM-level σ substitutions, each of which spelled it; a type on
/// any carrier takes its twin [`rewrite_type_leaves`]. `leaf` carries the site's LEAF SET,
/// and the sets differ on purpose, over either walk: {`Ref`, nullary `Fn`} for
/// [`substitute_in_spec`], and a bare `Global` var besides for [`substitute_spec_via_subst`]
/// (the bare-spec sugar's carrier, WI-20260927-YCPAJ); those plus `Ident` where the
/// leaf is read through [`view_ref_symbol`] ([`substitute_impl_params_alloc`],
/// [`sigma_subst_type`], `subst_requires_value`); a bare `Ref` (and `Ident`) beside a
/// `var_ref` wrapper that is kept or replaced WHOLE, never descended, in the two
/// binder-aware passes (`substitute_ref_syms`, [`substitute_ref_terms`]). Merging ACROSS
/// two sets changes an answer unless `Ident` is shown absent from what the narrower one
/// reads; this owns only the walk.
pub(super) fn rewrite_term_leaves(
    kb: &mut KnowledgeBase,
    t: TermId,
    leaf: &impl Fn(&mut KnowledgeBase, TermId) -> Option<TermId>,
) -> TermId {
    if let Some(new) = leaf(kb, t) {
        return new;
    }
    // A declined non-`Fn` is kept as it is. Asked here and not left to `map_fn_children`,
    // which clones the term before it looks — a `String` literal's allocation per leaf.
    if !matches!(kb.get_term(t), Term::Fn { .. }) {
        return t;
    }
    kb.map_fn_children(t, |kb, child| rewrite_term_leaves(kb, child, leaf))
}

/// [`rewrite_term_leaves`] for a type on ANY carrier, its replacements on any carrier too:
/// `leaf` answers `Some(new)` for a node it replaces and `None` to descend. `None` when
/// nothing at or beneath `v` was replaced, so an untouched type keeps its own carrier.
///
/// What a provision's binding becomes at a receiver is such a rewrite: the template is the
/// term the provision stores, and what replaces a parameter is the receiver's own type
/// argument, which rides an occurrence whenever it holds a value (`{Modify[k]}`). Held to a
/// `TermId` range that argument had nowhere to go and the binding was not read at all.
///
/// The spine above a replaced leaf is rebuilt by [`KnowledgeBase::fn_value`], the one owner of
/// the term-versus-entity decision: where every replacement is a term the result is the SAME
/// hash-consed term [`rewrite_term_leaves`] builds, and only a replacement on another carrier
/// puts the spine above it on the value carrier, read through `TermView` like its term twin.
/// A functor-less aggregate is rebuilt as the tuple it is.
///
/// A HASH-CONSED TYPE IS WALKED AS THE TERM IT IS ([`rewrite_term_type_leaves`]): nearly
/// every type this meets is one, and its children are read off the store where the view
/// would build a list of them per node.
///
/// THE EXPRESSION OF A VALUE IN A TYPE POSITION IS NOT WALKED ([`holds_no_type_leaf`]): it
/// holds no leaf of a type.
pub(super) fn rewrite_type_leaves(
    kb: &mut KnowledgeBase,
    v: &Value,
    leaf: &impl Fn(&mut KnowledgeBase, &Value) -> Option<Value>,
) -> Option<Value> {
    if let Some(new) = leaf(kb, v) {
        return Some(new);
    }
    if let Value::Term { id, .. } = v {
        return rewrite_term_type_leaves(kb, *id, leaf);
    }
    let ViewHead::Functor {
        functor,
        pos_arity,
        named_arity,
    } = v.head(kb)
    else {
        return None;
    };
    if holds_no_type_leaf(kb, v, pos_arity, named_arity) {
        return None;
    }
    // Each child is OWNED before the recursion, which needs `kb` mutably.
    let mut changed = false;
    let mut pos = view_pos_children(kb, v, pos_arity).into_vec();
    for child in &mut pos {
        if let Some(new) = rewrite_type_leaves(kb, child, leaf) {
            *child = new;
            changed = true;
        }
    }
    let mut named = view_named_children(kb, v).into_vec();
    for (_, child) in &mut named {
        if let Some(new) = rewrite_type_leaves(kb, child, leaf) {
            *child = new;
            changed = true;
        }
    }
    changed.then(|| {
        order_rebuilt_bindings(kb, functor, &mut named);
        kb.fn_value(functor, pos, named)
    })
}

/// The bindings of an application rebuilt off a view, in the order its builder gives them.
/// An occurrence lists its bindings as they were written, and a term built from that list
/// is another term than the one the builders intern for the same type
/// ([`KnowledgeBase::make_parameterized_type`]), so the list goes through the builders'
/// own ordering first.
///
/// A SPEC VIEW IS LEFT AS READ. Its bindings are the viewed spec's parameters, which the
/// loader holds in symbol order (`Loader::assemble_sort_view_value`); the record ordering
/// sorts against the view's own field list and would move a parameter that shares a
/// field's name to the front.
fn order_rebuilt_bindings(kb: &KnowledgeBase, functor: Symbol, named: &mut [(Symbol, Value)]) {
    if !is_sort_view_functor(kb, functor) {
        kb.canonicalize_record_named_args(functor, named);
    }
}

/// [`rewrite_type_leaves`] beneath a hash-consed type `t` that `leaf` has declined: its
/// children are read off the store, and where every replacement is a term the result is
/// allocated as the term it is, with no list of values built on the way.
fn rewrite_term_type_leaves(
    kb: &mut KnowledgeBase,
    t: TermId,
    leaf: &impl Fn(&mut KnowledgeBase, &Value) -> Option<Value>,
) -> Option<Value> {
    let Term::Fn {
        functor,
        pos_args,
        named_args,
    } = kb.get_term(t)
    else {
        return None;
    };
    if pos_args.is_empty() && named_args.is_empty() {
        return None;
    }
    let (functor, pos_args, named_args) = (*functor, pos_args.clone(), named_args.clone());
    if holds_no_type_leaf(kb, &TermIdView(t), pos_args.len(), named_args.len()) {
        return None;
    }
    let mut new_pos: SmallVec<[Option<Value>; 4]> = SmallVec::with_capacity(pos_args.len());
    for &child in &pos_args {
        new_pos.push(rewrite_type_leaves(kb, &Value::term(child), leaf));
    }
    let mut new_named: SmallVec<[Option<Value>; 2]> = SmallVec::with_capacity(named_args.len());
    for &(_, child) in &named_args {
        new_named.push(rewrite_type_leaves(kb, &Value::term(child), leaf));
    }
    let mut replacements = new_pos.iter().chain(new_named.iter()).flatten();
    if replacements.clone().next().is_none() {
        return None;
    }
    let term_of = |old: TermId, new: &Option<Value>| match new {
        None => Some(old),
        Some(Value::Term { id, .. }) => Some(*id),
        Some(_) => None,
    };
    if replacements.all(|new| matches!(new, Value::Term { .. })) {
        let pos_args = pos_args
            .iter()
            .zip(&new_pos)
            .map(|(old, new)| term_of(*old, new).expect("every replacement is a term"))
            .collect();
        let named_args = named_args
            .iter()
            .zip(&new_named)
            .map(|((k, old), new)| (*k, term_of(*old, new).expect("every replacement is a term")))
            .collect();
        return Some(Value::term(kb.alloc(Term::Fn {
            functor,
            pos_args,
            named_args,
        })));
    }
    let pos = pos_args
        .iter()
        .zip(new_pos)
        .map(|(old, new)| new.unwrap_or_else(|| Value::term(*old)))
        .collect();
    let named = named_args
        .iter()
        .zip(new_named)
        .map(|((k, old), new)| (*k, new.unwrap_or_else(|| Value::term(*old))))
        .collect();
    Some(kb.fn_value(functor, pos, named))
}

/// A VALUE IN A TYPE POSITION IS NOT A TYPE, and its expression is not walked: `Modify[k]`
/// names the place `k`, which is no leaf of a type whatever it is called, and a replacement
/// inside it would rebuild the value as a spine no type builder takes.
///
/// The arities are the head's, which the caller has read: a value in a type position is
/// `denoted(value: …)`, one named child and no positional, and only a node of that shape
/// is asked what it is.
///
/// NO ROW TELLS THE DIFFERENCE (MEASURED: walked, `wi_2nmxa…::a_cell_named_like_a_type_
/// parameter_is_still_the_cell` and every other row answer the same): the readers that
/// resolve a parameter by its name read a type's reference, and a place is an expression's.
fn holds_no_type_leaf<V: TermView>(
    kb: &KnowledgeBase,
    v: &V,
    pos_arity: usize,
    named_arity: usize,
) -> bool {
    pos_arity == 0 && named_arity == 1 && is_denoted_type(kb, v)
}

/// A term rewrite that may DECLINE, applied to a type on any carrier: every hash-consed
/// subtree goes through `term` as it stands — so what the rewrite decides about a term is
/// decided once, by the function that owns it — and the spine above a subtree on another
/// carrier is rebuilt around the answers ([`KnowledgeBase::fn_value`]). `None` as soon as
/// `term` declines anywhere beneath `v`.
///
/// A leaf on the value carrier (a variable, a bare symbol) is asked as the term it is. A
/// value in a type position is not a type and crosses as it is.
pub(super) fn try_rewrite_type_terms(
    kb: &mut KnowledgeBase,
    v: &Value,
    term: &impl Fn(&mut KnowledgeBase, TermId) -> Option<TermId>,
) -> Option<Value> {
    if let Value::Term { id, .. } = v {
        return term(kb, *id).map(Value::term);
    }
    if v.lowers_to_leaf_term() {
        let leaf = kb
            .alloc_from_value(v)
            .expect("lowers_to_leaf_term admits only infallible leaves");
        return term(kb, leaf).map(Value::term);
    }
    if is_denoted_type(kb, v) {
        return Some(v.clone());
    }
    let ViewHead::Functor {
        functor, pos_arity, ..
    } = v.head(kb)
    else {
        return Some(v.clone());
    };
    let unchanged = |old: &Value, new: &Value| value_identity_key(old) == value_identity_key(new);
    let mut changed = false;
    let mut pos = view_pos_children(kb, v, pos_arity).into_vec();
    for child in &mut pos {
        let new = try_rewrite_type_terms(kb, child, term)?;
        changed |= !unchanged(child, &new);
        *child = new;
    }
    let mut named = view_named_children(kb, v).into_vec();
    for (_, child) in &mut named {
        let new = try_rewrite_type_terms(kb, child, term)?;
        changed |= !unchanged(child, &new);
        *child = new;
    }
    if !changed {
        return Some(v.clone());
    }
    order_rebuilt_bindings(kb, functor, &mut named);
    Some(kb.fn_value(functor, pos, named))
}

/// [`ref_or_nullary_name`] through the view, where a bare reference and the nullary
/// application are the one head they are, on any carrier — and an `Ident` is still not it.
pub(super) fn ref_or_nullary_name_view<V: TermView>(kb: &KnowledgeBase, v: &V) -> Option<Symbol> {
    match v.head(kb) {
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        } => Some(s),
        _ => None,
    }
}

/// The bare-name symbol of a `Ref(s)` or the nullary `Fn{s}` — the loader's alternative
/// encoding for a bare name (see WI-224's `substitute_impl_params_alloc`) — and NOT of an
/// `Ident`: the {`Ref`, nullary `Fn`} LEAF SET the two spec substitutions share (see
/// [`rewrite_term_leaves`] for why that set is theirs and not [`view_ref_symbol`]'s).
pub(super) fn ref_or_nullary_name(term: &Term) -> Option<Symbol> {
    match term {
        Term::Ref(s) => Some(*s),
        Term::Fn {
            functor,
            pos_args,
            named_args,
        } if pos_args.is_empty() && named_args.is_empty() => Some(*functor),
        _ => None,
    }
}

/// WI-230 internal: substitution-aware deep walk. Replaces a bare name — `Ref(s)`, or the
/// nullary application that is the loader's alternative encoding for one (see WI-224's
/// `substitute_impl_params_alloc`) — where `s` is in `map` with the mapped value, on the
/// carrier that value rides.
///
/// THE RANGE IS A VALUE, as a goal's bindings are: a spec composed into a caller's scope
/// through a slot whose argument holds a value (`Coll[C = SortedSet[T = E, O = OE], Row =
/// {Modify[k]}]`) takes that argument as it is. The spine above a replaced name is rebuilt
/// by [`rewrite_type_leaves`] — the hash-consed term it always was where every replacement
/// is a term, the value carrier above one that is not.
///
/// A spec read through the view is walked on every carrier, an occurrence included: a
/// parameter's name beneath a type that holds a value is the same name.
pub(super) fn substitute_in_spec(
    kb: &mut KnowledgeBase,
    spec: &Value,
    map: &HashMap<Symbol, Value>,
) -> Value {
    if map.is_empty() {
        return spec.clone();
    }
    rewrite_type_leaves(kb, spec, &|kb, leaf| {
        map.get(&ref_or_nullary_name_view(kb, leaf)?).cloned()
    })
    .unwrap_or_else(|| spec.clone())
}

/// WI-230 internal: from an entry whose spec has already been
/// substituted to the current scope, build the substitution map to
/// pass into the entry's required_sort sub-tree. Maps each binding's
/// *qualified* param symbol (e.g. `anthill.prelude.Eq.T`) to its
/// substituted value, so the child's raw spec (which uses qualified
/// `Ref(Eq.T)`) translates one more level toward root scope.
pub(super) fn build_child_subst_map(
    kb: &KnowledgeBase,
    entry: &RequiresEntry,
) -> HashMap<Symbol, Value> {
    let mut map = HashMap::new();
    let Some((base_sort, bindings)) = unwrap_spec_view_value(kb, &entry.spec) else {
        return map;
    };
    let base_qn = kb.qualified_name_of(base_sort).to_string();
    for (short_sym, value) in bindings {
        let short_name = kb.local_name_of(short_sym);
        let param_qn = format!("{base_qn}.{short_name}");
        if let Some(param_qualified) = kb.try_resolve_symbol(&param_qn) {
            map.insert(param_qualified, value);
        }
    }
    map
}

/// Check if sort A refines sort B via `requires` chain.
pub(super) fn sort_refines(kb: &KnowledgeBase, a_sym: Symbol, b_sym: Symbol) -> bool {
    transitive_required_sorts(kb, a_sym)
        .into_iter()
        .any(|required| same_sort_canonical(kb, required, b_sym))
}

// ── Obligation checking ────────────────────────────────────────

/// A missing obligation: sort declares `requires` but doesn't provide an operation.
#[derive(Clone, Debug)]
pub struct MissingObligation {
    /// The sort that declared `requires`.
    pub sort_name: String,
    /// The required spec sort (e.g., "Eq").
    pub required_sort: String,
    /// The missing operation name.
    pub operation: String,
}

/// Check that all operations required by `requires` clauses are provided.
/// Returns a list of missing obligations.
pub fn check_obligations(kb: &KnowledgeBase, sort_sym: Symbol) -> Vec<MissingObligation> {
    let mut missing = Vec::new();
    let sort_name = kb.local_name_of(sort_sym).to_string();
    // One obligation per (required sort, operation): the sorts come deduplicated
    // (WI-20260923-N3W68 #8 — per chain ENTRY, the report's length followed cache warmth).
    let required = transitive_required_sorts(kb, sort_sym);

    // Collect operations provided by this sort
    let provided_ops = sort_operation_names(kb, sort_sym);

    for required_sort in required {
        // Get operations required by the spec sort
        let required_ops = sort_operation_names(kb, required_sort);
        let required_sort_name = kb.local_name_of(required_sort).to_string();

        for op in &required_ops {
            if !provided_ops.iter().any(|p| p == op) {
                missing.push(MissingObligation {
                    sort_name: sort_name.clone(),
                    required_sort: required_sort_name.clone(),
                    operation: op.clone(),
                });
            }
        }
    }

    missing
}

/// Get operation names defined in a sort (from SortInfo.operations): the `operations`
/// half of [`find_sort_info`], by local name — one SortInfo reader, not two.
fn sort_operation_names(kb: &KnowledgeBase, sort_sym: Symbol) -> Vec<String> {
    find_sort_info(kb, sort_sym).map_or_else(Vec::new, |(_, ops)| {
        ops.iter()
            .map(|op| kb.local_name_of(*op).to_string())
            .collect()
    })
}

/// The sort symbol of a BARE sort type — a nullary head, `Ref(S)` or the `Fn{S}` a
/// `SymbolKind::Sort` name keeps under the CZJ2N canon, both classified
/// [`TypeHead::SortRef`] by [`type_head`]. `None` for anything else: a parameterized or
/// structural type, a meta-constructor (`Nothing`), a variable.
///
/// NOT the deep `sort_ref(name: Ref(S))` wrapper, which this doc used to name and a comment
/// here claimed [`type_head`] reads as `SortRef` (WI-20260923-N3W68, stale docs): it reads
/// as `Parameterized { base: sort_ref }`, and nothing mints the form since the WI-361
/// producer flip (`KnowledgeBase::make_sort_ref` builds `Ref(S)`).
pub fn extract_sort_ref_sym<V: TermView>(kb: &KnowledgeBase, ty: &V) -> Option<Symbol> {
    // WI-342: carrier-agnostic over `TermView` (input principle) so a `Value`
    // sort type reads identically without re-grounding.
    match type_head(kb, ty) {
        TypeHead::SortRef(s) => Some(s),
        _ => None,
    }
}
