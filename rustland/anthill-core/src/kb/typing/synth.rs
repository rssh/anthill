//! WI-224 — SLD-based instance synthesis: `SortGoal`, `resolve`, the resolution result,
//! and describing why a resolution failed.

use super::*;

// ── WI-224 — SLD-based instance synthesis ──────────────────────
//
// Replacement for the original single-shot `find_unique_impl_op`. Per
// `docs/design/operation-call-model.md` §"Resolution": instance
// synthesis is an SLD query over `SortProvidesInfo`. Each candidate's
// head may be a non-conditional fact (a "leaf" impl with no further
// requirements) or a conditional impl whose sort declares its own
// `requires` chain (the subgoals).
//
// `find_unique_impl_op` (kept as a thin compatibility wrapper) now
// delegates to `resolve`.

/// A goal in instance resolution: "find an impl that provides `spec_sort`
/// at the given bindings." Bindings keyed by the spec's short
/// parameter names (`T`, `State`, …) per the `SortView` convention.
///
/// EACH BINDING ON THE CARRIER IT RIDES. What a call asks a spec at is a type, and a type
/// that holds a value — `FiniteCollection[C = MappedStream[…, TransformEffects =
/// {Modify[k]}]]`, the mapped stream whose transform writes the cell `k` — rides an
/// occurrence and not a hash-consed term. A goal whose bindings were `TermId`s had no place
/// for one: its producers dropped such a binding or lowered it to a term to fit, and the
/// subtype relation's witness leg could not ask about such a type at all. The resolver
/// reads every binding through [`TermView`], so a goal is matched the same whichever
/// carrier its bindings ride.
///
/// IDENTITY, NOT STRUCTURE, IS WHAT `==` AND THE HASH COMPARE ([`value_identity_key`]): a
/// goal keys the dispatch memo, and a hash-consed binding is identified by its `TermId` —
/// exact — while one on another carrier is identified by its allocation, so two goals that
/// differ only in where an equal occurrence was allocated are two keys and the second is
/// resolved again. Never a wrong hit. Whether two goals are the SAME GOAL is asked
/// structurally, with the knowledge base in hand ([`goals_equal`]).
#[derive(Clone, Debug)]
pub struct SortGoal {
    pub spec_sort: Symbol,
    pub bindings: SmallVec<[(Symbol, Value); 2]>,
    /// WI-350 — the receiver's concrete carrier, when the spec op has a
    /// *self-receiver* parameter (one declared with the spec sort itself, e.g.
    /// `head(s: Stream)`). For such specs the carrier is NOT a type parameter
    /// (Stream's only param `T` is the element), so the per-call `bindings` never
    /// pin which impl provides the op — every impl's universally-quantified `fact
    /// Stream[T]` matches, and a ≥2-impl spec would resolve `Ambiguous` for even a
    /// fully concrete call. The carrier (the receiver argument's base sort —
    /// `List`, `LogicalStream`) discriminates: `collect_provides_candidates`
    /// keeps only candidates whose `impl_sort` equals it. `None` for
    /// the common type-parameter-carrier specs (`Eq`/`Numeric`/`Iterable`,
    /// where the carrier IS a binding and dispatch is already pinned) and
    /// for transitive sub-goals — those resolve by binding alone.
    pub carrier: Option<GoalCarrier>,
    /// WI-20261020-DNX0E — the parameters of `spec_sort` the requirement this goal is asked
    /// for leaves open (kernel-language §8.1) that no provision answering the rest said
    /// ([`complete_open_slots_at_carrier`]); none of them is a key of `bindings`. Such a slot is
    /// any type, so a scope entry that writes it covers it ([`requires_entry_covers_goal`]),
    /// where a parameter a CALL's goal leaves out is one the call did not determine, which a
    /// scope entry does not decide. Held as the spec's own parameter in `bindings`, it was the
    /// term a written binding substituted to that parameter makes (`Named[T = Named.T]`).
    /// Empty for a goal no requirement is asked as.
    pub left_open: SmallVec<[Symbol; 2]>,
}

/// WI-20260828-EKWDC — a dispatch goal's receiver carrier: its SORT, and the type
/// ARGUMENTS the receiver's own type wrote at that sort.
///
/// THE SORT ALONE WAS NOT ENOUGH, and the gap is silent. A carrier's `requires`
/// clause is written in the carrier's DECLARATION scope (`MappedStream requires
/// Iterable[C = Source, Element = SourceElement, E = SourceEffects]`, as the stdlib wrote it until
/// WI-20261005-2KV4Y), and
/// [`candidate_provider_sub_goals`] instantiates it through the substitution the
/// PROVISION HEAD matched. A head that does not mention a parameter therefore leaves
/// it standing as a bare reference to the declaration's own param: `MappedStream
/// provides Stream[T = T, E = {SourceEffects, TransformEffects}]` names neither `Source` nor
/// `SourceElement`, so `Stream.splitFirst(mapped(xs, inc))` asked for `Iterable[C =
/// MappedStream.Source, …]` — a goal about a parameter rather than about the receiver — and no
/// provider answers it. The receiver's type was FULLY GROUND at that point
/// (`MappedStream[Source = List[T = Int64], SourceElement = Int64, …]`, which WI-20260828-BH1JZ
/// delivered); the dispatch simply could not see it, because a `Symbol` cannot carry it.
///
/// The arguments ride IN THE GOAL, not beside it, for the reason WI-350 put the sort
/// there: the goal is the `resolve_cache` key. Two receivers of one carrier at
/// different arguments (`MappedStream` over a `List` and over an infinite `ZNats`)
/// now resolve their sub-goals differently, so sharing a memo entry would answer one
/// with the other's dictionary.
///
/// `args` is EMPTY when the receiver's type is a bare sort reference, and for the
/// carrier-PARAM shape (`describe(x: T)`), whose arguments are already the goal's own
/// binding for that param — [`statically_pinned_carrier`] says so at the arm that
/// builds one.
#[derive(Clone, Debug)]
pub struct GoalCarrier {
    /// The carrier sort, canonical (`canonical_sort_sym`) — the candidate filter in
    /// [`collect_provides_candidates`] compares it against a canonicalized
    /// `impl_sort`.
    pub sort: Symbol,
    /// The receiver type's own arguments at `sort`, keyed by the parameter symbol the
    /// TYPE wrote, each on the carrier it rides (see [`SortGoal`]). Joined to the impl's
    /// parameters by LOCAL NAME at the one consumer ([`carrier_arg_impl_subst`]) — within
    /// a single sort that join is exact, and it is the same join [`impl_param_symbols`]
    /// already makes.
    pub args: SmallVec<[(Symbol, Value); 2]>,
    /// WI-20261130-C77F3 — the goal is a provision's SLOT CONDITION (`O: Ord[T]`), asked of
    /// the provider a carrier binds at the named slot, which `sort` is. Only that provider
    /// answers it: no provision of another, and no requirement in scope but one about the
    /// same provider ([`requires_entry_covers_goal`]). Part of the goal's identity.
    pub at_slot: bool,
}

/// The identity of a list of bindings, for [`SortGoal`]'s and [`GoalCarrier`]'s `==` and
/// hash: each key, and each value by [`value_identity_key`].
fn bindings_identity(bindings: &[(Symbol, Value)]) -> impl Iterator<Item = (Symbol, ValueIdentity)> + '_ {
    bindings.iter().map(|(k, v)| (*k, value_identity_key(v)))
}

impl PartialEq for GoalCarrier {
    fn eq(&self, other: &Self) -> bool {
        self.sort == other.sort
            && self.at_slot == other.at_slot
            && bindings_identity(&self.args).eq(bindings_identity(&other.args))
    }
}

impl Eq for GoalCarrier {}

impl std::hash::Hash for GoalCarrier {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.sort.hash(state);
        self.at_slot.hash(state);
        for entry in bindings_identity(&self.args) {
            entry.hash(state);
        }
    }
}

impl PartialEq for SortGoal {
    fn eq(&self, other: &Self) -> bool {
        self.spec_sort == other.spec_sort
            && bindings_identity(&self.bindings).eq(bindings_identity(&other.bindings))
            && self.carrier == other.carrier
            && self.left_open == other.left_open
    }
}

impl Eq for SortGoal {}

impl std::hash::Hash for SortGoal {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.spec_sort.hash(state);
        for entry in bindings_identity(&self.bindings) {
            entry.hash(state);
        }
        self.carrier.hash(state);
        self.left_open.hash(state);
    }
}

impl GoalCarrier {
    /// A carrier whose arguments this route cannot see — see the type's own doc for
    /// the two callers that are in that position and why each is right. Public because
    /// a suite that drives [`dispatch_spec_op_cached`] directly is in exactly that
    /// position: it hands the dispatch a carrier symbol and no receiver value.
    pub fn bare(sort: Symbol) -> Self {
        GoalCarrier {
            sort,
            args: SmallVec::new(),
            at_slot: false,
        }
    }
}

/// WI-350 — classification of a spec op's receiver at a call site,
/// driving carrier-aware dispatch. Computed by [`receiver_carrier`] from
/// the spec op's *self-receiver* parameter (the one declared with the
/// spec sort itself, e.g. `head(s: Stream)`) and that argument's actual
/// inferred type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ReceiverCarrier {
    /// No self-receiver parameter — the op's carrier arguments are typed
    /// with the spec's own type-parameter (`PartialEq.eq(a: T, b: T)`,
    /// `Iterable.iterator(c: C)`). The carrier is a binding, so the
    /// per-call substitution already pins it; dispatch proceeds by
    /// binding (the pre-WI-350 behaviour, including legitimate `Ambiguous`
    /// for two impls at the same binding).
    NotApplicable,
    /// A self-receiver parameter exists and its argument's base sort IS
    /// the spec sort (`s : Stream[T = …]`) — an abstract spec value — or
    /// its type is still unresolved. No concrete impl is pinnable here;
    /// the call types through the spec op's interface signature and the
    /// impl is resolved at runtime from the value's own witness (or, if
    /// earlier `find_requires_location` matched, from a `requires` slot).
    Abstract,
    /// A self-receiver parameter exists and its argument has a concrete
    /// carrier sort (`s : List[Int]` → `List`). Dispatch keeps only the
    /// candidate whose `impl_sort` equals this carrier.
    ///
    /// WI-20260828-EKWDC — carries the receiver's own type ARGUMENTS as well as its
    /// sort. This is the one place they are read off the receiver argument, so it is
    /// the one place that can record them; see [`GoalCarrier`] for what goes wrong
    /// when only the sort travels.
    Concrete(GoalCarrier),
}

/// Context for `resolve` — the `requires` entries already in scope
/// (matched at scope_index `i` so the requirement-insertion pass can
/// emit `requirement_at_current(i)`).
///
/// WI-821: `sigma` is the call-site σ context when the resolution serves a
/// CALL-SITE dict build (`build_dep_projection` Strategy 3). The scope lookup
/// is wildcard-tolerant exactly like `entries_cover`, so without a gate an
/// abstract caller entry (`Desc[AT]`) covers a CONCRETE goal (`Desc[Pebble]`)
/// and short-circuits construction with the same wrong forward Strategy 1
/// was just gated out of. With `sigma` present a scope entry covers only on
/// σ-class agreement ([`requires_entry_covers_goal`]'s σ mode); `None` (every
/// other `resolve` consumer: bridges, dispatch leniency, diagnostics, tests)
/// keeps the coarse cover.
#[derive(Clone)]
pub struct ResolutionScope<'a> {
    pub available_requires: &'a [RequiresEntry],
    pub sigma: Option<&'a SigmaCtx<'a>>,
    /// WI-841 (058 §4.5) — the provider the CALL SITE explicitly selected for the
    /// requirement this scope's goal is, `f[Spec = W](…)`. Read by [`resolve`]'s **step
    /// 0** and by nothing else: at the TOP goal it restricts the candidate set to `W`
    /// and suppresses the scope (`FromScope`) lookup, because explicit outranks both
    /// searched and forwarded (§4.1 tier 1). `None` on every path with no bracket in
    /// hand — the compat dispatch wrappers, the req-insertion diagnostic build, the eval
    /// bridge.
    ///
    /// WI-20261013-0K8WD — ONE SELECTION, the goal's own, and not the call's list. A
    /// goal carries the sort it requires and not which requirement of the callee it is,
    /// so a list read here by that sort handed one requirement's provider to another on
    /// the same sort. Whoever builds the scope knows the requirement and picks its
    /// selection ([`selection_for_chain_entry`], [`pinned_selection_for`]).
    ///
    /// A selection deliberately does NOT reach sub-resolutions: rule (2)'s candidate
    /// set is the CALLEE's slots, and extending it into the tree would make key
    /// resolution depend on which witness was pinned (pinning changes which subgoals
    /// exist). Steering a sub-resolution is written instead as a type application of
    /// the witness — `fold[Monoid = ListM[O = MyEq]]` — where the selection happens at
    /// the witness's own boundary, as a callee slot again.
    pub pin: Option<&'a InstanceSelection>,
    /// WI-20260918-CKD4J — the enclosing OPERATION's own `requires` (the op half of its
    /// frame chain, [`DictChain::op_entries`]), consulted for SUB-goals only: a
    /// conditional provision's `:- goals` below the goal the call made. A match is
    /// `FromScope` at `available_requires.len() + j`, i.e. an index into the FRAME
    /// chain, so it is set only where the tree is named against that chain.
    ///
    /// NOT for the call's own goal, and that is WI-822 LEG 1's decision, not an
    /// omission: the call's own spec is deferred to the operation's slot before the
    /// dispatch ([`requirement_defer_class`]), and widening the top-level lookup flipped
    /// 30 working dispatches to an unbound slot when it was measured. A sub-goal has no value to direct it — `eq(a, b)` over
    /// `Pair[A = X, B = X]` reaches `PartialEq[X]` only as `Pair`'s condition — so
    /// without this `requires PartialEq[X]` on the operation was invisible to it and
    /// the call was refused while the sort-level spelling of the same program loaded.
    pub sub_goal_requires: &'a [RequiresEntry],
}

/// The synthesized resolution chain. Returned to the requirement-
/// insertion pass which emits the IR (the `Dictionary` node /
/// `requirement_at_current` / projections) per node.
#[derive(Clone, Debug)]
pub enum ResolvedRequiresNode {
    /// Non-conditional impl. `impl_sort` is the carrier sort symbol
    /// (e.g., `IntEq`), `bindings` is the head's per-binding values
    /// after impl-param substitution.
    Leaf {
        impl_sort: Symbol,
        spec_sort: Symbol,
        bindings: SmallVec<[(Symbol, Value); 2]>,
    },
    /// Conditional impl: head matched + sub_resolutions resolved.
    Conditional {
        impl_sort: Symbol,
        spec_sort: Symbol,
        bindings: SmallVec<[(Symbol, Value); 2]>,
        /// Shared: one condition's answer stands in the tree at every place that asks it
        /// ([`GoalStack`]), and a copy of the tree is a copy of the pointer. A walk over a tree
        /// does each part once ([`ResolvedRequiresNode::part_key`]).
        sub_resolutions: Rc<[ResolvedRequiresNode]>,
        /// A tuple's `TypeValue` or `SortDomain` instance's labels, in the tuple type's order, or
        /// its `PartialEq` instance's, in its components' order — one per sub-resolution
        /// ([`tuple_instance`]); `None` for every other instance.
        labels: Option<Rc<[Symbol]>>,
    },
    /// Matched an entry in `scope.available_requires`. No new
    /// construction needed — the caller's `frame.requirements[slot]`
    /// already holds the right requirement value.
    FromScope {
        scope_index: usize,
        spec_sort: Symbol,
        /// WI-20260918-CKD4J — the path INTO the slot's dictionary, empty when the slot
        /// itself answers. `[k]` when the slot's spec reaches the goal's through its OWN
        /// chain — `requires Eq[X]` answering `PartialEq[X]` through `Eq provides
        /// PartialEq[T = T]` (WI-1110's conversion): the evidence is sub-slot `k` of the
        /// `Eq` dictionary, the same projection `build_dep_projection`'s Strategy 2 emits.
        projection: SmallVec<[usize; 2]>,
    },
}

impl ResolvedRequiresNode {
    /// This tree as the answer to a goal of `spec`: the same instance, read as `spec`'s.
    pub(super) fn answering(self, spec: Symbol) -> Self {
        match self {
            ResolvedRequiresNode::Leaf {
                impl_sort,
                bindings,
                ..
            } => ResolvedRequiresNode::Leaf {
                impl_sort,
                spec_sort: spec,
                bindings,
            },
            ResolvedRequiresNode::Conditional {
                impl_sort,
                bindings,
                sub_resolutions,
                labels,
                ..
            } => ResolvedRequiresNode::Conditional {
                impl_sort,
                spec_sort: spec,
                bindings,
                sub_resolutions,
                labels,
            },
            from_scope @ ResolvedRequiresNode::FromScope { .. } => from_scope,
        }
    }

    /// What a walk over a tree knows a node with parts by, so that it does each once: a
    /// condition asked at two places is one answer that both hold ([`GoalStack`]), and one
    /// that holds two such answers at each level of a nested type would be walked twice as
    /// often for every level. `None` for a node with no parts, which there is nothing to save
    /// on. Compared while the tree is borrowed only: it is an address.
    pub(crate) fn part_key(&self) -> Option<(Symbol, *const ResolvedRequiresNode)> {
        match self {
            ResolvedRequiresNode::Conditional { spec_sort, sub_resolutions, .. } => {
                Some((*spec_sort, sub_resolutions.as_ptr()))
            }
            _ => None,
        }
    }

    /// The spec sort this tree resolves (for diagnostics / WI-226).
    pub fn spec_sort(&self) -> Symbol {
        match self {
            ResolvedRequiresNode::Leaf { spec_sort, .. }
            | ResolvedRequiresNode::Conditional { spec_sort, .. }
            | ResolvedRequiresNode::FromScope { spec_sort, .. } => *spec_sort,
        }
    }

    /// The impl carrier sort. `None` for `FromScope` — no specific
    /// impl is pinned; the runtime reads the slot's bundled handle.
    pub fn impl_sort(&self) -> Option<Symbol> {
        match self {
            ResolvedRequiresNode::Leaf { impl_sort, .. }
            | ResolvedRequiresNode::Conditional { impl_sort, .. } => Some(*impl_sort),
            // `FromScope` pins no impl: it reads the caller's slot.
            ResolvedRequiresNode::FromScope { .. } => None,
        }
    }
}

/// Outcome of `resolve`. The error variants carry enough context to
/// produce a user diagnostic (NoMatch / Ambiguous / Cyclic).
#[derive(Clone, Debug)]
pub enum ResolutionResult {
    Resolved(ResolvedRequiresNode),
    /// No candidate's head unifies with the goal.
    ///
    /// WI-865: `spec` is `goal.spec_sort` at the level that failed — the SYMBOL
    /// beside the rendered `goal_text`, for a reader that must relate the failure to
    /// another goal rather than print it. `resolve_inner` returns a provider-half
    /// sub-goal's failure VERBATIM, so a caller several levels up receives a failure
    /// about a goal that is not its own, and only this field says which. The
    /// `Ambiguous` arm has carried the same coordinate since WI-843
    /// ([`InstanceTie::spec`], for exactly that reason); this makes the three arms
    /// uniform. NOT redundant with `goal_text`, which is a rendering (bindings
    /// included) and cannot be compared to a spec.
    NoMatch {
        goal_text: String,
        hint: String,
        spec: Symbol,
        forwarded: bool,
    },
    /// Multiple candidates match and specificity coherence couldn't
    /// pick a unique winner. WI-843: the colliding carriers ride as an
    /// [`InstanceTie`] — by SYMBOL, and stamped with the spec of THIS level's
    /// goal, because a sub-goal's tie is propagated verbatim to the caller.
    Ambiguous {
        goal_text: String,
        tie: InstanceTie,
        forwarded: bool,
    },
    /// Detected a cycle in conditional-instance resolution. `path` is
    /// the goal stack at the point the cycle was detected.
    ///
    /// WI-865: `spec` is the repeated goal's own — `path`'s last entry as a SYMBOL —
    /// for the same reason [`Self::NoMatch`]'s is.
    Cyclic {
        path: Vec<String>,
        spec: Symbol,
        forwarded: bool,
    },
    /// WI-20261204-HHHCD (078 §2) — the goal is NOT DECIDED by what is in scope, and no
    /// provider is absent: two requirements of the enclosing scope, told apart by their
    /// names alone, both answer it ([`scope_requirement_tie`]); a frame slot another
    /// parameter's slot answers too ([`contested_slot_refusal`]); or a provision whose
    /// head matches has a condition that ties, cycles or is undecided in turn, beside
    /// another provision (`resolve_inner`'s admission). Its own variant so that
    /// [`Self::NoMatch`] means one thing — no provider answers — which is what lets a
    /// `NoMatch` condition take a provision out of the candidates and an `Undecided` one
    /// refuse the call: read as `NoMatch`, a tie in a condition would drop the provision
    /// and let a rival answer in silence.
    ///
    /// Its readers render it as they render a `NoMatch` — `goal_text`, `hint` — which is
    /// what the two ties were before they had a variant.
    Undecided {
        goal_text: String,
        hint: String,
        spec: Symbol,
        forwarded: bool,
    },
}

impl ResolutionResult {
    /// No provider answers `goal`, the goal its caller asked about: `hint` says why.
    pub(super) fn no_match(kb: &KnowledgeBase, goal: &SortGoal, hint: String) -> Self {
        ResolutionResult::NoMatch {
            goal_text: format_goal(kb, goal),
            hint,
            spec: goal.spec_sort,
            forwarded: false,
        }
    }

    /// What is in scope does not decide `goal`, the goal its caller asked about: `hint` says
    /// why.
    pub(super) fn undecided(kb: &KnowledgeBase, goal: &SortGoal, hint: String) -> Self {
        ResolutionResult::Undecided {
            goal_text: format_goal(kb, goal),
            hint,
            spec: goal.spec_sort,
            forwarded: false,
        }
    }

    /// WI-865 — mark a FAILURE as being about a goal BELOW the one its receiver asked
    /// for, and answer that question back.
    ///
    /// `resolve_inner` returns a provider-half sub-goal's failure VERBATIM (WI-869:
    /// "the goal it names is the unmet CONDITION, which is the only thing that
    /// explains the refusal"), so a caller receiving a failure is not necessarily
    /// being told about the goal it asked for. Nothing else answers this:
    ///
    ///  * the SPEC cannot — `provides Base[T = Wrap[E]]` beside `requires Base[T =
    ///    Bool]` fails one level down on the SAME spec, and gating on spec identity
    ///    reports "nothing provides `Base` at the bindings this dictionary was built
    ///    for" about a carrier that provides exactly that (MEASURED —
    ///    `wi865_absence_reason_test::a_failure_below_the_slot_on_the_same_spec…`);
    ///  * the BINDINGS could, but they live only in the rendered `goal_text`, and
    ///    [`UnavailableWhy`] says why a rendering must not enter the record.
    ///
    /// A single bit set at a single site, so there is no per-arm rule to get wrong,
    /// and it composes: a twice-forwarded failure stays marked.
    ///
    /// `Resolved` is not a failure and has nothing to forward — it is returned by the
    /// arm above the one that calls this, never through it.
    pub(super) fn forwarded(self) -> Self {
        match self {
            ResolutionResult::NoMatch {
                goal_text,
                hint,
                spec,
                ..
            } => ResolutionResult::NoMatch {
                goal_text,
                hint,
                spec,
                forwarded: true,
            },
            ResolutionResult::Ambiguous { goal_text, tie, .. } => ResolutionResult::Ambiguous {
                goal_text,
                tie,
                forwarded: true,
            },
            ResolutionResult::Cyclic { path, spec, .. } => ResolutionResult::Cyclic {
                path,
                spec,
                forwarded: true,
            },
            ResolutionResult::Undecided {
                goal_text,
                hint,
                spec,
                ..
            } => ResolutionResult::Undecided {
                goal_text,
                hint,
                spec,
                forwarded: true,
            },
            resolved @ ResolutionResult::Resolved(_) => resolved,
        }
    }

    /// WI-456 — [`Self::forwarded`], plus the NAMED SLOT this sub-goal was filling.
    ///
    /// One method rather than two calls because the two facts are recorded at the same
    /// place for the same reason: the frame below is the only one that knows either.
    /// `slot` is stamped ONLY into an as-yet-unstamped [`InstanceTie`] and touches
    /// nothing else, so every non-tie failure passes through exactly as `forwarded` left
    /// it. The caller has already decided it OWNS the tie (`!is_forwarded()`), which
    /// makes the `or` unreachable rather than load-bearing — kept because "a stamp never
    /// overwrites a stamp" is the property, and a second caller would have to earn it.
    fn stamped_slot(self, slot: Option<TieSlot>) -> Self {
        match (self.forwarded(), slot) {
            (
                ResolutionResult::Ambiguous {
                    goal_text,
                    mut tie,
                    forwarded,
                },
                Some(s),
            ) => {
                // ONE gate, at the caller (`!is_forwarded()`). This is not a second
                // one: it fails a future caller that skips that test rather than
                // quietly preferring the first stamp, which is how the mis-attribution
                // `a_tie_below_a_named_slot_is_not_attributed_to_that_slot` catches
                // would come back.
                debug_assert!(
                    tie.slot.is_none(),
                    "a tie is stamped by the frame that OWNS it, and only once",
                );
                tie.slot = Some(s);
                ResolutionResult::Ambiguous {
                    goal_text,
                    tie,
                    forwarded,
                }
            }
            (other, _) => other,
        }
    }

    /// Whether this failure came back from a SUB-goal — see [`Self::forwarded`].
    /// `false` for `Resolved`, which is about the goal it resolved.
    pub(super) fn is_forwarded(&self) -> bool {
        match self {
            ResolutionResult::NoMatch { forwarded, .. }
            | ResolutionResult::Ambiguous { forwarded, .. }
            | ResolutionResult::Cyclic { forwarded, .. }
            | ResolutionResult::Undecided { forwarded, .. } => *forwarded,
            ResolutionResult::Resolved(_) => false,
        }
    }
}

/// Which rungs of 058 §3.2's ladder — as 078 §3.2 extends it — may answer a goal's tie.
///
/// WI-20261204-41GH9 (078 §3.2, decided with the user 2026-12-04: "both should be used")
/// took `Withhold` off a NAMED slot of a provider the resolution chose, one level inside its
/// dictionary (`LexFst requires OA: Ord[A]`, WI-861): nobody chose that slot — the provider
/// itself was chosen in silence — and 058 §3.4's WI-1094 paragraph reads a still-unfixed binder
/// as silence, which the ladder answers, the default and then the preference facts. A value
/// that carries the slot is read before any rung matters (WI-456's [`carried_slot`], WN9P8's
/// forward), and a choice a value made and does not carry is `Unranked`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DefaultRung {
    /// The whole ladder: specificity, the default, the preference relation (078 §3.2).
    Consult,
    /// Specificity alone: the goal is a callee's NAMED slot a call constructs
    /// (`build_dep_projection`'s Strategy 3), left out where a SIGNATURE quantified it — an
    /// operation passed at an arrow whose parameter types leave the slot unwritten. The values
    /// flowing in chose it, so neither the default nor the preference facts may (078 §3.2: "the
    /// step is withheld at a named slot an enclosing signature quantified", as 058 §3.4's
    /// default is, WI-861). MEASURED: answered by the default, `ap(cmp, mk(3), mk(7))` over
    /// `Box[T = Int64, O = Descending]` values loaded at `Int64`'s own order
    /// (`op_fn_value_labelled_arrow_test`). Only the goal it is passed for: its sub-goals take
    /// the whole ladder.
    Withhold,
    /// WI-20260922-ATFGH — the goal fills a named slot whose binding a VALUE already
    /// chose and does not carry (an EE0EP slot reached with argument values only), so NO
    /// ranking may choose: not the default, not the preference facts, and not specificity
    /// either — a value built with a GENERIC witness (`O = Rev`, `Rev provides WeakOrd[T =
    /// X]`) would be handed the more specific `String` ordering (found by /code-review).
    /// Only a goal whose candidates are ONE provider answers: the value's construction had
    /// to choose a provider of this goal, and there is one. Applies to the goal it is passed
    /// for and to every NAMED slot of the providers chosen below it, which the value chose
    /// with them (WI-20260923-DK0QJ); an anonymous sub-goal takes the whole ladder.
    Unranked,
}

/// Is `dep_spec` the spec of one of `owner`'s NAMED requirement slots (`requires O:
/// WeakOrd[T]`)? Such a slot is a type parameter of `owner`, which a value of it chose: on a
/// value-only route it is [`DefaultRung::Unranked`] (WI-20260923-DK0QJ), and a call's
/// dictionary build reads it as the argument's (`build_dep_projection`).
///
/// BY SPEC, not by chain index. The index would be exact — `NamedRequirementSlot::slot` IS
/// the dictionary-chain index ([`dict_chain_index_of_named_slot`] states that identity) — but
/// every caller here iterates a chain it built for its own purpose, and WI-857's dual lesson
/// is that a positional channel with four producers grows four plausible indexings. It
/// over-fires only for an owner declaring a named AND an anonymous slot of ONE spec.
///
/// COST: `named_requirement_slots` answers `&[]` for every owner that declares none — nearly
/// all of them — so the `same_sort_canonical` walk is not on the common path.
pub(super) fn dep_fills_a_named_slot(kb: &KnowledgeBase, owner: Symbol, dep_spec: Symbol) -> bool {
    kb.named_requirement_slots(owner).iter().any(|s| {
        s.spec_base
            .is_some_and(|b| same_sort_canonical(kb, b, dep_spec))
    })
}

/// Public entry point — instance synthesis for `goal` in `scope`.
/// Takes a mutable KB because conditional resolution allocates
/// freshly-substituted subgoal terms (impl-param `Ref(EqList.A)`
/// replaced by the matched per-call value) for the recursive
/// resolution step.
///
/// WI-861: 058 §3.2's rung 2a APPLIES — this entry point is the DISPATCH's, where a tie
/// is exactly the silence a default fills. A caller building a requirement dictionary
/// for a named slot asks [`resolve_with_rung`] instead.
pub fn resolve(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope,
) -> ResolutionResult {
    resolve_with_rung(kb, goal, scope, DefaultRung::Consult)
}

/// Proposal 074 stage 3 — the first body-less operation of `spec`, a sort with a dictionary and
/// no parameter, that `provider` does not implement ([`implements_operation`]); `None` where it
/// implements every one, and for any other sort (whose provision check holds its provider to its
/// operations).
fn unsupplied_operation(kb: &mut KnowledgeBase, spec: Symbol, provider: Symbol) -> Option<Symbol> {
    let spec = kb.canonical_sort_sym(spec);
    if !is_parameterless_dictionary_sort(kb, spec) {
        return None;
    }
    let bodiless: Vec<Symbol> = crate::kb::op_requirements::operations_of_sort(kb, spec)
        .into_iter()
        .filter(|op| !op_is_executable(kb, *op))
        .collect();
    let for_an_argument = runs_for_an_argument(kb, provider, spec);
    for op in bodiless {
        let short = short_name_of(kb.qualified_name_of(op)).to_string();
        let short = kb.intern(&short);
        if !implements_operation(kb, spec, provider, op, short, for_an_argument) {
            return Some(op);
        }
    }
    None
}

/// Does `provider` implement `op`, a body-less operation of `spec` ([`unsupplied_operation`]),
/// directly or indirectly (decided with the user 2026-12-17: "provider should implement
/// operations directly or indirectly")? Directly: [`implements_directly`]. Indirectly, only in a
/// call that runs for an argument (`for_an_argument`, [`CALLS_FOR_AN_ARGUMENT`]): there the call
/// runs for the value its member was given (`Mid.other(m: Self) = Sp.name()`, beside `W provides
/// Mid`), a value of one of the provider's providers, and a provider that leaves its operations
/// to its providers ([`leaves_operations_to_its_providers`]) implements `op` through them. Each of
/// them is held to `op` at its provision, in this load or a later one
/// (`check_operations_left_to_providers`; the user, "1 - yes"), so the call is not held to the
/// providers it sees: `Mid` with none yet loads. Anywhere else nothing says which provider's
/// member to run (the user, "Yes, refuse B": `drive() = Sp.name()` over the same sorts loaded and
/// answered nothing). Until then every provider with values of its own was passed over, and such
/// a call loaded and answered nothing when it ran.
fn implements_operation(
    kb: &KnowledgeBase,
    spec: Symbol,
    provider: Symbol,
    op: Symbol,
    short: Symbol,
    for_an_argument: bool,
) -> bool {
    implements_directly(kb, spec, provider, op, short)
        || (for_an_argument && leaves_operations_to_its_providers(kb, provider))
}

/// Does `provider` implement `op`, a body-less operation of `spec`, itself: a member of its own,
/// or one its provisions supply, that runs ([`spec_op_suppliers_for_carrier`])? Asked at the call
/// ([`implements_operation`]) and of each sort on the way at a provision
/// (`check_operations_left_to_providers`), so the two agree on what implements an operation.
pub(super) fn implements_directly(
    kb: &KnowledgeBase,
    spec: Symbol,
    provider: Symbol,
    op: Symbol,
    short: Symbol,
) -> bool {
    spec_op_suppliers_for_carrier(kb, spec, provider, op, short)
        .iter()
        .any(|supplier| op_is_executable(kb, supplier.target))
}

/// Are the values of `provider` its providers' values, so that it leaves an operation it does
/// not implement to them? A sort without constructors (`Mid`, or `Mid2 provides Mid` on the way)
/// does. A sort with constructors makes values of its own kind, and an opaque sort's
/// (`sort Handle = ?`) are the host's: each implements an operation itself or not at all.
pub(super) fn leaves_operations_to_its_providers(kb: &KnowledgeBase, provider: Symbol) -> bool {
    let canon = kb.canonical_sort_sym(provider);
    !sort_is_data(kb, canon) && !kb.opaque_sorts.contains(&canon)
}

thread_local! {
    /// The calls being typed on this thread that run for an argument, each its provider and
    /// spec: a call written in a member of a provider with values of its own, of a spec that
    /// provider provides, which runs for the value the member was given (`Mid.other(m: Self) =
    /// Sp.name()` runs for `m`; kernel-language §5.2). Pushed by [`call_for_an_argument`] around
    /// that call's own dispatch, and read by [`unsupplied_operation`] at the goal whose spec and
    /// chosen provider it names: there, and nowhere else, a provider implements an operation
    /// through its providers ([`implements_operation`]).
    static CALLS_FOR_AN_ARGUMENT: std::cell::RefCell<Vec<(Symbol, Symbol)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// One entry of [`CALLS_FOR_AN_ARGUMENT`], taken out when it is dropped.
pub(super) struct ForAnArgument;

impl Drop for ForAnArgument {
    fn drop(&mut self) {
        CALLS_FOR_AN_ARGUMENT.with(|calls| {
            calls.borrow_mut().pop();
        });
    }
}

/// Mark the call whose dispatch runs while the guard lives as one that runs for an argument of
/// `provider`, at `spec` ([`CALLS_FOR_AN_ARGUMENT`]).
pub(super) fn call_for_an_argument(kb: &KnowledgeBase, provider: Symbol, spec: Symbol) -> ForAnArgument {
    let entry = (kb.canonical_sort_sym(provider), kb.canonical_sort_sym(spec));
    CALLS_FOR_AN_ARGUMENT.with(|calls| calls.borrow_mut().push(entry));
    ForAnArgument
}

/// Is a call that runs for an argument being typed on this thread ([`CALLS_FOR_AN_ARGUMENT`])? A
/// verdict reached under one may depend on it, and a cache keeps none.
pub(super) fn typing_a_call_for_an_argument() -> bool {
    CALLS_FOR_AN_ARGUMENT.with(|calls| !calls.borrow().is_empty())
}

/// Does the call being typed at `spec`, through `provider`, run for an argument
/// ([`CALLS_FOR_AN_ARGUMENT`])?
fn runs_for_an_argument(kb: &KnowledgeBase, provider: Symbol, spec: Symbol) -> bool {
    let entry = (kb.canonical_sort_sym(provider), kb.canonical_sort_sym(spec));
    CALLS_FOR_AN_ARGUMENT.with(|calls| calls.borrow().contains(&entry))
}

/// Proposal 074 stage 3 — the provider of a goal at a sort with a dictionary that NOTHING
/// provides: the sort is its own provider, and its dictionary is the dictionary of its own
/// bodies, with a sub-dictionary for each entry of its own chain at the goal's bindings. A
/// module (`anthill.prelude.Time`, a program's `Prog`) is `Dictionary(impl: Time)`;
/// `ProjAdditive[X = Int64, Y = Meters]` is `Dictionary(‹Additive at Int64›, ‹Iso at Int64,
/// Meters›, impl: ProjAdditive)`. `None` where the goal is at no such sort, or where something
/// provides it (the search among the providers decides then); and for a sort with parameters,
/// `None` unless `named_as_its_own`. The caller holds `goal` on `stack`.
///
/// A sort nothing provides one of whose operations has nothing to run — no body, host mapping,
/// builtin or clause — has no provider at all, and is refused naming the operation, where its
/// own dictionary would load and die when the operation ran. A RULE IS AN OPERATION
/// (kernel-language §5.3), and one that the sort declares with no clause of its own is a member
/// that a provider's clauses answer (§8.7, [`first_rule_with_no_clause`]): it has nothing to run
/// either, and the sort is refused naming the rule (`anthill.logic.Classical`, whose three
/// rules no sort answers). So is `sort Pick[T] rule pick(?x) end` that nothing provides, named
/// in `Dictionary.instance[Pick[T = Colour]]()`, where the caller keeps the search's refusal,
/// "no impl provides `Pick`". A rule with clauses of its own runs them, and its sort is its own
/// provider as a sort of operations with bodies is. A MODULE's own dictionary is a
/// leaf, as a module's requirement was answered before the stage: its operations are its own,
/// and its own `requires` are answered where they are called. Built with them as its
/// sub-dictionaries, two modules requiring each other built each other's dictionary without end
/// (found by /code-review: refused "construction is cyclic" where it loaded).
fn own_dictionary_of_unprovided_sort(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
    rung: DefaultRung,
    named_as_its_own: bool,
) -> Option<ResolutionResult> {
    let spec = kb.canonical_sort_sym(goal.spec_sort);
    let own = is_parameterless_dictionary_sort(kb, spec)
        || (named_as_its_own && sort_class(kb, spec) == SortClass::Dictionary);
    if !own || provides_rows_of_spec(kb, spec).next().is_some() {
        return None;
    }
    let refuse = |kb: &KnowledgeBase, hint: String| ResolutionResult::no_match(kb, goal, hint);
    if let Some(op) = crate::kb::op_requirements::operations_of_sort(kb, spec)
        .into_iter()
        .find(|&op| {
            !op_is_executable(kb, op)
                && !kb.has_clauses_under(op)
                && !kb.has_clauses_under(kb.canonical_sym(op))
        })
    {
        let spec_qn = kb.qualified_name_of(spec).to_string();
        return Some(refuse(
            kb,
            format!(
                "nothing provides `{spec_qn}`, and its operation `{}` has no body, host mapping \
                 or builtin to run: declare a sort that provides `{spec_qn}`, or give `{}` a body",
                kb.qualified_name_of(op),
                short_name_of(kb.qualified_name_of(op)),
            ),
        ));
    }
    if let Some(member) = first_rule_with_no_clause(kb, spec) {
        let spec_qn = kb.qualified_name_of(spec).to_string();
        let short = short_name_of(kb.qualified_name_of(member));
        return Some(refuse(
            kb,
            format!(
                "nothing provides `{spec_qn}`, and its rule `{}` has no clause to run: declare a \
                 sort that provides `{spec_qn}`, or write a clause of `{short}` in the sort that \
                 declares it",
                kb.qualified_name_of(member),
            ),
        ));
    }
    if is_parameterless_dictionary_sort(kb, spec) {
        return Some(ResolutionResult::Resolved(ResolvedRequiresNode::Leaf {
            impl_sort: spec,
            spec_sort: goal.spec_sort,
            bindings: SmallVec::new(),
        }));
    }
    let entries = provider_dict_entries(kb, spec, None).entries().to_vec();
    let mut sub_resolutions: Vec<ResolvedRequiresNode> = Vec::with_capacity(entries.len());
    for entry in entries {
        let at = slot_spec_at_bindings(kb, spec, &entry.spec, &goal.bindings);
        let sub_goal = at.and_then(|spec_at| {
            goal_from_requires_entry(
                kb,
                &RequiresEntry {
                    spec: spec_at,
                    ..entry.clone()
                },
            )
        });
        let Some(sub_goal) = sub_goal else {
            let wanted = render_requires_entry(kb, &entry);
            return Some(refuse(
                kb,
                format!("its own requirement `{wanted}` cannot be stated at these bindings"),
            ));
        };
        match resolve_inner(kb, &sub_goal, scope, stack, None, None, rung, &mut None) {
            ResolutionResult::Resolved(node) => sub_resolutions.push(node),
            failure => return Some(failure.forwarded()),
        }
    }
    Some(ResolutionResult::Resolved(if sub_resolutions.is_empty() {
        ResolvedRequiresNode::Leaf {
            impl_sort: spec,
            spec_sort: goal.spec_sort,
            bindings: goal.bindings.clone(),
        }
    } else {
        ResolvedRequiresNode::Conditional {
            impl_sort: spec,
            spec_sort: goal.spec_sort,
            bindings: goal.bindings.clone(),
            sub_resolutions: sub_resolutions.into(),
            labels: None,
        }
    }))
}

/// [`resolve`] with 058 §3.2's rung 2a explicitly enabled or withheld — see
/// [`DefaultRung`] for which goals may take a default and why the named-slot half may
/// not.
pub fn resolve_with_rung(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope,
    rung: DefaultRung,
) -> ResolutionResult {
    let mut stack = GoalStack::default();
    resolve_inner(kb, goal, scope, &mut stack, None, None, rung, &mut None)
}

/// WI-20260926-QPC89 — [`resolve_with_rung`] in an EMPTY scope: no caller frame, no
/// call-site σ, no selection, so a slot resolves by construction only. The scope of the
/// routes that hold argument values and no caller dictionary — a rule body's requirement
/// read ([`fetch_dictionary`]) and a bridged call's frame ([`resolve_bridge_requirements`]).
///
/// MEMOIZED FOR A GROUND GOAL ([`KnowledgeBase::empty_scope_resolve_cache`]): with nothing
/// in scope, the answer is read off the goal, the declarations and the provisions alone,
/// and every query of `cmp(1, 5, ?c)` asks `WeakOrd[T = Int64]` again. A goal is held only
/// where no binding — the carrier's arguments too — has a variable in it, which a later step
/// may still bind, and it is keyed by the structure its bindings spell, on whichever carrier
/// each rides ([`EmptyScopeKey`]): a guard's read builds its goal from the type its carrier
/// stands at, an occurrence as often as a term.
pub(crate) fn resolve_in_empty_scope(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    rung: DefaultRung,
) -> ResolutionResult {
    let scope = ResolutionScope {
        available_requires: &[],
        sigma: None,
        pin: None,
        sub_goal_requires: &[],
    };
    let bindings = || {
        goal.bindings
            .iter()
            .chain(goal.carrier.iter().flat_map(|c| c.args.iter()))
            .map(|(_, v)| v)
    };
    if !bindings().all(|v| type_is_ground(kb, v)) {
        return resolve_with_rung(kb, goal, &scope, rung);
    }
    // While a call that runs for an argument is typed ([`CALLS_FOR_AN_ARGUMENT`]) a provider
    // implements an operation through its providers too, so a verdict kept without the mark may
    // refuse what the call accepts, and one reached under it may accept what another refuses:
    // the memo is neither read nor written there.
    if typing_a_call_for_an_argument() {
        return resolve_with_rung(kb, goal, &scope, rung);
    }
    let key = EmptyScopeKey::of(kb, goal, rung);
    if let Some(hit) = kb.empty_scope_resolve_cache.borrow().get(&key) {
        return hit.clone();
    }
    let result = resolve_with_rung(kb, goal, &scope, rung);
    // A verdict reached while a type's `requires` are being asked depends on that path
    // ([`TYPES_UNDER_CHECK`]: a type met again is skipped or refused as growing), so it is not
    // kept for an ask from another path. One kept from an empty path holds on any.
    if TYPES_UNDER_CHECK.with(|path| path.borrow().is_empty()) {
        kb.empty_scope_resolve_cache
            .borrow_mut()
            .insert(key, result.clone());
    }
    result
}

/// What [`resolve_in_empty_scope`] holds a ground goal by: the goal's structure, each binding
/// read through the view ([`crate::kb::term_view::goal_fingerprint`]), so one type is one key
/// on every carrier.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct EmptyScopeKey {
    spec_sort: Symbol,
    bindings: Vec<(Symbol, crate::kb::term_view::GoalKey)>,
    carrier: Option<(Symbol, Vec<(Symbol, crate::kb::term_view::GoalKey)>)>,
    left_open: SmallVec<[Symbol; 2]>,
    rung: DefaultRung,
}

impl EmptyScopeKey {
    fn of(kb: &KnowledgeBase, goal: &SortGoal, rung: DefaultRung) -> Self {
        let empty = Substitution::new();
        let keyed = |pairs: &[(Symbol, Value)]| -> Vec<(Symbol, crate::kb::term_view::GoalKey)> {
            pairs
                .iter()
                .map(|(k, v)| (*k, crate::kb::term_view::goal_fingerprint(kb, v, &empty)))
                .collect()
        };
        EmptyScopeKey {
            spec_sort: goal.spec_sort,
            bindings: keyed(&goal.bindings),
            carrier: goal.carrier.as_ref().map(|c| (c.sort, keyed(&c.args))),
            left_open: goal.left_open.clone(),
            rung,
        }
    }
}

/// WI-20260918-CKD4J / WI-20260925-4ZZKZ — the first scope entry whose `requires` chain,
/// followed down, reaches an entry that covers `goal`: its frame index and the projection
/// path into its dictionary.
///
/// THE WALK IS `build_requires_tree`'s — the tree `closed_under_requires` gives the load
/// check its assumptions from — so the two cannot come to disagree about what a
/// requirement holds: the same order at every level (a spec's `direct_requires`, which IS
/// its dictionary chain, so an index is a slot), the same composition through each
/// entry's bindings, and the same PER-PATH cycle rule (a spec already on the path is still
/// an entry that may cover, it is only not expanded again). It is walked lazily,
/// breadth-first so a shallower path wins, and only into entries whose transitive
/// `requires` can reach the goal's spec at all — this runs for every sub-goal no direct
/// entry covered.
///
/// DEEPER THAN ONE HOP ONLY UNDER σ. Without a call-site σ, [`requires_entry_covers_goal`]
/// is the coarse wildcard cover, and following it down the whole chain would widen
/// WI-419's first-match hazard — `requires Ord[A]` forwarding `A`'s `Eq` for a goal at
/// another parameter — from one hop to every depth (found by /code-review). The σ-less
/// paths keep the one hop they had; every path that builds a dictionary a body reads, and
/// the load check, carries σ.
/// WI-20261013-50ZMN — the two entries of `scope` that both answer `goal` and are told
/// apart by their names alone ([`named_apart_at_one_goal`]), by those names. An entry
/// answers as [`resolve_inner`]'s lookups would take it: it covers the goal, or — for a
/// goal that is not the call's own — its chain holds one that does
/// ([`scope_chain_cover`]).
pub(super) fn scope_requirement_tie(
    kb: &mut KnowledgeBase,
    scope: &ResolutionScope,
    goal: &SortGoal,
    at_call_goal: bool,
) -> Option<(Symbol, Symbol)> {
    let sub_goal: &[RequiresEntry] = if at_call_goal { &[] } else { scope.sub_goal_requires };
    let entries: SmallVec<[&RequiresEntry; 4]> =
        scope.available_requires.iter().chain(sub_goal).collect();
    if !names_two_requirements(entries.iter().copied()) {
        return None;
    }
    for (n, a) in entries.iter().enumerate() {
        for b in &entries[n + 1..] {
            if !named_apart_at_one_goal(kb, a, b) {
                continue;
            }
            let answers = |kb: &mut KnowledgeBase, entry: &RequiresEntry| {
                (entry.required_sort == goal.spec_sort
                    && requires_entry_covers_goal(kb, entry, goal, scope.sigma))
                    || (!at_call_goal
                        && scope_chain_cover(
                            kb,
                            &ResolutionScope {
                                available_requires: std::slice::from_ref(entry),
                                sigma: scope.sigma,
                                pin: None,
                                sub_goal_requires: &[],
                            },
                            goal,
                        )
                        .is_some())
            };
            if answers(kb, a) && answers(kb, b) {
                return a.binder.zip(b.binder);
            }
        }
    }
    None
}

/// A read a frame slot answers that another parameter's slot answers too
/// ([`SupplySource::FromParam`]'s `contested`): refused, since the read names no parameter.
/// `twoOp[A](p: CBox[T = A], q: CBox[T = A]) = match q case cbox(a, b) -> WeakOrd.compare(a,
/// b)` compared `q`'s fields by `p`'s order.
///
/// UNDECIDED, not `NoMatch` (WI-20261204-HHHCD): two slots answer, so nothing is absent.
pub(super) fn contested_slot_refusal(
    kb: &KnowledgeBase,
    entry: &RequiresEntry,
    goal: &SortGoal,
) -> Option<ResolutionResult> {
    let SupplySource::FromParam {
        param,
        binder,
        contested: Some(other),
    } = entry.supply
    else {
        return None;
    };
    Some(ResolutionResult::undecided(
        kb,
        goal,
        format!(
            "the frame's slots for `{}`: {}",
            format_goal(kb, goal),
            contested_account(kb, param, binder, other)
        ),
    ))
}

pub(super) fn scope_chain_cover(
    kb: &mut KnowledgeBase,
    scope: &ResolutionScope,
    goal: &SortGoal,
) -> Option<(usize, SmallVec<[usize; 2]>)> {
    let max_depth = if scope.sigma.is_some() { usize::MAX } else { 1 };
    let mut reaches: HashMap<Symbol, bool> = HashMap::new();
    let mut can_reach = |kb: &KnowledgeBase, sort: Symbol| -> bool {
        *reaches
            .entry(sort)
            .or_insert_with(|| transitive_required_sorts(kb, sort).contains(&goal.spec_sort))
    };
    // A NODE MET BEFORE IS NOT READ AGAIN where nothing beneath it reads its path: the
    // composed requirement decides what it covers and what it holds, so a second path to it
    // finds nothing the first did not — and a lattice of specs each requiring the next two
    // has a path count exponential in its depth, which the walk paid in full on every miss
    // (MEASURED, WI-20260911-VNQTR: +1.7 ms a call at depth 8). Breadth first, the first
    // path met is the shallowest. Only where the sort is on no cycle: the per-path rule below
    // keeps a node on its own path from being expanded, so on a cycle two paths to one node
    // may expand it differently.
    let mut on_a_cycle: HashMap<Symbol, bool> = HashMap::new();
    let mut met: Vec<(Symbol, Value)> = Vec::new();
    // One frontier per depth, across every entry, so depth — not entry order — decides.
    let mut frontier: Vec<(usize, RequiresEntry, SmallVec<[usize; 2]>, Vec<Symbol>)> = Vec::new();
    for (i, entry) in scope
        .available_requires
        .iter()
        .chain(scope.sub_goal_requires.iter())
        .enumerate()
    {
        if can_reach(kb, entry.required_sort) {
            frontier.push((i, entry.clone(), SmallVec::new(), vec![entry.required_sort]));
        }
    }
    let mut depth = 0;
    while !frontier.is_empty() && depth < max_depth {
        depth += 1;
        let mut next = Vec::new();
        for (i, entry, path, on_path) in frontier {
            let chain = direct_requires_chain_rc(kb, entry.required_sort);
            let map = build_child_subst_map(kb, &entry);
            for (k, sub) in chain.iter().enumerate() {
                let is_goal_spec = sub.required_sort == goal.spec_sort;
                // `build_requires_tree`'s rule: a node on the path keeps its place (it may
                // cover) and has no children.
                let expand = !on_path.contains(&sub.required_sort) && can_reach(kb, sub.required_sort);
                if !is_goal_spec && !expand {
                    continue;
                }
                let composed = RequiresEntry {
                    required_sort: sub.required_sort,
                    spec: substitute_in_spec(kb, &sub.spec, &map),
                    supply: sub.supply,
                    binder: sub.binder,
                };
                let cyclic = *on_a_cycle.entry(composed.required_sort).or_insert_with(|| {
                    transitive_required_sorts(kb, composed.required_sort)
                        .contains(&composed.required_sort)
                });
                if !cyclic {
                    if met.iter().any(|(sort, spec)| {
                        *sort == composed.required_sort
                            && views_structurally_equal(kb, spec, &composed.spec)
                    }) {
                        continue;
                    }
                    met.push((composed.required_sort, composed.spec.clone()));
                }
                let mut sub_path = path.clone();
                sub_path.push(k);
                if is_goal_spec && requires_entry_covers_goal(kb, &composed, goal, scope.sigma) {
                    return Some((i, sub_path));
                }
                if expand {
                    let mut sub_on_path = on_path.clone();
                    sub_on_path.push(composed.required_sort);
                    next.push((i, composed, sub_path, sub_on_path));
                }
            }
        }
        frontier = next;
    }
    None
}

/// WI-20260925-4ZZKZ — [`resolve`] for a goal that is a slot of `provider`'s OWN
/// dictionary, so WI-857's LOCALITY applies to it exactly as to any sub-goal of that
/// dictionary: a candidate the provider itself supplies wins. A provision's load check
/// asks this ([`check_provider_requires`]): its goals ARE the spec half of the dictionary
/// the provision builds.
///
/// With the failure, WHERE it happened once a provider was chosen ([`TopFailure`]), so
/// the check classifies the resolution that failed instead of re-deriving it.
pub(super) fn resolve_within_provider(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope,
    provider: Symbol,
) -> (ResolutionResult, Option<TopFailure>) {
    let mut stack = GoalStack::default();
    let local = LocalProvider {
        sort: provider,
        slots: &[],
        source: SlotPinSource::Bracket,
        impl_subst: &[],
    };
    let mut report = None;
    let result = resolve_inner(
        kb,
        goal,
        scope,
        &mut stack,
        Some(local),
        None,
        DefaultRung::Consult,
        &mut report,
    );
    (result, report)
}

/// WI-20260925-4ZZKZ — where the goal a resolution was ASKED failed, once a provider had
/// been chosen for it. Recorded by the top frame only (the goal the caller made), which is
/// the one frame that knows which of the chosen provider's sub-goals failed; the failure
/// itself is forwarded verbatim from wherever below it happened.
pub(super) struct TopFailure {
    /// The provider the resolver chose for the goal; at [`FailedAt::OfType`], the sort whose
    /// requirement failed.
    pub(super) provider: Symbol,
    pub(super) at: FailedAt,
}

pub(super) enum FailedAt {
    /// A sub-goal of the chosen provider's dictionary did not resolve: the goal as
    /// instantiated, and whether it is in the PROVIDER half (the provision's own
    /// conditions and its carrier's `requires`) or the SPEC half (the spec's contract).
    Slot { goal: SortGoal, provider_half: bool },
    /// The chosen provider cannot serve the goal at all here — a named slot its carrier's
    /// type leaves erased, untied or unwritten; the failure's hint says which.
    Refused,
    /// The provision holds through one of several alternative clauses (066 §7), and none
    /// held.
    Alternatives,
    /// The chosen provider is a sort with abstract values providing the goal's spec for its
    /// own carriers, so the goal is the carrier's own instance of that sort
    /// ([`carrier_own_instance_goal`]), and that goal failed: a call's failure there is one of
    /// that sort's member's calls.
    AtCarrier,
    /// A provision holds, and a type the goal names has a `requires` no provider answers
    /// ([`unmet_requirement_of_a_named_type`]): `goal` is that requirement, at the type's
    /// arguments, and the [`TopFailure`]'s `provider` is the type's sort.
    OfType { goal: SortGoal },
}

/// WI-857's LOCALITY provider — the provider whose dictionary a sub-goal fills — AS THE
/// INSTANCE IT WAS SELECTED AS.
///
/// WI-20260925-4ZZKZ — a witness chosen with its named slots bound (`LexFst[OA = Rev]`,
/// or `ByInner[OI = ByLength]` read off a carrier's type) is ONE instance, and locality
/// hands a sub-goal the witness itself provides to that witness's own provision. That
/// provision is the SAME instance, so its named slots are the ones already bound — not
/// fresh ones for the search to answer. Without them the SPEC half re-asked the slot
/// with nothing written (`Ord[Duo]`'s `PartialOrd[Duo]` slot, back at `LexFst`, asking
/// `OA: Ord[Int64]` again) and tied among every ordering in scope: a dictionary built
/// with a hole, for a program that runs (MEASURED — the wi870 / wi456 rows, ~70 slots).
///
/// Inherited only where the sub-goal's provision instantiates the witness at the SAME
/// parameters (`impl_subst`): a slot's selection is for the slot at those arguments, and
/// a provision of the witness at other ones is another instance, left to its own search.
#[derive(Clone, Copy)]
pub(super) struct LocalProvider<'s> {
    pub(super) sort: Symbol,
    /// The enclosing level's own written slots (a bracket value's or a carrier's).
    slots: &'s [SlotSelection],
    source: SlotPinSource,
    impl_subst: &'s [(Symbol, Value)],
}

impl<'s> LocalProvider<'s> {
    /// The slots a sub-goal's chosen provision inherits: the enclosing instance's, when
    /// the choice IS that instance.
    fn slots_for(
        &self,
        kb: &KnowledgeBase,
        chosen: Symbol,
        chosen_subst: &[(Symbol, Value)],
    ) -> Option<(&'s [SlotSelection], SlotPinSource)> {
        // Nothing to inherit is the overwhelmingly common case; ask it first.
        if self.slots.is_empty() {
            return None;
        }
        let same_instance = same_sort_canonical(kb, chosen, self.sort)
            && chosen_subst.len() == self.impl_subst.len()
            && chosen_subst.iter().all(|(p, v)| {
                // By qualified name as well: one parameter can be interned twice.
                self.impl_subst.iter().any(|(q, w)| {
                    (p == q || kb.qualified_name_of(*p) == kb.qualified_name_of(*q))
                        && values_structurally_equal(kb, v, w)
                })
            });
        same_instance.then_some((self.slots, self.source))
    }
}

/// Proposal 071 §1.6, 077 S3b (one `TypeValue`) — THE `TypeValue` OF AN OPEN SLOT IS BUILT, NOT
/// SEARCHED FOR. At an open slot ([`KnowledgeBase::pattern_slot`], the type not known) — a
/// boundary's, as a whole type (`?` over a bare `Error`) or a part of one (`Boom` over two
/// `Boom` labels), and a type nothing says where its `TypeValue` is needed — `TypeValue[T = ?]`
/// is answered by a dictionary whose type is the open slot, `impl` the slot's name. Wherever it
/// is asked: a caught payload raised again (`Error.raise(e)` over `e: Boom[Reason = ?]`) carries
/// `Boom[Reason = ?]`, which a boundary at `Boom[Reason = String]` does not admit
/// (`one-tv/reraise`). Until `TypePattern` went it was answered only beneath a `TypePattern`
/// goal. No instance search could answer it: an open slot written as a variable matches every
/// instance.
fn open_slot_type_value(kb: &mut KnowledgeBase, goal: &SortGoal) -> Option<ResolutionResult> {
    let [(_, t)] = goal.bindings.as_slice() else {
        return None;
    };
    if !is_pattern_slot(kb, t) {
        return None;
    }
    let type_value = type_value_spec_sym(kb)?;
    if !same_sort_canonical(kb, goal.spec_sort, type_value) {
        return None;
    }
    Some(ResolutionResult::Resolved(ResolvedRequiresNode::Leaf {
        impl_sort: kb.pattern_slot_name(),
        spec_sort: goal.spec_sort,
        bindings: SmallVec::new(),
    }))
}

/// Proposal 074 stage 8 (§6, H5; decided with the user 2026-11-13) — `TypeValue` AT A PARAMETER
/// A TYPE LEAVES UNWRITTEN is answered, not searched for: beneath the goal of a sort's derived
/// instance, its condition at a parameter the type does not write (`Option`'s `T` in
/// `TypeValue[T = Option]`, `Pair`'s `B` in `[T = Pair[A = Int64]]`) or one inference left free
/// (`tyOf(none)`'s `Option[T = ?]`) is a dictionary whose `type_value()` leaves the parameter
/// unwritten ([`KnowledgeBase::type_value_unwritten`]), so the type is the constructor read as
/// a value, `Option`. Only beneath a `TypeValue` goal: a rigid parameter is the caller's to hand
/// (`requires TypeValue[…]`), an open slot is the type not known (`open_slot_type_value`), and
/// no other spec answers at an open slot —
/// `Additive` at a free or unwritten slot stays refused. MEASURED before:
/// `TypeValue.type_value[T = Option]()` refused, "unresolved: TypeValue[T = Option.T]".
fn unwritten_parameter_of_a_type(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    stack: &[SortGoal],
) -> Option<ResolutionResult> {
    let [(_, t)] = goal.bindings.as_slice() else {
        return None;
    };
    // 077 S3b.6b++ — `SortDomain` at a parameter a type leaves unwritten is answered so too,
    // beneath a goal of its own spec ([`sort_domain_instance`]): `SortDomain[T = HK[F = Option]]` holds `Option`'s provider,
    // its `T` unwritten, and the type read off it is `Option` (decided with the user 2026-12-13,
    // "Hold F's provider").
    // Proposal 077.1 — of either spec of a domain, beneath a goal of either: a `SortDomain`
    // goal's first part is the `SortDomainFill` of the same type.
    let type_value = type_value_spec_sym(kb)?;
    let of_type_value = same_sort_canonical(kb, goal.spec_sort, type_value);
    if !of_type_value && !is_domain_spec(kb, goal.spec_sort) {
        return None;
    }
    // The sort whose derived instance asks: the goal beneath which this one is its condition.
    let parent = stack.last().filter(|g| match of_type_value {
        true => same_sort_canonical(kb, g.spec_sort, type_value),
        false => is_domain_spec(kb, g.spec_sort),
    })?;
    let [(_, of)] = parent.bindings.as_slice() else {
        return None;
    };
    let sort = match extract_type(kb, of) {
        TypeExtractor::SortRef(s) | TypeExtractor::Parameterized { base: s, .. } => s,
        _ => return None,
    };
    let open = match extract_type(kb, t) {
        // A variable inference left free, no parameter's own variable. (An open slot is a
        // rigid, the type not known, read by `open_slot_type_value`.)
        TypeExtractor::FlexVar { .. } => kb
            .value_global_var(t)
            .is_none_or(|vid| kb.type_param_of_canonical_var(vid).is_none()),
        // That sort's own parameter, the type not writing it — not a parameter of the caller's,
        // which a clause spells the same way and only a `requires` hands (found by the census:
        // `variant[C](w: Wrap.wrap[V = C]) = tyOf(w)` loaded).
        TypeExtractor::SortRef(p) => {
            let short = short_name_of(kb.local_name_of(p)).to_string();
            kb.type_param_sym_of(sort, &short)
                .is_some_and(|q| kb.canonical_sym(q) == kb.canonical_sym(p))
        }
        _ => false,
    };
    if !open {
        return None;
    }
    Some(ResolutionResult::Resolved(ResolvedRequiresNode::Leaf {
        impl_sort: kb.type_value_unwritten(),
        spec_sort: goal.spec_sort,
        bindings: SmallVec::new(),
    }))
}

/// Proposal 077 S3b.6b++ — `SortDomain` AT A VALUE written in a type's bracket (`SortDomain[T = 3]`,
/// beneath `Vec[T = Int64, N = 3]`'s; the value rides as a type, `Denoted`) is answered, not
/// searched for: by the value's one-value provider (decided with the user 2026-12-13, "One-value
/// provider"; [`KnowledgeBase::one_value_provider`]), whose `at` is that type
/// (`call_class::dictionary_application_view`). No provision row stands for a value.
fn one_value_instance(kb: &mut KnowledgeBase, goal: &SortGoal) -> Option<ResolutionResult> {
    let [(_, t)] = goal.bindings.as_slice() else {
        return None;
    };
    // Of either spec of a domain (proposal 077.1): the one-value provider answers both.
    if !is_domain_spec(kb, goal.spec_sort) || !is_denoted_type(kb, t) {
        return None;
    }
    Some(ResolutionResult::Resolved(ResolvedRequiresNode::Leaf {
        impl_sort: kb.one_value_provider(),
        spec_sort: goal.spec_sort,
        bindings: goal.bindings.clone(),
    }))
}

/// The specs a tuple provides, each derived from its components' (proposal 004's extension).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum TupleSpec {
    PartialEq,
    Eq,
    Hash,
    TypeValue,
    SortDomain,
}

/// A goal of a spec a tuple provides ([`TupleSpec`]) at a tuple type: the spec and the tuple's
/// components, in the type's order, which [`tuple_instance`] answers it from. No provision row
/// stands for a tuple.
pub(super) fn tuple_instance_goal(kb: &KnowledgeBase, goal: &SortGoal) -> Option<(TupleSpec, Vec<(Symbol, Value)>)> {
    let spec = tuple_spec_of(kb, goal.spec_sort)?;
    let [(_, ty)] = goal.bindings.as_slice() else {
        return None;
    };
    Some((spec, schema_fields(kb, ty)?))
}

/// Is `spec` one a tuple provides where each of its components does ([`TupleSpec`])?
pub(super) fn tuple_spec_of(kb: &KnowledgeBase, spec: Symbol) -> Option<TupleSpec> {
    // The name first: this is asked of every goal resolved.
    let (tuple_spec, name) = match kb.local_name_of(spec) {
        "PartialEq" => (TupleSpec::PartialEq, "anthill.prelude.PartialEq"),
        "Eq" => (TupleSpec::Eq, "anthill.prelude.Eq"),
        "Hash" => (TupleSpec::Hash, "anthill.prelude.Hash"),
        "TypeValue" => (TupleSpec::TypeValue, "anthill.reflect.TypeValue"),
        "SortDomain" => (TupleSpec::SortDomain, SORT_DOMAIN_SPEC),
        // Proposal 077.1 — a tuple provides `SortDomainFill` as it provides `SortDomain`: one
        // part per component, each of the spec asked.
        "SortDomainFill" => (TupleSpec::SortDomain, SORT_DOMAIN_FILL_SPEC),
        _ => return None,
    };
    kb.try_resolve_symbol(name)
        .is_some_and(|s| kb.canonical_sort_sym(s) == kb.canonical_sort_sym(spec))
        .then_some(tuple_spec)
}

/// The instance of a spec a tuple provides at a tuple type, built from its components'
/// instances: `NamedTuple`'s, whose dictionary holds one sub-dictionary per component.
/// `PartialEq`'s and `Eq`'s list them in [`KnowledgeBase::tuple_component_order`], the order
/// their member compares in; `TypeValue`'s in the type's own order, beside the labels, which
/// its answer is read from; `SortDomain`'s so too, beside the labels its fill builds the tuple
/// with. `None` for any other goal; the failure of a component's goal is the tuple's.
fn tuple_instance(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
    rung: DefaultRung,
) -> Option<ResolutionResult> {
    let named_tuple = kb.named_tuple_sort()?;
    let (tuple_spec, fields) = tuple_instance_goal(kb, goal)?;
    if stack.meets(kb, goal) {
        let mut path: Vec<String> = stack.iter().map(|g| format_goal(kb, g)).collect();
        path.push(format_goal(kb, goal));
        return Some(ResolutionResult::Cyclic {
            path,
            spec: goal.spec_sort,
            forwarded: false,
        });
    }
    // `TypeValue` and `SortDomain` hold one instance of their own spec per component, in the
    // type's order, and the labels.
    let labelled_component_spec = match tuple_spec {
        TupleSpec::TypeValue | TupleSpec::SortDomain => Some(goal.spec_sort),
        _ => None,
    };
    if let Some(component_spec) = labelled_component_spec {
        stack.push(goal.clone());
        let resolved =
            labelled_tuple_instance(kb, goal, named_tuple, component_spec, &fields, scope, stack, rung);
        stack.pop();
        return Some(resolved);
    }
    // A PROVISION WRITTEN AT THIS TUPLE TYPE ANSWERS in place of the derived instance, as a
    // sort's written equality does in place of its derived one: `W provides PartialEq[T =
    // (Int64, String)]` is the instance at `(Int64, String)`, where it loaded and was never
    // read. `NamedTuple`'s own row, which the derived member is entered by, is none.
    let partial_eq = kb.try_resolve_symbol("anthill.prelude.PartialEq")?;
    let ty = goal.bindings.first().map(|(_, t)| t.clone())?;
    if written_at_tuple(kb, goal, scope) {
        return None;
    }
    // A tuple's `Hash` is laid out as every `Hash` dictionary is, its chain's `Eq` slot first —
    // here the tuple's own — and then holds its components' `Hash` instances, in the order its
    // `eq` compares them, as one labelled dictionary: the labels its member reads each value's
    // component by, one per component instance.
    if tuple_spec == TupleSpec::Hash {
        let eq = kb.try_resolve_symbol("anthill.prelude.Eq")?;
        let chain = direct_requires(kb, goal.spec_sort);
        if !matches!(chain.as_slice(), [slot] if kb.canonical_sort_sym(slot.required_sort) == kb.canonical_sort_sym(eq))
        {
            return Some(tuple_chain_refusal(kb, goal, eq, chain.len()));
        }
        let Some(at_eq) = spec_goal_at(kb, eq, &ty) else {
            return Some(component_goal_unbuilt(kb, goal, eq, &ty));
        };
        let fields = kb.tuple_type_components(fields);
        stack.push(goal.clone());
        let eq_node = match resolve_inner(kb, &at_eq, scope, stack, None, None, rung, &mut None) {
            ResolutionResult::Resolved(node) => node,
            failure => {
                stack.pop();
                return Some(failure);
            }
        };
        let mut sub_resolutions = Vec::with_capacity(fields.len());
        for (_, component) in &fields {
            let Some(sub) = spec_goal_at(kb, goal.spec_sort, component) else {
                stack.pop();
                return Some(component_goal_unbuilt(kb, goal, goal.spec_sort, component));
            };
            match resolve_inner(kb, &sub, scope, stack, None, None, rung, &mut None) {
                ResolutionResult::Resolved(node) => sub_resolutions.push(node),
                failure => {
                    stack.pop();
                    return Some(failure);
                }
            }
        }
        stack.pop();
        kb.intern_positional_labels(fields.len());
        let components = ResolvedRequiresNode::Conditional {
            impl_sort: named_tuple,
            spec_sort: goal.spec_sort,
            bindings: goal.bindings.clone(),
            sub_resolutions: sub_resolutions.into(),
            labels: Some(fields.iter().map(|(label, _)| *label).collect()),
        };
        return Some(ResolutionResult::Resolved(ResolvedRequiresNode::Conditional {
            impl_sort: named_tuple,
            spec_sort: goal.spec_sort,
            bindings: goal.bindings.clone(),
            sub_resolutions: Rc::from([eq_node, components]),
            labels: None,
        }));
    }
    // The derived `Eq` is laid out over the tuple's derived `PartialEq`, so it stands only where
    // that does: under a written `PartialEq` the law is the writer's to state.
    if tuple_spec == TupleSpec::Eq {
        if let Some(at_partial) = spec_goal_at(kb, partial_eq, &ty) {
            if written_at_tuple(kb, &at_partial, scope) {
                return Some(ResolutionResult::no_match(
                    kb,
                    goal,
                    format!(
                        "the tuple's `PartialEq` is a written provision, {}, so its `Eq` is not \
                         derived: write `provides anthill.prelude.Eq[…]` at the tuple beside it",
                        format_goal(kb, &at_partial)
                    ),
                ));
            }
        }
    }
    let fields = kb.tuple_type_components(fields);
    // The tuple's `PartialEq` instance holds its components' `PartialEq` dictionaries, the ones
    // its member reads, and their labels, by which the member reads each value's component: a
    // value may be wider than its type, or list its labels in another order (`<:` by width and
    // permutation, kernel-language §4.5). Its `Eq` instance holds where each component's `Eq`
    // does, and is laid out as every `Eq` dictionary is: its chain's `PartialEq` slot, which
    // here is the tuple's own.
    let labels: Rc<[Symbol]> = fields.iter().map(|(label, _)| *label).collect();
    let asks_eq = kb.canonical_sort_sym(goal.spec_sort) != kb.canonical_sort_sym(partial_eq);
    let mut specs: SmallVec<[Symbol; 2]> = smallvec::smallvec![partial_eq];
    if asks_eq {
        specs.insert(0, goal.spec_sort);
    }
    stack.push(goal.clone());
    let mut sub_resolutions = Vec::with_capacity(fields.len());
    for (_, component) in fields {
        for &spec in &specs {
            // Each goal binds its own spec's parameter (`Eq`'s `T` is not `PartialEq`'s).
            let Some(sub) = spec_goal_at(kb, spec, &component) else {
                stack.pop();
                return Some(component_goal_unbuilt(kb, goal, spec, &component));
            };
            match resolve_inner(kb, &sub, scope, stack, None, None, rung, &mut None) {
                ResolutionResult::Resolved(node) if spec == partial_eq => sub_resolutions.push(node),
                ResolutionResult::Resolved(_) => {}
                failure => {
                    stack.pop();
                    return Some(failure);
                }
            }
        }
    }
    stack.pop();
    // The labels' tuple is viewed by `_N` keys (`term_view::labels_of_view`).
    kb.intern_positional_labels(labels.len());
    let partial = ResolvedRequiresNode::Conditional {
        impl_sort: named_tuple,
        spec_sort: partial_eq,
        bindings: spec_goal_at(kb, partial_eq, &ty)?.bindings,
        sub_resolutions: sub_resolutions.into(),
        labels: Some(labels),
    };
    if !asks_eq {
        return Some(ResolutionResult::Resolved(partial));
    }
    let chain = direct_requires(kb, goal.spec_sort);
    if !matches!(chain.as_slice(), [slot] if kb.canonical_sort_sym(slot.required_sort) == kb.canonical_sort_sym(partial_eq))
    {
        return Some(tuple_chain_refusal(kb, goal, partial_eq, chain.len()));
    }
    Some(ResolutionResult::Resolved(ResolvedRequiresNode::Conditional {
        impl_sort: named_tuple,
        spec_sort: goal.spec_sort,
        bindings: goal.bindings.clone(),
        sub_resolutions: Rc::from([partial]),
        labels: None,
    }))
}

/// The instance of `goal`'s spec at a tuple whose components are `fields`, holding one
/// instance of `component_spec` per component, in the type's order, and the tuple's labels: a
/// tuple's `TypeValue` and its `SortDomain`, each holding its components' own.
/// The caller holds `goal` on `stack`.
#[allow(clippy::too_many_arguments)]
fn labelled_tuple_instance(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    named_tuple: Symbol,
    component_spec: Symbol,
    fields: &[(Symbol, Value)],
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
    rung: DefaultRung,
) -> ResolutionResult {
    let mut sub_resolutions = Vec::with_capacity(fields.len());
    for (_, component) in fields {
        let Some(sub) = spec_goal_at(kb, component_spec, component) else {
            return component_goal_unbuilt(kb, goal, component_spec, component);
        };
        match resolve_inner(kb, &sub, scope, stack, None, None, rung, &mut None) {
            ResolutionResult::Resolved(node) => sub_resolutions.push(node),
            failure => return failure,
        }
    }
    // The labels' tuple is viewed by `_N` keys (`term_view::labels_of_view`).
    kb.intern_positional_labels(fields.len());
    let components = ResolvedRequiresNode::Conditional {
        impl_sort: named_tuple,
        spec_sort: goal.spec_sort,
        bindings: goal.bindings.clone(),
        sub_resolutions: sub_resolutions.into(),
        labels: Some(fields.iter().map(|(label, _)| *label).collect()),
    };
    // Proposal 077.1 — `SortDomain`'s own chain first, the tuple's `SortDomainFill`, and the
    // labelled dictionary of the components after it (`relation::tuple_domain_dictionary_term`,
    // the layout a route from the type builds), as `Hash`'s above.
    let mut subs = match domain_chain_nodes(kb, goal, scope, stack, rung) {
        Ok(subs) => subs,
        Err(failure) => return failure,
    };
    if subs.is_empty() {
        return ResolutionResult::Resolved(components);
    }
    subs.push(components);
    ResolutionResult::Resolved(ResolvedRequiresNode::Conditional {
        impl_sort: named_tuple,
        spec_sort: goal.spec_sort,
        bindings: goal.bindings.clone(),
        sub_resolutions: subs.into(),
        labels: None,
    })
}

/// Proposal 077.1 — what the chain of `goal`'s spec puts first in a dictionary of it at a tuple
/// or at an effect row ([`relation::domain_chain_slots`]'s, found as goals are): the type's
/// `SortDomainFill` for a goal of `SortDomain`, and nothing for any other spec.
fn domain_chain_nodes(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
    rung: DefaultRung,
) -> Result<Vec<ResolvedRequiresNode>, ResolutionResult> {
    use crate::kb::fill_derive::DomainMember;
    let slots = match DomainMember::of_spec(kb, goal.spec_sort) {
        Some(member) => domain_spec_half(kb, member),
        None => 0,
    };
    let (Some(fill_spec), [(_, ty)], 1..) = (DomainMember::Fill.spec(kb), goal.bindings.as_slice(), slots) else {
        return Ok(Vec::new());
    };
    let ty = ty.clone();
    let Some(at_fill) = spec_goal_at(kb, fill_spec, &ty) else {
        return Err(component_goal_unbuilt(kb, goal, fill_spec, &ty));
    };
    match resolve_inner(kb, &at_fill, scope, stack, None, None, rung, &mut None) {
        ResolutionResult::Resolved(node) => Ok(vec![node; slots]),
        failure => Err(failure),
    }
}

/// 077 S3b step 6b — `TypeValue` at an effect row: a closed row names one type, and its instance
/// holds one sub-dictionary per label, in the row's canonical order, under the row's own head
/// (`TypeExtractor.EffectsRows`), which [`type_of_type_value_dictionary`] reads back as that row.
/// `{}` holds none. No provision row stands for a row, so without this one the search answered
/// `TypeValue[T = {}]` with `Nothing`'s instance, the bottom type being compatible with the empty
/// row, and `Function[A = Int64, B = Int64, E = {}]`'s `TypeValue` answered `E = Nothing`; and it
/// answered `TypeValue[T = {Error}]` with none (MEASURED). A row with an open tail or a lacks
/// label names no one type, and is refused. `None` for any other goal.
fn row_type_value_instance(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
    rung: DefaultRung,
) -> Option<ResolutionResult> {
    // 077 S3b.6b++ — and `SortDomain`, a closed row's provider holding one provider per label
    // (`relation::sort_domain_route`), which `Function`'s holds at its `E`.
    let type_value = kb.try_resolve_symbol("anthill.reflect.TypeValue")?;
    let spec = kb.canonical_sort_sym(goal.spec_sort);
    if spec != kb.canonical_sort_sym(type_value) && !is_domain_spec(kb, spec) {
        return None;
    }
    let [(_, ty)] = goal.bindings.as_slice() else {
        return None;
    };
    if !matches!(type_head(kb, ty), TypeHead::EffectsRows) {
        return None;
    }
    let rows = kb.try_resolve_symbol("anthill.prelude.TypeExtractor.EffectsRows")?;
    let refused = |kb: &KnowledgeBase, why: &str| ResolutionResult::no_match(
        kb,
        goal,
        why.to_string(),
    );
    let ty = ty.clone();
    let Some((present, tails, absent)) = decompose_effect_row_raw(kb, &Substitution::new(), &ty) else {
        return Some(refused(kb, "the effect row is not one the typer reads"));
    };
    if !tails.is_empty() || !absent.is_empty() {
        let why = format!(
            "an effect row with an open tail or a lacks label names no one type, so it has no \
             `{}`",
            kb.local_name_of(goal.spec_sort),
        );
        return Some(refused(kb, &why));
    }
    let mut sub_resolutions = match domain_chain_nodes(kb, goal, scope, stack, rung) {
        Ok(subs) => subs,
        Err(failure) => return Some(failure),
    };
    for label in &present {
        let Some(sub) = spec_goal_at(kb, goal.spec_sort, label) else {
            return Some(component_goal_unbuilt(kb, goal, goal.spec_sort, label));
        };
        match resolve_inner(kb, &sub, scope, stack, None, None, rung, &mut None) {
            ResolutionResult::Resolved(node) => sub_resolutions.push(node),
            failure => return Some(failure),
        }
    }
    Some(ResolutionResult::Resolved(ResolvedRequiresNode::Conditional {
        impl_sort: rows,
        spec_sort: goal.spec_sort,
        bindings: goal.bindings.clone(),
        sub_resolutions: sub_resolutions.into(),
        labels: None,
    }))
}

/// Proposal 077 S3b, the step after 6b++ (decided with the user 2026-12-15, "Next step, with
/// search") — `TypeValue` AT A SORT'S TYPE IS MADE FROM THE TYPE, here, where a call needs it:
/// the sort, holding one provider per type parameter in declaration order — `TypeValue` at what
/// the type binds there, found as any goal is, or the unwritten parameter's evidence
/// ([`KnowledgeBase::type_value_unwritten`]) where it binds nothing. An arrow is the `Function`
/// application it is (kernel-language §4.4). Nothing the sort `requires` is part of it: "For each
/// type we can generate TypeValue. That's all" (the user, 2026-12-15); `TypeValue` is no provision.
/// So every sort has one, a spec too — `Shape` under `Circle provides Shape` — and none may be
/// written (`type_value_derive`).
///
/// MEASURED before (the loader stored `S provides TypeValue[T = S] :- TypeValue[T = p]…` per sort,
/// carrying `S`'s own `requires`, and skipped every sort a provision names as a spec): under one
/// search `TypeValue.type_value[T = Cat]()` over `Cat requires Animal` answered `Animal`, the
/// fact of `Cat` failing on its `requires` and `Animal`'s answering in its place, and `Shape`
/// had none once `ShapeProvider provides Shape` was written. A type parameter, the caller's or a
/// sort's own, is answered by a requirement in scope or beneath its sort's goal, not here.
/// `None` for any other goal.
fn sort_type_value_instance(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
    rung: DefaultRung,
    report: &mut Option<TopFailure>,
) -> Option<ResolutionResult> {
    let (sort, ty) = type_value_sort_of(kb, goal)?;
    let at_call_goal = stack.is_empty();
    if stack.meets(kb, goal) {
        let mut path: Vec<String> = stack.iter().map(|g| format_goal(kb, g)).collect();
        path.push(format_goal(kb, goal));
        return Some(ResolutionResult::Cyclic {
            path,
            spec: goal.spec_sort,
            forwarded: false,
        });
    }
    let params: Vec<Symbol> = kb.type_param_syms_of(sort).to_vec();
    stack.push(goal.clone());
    let mut sub_resolutions = Vec::with_capacity(params.len());
    for p in params {
        let arg = ty.named_field(kb, kb.local_name_of(p)).map(|a| a.to_value());
        let node = match arg {
            None => ResolvedRequiresNode::Leaf {
                impl_sort: kb.type_value_unwritten(),
                spec_sort: goal.spec_sort,
                bindings: SmallVec::new(),
            },
            Some(arg) => {
                // `spec_goal_at` builds none only where the spec names no parameter to bind,
                // which a loaded `TypeValue` always does (`T`): a refusal that says so, not the
                // tuple's, which speaks of components.
                let Some(sub) = spec_goal_at(kb, goal.spec_sort, &arg) else {
                    stack.pop();
                    return Some(ResolutionResult::no_match(
                        kb,
                        goal,
                        format!(
                            "a sort's `{0}` is made from its type arguments', and no goal of `{0}` \
                             can be built at its argument `{1} = {2}`: `{0}` names no parameter",
                            kb.qualified_name_of(goal.spec_sort),
                            kb.local_name_of(p),
                            format_value_for_goal(kb, &arg),
                        ),
                    ));
                };
                match resolve_inner(kb, &sub, scope, stack, None, None, rung, &mut None) {
                    ResolutionResult::Resolved(node) => node,
                    failure => {
                        stack.pop();
                        // The sort is the provider the goal chose, and the part's goal is where it
                        // failed: a refusal names the part (`TypeValue[T = Term]` beneath
                        // `Option[T = (Term) -> Int64]`), as the stored row's condition did. Told
                        // nothing, it said only that nothing provides the whole type (MEASURED:
                        // `wi_n31xx …a_provision_contract_at_no_type_value_names_no_row` fails).
                        if at_call_goal {
                            *report = Some(TopFailure {
                                provider: sort,
                                at: FailedAt::Slot { goal: sub, provider_half: true },
                            });
                        }
                        return Some(failure);
                    }
                }
            }
        };
        sub_resolutions.push(node);
    }
    stack.pop();
    Some(ResolutionResult::Resolved(ResolvedRequiresNode::Conditional {
        impl_sort: sort,
        spec_sort: goal.spec_sort,
        bindings: goal.bindings.clone(),
        sub_resolutions: sub_resolutions.into(),
        labels: None,
    }))
}

/// The sort a `SortDomain` goal asks at, and the reason the derivation recorded for giving it no
/// domain ([`KnowledgeBase::sort_domain_decline_reason`]); `None` for another spec, a binding
/// that names no sort, or a sort that was not declined.
fn declined_domain_of<'k>(kb: &'k KnowledgeBase, goal: &SortGoal) -> Option<(Symbol, &'k str)> {
    if !is_domain_spec(kb, goal.spec_sort) {
        return None;
    }
    let [(_, written)] = goal.bindings.as_slice() else {
        return None;
    };
    let sort = match extract_type(kb, written) {
        TypeExtractor::SortRef(s) | TypeExtractor::Parameterized { base: s, .. } => s,
        _ => return None,
    };
    Some((sort, kb.sort_domain_decline_reason(sort)?))
}

/// The sort whose `SortDomain` `goal` asks, with the type it asks it at, where
/// [`sort_domain_instance`] makes it ([`domain_made_at_the_call`]): a goal at a sort's type, an
/// arrow read as its `Function` application (kernel-language §4.4), `Nothing` as its sort. `None`
/// for any other goal — a type parameter's, which has no domain of its own, and a sort's that
/// writes its domain, which a provision answers.
fn domain_sort_of(kb: &KnowledgeBase, goal: &SortGoal) -> Option<(Symbol, Value)> {
    if !is_domain_spec(kb, goal.spec_sort) {
        return None;
    }
    let [(_, written)] = goal.bindings.as_slice() else {
        return None;
    };
    let ty = super::type_pattern::arrow_as_function(kb, written).unwrap_or_else(|| written.clone());
    let sort = match extract_type(kb, &ty) {
        TypeExtractor::SortRef(s) | TypeExtractor::Parameterized { base: s, .. } => s,
        TypeExtractor::Nothing => kb.try_resolve_symbol("anthill.prelude.Nothing")?,
        _ => return None,
    };
    domain_made_at_the_call(kb, sort, goal.spec_sort).then_some((sort, ty))
}

/// 077 S3b, the `SortDomain` step (decided with the user 2026-12-16, "One domain per sort") — a
/// sort's `SortDomain` IS MADE AT THE CALL, here, where a call needs it and the sort writes no
/// provision of it ([`domain_made_at_the_call`]): the sort, holding what its
/// dictionary lays out — `SortDomain`'s own chain, the sort's `requires`, then the `SortDomain` of
/// each parameter its domain reads ([`made_domain_conditions`]) — each slot found as a stored
/// row's is ([`resolve_dictionary_slot`]). The sort's parameters are what the asked type binds
/// them to; one it leaves out stays the parameter, which its slot reads as unwritten
/// ([`unwritten_parameter_of_a_type`]).
///
/// The domain is the sort's code, made once when it loads (`fill_derive`); what the call makes is
/// the provider, as `TypeValue`'s is ([`sort_type_value_instance`]). MEASURED before: the loader
/// stored `S provides SortDomain[T = S[…]] :- SortDomain[T = p]…` and its `Fillable` twin for every
/// sort with a domain (`sort_domain_derive`), about 5% of a load (077 S1 (a)), where the typed
/// column (`relation::sort_domain_route`) and the run time (`KnowledgeBase::domain_evidence`)
/// already built the provider from the domain.
fn sort_domain_instance(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
    rung: DefaultRung,
    report: &mut Option<TopFailure>,
) -> Option<ResolutionResult> {
    let (sort, ty) = domain_sort_of(kb, goal)?;
    let at_call_goal = stack.is_empty();
    if stack.meets(kb, goal) {
        let mut path: Vec<String> = stack.iter().map(|g| format_goal(kb, g)).collect();
        path.push(format_goal(kb, goal));
        return Some(ResolutionResult::Cyclic {
            path,
            spec: goal.spec_sort,
            forwarded: false,
        });
    }
    // Each parameter the sort declares, at what the type binds it to: the match of the head the
    // stored row had, `S[P = P, …]`, against the type.
    let params: Vec<Symbol> = kb.type_param_syms_of(sort).to_vec();
    let impl_subst: Vec<(Symbol, Value)> = params
        .into_iter()
        .filter_map(|p| {
            ty.named_field(kb, kb.local_name_of(p))
                .map(|arg| (p, arg.to_value()))
        })
        .collect();
    let bindings = goal.bindings.clone();
    stack.push(goal.clone());
    let sub_goals = dict_sub_goals(
        kb,
        goal,
        sort,
        &impl_subst,
        &bindings,
        scope.sigma.map_or(&[], |s| s.param_rigids),
    );
    let at = DictionaryAt {
        impl_sort: sort,
        impl_subst: &impl_subst,
        bindings: &bindings,
        sub_goals: &sub_goals,
        written_slots: &[],
        written_source: SlotPinSource::Bracket,
    };
    // Proposal 077.1 — THE SLOTS IN THE LAYOUT'S ORDER, THE FIRST ONE ASKED LAST. A `SortDomain`
    // dictionary holds its `SortDomainFill` dictionary first (`fill_derive::DomainLayout`), and
    // where a type inside has neither, both are missing: the refusal then names the `SortDomain`
    // that the program asked for, not the `SortDomainFill` beneath it.
    let count = sub_goals.goals.len();
    let first_last = is_sort_domain_spec(kb, goal.spec_sort) && count > 1;
    let mut slots: Vec<Option<ResolvedRequiresNode>> = vec![None; count];
    for turn in 0..count {
        let i = if first_last { (turn + 1) % count } else { turn };
        match resolve_dictionary_slot(kb, scope, stack, &at, i, rung) {
            Ok(node) => slots[i] = Some(node),
            Err(failure) => {
                stack.pop();
                let (result, failed_at) = failure.refusal(kb, goal, &sub_goals, i);
                if at_call_goal {
                    *report = Some(TopFailure {
                        provider: sort,
                        at: failed_at,
                    });
                }
                return Some(result);
            }
        }
    }
    let sub_resolutions: Vec<ResolvedRequiresNode> =
        slots.into_iter().map(|slot| slot.expect("each slot was asked, and one that failed returned")).collect();
    stack.pop();
    Some(ResolutionResult::Resolved(if sub_resolutions.is_empty() {
        ResolvedRequiresNode::Leaf {
            impl_sort: sort,
            spec_sort: goal.spec_sort,
            bindings,
        }
    } else {
        ResolvedRequiresNode::Conditional {
            impl_sort: sort,
            spec_sort: goal.spec_sort,
            bindings,
            sub_resolutions: sub_resolutions.into(),
            labels: None,
        }
    }))
}

/// Is `spec` `TypeValue`, which every declared sort provides ([`type_value_is_made_for`]), made
/// from its type where a call needs it and stored as no row? A reader that asks the stored rows
/// whether the spec is provided, or by whom, asks this first: the rows hold none of it.
pub(crate) fn provided_by_every_sort(kb: &KnowledgeBase, spec: Symbol) -> bool {
    type_value_spec_sym(kb).is_some_and(|tv| same_sort_canonical(kb, tv, spec))
}

/// Is `sort` one whose `TypeValue` is made from its type ([`sort_type_value_instance`])? Every
/// sort the loader declared — one with a `SortInfo` fact, a spec and an opaque sort (`sort Term =
/// ?` written directly in a namespace) among them — and nothing else: not a type parameter, a
/// sort's (`T` of `Box[T]`) or an operation's (`B` of `tv[B]`), whose instance a requirement in
/// scope supplies. MEASURED with a spec left out again: 38 tests of
/// `wi_tests` fail, the error boundaries and type patterns at a spec (`wi_9wvt7_error_reify` 20,
/// `wi_bdvyw_boundary_pattern` 7, `wi_rdns4_shared_row_tail` 3, …).
pub(super) fn type_value_is_made_for(kb: &KnowledgeBase, sort: Symbol) -> bool {
    !super::provides_index::sort_info_rids_by_sort(kb, sort).is_empty()
}

/// The sort whose `TypeValue` `goal` asks, with the type it asks it at, where
/// [`sort_type_value_instance`] makes it: a goal of `TypeValue` at a sort's type, an arrow read
/// as its `Function` application, `Nothing` as its sort. `None` for any other goal, a type
/// parameter's among them ([`type_value_is_made_for`]).
fn type_value_sort_of(kb: &KnowledgeBase, goal: &SortGoal) -> Option<(Symbol, Value)> {
    let type_value = type_value_spec_sym(kb)?;
    if !same_sort_canonical(kb, goal.spec_sort, type_value) {
        return None;
    }
    let [(_, ty)] = goal.bindings.as_slice() else {
        return None;
    };
    let ty = super::type_pattern::arrow_as_function(kb, ty).unwrap_or_else(|| ty.clone());
    let sort = match extract_type(kb, &ty) {
        TypeExtractor::SortRef(s) | TypeExtractor::Parameterized { base: s, .. } => s,
        TypeExtractor::Nothing => kb.try_resolve_symbol("anthill.prelude.Nothing")?,
        _ => return None,
    };
    type_value_is_made_for(kb, sort).then_some((sort, ty))
}

/// A requirement of a type `goal` names that no provider answers, with the refusal it makes
/// and the [`TopFailure`] the goal's top frame records ([`FailedAt::OfType`]); `None` where
/// every one is answered, or where there is none to ask.
///
/// A CALL IS HELD TO THE `requires` OF THE TYPES IT NAMES, as a construction of one is
/// (`constructor::construction_meets_sort_requires`): a provision that holds at the type is no
/// answer while the type itself is not. Decided with the user 2026-12-16, "We should refuse when
/// load call, for each we can't find provider" — at the call and not at the declaration, which
/// "can depend from the order": a later load may give the requirement its provider. MEASURED
/// before it (`docs/measurements/077-s3b/rc/`): under `sort Cat requires Animal` and
/// `AnimalDesc provides Desc[T = Animal]`, with nothing providing `Animal`, `Desc[T =
/// Cat].tag()` answered `AnimalDesc`'s 1 — `Cat`'s own provision taken out on its `requires`
/// (proposal 078 §2), and with none of its own, `AnimalDesc`'s answering at a `Cat` all the
/// same.
///
/// The goal's TYPE, not a provider's: a provider's own `requires` stays a condition of its
/// provision (078 §2), so `Set.empty[T = Rank]()` at a `Rank` with an `Ord` and no `Hash` is
/// still a `SortedSet`, `HashSet requires Hash[T = T]` handing it on. MEASURED with every
/// provider's own `requires` an error instead: seven tests moved, `Set.empty` among them, and
/// `Cat` with no provision of its own still answered 1. Asked only where a provision holds, so
/// a refusal that names a failing provision's condition is unchanged — `Keyed`'s at `Rel[T =
/// Keyed[T = Float]]`, which is both the type and its provider.
///
/// Which types: each binding's own sort, written in full — a type parameter of a generic body
/// is the caller's, which its values were built under, and a variable is not yet a type
/// (MEASURED, asked at a rigid: `wi_fcmja_member_type_value_test`'s three at `Num[T = ?T]` and
/// `wi_wn9p8_forward_soundness_test::a_forward_through_a_requirement_runs_in_every_spelling` are
/// refused). Not asked of `TypeValue`, which is made from the type whatever it requires (077 S3b;
/// MEASURED, asked there, `wi_9wvt7_review5_test::a_sorts_requirement_is_asked_at_its_construction_
/// not_at_its_type_value` is refused). A `TypeValue` goal never reaches
/// here: [`sort_type_value_instance`] answers it before any provision is asked. A requirement
/// the goal is already resolving, or one with a part nothing fixes, is not asked; one more than
/// one provider answers is the construction's to choose, where a value is built, and is not
/// this refusal.
///
/// Without it (MEASURED, `wi_tests`): `wi_qmfc5_typed_head_anchor_test::a_refining_carrier_
/// answers_the_same_in_both_tiers` and four of `wi_v69ps_s3b_type_value_made_from_the_type_test`'s
/// fail — the call, the generic call, the rule and `viaScope`'s caller answer `AnimalDesc`'s 1,
/// `WrapCat` loads, and the growing programs answer 3.
///
/// A requirement is a goal, so the types IT names are held to theirs, and the asking can grow:
/// under `sort Foo[T] requires Desc[T = Foo[T = Option[T = T]]]`, asking `Foo[T = Int64]`'s
/// asks `Foo[T = Option[T = Int64]]`'s, and so on — MEASURED a stack overflow, where the same
/// program answered 3 before this check. So a type met again at a larger type than one whose
/// `requires` are being asked on the path ([`TYPES_UNDER_CHECK`]) is refused: the earlier type
/// embeds in it ([`type_embeds`]), and every endless chain of types meets such a pair (Kruskal's
/// tree theorem; one sort suffices, finitely many sorts recurring). A type met again AS ITSELF
/// is being asked already, and is not asked twice. The refusal is loud and may be early: a
/// `requires` that names its own sort at one larger type, `Desc[T = Foo[T = Option[T =
/// Int64]]]`, would have ended a turn later, and is refused all the same. With the path not read,
/// `wi_v69ps_s3b_type_value_made_from_the_type_test::a_type_met_again_at_a_larger_type_is_refused`
/// overflows the test binary's stack (MEASURED).
fn unmet_requirement_of_a_named_type(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
) -> Option<(ResolutionResult, TopFailure)> {
    if super::dict::library_instances(kb, goal.spec_sort).is_some() {
        return None;
    }
    let types: Vec<Value> = goal.bindings.iter().map(|(_, v)| v.clone()).collect();
    for ty in types {
        if !type_is_fixed(kb, &ty) {
            continue;
        }
        let sort = match extract_type(kb, &ty) {
            TypeExtractor::SortRef(s) | TypeExtractor::Parameterized { base: s, .. } => s,
            _ => continue,
        };
        if is_sort_param_symbol(kb, sort) || !kb.has_kind(sort, crate::kb::SymbolKind::Sort) {
            continue;
        }
        let chain = direct_requires_chain_rc(kb, sort);
        if chain.is_empty() {
            continue;
        }
        let (in_progress, grown_from) = TYPES_UNDER_CHECK.with(|path| {
            let path = path.borrow();
            let earlier = path.iter().filter(|(s, _)| same_sort_canonical(kb, *s, sort));
            let mut in_progress = false;
            let mut grown_from = None;
            for (_, t) in earlier {
                if type_embeds(kb, t, &ty) {
                    if type_embeds(kb, &ty, t) {
                        in_progress = true;
                    } else if grown_from.is_none() {
                        grown_from = Some(t.clone());
                    }
                }
            }
            (in_progress, grown_from)
        });
        if in_progress {
            stack.read_path();
            continue;
        }
        if let Some(earlier) = grown_from {
            // The words of kernel-language §5.2, "A type asked again with parts added is
            // refused": the test is the types' shape, so the asking MAY never end — one that
            // would stop a turn later is refused too.
            let (was, now) = (format_value_for_goal(kb, &earlier), format_value_for_goal(kb, &ty));
            let refusal = ResolutionResult::no_match(
                kb,
                goal,
                format!(
                    "asking the `requires` of `{was}` asks those of `{now}`, which is `{was}` \
                     with parts added: a type asked again with parts added is refused, as such \
                     asking may never end"
                ),
            );
            let top = TopFailure {
                provider: sort,
                at: FailedAt::OfType { goal: goal.clone() },
            };
            return Some((refusal, top));
        }
        let _under_check = UnderCheck::enter(sort, ty.clone());
        let params: Vec<Symbol> = kb.type_param_syms_of(sort).to_vec();
        let at: Vec<(Symbol, Value)> = params
            .into_iter()
            .filter_map(|p| ty.named_field(kb, kb.local_name_of(p)).map(|a| (p, a.to_value())))
            .collect();
        for required in super::candidates::instantiate_provider_entries(kb, &chain, &at) {
            if stack.meets(kb, &required)
                || goal_holds_open_part(kb, &required)
            {
                continue;
            }
            let failure = resolve_inner(
                kb,
                &required,
                scope,
                stack,
                None,
                None,
                DefaultRung::Consult,
                &mut None,
            );
            // `NoMatch` refuses, and `Undecided` refuses as undecided, as a provision's
            // undecided condition does (078 §2). `Cyclic` leads back to a goal being resolved,
            // which is decided where it is asked; two providers are not this refusal (above).
            let account = |hint: &str| {
                format!("`{}`, a type the goal names, requires it: {hint}", format_value_for_goal(kb, &ty))
            };
            let refusal = match failure {
                ResolutionResult::NoMatch { hint, .. } => ResolutionResult::NoMatch {
                    goal_text: format_goal(kb, &required),
                    hint: account(&hint),
                    spec: required.spec_sort,
                    forwarded: true,
                },
                ResolutionResult::Undecided { hint, .. } => ResolutionResult::Undecided {
                    goal_text: format_goal(kb, &required),
                    hint: account(&hint),
                    spec: required.spec_sort,
                    forwarded: true,
                },
                _ => continue,
            };
            let top = TopFailure {
                provider: sort,
                at: FailedAt::OfType { goal: required },
            };
            return Some((refusal, top));
        }
    }
    None
}

thread_local! {
    /// The types whose `requires` [`unmet_requirement_of_a_named_type`] is asking on this
    /// thread, outermost first, each with its sort: the path a requirement's own check runs
    /// below. A path and not a memo — [`UnderCheck`] takes each entry out where its asking ends,
    /// so a later resolution starts from an empty path.
    static TYPES_UNDER_CHECK: std::cell::RefCell<Vec<(Symbol, Value)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// One entry of [`TYPES_UNDER_CHECK`], taken out when it is dropped — on a refusal's early
/// return as at the end of the asking.
struct UnderCheck;

impl UnderCheck {
    fn enter(sort: Symbol, ty: Value) -> UnderCheck {
        TYPES_UNDER_CHECK.with(|path| path.borrow_mut().push((sort, ty)));
        UnderCheck
    }
}

impl Drop for UnderCheck {
    fn drop(&mut self) {
        TYPES_UNDER_CHECK.with(|path| {
            path.borrow_mut().pop();
        });
    }
}

/// Does `small` EMBED in `large` — is it `large` with some of its nodes taken out, a node
/// kept with its own head and its children each embedding in one of the kept node's, in order
/// (homeomorphic embedding)? `Foo[T = Int64]` embeds in `Foo[T = Option[T = Int64]]`; a type
/// embeds in itself, and two types that embed each in the other are the same.
///
/// Each pair of parts is compared once: compared at each way down to it, `HBox[…HBox[Colour]…]`
/// against a longer or a shorter one of itself is as many ways as there are to leave nodes out.
/// MEASURED: `High[HBox[…]]` over `sort HBox[E] requires High[E]` took 0.1 s at 20 levels in an
/// optimized build, and did not end at 40.
fn type_embeds<A: TermView, B: TermView>(kb: &KnowledgeBase, small: &A, large: &B) -> bool {
    let (mut mine, mut theirs) = (Vec::new(), Vec::new());
    type_parts(kb, small, &mut mine);
    type_parts(kb, large, &mut theirs);
    if mine.len() > theirs.len() {
        return false;
    }
    let mut known: HashMap<(usize, usize), bool> = HashMap::new();
    parts_embed(kb, (&mine, mine.len() - 1), (&theirs, theirs.len() - 1), &mut known)
}

/// A part of a type: its head, the names of its named children, and its children's places in the
/// list, each before it.
struct TypePart {
    head: ViewHead,
    keys: Vec<Symbol>,
    children: Vec<usize>,
}

/// The parts of `ty`, itself last.
fn type_parts<V: TermView>(kb: &KnowledgeBase, ty: &V, out: &mut Vec<TypePart>) -> usize {
    let children = kb.structural_child_views(ty).iter().map(|c| type_parts(kb, c, out)).collect();
    out.push(TypePart { head: ty.head(kb), keys: ty.named_keys(kb), children });
    out.len() - 1
}

/// [`type_embeds`] at one part of each type.
fn parts_embed(
    kb: &KnowledgeBase,
    (mine, small): (&[TypePart], usize),
    (theirs, large): (&[TypePart], usize),
    known: &mut HashMap<(usize, usize), bool>,
) -> bool {
    if let Some(&answer) = known.get(&(small, large)) {
        return answer;
    }
    let (a, b) = (&mine[small], &theirs[large]);
    let same_head = match (&a.head, &b.head) {
        (
            ViewHead::Functor {
                functor: f,
                pos_arity: p,
                named_arity: n,
            },
            ViewHead::Functor {
                functor: g,
                pos_arity: q,
                named_arity: m,
            },
        ) => p == q && n == m && kb.canonical_sym(*f) == kb.canonical_sym(*g),
        (ViewHead::Ident(f), ViewHead::Ident(g)) => kb.canonical_sym(*f) == kb.canonical_sym(*g),
        (ViewHead::Const(a), ViewHead::Const(b)) => a == b,
        _ => false,
    };
    let couples = same_head
        && a.keys == b.keys
        && a.children.len() == b.children.len()
        && a.children.iter().zip(&b.children).all(|(&a, &b)| parts_embed(kb, (mine, a), (theirs, b), known));
    let answer = couples || b.children.iter().any(|&c| parts_embed(kb, (mine, small), (theirs, c), known));
    known.insert((small, large), answer);
    answer
}

/// Is `goal`'s instance one the resolver builds and no provision row stands for: a tuple's
/// ([`tuple_instance_goal`]), or a `TypeValue` made from the type, at a sort
/// ([`sort_type_value_instance`]), at an effect row ([`row_type_value_instance`]) or at the type
/// not known ([`open_slot_type_value`], `TypeValue.type_value[?]()`)? A dispatch that finds no
/// row asks the resolver for it, and does not leave the call to the run time. Not a sort's
/// `SortDomain` made at the call ([`sort_domain_instance`]): a dispatch is of an operation's
/// call, and `SortDomain` declares none.
pub(super) fn instance_built_by_the_resolver(kb: &KnowledgeBase, goal: &SortGoal) -> bool {
    if tuple_instance_goal(kb, goal).is_some() || type_value_sort_of(kb, goal).is_some() {
        return true;
    }
    let [(_, ty)] = goal.bindings.as_slice() else {
        return false;
    };
    type_value_spec_sym(kb).is_some_and(|tv| same_sort_canonical(kb, goal.spec_sort, tv))
        && (matches!(type_head(kb, ty), TypeHead::EffectsRows) || is_pattern_slot(kb, ty))
}

/// The refusal of a tuple's instance of a spec laid out over one slot of its chain, `slot`
/// (`Eq` over `PartialEq`, `Hash` over `Eq`), where the spec's chain is another.
fn tuple_chain_refusal(kb: &KnowledgeBase, goal: &SortGoal, slot: Symbol, chain_len: usize) -> ResolutionResult {
    ResolutionResult::no_match(
        kb,
        goal,
        format!(
            "a tuple's `{}` is laid out as `{}`'s slot, and `{}`'s chain holds {chain_len} specs, \
             not that one alone",
            kb.qualified_name_of(goal.spec_sort),
            kb.qualified_name_of(slot),
            kb.qualified_name_of(goal.spec_sort),
        ),
    )
}

/// The provisions no program may write about tuples (proposal 004's extension): a `provides
/// NamedTuple`, a sort claiming to be a tuple — a tuple type is `NamedTuple` applied to its
/// components and is written only as tuple syntax, and no sort is one; and a `provides
/// SortDomain` at a tuple type, whose domain is derived from its components' and which the
/// derived instance answers in any case ([`tuple_instance`]), so a written one would never be
/// read. One error per provider, in name order; a `SortDomain` one per provider and type.
pub(crate) fn written_tuple_provisions(kb: &KnowledgeBase) -> Vec<LoadError> {
    let Some(named_tuple) = kb.named_tuple_sort() else {
        return Vec::new();
    };
    let mut providers: Vec<String> = provides_rows_of_spec(kb, named_tuple)
        .map(|row| kb.qualified_name_of(row.provider).to_string())
        .collect();
    providers.sort();
    providers.dedup();
    let mut errors: Vec<LoadError> = providers
        .into_iter()
        .map(|provider| LoadError::ProvidesNamedTuple { provider })
        .collect();
    // Of either spec of a domain (proposal 077.1).
    for member in crate::kb::fill_derive::DomainMember::BOTH {
        let Some(sort_domain) = member.spec(kb) else {
            continue;
        };
        let mut at_tuples: Vec<(String, String)> = provides_rows_of_spec(kb, sort_domain)
            .filter_map(|row| {
                let tuple = row
                    .bindings(kb)
                    .into_iter()
                    .map(|(_, t)| t)
                    .find(|t| matches!(type_head(kb, t), TypeHead::NamedTuple))?;
                Some((
                    kb.qualified_name_of(row.provider).to_string(),
                    type_display_name_value(kb, &tuple),
                ))
            })
            .collect();
        at_tuples.sort();
        at_tuples.dedup();
        errors.extend(
            at_tuples
                .into_iter()
                .map(|(provider, tuple)| LoadError::SortDomainWrittenAtTuple {
                    provider,
                    spec: member.spec_name(),
                    tuple,
                }),
        );
    }
    errors
}

/// Does a provision written by a program answer `goal`, a goal at a tuple type ([`tuple_instance`])
/// — any row but `NamedTuple`'s own?
fn written_at_tuple(kb: &mut KnowledgeBase, goal: &SortGoal, scope: &ResolutionScope<'_>) -> bool {
    written_answers(kb, goal, scope.sigma)
}

fn written_answers(kb: &mut KnowledgeBase, goal: &SortGoal, sigma: Option<&SigmaCtx>) -> bool {
    collect_provides_candidates(kb, goal, sigma)
        .iter()
        .any(|c| !kb.is_named_tuple_sort(c.impl_sort))
}

/// Is the tuple type `ty`'s `PartialEq` a provision a program wrote at it ([`tuple_instance`]),
/// in place of the derived one? Asked where an equality at a tuple is judged outside the
/// resolver: `=`'s component refusal and the key check.
pub(super) fn tuple_equality_is_written(kb: &mut KnowledgeBase, ty: &Value) -> bool {
    let Some(partial_eq) = kb.try_resolve_symbol("anthill.prelude.PartialEq") else {
        return false;
    };
    let Some(goal) = spec_goal_at(kb, partial_eq, ty) else {
        return false;
    };
    written_answers(kb, &goal, None)
}

/// The refusal of a tuple's instance where the goal of `spec` at one of its components cannot be
/// built ([`spec_goal_at`]: `spec` names no parameter to bind).
fn component_goal_unbuilt(
    kb: &KnowledgeBase,
    goal: &SortGoal,
    spec: Symbol,
    component: &Value,
) -> ResolutionResult {
    ResolutionResult::no_match(
        kb,
        goal,
        format!(
            "a tuple's `{}` is its components', and no goal of `{}` can be built at its component `{}`",
            kb.qualified_name_of(goal.spec_sort),
            kb.qualified_name_of(spec),
            format_value_for_goal(kb, component)
        ),
    )
}

/// The goals being resolved, the call's own first, and what one call's resolution has already
/// answered beneath it.
///
/// ONE GOAL IS RESOLVED ONCE. Where a spec requires another and one sort provides both on one
/// condition (`sort High requires Low`; `Box` provides `High[Box[E]] :- High[E]` and
/// `Low[Box[E]] :- High[E]`), `High` at a box asks `High` of what is in it twice: for itself
/// and for its `Low`. Asked anew each time, a type nested n deep was 2ⁿ goals, and the same in
/// every walk over the tree (MEASURED 2026-12-28, any two such specs, an optimized build: a load
/// and a query took twice as long for each level from 14 on, and take 0.7 s at 17 and at 40).
///
/// WHAT IS KEPT is a sub-goal's instance ([`resolve_inner`]), where nothing but the goal, its
/// provider's locality and the rung decided it: no selection written for its slot, and no goal
/// above it met on the way ([`Self::meets`]) — such an answer holds beneath that goal only. A
/// refusal is not kept: it ends the resolution or a candidate's admission.
#[derive(Default)]
pub(super) struct GoalStack {
    goals: Vec<SortGoal>,
    answered: Vec<AnsweredGoal>,
    /// The lowest goal of the stack that an answer in progress has read; `None` where it has
    /// read none.
    read_from: Option<usize>,
}

struct AnsweredGoal {
    goal: SortGoal,
    /// The provider whose dictionary the goal is part of ([`LocalProvider::sort`]).
    within: Option<Symbol>,
    rung: DefaultRung,
    for_an_argument: bool,
    node: ResolvedRequiresNode,
}

impl std::ops::Deref for GoalStack {
    type Target = Vec<SortGoal>;
    fn deref(&self) -> &Vec<SortGoal> {
        &self.goals
    }
}

impl std::ops::DerefMut for GoalStack {
    fn deref_mut(&mut self) -> &mut Vec<SortGoal> {
        &mut self.goals
    }
}

impl GoalStack {
    /// Is `goal` being resolved already? The answer in progress then depends on the stack
    /// down to it.
    fn meets(&mut self, kb: &KnowledgeBase, goal: &SortGoal) -> bool {
        let at = self.goals.iter().position(|g| goals_equal(kb, g, goal));
        if let Some(at) = at {
            self.reads(at);
        }
        at.is_some()
    }

    /// The answer in progress depends on what is above it, whatever it is.
    fn read_path(&mut self) {
        self.reads(0);
    }

    fn reads(&mut self, at: usize) {
        self.read_from = Some(self.read_from.map_or(at, |lowest| lowest.min(at)));
    }
}

/// `goal` resolved in `scope`: [`resolve_goal_anew`], or the answer this call's resolution
/// already has for it ([`GoalStack`]).
#[allow(clippy::too_many_arguments)]
pub(super) fn resolve_inner<'a>(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope<'a>,
    stack: &mut GoalStack,
    local_provider: Option<LocalProvider<'_>>,
    slot_pin: Option<(&SlotSelection, SlotPinSource)>,
    rung: DefaultRung,
    report: &mut Option<TopFailure>,
) -> ResolutionResult {
    let shared = !stack.is_empty() && slot_pin.is_none() && local_provider.is_none_or(|p| p.slots.is_empty());
    if !shared {
        return resolve_goal_anew(kb, goal, scope, stack, local_provider, slot_pin, rung, report);
    }
    let within = local_provider.map(|p| kb.canonical_sort_sym(p.sort));
    let for_an_argument = typing_a_call_for_an_argument();
    let known = stack.answered.iter().find(|a| {
        a.within == within
            && a.rung == rung
            && a.for_an_argument == for_an_argument
            && goals_equal(kb, &a.goal, goal)
    });
    if let Some(known) = known {
        return ResolutionResult::Resolved(known.node.clone());
    }
    let depth = stack.len();
    let above = stack.read_from.take();
    let result = resolve_goal_anew(kb, goal, scope, stack, local_provider, slot_pin, rung, report);
    // A goal met at `depth` or deeper is this one or one beneath it.
    let read = stack.read_from.filter(|&at| at < depth);
    if let (ResolutionResult::Resolved(node @ ResolvedRequiresNode::Conditional { .. }), None) = (&result, read) {
        stack.answered.push(AnsweredGoal {
            goal: goal.clone(),
            within,
            rung,
            for_an_argument,
            node: node.clone(),
        });
    }
    stack.read_from = above;
    if let Some(at) = read {
        stack.reads(at);
    }
    result
}

#[allow(clippy::too_many_arguments)]
fn resolve_goal_anew<'a>(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope<'a>,
    stack: &mut GoalStack,
    // WI-857 — the provider whose dictionary this goal is a sub-requirement OF, when
    // it is one (`None` at the goal the call made). The LOCALITY rule: a sub-goal
    // that provider itself provides resolves to its OWN provision before any global
    // search. The IMMEDIATELY enclosing provider only — one level down, the sub-goal's
    // own chosen provider takes over, which is what makes locality compose.
    local_provider: Option<LocalProvider<'_>>,
    // WI-870 (058 §3.3) — the binding a bracket VALUE wrote for THIS sub-goal's slot,
    // when this goal is a named slot of the provider one level up and the call named
    // it: `[Ord = ListOrd[OE = LexFst]]`. `None` at the call's own goal (where
    // `scope.pin` answers instead) and at every slot the value left unwritten.
    //
    // The whole `SlotSelection` rather than its witness, because the REFUSAL has to
    // name the slot: "provides no instance at these bindings" is unactionable when the
    // author's text was `OE = LexFst` and the goal rendered is `Ord[T = Int64]`.
    //
    // WI-456 — or the binding the provider's CARRIER wrote for the slot, read out of the
    // provision match by [`carried_slot`]; the source words the refusal.
    slot_pin: Option<(&SlotSelection, SlotPinSource)>,
    // Which rungs may answer this goal's tie ([`DefaultRung`]). Carried per goal rather than
    // on the scope because it is a property of the SLOT this goal fills: below an `Unranked`
    // goal the recursion keeps it for the chosen provider's named slots
    // ([`dep_fills_a_named_slot`]).
    rung: DefaultRung,
    // WI-20260925-4ZZKZ — written by the TOP frame only (`at_call_goal`) when it fails
    // after choosing a provider ([`TopFailure`]); nested frames are handed their own.
    report: &mut Option<TopFailure>,
) -> ResolutionResult {
    // WI-20260921-28TAT — A REFINEMENT GOAL IS ALREADY DISCHARGED, and asking the
    // provider search about it can only fail. `sort Narrow requires Boom` names a sort
    // with no type parameter and no dictionary — no member could be reached through a
    // slot held for it — and the clause declares `Narrow <: Boom` rather than demanding a
    // dictionary ([`clause_is_dispatchable`]). (`Boom` was a DATA sort when this was
    // measured; a sort's `requires` naming one is refused at load since proposal 074
    // stage 5, and a goal at one, an operation's `requires Red`, is discharged here as
    // the sort provides itself.) Reaching the
    // search, it produced "no impl provides test.reify.Boom; declare `provides
    // test.reify.Boom[…]`", advice no author can act on, and it made EVERY derived
    // instance of a refinement sort unresolvable: `TypeValue[T = Narrow]` failed on it,
    // and `Narrow provides Eq` would have failed identically.
    //
    // A LEAF ROOTED AT THE SORT ITSELF, not a skip: this walk is positional (it produces
    // the dictionary's spec half), so the slot must stay exactly where the chain indexes
    // it. Same shape and same reason as the `EffectsRuntime` kind-anchor's leaf — "there
    // is nothing to resolve, and the slot the `DictLayout` halves count is present and
    // positionally exact". Nothing dispatches through it, so nothing reads it.
    //
    // ONE SITE, NOT THREE, AND THAT IS MEASURED. The anchor beside it is exempted at two
    // OTHER sites as well (`build_dep_projection` and the resolved-tree builder), and
    // mirroring it there looked like the consistent thing to do. It is not needed:
    // backed out of both, the whole `wi_tests` suite is 4826/0 — every refinement clause
    // reaches the resolver, so this is where it belongs and the other two would have
    // been dead code carrying a confident comment. The anchor needs its own two because
    // it is SYNTHESIZED into chains those sites build directly (WI-857); a refinement
    // clause is written by an author and only ever arrives here, as a goal.
    //
    // NOT A GOAL A CALL'S RECEIVER MADE. A sort with no type parameter is a refinement
    // where a `requires` clause names it, and there the leaf is right; a call of its
    // operation at a receiver of another sort that provides it is answered by that sort
    // (kernel-language.md §5.3), which is what the goal's carrier says. Taken as the leaf,
    // the rule-body read of `Sp.dflt(?s, ?x)` at a `Car` bound `Sp`'s own dictionary and the
    // call ran `Sp`'s default where `Car` declares the member.
    let answered_by_its_carrier = |kb: &KnowledgeBase| {
        goal.carrier
            .as_ref()
            .is_some_and(|c| !same_sort_canonical(kb, c.sort, goal.spec_sort))
            && !sort_is_data(kb, kb.canonical_sort_sym(goal.spec_sort))
    };
    // NOR THE GOAL OF A CALL WHOSE BRACKET NAMES ITS PROVIDER (WI-20261122-CXR5B, decision 1
    // of `docs/design/spec-carrier-set.md`): `Greeter.greet[Greeter = W1]()` over a spec with
    // no type-var is fixed by the bracket alone, and step 0 below reads the pin. Taken as the
    // leaf, the pin was never consulted, the call ran `Greeter.greet` itself, and a program
    // that loaded clean failed at run, "operation has no body" (d12, MEASURED).
    let pinned_call = stack.is_empty() && scope.pin.and_then(InstanceSelection::witness).is_some();
    if !clause_is_dispatchable(kb, goal.spec_sort) && !answered_by_its_carrier(kb) && !pinned_call {
        return ResolutionResult::Resolved(ResolvedRequiresNode::Leaf {
            impl_sort: goal.spec_sort,
            spec_sort: goal.spec_sort,
            bindings: SmallVec::new(),
        });
    }
    if let Some(open) = open_slot_type_value(kb, goal) {
        return open;
    }
    if let Some(unwritten) = unwritten_parameter_of_a_type(kb, goal, stack) {
        // Read off the goal above it.
        stack.read_path();
        return unwritten;
    }
    if let Some(one_value) = one_value_instance(kb, goal) {
        return one_value;
    }
    // WI-841 (058 §4.5) — STEP 0. `stack.is_empty()` is exactly "this is the goal the
    // CALL made", so a selection reaches the call's own goal and no sub-goal: a
    // conditional witness still resolves its `:-` subgoals by SEARCH (tier 2), which
    // is what keeps a bracket key from depending on which witness was pinned.
    // WI-843 reuses this exact test for the tie diagnostic (see `InstanceTie`): "the
    // goal the CALL made" is also the only level a call-site bracket can steer.
    //
    // WI-870 — and a sub-goal is steered ONLY by a slot binding written on the
    // provider that owns it, which is the same rule seen from the other side: a
    // bracket entry still reaches exactly one level, and the composition
    // is written as a type application of the witness, resolved at the witness's own
    // boundary. So the two sources are exclusive by construction, not by precedence.
    let at_call_goal = stack.is_empty();
    let pin: Option<&InstanceSelection> = if at_call_goal {
        // The pin is for the requirement this goal is, which whoever built the scope
        // chose it by. One for another spec would restrict the goal to a provider
        // nobody selected for it, and nothing after this would say so.
        if let Some(pin) = scope.pin {
            assert!(
                same_sort_canonical(kb, pin.spec_sort, goal.spec_sort),
                "a scope's pin is for the requirement its goal is: a selection for {} \
                 handed to a goal of {}",
                kb.qualified_name_of(pin.spec_sort),
                kb.qualified_name_of(goal.spec_sort),
            );
        }
        scope.pin
    } else {
        slot_pin.map(|(s, _)| &s.selection)
    };
    // A requirement of the enclosing declaration is handed on where the call's
    // dictionaries are built and never searched for ([`build_dep_projection`]).
    debug_assert!(
        pin.is_none_or(|s| s.enclosing().is_none()),
        "a selection of the enclosing declaration's requirement reached the search",
    );
    let pinned = pin.and_then(InstanceSelection::witness);

    // Steps 1–4 are untouched — except that a PINNED goal skips the scope lookup:
    // explicit beats forwarded as well as searched (§4.1 tier 1), and returning
    // `FromScope` here would hand back the caller's dictionary and lose the pin.
    // WI-841: a pinned goal consults NO scope entry, so the invariant is expressed by
    // what is iterated rather than by a test inside the loop.
    let scope_entries: &[RequiresEntry] = if pinned.is_some() {
        &[]
    } else {
        scope.available_requires
    };
    // WI-20261013-50ZMN — TWO REQUIREMENTS OF THE SCOPE, TOLD APART BY THEIR NAMES ALONE,
    // THAT BOTH ANSWER THE GOAL: the lookups below take the first, and which is first is
    // the order of two `requires` lines. A call's own goal is asked about before it gets
    // here ([`read_requirement_by_name`], [`forward_by_name`]); a goal met while another
    // is resolved — a conditional provision's, under `requires Plus: Mon[T]` and
    // `requires Times: Mon[T]` — has no call to name one at, and is answered by neither.
    // UNDECIDED, not `NoMatch` (WI-20261204-HHHCD): both answer, so nothing is absent, and a
    // provision whose condition this is must not be taken out of the candidates for it.
    if pinned.is_none() {
        if let Some((first, second)) = scope_requirement_tie(kb, scope, goal, at_call_goal) {
            return ResolutionResult::undecided(
                kb,
                goal,
                format!(
                    "the enclosing declaration states two requirements that answer `{}`, \
                     `{}` and `{}` — one sort at one type under two names — and nothing \
                     where it is needed says which",
                    format_goal(kb, goal),
                    kb.local_name_of(first),
                    kb.local_name_of(second),
                ),
            );
        }
    }
    for (i, ar) in scope_entries.iter().enumerate() {
        if ar.required_sort != goal.spec_sort {
            continue;
        }
        // WI-821: with a call-site σ in hand, a scope entry covers only on
        // σ-class agreement — the coarse wildcard cover alone would hand a
        // concrete or re-instantiated goal back to the caller's dictionary,
        // re-creating the forward the Strategy-1 gate just refused. The
        // agreeing case (a sub-goal over the SAME param, e.g. the conditional
        // WrapDesc's `Desc[E := GT]`) still resolves FromScope.
        if requires_entry_covers_goal(kb, ar, goal, scope.sigma) {
            if let Some(refused) = contested_slot_refusal(kb, ar, goal) {
                return refused;
            }
            return ResolutionResult::Resolved(ResolvedRequiresNode::FromScope {
                scope_index: i,
                spec_sort: goal.spec_sort,
                projection: SmallVec::new(),
            });
        }
    }
    // WI-20260918-CKD4J — a SUB-goal may also be answered by the enclosing operation's
    // own `requires`, at its frame-chain index. See [`ResolutionScope::sub_goal_requires`]
    // for why the call's own goal may not. Behind the sort half, so a sort-level entry
    // that covers keeps its slot.
    if !at_call_goal && pinned.is_none() {
        let base = scope.available_requires.len();
        for (j, ar) in scope.sub_goal_requires.iter().enumerate() {
            if ar.required_sort == goal.spec_sort
                && requires_entry_covers_goal(kb, ar, goal, scope.sigma)
            {
                if let Some(refused) = contested_slot_refusal(kb, ar, goal) {
                    return refused;
                }
                return ResolutionResult::Resolved(ResolvedRequiresNode::FromScope {
                    scope_index: base + j,
                    spec_sort: goal.spec_sort,
                    projection: SmallVec::new(),
                });
            }
        }
        // WI-20260918-CKD4J — THROUGH a scope entry's own chain: `requires Eq[X]` answers a
        // `PartialEq[X]` sub-goal, because `Eq provides PartialEq[T = T]` puts `PartialEq` in
        // `Eq`'s chain and so in every `Eq` dictionary. The call's OWN goal already reached
        // this through `find_requires_location`; a conditional provision's SUB-goal
        // (`Pair`'s `PartialEq[A]` under `eq(a, b)`) had only the direct cover above, so
        // `requires Eq[X]` was refused where `requires PartialEq[X]` loaded. Tried AFTER
        // every direct cover, so a slot of the goal's own spec still wins. Each sub-entry is
        // compared COMPOSED into the caller's scope through the slot's bindings (`Eq[T = X]`'s
        // chain entry `PartialEq[T = Eq.T]` becomes `PartialEq[T = X]`) — Strategy 2's
        // composition.
        //
        // WI-20260925-4ZZKZ — TO ANY DEPTH, shallowest first. `requires Ord[A]` holds an
        // `Eq[A]` two hops down (`Ord` → `WeakOrd` → `Eq`), and the projection is the path
        // (`[k₁, k₂]`: each dictionary's spec half is its spec's chain, in order). One hop
        // was enough while a spec half that did not resolve was tolerated; it is refused
        // now, and the load check closes a provision's assumptions under `requires` to any
        // depth (`closed_under_requires`), so a use site stopping at one hop refused a
        // generic body the check had already admitted — `WeakOrd.compare` at `Pair[A, A]`
        // under `requires Ord[A]` (MEASURED, found by /code-review).
        if let Some((scope_index, projection)) = scope_chain_cover(kb, scope, goal) {
            let entry = scope
                .available_requires
                .iter()
                .chain(scope.sub_goal_requires)
                .nth(scope_index)
                .expect("a chain cover is at an entry of the scope");
            if let Some(refused) = contested_slot_refusal(kb, entry, goal) {
                return refused;
            }
            return ResolutionResult::Resolved(ResolvedRequiresNode::FromScope {
                scope_index,
                spec_sort: goal.spec_sort,
                projection,
            });
        }
    }

    // A tuple provides `PartialEq`, `Eq` and `TypeValue` where each of its components' types
    // does (proposal 004's extension, a tuple is a `NamedTuple`): no provision row stands for
    // a tuple, so the instance is built here, one sub-dictionary per component.
    if let Some(answer) = tuple_instance(kb, goal, scope, stack, rung) {
        return answer;
    }
    // An effect row provides `TypeValue` where each of its labels does, as a tuple does where
    // each component does: no provision row stands for a row either ([`row_type_value_instance`]).
    if let Some(answer) = row_type_value_instance(kb, goal, scope, stack, rung) {
        return answer;
    }
    // A sort's type provides `TypeValue` where each of its type arguments does, made from the type
    // too ([`sort_type_value_instance`]): no provision stands for it.
    if let Some(answer) = sort_type_value_instance(kb, goal, scope, stack, rung, report) {
        return answer;
    }
    // A sort's `SortDomain` is made at the call from its one domain, where it writes none
    // ([`sort_domain_instance`]): no provision stands for it.
    if let Some(answer) = sort_domain_instance(kb, goal, scope, stack, rung, report) {
        return answer;
    }

    // A SPEC WHOSE CONTRACT ASKS FOR ITSELF AT A LARGER TYPE is answered by no provision:
    // each answer would ask again at a larger type, a goal no stack holds twice, so the walk
    // did not end. Its declaration is refused for it (`load_phase_inner`).
    if let Some(requirement) = growing_self_requirement(kb, goal.spec_sort) {
        return ResolutionResult::no_match(
            kb,
            goal,
            format!(
                "the contract of `{}` asks for it again at a larger type, {requirement}, so no \
                 resolution of it ends",
                kb.qualified_name_of(goal.spec_sort)
            ),
        );
    }
    if stack.meets(kb, goal) {
        let mut path: Vec<String> = stack.iter().map(|g| format_goal(kb, g)).collect();
        path.push(format_goal(kb, goal));
        return ResolutionResult::Cyclic {
            path,
            spec: goal.spec_sort,
            forwarded: false,
        };
    }
    stack.push(goal.clone());

    // Proposal 074 stage 3 — a sort with a dictionary that nothing provides is its own provider:
    // a module, which has no parameter, so no carrier whose provision is missing; and a sort
    // with parameters where the call names it as its own (`Dictionary.instance` does, for
    // `ProjAdditive[X = Int64, Y = Meters]`). Elsewhere `Desc[T = Bare]` over a spec nothing
    // provides is `Bare`'s missing provision, refused below (WI-343, WI-1040).
    let named_as_its_own = pinned.is_some_and(|w| same_sort_canonical(kb, w, goal.spec_sort));
    if pinned.is_none() || named_as_its_own {
        if let Some(answer) =
            own_dictionary_of_unprovided_sort(kb, goal, scope, stack, rung, named_as_its_own)
        {
            stack.pop();
            return answer;
        }
    }

    // WI-827: the same call-site σ that gates the scope `FromScope` lookup
    // above rides into candidate matching, so a per-call element's rigid /
    // wildcard / concrete role is classified once, spelling-neutrally, rather
    // than by the head-only `Var::Rigid` test. `None` (the σ-less paths) classifies by
    // head only: a bare element is WI-507's wildcard against an impl-parameter head and,
    // since WI-20260925-4ZZKZ, matches no STRUCTURED head (WI-824's rule, on both paths).
    let mut candidates = collect_provides_candidates(kb, goal, scope.sigma);

    // A GOAL WHOSE CALL NAMES ITS WITNESS where the receiver, as it stands, matches no
    // provision — a slot no type decides, `Holder.size2[Holder = OptIntBoxH](box(v: none))`
    // behind witnesses at `Box[V = Option[T = Int64]]` and `[… = String]` — is the goal at the
    // instance the witness provides there ([`goal_at_named_witness`]): the bracket says which
    // covering witness the call reaches. Read here, every route a call is resolved through
    // reads it: the body-less operation's dispatch and a defaulted one's instance. MEASURED
    // before (WI-20261003-FFY4R): the body-less route alone re-dispatched at the witness, after
    // its own `NoCandidates`, and a defaulted operation's bracket was refused. A witness that
    // covers no receiver of the goal leaves it as it is, and the filter below refuses it.
    let at_witness: SortGoal;
    let goal = match pinned.filter(|_| candidates.is_empty()) {
        Some(witness) => match goal_at_named_witness(kb, goal, witness) {
            Some(narrowed) => {
                // The goal it is read as stands on the stack in its place, held to the same
                // cycle check against the goals beneath it.
                stack.pop();
                if stack.meets(kb, &narrowed) {
                    let mut path: Vec<String> = stack.iter().map(|g| format_goal(kb, g)).collect();
                    path.push(format_goal(kb, &narrowed));
                    return ResolutionResult::Cyclic {
                        path,
                        spec: goal.spec_sort,
                        forwarded: false,
                    };
                }
                at_witness = narrowed;
                candidates = collect_provides_candidates(kb, &at_witness, scope.sigma);
                stack.push(at_witness.clone());
                &at_witness
            }
            None => goal,
        },
        None => goal,
    };

    // WI-841 STEP 0, second half: restrict the goal's OWN candidate set to the pinned
    // witness. Filtering rather than short-circuiting is what makes a CONDITIONAL
    // witness work unchanged — its `:-` subgoals are still walked below, and still
    // searched. It is also the binding-precise half of §4.4 check 1: the site check
    // asked only "does W provide this spec"; here the candidate's head has been
    // matched against THIS goal's bindings, so a witness that provides the spec at
    // other bindings empties the set and the goal fails loudly.
    if let Some(witness) = pinned {
        candidates.retain(|c| same_sort_canonical(kb, c.impl_sort, witness));
        if candidates.is_empty() {
            stack.pop();
            // WI-870: the SAME refusal at two levels, worded from the text the author
            // wrote. The outer pin names a spec key; a slot pin names a slot of a
            // witness, and reporting it as "the call selected W" would send the author
            // looking at the bracket's key instead of at its value.
            let hint = match slot_pin {
                Some((s, source)) => format!(
                    "{} slot `{}` of `{}` to `{}`, which provides no {} instance at these \
                     bindings",
                    match source {
                        SlotPinSource::Bracket => "the call bound",
                        SlotPinSource::Carrier => "the carrier's type binds",
                    },
                    kb.local_name_of(s.binder),
                    kb.qualified_name_of(s.owner),
                    kb.qualified_name_of(witness),
                    kb.qualified_name_of(goal.spec_sort),
                ),
                None => format!(
                    "the call selected `{}` for {}, which provides no instance at these \
                     bindings",
                    kb.qualified_name_of(witness),
                    kb.qualified_name_of(goal.spec_sort),
                ),
            };
            let goal_text = format_goal(kb, goal);
            // A SLOT's witness that does not fit is an error of what was written there — the
            // bracket's value or the carrier's type — and UNDECIDED (WI-20261204-HHHCD): a
            // provision whose slot this is must not be taken out for a rival to answer. The
            // call's own bracket has no provision above it to take out.
            return if slot_pin.is_some() {
                ResolutionResult::Undecided {
                    goal_text,
                    hint,
                    spec: goal.spec_sort,
                    forwarded: false,
                }
            } else {
                ResolutionResult::NoMatch {
                    goal_text,
                    hint,
                    spec: goal.spec_sort,
                    forwarded: false,
                }
            };
        }
    }

    // Proposal 074 stage 4 (WI-20261113-5CZ9F; kernel-language §8.7): THE BRACKET'S TYPE
    // ARGUMENTS FIX THE WITNESS'S PARAMETERS the goal leaves free. `Additive[Additive =
    // ProjAdditive[X = Int64, Y = Meters]]` at `Additive[T = Meters]` matches `Y` from the goal and
    // takes `X = Int64` from the bracket, after which `ProjAdditive`'s `requires Additive[T = X]`
    // is `Int64`'s and its construction finite. MEASURED before the stage: every call that reached
    // `ProjAdditive` was refused "construction is cyclic", the witness's arguments dropped where
    // the selection was read (`selection_witness_sym` keeps the head). A parameter the goal's
    // match already bound keeps the goal's value. A parameter its `requires` read that neither
    // fixes is refused here, naming it.
    if let (Some(witness), Some(pin)) = (pinned, pin) {
        let wqn = kb.qualified_name_of(witness).to_string();
        let fixed: Vec<(Symbol, Value)> = pin
            .args
            .iter()
            .filter_map(|(short, arg)| {
                kb.try_resolve_symbol(&format!("{wqn}.{}", kb.local_name_of(*short)))
                    .map(|sym| (sym, arg.value.clone()))
            })
            .collect();
        // A parameter the goal's match bound to a type keeps it, and a bracket writing ANOTHER
        // there is refused, never ignored: `ProjAdditive[X = Int64, Y = Tens]` at `Additive[T =
        // Meters]` MEASURED, before this check, answering through `Y = Meters` in silence. One
        // the goal left an open variable takes the bracket's.
        let mut conflict: Option<(Symbol, Value, Value)> = None;
        for c in candidates.iter_mut() {
            for (sym, value) in &fixed {
                match c.impl_subst.iter().position(|(k, _)| same_sort_canonical(kb, *k, *sym)) {
                    None => c.impl_subst.push((*sym, value.clone())),
                    Some(i) if matches!(c.impl_subst[i].1.head(kb), ViewHead::Var(_)) => {
                        c.impl_subst[i].1 = value.clone();
                    }
                    Some(i) => {
                        let bound = c.impl_subst[i].1.clone();
                        if conflict.is_none()
                            && !crate::kb::term_view::views_structurally_equal(kb, &bound, value)
                        {
                            conflict = Some((*sym, value.clone(), bound));
                        }
                    }
                }
            }
        }
        // UNDECIDED, not `NoMatch` (WI-20261204-HHHCD), as the next refusal: the bracket, or the
        // carrier's type at a named slot, says something the goal contradicts or leaves
        // unsaid — an error of what was written, which a provision whose condition this is
        // must not be taken out of the candidates for.
        if let Some((sym, written, bound)) = conflict {
            stack.pop();
            return ResolutionResult::undecided(
                kb,
                goal,
                format!(
                    "the call selected `{w}` for {spec} with `{p} = {written}`, where the goal \
                     fixes its `{p}` at `{bound}`",
                    w = kb.local_name_of(witness),
                    spec = kb.qualified_name_of(goal.spec_sort),
                    p = short_name_of(kb.local_name_of(sym)),
                    written = type_display_name_value(kb, &written),
                    bound = type_display_name_value(kb, &bound),
                ),
            );
        }
        if let Some(open) = candidates
            .first()
            .map(|c| open_parameters_read(kb, c, goal.spec_sort))
            .filter(|open| !open.is_empty())
        {
            stack.pop();
            return ResolutionResult::undecided(
                kb,
                goal,
                format!(
                    "the call selected `{w}` for {spec}, and nothing fixes its {params}, \
                     which its `requires` read and the goal does not give: write {them} in the \
                     bracket, `{spec_short} = {w}[{written}]`",
                    w = kb.local_name_of(witness),
                    spec = kb.qualified_name_of(goal.spec_sort),
                    params = open.iter().map(|p| format!("`{p}`")).collect::<Vec<_>>().join(", "),
                    them = if open.len() == 1 { "it" } else { "them" },
                    spec_short = short_name_of(kb.qualified_name_of(goal.spec_sort)),
                    written = open.iter().map(|p| format!("{p} = …")).collect::<Vec<_>>().join(", "),
                ),
            );
        }
    }

    // WI-857 LOCALITY (058 §3.8) is asked over the CANDIDATES, which admission decides
    // ([`admit_candidates`]): inside provider `W`'s dictionary, `W`'s own provision of a
    // sub-goal wins where no candidate is more specific, and is asked first.

    // Proposal 074 stage 4 (WI-20261113-5CZ9F; kernel-language §8.7): §8.7'S ORDER PASSES OVER
    // A PROVIDER WHOSE `provides` LEAVES OPEN A PARAMETER ITS `requires` READ — it is chosen only
    // where a bracket writes it ([`open_parameters_read`]). `ProjAdditive provides Additive[T =
    // Y]`, with `requires Additive[T = X]`, was a candidate at every `Y`: MEASURED before the
    // stage, `m(v: 2) + m(v: 3)` and even `Additive.add(true, false)` were refused "construction
    // is cyclic", the open `X` reaching `ProjAdditive` again. A goal it alone answered is refused
    // naming it and the bracket that chooses it.
    let mut passed_over: Vec<(Symbol, Vec<String>)> = Vec::new();
    if pinned.is_none() {
        let mut kept: Vec<Candidate> = Vec::with_capacity(candidates.len());
        for c in std::mem::take(&mut candidates) {
            let open = open_parameters_read(kb, &c, goal.spec_sort);
            if open.is_empty() {
                kept.push(c);
            } else if !passed_over.iter().any(|(p, _)| same_sort_canonical(kb, *p, c.impl_sort))
                && could_answer_named(kb, &c, goal.spec_sort)
            {
                passed_over.push((c.impl_sort, open));
            }
        }
        candidates = kept;
    }
    if candidates.is_empty() && !passed_over.is_empty() {
        stack.pop();
        let spec_short = short_name_of(kb.qualified_name_of(goal.spec_sort)).to_string();
        let named: Vec<String> = passed_over
            .iter()
            .map(|(p, open)| {
                // A provider with values of its own may mean the value it is provided for: its
                // own type-vars are the value's only where the provision is written at `Self`.
                let at_self = if matches!(sort_class(kb, *p), SortClass::Data | SortClass::OwnValues) {
                    " — or, where the value it is provided for is meant, written at `Self` in its \
                     `provides`"
                } else {
                    ""
                };
                format!(
                    "`{}` provides it but leaves {} open, which its `requires` or its conditions \
                     read and its `provides` does not bind, so it is chosen only where a bracket \
                     names it: `{spec_short} = {}[{}]`{at_self}",
                    kb.qualified_name_of(*p),
                    open.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>().join(", "),
                    kb.local_name_of(*p),
                    open.iter().map(|x| format!("{x} = …")).collect::<Vec<_>>().join(", "),
                )
            })
            .collect();
        return ResolutionResult::no_match(
            kb,
            goal,
            format!("no provider is chosen here: {}", named.join("; ")),
        );
    }

    if candidates.is_empty() {
        stack.pop();
        // WI-20261003-QGVB1 — a goal whose requirement leaves slots open that SEVERAL
        // provisions answer, each naming other types for them: not "no impl", but a
        // requirement that says none of them ([`open_slots_said`]).
        let hint = match OpenSlotsNamedApart::of(kb, goal) {
            Some(apart) => format!(
                "{}; write it in the requirement, or hold the dictionary in a `requires` of \
                 the caller that writes it",
                apart.account()
            ),
            // `TypeValue` is a spec no row may be written for (`HandWrittenTypeValue`), so
            // advising one sent the author to a second refusal. A `requires` in scope is
            // advice only where the goal holds a parameter a caller could say: at a ground
            // type there is no caller to take it from, and such a clause holds nowhere —
            // for every spec, below as here.
            None if provided_by_every_sort(kb, goal.spec_sort) => {
                let ground = goal.bindings.iter().all(|(_, v)| type_is_ground(kb, v));
                format!(
                    "no `{0}` can be made here, and `TypeValue` cannot be provided: every type's \
                     `TypeValue` is made from the type, but a type parameter's, which a generic \
                     operation is handed by its callers through `requires TypeValue[T = P]`; a \
                     parametric sort's, a tuple's or an arrow's is made where each type argument, \
                     component or part has one{1}",
                    kb.qualified_name_of(goal.spec_sort),
                    if ground {
                        String::new()
                    } else {
                        open_part_advice(kb, goal.spec_sort, "; ")
                    }
                )
            }
            // A goal that leaves a slot of a type unfixed, which provisions answer only at
            // instances of it: the slot is the call's to write, and no row repairs it
            // (WI-20261005-SGXYH).
            None if let Some(unfixed) = UnfixedAtInstances::of(kb, goal, scope.sigma) => {
                unfixed.account(kb.qualified_name_of(goal.spec_sort))
            }
            // WI-20261130-C77F3 — a goal of a dictionary spec held to ONE provider: a slot
            // condition's (`O: Ord[T]`), asked of the provider a type binds at `O`. "No impl
            // provides `Ord`" read as the spec's having no provider at all, beside `String`'s
            // own `Ord` at the very binding; it is that provider that has none.
            None if let Some(carrier) = goal.carrier.as_ref().filter(|c| {
                c.at_slot && (is_sort_param_symbol(kb, c.sort) || !kb.has_kind(c.sort, crate::kb::SymbolKind::Sort))
            }) =>
            {
                format!(
                    "`{0}` is a type parameter, and no provider: the goal is a slot condition, \
                     asked of the provider the type binds at the named slot, and a slot bound to a \
                     parameter names none to ask; bind the slot to a provider of `{1}`",
                    kb.local_name_of(carrier.sort),
                    kb.qualified_name_of(goal.spec_sort),
                )
            }
            None if let Some(carrier) = goal.carrier.as_ref().filter(|c| c.at_slot) => {
                format!(
                    "`{0}` provides no `{1}` there: the goal is asked of that provider alone — \
                     the one a named requirement slot binds — and not of any other that \
                     provides `{1}`; bind the slot to a provider of it",
                    kb.qualified_name_of(carrier.sort),
                    kb.qualified_name_of(goal.spec_sort),
                )
            }
            // 077 S3b — a `SortDomain` asked at a sort the derivation DECLINED:
            // the sort has no domain, and the reason was recorded where it was declined (a field
            // whose type has none, `fill_derive`). Saying it here is the only place it is said
            // since the value face `<Sort>.domain`, which carried it, was removed; the advice
            // below — "declare `provides`" — cannot repair a field.
            None if let Some((sort, reason)) = declined_domain_of(kb, goal) => {
                format!(
                    "`{0}` provides no `{1}`: {reason}",
                    kb.qualified_name_of(sort),
                    kb.qualified_name_of(goal.spec_sort),
                )
            }
            // `provides`, not `fact`: WI-20260917-S8JYF retired `fact Spec[…]` as a
            // provision, so advising it sent the author back to this same `NoMatch`.
            None => {
                let ground = goal.bindings.iter().all(|(_, v)| type_is_ground(kb, v));
                format!(
                    "no impl provides {0}; declare `provides {0}[…]` on the carrier or on a \
                     witness sort{1}",
                    kb.qualified_name_of(goal.spec_sort),
                    if ground {
                        String::new()
                    } else {
                        open_part_advice(kb, goal.spec_sort, ", or, ")
                    }
                )
            }
        };
        // WI-20261204-HHHCD (078 §2) — NO PROVISION ANSWERS, but where the goal still holds a
        // parameter or a variable (`MappedStream requires Iterable[C = S]` asked at a goal
        // that fixes no `S`), one may at the type it comes to stand for: UNDECIDED, which a
        // provision this is a condition of is not taken out for. A rigid — a type parameter
        // of the generic body the goal is asked in — is a type there ([`type_holds_open_part`]),
        // and what the body's requirements do not supply is not available.
        let goal_text = format_goal(kb, goal);
        return if goal_holds_open_part(kb, goal) {
            ResolutionResult::Undecided {
                goal_text,
                hint,
                spec: goal.spec_sort,
                forwarded: false,
            }
        } else {
            ResolutionResult::NoMatch {
                goal_text,
                hint,
                spec: goal.spec_sort,
                forwarded: false,
            }
        };
    }

    // WI-20261204-HHHCD (proposal 078 §2) — A CANDIDATE IS A PROVISION WHOSE CONDITIONS HOLD.
    // Every provision whose head matched is asked its conditions — its `:-` goals and its
    // provider's own `requires`, the PROVIDER half of the dictionary it would build — before
    // the ranking below sees it, by specificity tier ([`admit_candidates`]): one whose
    // condition no provider answers is no candidate, and one whose condition is undecided
    // is the error. The ranking is what 058 §3.6 and §3.8 already said it was, "among
    // candidates that already resolved": until this, the resolver ranked the heads, committed
    // to one and asked only ITS conditions (WI-869), so a condition chose nothing.
    let (candidates, mut admissions, order) = match admit_candidates(
        kb,
        goal,
        scope,
        stack,
        Asking {
            local_provider,
            pin,
            slot_pin,
            rung,
            at_call_goal,
        },
        candidates,
    ) {
        Ok(admitted) => admitted,
        Err(refusal) => {
            stack.pop();
            if at_call_goal {
                *report = refusal.report;
            }
            return refusal.result;
        }
    };

    // A PROVISION HOLDS, and the goal is still asked of the types it names (decided with the
    // user 2026-12-16: "We should refuse when load call, for each we can't find provider"):
    // `Desc[T = Cat]` under `Cat requires Animal`, where nothing provides `Animal`, is refused
    // though `AnimalDesc`'s `Desc[T = Animal]` holds at a `Cat` ([`unmet_requirement_of_a_
    // named_type`]).
    if let Some((refusal, top)) = unmet_requirement_of_a_named_type(kb, goal, scope, stack) {
        stack.pop();
        if at_call_goal {
            *report = Some(top);
        }
        return refusal;
    }

    // 078 §3.2 STEPS 3–5 (WI-861, WI-20261204-41GH9): specificity FIRST, then the default
    // rung, then the preference relation, each only at the tie the step before leaves. The
    // order is the rule — "a strictly-more-specific candidate wins silently; a default is a
    // fallback, not a competitor", and a preference fact never displaces a default — and
    // writing each as a fallback of the one before is what makes it unstateable the other way
    // round ([`silence_chooses`]).
    //
    // The tie names the candidates it stands among — not one a more specific candidate
    // outranks, nor, where defaults were kept, one that is no default — save where ranking was
    // not asked for at all.
    let mut tied: Option<Vec<usize>> = None;
    let mut preference = None;
    let ranked = if rung == DefaultRung::Unranked {
        sole_provider_in(kb, &candidates, &order)
    } else if rung == DefaultRung::Withhold {
        most_specific_in(&order).or_else(|| {
            tied = Some(maximal_in(&order));
            None
        })
    } else {
        most_specific_in(&order).or_else(|| {
            let at_top = maximal_in(&order);
            match silence_chooses(kb, goal, &candidates, &at_top) {
                Ok(i) => Some(i),
                Err(SilenceTie { among, gap }) => {
                    tied = Some(among);
                    preference = gap;
                    None
                }
            }
        })
    };
    let Some(chosen_index) = ranked else {
        stack.pop();
        // WI-843: `at_call_goal` is the SAME test step 0 used above, captured
        // before the push — a tie under a conditional witness's `:-` subgoal is
        // propagated verbatim to the caller, and no bracket there can reach it.
        let tied = tied.unwrap_or_else(|| (0..candidates.len()).collect());
        let candidates = tied.iter().map(|&i| candidates[i].impl_sort).collect();
        return ResolutionResult::Ambiguous {
            goal_text: format_goal(kb, goal),
            tie: InstanceTie {
                spec: goal.spec_sort,
                candidates,
                at_call_goal,
                // WI-456 — stamped by the level that OWNS the slot, on the way out
                // (the `err` arm of [`resolve_dictionary_slot`]); this level is the tie's
                // own and knows only that it tied.
                slot: None,
                preference,
            },
            forwarded: false,
        };
    };
    let admission = admissions.swap_remove(chosen_index);
    let Candidate {
        impl_sort: chosen_impl_sort,
        resolved_head_bindings: chosen_bindings,
        impl_subst: mut chosen_impl_subst,
        ..
    } = candidates
        .into_iter()
        .nth(chosen_index)
        .expect("the ranking chose among the candidates");
    drop(admissions);

    // Proposal 074 stage 3 — the provider chosen for a sort with a dictionary and no parameter
    // is the dictionary: it implements each body-less operation of the sort, directly or through
    // its providers ([`implements_operation`]), or a call through it would reach the sort's own
    // where it ran (`Mid provides Sp`, supplying no `name`, beside `W provides Mid`:
    // `drive() = Sp.name()`; an opaque `Handle provides Ticker` with no `now`). Through its
    // providers only in a call that runs for an argument (`Mid.other(m: Self)`'s), where an
    // argument says which one runs; each of them is held to the operation at its provision.
    // UNDECIDED, not `NoMatch` (WI-20261204-HHHCD): a provider answers, and cannot serve —
    // read as absent, the provision whose condition this is would be taken out for a rival.
    if let Some(op) = unsupplied_operation(kb, goal.spec_sort, chosen_impl_sort) {
        stack.pop();
        return ResolutionResult::undecided(
            kb,
            goal,
            format!(
                "its provider `{}` supplies no `{}` that runs, and `{}` has no body: give \
                 `{}` a member `{}`",
                kb.qualified_name_of(chosen_impl_sort),
                short_name_of(kb.qualified_name_of(op)),
                kb.qualified_name_of(op),
                kb.qualified_name_of(chosen_impl_sort),
                short_name_of(kb.qualified_name_of(op)),
            ),
        );
    }

    let (sub_goals, provider_half, written_slots, written_source) = match admission {
        // Proposal 073 §2 — the goal at the carrier's own instance of the sort that provides
        // it, resolved at admission ([`admit_one`]).
        Admission::OwnInstance { tree } => {
            stack.pop();
            return ResolutionResult::Resolved(tree.answering(goal.spec_sort));
        }
        Admission::Dictionary {
            sub_goals,
            provider_half,
            written_slots,
            written_source,
            filled_subst,
        } => {
            if let Some(filled) = filled_subst {
                chosen_impl_subst = filled;
            }
            (sub_goals, provider_half, written_slots, written_source)
        }
    };

    // THE SPEC HALF, the provider half having held at admission (WI-20260925-4ZZKZ's order:
    // the first failure is the one reported, and a provision's own conditions are "the only
    // thing that explains the refusal" — WI-869). The spec half is the spec's contract at
    // this provider, which the provision's load check already answered for at its own
    // parameters, so where it fails at a use site it fails BECAUSE a condition did:
    // `WeakOrd[Pair[Float, Int64]]`'s spec half needs `Eq[Float]` exactly because `Pair`'s
    // `:- WeakOrd[A]` does not hold at `Float`, and naming `Eq[Float]` told the author about
    // a consequence (MEASURED — `wi869 …a_total_comparison_of_a_float_pair_names_the_unmet_
    // condition`). It is not a condition, so it admits nothing: it is resolved for the
    // provider chosen, and its failure refuses the goal.
    let at = DictionaryAt {
        impl_sort: chosen_impl_sort,
        impl_subst: &chosen_impl_subst,
        bindings: &chosen_bindings,
        sub_goals: &sub_goals,
        written_slots,
        written_source,
    };
    let mut sub_resolutions: Vec<ResolvedRequiresNode> =
        Vec::with_capacity(sub_goals.goals.len());
    for i in 0..sub_goals.provider_half_start {
        match resolve_dictionary_slot(kb, scope, stack, &at, i, rung) {
            Ok(node) => sub_resolutions.push(node),
            Err(failure) => {
                stack.pop();
                let (result, failed_at) = failure.refusal(kb, goal, &sub_goals, i);
                if at_call_goal {
                    *report = Some(TopFailure {
                        provider: chosen_impl_sort,
                        at: failed_at,
                    });
                }
                return result;
            }
        }
    }
    stack.pop();

    sub_resolutions.extend(provider_half);
    let tree = if sub_resolutions.is_empty() {
        ResolvedRequiresNode::Leaf {
            impl_sort: chosen_impl_sort,
            spec_sort: goal.spec_sort,
            bindings: chosen_bindings,
        }
    } else {
        ResolvedRequiresNode::Conditional {
            impl_sort: chosen_impl_sort,
            spec_sort: goal.spec_sort,
            bindings: chosen_bindings,
            sub_resolutions: sub_resolutions.into(),
            labels: None,
        }
    };
    ResolutionResult::Resolved(tree)
}

/// WI-20261204-HHHCD — what admitting a provision built, for the provision the ranking then
/// chooses: its conditions held, and their resolutions are the dictionary's provider half.
enum Admission<'w> {
    /// Proposal 073 §2 — the provider is a sort with abstract values providing the goal's
    /// spec for its own carriers, and the goal is the carrier's own instance of that sort
    /// ([`carrier_own_instance_goal`]): its resolution.
    OwnInstance { tree: ResolvedRequiresNode },
    /// A dictionary: every sub-goal it bundles, the provider half's resolutions, and the
    /// slot selections the provider was written with (a bracket's, a carrier's, or the
    /// enclosing instance's — [`LocalProvider::slots_for`]).
    Dictionary {
        sub_goals: DictSubGoals,
        provider_half: Vec<ResolvedRequiresNode>,
        written_slots: &'w [SlotSelection],
        written_source: SlotPinSource,
        /// WI-20261204-41GH9 — the candidate's match with its left-out named slots filled
        /// ([`fill_silent_slots`]), where any was: the dictionary is built at it.
        filled_subst: Option<SmallVec<[(Symbol, Value); 2]>>,
    },
}

/// WI-20261204-HHHCD — a refusal [`admit_candidates`] reaches, with the [`TopFailure`] the
/// goal's top frame records for it.
struct AdmissionRefusal {
    result: ResolutionResult,
    report: Option<TopFailure>,
}

/// What asking one provision's conditions answered ([`admit_one`]).
enum Verdict<'w> {
    /// Every condition holds: a candidate.
    Holds(Admission<'w>),
    /// A condition no provider answers (`NoMatch`): no candidate.
    NotAvailable(Absent),
    /// A condition that ties, cycles or is undecided below, or a slot this provision cannot
    /// fill here: the goal's error, whatever the other provisions say.
    Undecided(Unmet),
}

/// A failed condition, classified ([`classify`]): what it makes its provision, short of holding.
enum Failed {
    NotAvailable(Absent),
    Undecided(Unmet),
}

impl Failed {
    fn verdict<'w>(self) -> Verdict<'w> {
        match self {
            Failed::NotAvailable(a) => Verdict::NotAvailable(a),
            Failed::Undecided(u) => Verdict::Undecided(u),
        }
    }
}

/// A provision taken out of the candidates: a condition of it that no provider answers, at a
/// goal that is the type it will be — the condition's `NoMatch`, by its parts, so that it is
/// one and nothing else.
struct Absent {
    provider: Symbol,
    /// The condition, where it is one goal (an alternative clause's is not).
    condition: Option<SortGoal>,
    goal_text: String,
    hint: String,
    spec: Symbol,
    forwarded: bool,
    at: FailedAt,
}

impl Absent {
    /// The goal's refusal for this provision alone: its condition's `NoMatch`, and its
    /// [`TopFailure`] — what one provision whose head matched has always been refused with.
    fn refusal(self) -> AdmissionRefusal {
        AdmissionRefusal {
            result: ResolutionResult::NoMatch {
                goal_text: self.goal_text,
                hint: self.hint,
                spec: self.spec,
                forwarded: self.forwarded,
            },
            report: Some(TopFailure {
                provider: self.provider,
                at: self.at,
            }),
        }
    }
}

/// A provision undecided here, and why: the failure as the resolver produced it, and where the
/// provision's resolution failed.
struct Unmet {
    provider: Symbol,
    failure: ResolutionResult,
    at: FailedAt,
    /// The condition holds a part nothing fixes yet ([`goal_holds_open_part`]): undecided
    /// because the goal is not yet the type it will be, as a call that fixes too little is.
    open: bool,
}

impl Unmet {
    /// The goal's refusal for this provision alone: its failure as it came, and its
    /// [`TopFailure`] — what one provision whose head matched has always been refused with.
    fn refusal(self) -> AdmissionRefusal {
        AdmissionRefusal {
            result: self.failure,
            report: Some(TopFailure {
                provider: self.provider,
                at: self.at,
            }),
        }
    }
}

/// What a goal's frame hands each provision it asks ([`admit_one`]): the locality, the pins
/// and the rung `resolve_inner` was called with, and whether the goal is the call's own.
#[derive(Clone, Copy)]
struct Asking<'w> {
    local_provider: Option<LocalProvider<'w>>,
    pin: Option<&'w InstanceSelection>,
    slot_pin: Option<(&'w SlotSelection, SlotPinSource)>,
    rung: DefaultRung,
    at_call_goal: bool,
}

/// WI-20261204-HHHCD (proposal 078 §2) — the candidates of `goal` among the provisions whose
/// heads matched (`candidates`): each provision whose conditions hold, with what admitting it
/// built ([`Admission`]) and the specificity order among those kept (`[i][j]`: `i` is
/// strictly more specific than `j`), in the order given.
///
/// BY SPECIFICITY TIER, the most specific first: a provision is asked only where no strictly
/// more specific provision is a candidate. A strictly more specific candidate wins anyway
/// (058 §3.2), so where every condition asked is decided this is what asking every
/// provision's conditions would answer; it differs in never asking a provision such a
/// candidate already beats — whose condition may re-enter the goal (`AnimalDesc provides
/// Desc[T = Animal] :- Desc[T = Dog]` beside `Dog`'s own, `wi_9wvt7_review5_test`) or be
/// undecided, and must not refuse a call it would lose. Under [`DefaultRung::Unranked`]
/// specificity chooses nothing, so only a provision of the SAME provider beats another there:
/// the tier then orders one provider's rows, never two providers.
///
/// WI-857's LOCALITY (058 §3.8; 078 §3.2 step 3): inside provider `W`'s dictionary, `W`'s
/// own provision of a sub-goal answers where no candidate is more specific than it — a
/// tie-break, never a win over a better rival. Its own rows are asked first, with the rivals
/// more specific than one of them, and the other rivals only where none of its own holds
/// unbeaten: a rival no own row can lose to is not asked about a goal `W` answers. Asked
/// after its conditions, an own row whose condition is not available hands the goal to a
/// rival, and a more specific rival whose condition is not available beats nothing.
///
/// A condition that is NOT AVAILABLE takes its provision out; one that is UNDECIDED refuses
/// the goal ([`Verdict`]). Where no provision holds, the refusal names each with its unmet
/// condition ([`no_provision_holds`]).
///
/// The caller holds `goal` on `stack`; this pushes and pops only what it resolves.
#[allow(clippy::type_complexity)]
fn admit_candidates<'w>(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
    asking: Asking<'w>,
    candidates: Vec<Candidate>,
) -> Result<(Vec<Candidate>, Vec<Admission<'w>>, Vec<Vec<bool>>), AdmissionRefusal> {
    let n = candidates.len();
    // One provision is its own tier, and its failure is reported as it always was.
    if n == 1 {
        return match admit_one(kb, goal, scope, stack, asking, &candidates[0]) {
            Verdict::Holds(admission) => Ok((candidates, vec![admission], vec![vec![false]])),
            Verdict::NotAvailable(absent) => Err(absent.refusal()),
            Verdict::Undecided(unmet) => Err(unmet.refusal()),
        };
    }
    let order = specificity_order(kb, &candidates);
    let own: Vec<bool> = match asking.local_provider {
        Some(local) => {
            let w = kb.canonical_sort_sym(local.sort);
            candidates
                .iter()
                .map(|c| kb.canonical_sort_sym(c.impl_sort) == w)
                .collect()
        }
        None => vec![false; n],
    };
    let mut walk = TierWalk {
        candidates: &candidates,
        order: &order,
        asked: vec![false; n],
        held: (0..n).map(|_| None).collect(),
        unmet: Vec::new(),
        undecided: Vec::new(),
    };
    let everything = vec![true; n];
    if own.contains(&true) {
        let first: Vec<bool> = (0..n)
            .map(|i| own[i] || (0..n).any(|o| own[o] && order[i][o]))
            .collect();
        walk.run(kb, goal, scope, stack, asking, &first)?;
        let own_answers = (0..n).any(|i| {
            own[i]
                && walk.held[i].is_some()
                && !(0..n).any(|j| walk.held[j].is_some() && order[j][i])
        });
        if !own_answers {
            walk.run(kb, goal, scope, stack, asking, &everything)?;
        }
    } else {
        walk.run(kb, goal, scope, stack, asking, &everything)?;
    }
    let TierWalk {
        held,
        unmet,
        undecided,
        ..
    } = walk;
    let held_at: Vec<usize> = (0..n).filter(|&i| held[i].is_some()).collect();
    if !undecided.is_empty() {
        let mut tied: Vec<usize> = held_at.iter().copied().chain(undecided.iter().map(|(i, _)| *i)).collect();
        if tied.len() == 1 {
            let (_, only) = undecided.into_iter().next().expect("one");
            return Err(only.refusal());
        }
        tied.sort_unstable();
        return Err(AdmissionRefusal {
            result: ResolutionResult::Ambiguous {
                goal_text: format_goal(kb, goal),
                tie: InstanceTie {
                    spec: goal.spec_sort,
                    candidates: tied.iter().map(|&i| candidates[i].impl_sort).collect(),
                    at_call_goal: asking.at_call_goal,
                    slot: None,
                    preference: None,
                },
                forwarded: false,
            },
            report: None,
        });
    }
    if held_at.is_empty() {
        return Err(no_provision_holds(kb, goal, unmet));
    }
    let local: Vec<usize> = held_at
        .iter()
        .copied()
        .filter(|&i| own[i] && held_at.iter().all(|&j| !order[j][i]))
        .collect();
    let keep = if local.is_empty() { held_at } else { local };
    let kept_order: Vec<Vec<bool>> = keep
        .iter()
        .map(|&i| keep.iter().map(|&j| order[i][j]).collect())
        .collect();
    let mut kept = Vec::with_capacity(keep.len());
    let mut admissions = Vec::with_capacity(keep.len());
    for (i, (c, admission)) in candidates.into_iter().zip(held).enumerate() {
        if let (true, Some(admission)) = (keep.contains(&i), admission) {
            kept.push(c);
            admissions.push(admission);
        }
    }
    Ok((kept, admissions, kept_order))
}

/// [`admit_candidates`]'s walk down the specificity order: what has been asked, what holds,
/// and what did not.
struct TierWalk<'c, 'w> {
    candidates: &'c [Candidate],
    order: &'c [Vec<bool>],
    asked: Vec<bool>,
    held: Vec<Option<Admission<'w>>>,
    unmet: Vec<Absent>,
    /// Provisions undecided in a way that is the CALL's under-determination, not an error of
    /// their own ([`TierWalk::run`]): the goal is reported as the tie among them and the ones
    /// that hold.
    undecided: Vec<(usize, Unmet)>,
}

impl<'w> TierWalk<'_, 'w> {
    /// Are the head-matching provisions of two providers or more?
    fn two_providers(&self, kb: &KnowledgeBase) -> bool {
        let first = kb.canonical_sort_sym(self.candidates[0].impl_sort);
        self.candidates
            .iter()
            .any(|c| kb.canonical_sort_sym(c.impl_sort) != first)
    }

    /// Ask the provisions `within` not yet asked, a tier at a time: those no other such
    /// provision is more specific than, each unless a held one beats it.
    fn run(
        &mut self,
        kb: &mut KnowledgeBase,
        goal: &SortGoal,
        scope: &ResolutionScope<'_>,
        stack: &mut GoalStack,
        asking: Asking<'w>,
        within: &[bool],
    ) -> Result<(), AdmissionRefusal> {
        let n = self.candidates.len();
        let unranked = asking.rung == DefaultRung::Unranked;
        loop {
            let pending: Vec<usize> = (0..n).filter(|&i| within[i] && !self.asked[i]).collect();
            if pending.is_empty() {
                return Ok(());
            }
            let tier: Vec<usize> = pending
                .iter()
                .copied()
                .filter(|&i| pending.iter().all(|&j| !self.order[j][i]))
                .collect();
            if tier.is_empty() {
                return Err(cyclic_specificity(kb, goal, self.candidates, &pending));
            }
            for i in tier {
                self.asked[i] = true;
                let beaten = (0..n).any(|j| {
                    self.held[j].is_some()
                        && self.order[j][i]
                        && (!unranked
                            || same_sort_canonical(
                                kb,
                                self.candidates[j].impl_sort,
                                self.candidates[i].impl_sort,
                            ))
                });
                if beaten {
                    continue;
                }
                match admit_one(kb, goal, scope, stack, asking, &self.candidates[i]) {
                    Verdict::Holds(admission) => self.held[i] = Some(admission),
                    Verdict::NotAvailable(u) => self.unmet.push(u),
                    // Where the provision's condition holds a part nothing fixes yet, or where
                    // ranking is not asked for (a value chose the provider and does not carry
                    // it, so only a sole provider answers), an undecided provision beside
                    // another is the call's own question — which of them — and is answered as
                    // the tie among them, whose repair is to say which. Otherwise it is the
                    // provision's error.
                    Verdict::Undecided(u) if u.open || (unranked && self.two_providers(kb)) => {
                        self.undecided.push((i, u));
                    }
                    Verdict::Undecided(u) => return Err(undecided_beside_others(kb, goal, u)),
                }
            }
        }
    }
}

/// Specificity is a partial order on provisions' heads ([`heads_more_specific`]), so every set of
/// them has a most specific member; provisions none of which is that, each more specific
/// than another, are a defect of the order and refused as one rather than asked in an order
/// it does not give.
fn cyclic_specificity(
    kb: &KnowledgeBase,
    goal: &SortGoal,
    candidates: &[Candidate],
    pending: &[usize],
) -> AdmissionRefusal {
    let names: Vec<String> = pending
        .iter()
        .map(|&i| format!("`{}`", kb.qualified_name_of(candidates[i].impl_sort)))
        .collect();
    AdmissionRefusal {
        result: ResolutionResult::undecided(
            kb,
            goal,
            format!(
                "the provisions of `{}` by {} each have another more specific than it, so \
                 none is asked first: the specificity order among their heads is cyclic",
                kb.qualified_name_of(goal.spec_sort),
                names.join(", "),
            ),
        ),
        report: None,
    }
}

/// The refusal of a goal one of whose head-matching provisions is undecided, beside others.
/// A tie, a cycle or a scope's two requirements beneath it is returned as it came — each has
/// readers of its own, and naming the tie names why. A slot the provision cannot fill here
/// ([`FailedAt::Refused`]) is said about this provision, since the others are what would
/// otherwise have answered.
fn undecided_beside_others(kb: &KnowledgeBase, goal: &SortGoal, u: Unmet) -> AdmissionRefusal {
    if !matches!(u.at, FailedAt::Refused) {
        return u.refusal();
    }
    let hint = format!(
        "`{}` provides `{}` at this goal's head and cannot be asked here: {}. A provision that \
         cannot be asked makes the goal an error, as an undecided condition does; it is not \
         taken out of the provisions whose heads match (proposal 078 §2)",
        kb.qualified_name_of(u.provider),
        kb.qualified_name_of(goal.spec_sort),
        account_of_unmet(kb, &u.failure),
    );
    AdmissionRefusal {
        result: ResolutionResult::undecided(kb, goal, hint),
        report: Some(TopFailure {
            provider: u.provider,
            at: u.at,
        }),
    }
}

/// The refusal of a goal none of whose head-matching provisions holds. With one, its own
/// failure, as before. With more, the FIRST one's — its unmet condition's goal and spec, and
/// its [`TopFailure`], so every reader classifies it as it classifies one provision's — with a
/// hint that names each provision and its unmet condition.
fn no_provision_holds(kb: &KnowledgeBase, goal: &SortGoal, absent: Vec<Absent>) -> AdmissionRefusal {
    let mut named: Vec<String> = Vec::with_capacity(absent.len());
    for a in &absent {
        let condition = match &a.condition {
            Some(condition) => format!("`{}`", format_goal(kb, condition)),
            None => "one of its alternative conditions".to_string(),
        };
        let line = format!(
            "`{}` holds only where {condition} does ({})",
            kb.qualified_name_of(a.provider),
            a.hint,
        );
        if !named.contains(&line) {
            named.push(line);
        }
    }
    let several = absent.len() > 1;
    let mut first = absent.into_iter().next().expect("a goal with no candidate took one out");
    if several {
        first.hint = format!(
            "no provision of `{}` whose head matches holds here: {}",
            kb.qualified_name_of(goal.spec_sort),
            named.join("; ")
        );
    }
    first.refusal()
}

/// What a provision's failed condition says about itself, for a refusal that has already named
/// the condition: a `NoMatch`'s or an `Undecided`'s own hint — the condition failed beneath the
/// provision, which the refusal says, so [`describe_resolution_failure`]'s "beneath it" wording
/// for a forwarded one would say it twice — and the tie's or the cycle's account otherwise.
fn account_of_unmet(kb: &KnowledgeBase, failure: &ResolutionResult) -> String {
    match failure {
        ResolutionResult::NoMatch { hint, .. } | ResolutionResult::Undecided { hint, .. } => hint.clone(),
        other => describe_resolution_failure(kb, other),
    }
}

/// What one failed condition of provision `c` makes it: NOT AVAILABLE where no provider answers
/// a goal that is the type it will be (`NoMatch`, nothing open in it), UNDECIDED otherwise — a
/// tie, a cycle, a refusal of what was written, or a goal with a part nothing fixes yet
/// ([`goal_holds_open_part`]), which a `NoMatch` beneath it does not decide.
fn classify(
    kb: &KnowledgeBase,
    c: &Candidate,
    failure: ResolutionResult,
    condition: Option<SortGoal>,
    at: FailedAt,
) -> Failed {
    let open = condition.as_ref().is_some_and(|g| goal_holds_open_part(kb, g));
    match failure {
        ResolutionResult::NoMatch {
            goal_text,
            hint,
            spec,
            forwarded,
        } if !open => Failed::NotAvailable(Absent {
            provider: c.impl_sort,
            condition,
            goal_text,
            hint,
            spec,
            forwarded,
            at,
        }),
        failure => Failed::Undecided(Unmet {
            provider: c.impl_sort,
            failure,
            at,
            open,
        }),
    }
}

/// A provision's failed conditions, asked in turn ([`admit_one`]): the first that is not
/// available decides at once; an undecided one is remembered while the rest are asked, since
/// one not available among them still decides.
#[derive(Default)]
struct Conditions {
    first_undecided: Option<Unmet>,
}

impl Conditions {
    /// Record one failed condition: the [`Absent`] where it decides the provision.
    #[must_use]
    fn failed(
        &mut self,
        kb: &KnowledgeBase,
        c: &Candidate,
        failure: ResolutionResult,
        condition: Option<SortGoal>,
        at: FailedAt,
    ) -> Option<Absent> {
        match classify(kb, c, failure, condition, at) {
            Failed::NotAvailable(absent) => Some(absent),
            Failed::Undecided(u) => {
                self.first_undecided.get_or_insert(u);
                None
            }
        }
    }

    /// The undecided condition remembered, if any — taken, so the conditions asked after it
    /// start again.
    fn take_undecided(&mut self) -> Option<Unmet> {
        self.first_undecided.take()
    }

    /// Record an undecided condition the caller classified itself (an alternative clause).
    fn undecided_clause(&mut self, u: Unmet) {
        self.first_undecided.get_or_insert(u);
    }

    /// The provision's verdict once every condition was asked and none was not available:
    /// undecided where one was, else what holding built.
    fn verdict<'w>(self, holds: impl FnOnce() -> Admission<'w>) -> Verdict<'w> {
        match self.first_undecided {
            Some(u) => Verdict::Undecided(u),
            None => Verdict::Holds(holds()),
        }
    }
}

/// Ask one head-matching provision's conditions: its provider half — the provision's `:-`
/// goals and its provider's own `requires`, as the dictionary lays them out — then, where the
/// provision is written as alternative clauses (066 §7), whether one of them holds.
fn admit_one<'w>(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
    asking: Asking<'w>,
    c: &Candidate,
) -> Verdict<'w> {
    let Asking {
        local_provider,
        pin,
        slot_pin,
        rung,
        at_call_goal,
    } = asking;
    // A condition that is not available makes the provision no candidate, whichever of its
    // conditions it is; one that is undecided is remembered and the rest are asked, so a
    // provision `:- A, B` is judged as `:- B, A` is ([`Conditions`]).
    let mut conditions = Conditions::default();
    // Proposal 073 §2 — a spec that a sort with abstract values provides for its own
    // carriers (`Stream provides Iterable[C = Self]`) is, at a carrier of that sort, the
    // carrier's own instance of that sort ([`carrier_own_instance_goal`]): `Iterable[C =
    // List]` is `List`'s `Stream`, whose member answers and whose frame `Stream`'s default
    // bodies run at. The provision's own conditions hold first (`Mid provides Top[C = Self]
    // :- Tag[T = T]` at a `Mid[T = String]` owes `Tag[T = String]`), and then the goal at the
    // carrier, which is what the provision answers with: where that is not available, the
    // provision answers nothing here, as where a condition is not.
    if let Some(at_carrier) = carrier_own_instance_goal(kb, goal, c.impl_sort, &c.impl_subst) {
        for condition in candidate_provider_sub_goals(kb, c.impl_sort, &c.impl_subst, goal.spec_sort) {
            match resolve_inner(
                kb,
                &condition,
                scope,
                stack,
                None,
                None,
                DefaultRung::Consult,
                &mut None,
            ) {
                ResolutionResult::Resolved(_) => {}
                failure => {
                    let at = FailedAt::Slot {
                        goal: condition.clone(),
                        provider_half: true,
                    };
                    if let Some(absent) = conditions.failed(kb, c, failure, Some(condition), at) {
                        return Verdict::NotAvailable(absent);
                    }
                }
            }
        }
        if let Some(undecided) = conditions.take_undecided() {
            return Verdict::Undecided(undecided);
        }
        return match resolve_inner(
            kb,
            &at_carrier,
            scope,
            stack,
            None,
            None,
            DefaultRung::Consult,
            &mut None,
        ) {
            ResolutionResult::Resolved(tree) => Verdict::Holds(Admission::OwnInstance { tree }),
            // The goal at the carrier is the call's own, restated: a tie there is the call's,
            // which its bracket breaks (`Mid.get[Mid = SideA](box(n: 7))`).
            ResolutionResult::Ambiguous {
                goal_text,
                mut tie,
                forwarded,
            } if at_call_goal && goal_text == format_goal(kb, &at_carrier) => {
                tie.at_call_goal = true;
                let failure = ResolutionResult::Ambiguous {
                    goal_text,
                    tie,
                    forwarded,
                };
                classify(kb, c, failure, Some(at_carrier), FailedAt::AtCarrier).verdict()
            }
            failure => classify(kb, c, failure, Some(at_carrier), FailedAt::AtCarrier).verdict(),
        };
    }

    // WI-20261204-41GH9 (078 §3) — A NAMED SLOT THE CALL LEAVES OUT, of a provider asked at a
    // call with no value of the spec, is silence, filled by the ladder against every
    // requirement bearing on it ([`fill_silent_slots`]); the provision is asked at the match so
    // completed. `SortedSet`'s `O` at `Set.empty[T = Int64]()`.
    let filled: Candidate;
    let mut filled_subst = None;
    let mut answered_slots: Vec<(usize, ResolvedRequiresNode)> = Vec::new();
    let c = match fill_silent_slots(kb, goal, scope, stack, rung, pin, c) {
        SilentSlots::Unchanged => c,
        SilentSlots::Filled { impl_subst, answered } => {
            answered_slots = answered;
            filled_subst = Some(impl_subst.clone());
            filled = Candidate {
                impl_sort: c.impl_sort,
                resolved_head_bindings: c.resolved_head_bindings.clone(),
                impl_subst,
                row: c.row,
            };
            &filled
        }
        SilentSlots::Failed(failed) => return failed.verdict(),
    };

    // WI-857/WI-866 — the producer/consumer contract is asserted INSIDE
    // `dict_sub_goals` now, against the layout it actually built, so this list cannot
    // reach the loop below disagreeing with what `dict_layout` counts. It CAUGHT the
    // last violation while it lived here: the `EffectsRuntime` anchor was dropped from
    // the provider half while the layout counted it (144 dictionaries across the
    // suite), which the green suite hid because none of those dictionaries reached a
    // frame push.
    let sub_goals = dict_sub_goals(
        kb,
        goal,
        c.impl_sort,
        &c.impl_subst,
        &c.resolved_head_bindings,
        scope.sigma.map_or(&[], |s| s.param_rigids),
    );
    // The pin's own slot selections, and who wrote them: at the call's goal a bracket; one
    // level in, whoever wrote the pin that got us here — a carrier's nested selection is
    // still the carrier's.
    // With no pin of its own, a sub-goal that locality answered with the enclosing
    // witness INSTANCE reads that instance's slots ([`LocalProvider`]).
    let inherited = match pin {
        None => local_provider.and_then(|l| l.slots_for(kb, c.impl_sort, &c.impl_subst)),
        Some(_) => None,
    };
    let (written_slots, written_source): (&'w [SlotSelection], SlotPinSource) = match inherited {
        Some(from_enclosing) => from_enclosing,
        None => (
            pin.map_or(&[], |p| &p.slots),
            match slot_pin {
                Some((_, source)) if !at_call_goal => source,
                _ => SlotPinSource::Bracket,
            },
        ),
    };
    let at = DictionaryAt {
        impl_sort: c.impl_sort,
        impl_subst: &c.impl_subst,
        bindings: &c.resolved_head_bindings,
        sub_goals: &sub_goals,
        written_slots,
        written_source,
    };
    let mut provider_half: Vec<ResolvedRequiresNode> =
        Vec::with_capacity(sub_goals.goals.len() - sub_goals.provider_half_start);
    for i in sub_goals.provider_half_start..sub_goals.goals.len() {
        // A left-out slot the caller's own requirement answers ([`fill_silent_slots`]): its
        // entries, and the conditions at it, are that requirement's dictionary.
        if let Some((_, node)) = answered_slots
            .iter()
            .find(|(j, _)| *j == i - sub_goals.provider_half_start)
        {
            provider_half.push(node.clone());
            continue;
        }
        match resolve_dictionary_slot(kb, scope, stack, &at, i, rung) {
            Ok(node) => provider_half.push(node),
            Err(SlotFailure::Beneath(failure)) => {
                let condition = sub_goals.goals[i].clone();
                let at = FailedAt::Slot {
                    goal: condition.clone(),
                    provider_half: true,
                };
                if let Some(absent) = conditions.failed(kb, c, failure, Some(condition), at) {
                    return Verdict::NotAvailable(absent);
                }
            }
            // The provider cannot fill a named slot of its own here — its carrier's type
            // leaves it erased, untied or unwritten: no absence of a provider (the failure is
            // an `Undecided`), so never a provision taken out for another to answer.
            Err(refused @ SlotFailure::Refused(_)) => {
                let (failure, at) = refused.refusal(kb, goal, &sub_goals, i);
                if let Some(absent) = conditions.failed(kb, c, failure, None, at) {
                    return Verdict::NotAvailable(absent);
                }
            }
        }
    }
    // Proposal 066 §7 — TWO OR MORE CLAUSES OF THIS SPEC ARE ALTERNATIVES: the
    // provision holds iff ONE clause's conditions resolve. They fill no slot (no body
    // reads them), so the trees are dropped. A clause is not available where one of its
    // conditions is not; the provision, where every clause is not — then reported by the
    // first clause's failure, forwarded as a failure of a sub-goal of this one. A clause that
    // neither holds nor is not available leaves the provision undecided.
    if let Some(groups) = alternative_condition_goals(kb, c.impl_sort, &c.impl_subst, goal.spec_sort) {
        let here = at.here();
        let mut first_absent: Option<Absent> = None;
        let mut first_undecided: Option<Unmet> = None;
        let mut holds = false;
        for group in &groups {
            let mut group_absent: Option<Absent> = None;
            let mut group_undecided: Option<Unmet> = None;
            for sg in group {
                match resolve_inner(
                    kb,
                    sg,
                    scope,
                    stack,
                    Some(here),
                    None,
                    DefaultRung::Consult,
                    &mut None,
                ) {
                    ResolutionResult::Resolved(_) => {}
                    err => match classify(kb, c, err.forwarded(), Some(sg.clone()), FailedAt::Alternatives) {
                        Failed::NotAvailable(mut absent) => {
                            // An alternative clause is reported as one, not by its goal.
                            absent.condition = None;
                            group_absent = Some(absent);
                            break;
                        }
                        Failed::Undecided(u) => {
                            group_undecided.get_or_insert(u);
                        }
                    },
                }
            }
            match (group_absent, group_undecided) {
                (Some(absent), _) => {
                    first_absent.get_or_insert(absent);
                }
                (None, Some(undecided)) => {
                    first_undecided.get_or_insert(undecided);
                }
                (None, None) => {
                    holds = true;
                    break;
                }
            }
        }
        // A clause none of whose conditions failed held, which set `holds`; so where none held,
        // one failed, and it decides as above.
        if !holds {
            if let Some(undecided) = first_undecided {
                conditions.undecided_clause(undecided);
            } else if let Some(absent) = first_absent {
                return Verdict::NotAvailable(absent);
            }
        }
    }
    let holds = || Admission::Dictionary {
        sub_goals,
        provider_half,
        written_slots,
        written_source,
        filled_subst,
    };
    conditions.verdict(holds)
}

/// What [`fill_silent_slots`] did to a candidate's match.
enum SilentSlots {
    /// Nothing to fill: no named slot left out, a value of the spec at hand, or a ranking
    /// not asked for.
    Unchanged,
    /// The match with each left-out named slot bound to the provider the ladder chose; and,
    /// for a slot the enclosing scope's own requirement answers (`mk[E]() requires Ord[T =
    /// E]`), which no provider names, the resolution of each chain entry bearing on it, by
    /// its index in the provider's chain.
    Filled {
        impl_subst: SmallVec<[(Symbol, Value); 2]>,
        answered: Vec<(usize, ResolvedRequiresNode)>,
    },
    /// A slot whose requirements no provider answers (the provision is no candidate), or one
    /// the ladder leaves undecided.
    Failed(Failed),
}

/// WI-20261204-41GH9 (proposal 078 §3) — THE PROVIDER CHOSEN IS BUILT AS A CALL NAMING IT
/// WOULD BE, ITS LEFT-OUT SLOT FILLED AGAINST ALL ITS REQUIREMENTS.
///
/// A provider with values of its own whose provision does not bind one of its named slots in
/// its head (`SortedSet provides Set[T = T] :- O: Ord[T]`, `requires O: WeakOrd[T]`), asked at
/// a goal with no value of the spec — `Set.empty[T = Int64]()`, where nothing carries `O` — has
/// that slot left out by the call. It is silence, as a construction's omitted slot is (WI-1094),
/// and the ladder answers it, against every requirement bearing on it here: the sort's own
/// (`O: WeakOrd[T]`) and the provision's slot conditions (`O: Ord[T]`, 079). Where they form
/// one refinement chain they are one goal at the strongest spec, ranked by its default and its
/// facts (`Ord[T = Int64]`: `Int64`'s own). Filled from the weaker first, `O` would be a coarse
/// `WeakOrd` and the condition would fail where a full `Ord` exists (the review's `Key` /
/// `Full` probe). Where they are of unrelated specs (`O: WeakOrd[T]` beside `:- O: Hash[T]`),
/// the question belongs to neither spec's ranking: a provider of all of them answers where it
/// is the only one, and two or more are the tie, naming them (the user, 2026-12-05).
///
/// What the answer says of the provision: a requirement no provider answers makes it no
/// candidate (not available); a tie or an open part makes it undecided ([`classify`]).
/// A slot a value carries, a bracket writes, or a signature quantified never reaches here: the
/// match binds it, or the goal has a carrier. Under [`DefaultRung::Unranked`] — a choice a
/// value made and does not carry — nothing is filled, and the slot is refused as before.
fn fill_silent_slots(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
    rung: DefaultRung,
    pin: Option<&InstanceSelection>,
    c: &Candidate,
) -> SilentSlots {
    // No value of the spec: no carrier, or the one a call's bracket names — `Set.empty[Set =
    // SortedSet]()`, whose carrier is the provider it selects, its type written nowhere. A
    // value's carrier writes the slot or quantifies it, and the match reads it from there. And
    // no binding of the goal is a value of the provider either: `Pick[C = Tagged[T = String, O
    // = ByLength]]` against a head that leaves `O` out is a value whose `O` the head cannot
    // reach, refused as such ([`CarriedSlot::NotInHead`]), not silence.
    let no_value = match &goal.carrier {
        None => true,
        Some(carrier) => {
            !carrier.at_slot
                && pin
                    .and_then(InstanceSelection::witness)
                    .is_some_and(|w| same_sort_canonical(kb, w, c.impl_sort))
        }
    } && !goal.bindings.iter().any(|(_, v)| {
        sort_instance_parts(kb, v).is_some_and(|(sort, _)| same_sort_canonical(kb, sort, c.impl_sort))
    });
    if rung != DefaultRung::Consult || !no_value {
        return SilentSlots::Unchanged;
    }
    let slots: Vec<crate::kb::NamedRequirementSlot> = kb.named_requirement_slots(c.impl_sort).to_vec();
    if slots.is_empty() {
        return SilentSlots::Unchanged;
    }
    let impl_params = impl_param_symbols(kb, c.impl_sort);
    let left_out: Vec<(crate::kb::NamedRequirementSlot, Symbol)> = slots
        .into_iter()
        .filter_map(|slot| {
            let binder = kb.local_name_of(slot.binder).to_string();
            if c.impl_subst.iter().any(|(k, _)| kb.local_name_of(*k) == binder) {
                return None;
            }
            let param = impl_params.iter().copied().find(|p| kb.local_name_of(*p) == binder)?;
            Some((slot, param))
        })
        .collect();
    // A provider with no values of its own (a witness) has its slots written by a bracket value
    // or an enclosing selection, and searched where nothing does ([`resolve_dictionary_slot`]).
    // Asked last: the constructor census scans the sorts.
    if left_out.is_empty()
        || !is_value_directed_provider(kb, &crate::kb::load::sorts_with_constructors(kb), c.impl_sort)
    {
        return SilentSlots::Unchanged;
    }
    let chain = provider_dispatch_chain(kb, c.impl_sort, goal.spec_sort);
    let goals = candidate_provider_sub_goals(kb, c.impl_sort, &c.impl_subst, goal.spec_sort);
    debug_assert_eq!(chain.len(), goals.len(), "a provider chain's entries are its sub-goals, one each");
    let mut impl_subst = c.impl_subst.clone();
    let mut answered: Vec<(usize, ResolvedRequiresNode)> = Vec::new();
    for (slot, param) in left_out {
        let binder = kb.local_name_of(slot.binder).to_string();
        // A slot the call's bracket WRITES (`[Set = TreeHashSet[Name, ByName]]`) is no silence:
        // the match is bound to the witness written, so the slot's conditions are asked of it,
        // as a carrier's type binding it would make them. A written witness with selections of
        // its own is left to the slot's own pin, which compares the two whole.
        if let Some(written) = pin
            .map_or(&[][..], |p| &p.slots[..])
            .iter()
            .find(|w| w.chain_index == slot.slot)
        {
            if let (Some(w), true) = (
                written.selection.witness(),
                written.selection.slots.is_empty() && written.selection.args.is_empty(),
            ) {
                impl_subst.push((param, Value::term(kb.make_sort_ref(w))));
            }
            continue;
        }
        // The requirements bearing on the slot: its own entry, and each slot condition at it,
        // with their indices in the chain.
        let mut bearing: Vec<SortGoal> = Vec::new();
        let mut at_chain: Vec<usize> = Vec::new();
        for (j, (entry, g)) in chain.iter().zip(goals.iter()).enumerate() {
            let at_slot = match entry.supply {
                SupplySource::SlotWitness { slot: s } => kb.local_name_of(s) == binder,
                _ => entry.binder.is_some_and(|b| kb.local_name_of(b) == binder),
            };
            if at_slot {
                bearing.push(SortGoal {
                    carrier: None,
                    ..g.clone()
                });
                at_chain.push(j);
            }
        }
        if bearing.is_empty() {
            continue;
        }
        let specs: Vec<Symbol> = bearing.iter().map(|g| kb.canonical_sort_sym(g.spec_sort)).collect();
        let strongest = specs
            .iter()
            .position(|&s| specs.iter().all(|&o| o == s || sort_refines(kb, s, o)));
        let provider = match strongest {
            Some(i) => {
                let asked = bearing[i].clone();
                match resolve_inner(kb, &asked, scope, stack, None, None, DefaultRung::Consult, &mut None) {
                    ResolutionResult::Resolved(tree) => match tree.impl_sort() {
                        Some(p) => p,
                        // ANSWERED BY THE ENCLOSING SCOPE'S OWN REQUIREMENT (078 §2: inside
                        // `mk[E]() requires Ord[T = E]` the body relies on what its signature
                        // requires): no provider to write into the match, so each entry bearing
                        // on the slot is answered from the scope, as the strongest was.
                        None => {
                            for (k, g) in bearing.iter().enumerate() {
                                match resolve_inner(kb, g, scope, stack, None, None, DefaultRung::Consult, &mut None) {
                                    ResolutionResult::Resolved(node) => answered.push((at_chain[k], node)),
                                    failure => {
                                        let at = FailedAt::Slot {
                                            goal: g.clone(),
                                            provider_half: true,
                                        };
                                        return SilentSlots::Failed(classify(kb, c, failure, Some(g.clone()), at));
                                    }
                                }
                            }
                            continue;
                        }
                    },
                    failure => {
                        let at = FailedAt::Slot {
                            goal: asked.clone(),
                            provider_half: true,
                        };
                        return SilentSlots::Failed(classify(kb, c, failure, Some(asked), at));
                    }
                }
            }
            None => match provider_of_all(kb, &bearing, scope, stack, c.impl_sort, slot) {
                Ok(p) => p,
                Err(failure) => {
                    let asked = bearing[0].clone();
                    let at = FailedAt::Slot {
                        goal: asked.clone(),
                        provider_half: true,
                    };
                    return SilentSlots::Failed(classify(kb, c, failure, Some(asked), at));
                }
            },
        };
        impl_subst.push((param, Value::term(kb.make_sort_ref(provider))));
    }
    if impl_subst.len() == c.impl_subst.len() && answered.is_empty() {
        SilentSlots::Unchanged
    } else {
        SilentSlots::Filled { impl_subst, answered }
    }
}

/// 078 §3 — the one provider answering every goal of `bearing`, requirements of UNRELATED specs
/// on one slot (`O: WeakOrd[T]` beside `:- O: Hash[T]`). Unranked: no spec's default or facts
/// rank a question that belongs to neither. `Err` with the tie where two or more answer, and
/// with the first goal's own failure where none does.
fn provider_of_all(
    kb: &mut KnowledgeBase,
    bearing: &[SortGoal],
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
    owner: Symbol,
    slot: crate::kb::NamedRequirementSlot,
) -> Result<Symbol, ResolutionResult> {
    let mut providers: Vec<Symbol> = Vec::new();
    for g in bearing {
        for cand in collect_provides_candidates(kb, g, None) {
            let p = kb.canonical_sort_sym(cand.impl_sort);
            if !providers.contains(&p) {
                providers.push(p);
            }
        }
    }
    let mut fits: Vec<Symbol> = Vec::new();
    for p in providers {
        let answers_all = bearing.iter().all(|g| {
            // Asked as the slot bound to `p` would be: the goal pinned to `p`, as a carrier's
            // type pins a slot it writes.
            let pin = SlotSelection {
                binder: slot.binder,
                owner,
                chain_index: slot.slot,
                selection: InstanceSelection {
                    spec_sort: g.spec_sort,
                    slot: SelectedSlot::Unnamed,
                    provider: SelectedProvider::Witness(p),
                    slots: Vec::new(),
                    args: Vec::new(),
                },
            };
            matches!(
                resolve_inner(
                    kb,
                    g,
                    scope,
                    stack,
                    None,
                    Some((&pin, SlotPinSource::Carrier)),
                    DefaultRung::Consult,
                    &mut None,
                ),
                ResolutionResult::Resolved(_)
            )
        });
        if answers_all {
            fits.push(p);
        }
    }
    match fits.as_slice() {
        [one] => Ok(*one),
        // No provider answers all of them — whatever each answers alone. NOT AVAILABLE where the
        // goals are the types they will be, undecided where one holds a part nothing fixes yet
        // ([`classify`], asked of the first goal by the caller).
        [] => Err(ResolutionResult::NoMatch {
            goal_text: bearing
                .iter()
                .map(|g| format_goal(kb, g))
                .collect::<Vec<_>>()
                .join(" and "),
            hint: "no provider answers all of them, and the slot they bear on is one provider"
                .to_string(),
            spec: bearing[0].spec_sort,
            forwarded: false,
        }),
        many => Err(ResolutionResult::Ambiguous {
            goal_text: bearing
                .iter()
                .map(|g| format_goal(kb, g))
                .collect::<Vec<_>>()
                .join(" and "),
            tie: InstanceTie {
                spec: bearing[0].spec_sort,
                candidates: many.iter().copied().collect(),
                at_call_goal: false,
                slot: None,
                preference: None,
            },
            forwarded: false,
        }),
    }
}

/// A provider's dictionary at one goal, as its slots are resolved: the provider, the match of
/// its provision's head, the sub-goals the dictionary bundles, and the slot selections it was
/// written with.
struct DictionaryAt<'c, 'w> {
    impl_sort: Symbol,
    impl_subst: &'c [(Symbol, Value)],
    bindings: &'c [(Symbol, Value)],
    sub_goals: &'c DictSubGoals,
    written_slots: &'w [SlotSelection],
    written_source: SlotPinSource,
}

impl DictionaryAt<'_, '_> {
    /// The provider as the LOCALITY of its own sub-goals (WI-857).
    fn here(&self) -> LocalProvider<'_> {
        LocalProvider {
            sort: self.impl_sort,
            slots: self.written_slots,
            source: self.written_source,
            impl_subst: self.impl_subst,
        }
    }
}

/// Why a dictionary slot did not resolve ([`resolve_dictionary_slot`]).
enum SlotFailure {
    /// The provider cannot serve the slot here — a named slot its carrier's type leaves
    /// erased, untied or unwritten: the account.
    Refused(String),
    /// The slot's goal failed beneath, the failure stamped with the named slot it was
    /// filling where this frame owns it.
    Beneath(ResolutionResult),
}

impl SlotFailure {
    /// The failure as the goal's refusal, and where the goal's top frame records it.
    fn refusal(
        self,
        kb: &KnowledgeBase,
        goal: &SortGoal,
        sub_goals: &DictSubGoals,
        i: usize,
    ) -> (ResolutionResult, FailedAt) {
        match self {
            // UNDECIDED, not `NoMatch` (WI-20261204-HHHCD): the provider answers and cannot
            // serve here, which is no absence — read as one, a provision whose condition this
            // is would be taken out of the candidates for a rival to answer.
            SlotFailure::Refused(hint) => (
                ResolutionResult::undecided(kb, goal, hint),
                FailedAt::Refused,
            ),
            SlotFailure::Beneath(failure) => (
                failure,
                FailedAt::Slot {
                    goal: sub_goals.goals[i].clone(),
                    provider_half: i >= sub_goals.provider_half_start,
                },
            ),
        }
    }
}

/// One slot of `at`'s dictionary: sub-goal `i` of [`DictSubGoals`], answered by what wrote
/// the slot — a bracket value, the carrier's type, the parameter it forwards — or searched,
/// with the provider as its locality.
fn resolve_dictionary_slot(
    kb: &mut KnowledgeBase,
    scope: &ResolutionScope<'_>,
    stack: &mut GoalStack,
    at: &DictionaryAt<'_, '_>,
    i: usize,
    rung: DefaultRung,
) -> Result<ResolvedRequiresNode, SlotFailure> {
    let provider_half_start = at.sub_goals.provider_half_start;
    let sg = &at.sub_goals.goals[i];
    // WI-857, the LOCALITY rule (058 §3.8): the sub-goals of the chosen provider's
    // dictionary see that provider FIRST. Once the spec half is bundled (see
    // `dict_sub_goals`), a bundled witness — the only lawful form of an
    // alternative ordering, since `Ord`'s inherited `gt`/`lt` are derived
    // from `compare` and a lone witness's dictionary would contradict itself —
    // provides both `Ord[C]` and `PartialOrd[C]`, so `PartialOrd[C]` has one
    // candidate inside EACH of two coexisting witnesses' chains and a global
    // search ties. The only right answer is witness-local. It depends on the
    // SELECTED provider and never on caller scope, so it introduces no
    // import-coupling.
    //
    // WI-456 — and what the CARRIER's type says about the slot, when it is one of the
    // chosen provider's named slots ([`carried_slot`]).
    let written = slot_pin_at(at.written_slots, i, provider_half_start);
    let named = i
        .checked_sub(provider_half_start)
        .and_then(|j| named_slot_at(kb, at.impl_sort, j));
    let frame = FrameEntries {
        head: scope.available_requires,
        tail: scope.sub_goal_requires,
    };
    let carried = named.map(|slot| {
        carried_slot(
            kb,
            at.impl_sort,
            slot,
            at.impl_subst,
            at.bindings,
            scope.sigma,
            frame,
        )
    });
    let binder_name = |kb: &KnowledgeBase| {
        named.map_or(String::new(), |s| kb.local_name_of(s.binder).to_string())
    };
    // WI-20260923-WN9P8 — A FORWARD IS ANSWERED FROM ITS PARAMETER'S OWN SLOT, and is
    // never searched: the scope's spec-keyed lookup below would take any entry that
    // covers the goal. A slot binding a bracket VALUE wrote (`written`) still
    // outranks it, as it outranks every carried reading.
    if written.is_none() {
        match &carried {
            Some(CarriedSlot::Forwarded(Some(held))) => {
                let answered = held.answer(kb, sg.spec_sort, |kb, e| {
                    requires_entry_covers_goal(kb, e, sg, scope.sigma)
                });
                return match answered {
                    // Answered HERE, without the recursion below: the slot is the
                    // caller's own dictionary, so there is no provider to choose and no
                    // sub-goal of its own, as for the `EffectsRuntime` anchor above.
                    // A forward is a named slot, so the provider half's.
                    Some((scope_index, projection)) => Ok(ResolvedRequiresNode::FromScope {
                        scope_index,
                        spec_sort: sg.spec_sort,
                        projection,
                    }),
                    None => Err(SlotFailure::Refused(format!(
                        "the carrier's type binds named slot `{}` of `{}` to a \
                         parameter whose dictionary in the enclosing scope \
                         (`requires {}`) does not answer it",
                        binder_name(kb),
                        kb.qualified_name_of(at.impl_sort),
                        render_requires_entry(kb, &held.slots[0].entry),
                    ))),
                };
            }
            Some(CarriedSlot::Untied(u)) => {
                return Err(SlotFailure::Refused(format!(
                    "the carrier's type binds {}",
                    u.render(kb)
                )));
            }
            _ => {}
        }
    }
    let sub_pin = match (&carried, written) {
        // Two producers of a slot pin, and like [`push_selection`]'s two they are not
        // ranked: they name the SAME instance — witness and nested selections alike —
        // or the goal is refused.
        (Some(CarriedSlot::Pinned(c)), Some(w)) => {
            if !same_selection(kb, &w.selection, &c.selection) {
                return Err(SlotFailure::Refused(format!(
                    "slot `{}` of `{}` is bound to `{}` by {} and to `{}` by the \
                     carrier's type",
                    kb.local_name_of(w.binder),
                    kb.qualified_name_of(w.owner),
                    kb.qualified_name_of(w.selection.provider.symbol()),
                    match at.written_source {
                        SlotPinSource::Bracket => "the call",
                        SlotPinSource::Carrier => "an enclosing type",
                    },
                    kb.qualified_name_of(c.selection.provider.symbol()),
                )));
            }
            Some((w, at.written_source))
        }
        (Some(CarriedSlot::Pinned(c)), None) => Some((c, SlotPinSource::Carrier)),
        (_, Some(w)) => Some((w, at.written_source)),
        (Some(CarriedSlot::Erased), None) => {
            return Err(SlotFailure::Refused(format!(
                "the carrier's type leaves named slot `{b}` of `{}` universally \
                 quantified: the value's `{b}` was chosen at its construction and no \
                 dictionary travels with a value, so a provider supplied here would \
                 answer for this signature and not for the value (WI-1094). Write `{b}` \
                 in the type, or declare a named slot for it on the enclosing \
                 declaration and write that name there",
                kb.qualified_name_of(at.impl_sort),
                b = binder_name(kb),
            )));
        }
        // Both of the next two are a VALUE-DIRECTED provider's: its values chose the
        // slot at their construction, so a search here would answer for some other
        // dictionary. A constructor-less carrier has no such value and keeps its
        // search (the last arm).
        (Some(missing @ (CarriedSlot::NotInHead | CarriedSlot::Unwritten)), None)
            if is_value_directed_provider(
                kb,
                &crate::kb::load::sorts_with_constructors(kb),
                at.impl_sort,
            ) =>
        {
            return Err(SlotFailure::Refused(match missing {
                // WI-20261001-80ZV8 — said about the GOAL, which is where the slot is
                // missing. Before the classifier told the two apart this was reported
                // as the head's omission, and the repair it named — `O = O` in the
                // head — is the spelling that then lost the provider altogether.
                CarriedSlot::Unwritten => format!(
                    "the carrier's type does not write named slot `{b}` of `{0}`: the \
                     value's `{b}` was chosen at its construction and no dictionary \
                     travels with a value, so a provider supplied here would not be \
                     the value's own. Write `{b}` in that `{0}[…]`: a witness, or a \
                     named slot the enclosing declaration declares",
                    kb.qualified_name_of(at.impl_sort),
                    b = binder_name(kb),
                ),
                _ => format!(
                    "the provision of `{0}` this dispatch reaches does not bind its named \
                     slot `{b}` in its head, so the carrier's `{b}` cannot reach the \
                     slot — write `{b} = {b}` in the provision's `{0}[…]`",
                    kb.qualified_name_of(at.impl_sort),
                    b = binder_name(kb),
                ),
            }));
        }
        // `Forwarded(None)`: no σ, so the scope and the search answer, as they always
        // did there. `Unspoken`: the search is the ladder, as at a construction site.
        // `NoWitness`: the requirement's own route reports it. A witness sort's
        // `NotInHead`: a bracket value or an enclosing selection writes it, and nothing
        // did. `Unwritten` at a constructor-less carrier: likewise searched, as the
        // bare spelling of its provision always was. (`Forwarded(Some)` and `Untied`
        // were answered above.)
        _ => None,
    };
    // WI-20260923-DK0QJ — BELOW AN UNRANKED GOAL A NAMED SLOT IS UNRANKED TOO. The value
    // that chose this provider chose its named slots with it (`O = ByInner[OI = Flat]`)
    // and carries them no more than it carries the provider, so the reason
    // [`DefaultRung::Unranked`] gives holds one level down. Ranked, `OI` went to the most
    // specific of its rivals (`PairNe` over `Flat`) and the set answered by an ordering it
    // was not built with. An anonymous slot takes the whole ladder.
    //
    // WI-20261204-41GH9 (078 §3.2) — everywhere else the whole ladder, a named slot of the
    // CHOSEN PROVIDER included (`LexFst requires OA: Ord[A]`, reached with no `[OA = …]`):
    // nobody chose it, the provider itself having been chosen in silence, so the default and
    // then the preference facts answer it, as at a call. It was `Withhold` (WI-861).
    let sub_rung = if rung == DefaultRung::Unranked && dep_fills_a_named_slot(kb, at.impl_sort, sg.spec_sort) {
        DefaultRung::Unranked
    } else {
        DefaultRung::Consult
    };
    match resolve_inner(
        kb,
        sg,
        scope,
        stack,
        Some(at.here()),
        sub_pin,
        sub_rung,
        // A nested frame's failure is reported by the goal's own frame.
        &mut None,
    ) {
        ResolutionResult::Resolved(t) => Ok(t),
        // EITHER HALF, the same way. WI-20260925-4ZZKZ retired WI-857's tolerance for
        // the SPEC half, which recorded a failed slot as `Unavailable` and built the
        // dictionary anyway, on the ground that "the spec's own `requires` is often
        // satisfied only LOOSELY" (33 tests, measured then). MEASURED again after
        // P5G39, every one of those slots was a resolver defect or an unsound
        // provision, not a looseness a program could rely on: a σ-less search choosing
        // a provider for an open element (candidates.rs arm (2)), a witness instance's
        // slot bindings not reaching its own lower floor ([`LocalProvider`]), an
        // unconstrained effect row compared as a row, the req-insertion record
        // re-deriving a dictionary the call site had built, and provisions the load
        // check admitted through a base-level fallback (`check_provider_requires` now
        // resolves every goal). With those fixed, a spec half that does not resolve is
        // a dictionary that cannot be built, and it fails as the provider half always
        // has — the absence no longer reaches run time.
        err => {
            // WI-865: THE ONE PLACE A FAILURE STOPS BEING ABOUT THE GOAL THE CALLER
            // ASKED FOR. Everything else returns a failure this frame generated for its
            // own `goal`.
            //
            // WI-456 — and THE one place that knows whose named slot the failed
            // sub-goal was filling, which is what lets `TieRepair::SubGoal` name a
            // repair instead of describing a shape. Nothing else about the tie is
            // touched — `spec` and `candidates` stay the sub-goal's, which is the
            // re-attribution 058 §8 measured and fixed. A spec-half slot is no named
            // slot of the provider (`named` is `None` there), so it stamps nothing.
            //
            // `!is_forwarded()` IS THE WHOLE CORRECTNESS CONDITION, and reading it as
            // "innermost wins" is not the same test. A tie passes through every
            // enclosing provider on its way out; `forwarded` is false only in the
            // frame whose OWN sub-goal `sg` is the goal that tied. Without it, a tie
            // raised under a provider with ANONYMOUS requires (which stamps nothing)
            // would keep travelling until some outer provider with a named slot
            // stamped it — and the message would then assert that the tie fills THAT
            // slot and advise binding it, which re-selects the same provider and the
            // same tie. An unstamped tie renders the schema wording instead, which is
            // true of every shape.
            let owns_the_tie = !err.is_forwarded();
            Err(SlotFailure::Beneath(err.stamped_slot(
                named.filter(|_| owns_the_tie).map(|s| TieSlot {
                    owner: at.impl_sort,
                    binder: s.binder,
                }),
            )))
        }
    }
}

/// WI-20261204-HHHCD — does `goal` hold a part nothing fixes, a variable or a sort parameter
/// ([`type_holds_open_part`]), in a binding or in its carrier? Where it does, a goal no
/// provision answers is UNDECIDED rather than not available: it may hold at the type that part
/// comes to stand for. A slot condition (`O: Ord[T]`) is asked of the provider its named slot
/// is bound to, and a slot nothing has bound yet — its carrier the slot's own parameter —
/// names no provider to ask, which is no absence of one. A slot the requirement leaves open
/// ([`SortGoal::left_open`]) is ANY type, decided, and is no such part.
pub(super) fn goal_holds_open_part(kb: &KnowledgeBase, goal: &SortGoal) -> bool {
    goal.bindings.iter().any(|(_, v)| type_holds_open_part(kb, v))
        || goal.carrier.as_ref().is_some_and(|c| {
            is_sort_param_symbol(kb, c.sort)
                || !kb.has_kind(c.sort, crate::kb::SymbolKind::Sort)
                || c.args.iter().any(|(_, v)| type_holds_open_part(kb, v))
        })
}

/// A SortProvidesInfo candidate matched against a goal. Carries the
/// impl sort + the impl-side substitution (impl param → resolved
/// value) used to instantiate the impl's `requires_chain` subgoals.
pub(super) struct Candidate {
    /// The carrier sort symbol (e.g., `IntEq`, `EqList`).
    pub(super) impl_sort: Symbol,
    /// Head bindings after impl-param substitution — used for the
    /// resolved tree node's `bindings` slot. Each is the GOAL's value for that parameter,
    /// on the carrier it rides.
    pub(super) resolved_head_bindings: SmallVec<[(Symbol, Value); 2]>,
    /// Impl-side substitution: maps the impl sort's type-param symbols
    /// to the values they got from matching the goal. Used to
    /// instantiate the impl's `requires_chain` subgoals.
    pub(super) impl_subst: SmallVec<[(Symbol, Value); 2]>,
    /// The provision row this candidate was matched from — its head is what ranks it
    /// ([`pick_most_specific`]) — and which LOAD wrote it is a
    /// question of its slot (WI-20261010-9BKZ4, `sealed::provisions_that_change_a_
    /// sealed_dispatch`). Where two provisions that say the same thing are one
    /// candidate (WI-1032) it is the first one's.
    pub(super) row: RuleId,
}

/// Walk `SortProvidesInfo` facts, return those whose head pattern
/// unifies with `goal.bindings`. A candidate whose binding values do
/// not match the goal's is dropped silently and does NOT count as
/// "spec is in use" — `Eq[T = Type]` (meta-equality on Type values)
/// and `Eq[T = Int]` (equality on Int values) are independent specs
/// that happen to share the same spec sort; the presence of one in
/// the KB must not gate dispatch of the other.
/// WI-325 — true iff abstract-binding `NoCandidates` on this spec
/// should fire the `MissingRequiresForSpecOp` diagnostic. Two cases
/// warrant it:
///
/// 1. Spec has at least one declared provider (Eq, Numeric, Ord,
///    …): the user clearly intends per-carrier dispatch and forgot
///    either the `requires` clause or to specialize the call.
/// 2. Spec is user-defined (outside the stdlib `anthill.*` namespace
///    prefix) and has zero providers: the WI-324 'forgot to register
///    an impl' case. Without this leg, a user who defines `sort MySpec
///    { … }` and calls a MySpec op on abstract T silently slips through
///    just because no `fact MySpec[T = …]` has been written yet — the
///    exact phantom WI-325 set out to eliminate.
///
/// Stdlib specs with no providers (Map, List, Stream, Collection,
/// Iteration, IndexedSeq, Field, Lattice, BoundedLattice, Algebra, …)
/// are host-builtin: the runtime resolves their operations directly,
/// no `fact Spec[…]` ever appears, and abstract calls against them
/// (e.g. `Map.empty()` at unbound K, V) are legitimate pass-through.
pub(super) fn spec_warrants_abstract_check(kb: &KnowledgeBase, spec_sort: Symbol) -> bool {
    if spec_has_any_providers(kb, spec_sort) {
        return true;
    }
    // User-defined spec without providers: still warrants the check.
    !kb.qualified_name_of(spec_sort).starts_with("anthill.")
}

/// User precondition clauses of an operation — its `requires` field minus the
/// loader's auto-inferred `EffectsRuntime[Effects=E]` entries (WI-320), which
/// track the effect row, not a caller-facing precondition. WI-347. WI-366 B2:
/// carrier-agnostic `Value` clauses (read through `TermView`).
pub(super) fn user_precondition_clauses(kb: &KnowledgeBase, clauses: &[Value]) -> Vec<Value> {
    clauses
        .iter()
        .filter(|c| !is_effects_runtime_clause(kb, c))
        .cloned()
        .collect()
}

/// Is `clause` an auto-inferred `EffectsRuntime[Effects=…]` requires clause?
/// Such clauses are `Fn{ functor: EffectsRuntime, … }` (see
/// `infer_effects_row_requires`); they ride in the `requires` list but are not
/// user preconditions, so the override contract check skips them. WI-366 B2: the
/// functor is read through [`TermView`] so the check is carrier-agnostic (a
/// denoted-bearing user precondition rides as a `Value::Node`).
pub(super) fn is_effects_runtime_clause(kb: &KnowledgeBase, clause: &Value) -> bool {
    matches!(clause.head(kb),
        ViewHead::Functor { functor: f, .. }
            if kb.qualified_name_of(f) == "anthill.prelude.EffectsRuntime")
}

/// Apply a spec↔impl param-alignment `subst` to a carrier-agnostic
/// precondition/postcondition clause for the override-refinement comparison
/// (WI-366 B2). A ground `Value::Term` clause is rewritten via
/// [`substitute_impl_params_alloc`]; a denoted-bearing `Value::Node` clause is
/// returned verbatim — substituting into the occurrence is deferred parametric
/// handling, so the structural comparison treats it as un-rewritten
/// (conservative: a denoted precondition that needed alignment would not be
/// recognized as covered, never falsely accepted).
pub(super) fn substitute_clause(
    kb: &mut KnowledgeBase,
    clause: &Value,
    subst: &[(Symbol, TermId)],
) -> Value {
    match clause {
        // Empty-subst guard like [`sigma_subst_type`]'s: same-named params
        // need no rewrite, and the deep walk re-allocs every node.
        Value::Term { id: t, .. } if !subst.is_empty() => {
            Value::term(substitute_impl_params_alloc(kb, *t, subst))
        }
        other => other.clone(),
    }
}

/// WI-20261005-KSSA4 — [`substitute_clause`] for the type parameters a clause spells as
/// VARIABLES: each `Var` of `subst` replaced by its term. The member sugar's synthesized
/// clause is the one that does (`requires Tagger[C = ?P]`); a clause on the occurrence
/// carrier is returned as it is, for `substitute_clause`'s reason.
pub(super) fn substitute_clause_vars(
    kb: &mut KnowledgeBase,
    clause: &Value,
    subst: &[(Var, TermId)],
) -> Value {
    match clause {
        Value::Term { id: t, .. } if !subst.is_empty() => {
            Value::term(rewrite_term_leaves(kb, *t, &|kb, leaf| match kb.get_term(leaf) {
                Term::Var(v) => subst.iter().find(|(k, _)| k == v).map(|(_, to)| *to),
                _ => None,
            }))
        }
        other => other.clone(),
    }
}

/// WI-20260822-1TKN0 — align ONE effect label into the spec operation's parameter
/// vocabulary, on EITHER carrier.
///
/// The alignment is what lets an honest override restate the spec's own row: the
/// two operations' parameters are distinct symbols even when they are spelled the
/// same (`Stream.splitFirst.s` vs `FiniteStream.splitFirst.s`), so without it every
/// place-denoting effect label would read as naming a different place.
///
/// A hash-consed label goes through [`substitute_clause`] exactly as before. A
/// `Value::Node` label — the carrier a denoted `Modify[c]` rides — goes through
/// [`substitute_ref_syms_value`], which is the occurrence-level `Ref` rewrite that
/// EXISTS FOR THIS REWRITE: its own doc describes it as re-keying "a callee's
/// `Modify[c]` to the caller's `Modify[s]`". `substitute_clause`'s `other =>
/// other.clone()` arm silently no-opped on that carrier, so a `Modify[c]` override
/// compared against the spec's `Modify[c]` under two different symbols.
///
/// DELIBERATELY NOT FOLDED INTO [`substitute_clause`]. That function is shared with
/// the contract legs and with [`result_binder_discharges`], whose verdict GATES the
/// WI-20260822-59CDQ return-type refusal; teaching it a second carrier there is a
/// different question with its own measurement, and this ticket measured the
/// effects leg.
pub(super) fn align_effect_label(
    kb: &mut KnowledgeBase,
    e: &Value,
    align: &[(Symbol, TermId)],
    align_syms: &HashMap<Symbol, Symbol>,
) -> Value {
    match e {
        Value::Node(_) if !align_syms.is_empty() => substitute_ref_syms_value(kb, e, align_syms),
        other => substitute_clause(kb, other, align),
    }
}

/// WI-20260822-59CDQ — does aligning the RESULT binder actually DISCHARGE anything?
///
/// True iff some impl clause matches some spec clause under `with_result` (the param
/// alignment plus the `<impl op>.result ↦ <spec op>.result` entry) and does NOT match
/// under `params_only`. That is the exact condition the return-type guard in
/// [`check_override_refinement`] needs: the binder alignment, and nothing else, is what
/// made the two clauses compare equal, so the two `result`s must denote values of the
/// same type for the discharge to mean anything.
///
/// Asked by RUNNING THE COMPARISON THE LEGS RUN — [`substitute_clause`] then the clause
/// comparison up to a renaming of the clauses' own variables
/// ([`restates_up_to_renaming`], WI-20261126-JR3AD), twice — rather than by a
/// hand-written "does this clause mention the binder" walk. A separate reader listing the
/// carriers [`substitute_impl_params_alloc`] rewrites would drift from it the first time a
/// carrier is added, and it would answer the WRONG QUESTION besides: a clause can
/// mention `result` and still be refused for weakening the postcondition, and naming the
/// return types there sends the author to a line whose repair would not load. And it is
/// the legs' comparison, variables included: compared by identity here while the legs
/// rename, `ensures holds(result, ?k)` restated over a `result` of another type matched
/// under neither alignment, discharged nothing, and loaded clean.
pub(super) fn result_binder_discharges(
    kb: &mut KnowledgeBase,
    vars: &ClauseVariables,
    impl_clauses: &[Value],
    spec_clauses: &[Value],
    with_result: &[(Symbol, TermId)],
    params_only: &[(Symbol, TermId)],
) -> bool {
    for ic in impl_clauses {
        let with = substitute_clause(kb, ic, with_result);
        for sc in spec_clauses {
            if !restates_up_to_renaming(kb, vars, sc, &with) {
                continue;
            }
            let without = substitute_clause(kb, ic, params_only);
            if !restates_up_to_renaming(kb, vars, sc, &without) {
                return true;
            }
        }
    }
    false
}

/// Apply a provision's σ (spec param symbol → binding) to a spec operation's DECLARED
/// TYPE — a parameter type, the return type or an effect label — on whatever carrier
/// it rides, σ's range on any carrier too.
///
/// THE ONE VALUE-LEVEL σ, and it is [`rewrite_type_leaves`] with a bare name σ binds as
/// the leaf — replaced, never descended — by the same [`view_ref_symbol`] reading the term
/// walk uses ([`substitute_impl_params_alloc`]). A type rides the occurrence carrier
/// whenever it holds a value — the literal `3` in `Foo[T = T, N = 3]` — which says nothing
/// about whether it is parametric, and a spec parameter beneath one is grounded as one
/// beneath a term is. A binding the member rule has expanded is the value its expansion
/// built — an arrow rebuilt as an occurrence, a row around a rewritten label on the value
/// carrier — and is substituted as that value.
///
/// ONLY THE SPINE ABOVE A REPLACED LEAF IS REBUILT, and by the one owner of the
/// term-versus-entity decision: a hash-consed type under a σ of terms stays the hash-consed
/// term it was, whatever else σ binds. A subtree σ does not touch comes back as the value it
/// was, carrier and all, so a type with nothing to substitute — `Modify[c]` — is returned
/// unchanged. A head the view cannot present (`Opaque` — a `Parameterized` whose base is
/// itself an occurrence) is returned unchanged too, and fails open downstream rather than
/// being compared unsubstituted: [`view_contains_type_param`] reads `Opaque` as abstract.
///
/// [`substitute_ref_terms`]' SHAPE, AND DELIBERATELY NOT THAT FUNCTION. It σ-applies a
/// GOAL, so it replaces a `var_ref` binder whole and rebuilds every application it passes
/// through; a spec type must keep an untouched subtree on its own carrier, and must read
/// the nullary-`Fn` spelling of a parameter as the name it is — which that function's
/// term arm does not (a `Term::Fn` there only maps its children).
pub(super) fn sigma_subst_type(
    kb: &mut KnowledgeBase,
    ty: &Value,
    sigma: &[(Symbol, Value)],
) -> Value {
    if sigma.is_empty() {
        return ty.clone();
    }
    rewrite_type_leaves(kb, ty, &|kb, leaf| {
        let s = view_ref_symbol(kb, leaf)?;
        sigma.iter().find(|(k, _)| *k == s).map(|(_, v)| v.clone())
    })
    .unwrap_or_else(|| ty.clone())
}

/// Replace every `Ref(p)` / `Ident(p)` / nullary `Fn(p, [], [])` in
/// `term` where `p` is in `impl_subst` with its bound value. The
/// nullary-Fn shape is what `convert_term` produces for a bare name
/// like `A` inside a `requires Eq[T = A]` clause — it's structurally
/// the same as `Ref(A)` for resolution purposes. Allocates new Fn
/// terms when children need substitution; returns the original TermId
/// otherwise.
pub(super) fn substitute_impl_params_alloc(
    kb: &mut KnowledgeBase,
    term: TermId,
    impl_subst: &[(Symbol, TermId)],
) -> TermId {
    // A bare name is a LEAF — replaced when σ binds it, kept otherwise, never descended.
    rewrite_term_leaves(kb, term, &|kb, t| {
        let s = view_ref_symbol(kb, &TermIdView(t))?;
        Some(
            impl_subst
                .iter()
                .find(|(k, _)| *k == s)
                .map_or(t, |(_, v)| *v),
        )
    })
}

/// True iff `entry`'s bindings cover `goal`. Used at the
/// `available_requires` lookup step (step 1 of `resolve`).
/// Filters out op-bindings (auto-bound `eq`, `neq`, …) — only type-
/// param bindings constrain matching.
///
/// `sigma` selects the per-pair verdict via the shared
/// [`binding_pair_covers`], exactly as in the entry-vs-entry twin
/// [`entries_cover`] (this function's σ mode is NEW in WI-821 — it never had
/// a standalone σ twin): `None` keeps the coarse wildcard cover; `Some(ctx)`
/// is the σ-precise GATE a scope entry must pass when the resolution serves
/// a call-site dict build (`ResolutionScope.sigma`). σ-precise implies
/// coarse, so one walk decides either mode.
///
/// WI-826 — THE FIX, and it is leg 1 below: this walk used to visit only the
/// ENTRY's keys, so a key the GOAL named and the entry did NOT was never examined.
/// A bare bindingless `requires Desc` — no `SortView`, hence genuinely no
/// bindings (and, since WI-20261020-DNX0E, a BRACKETED `requires Pair[P = MT]`
/// holds no key for its `Q` either) —
/// therefore covered ANY goal of that spec, returning true before the σ mode was
/// ever consulted and handing a concrete downstream goal the caller's abstract
/// dictionary. Leg 1 is now the shared [`supply_covers_demanded_keys`], the
/// orientation [`entries_cover`] always had.
///
/// Leg 2 (every key the ENTRY names must be named by the goal; the PAIRS are
/// already decided by leg 1, so it only asks presence) has no counterpart in
/// [`entries_cover`], because the two walks answer DIFFERENT QUESTIONS — not
/// because their demands have different provenance (they can be the very same
/// written entry: Strategy 3 derives its goal via `goal_from_requires_entry(dep)`
/// from the `dep` Strategy 1 just handed to `entries_cover`):
///
/// * `entries_cover` asks "does this dictionary SATISFY that requirement slot?".
///   A slot naming no element accepts any dictionary of the spec — forwarding is
///   the only answer available, and the callee said nothing to contradict it.
/// * this asks "IS the scope's dictionary THE ONE for this goal?", and answering
///   yes SHORT-CIRCUITS construction. Under a goal that leaves an element unnamed
///   the honest answer is "cannot tell", so it must not short-circuit: let the
///   candidates decide, and let WI-828 refuse if the element is genuinely
///   unconstrained. Silently taking the scope's dictionary for an undetermined
///   element is the pre-WI-821 unsoundness in miniature. An element the goal's
///   REQUIREMENT leaves open ([`SortGoal::left_open`]) is not undetermined: it is
///   any type, and the entry's binding is one (WI-20261003-QGVB1).
///
/// Consequence, deliberate and currently unobservable: for the dual shape (entry
/// names a key, goal names none) the two walks give OPPOSITE verdicts. Strategy 1
/// runs first and returns, so `entries_cover`'s answer is the reachable one; a
/// future path that reads a bare slot's forwarded dictionary for a determinate
/// call would have to revisit this pair.
pub(super) fn requires_entry_covers_goal(
    kb: &mut KnowledgeBase,
    entry: &RequiresEntry,
    goal: &SortGoal,
    sigma: Option<&SigmaCtx>,
) -> bool {
    // WI-20261130-C77F3 — A SLOT CONDITION'S GOAL IS ANSWERED BY ITS PROVIDER ALONE (the
    // resolver's carrier filter), and in scope only by the same slot's condition, which a
    // provision's contract check assumes (`coherence::ProvisionScope`). A requirement in scope
    // says that some provider answers the spec, not that the slot's does: an anonymous
    // `requires Ord[T = X]` let a set ordered `ByLength` through as a `Set`, its `contains`
    // answering by class (MEASURED, review).
    if let Some(carrier) = goal.carrier.as_ref().filter(|c| c.at_slot) {
        let SupplySource::SlotWitness { slot } = entry.supply else {
            return false;
        };
        if !same_sort_canonical(kb, slot, carrier.sort) {
            return false;
        }
    }
    let Some((_, entry_bindings)) = unwrap_spec_view_value(kb, &entry.spec) else {
        return false;
    };
    let spec_qn = kb.qualified_name_of(goal.spec_sort).to_string();
    if !supply_covers_demanded_keys(
        kb,
        sigma,
        &spec_qn,
        Supply(&entry_bindings),
        Demand(&goal.bindings),
    ) {
        return false;
    }
    // Leg 2, through the same `binding_for_param` key rule leg 1 uses, so one
    // function cannot decide "entry names goal's key" and "goal names entry's
    // key" by two different rules. A key the goal's requirement leaves OPEN is any
    // type, which the entry's binding is one of (WI-20261003-QGVB1; WI-20261020-DNX0E
    // holds it as `left_open`, not as a binding).
    for (k, _) in &entry_bindings {
        if !is_type_param_binding(kb, *k, &spec_qn) {
            continue;
        }
        if binding_for_param(kb, &goal.bindings, *k, BindingKeyMatch::Label).is_none()
            && !goal.left_open.iter().any(|o| same_label(kb, *o, *k))
        {
            return false;
        }
    }
    true
}

/// Structural equality between two goals for cycle detection.
/// The `spec_sort` gate below confines binding-key matching to ONE spec (unique
/// type-param short names), so keys compare via `same_label` (short name) — the
/// keys reach here from different producers (`sort_goal_from_subst` may store a
/// bare `T`, a candidate sub-goal a qualified `Spec.T`), so short-name matching
/// bridges that divergence just as `goal_binding_value` does. Comparing by
/// qualified name would miss the bare-vs-qualified pair and drop a real cycle.
pub(super) fn goals_equal(kb: &KnowledgeBase, a: &SortGoal, b: &SortGoal) -> bool {
    if a.spec_sort != b.spec_sort {
        return false;
    }
    if a.bindings.len() != b.bindings.len() || a.left_open.len() != b.left_open.len() {
        return false;
    }
    // A self-receiver spec's goal names its carrier apart from its bindings: `Stream` at a
    // `MappedStream` and `Stream` at the `List` it maps over are two goals (proposal 073 §2,
    // [`carrier_own_instance_goal`]).
    match (&a.carrier, &b.carrier) {
        (None, None) => {}
        (Some(x), Some(y)) => {
            if !same_sort_canonical(kb, x.sort, y.sort) || x.args.len() != y.args.len() {
                return false;
            }
            let args_agree = x.args.iter().all(|(k, av)| {
                y.args
                    .iter()
                    .find(|(kk, _)| same_label(kb, *kk, *k))
                    .is_some_and(|(_, bv)| values_structurally_equal(kb, av, bv))
            });
            if !args_agree {
                return false;
            }
        }
        _ => return false,
    }
    if !a
        .left_open
        .iter()
        .all(|k| b.left_open.iter().any(|kk| same_label(kb, *kk, *k)))
    {
        return false;
    }
    a.bindings.iter().all(|(k, av)| {
        b.bindings
            .iter()
            .find(|(kk, _)| same_label(kb, *kk, *k))
            .map_or(false, |(_, bv)| values_structurally_equal(kb, av, bv))
    })
}

/// Render WHY a [`ResolutionResult`] is not a `Resolved` — one owner, so every
/// reader of a failed instance synthesis words it identically.
///
/// WI-822 factored this out of the WI-821 σ-refusal diagnostic (its sole reader
/// then) when [`resolve_bridge_requirements`] gained the same need: a value-directed
/// dispatch that cannot construct its impl's dictionary must say what the resolver
/// actually decided, not just "unresolvable". A `Resolved` maps to the empty string
/// — callers reach here only on the failure edge, and an empty tail reads as "no
/// further detail" rather than asserting something false.
pub(super) fn describe_resolution_failure(kb: &KnowledgeBase, result: &ResolutionResult) -> String {
    match result {
        // WI-843: `kb` is threaded in so the tie can ride as SYMBOLS all the way to a
        // renderer. It was rendered eagerly in the resolver before, which meant every
        // consumer paid for strings — and, worse, for the concreteness scan beside
        // them — including the two that drop the result on the floor.
        // WI-456 — AND THE REPAIR, which this arm used to drop. It rendered the
        // candidates and stopped, so the only advice the author got was the generic tail
        // its caller appends ("select a witness that provides this requirement at these
        // bindings, or drop the selection") — false on both halves for the shape that
        // reaches here most often, a pinned witness whose OWN named slot tied. See
        // [`tie_repair_advice`], which is now the one owner of the sentence.
        ResolutionResult::Ambiguous { goal_text, tie, .. } => {
            // AND ONLY FOR A SUB-GOAL TIE, which is a COST decision and is measured.
            // [`render_instance_tie`]'s concreteness scan walks every `SortInfo` fact,
            // and this arm runs EAGERLY to fill `RequirementRefusal::construction` —
            // including for the WI-945 refusals that are parked and then truncated, on
            // loads that go on to succeed. Attaching the advice unconditionally cost
            // **+9% on a clean stdlib load** (0.72 s → 0.79 s, release, quiet machine,
            // 5 runs each); the `!at_call_goal` branch returns BEFORE the scan, so this
            // spelling measures 0.73 s, back inside the noise. The arms left out lose nothing they had:
            // an at-call-goal tie reaching a requirement projection is already answered
            // by `RequirementRefusal`'s own `pinned` / element advice, whereas the
            // sub-goal tie is the one that had NO repair anywhere, which is this
            // ticket's whole subject.
            let advice = tie_repair_is_attachable(tie)
                .then(|| {
                    tie_repair_advice(
                        kb.qualified_name_of(tie.spec),
                        &render_instance_tie(kb, tie).1,
                    )
                })
                .unwrap_or_default();
            format!(
                // WI-1032's dedup holds on THIS face too. Re-rendering `tie.candidates`
                // raw printed one carrier twice for a provider reached through two
                // non-identical provisions — the very `(Leaf, Leaf)` symptom WI-1032
                // records as fixed — while the other face printed it once.
                "constructing `{goal_text}` is ambiguous among providers: {}{advice}",
                tie_candidate_names(kb, tie).join(", "),
            )
        }
        // A failure forwarded from beneath the provision that answered the goal is about a
        // goal the caller did not ask, and is named, as the provision's load check names it.
        ResolutionResult::NoMatch {
            goal_text,
            hint,
            forwarded: true,
            ..
        }
        | ResolutionResult::Undecided {
            goal_text,
            hint,
            forwarded: true,
            ..
        } => format!("a provision answers it, but `{goal_text}` beneath it does not hold: {hint}"),
        // The reader of NoMatch's purpose-built hint (eagerly formatted since
        // WI-821, previously consumed by nothing).
        ResolutionResult::NoMatch { hint, .. } | ResolutionResult::Undecided { hint, .. } => {
            hint.clone()
        }
        // Dropping a condition is the repair. A provision written for one of the goals beside
        // the one on the cycle is not (MEASURED: `W provides Desc[T = B]` beside `B provides
        // Desc[T = B] :- Desc[T = A]` and its mirror leaves the cycle refused as before).
        ResolutionResult::Cyclic { path, .. } => format!(
            "construction is cyclic: {}: each provision on it holds only where the next goal \
             does, so none holds, and no type written at a use changes that; drop one of these \
             conditions",
            path.join(" -> ")
        ),
        ResolutionResult::Resolved(_) => String::new(),
    }
}

/// WI-456 — may a tie's repair be attached where [`describe_resolution_failure`]
/// renders it?
///
/// THE ONE OWNER OF THE `at_call_goal` GATE, and it has to be one: the first cut asked
/// this question in two places — here, to decide [`PinnedWitness::TiedInside`], and at
/// the render, to decide whether to pay [`render_instance_tie`]'s scan — with two
/// different predicates. `/code-review` found the gap that opens between them: an
/// at-call-goal tie under a pinned witness was classified `TiedInside` (so the generic
/// tail was suppressed) and then given no advice (so nothing replaced it), leaving a
/// refusal with NO repair at all where HEAD had one. Two gates for one invariant is the
/// two-checks-disagree defect this ticket exists to close, so there is now one.
fn tie_repair_is_attachable(tie: &InstanceTie) -> bool {
    !tie.at_call_goal
}

/// WI-456 — does this failure's rendering already name a repair? See
/// [`tie_repair_is_attachable`] for why the `at_call_goal` half is part of the question
/// and not a separate one. `None` is "construction was never attempted", which advises
/// nothing either; the non-`Ambiguous` arms render an ACCOUNT — a hint, a cycle path —
/// with no advice in it.
pub(super) fn failure_carries_repair(result: Option<&ResolutionResult>) -> bool {
    matches!(result, Some(ResolutionResult::Ambiguous { tie, .. }) if tie_repair_is_attachable(tie))
}

/// WI-456 — a witness this call-site bracket PINNED, and why the projection failed
/// with it, because the two answers need opposite advice.
///
/// Written as one value rather than a `Symbol` beside a `bool` on the
/// "make illegal state unrepresentable" rule: a flag would let a refusal carry
/// [`Self::Unusable`]'s advice with a tie's account, or the reverse, and both render as a
/// confident sentence. Here the witness cannot be recorded without saying which it is.
#[derive(Clone, Copy, Debug)]
pub(super) enum PinnedWitness {
    /// Nothing the pinned witness provides fits, so naming a different one is the repair.
    Unusable(Symbol),
    /// The pinned witness is FINE and construction tied INSIDE it — the tie's own repair
    /// is already in [`RequirementRefusal::construction`] (WI-456's `tie_repair_advice`),
    /// and the generic *"select a witness … or drop the selection"* would contradict it.
    /// MEASURED on `SortedSet[T = Boxed[E = String], O = ByInner]`: `ByInner` does
    /// provide at these bindings and dropping it loses the ordering the program is for.
    TiedInside(Symbol),
}

impl PinnedWitness {
    pub(super) fn witness(self) -> Symbol {
        match self {
            PinnedWitness::Unusable(w) | PinnedWitness::TiedInside(w) => w,
        }
    }
}

/// WI-9PGCM — an unsatisfied `requires` clause as diagnostic text.
///
/// NOT [`type_display_name_value`], which every `UnsatisfiedPrecondition` rendering
/// used to call: that is a TYPE renderer and a precondition is a GOAL, so it printed
/// the head alone — `flows_to`, where the clause is `flows_to(Untrusted, Public)` and
/// the whole content of the report is WHICH label failed. [`TermPrinter`] is the
/// general term printer, and its own doc names a diagnostic as one of the three
/// readers of its canonical surface. (Same call, same reason, as the WI-849
/// malformed-`type_params` report a few thousand lines below.)
///
/// ON EVERY CARRIER, and in the spelling its author wrote (WI-20261022-DRGCP): the clause
/// as judged can hold a label a call put on an occurrence, or be an entity a substitution
/// rebuilt, and the printer reads them all through the view; it writes a parameter's
/// `var_ref` wrapper as the name and a skolem as `?m` (`TermPrinter::quoting_source`). A
/// clause that was no term used to go back to the type renderer, and quoted
/// `flows_to(Untrusted, Public)` for `flows_to(Untrusted[], Public[])` — the instances, so
/// the fact it seemed to ask for discharged nothing.
pub(super) fn format_precondition_clause(kb: &KnowledgeBase, clause: &Value) -> String {
    crate::persistence::print::TermPrinter::quoting_source(kb).print_value(clause)
}

/// Human-readable goal text for diagnostics ("Eq[T = Int]").
pub(super) fn format_goal(kb: &KnowledgeBase, goal: &SortGoal) -> String {
    format_goal_spelled(kb, goal, false)
}

/// [`format_goal`] of a requirement as its clause wrote it: a binding written through a
/// type alias is led by the alias's name, `Show[T = Money (Int64)]`, as a declared type
/// is in a mismatch ([`declared_type_display`]). For naming the requirement; a clause
/// offered for the author to write is [`format_goal`]'s, the type alone.
pub(super) fn format_goal_as_written(kb: &KnowledgeBase, goal: &SortGoal) -> String {
    format_goal_spelled(kb, goal, true)
}

fn format_goal_spelled(kb: &KnowledgeBase, goal: &SortGoal, as_written: bool) -> String {
    let mut out = kb.qualified_name_of(goal.spec_sort).to_string();
    if !goal.bindings.is_empty() {
        out.push('[');
        let mut first = true;
        for (k, v) in &goal.bindings {
            if !first {
                out.push_str(", ");
            }
            first = false;
            out.push_str(kb.local_name_of(*k));
            out.push_str(" = ");
            out.push_str(&format_binding_for_goal(kb, v, as_written));
        }
        out.push(']');
    }
    out
}

/// Render a binding value compactly. Sort symbols → short name;
/// parametric forms → `Base[K = V]`.
pub(super) fn format_term_for_goal(kb: &KnowledgeBase, t: TermId) -> String {
    format_value_for_goal(kb, &Value::term(t))
}

/// [`format_term_for_goal`] of a binding on ANY carrier — one rendering, read through the
/// view, so a goal that names a type holding a value is printed as its term twin would be
/// (`FiniteCollection[C = MappedStream[…, TransformEffects = {Modify[T = k]}]]`).
pub(super) fn format_value_for_goal(kb: &KnowledgeBase, v: &Value) -> String {
    format_binding_for_goal(kb, v, false)
}

/// [`format_value_for_goal`], and where `as_written` asks for it, each type written
/// through an alias led by the alias's name: `Money (Int64)`, `List[T = Money (Int64)]`.
fn format_binding_for_goal(kb: &KnowledgeBase, v: &Value, as_written: bool) -> String {
    let rendered = format_binding_type_for_goal(kb, v, as_written);
    let written = match v {
        Value::Node(occ) if as_written => crate::kb::node_occurrence::written_alias(kb, occ),
        _ => None,
    };
    match written {
        Some(alias) => format!("{} ({rendered})", kb.qualified_name_of(alias)),
        None => rendered,
    }
}

/// The type a binding IS, as [`format_binding_for_goal`] renders it under any name.
fn format_binding_type_for_goal(kb: &KnowledgeBase, v: &Value, as_written: bool) -> String {
    if let Some(sym) = extract_sort_ref_sym(kb, v) {
        return kb.qualified_name_of(sym).to_string();
    }
    // WHAT IS NOT A SORT OR AN APPLICATION OF ONE renders as every type diagnostic renders
    // it ([`type_display_name_value`]), not as the raw extractor application the arms below
    // produce. WI-20260924-F3FYJ: a value in a type position is the value it carries (`N =
    // 3`, not `TypeExtractor.Denoted[value = 3]`) — a provision at such a binding reaches a
    // requirement refusal now that it loads. WI-20261005-KSSA4: a construction's
    // requirement is rendered at the type the value was built at, which holds whatever a
    // field's type does — an effect row (`{}`), a projection off a parameter (`s.Elem`), an
    // arrow, a tuple, and the type variable a constructed value keeps for a slot nothing
    // fixed.
    //
    // AN ARROW'S ROW IS SHOWN where it holds anything ([`arrow_row_shown`]): it decides which
    // provision answers at the arrow (kernel-language §5.2), and a goal printed without it
    // named the type a provider of the pure arrow is at.
    if matches!(
        type_head(kb, v),
        TypeHead::Denoted
            | TypeHead::TypeVar(_)
            | TypeHead::EffectsRows
            | TypeHead::ExprCarried
            | TypeHead::RigidProjection
            | TypeHead::Arrow
            | TypeHead::NamedTuple
    ) {
        let text = type_display_name_value(kb, v);
        return match arrow_row_shown(kb, v) {
            Some(row) => format!("{text} @ {row}"),
            None => text,
        };
    }
    match v.head(kb) {
        // a bare reference is named above via `extract_sort_ref_sym` (WI-361); a still-
        // unresolved `Ident` falls here.
        ViewHead::Ident(s) => kb.qualified_name_of(s).to_string(),
        ViewHead::Functor {
            functor,
            pos_arity,
            named_arity,
        } => {
            let base = kb.qualified_name_of(functor).to_string();
            if pos_arity == 0 && named_arity == 0 {
                base
            } else {
                let mut s = base;
                s.push('[');
                let mut first = true;
                for (k, child) in view_named_children(kb, v) {
                    if !first {
                        s.push_str(", ");
                    }
                    first = false;
                    s.push_str(kb.local_name_of(k));
                    s.push_str(" = ");
                    s.push_str(&format_binding_for_goal(kb, &child, as_written));
                }
                s.push(']');
                s
            }
        }
        ViewHead::Const(Literal::Int(i)) => i.to_string(),
        // WI-20260921-3G1YT — AN UNBOUND VAR IN TYPE POSITION IS "THIS ELEMENT IS
        // UNDETERMINED", and `?` is how the language already spells that (`sort T = ?`).
        // It fell to the `<term#NNN>` arm below, which is loud about nothing: the reader
        // is shown an interning id and cannot tell that the element IS the defect.
        //
        // MEASURED as the message this repairs. `Holder[U = List].tyb()` — a bare
        // parametric bracket whose element nothing writes — refused naming
        // `TypeValue[T = anthill.prelude.List[T = <term#23484>]]`; it now reads
        // `List[T = ?]`, which shows the unwritten element and therefore the repair
        // (write it — `Holder[U = List[T = Int64]]` is that fixture's own control).
        //
        // WI-20261001-80ZV8 — A RIGID IS NOT THAT. It is a type parameter of the body in
        // hand, a NAMED thing, and it reaches a refusal wherever a caller's own clause is
        // stated at the caller's instance ([`chain_at_callers_instance`]): rendered `?` the
        // clause read `requires Tag[T = ?]`, which says the caller left undetermined what
        // it declared. `?T`, as every type diagnostic spells a parameter.
        ViewHead::Var(Var::Rigid(vid)) => type_var_display_name(kb, vid),
        // WI-20261006-XQGEW — NOR IS A MEMBER'S PARAMETER, rigid or not. The clause the
        // member sugar synthesizes holds the parameter's own variable, and stated to its
        // author it read `requires Tag[T = ?]` — the same sentence about a caller that
        // wrote `w: Tag.T` (MEASURED: "the enclosing scope's `requires …Tag[T = ?]` covers
        // only as a wildcard"). By its spelling, as an element still open is shown by
        // its parameter's name where it is spelled as a reference (`Out = …Tagger.Out`).
        // Nor a variable the signature writes inline (WI-20260911-VNQTR), whose clause
        // names it `?t`.
        ViewHead::Var(Var::Global(vid))
            if matches!(
                kb.minted_param(vid.name()),
                Some(MintedParam::Member { .. } | MintedParam::Inline)
            ) =>
        {
            type_var_display_name(kb, vid)
        }
        ViewHead::Var(_) => "?".to_owned(),
        // A binding that denotes no type is `⊥`, and is said so.
        ViewHead::Bottom => type_display_name_value(kb, v),
        _ => match v {
            Value::Term { id, .. } => format!("<term#{}>", id.raw()),
            other => type_display_name_value(kb, other),
        },
    }
}

/// The repair for a goal that is not ground, said for both things its open part can be. The
/// resolver does not know which: a parameter of the caller, which a `requires` in scope takes
/// from the caller, or a slot a type the call states leaves open (`TypeValue[T =
/// Boom.Reason]` from `[T = Boom]`), which only writing that type in full supplies — a
/// `requires` naming it names a parameter no caller has.
fn open_part_advice(kb: &KnowledgeBase, spec: Symbol, lead: &str) -> String {
    format!(
        "{lead}where it holds a parameter of the caller, add `requires {0}[…]` in scope to take \
         it from the caller, and where it holds a slot a type the call states leaves open, \
         write every type argument of that type",
        kb.qualified_name_of(spec)
    )
}

/// Proposal 074 stage 4 (WI-20261113-5CZ9F; kernel-language §8.7) — the parameters of the
/// provider `c` stands for that its provision's head does not name and that its `requires` or
/// its conditions at `spec` read, none of them fixed by the goal's match or a bracket
/// (`c.impl_subst`): the construction of its dictionary would ask for them at a type nothing
/// gives. `ProjAdditive`'s `X`, under `provides Additive[T = Y]` and `requires Additive[T = X]`.
///
/// Empty for a provider with values of its own — constructors, or an operation receiving on or
/// returning it — of a spec receiving on itself ([`spec_is_self_representing`]): the receiver is
/// such a value, whose type fixes the provider's parameters (`Mid`, whose `splitFirst(m: Self)`
/// receives on it, takes `Src` from the value); for a parameter nothing
/// reads, which leaves no construction open (`sort P { sort A = ?  sort B = ?  provides
/// Apply[F = (A) -> A] }`); and for a named requirement slot, which a sub-goal or a bracket's
/// value position answers (058 §3.4). Narrowed so with the user 2026-11-24, after a census of
/// the full gate: the stdlib and the examples meet none, and only `ProjAdditive`'s fixtures and
/// `wi822`'s `Ghost` (a refusal row) did among the fixtures.
///
/// A PROVIDER WITH VALUES OF ITS OWN OF ANY OTHER SPEC IS ASKED TOO since WI-20261215-AEZR4 (the
/// user, 2026-12-16). It was exempt as a sort "whose value's type fixes its parameters", which
/// held while the provider matcher read a bare head at the receiver's own slots. A provision holds at
/// every choice of its provider's type-vars, and a value fixes only those its head's bindings
/// contain (kernel-language §8.7): `Car provides Rel[A = Car, B = Car] :- Tag[T = V]` holds at
/// every `V` — a bare `Car` is any `Car` — and was refused at every call, "unresolved: `Tag[T =
/// Car.V]` … declare `provides Tag[…]`", about a provision that is there. A bracket naming the
/// provider at the type-var fixes it (`Rel.mix[Rel = Car[V = String]](x, y)`), as it fixes
/// `ProjAdditive`'s `X`.
pub(super) fn open_parameters_read(kb: &mut KnowledgeBase, c: &Candidate, spec: Symbol) -> Vec<String> {
    if spec_is_self_representing(kb, spec)
        && matches!(sort_class(kb, c.impl_sort), SortClass::Data | SortClass::OwnValues)
    {
        return Vec::new();
    }
    let shorts = kb.type_params_of_sort(c.impl_sort);
    if shorts.is_empty() {
        return Vec::new();
    }
    let pqn = kb.qualified_name_of(c.impl_sort).to_string();
    let slots: Vec<String> = kb
        .named_requirement_slots(c.impl_sort)
        .iter()
        .map(|s| short_name_of(kb.local_name_of(s.binder)).to_string())
        .collect();
    let rows: Vec<ProvidesRow> = provides_rows_of_provider(kb, c.impl_sort)
        .filter(|row| same_sort_canonical(kb, row.spec_base, spec))
        .collect();
    let own_row: Vec<Value> = rows
        .iter()
        .filter(|row| row.rid == c.row)
        .map(|row| row.spec_view.clone())
        .collect();
    let heads: Vec<Value> = if own_row.is_empty() {
        rows.iter().map(|row| row.spec_view.clone()).collect()
    } else {
        own_row
    };
    // An effect row's kind anchor (`EffectsRuntime[Effects = R]`, which the loader writes for
    // `effects R = ?`) asks no provider of anything, and reads no parameter in this sense:
    // MEASURED, counted, it passed over `wi_34822`'s `P`, whose `R` its head writes nowhere.
    let mut reads: Vec<Value> = direct_requires(kb, c.impl_sort)
        .into_iter()
        .filter(|e| !is_effects_runtime(kb, e.required_sort))
        .map(|e| e.spec)
        .collect();
    for p in provision_conditions(kb, c.impl_sort) {
        if same_sort_canonical(kb, p.provided, spec) {
            for condition in p.conditions {
                match condition {
                    ProvisionCondition::Spec(spec) => reads.push(spec),
                    // The slot is a named requirement slot, which the filter below leaves
                    // out; its spec reads the provider's parameters as a plain one's does.
                    ProvisionCondition::AtSlot { slot, spec } => {
                        reads.push(Value::term(kb.make_sort_ref(slot)));
                        reads.push(spec);
                    }
                }
            }
        }
    }
    shorts
        .into_iter()
        .filter(|short| {
            if slots.contains(short) {
                return false;
            }
            let Some(sym) = kb.try_resolve_symbol(&format!("{pqn}.{short}")) else {
                return false;
            };
            !c.impl_subst.iter().any(|(k, _)| same_sort_canonical(kb, *k, sym))
                && !heads.iter().any(|v| kb.view_names_param(v, sym))
                && reads.iter().any(|v| kb.view_names_param(v, sym))
        })
        .collect()
}

/// Proposal 074 stage 4 — could the provider `c` stands for, passed over for a parameter it
/// leaves open ([`open_parameters_read`]), answer the goal were a bracket to name it: each of
/// its requirements at the types the goal fixed has some provision whose head fits, the open
/// parameter left free. Asked only of what a refusal advises: `ProjAdditive` is advised at
/// `Additive[T = Meters]`, where `MetersIso provides Iso[A = Int64, B = Meters]`, and not at
/// `Additive[T = Bool]`, where no `Iso` reaches `Bool` — that goal is refused about `Bool`.
fn could_answer_named(kb: &mut KnowledgeBase, c: &Candidate, spec: Symbol) -> bool {
    // Each open parameter a fresh variable, as a bracket's unknown argument is.
    let pqn = kb.qualified_name_of(c.impl_sort).to_string();
    let mut subst = c.impl_subst.clone();
    for short in open_parameters_read(kb, c, spec) {
        let Some(sym) = kb.try_resolve_symbol(&format!("{pqn}.{short}")) else {
            continue;
        };
        let name = kb.intern(&short);
        subst.push((sym, Value::Var(Var::Global(kb.fresh_var(name)))));
    }
    // Read off the rows, a binding the goal leaves free fitting anything and a row's own
    // parameter fitting any type: advice, not a dispatch, so no candidate is ranked here.
    let goals = candidate_provider_sub_goals(kb, c.impl_sort, &subst, spec);
    goals.iter().all(|g| {
        let rows: Vec<ProvidesRow> = provides_rows_of_spec(kb, g.spec_sort).collect();
        rows.iter().any(|row| {
            let params = impl_param_symbols(kb, row.provider);
            let row_bindings = row.bindings(kb);
            g.bindings.iter().all(|(k, gv)| {
                if matches!(gv.head(kb), ViewHead::Var(_)) {
                    return true;
                }
                match row_bindings.iter().find(|(rk, _)| same_label(kb, *rk, *k)) {
                    None => true,
                    Some((_, rv)) => {
                        impl_param_ref(kb, rv, &params).is_some()
                            || crate::kb::term_view::views_structurally_equal(kb, rv, gv)
                    }
                }
            })
        })
    })
}
