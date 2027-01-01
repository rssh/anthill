//! Extent sources — the read half of proposal 057 (`docs/proposals/057-extent-seam.md`).
//!
//! An **extent source** owns the *reads* of one or more functors: retrieval of
//! a mounted functor delegates to the source's [`ExtentSource::query`] instead
//! of (or beside) the resident discrimination tree. This module is the FOUNDATION
//! slice (WI-796): the trait read half, the query-contract types, the KB-owned
//! [`ExtentRegistry`] (`kb.extents`, successor to `route::RouteRegistry`), and the
//! shipped reference owner [`InMemoryExtentSource`]. It is buildable and testable
//! in ISOLATION — the conformance suite drives sources via DIRECT `query` calls,
//! with no resolver involvement.
//!
//! WI-797 wired the mount into resolution and load — the resolver's discrim-mount
//! delegation (`SearchStream::gather_extent_rows`), retiring `RouteHandler` into
//! `query`, and the loader / registration single-owner refusals on resident
//! collisions. The values-first `read_facts` accessor is WI-773. WI-780 begins
//! the write half: `StoredRow`/`FactRef`, capability-gated source mutation, and
//! the KB-owned mirror registry. The declared API cutover and `Store::retrieve`
//! retirement follow once every client can carry `FactRef`.
//!
//! ## The query contract (057 §"The query contract")
//!
//! 1. **Capability is declared.** [`ExtentProfile::query_modes`] is the store's
//!    pattern description, read at registration. The engine matches a goal to a
//!    satisfied mode ([`ExtentProfile::select_mode`]) or refuses it loud — a
//!    backend never re-derives groundness from a `Value`. [`QueryPattern::mode`]
//!    names which mode a call took.
//! 2. **Pushdown vocabulary is ground equality only.** [`QueryPattern::bound`] is
//!    every fully-ground argument slot as `slot = value`, nothing richer.
//! 3. **Soundness, stated once.** `query` returns a **superset** of the rows
//!    satisfying every `bound` equality; the engine re-unifies each returned row
//!    against the full goal and drops non-matches, so over-return is sound and
//!    only under-return (dropping a row that satisfies `bound`) is a bug.

use std::collections::HashMap;

use crate::eval::value::Value;
use crate::intern::{Contested, ResolveResult, Symbol};
use crate::kb::term::{Var, VarId};
use crate::kb::term_view::{views_structurally_equal, TermView};
use crate::kb::{ClauseKind, ClauseLabel};
use crate::persistence::{Monotonicity, Store};

use super::{KnowledgeBase, RuleId};

// ── The read interface ─────────────────────────────────────────

/// Source-private row locator. The current reference owner uses a stable row
/// slot; other owners may use a primary key, file span, or revision token.
#[derive(Clone, Debug)]
pub struct RowKey(RowKeyInner);

#[derive(Clone, Debug)]
enum RowKeyInner {
    InMemory(usize),
}

impl RowKey {
    pub(crate) fn in_memory(id: usize) -> Self {
        Self(RowKeyInner::InMemory(id))
    }
    pub(crate) fn in_memory_id(&self) -> Option<usize> {
        match self.0 {
            RowKeyInner::InMemory(id) => Some(id),
        }
    }
}

/// Opaque session reference to a stored row. A resident row keeps its RuleId
/// private to the KB; an external row carries its owner's **`Symbol`** — the one
/// [`KnowledgeBase::register_extent_owner`] resolved when it mounted the source — plus
/// the source's native key.
///
/// The owner is a resolved symbol and NOT the owner's name because a name is a
/// question, and asking it twice permits two answers: an external ref used to carry the
/// mount's name string and re-run the top-level ladder on every retract/update, so a
/// load between the mount and the mutation could make the two readings disagree —
/// measured, `wi916_external_ref_symbol_test` (WI-916).
#[derive(Clone, Debug)]
pub struct FactRef(FactRefInner);

#[derive(Clone, Debug)]
enum FactRefInner {
    Resident {
        rule: RuleId,
        mirror: Option<String>,
    },
    External {
        owner: Symbol,
        key: RowKey,
    },
}

impl FactRef {
    pub(crate) fn resident(rule: RuleId) -> Self {
        Self(FactRefInner::Resident { rule, mirror: None })
    }
    pub(crate) fn resident_mirrored(rule: RuleId, mirror: String) -> Self {
        Self(FactRefInner::Resident {
            rule,
            mirror: Some(mirror),
        })
    }
    /// Private, and reached only through [`SourceRow::attach`]: minting an external
    /// reference is the KB's act, taking the owner it ROUTED the row through. A source
    /// never names its own rows' owner — see [`SourceRow`].
    fn external(owner: Symbol, key: RowKey) -> Self {
        Self(FactRefInner::External { owner, key })
    }
    pub(crate) fn resident_rule(&self) -> Option<RuleId> {
        match self.0 {
            FactRefInner::Resident { rule, .. } => Some(rule),
            FactRefInner::External { .. } => None,
        }
    }
    pub(crate) fn resident_mirror(&self) -> Option<&str> {
        match &self.0 {
            FactRefInner::Resident { mirror, .. } => mirror.as_deref(),
            FactRefInner::External { .. } => None,
        }
    }
    pub(crate) fn external_parts(&self) -> Option<(Symbol, &RowKey)> {
        match &self.0 {
            FactRefInner::External { owner, key } => Some((*owner, key)),
            FactRefInner::Resident { .. } => None,
        }
    }

    /// Do these two references locate the SAME row? The identity of an opaque
    /// reference, and the whole of what [`Value::opaque_carrier_eq`] can ask of it
    /// — a `FactRef` views as `ViewHead::Opaque` because its payload is a private
    /// slot index with no `Value` carrier, so identity is all there is (WI-1019,
    /// proposal 005).
    ///
    /// Deliberately NOT a `PartialEq` impl. `Eq`-ness is a claim 005 makes about
    /// the SURFACE, where a `FactRef` is explicitly not comparable, and a derived
    /// operator would put the two on the same footing and invite a caller to reach
    /// for it as though it were. A named method reads as what it is: an internal
    /// identity probe.
    ///
    /// A resident id is stable to compare because `RuleId`s are never reused — a
    /// retract sets a `retracted` tombstone and entries are only appended
    /// (`KnowledgeBase::retract`; "retracted and then re-asserted holds a DIFFERENT
    /// RuleId at the same key", `kb/mod.rs`). So a stale reference reads unequal to
    /// the live row that replaced it, which is correct, rather than aliasing it.
    ///
    /// `mirror` participates: it names WHICH durability mirror the reference was
    /// taken through (WI-919), so two references differing only in it are not
    /// interchangeable for a write.
    pub(crate) fn locates_same_row(&self, other: &FactRef) -> bool {
        match (&self.0, &other.0) {
            (
                FactRefInner::Resident {
                    rule: ra,
                    mirror: ma,
                },
                FactRefInner::Resident {
                    rule: rb,
                    mirror: mb,
                },
            ) => ra == rb && ma == mb,
            (
                FactRefInner::External { owner: oa, key: ka },
                FactRefInner::External { owner: ob, key: kb },
            ) => oa == ob && ka.locates_same_row(kb),
            _ => false,
        }
    }
}

impl RowKey {
    /// Two source-native row keys locating the same row. Private to the seam, as
    /// [`FactRef::locates_same_row`] is — a `RowKey` is "Rust/source-private"
    /// (proposal 005) and never crosses the declared library boundary.
    fn locates_same_row(&self, other: &RowKey) -> bool {
        match (&self.0, &other.0) {
            (RowKeyInner::InMemory(a), RowKeyInner::InMemory(b)) => a == b,
        }
    }
}

/// Visible row content paired with the only valid mutation locator.
#[derive(Clone, Debug)]
pub struct StoredRow {
    pub row: Value,
    pub reference: FactRef,
}

/// A row as its SOURCE sees it: content plus the source-private locator, and NO owner.
///
/// Naming the owner is not the source's job — the KB pairs a `SourceRow` with the
/// `Symbol` it routed the call through ([`SourceRow::attach`]), which is the symbol the
/// MOUNT resolved. That is what keeps one mounted name to exactly one resolution
/// (WI-916), and it also puts a source that owns several functors out of reach of
/// attributing a row to the wrong one: the type gives it nowhere to say so.
#[derive(Clone, Debug)]
pub struct SourceRow {
    pub row: Value,
    pub key: RowKey,
}

impl SourceRow {
    /// The ONE place an external [`FactRef`] is minted.
    fn attach(self, owner: Symbol) -> StoredRow {
        StoredRow {
            row: self.row,
            reference: FactRef::external(owner, self.key),
        }
    }
}

/// One owner per functor. `owned` + `query` provide the read half; mutation
/// defaults are the loud capability backstop for the write seam.
pub trait ExtentSource {
    /// Registration authority: the `(fully-qualified functor name, profile)`
    /// pairs this source owns. **This is the ONLY place a source's names are read**:
    /// [`KnowledgeBase::register_extent_owner`] resolves each to a `Symbol` (a name that
    /// denotes nothing is a loud [`ExtentRegError::UnresolvableName`], one that denotes
    /// several a loud [`ExtentRegError::AmbiguousName`], one that denotes an `internal`
    /// symbol a loud [`ExtentRegError::ForbiddenInternal`]), and everything downstream —
    /// mounts, profiles, and every external [`FactRef`] — is `Symbol`-keyed from there.
    /// A backend can only speak names, so the boundary is String HERE and `Symbol` past
    /// registration; a second reading is a second chance to disagree with the first
    /// (WI-916).
    fn owned(&self) -> Vec<(String, ExtentProfile)>;

    /// The discrimination contract of the mounted subtree: a lazy cursor over the
    /// ground rows matching `pattern` (see the module-level "query contract").
    /// Returns a **superset** of the rows satisfying `pattern.bound`; the engine
    /// re-filters. An unsupported `pattern.mode` is a loud
    /// [`ExtentError::NoSupportedMode`], never a silent empty cursor.
    fn query(
        &self,
        kb: &KnowledgeBase,
        pattern: &QueryPattern,
    ) -> Result<Box<dyn ExtentCursor>, ExtentError>;

    fn persist(&mut self, _row: &Value, _meta: Option<&Value>) -> Result<SourceRow, ExtentError> {
        Err(ExtentError::NotWritable)
    }
    fn retract(&mut self, _key: &RowKey) -> Result<bool, ExtentError> {
        Err(ExtentError::NotWritable)
    }
    fn update(
        &mut self,
        _key: &RowKey,
        _new: &Value,
        _meta: Option<&Value>,
    ) -> Result<Option<SourceRow>, ExtentError> {
        Err(ExtentError::NotWritable)
    }
}

/// Lazy, carrier-neutral, ground rows. Errors are per-row so a fallible backend
/// fails loud, never truncates silent. In-memory sources never error per row.
pub trait ExtentCursor {
    fn next(&mut self, kb: &KnowledgeBase) -> Option<Result<SourceRow, ExtentError>>;
}

// ── The query-contract types ───────────────────────────────────

/// The digested selection for one call — the engine already walked the goal, so
/// the backend receives a chosen `mode` and the ground `bound`, never a raw goal.
#[derive(Clone, Debug)]
pub struct QueryPattern {
    /// Index into the owning [`ExtentProfile::query_modes`] this call took.
    pub mode: usize,
    /// Every fully-ground argument slot as `slot = value` (ground equality only).
    /// Carries ALL ground args (not just the mode's `required_ground`) for
    /// maximum pushdown; a mode gates *capability*, `bound` drives *filtering*.
    pub bound: Vec<(ArgKey, Value)>,
}

/// A functor argument slot — named or positional. `Copy` (both `Symbol` and
/// `u32` are), so `required_ground` / `bound` membership checks are cheap.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ArgKey {
    Named(Symbol),
    Pos(u32),
}

/// One declared pattern description: the slots a caller must ground for this
/// mode to apply. An empty `required_ground` is the *enumeration* mode.
#[derive(Clone, Debug)]
pub struct QueryMode {
    pub required_ground: Vec<ArgKey>,
}

/// The read profile of a functor's extent. This slice's axes only; intrinsic
/// mirror policy is materialized separately in [`ExtentRegistry`] because it
/// is keyed by a backend's qualified functor name, not a mounted `Symbol`.
#[derive(Clone, Debug)]
pub struct ExtentProfile {
    /// The store's pattern descriptions, read at registration.
    pub query_modes: Vec<QueryMode>,
    /// Whether the whole extent can be streamed (an all-free goal answered).
    pub enumerable: bool,
    /// Whether `query` returns EVERY matching row (no sampling / truncation).
    pub complete: bool,
    /// Whether repeated reads are reproducible within a session.
    pub stability: Stability,
}

impl ExtentProfile {
    /// Engine-lite mode selection: the most-specific declared mode whose
    /// `required_ground` is a subset of the `ground` slots, or `None` when no
    /// mode applies (the caller maps `None` to a loud
    /// [`ExtentError::NoSupportedMode`] — this is how an *undeclared pattern* is
    /// refused, and how *enumeration on a non-enumerable source* is refused: an
    /// empty `ground` matches only a mode with empty `required_ground`, which a
    /// non-enumerable source does not declare).
    ///
    /// "Most-specific" = the satisfied mode requiring the most ground slots, so a
    /// keyed mode wins over the enumeration mode when both apply. On a tie (two
    /// satisfied modes requiring equally many slots) the LATER-declared one is
    /// chosen (`max_by_key` returns the last maximum) — an immaterial choice,
    /// since `bound` carries all ground args regardless of the mode picked.
    /// WI-797's resolver consumes this same method.
    pub fn select_mode(&self, ground: &[ArgKey]) -> Option<usize> {
        self.query_modes
            .iter()
            .enumerate()
            .filter(|(_, m)| m.required_ground.iter().all(|k| ground.contains(k)))
            .max_by_key(|(_, m)| m.required_ground.len())
            .map(|(i, _)| i)
    }
}

/// Read reproducibility. `Volatile` (and its observation memo) is a deferred
/// archetype — a loud registration error in v1, not a stub.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stability {
    Stable,
    Volatile,
}

/// Errors surfaced through `query` / a cursor. Grows with slices (the write seam
/// adds write failures). Result-over-panic so a CLI / codegen caller renders it
/// through its own error channel.
#[derive(Clone, Debug)]
pub enum ExtentError {
    /// No declared query mode applies to the requested pattern.
    NoSupportedMode,
    NotWritable,
    /// An external [`FactRef`]'s owner has no mounted source HERE. `op` labels the
    /// mutation. Within one KB this cannot arise — the reference is stamped with the
    /// symbol the mutation was routed through (WI-916), and a mount is never removed —
    /// so it reports the one thing that can: a reference carried into a DIFFERENT KB,
    /// where its `Symbol` denotes something else or nothing. Loud, never a silent
    /// `Ok(false)`.
    ///
    /// The owner rides as its `Symbol` and is rendered as such, NOT as a name: this KB's
    /// symbol table is the wrong book to look a foreign symbol up in — an in-range index
    /// names a DIFFERENT functor, and an out-of-range one makes `local_name_of` panic
    /// outright (it indexes `defs`). A caller holding the producing KB can name it.
    UnmountedOwner {
        op: String,
        owner: Symbol,
    },
    /// A backend-specific failure (I/O, a remote error), carrying its message.
    Backend(String),
}

impl std::fmt::Display for ExtentError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ExtentError::NoSupportedMode => {
                write!(
                    f,
                    "extent source: no declared query mode applies to this pattern"
                )
            }
            ExtentError::NotWritable => write!(f, "extent source is not writable"),
            ExtentError::UnmountedOwner { op, owner } => write!(
                f,
                "{op}: this FactRef's owner ({owner:?}) has no mounted extent source in \
                 this knowledge base — a FactRef is only valid in the KB that produced it"
            ),
            ExtentError::Backend(msg) => write!(f, "extent source backend error: {msg}"),
        }
    }
}

impl std::error::Error for ExtentError {}

// ── The registry (kb.extents) ──────────────────────────────────

/// Handle into the [`ExtentRegistry`] source slab. Stable for the KB's lifetime.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SourceId(u32);

/// Errors from [`KnowledgeBase::register_extent_owner`]. Every variant is a loud
/// refusal — the interface refuses a capability it has not implemented (volatile,
/// non-enumerable oracle) rather than pretending to it, and refuses a structural
/// violation (double ownership, an ill-formed volatile profile).
#[derive(Clone, Debug)]
pub enum ExtentRegError {
    /// An `owned()` name did not resolve to a defined symbol.
    UnresolvableName(String),
    /// An `owned()` name resolved to SEVERAL symbols — the opposite fault of
    /// `UnresolvableName`, and one that declaring the name cannot fix: the repair is to
    /// qualify the mount, or to stop importing both candidates (WI-907).
    AmbiguousName {
        functor: String,
        candidates: Vec<String>,
        /// What `candidates` are readings of — only the HEAD of a dotted `functor` when
        /// that is the contested segment (WI-918).
        contested: Contested,
    },
    /// An `owned()` name denotes a symbol that EXISTS but is `internal` to `declared_in`,
    /// so it is invisible from `<global>`, where a host name is read. Distinct from
    /// `UnresolvableName` because the repairs differ — declaring the name cannot fix
    /// this one; exporting the member (dropping `internal`) or not mounting it can
    /// (WI-911).
    ForbiddenInternal {
        functor: String,
        declared_in: String,
    },
    /// The functor already has a registered extent owner (single-owner rule).
    AlreadyOwned { functor: String },
    /// The functor already has resident facts/rules in `kb.rules` — mounting an
    /// owner over it would make the extent a SECOND, invisible source of truth.
    /// The registration-time complement of the loader's `FunctorOwnedByExtent`
    /// refusal (both enforce the single-owner rule, from the two orderings:
    /// mount-then-load vs load-then-mount). WI-797.
    ResidentCollision { functor: String },
    /// A `Volatile` source declared more than one query mode — the permanent
    /// well-formedness invariant of a volatile source (at most one mode, so its
    /// observation memo has a single key). Checked ahead of the v1 volatile gate
    /// so the violation surfaces as itself.
    VolatileMultiMode { functor: String, modes: usize },
    /// `Stability::Volatile` — deferred archetype (volatile + observation memo),
    /// a loud registration error until its slice lands.
    VolatileUnsupported { functor: String },
    /// A non-enumerable source — the deferred oracle archetype, a loud
    /// registration error until its slice lands.
    NonEnumerable { functor: String },
    /// Two mirrors declared coverage of one functor. The mirror-role counterpart of
    /// `AlreadyOwned`: a functor has one durable home, so a second claim is a
    /// configuration error rather than a pick-one (WI-830).
    MirrorConflict { functor: String, existing: String },
    /// One functor claimed in BOTH roles — owned by a mounted source and covered by a
    /// mirror. The owner branch answers reads first, so the mirror would simply never be
    /// consulted; refused in both registration orders rather than silently shadowed.
    RoleConflict { functor: String },
}

impl std::fmt::Display for ExtentRegError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ExtentRegError::UnresolvableName(name) => {
                write!(
                    f,
                    "register_extent_owner: unresolvable functor name '{name}'"
                )
            }
            ExtentRegError::ForbiddenInternal {
                functor,
                declared_in,
            } => write!(
                f,
                "register_extent_owner: functor '{functor}' is internal to '{declared_in}' \
                 and cannot be mounted from outside it"
            ),
            ExtentRegError::AmbiguousName {
                functor,
                candidates,
                contested,
            } => write!(
                f,
                "register_extent_owner: ambiguous functor name '{functor}': {} \
                 {candidates:?}; mount it by qualified name",
                contested.candidates_label()
            ),
            ExtentRegError::AlreadyOwned { functor } => write!(
                f,
                "register_extent_owner: functor '{functor}' already has an extent owner"
            ),
            ExtentRegError::ResidentCollision { functor } => write!(
                f,
                "register_extent_owner: functor '{functor}' already has resident facts/rules; \
                 a mounted source must own its functor exclusively (seed it through the store)"
            ),
            ExtentRegError::VolatileMultiMode { functor, modes } => write!(
                f,
                "register_extent_owner: volatile source for '{functor}' declares {modes} query \
                 modes; a volatile source must declare at most one"
            ),
            ExtentRegError::VolatileUnsupported { functor } => write!(
                f,
                "register_extent_owner: volatile source for '{functor}' is not supported in v1 \
                 (deferred archetype)"
            ),
            ExtentRegError::NonEnumerable { functor } => write!(
                f,
                "register_extent_owner: non-enumerable source for '{functor}' is not supported in \
                 v1 (deferred oracle archetype)"
            ),
            ExtentRegError::MirrorConflict { functor, existing } => write!(
                f,
                "register_mirror: functor '{functor}' is already mirrored by `{existing}`; \
                 a functor has one durable home"
            ),
            ExtentRegError::RoleConflict { functor } => write!(
                f,
                "functor '{functor}' is claimed as both an extent owner's and a mirror's; \
                 an owner answers its own reads, so the mirror would never be consulted"
            ),
        }
    }
}

impl std::error::Error for ExtentRegError {}

// ── The declared binding (057 §"Configuration & bootstrap") ────

/// Which registration role a declared binding asks for. The anthill-side
/// `anthill.persistence.ExtentRole`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExtentRole {
    /// The store answers reads; the resident subtree is empty.
    Owner,
    /// The KB answers reads; the store is a write-through durability mirror.
    Mirror,
}

impl ExtentRole {
    /// The qualified name of the anthill variant, in the `ns.Enum.variant` spelling
    /// `Monotonicity::reflect_variant_qname` uses.
    pub fn qname(self) -> &'static str {
        match self {
            ExtentRole::Owner => "anthill.persistence.ExtentRole.owner",
            ExtentRole::Mirror => "anthill.persistence.ExtentRole.mirror",
        }
    }
}

/// One decoded `ExtentBinding` fact. `store` is the value the project WROTE — the host
/// matches it against its own backend factory, since only the host has the native code.
#[derive(Clone, Debug)]
pub struct ExtentBindingDecl {
    pub store: Value,
    pub role: ExtentRole,
    pub covers: Vec<Symbol>,
}

/// Why a declared binding could not be read. Every variant is a binding the project
/// wrote that this failed to honor, so each is loud rather than skipped.
#[derive(Clone, Debug)]
pub enum ExtentBindingError {
    /// `ExtentBinding` facts exist but `anthill.persistence.ExtentRole` does not
    /// resolve — a partial persistence substrate, not a configuration choice.
    MissingRoleSort,
    /// `anthill.prelude.List` does not resolve, so `covers` cannot be walked at all.
    /// The prelude twin of [`Self::MissingRoleSort`], and NOT a `covers` fault: the
    /// project may have written a perfectly good list.
    MissingListSort,
    /// The underlying fact read failed (a bodied `ExtentBinding` rule, most likely).
    Read(String),
    /// A binding row is missing a declared field.
    MissingField { field: String },
    /// The `role` field carries no functor — a variable or a non-entity carrier.
    UnreadableRole,
    /// The `role` field names something that is not an `ExtentRole` variant.
    UnknownRole { role: String },
    /// A `covers` entry carries no functor.
    UnreadableCover,
    /// `covers` is not a well-formed `cons`/`nil` list — an open tail, a variable, or
    /// some other carrier. Distinct from [`Self::EmptyCovers`]: "I could not read the
    /// list" and "the list is empty" are different faults with different repairs.
    MalformedCovers,
    /// A binding that covers nothing declares nothing. Refused rather than
    /// registered as a no-op, which would read as "configured" while binding no rows.
    EmptyCovers,
}

impl std::fmt::Display for ExtentBindingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ExtentBindingError::MissingRoleSort => write!(
                f,
                "extent_bindings: `anthill.persistence.ExtentRole` does not resolve; the \
                 persistence substrate is loaded only in part"
            ),
            ExtentBindingError::MissingListSort => write!(
                f,
                "extent_bindings: `anthill.prelude.List` does not resolve, so `covers` \
                 cannot be read; the prelude is loaded only in part"
            ),
            ExtentBindingError::Read(e) => write!(f, "extent_bindings: {e}"),
            ExtentBindingError::MissingField { field } => write!(
                f,
                "extent_bindings: a binding is missing its `{field}` field"
            ),
            ExtentBindingError::UnreadableRole => write!(
                f,
                "extent_bindings: a binding's `role` names no functor; write `mirror()` or \
                 `owner()`"
            ),
            ExtentBindingError::UnknownRole { role } => write!(
                f,
                "extent_bindings: `{role}` is not an ExtentRole; write `mirror()` or `owner()`"
            ),
            ExtentBindingError::UnreadableCover => {
                write!(f, "extent_bindings: a `covers` entry names no functor")
            }
            ExtentBindingError::MalformedCovers => write!(
                f,
                "extent_bindings: `covers` is not a ground list; coverage decides which \
                 rows keep a durable home, so a partly-readable list is not an answer"
            ),
            ExtentBindingError::EmptyCovers => write!(
                f,
                "extent_bindings: a binding covers no functor; a binding that binds nothing \
                 is a configuration mistake, not an empty configuration"
            ),
        }
    }
}

impl std::error::Error for ExtentBindingError {}

/// KB-owned aggregate of extent sources — successor to the retired `RouteHandler`
/// registry (WI-797).
/// Sources live in a `SourceId`-keyed slab; `mounts` names the owner of each
/// functor; `profiles` materializes each owned functor's read profile once, at
/// registration.
#[derive(Default)]
pub(crate) struct ExtentRegistry {
    /// `SourceId`-keyed slab. A `SourceId` is an index; sources are never
    /// removed, so indices stay valid for the KB's lifetime.
    sources: Vec<Box<dyn ExtentSource>>,
    /// Functor → owning source. The exclusive read-ownership table.
    mounts: HashMap<Symbol, SourceId>,
    /// Functor → materialized read profile, resolved once at registration.
    profiles: HashMap<Symbol, ExtentProfile>,
    /// Resident extents' durability mirrors, keyed by the host's canonical
    /// store value. Mirrors never answer reads: `kb.rules` remains their one
    /// extent owner. Keeping them here makes that role KB-owned rather than an
    /// evaluator side table.
    mirrors: HashMap<String, Box<dyn Store>>,
    /// Functor → the mirror that durably backs it. The mirror-role counterpart of
    /// `mounts`, and resolved at registration for the same reason: a mirror is
    /// declared to cover named functors, and the name question gets exactly one
    /// answer, asked once (WI-916/919).
    ///
    /// A mirror covers functors a BACKEND cannot enumerate — a file store is
    /// per-FILE and holds whatever the file holds — so coverage arrives as a
    /// REGISTRATION argument (the host reads it from the extent binding, 057
    /// §"Configuration & bootstrap"), not from a `Store` trait method.
    ///
    /// An absent functor is resident-only, which is a configuration fact, not an
    /// error: a KB with no mirrors at all is the ordinary in-memory case.
    mirror_of: HashMap<Symbol, String>,
    /// Intrinsic policies declared by mirrors, RESOLVED and materialized at
    /// registration — the same rule as `mounts` above, and for the same reason: a
    /// backend can only speak names, so the boundary is String at `owned_monotonicity`
    /// and `Symbol` from registration on. Keying this on the name instead meant the
    /// reader had to render a resolved `Symbol` BACK to text to ask, and any spelling
    /// the two sides did not share read as "no policy declared" (WI-919).
    ///
    /// Carries the DECLARING mirror's key alongside the policy so that re-registering
    /// under that key replaces its policies, exactly as it replaces its coverage. The two
    /// tables are written by one call and must forget together: a store re-registered
    /// declaring nothing used to leave its old `non_monotone` standing, and the
    /// proposal-053 retract guard kept honouring a policy no live backend claimed.
    mirror_monotonicity: HashMap<Symbol, (String, Monotonicity)>,
}

/// WI-SPGBP — the scoped half of an [`ExtentRegistry`].
///
/// The registry splits exactly as [`crate::intern::SymbolTable`] does, and for the same
/// reason. `sources` and `mirrors` hold LIVE HOST BACKENDS registered through a Rust API
/// (`Box<dyn ExtentSource>` / `Box<dyn Store>`), in a slab whose indices "stay valid for
/// the KB's lifetime" — an interner by another name, and not clonable in any case. The
/// tables that say WHICH FUNCTOR a backend currently owns are ordinary registrations, and
/// those a discard must undo: otherwise a functor mounted inside a layer keeps being
/// served by that layer's source after the layer is gone.
pub(crate) struct ExtentScopeSnapshot {
    mounts: HashMap<Symbol, SourceId>,
    profiles: HashMap<Symbol, ExtentProfile>,
    mirror_of: HashMap<Symbol, String>,
    mirror_monotonicity: HashMap<Symbol, (String, Monotonicity)>,
}

impl ExtentRegistry {
    /// WI-20261009-D0SD4 — why this registry cannot be part of an independent copy of
    /// its KB ([`crate::kb::KnowledgeBase::deep_clone`]), or `None` when it is bare.
    ///
    /// A mounted source or a mirror store is a LIVE HOST BACKEND — a connection, a
    /// file, a channel — that nothing here can duplicate, and two KBs writing through
    /// one would not be independent. So a registry that holds one, OR ANY RECORD OF
    /// ONE, is refused rather than copied without it.
    ///
    /// The records and not only the backends, because a backend can be out of the
    /// registry while its record is in: `take_mirror` removes the store for the length
    /// of the call that hands it the KB (`persist_resident`, `persistence_flush`), and
    /// a copy taken there would carry `mirror_of` and `mirror_monotonicity` naming a
    /// store it never had. Exhaustively destructured, as [`Self::snapshot_scoped`] is.
    pub(crate) fn deep_clone_refusal(&self) -> Option<crate::kb::deep_clone::DeepCloneError> {
        let ExtentRegistry {
            sources,
            mounts,
            profiles,
            mirrors,
            mirror_of,
            mirror_monotonicity,
        } = self;
        let records =
            mounts.len() + profiles.len() + mirror_of.len() + mirror_monotonicity.len();
        (!sources.is_empty() || !mirrors.is_empty() || records > 0).then(|| {
            crate::kb::deep_clone::DeepCloneError::LiveBackend {
                sources: sources.len(),
                mirrors: mirrors.len(),
                records,
            }
        })
    }

    /// WI-SPGBP — capture the scoped mount tables. Exhaustively destructured, so a field
    /// added to the registry fails to compile until it is classified.
    pub(crate) fn snapshot_scoped(&self) -> ExtentScopeSnapshot {
        let ExtentRegistry {
            // MONOTONE — live host backends in a never-shrinking slab (see the type doc).
            sources: _,
            mirrors: _,
            mounts,
            profiles,
            mirror_of,
            mirror_monotonicity,
        } = self;
        ExtentScopeSnapshot {
            mounts: mounts.clone(),
            profiles: profiles.clone(),
            mirror_of: mirror_of.clone(),
            mirror_monotonicity: mirror_monotonicity.clone(),
        }
    }

    /// WI-SPGBP — un-mount everything the layer mounted.
    pub(crate) fn restore_scoped(&mut self, snap: ExtentScopeSnapshot) {
        let ExtentScopeSnapshot {
            mounts,
            profiles,
            mirror_of,
            mirror_monotonicity,
        } = snap;
        self.mounts = mounts;
        self.profiles = profiles;
        self.mirror_of = mirror_of;
        self.mirror_monotonicity = mirror_monotonicity;
    }
}

impl ExtentRegistry {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    /// The owner of `functor`, or `None` when the functor is resident (served by
    /// the discrim tree, not a mounted source).
    pub(crate) fn owner(&self, functor: Symbol) -> Option<&dyn ExtentSource> {
        let id = *self.mounts.get(&functor)?;
        Some(self.sources[id.0 as usize].as_ref())
    }

    fn owner_mut(&mut self, functor: Symbol) -> Option<&mut dyn ExtentSource> {
        let id = *self.mounts.get(&functor)?;
        Some(self.sources[id.0 as usize].as_mut())
    }

    /// `policies` and `covers` are already resolved — see
    /// [`KnowledgeBase::register_mirror`], which owns the name question because only it
    /// can ask one.
    fn register_mirror(
        &mut self,
        key: String,
        mirror: Box<dyn Store>,
        policies: Vec<(Symbol, Monotonicity)>,
        covers: Vec<Symbol>,
    ) {
        // Registering under an existing key REPLACES that mirror, so everything that key
        // declared is replaced rather than unioned: re-registering the same store with a
        // narrower `covers` (or with fewer policies) must not leave the dropped entries
        // still standing in its name.
        self.mirror_of.retain(|_, k| *k != key);
        self.mirror_monotonicity.retain(|_, (k, _)| *k != key);
        for (functor, policy) in policies {
            self.mirror_monotonicity
                .insert(functor, (key.clone(), policy));
        }
        for functor in covers {
            self.mirror_of.insert(functor, key.clone());
        }
        self.mirrors.insert(key, mirror);
    }

    pub(crate) fn take_mirror(&mut self, key: &str) -> Option<Box<dyn Store>> {
        self.mirrors.remove(key)
    }

    pub(crate) fn put_mirror(&mut self, key: String, mirror: Box<dyn Store>) {
        let replaced = self.mirrors.insert(key, mirror);
        debug_assert!(replaced.is_none(), "mirror put without a matching take");
    }

    pub(crate) fn mirror(&self, key: &str) -> Option<&dyn Store> {
        Some(self.mirrors.get(key)?.as_ref())
    }

    pub(crate) fn mirror_monotonicity(&self, functor: Symbol) -> Option<Monotonicity> {
        self.mirror_monotonicity
            .get(&functor)
            .map(|(_, policy)| *policy)
    }

    /// The mirror durably backing `functor`, or `None` when the functor is
    /// resident-only.
    ///
    /// This used to be `sole_mirror_key`, which answered "the one mirror, if there is
    /// exactly one" and refused otherwise — a stand-in that made a SECOND mirror
    /// unregisterable in practice (WI-830). Coverage is declared now, so two mirrors
    /// coexist and each functor names its own.
    fn mirror_for(&self, functor: Symbol) -> Option<&str> {
        self.mirror_of.get(&functor).map(String::as_str)
    }

    /// Record that `key`'s mirror durably holds `functor`, established by a write rather
    /// than by a declaration. The caller has already refused a conflicting claim, so this
    /// either confirms what is there or adds a functor no mirror had spoken for.
    fn record_mirror_coverage(&mut self, functor: Symbol, key: String) {
        self.mirror_of.insert(functor, key);
    }

    /// The materialized read profile of `functor`, or `None` when unowned.
    pub(crate) fn profile(&self, functor: Symbol) -> Option<&ExtentProfile> {
        self.profiles.get(&functor)
    }

    #[allow(dead_code)]
    pub(crate) fn is_empty(&self) -> bool {
        self.sources.is_empty()
    }
}

impl KnowledgeBase {
    /// Assert a resident fact with guard checking and return its source-neutral
    /// reference. `sort_hint` is used only when the row head has no trigger
    /// sort, matching the reflect `KB.assert` contract; no `TermId` or `RuleId`
    /// crosses this write boundary.
    pub fn assert_checked_persistent(
        &mut self,
        row: Value,
        sort_hint: Option<Symbol>,
    ) -> Result<Option<StoredRow>, ExtentError> {
        self.check_fact_mutation_target(&row)
            .map_err(|e| ExtentError::Backend(e.to_string()))?;
        let term = crate::kb::node_occurrence::value_to_term(self, &row)
            .map_err(|e| ExtentError::Backend(format!("persistent assert: lower row: {e:?}")))?;
        let sort = self.fact_trigger_sort(&row).or(sort_hint).ok_or_else(|| {
            ExtentError::Backend(
                "persistent assert: row has no trigger sort and no sort hint".into(),
            )
        })?;
        // WI-922: a resident row is a FACT; `sort` is its guard trigger sort and
        // its domain, and is no longer also its clause kind.
        Ok(self
            .assert_checked(term, ClauseKind::Fact, sort, sort, None, ClauseLabel::Runtime)
            .map(|rule| StoredRow {
                row,
                reference: FactRef::resident(rule),
            }))
    }

    /// Register a durability mirror for resident facts. A mirror receives
    /// write-through persistence traffic but never becomes a read owner.
    ///
    /// `covers` names the functors this mirror durably backs — the extent binding's
    /// mirror half (057 §"Mounts, single owner, registration roles"). It is an ARGUMENT
    /// rather than a `Store` trait method because the backend cannot answer it: a file
    /// store is per-FILE and holds whichever functors the file holds, so the coverage
    /// is the project's declaration, read by the host and passed here. A row read
    /// through [`Self::read_stored_facts`] carries its mirror iff its functor is
    /// covered, which is what routes the eventual retract/update to durability.
    ///
    /// Its [`Store::owned_monotonicity`] names are resolved to `Symbol`s HERE, once, and
    /// the registry is keyed on them — the same rule, in the same vocabulary
    /// ([`ExtentRegError`]), as [`Self::register_extent_owner`]. All or nothing: if any
    /// declared name fails, no policy and no mirror is committed.
    ///
    /// A name that denotes NOTHING is refused rather than dropped, and that is the whole
    /// point of the refusal: the policy table's reader cannot tell a dropped entry from a
    /// functor no store spoke for, so a silent drop resurfaces as the `monotone` default
    /// — which the proposal-053 guard then reports as "not non_monotone", a policy
    /// verdict for a policy that WAS declared, one spelling away (WI-919, driven).
    /// Declaring a policy for a functor this KB does not have is therefore not
    /// expressible; no in-tree backend does it (the filesystem stores declare none at
    /// all), and if a schema-reading backend ever needs to, that is a decision to take
    /// deliberately, not by tolerating this silence.
    pub fn register_mirror(
        &mut self,
        key: String,
        mirror: Box<dyn Store>,
        covers: &[&str],
    ) -> Result<(), ExtentRegError> {
        let declared = mirror.owned_monotonicity();
        let mut resolved = Vec::with_capacity(declared.len());
        for (name, policy) in declared {
            resolved.push((self.registration_symbol(&name)?, policy));
        }
        // Resolve + validate ALL covered functors before committing any, the same
        // all-or-nothing rule `register_extent_owner` follows.
        let mut covered = Vec::with_capacity(covers.len());
        for name in covers {
            let sym = self.registration_symbol(name)?;
            // Two mirrors claiming one functor is the ambiguity `sole_mirror_key` used
            // to hit at READ time, one call too late to say who declared what. Refuse it
            // at registration, where both spellings are still in hand.
            if let Some(existing) = self.extents.mirror_for(sym) {
                if existing != key {
                    return Err(ExtentRegError::MirrorConflict {
                        functor: (*name).to_owned(),
                        existing: existing.to_owned(),
                    });
                }
            }
            // The roles are exclusive, not layered: an OWNER answers reads from its own
            // query and `read_stored_facts` takes that branch first, so a mirror declared
            // over an owned functor would never see a row — silently. That is exactly the
            // WI-437 shape (a GitHub owner registered beside the file mirror), so it is
            // refused in both orders: here, and in `register_extent_owner`.
            if self.extents.mounts.contains_key(&sym) {
                return Err(ExtentRegError::RoleConflict {
                    functor: (*name).to_owned(),
                });
            }
            covered.push(sym);
        }
        self.extents.register_mirror(key, mirror, resolved, covered);
        Ok(())
    }

    /// The project's declared extent bindings (057 §"Configuration & bootstrap"),
    /// decoded from `anthill.persistence.ExtentBinding` facts.
    ///
    /// This is the READ half only: it says which store supplies which functors in which
    /// role, and stops there. Instantiating the named backend is the HOST's job, because
    /// a backend is native code — declarative configuration chooses among the host's
    /// compiled-in backends, it cannot introduce new ones — so the store field comes back
    /// as the `Value` the project wrote and the host matches it against its own factory.
    ///
    /// An unresolvable `ExtentBinding` symbol yields an EMPTY list rather than an error,
    /// and that is not a silent skip: the symbol is declared by `anthill.persistence`, so
    /// its absence means that namespace was never loaded, and a KB without the
    /// persistence substrate cannot have bindings to find. Every other fault — a
    /// malformed row, an unreadable role, a `covers` entry that names nothing — is loud,
    /// because each of those is a binding the project DID write and this failed to honor.
    pub fn extent_bindings(&self) -> Result<Vec<ExtentBindingDecl>, ExtentBindingError> {
        let Some(binding_sym) = self.try_resolve_symbol("anthill.persistence.ExtentBinding") else {
            return Ok(Vec::new());
        };
        let owner_sym = self.role_symbol(ExtentRole::Owner)?;
        let mirror_sym = self.role_symbol(ExtentRole::Mirror)?;

        let rows = self
            .read_facts(binding_sym, &[], BodiedRulePolicy::Refuse)
            .map_err(|e| ExtentBindingError::Read(e.to_string()))?;

        let mut out = Vec::with_capacity(rows.len());
        for row in rows {
            let field = |name: &str| -> Result<Value, ExtentBindingError> {
                self.named_field(&row, name)
                    .ok_or_else(|| ExtentBindingError::MissingField {
                        field: name.to_owned(),
                    })
            };
            let store = field("store")?;
            let role_value = field("role")?;
            let covers_value = field("covers")?;

            let role_sym = crate::eval::eval::value_functor(self, &role_value)
                .ok_or_else(|| ExtentBindingError::UnreadableRole)?;
            let role = if role_sym == owner_sym {
                ExtentRole::Owner
            } else if role_sym == mirror_sym {
                ExtentRole::Mirror
            } else {
                return Err(ExtentBindingError::UnknownRole {
                    role: self.qualified_name_of(role_sym).to_string(),
                });
            };

            // STRICTLY, not via `value_list_to_vec`. That walker ends on `_ => break`, so
            // a partial or non-list `covers` decodes to a SHORTER list and is accepted as
            // complete coverage — the dropped functors then silently lose their durability
            // leg, and a non-list degrades to `[]` and gets reported as `EmptyCovers`,
            // naming the wrong fault. Coverage decides which rows survive a retract, so
            // "the part of it I could read" is not an answer.
            let elements = self.strict_list_elements(&covers_value)?;
            let mut covers = Vec::with_capacity(elements.len());
            for element in elements {
                // A `covers` entry names an entity — as written (`WorkItem`) or as its
                // type (`WorkItem[]`, whose head is the type face) — and both spellings,
                // and the WI-511 Ref/Fn pair, land on the one declaration.
                let sym = crate::eval::eval::type_value_decl(self, &element)
                    .ok_or(ExtentBindingError::UnreadableCover)?;
                covers.push(sym);
            }
            if covers.is_empty() {
                return Err(ExtentBindingError::EmptyCovers);
            }

            out.push(ExtentBindingDecl {
                store,
                role,
                covers,
            });
        }
        Ok(out)
    }

    /// The symbol of an [`ExtentRole`] variant. Compared by interned identity rather
    /// than name, for the reason the repo's representation note gives and
    /// `reflect_fact_monotonicity` follows: a user entity sharing the short name
    /// `mirror` must not read as this one.
    fn role_symbol(&self, role: ExtentRole) -> Result<Symbol, ExtentBindingError> {
        self.try_resolve_symbol(role.qname())
            .ok_or(ExtentBindingError::MissingRoleSort)
    }

    /// Walk a `cons`/`nil` list, refusing anything that is not one. The tolerant
    /// `value_list_to_vec` stops at the first cell it cannot read and returns what it had,
    /// which is right for a best-effort reader and wrong for configuration: a truncated
    /// `covers` is indistinguishable from a shorter one that was meant.
    fn strict_list_elements(&self, list: &Value) -> Result<Vec<Value>, ExtentBindingError> {
        // Resolved with a refusal of their own, not as `Option`s folded into the walk: an
        // unresolvable `cons`/`nil` made EVERY well-formed list compare unequal to both,
        // so a KB missing the prelude blamed the project's `covers` for the absence of
        // the list sort itself. Same "substrate loaded only in part" condition
        // `MissingRoleSort` reports, so it reports it (found in review).
        let cons = self
            .try_resolve_symbol("anthill.prelude.List.cons")
            .ok_or(ExtentBindingError::MissingListSort)?;
        let nil = self
            .try_resolve_symbol("anthill.prelude.List.nil")
            .ok_or(ExtentBindingError::MissingListSort)?;
        let mut out = Vec::new();
        let mut cursor = list.clone();
        loop {
            let head = crate::eval::eval::value_functor(self, &cursor);
            if head == Some(nil) {
                return Ok(out);
            }
            if head != Some(cons) {
                return Err(ExtentBindingError::MalformedCovers);
            }
            let element = self
                .named_field(&cursor, "head")
                .ok_or(ExtentBindingError::MalformedCovers)?;
            let tail = self
                .named_field(&cursor, "tail")
                .ok_or(ExtentBindingError::MalformedCovers)?;
            out.push(element);
            cursor = tail;
        }
    }

    /// A named field of a fact row, by local name, across both carriers a row arrives in:
    /// a source-loaded fact is a hash-consed `Value::Term`, a runtime-built one a
    /// `Value::Entity`. Public because a host reading its own [`Self::extent_bindings`]
    /// needs exactly this and must not re-derive it per carrier — the declared store term
    /// is a `Term` and every host would otherwise write the `Entity`-only half first
    /// (measured: this one did).
    pub fn row_field(&self, row: &Value, name: &str) -> Option<Value> {
        self.named_field(row, name)
    }

    /// A named field of a decoded fact row, by local name.
    fn named_field(&self, row: &Value, name: &str) -> Option<Value> {
        match row {
            Value::Entity { named, .. } => named
                .iter()
                .find(|(s, _)| self.local_name_of(*s) == name)
                .map(|(_, v)| v.clone()),
            Value::Term { id, .. } => {
                use crate::kb::term::TermSource;
                let crate::kb::term::Term::Fn { named_args, .. } = self.term(*id) else {
                    return None;
                };
                named_args
                    .iter()
                    .find(|(label, _)| self.local_name_of(*label) == name)
                    .map(|(_, value)| Value::term(*value))
            }
            _ => None,
        }
    }

    /// The functor a HOST-supplied REGISTRATION name denotes, or the typed refusal
    /// saying why it denotes no single one.
    ///
    /// One spelling for both registration paths — a source's `owned()` functor and a
    /// mirror's `owned_monotonicity()` functor are the same question asked by the same
    /// kind of author, so they get the same answer and the same refusals. They were
    /// briefly two copies of this match; the second one is what WI-919 was.
    ///
    /// WI-1075 — A HOST NAME IS READ RELATIVE TO THE TOP-LEVEL SCOPE, like source text
    /// written there, which is `resolve_name_in_global`'s whole point: a mount must not
    /// take a functor its author never named. So `"a.b.Rel"` binds the head `a` at
    /// the top level and resolves `b.Rel` under it — which every LOADED KB supports, since
    /// `scan_definitions` defines each declaration's dot-separated prefixes as implicit
    /// namespaces. A host that means the ROOT whatever is in scope there says so the way
    /// source does, by embedding the marker in its string: `"..a.b.Rel"`. Nothing
    /// in-tree registers a functor name today, so this is API surface rather than a
    /// migration.
    fn registration_symbol(&self, name: &str) -> Result<Symbol, ExtentRegError> {
        match self.resolve_name_in_global(name) {
            ResolveResult::Found(sym) => Ok(sym),
            ResolveResult::Ambiguous(cands, contested) => Err(ExtentRegError::AmbiguousName {
                functor: name.to_owned(),
                candidates: self.candidate_names(&cands),
                contested,
            }),
            // WI-911: the ladder's DIAGNOSTIC half, the same re-read a loader position
            // makes — a name that exists and is hidden is not reported as absent.
            ResolveResult::NotFound => Err(match self.hidden_internal_in_global(name) {
                Some(declared_in) => ExtentRegError::ForbiddenInternal {
                    functor: name.to_owned(),
                    declared_in,
                },
                None => ExtentRegError::UnresolvableName(name.to_owned()),
            }),
        }
    }

    pub(crate) fn take_mirror(&mut self, key: &str) -> Option<Box<dyn Store>> {
        self.extents.take_mirror(key)
    }

    pub(crate) fn put_mirror(&mut self, key: String, mirror: Box<dyn Store>) {
        self.extents.put_mirror(key, mirror);
    }

    pub(crate) fn mirror(&self, key: &str) -> Option<&dyn Store> {
        self.extents.mirror(key)
    }

    pub(crate) fn mirror_monotonicity(&self, functor: Symbol) -> Option<Monotonicity> {
        self.extents.mirror_monotonicity(functor)
    }

    /// Assert through the mounted owner when one exists, otherwise into the
    /// resident extent. The returned reference is the sole mutation locator.
    pub fn assert_persistent(
        &mut self,
        row: Value,
        meta: Option<Value>,
    ) -> Result<StoredRow, ExtentError> {
        let functor = row.head(self).functor_sym().ok_or_else(|| {
            ExtentError::Backend("persistent assert requires a functor-headed row".into())
        })?;
        if let Some(source) = self.extents.owner_mut(functor) {
            let written = source.persist(&row, meta.as_ref())?;
            // The reference records the functor the call was ROUTED through, which is
            // the symbol its mount resolved — so the retract below finds this same
            // owner without asking a name question again (WI-916).
            return Ok(written.attach(functor));
        }
        self.check_fact_mutation_target(&row)
            .map_err(|e| ExtentError::Backend(e.to_string()))?;
        let term = crate::kb::node_occurrence::value_to_term(self, &row)
            .map_err(|e| ExtentError::Backend(format!("persistent assert: lower row: {e:?}")))?;
        let (clause_kind, domain) = self.resident_fact_keys(functor);
        let rule = self.assert_fact(term, clause_kind, domain, None, ClauseLabel::Runtime);
        Ok(StoredRow {
            row,
            reference: FactRef::resident(rule),
        })
    }

    /// The `(sort, domain)` a RESIDENT persisted fact is stored under — the one place
    /// the two resident writers decide it, so they cannot drift apart.
    ///
    /// SORT is `Fact`, which is not a placeholder: it is the loader's own default for a
    /// `fact` carrying no `sort:` annotation (`load_fact`), so a runtime write and a
    /// source write agree on it.
    ///
    /// DOMAIN is the scope that DECLARES `functor`. A runtime write has no source
    /// position, so there is no scope it was "written in" to copy — a source `fact` takes
    /// the scope it is WRITTEN in, which for one functor may be any scope that can see
    /// it, so no derivation reproduces that. This is therefore a DECISION: of the scopes
    /// available, the declaring one is the only one that is about this functor at all.
    ///
    /// What it replaces was not a rival derivation but the constant `anthill.todo` — one
    /// tool's namespace stamped on every embedder's writes, through a seam (proposal 057)
    /// any `Store.persist` reaches. What that cost is measured in
    /// `wi920_resident_write_domain_test`.
    ///
    /// A head that declares NO scope — a bare-interned name, which `Store.persist`
    /// accepts and existing callers use — takes the top-level scope. Not a fallback
    /// standing in for a missing answer: the top level is where such a name lives, and it
    /// is the domain the loader gives a TOP-LEVEL source `fact` (measured). So the rule
    /// reads the same either way — a fact is filed under the scope its head belongs to.
    fn resident_fact_keys(&mut self, functor: Symbol) -> (ClauseKind, Symbol) {
        let domain = self
            .declaring_scope_symbol(functor)
            .unwrap_or_else(|| self.global_scope().owner());
        (ClauseKind::Fact, domain)
    }

    /// Persist through a registered resident-extent mirror, then assert the
    /// resident shadow. The durable write precedes the KB mutation and both the
    /// mirror association and private RuleId stay inside the returned FactRef.
    ///
    /// A PERSIST RECORDS COVERAGE (WI-830). This used to stamp its mirror onto whatever
    /// it was handed, while [`Self::read_stored_facts`] stamps one only on a COVERED
    /// functor — so a row reached the two ways carried two different durability legs, and
    /// the read-side one silently dropped the resident row while leaving the durable row
    /// on disk.
    ///
    /// The two agree now because a write into a mirror *makes* that mirror the functor's
    /// durable home: configured coverage (the declared binding) and demonstrated coverage
    /// (this) are the same relation established from two ends. Refusing an undeclared
    /// functor instead was the other candidate and is wrong — `Store.persist` accepts a
    /// bare-interned head that no declaration mentions (WI-920, measured), so a refusal
    /// would break a supported path to fix a bookkeeping fault.
    ///
    /// A functor already claimed by a DIFFERENT mirror is still loud: that is two durable
    /// homes for one functor, which is the one thing coverage exists to prevent.
    pub(crate) fn persist_mirrored(
        &mut self,
        mirror_key: &str,
        row: Value,
        _meta: Option<Value>,
    ) -> Result<StoredRow, ExtentError> {
        let functor = row.head(self).functor_sym().ok_or_else(|| {
            ExtentError::Backend("persistent persist requires a functor-headed row".into())
        })?;
        if let Some(covering) = self.extents.mirror_for(functor) {
            if covering != mirror_key {
                return Err(ExtentError::Backend(format!(
                    "persistent persist: functor `{}` is already mirrored by `{covering}`, \
                     not by `{mirror_key}`; a functor has one durable home",
                    self.local_name_of(functor),
                )));
            }
        }
        // Roles are exclusive, and this path can reach an owned functor: the persist
        // builtin routes by the STORE's key, so nothing upstream consulted `mounts`.
        // Recording coverage here would establish the owner/mirror overlap that
        // `register_mirror` and `register_extent_owner` both refuse.
        if self.extents.owner(functor).is_some() {
            return Err(ExtentError::Backend(format!(
                "persistent persist: functor `{}` is owned by a mounted extent source; \
                 write it through its owner, not through mirror `{mirror_key}`",
                self.local_name_of(functor),
            )));
        }
        self.check_fact_mutation_target(&row)
            .map_err(|e| ExtentError::Backend(e.to_string()))?;
        let term = crate::kb::node_occurrence::value_to_term(self, &row)
            .map_err(|e| ExtentError::Backend(format!("persistent persist: lower row: {e:?}")))?;
        // The SAME pair the mirror is handed and the resident shadow is asserted under,
        // so the durable write and the in-memory one agree by construction.
        let (clause_kind, domain) = self.resident_fact_keys(functor);
        let mut mirror = self.take_mirror(mirror_key).ok_or_else(|| {
            ExtentError::Backend(format!(
                "persistent persist: no mirror registered for key `{mirror_key}`"
            ))
        })?;
        let outcome = mirror.persist(self, term, clause_kind, domain, None);
        self.put_mirror(mirror_key.to_owned(), mirror);
        outcome.map_err(|e| ExtentError::Backend(e.to_string()))?;
        // The durable write SUCCEEDED, so this mirror now holds rows of this functor —
        // record it, so a later `read_stored_facts` hands back the same durability leg
        // this call is about to stamp. Recorded after the write, never before: a failed
        // persist must not leave coverage claiming a home that took nothing.
        self.extents
            .record_mirror_coverage(functor, mirror_key.to_owned());
        let rule = self.assert_fact(term, clause_kind, domain, None, ClauseLabel::Runtime);
        Ok(StoredRow {
            row,
            reference: FactRef::resident_mirrored(rule, mirror_key.to_owned()),
        })
    }

    pub fn retract_persistent(&mut self, reference: &FactRef) -> Result<bool, ExtentError> {
        if let Some(rule) = reference.resident_rule() {
            if !self.is_rule_alive(rule) {
                return Ok(false);
            }
            let row = self.rule_head_value(rule).clone();
            self.check_fact_mutation_target(&row)
                .map_err(|e| ExtentError::Backend(e.to_string()))?;
            if let Some(mirror_key) = reference.resident_mirror() {
                let mirror_key = mirror_key.to_owned();
                let mut mirror = self.take_mirror(&mirror_key).ok_or_else(|| {
                    ExtentError::Backend(format!(
                        "persistent retract: no mirror registered for key `{mirror_key}`"
                    ))
                })?;
                let outcome = mirror.retract(self, rule);
                self.put_mirror(mirror_key, mirror);
                outcome.map_err(|e| ExtentError::Backend(e.to_string()))?;
            }
            self.retract(rule);
            return Ok(true);
        }
        let (owner, key) = reference.external_parts().expect("known FactRef form");
        self.external_owner_mut("persistent retract", owner)?
            .retract(key)
    }

    pub fn update_persistent(
        &mut self,
        reference: &FactRef,
        new: Value,
        meta: Option<Value>,
    ) -> Result<Option<StoredRow>, ExtentError> {
        if let Some(rule) = reference.resident_rule() {
            if !self.is_rule_alive(rule) {
                return Ok(None);
            }
            let old = self.rule_head_value(rule).clone();
            self.check_fact_mutation_target(&old)
                .map_err(|e| ExtentError::Backend(e.to_string()))?;
            self.check_fact_mutation_target(&new)
                .map_err(|e| ExtentError::Backend(e.to_string()))?;
            let term = crate::kb::node_occurrence::value_to_term(self, &new).map_err(|e| {
                ExtentError::Backend(format!("persistent update: lower row: {e:?}"))
            })?;
            let clause_kind = self.rule_clause_kind(rule);
            let domain = self.rule_domain(rule);
            let mirror_key = reference.resident_mirror().map(str::to_owned);
            if let Some(key) = &mirror_key {
                let mut mirror = self.take_mirror(key).ok_or_else(|| {
                    ExtentError::Backend(format!(
                        "persistent update: no mirror registered for key `{key}`"
                    ))
                })?;
                let outcome = mirror.update(self, rule, term, clause_kind, domain, None);
                self.put_mirror(key.clone(), mirror);
                outcome.map_err(|e| ExtentError::Backend(e.to_string()))?;
            }
            self.retract(rule);
            let replacement =
                self.assert_fact(term, clause_kind, domain, None, ClauseLabel::Runtime);
            let reference = match mirror_key {
                Some(key) => FactRef::resident_mirrored(replacement, key),
                None => FactRef::resident(replacement),
            };
            return Ok(Some(StoredRow {
                row: new,
                reference,
            }));
        }
        let (owner, key) = reference.external_parts().expect("known FactRef form");
        let updated = self
            .external_owner_mut("persistent update", owner)?
            .update(key, &new, meta.as_ref())?;
        // The replacement row stays under the SAME owner the update was routed to.
        Ok(updated.map(|replacement| replacement.attach(owner)))
    }

    /// The mounted source that owns an external [`FactRef`]'s row; `op` labels the
    /// operation, so retract and update share ONE lookup.
    ///
    /// This asks NO name question. The reference carries the `Symbol`
    /// `register_extent_owner` resolved, so there is no second reading here to disagree
    /// with the mount's — which is why the two name-resolution failures this used to
    /// report (`unknown owner`, `ambiguous owner`, both as untyped
    /// [`ExtentError::Backend`] strings beside the mount's typed
    /// [`ExtentRegError::UnresolvableName`] / [`ExtentRegError::AmbiguousName`]) are gone
    /// rather than unified: a question asked once has one place to fail. WI-916.
    fn external_owner_mut(
        &mut self,
        op: &str,
        owner: Symbol,
    ) -> Result<&mut dyn ExtentSource, ExtentError> {
        // The error path touches no `self`, which is what lets the lookup happen ONCE:
        // it names the owner as the `Symbol` it already has.
        let Some(source) = self.extents.owner_mut(owner) else {
            return Err(ExtentError::UnmountedOwner {
                op: op.to_owned(),
                owner,
            });
        };
        Ok(source)
    }

    /// Register `source` as the exclusive read owner of every functor its
    /// `owned()` names. Resolves each name to a `Symbol` ONCE, here (loud unless it names
    /// exactly one), and enforces the read-side registration rules. All or nothing: if
    /// any owned functor fails a check, nothing is committed.
    ///
    /// Rules, per owned `(name, profile)`, in order:
    /// 1. `name` must resolve to exactly ONE symbol → else
    ///    [`ExtentRegError::UnresolvableName`] / [`ExtentRegError::AmbiguousName`] /
    ///    [`ExtentRegError::ForbiddenInternal`] (exists, but hidden from `<global>`).
    /// 2. the functor must be unowned → else [`ExtentRegError::AlreadyOwned`]
    ///    (single-owner), AND have no resident facts/rules → else
    ///    [`ExtentRegError::ResidentCollision`] (WI-797, the load-then-mount
    ///    complement of the loader's `FunctorOwnedByExtent` refusal).
    /// 3. a `Volatile` profile must declare ≤1 mode → else
    ///    [`ExtentRegError::VolatileMultiMode`] (well-formedness).
    /// 4. `Volatile` is refused in v1 → [`ExtentRegError::VolatileUnsupported`].
    /// 5. a non-enumerable profile is refused in v1 →
    ///    [`ExtentRegError::NonEnumerable`].
    pub fn register_extent_owner(
        &mut self,
        source: Box<dyn ExtentSource>,
    ) -> Result<SourceId, ExtentRegError> {
        // Resolve + validate ALL owned functors before committing any (atomic).
        let owned = source.owned();
        let mut resolved: Vec<(Symbol, ExtentProfile)> = Vec::with_capacity(owned.len());
        for (name, profile) in owned {
            let sym = self.registration_symbol(&name)?;

            if self.extents.mounts.contains_key(&sym) || resolved.iter().any(|(s, _)| *s == sym) {
                return Err(ExtentRegError::AlreadyOwned { functor: name });
            }
            // Single-owner, the other ordering (load-then-mount): a functor with
            // resident facts/rules can't also be mounted — the loader's
            // `FunctorOwnedByExtent` refusal is the mount-then-load complement.
            // `rules_by_functor` already drops retracted rules (WI-797).
            if !self.rules_by_functor(sym).is_empty() {
                return Err(ExtentRegError::ResidentCollision { functor: name });
            }
            // The other order of the role-exclusivity refusal in `register_mirror`: a
            // functor already declared as some mirror's coverage cannot also be owned.
            if self.extents.mirror_for(sym).is_some() {
                return Err(ExtentRegError::RoleConflict { functor: name });
            }
            if profile.stability == Stability::Volatile && profile.query_modes.len() > 1 {
                return Err(ExtentRegError::VolatileMultiMode {
                    functor: name,
                    modes: profile.query_modes.len(),
                });
            }
            if profile.stability == Stability::Volatile {
                return Err(ExtentRegError::VolatileUnsupported { functor: name });
            }
            if !profile.enumerable {
                return Err(ExtentRegError::NonEnumerable { functor: name });
            }
            resolved.push((sym, profile));
        }

        let id = SourceId(self.extents.sources.len() as u32);
        for (sym, profile) in resolved {
            self.extents.mounts.insert(sym, id);
            self.extents.profiles.insert(sym, profile);
        }
        self.extents.sources.push(source);
        Ok(id)
    }

    /// The registered extent owner of `functor`, or `None` when resident.
    pub fn extent_owner(&self, functor: Symbol) -> Option<&dyn ExtentSource> {
        self.extents.owner(functor)
    }

    /// The materialized read profile of an owned `functor`, or `None`.
    pub fn extent_profile(&self, functor: Symbol) -> Option<&ExtentProfile> {
        self.extents.profile(functor)
    }
}

// ── The values-first accessor (WI-773) ─────────────────────────

/// How [`KnowledgeBase::read_facts`] treats a bodied candidate for the read
/// functor — a *value* of the accessor's policy parameter (057 §"The accessor").
pub enum BodiedRulePolicy {
    /// Facts-only. ANY bodied candidate for the functor is a loud
    /// [`ExtentReadError::BodiedRule`] rendering the rule via
    /// [`crate::persistence::print::TermPrinter::print_rule`]. Result-over-panic,
    /// so a CLI / codegen caller renders it through its own error channel instead
    /// of the WI-770 assert-abort (exit 101, no span). The refusal is **blanket**:
    /// a bodied rule poisons the read regardless of the `selection`, even one
    /// whose head the selection would not have matched (the WI-770 / WI-772
    /// precedent — a divergent policy under one functor is the bug this centralises).
    Refuse,
    // The `Resolve` policy is NOT a variant here — it needs `&mut self`
    // (resolution allocates fresh vars / interns answers), so it ships as the
    // sibling method [`KnowledgeBase::read_facts_resolved`] (WI-774) rather than a
    // value of this `&self` parameter. `Resolve` IS SLD: it evaluates bodied rules
    // (guards honored) instead of refusing them, which is why it cannot share the
    // `&self` candidate-read `Refuse` rides.
}

#[derive(Clone, Debug)]
pub(crate) enum FactWriteShapeError {
    /// The functor has a bodied rule, which a written row would sit beside as a fact.
    BodiedRule { functor: String, rule: String },
    /// WI-20260821-6WVJB — the row's arity is not the one the functor's clauses have, so
    /// writing it would give one name a second arity, as the load refuses for a clause.
    OtherArity {
        functor: String,
        row: usize,
        established: usize,
    },
    /// Kernel-language §5.1 — the row is one of the loader's records (`SortProvidesInfo`,
    /// `OperationInfo`, …), which a program does not write, at load
    /// (`LoadError::ClauseOfLoaderRecord`) or while it runs. `written_with` is the clause that
    /// writes it (`load::loader_record_written_with`).
    LoaderRecord {
        functor: String,
        written_with: &'static str,
    },
}

impl std::fmt::Display for FactWriteShapeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            FactWriteShapeError::BodiedRule { functor, rule } => write!(
                f,
                "fact mutation refused: `{functor}` has bodied rule `{rule}`"
            ),
            FactWriteShapeError::OtherArity {
                functor,
                row,
                established,
            } => write!(
                f,
                "fact mutation refused: `{functor}` is written at {established} \
                 argument(s), and a row of {row} would give it a second arity — the clauses \
                 of one name all have one arity"
            ),
            FactWriteShapeError::LoaderRecord {
                functor,
                written_with,
            } => write!(
                f,
                "fact mutation refused: {}",
                crate::kb::load::clause_of_loader_record_message("fact", functor, written_with)
            ),
        }
    }
}

impl KnowledgeBase {
    pub(crate) fn check_fact_mutation_target(
        &self,
        target: &Value,
    ) -> Result<(), FactWriteShapeError> {
        let Some(functor) = target.head(self).functor_sym() else {
            return Ok(());
        };
        // A row is a fact, so every loader record is refused here — the run-time door to what
        // the load refuses a program's clause of (/code-review, 2026-12-25: a program's
        // `KB.assert(kb, ProvisionMemberInfo(operation: 42, provided: 7), …)` stored a row the
        // typer's reader panics on, and an `OperationInfo` row would be read as a signature).
        // A host's own write (`assert_fact`) does not pass this door, as the loader's does not.
        if let Some(written_with) = crate::kb::load::loader_record_written_with(self, functor, true)
        {
            return Err(FactWriteShapeError::LoaderRecord {
                functor: self.qualified_name_of(functor).to_string(),
                written_with,
            });
        }
        if self.has_bodied_rule(functor) {
            let rid = self
                .rules_by_functor_iter(functor)
                .find(|&rid| !self.is_fact(rid))
                .expect("has_bodied_rule implies a bodied rule");
            return Err(FactWriteShapeError::BodiedRule {
                functor: self.local_name_of(functor).to_string(),
                rule: crate::persistence::print::TermPrinter::new(self).print_rule(rid),
            });
        }
        // WI-20260821-6WVJB — a row written at run time is held to the arity the load
        // holds every clause to. A retracted or replaced row has it already.
        if let (Some(established), Some(row)) =
            (
                self.established_arity(functor),
                super::head_functor_and_arity(self, target).map(|(_, n)| n),
            )
        {
            if row != established {
                return Err(FactWriteShapeError::OtherArity {
                    functor: self.qualified_name_of(functor).to_string(),
                    row,
                    established,
                });
            }
        }
        Ok(())
    }
}

/// Error from [`KnowledgeBase::read_facts`]. Result-over-panic so a CLI / codegen
/// caller renders it through its own channel (`error: {msg}`, exit 1) rather than
/// aborting (the WI-770 assert path).
#[derive(Clone, Debug)]
pub enum ExtentReadError {
    /// A bodied candidate was read under [`BodiedRulePolicy::Refuse`]. `rule` is
    /// the rendered `head :- body` (`TermPrinter::print_rule`) so the caller names
    /// the offender; `functor` is its fully-qualified name.
    BodiedRule { functor: String, rule: String },
    /// A mounted source refused or failed the query (an unsupported mode, a
    /// backend/row error). Carries the underlying [`ExtentError`].
    Extent {
        functor: String,
        source: ExtentError,
    },
    /// No declared query mode applies to `selection` on a mounted source — an
    /// all-free selection against a non-enumerable (oracle) source. Unreachable
    /// for a v1 source (registration admits only enumerable owners, whose
    /// enumeration mode answers any selection); surfaced, not dropped, for when
    /// the oracle archetype lands.
    NoSupportedMode { functor: String },
    /// A [`BodiedRulePolicy`]-less [`KnowledgeBase::read_facts_resolved`] search
    /// TRUNCATED at the depth cap (WI-628/767). Its row set is then UNDECIDED
    /// (under-reported), never complete, so it is a loud refusal rather than a
    /// silently short list — the WI-767 "a missing answer is undecided, not
    /// refuted" discipline carried onto the Resolve read.
    SearchTruncated { functor: String },
    /// A [`KnowledgeBase::read_facts_resolved`] search reported a FAULT
    /// ([`crate::kb::resolve::ResolveError`]) — a goal it could not EVALUATE, such as an
    /// ill-typed comparison. `detail` is the resolver's own message.
    ///
    /// SIBLING OF [`Self::SearchTruncated`], and kept apart from it for the reason that
    /// variant's doc gives about silence: both make the row set UNDECIDED rather than
    /// complete, so both must refuse loudly — but they have different causes and
    /// different repairs, and reporting a fault as a depth truncation names a budget the
    /// search never approached. Before the resolver had a fault channel, this case wrote
    /// to stderr from `trace_no_order` and this read returned a silently SHORT row list.
    SearchFaulted { functor: String, detail: String },
    /// 077 S3.5c — a [`KnowledgeBase::read_facts_resolved`] goal its typing refused
    /// ([`crate::kb::QueryRefused`]): the read's goal is built at run time, so it is typed where
    /// it runs, as a written query is, and a type it leaves open is refused before the search.
    /// `detail` is the refusal. Nothing was read, so the row set is no answer at all.
    QueryRefused { functor: String, detail: String },
    /// A [`KnowledgeBase::read_facts_resolved`] read of a functor with no declared
    /// field schema ([`KnowledgeBase::entity_field_names`] returned `None`), or a
    /// `selection` naming a field the functor lacks — the Resolve read needs the
    /// full field set to build a matching full-arity goal, so it cannot proceed.
    NoFieldSchema { functor: String },
}

impl std::fmt::Display for ExtentReadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ExtentReadError::BodiedRule { functor, rule } => write!(
                f,
                "read_facts(`{functor}`): a bodied rule was read where only facts are \
                 allowed: {rule}"
            ),
            ExtentReadError::Extent { functor, source } => {
                write!(f, "read_facts(`{functor}`): {source}")
            }
            ExtentReadError::NoSupportedMode { functor } => write!(
                f,
                "read_facts(`{functor}`): no declared query mode applies to this selection"
            ),
            ExtentReadError::SearchTruncated { functor } => write!(
                f,
                "read_facts_resolved(`{functor}`): resolution truncated at the depth cap; \
                 the row set is undecided, not complete — raise the depth budget"
            ),
            ExtentReadError::SearchFaulted { functor, detail } => write!(
                f,
                "read_facts_resolved(`{functor}`): the resolver could not evaluate part \
                 of the query — {detail}. The row set is undecided, not complete"
            ),
            ExtentReadError::QueryRefused { functor, detail } => write!(
                f,
                "read_facts_resolved(`{functor}`): the read's goal is refused — {detail}"
            ),
            ExtentReadError::NoFieldSchema { functor } => write!(
                f,
                "read_facts_resolved(`{functor}`): no declared field schema (or a selection \
                 names an undeclared field); cannot build a full-arity resolution goal"
            ),
        }
    }
}

impl std::error::Error for ExtentReadError {}

impl KnowledgeBase {
    /// Enumerate a functor's stored rows with their source-neutral mutation
    /// references. This is deliberately distinct from [`Self::read_facts`]:
    /// values-only readers do not pay for or accidentally retain capabilities,
    /// while a caller that intends to update/retract receives the sole valid
    /// locator with the row it selected.
    pub fn read_stored_facts(
        &self,
        functor: Symbol,
        policy: BodiedRulePolicy,
    ) -> Result<Vec<StoredRow>, ExtentReadError> {
        if self.extents.profile(functor).is_some() {
            let profile = self
                .extents
                .profile(functor)
                .expect("profile checked above");
            let mode =
                profile
                    .select_mode(&[])
                    .ok_or_else(|| ExtentReadError::NoSupportedMode {
                        functor: self.local_name_of(functor).to_string(),
                    })?;
            let pattern = QueryPattern {
                mode,
                bound: Vec::new(),
            };
            return self
                .drain_extent_query(functor, &pattern)
                .map_err(|source| ExtentReadError::Extent {
                    functor: self.local_name_of(functor).to_string(),
                    source,
                })
                .map(|rows| {
                    rows.into_iter()
                        .filter(|row| row_has_functor(self, &row.row, functor))
                        .collect()
                });
        }

        match policy {
            BodiedRulePolicy::Refuse if self.has_bodied_rule(functor) => {
                let rid = self
                    .rules_by_functor_iter(functor)
                    .find(|&rid| !self.is_fact(rid))
                    .expect("has_bodied_rule ⇒ a bodied rule is in the bucket");
                return Err(self.bodied_rule_refusal(functor, rid));
            }
            BodiedRulePolicy::Refuse => {}
        }

        // The mirror this functor is DECLARED to live in (WI-830). `None` = resident
        // only, so the row's reference carries no durability leg.
        let mirror = self.extents.mirror_for(functor).map(str::to_owned);

        let mut rows = Vec::new();
        for rid in self.rules_by_functor_iter(functor) {
            // A bodied rule the gate did not count is refused as the gate refuses one
            // (`Refuse` is blanket): a drift in `bodied_rule_counts`, whichever writer
            // left it, never shortens a read in silence (WI-20261221-0H36M; it was a debug
            // assertion and, in release, a skipped row).
            if !self.is_fact(rid) {
                return Err(self.bodied_rule_refusal(functor, rid));
            }
            let reference = match &mirror {
                Some(key) => FactRef::resident_mirrored(rid, key.clone()),
                None => FactRef::resident(rid),
            };
            rows.push(StoredRow {
                row: self.rule_head_value(rid).clone(),
                reference,
            });
        }
        Ok(rows)
    }

    /// [`ExtentReadError::BodiedRule`] for the rule `rid` under `functor`: what a facts
    /// read under [`BodiedRulePolicy::Refuse`] answers wherever it meets one.
    fn bodied_rule_refusal(&self, functor: Symbol, rid: RuleId) -> ExtentReadError {
        ExtentReadError::BodiedRule {
            functor: self.local_name_of(functor).to_string(),
            rule: crate::persistence::print::TermPrinter::new(self).print_rule(rid),
        }
    }

    /// The values-first read primitive every fact-reader migrates onto (057
    /// §"The accessor"): the rows of `functor` under the ground `selection`, over
    /// resident AND mounted extents uniformly. Returns row **`Value`s, never a
    /// `RuleId`** — the public read shape stays `RuleId`-free so the write seam's
    /// R4 ratchet (WI-780) can privatise the raw head-as-answer walk, and so a
    /// store-mounted functor (which has no resident `RuleId` to hand out) reads
    /// through the same door with zero caller change.
    ///
    /// `selection` is named-field ground equality (`field = value`) — the shape a
    /// caller already grounds (cpp-gen's `anthill_type`, a WorkItem's `id`);
    /// EMPTY selection = enumeration. It is the query contract's `bound` (057
    /// §"The query contract" rule 2), matched as a **superset**: a returned row
    /// must carry every selected field with the selected value, and MAY carry more
    /// (width is fine — a partial spec selects). `policy` decides bodied
    /// candidates ([`BodiedRulePolicy`]).
    ///
    /// The branch — resident discrim scan vs mount `query` — is internal; the
    /// caller never sees which source answered.
    pub fn read_facts(
        &self,
        functor: Symbol,
        selection: &[(Symbol, Value)],
        policy: BodiedRulePolicy,
    ) -> Result<Vec<Value>, ExtentReadError> {
        // Mounted extent (registration wrote a profile) → delegate to the owner's
        // `query`, re-filtering its (possibly over-returned) rows. A mounted
        // functor has NO resident rules (the single-owner loader/registration
        // refusals, WI-797), so the bodied-rule `policy` cannot apply here — the
        // read is vacuously facts-only.
        if self.extents.profile(functor).is_some() {
            return self.read_mounted_facts(functor, selection);
        }

        // Resident. Blanket bodied-rule refusal FIRST — O(1) and selection-
        // INDEPENDENT (WI-812). A bodied rule under the functor poisons the read
        // regardless of the `selection`, even one whose head the selection would
        // not have matched (the WI-770 / WI-772 precedent — a divergent policy
        // under one functor is the bug this centralises). The `has_bodied_rule`
        // gate proves the absence of any bodied rule with one map read; only the
        // refusal (error) path scans, to NAME the offender, and that is cold. This
        // separates "is this functor a pure table?" (the gate) from "which rows
        // match?" (the query below) — the two were entangled in the old
        // single-pass bucket scan.
        match policy {
            BodiedRulePolicy::Refuse => {
                if self.has_bodied_rule(functor) {
                    let rid = self
                        .rules_by_functor_iter(functor)
                        .find(|&rid| !self.is_fact(rid))
                        .expect("has_bodied_rule ⇒ a bodied rule is in the bucket");
                    return Err(self.bodied_rule_refusal(functor, rid));
                }
            }
        }

        // The gate held: every rule under `functor` is a FACT. Collect the heads
        // matching `selection`.
        //
        // A non-empty selection on a functor with a declared field schema pushes
        // the selection DOWN through the discrimination tree: a full-arity
        // `functor(field: …)` pattern grounds the selected fields and wildcards the
        // rest, so the read is O(matching) and naturally functor-scoped rather than
        // an O(bucket) scan. Empty selection (enumeration is inherently every row)
        // and a SCHEMALESS functor (no full-arity pattern is buildable — the reason
        // the old accessor scanned) enumerate the bucket instead. `bound_matches`
        // is the authoritative selection filter either way (the 057 superset
        // contract, mirroring the mounted arm): it re-confirms the exact discrim
        // rows and narrows the enumerated rows.
        let bound = named_selection_as_bound(selection);
        if !selection.is_empty() {
            if let Some(pattern) = self.selection_query_pattern(functor, selection) {
                let rows: Vec<Value> = self
                    .query_fact_heads(&pattern)
                    .into_iter()
                    .filter(|head| bound_matches(self, head, &bound))
                    .collect();
                // The discrim pushdown keys on ARITY, so it matches only full-arity
                // facts; the bucket scan (`bound_matches`) is arity-agnostic. They
                // can diverge ONLY when a stored fact is not full-arity — a WI-716
                // loader-padding violation / malformed fact. Surface that loudly in
                // debug rather than silently dropping the row (the "loud over silent"
                // rule); the whole check (and its scan) is `cfg`'d out of release, so
                // the fast indexed path stands alone there.
                #[cfg(debug_assertions)]
                {
                    let scanned = self.scan_matching_fact_count(functor, &bound);
                    assert_eq!(
                        rows.len(),
                        scanned,
                        "read_facts: discrim pushdown for `{}` returned {} rows but the scan \
                         matched {} — a non-full-arity fact bypassed the full-arity pattern",
                        self.local_name_of(functor),
                        rows.len(),
                        scanned,
                    );
                }
                return Ok(rows);
            }
        }
        // Enumeration (empty selection) or a schemaless functor: scan the bucket.
        // Keep the per-row `is_fact` filter: the gate held so every entry SHOULD be a
        // fact, but filtering makes the facts-only guarantee LOCAL — a
        // `bodied_rule_counts` bug can never leak a bodied head as a "fact", matching
        // `query_fact_heads`' own filter — and a bodied one it meets is refused as the gate
        // refuses one, as in `read_stored_facts` (WI-20261221-0H36M).
        let mut rows = Vec::new();
        for rid in self.rules_by_functor_iter(functor) {
            if !self.is_fact(rid) {
                return Err(self.bodied_rule_refusal(functor, rid));
            }
            let head = self.rule_head_value(rid);
            if bound_matches(self, head, &bound) {
                rows.push(head.clone());
            }
        }
        Ok(rows)
    }

    /// Count the resident FACT heads under `functor` matching `bound` by an
    /// arity-agnostic bucket scan — the authoritative selection semantics the
    /// mounted arm and the old resident scan use. Only [`Self::read_facts`]'s debug
    /// cross-check calls it, to catch a discrim pushdown that under-returns a
    /// non-full-arity fact; it is `#[cfg(debug_assertions)]` so the scan is never
    /// compiled into release.
    #[cfg(debug_assertions)]
    fn scan_matching_fact_count(&self, functor: Symbol, bound: &[(ArgKey, Value)]) -> usize {
        self.rules_by_functor_iter(functor)
            .filter(|&rid| {
                self.is_fact(rid) && bound_matches(self, self.rule_head_value(rid), bound)
            })
            .count()
    }

    /// Build the discrim query pattern for [`Self::read_facts`]'s SELECTIVE
    /// resident arm (WI-812): a full-arity `functor(field: …)` [`Value::Entity`]
    /// carrying EVERY declared field of `functor` ([`Self::entity_field_names`]) —
    /// each grounded to its `selection` value, or a wildcard var. `None` when the
    /// functor has NO declared field schema, or `selection` names a field it lacks;
    /// neither is expressible as a full-arity pattern, so the caller enumerates the
    /// bucket instead (a schemaless functor still reads exactly, just not indexed).
    ///
    /// The FULL field set is load-bearing — the same reason [`Self::enumeration_goal`]
    /// (the Resolve read's goal builder, which shares [`full_arity_entity_pattern`])
    /// carries it: the discrim tree keys on arity and stored fact heads are
    /// full-arity (the loader pads omitted fields, WI-716), so a partial pattern
    /// would key a wrong arity and match nothing. A fact that is NOT full-arity
    /// therefore fails to match — [`Self::read_facts`] guards that divergence with a
    /// debug cross-check against the scan.
    ///
    /// Unselected fields carry a DISTINCT wildcard var (`u32::MAX - i`, which never
    /// collides with a real allocated var). Distinct — not one reused var — so the
    /// pattern is a valid query for ANY consumer: [`Self::query_fact_heads`] discards
    /// the substitution, so reuse would also be sound there, but distinct vars keep
    /// it correct even if a future caller routes it through [`Self::query_view`]
    /// (which folds a repeated binding into an `is_contradiction`). All ids are
    /// synthetic, so the read stays `&self` (no `&mut self` fresh-var mint).
    fn selection_query_pattern(
        &self,
        functor: Symbol,
        selection: &[(Symbol, Value)],
    ) -> Option<Value> {
        let fields = self.entity_field_names(functor)?;
        // A selection key the functor does not declare cannot be pushed down as a
        // full-arity field slot — enumerate instead (the bucket + `bound_matches`
        // reads it exactly, returning empty if no fact carries the key).
        if selection.iter().any(|(k, _)| !fields.contains(k)) {
            return None;
        }
        Some(full_arity_entity_pattern(
            functor,
            fields,
            selection,
            |i, _| Value::Var(Var::Global(VarId::new(u32::MAX - i as u32, functor))),
        ))
    }

    /// The `Resolve` counterpart of [`Self::read_facts`] (057 §"The accessor"; the
    /// WI-774 policy the [`BodiedRulePolicy`] note names): the rows of `functor`
    /// under the ground `selection`, computed by RESOLUTION rather than a candidate
    /// scan. Where `Refuse` finds candidates and REJECTS any bodied rule, `Resolve`
    /// IS SLD — it evaluates them, so a bodied rule's GUARD is honored (its
    /// head-instance is a row iff its body succeeds) and a mounted extent answers
    /// through the same door the resolver already mounts (WI-797). It DELEGATES to
    /// the resolver; there is no third read path (the 057 design synthesis:
    /// "read_facts(Resolve) delegates to the resolver, not a third mount path").
    ///
    /// This is the ENUMERATION (walkable, multi-valued) shape: every non-floundered
    /// solution is a row, in the resolver's most-specific-first discrim order. A
    /// SINGLE-VALUED read — pick THE most-specific row, loud on an
    /// incomparable-specificity tie (the decided WI-774 policy for a single-valued
    /// table functor) — layers on top and is deliberately NOT built here: no table
    /// functor reads single-valued yet, and the one single-valued realization
    /// resolve (`anthill.realization.realizes_effect`) is a proper predicate with
    /// mutually-exclusive NAF arms and its own loud tie-check, so the mechanism
    /// would have no consumer.
    ///
    /// WI-767 depth-cap discipline: a search that TRUNCATED at the depth cap has an
    /// UNDECIDED (under-reported) row set, so it is a loud
    /// [`ExtentReadError::SearchTruncated`] — never a silently short list. A
    /// FLOUNDERED solution (undischarged residual goals) proves nothing and is
    /// dropped (as `realizes_effect`'s own reader does). NOTE the loud channel here
    /// covers depth truncation only: a MOUNTED-backend query failure is handled by
    /// the resolver's mount path, which in v1 logs and yields empty (WI-797) rather
    /// than surfacing an error — so a mounted read can under-report without a loud
    /// signal until fallible backends land (WI-780). Immaterial to today's
    /// consumers, all of which read RESIDENT functors.
    ///
    /// WI-FFPGD: the row list is now DISTINCT rows rather than one row per
    /// derivation, and the change is lossless here rather than a policy choice. The
    /// resolver's answer dedup keys each solution by the goal fingerprinted through
    /// σ, and this function RETURNS that same goal reified through that same σ — so
    /// two solutions it collapses are two solutions whose returned rows were byte
    /// identical. [`Self::enumeration_goal`] carrying the FULL field set is what
    /// makes that true; a partial-arity goal would key on less than it returns.
    ///
    /// Needs `&mut self` (resolution allocates fresh vars / interns answers), so it
    /// is a sibling method, not a `&self` [`BodiedRulePolicy`] variant.
    pub fn read_facts_resolved(
        &mut self,
        functor: Symbol,
        selection: &[(Symbol, Value)],
    ) -> Result<Vec<Value>, ExtentReadError> {
        let goal = self.enumeration_goal(functor, selection)?;
        let config = crate::kb::resolve::ResolveConfig::default();
        // With the stats: `ResolveStats::errors` names a goal this search could not EVALUATE,
        // which would otherwise come back as a short row list with no reason attached. This
        // read already refuses loudly on truncation for exactly that discipline (a missing
        // answer is undecided, not refuted); a fault is the same obligation with a different
        // cause, and so is a goal its typing refuses (077 S3.5c).
        //
        // WITHOUT THE `fill` GOALS that a query of a program gets (proposal 060, "The rule", item
        // 2): a row is what the fact holds, and a field that it leaves out is a variable in it, which
        // the reader judges. With them a fact that leaves a `String` field out had a conditional
        // answer alone, which the filter below drops, and one that leaves a `Bool` field out was two
        // rows.
        let query = self.type_query_values(vec![goal.clone()]).map_err(|refused| ExtentReadError::QueryRefused {
            functor: self.local_name_of(functor).to_string(),
            detail: refused.to_string(),
        })?;
        let (solutions, stats) = self.resolve_typed_with_stats(&query.as_asked(), &config);
        if let Some(err) = stats.errors.first() {
            return Err(ExtentReadError::SearchFaulted {
                functor: self.local_name_of(functor).to_string(),
                detail: err.message.clone(),
            });
        }
        if stats.truncated {
            return Err(ExtentReadError::SearchTruncated {
                functor: self.local_name_of(functor).to_string(),
            });
        }
        let rows: Vec<Value> = solutions
            .into_iter()
            .filter(|s| s.residual.is_empty())
            .map(|s| self.reify_value(&goal, &s.subst))
            .collect();
        // THE SEAM'S CONTRACT: a resolved row's field is a TERM where it has a term
        // form — a determined field the hash-consed term it matched, an
        // under-determined one a `Term::Var`. The readers behind this function
        // (cpp-gen's realization-row readers, `anthill run`'s entry discovery, the
        // work-item store) are `TermId`-based by design, and the row is read a
        // bounded number of times per invocation, so lowering here IS the KB
        // boundary where interning is the point. Since WI-20260905-N20EZ the
        // resolver freshens a stored head var per match OFF the store (`Value::Var`)
        // and links a compound head subterm as a `Value::Entity` spine, so a field
        // arrives on those carriers and is lowered back; a field with no term form
        // (an opaque handle from a mounted row) stays as it is, for the reader's
        // own loud arm. A scalar stays a scalar: external rows always carried them.
        Ok(rows
            .into_iter()
            .map(|row| match row {
                Value::Entity {
                    functor,
                    pos,
                    named,
                } => {
                    let lower = |kb: &mut Self, c: &Value| match c {
                        Value::Var(_) | Value::Entity { .. } | Value::Tuple { .. } => {
                            crate::kb::node_occurrence::value_to_term(kb, c)
                                .map(Value::term)
                                .unwrap_or_else(|_| c.clone())
                        }
                        other => other.clone(),
                    };
                    let pos: Vec<Value> = pos.iter().map(|c| lower(self, c)).collect();
                    let named: Vec<(Symbol, Value)> =
                        named.iter().map(|(s, c)| (*s, lower(self, c))).collect();
                    Value::Entity {
                        functor,
                        pos: std::rc::Rc::from(pos),
                        named: std::rc::Rc::from(named),
                    }
                }
                other => other,
            })
            .collect())
    }

    /// Build the enumeration goal for [`Self::read_facts_resolved`]: a
    /// `functor(field: …)` pattern carrying EVERY declared field of `functor`
    /// ([`Self::entity_field_names`]) — each grounded to its `selection` value, or
    /// a fresh var. A `Value::Entity` (the resolver's non-interned query idiom — a
    /// transient query pattern is never hash-consed, per the CLAUDE.md
    /// representation note). The FULL field set is load-bearing: unification needs
    /// a full-arity pattern to match a stored fact head (the loader pads omitted
    /// fields on stored heads, not on a runtime goal), so a partial goal would
    /// silently match nothing.
    fn enumeration_goal(
        &mut self,
        functor: Symbol,
        selection: &[(Symbol, Value)],
    ) -> Result<Value, ExtentReadError> {
        let fields: Vec<Symbol> = self
            .entity_field_names(functor)
            .ok_or_else(|| ExtentReadError::NoFieldSchema {
                functor: self.local_name_of(functor).to_string(),
            })?
            .to_vec();
        // Every selection key must be a declared field — else the caller selected
        // on a field the functor lacks; loud, not a silent empty read.
        for (key, _) in selection {
            if !fields.contains(key) {
                return Err(ExtentReadError::NoFieldSchema {
                    functor: self.local_name_of(functor).to_string(),
                });
            }
        }
        // Shared full-arity builder (see `selection_query_pattern`); here the
        // unselected fields are FRESH vars (a resolution goal reifies its answer via
        // the substitution, so each free column must be its own var — unlike the
        // `&self` discrim pattern, whose substitution is discarded).
        Ok(full_arity_entity_pattern(
            functor,
            &fields,
            selection,
            |_, f| Value::Var(Var::Global(self.fresh_var(f))),
        ))
    }

    /// The mounted arm of [`Self::read_facts`]: push `selection` down as the query
    /// `bound`, select the mode, ride the shared [`Self::drain_extent_query`], and
    /// re-filter each returned row against `selection` (the source may over-return
    /// past the pushed-down equalities — sound; only under-return is a bug, 057
    /// §"The query contract" rule 3). Caller has already confirmed `functor` is
    /// mounted.
    fn read_mounted_facts(
        &self,
        functor: Symbol,
        selection: &[(Symbol, Value)],
    ) -> Result<Vec<Value>, ExtentReadError> {
        let profile = self
            .extents
            .profile(functor)
            .expect("read_mounted_facts on an unmounted functor");
        let bound = named_selection_as_bound(selection);
        let ground: Vec<ArgKey> = bound.iter().map(|(k, _)| *k).collect();
        let mode =
            profile
                .select_mode(&ground)
                .ok_or_else(|| ExtentReadError::NoSupportedMode {
                    functor: self.local_name_of(functor).to_string(),
                })?;
        // `bound` moves into the pattern; the drain borrows `&pattern` and hands
        // back owned rows (the cursor does not borrow it), so the re-filter below
        // reads `&pattern.bound` — no second clone of the selection values
        // (`named_selection_as_bound` already cloned once).
        let pattern = QueryPattern { mode, bound };
        let rows = self
            .drain_extent_query(functor, &pattern)
            .map_err(|source| ExtentReadError::Extent {
                functor: self.local_name_of(functor).to_string(),
                source,
            })?;
        // The source may over-return, and read_facts hands rows straight to the
        // consumer with no further matching — so narrow here. Keep a row only if it
        // is OF `functor` AND satisfies the selection. The functor check mirrors the
        // resolver's re-unification, which drops a row whose head functor differs
        // from the goal's (`match_view_value_pattern`, resolve.rs) — a mounted
        // source that over-returns (057 §"query contract" rule 3) must over-return
        // rows of ITS functor, never a foreign one, and the accessor promises "rows
        // of `functor`". `bound_matches` alone is functor-blind, so both guards are
        // load-bearing.
        Ok(rows
            .into_iter()
            .filter(|row| {
                row_has_functor(self, &row.row, functor)
                    && bound_matches(self, &row.row, &pattern.bound)
            })
            .map(|row| row.row)
            .collect())
    }

    /// The single place that speaks [`ExtentSource::query`] (WI-811): open the
    /// mounted owner's cursor for `pattern` and drain it into a `Vec` of its ground
    /// rows. Both mount readers ride this — the values-first fact accessor
    /// ([`Self::read_mounted_facts`], which then re-filters the over-returned
    /// superset) and the resolver's per-frame candidate gather
    /// (`SearchStream::gather_extent_rows`, which defers re-filtering to its lazy
    /// per-row match against the full goal). NO re-filtering and NO error
    /// decoration here: it returns the source's (possibly over-returned) superset
    /// verbatim and the raw [`ExtentError`], so each caller narrows and names the
    /// failure in its own vocabulary (read_facts → [`ExtentReadError`]; the
    /// resolver → a lenient `[extent]` log + empty). Caller has already selected the
    /// mode into `pattern` and confirmed `functor` is mounted.
    ///
    /// A drain error drops every row — the whole read fails / the frame offers no
    /// candidates — rather than returning a partial set, because a partial extent
    /// read silently treated as complete would be unsound. In-memory sources never
    /// error per row; this is the contract for the fallible backends the write seam
    /// (WI-780) adds.
    ///
    /// When the `read_facts` Resolve policy lands (WI-774) it delegates to the
    /// resolver — which already rides this drain — rather than adding a THIRD mount
    /// path; `Resolve` IS SLD.
    pub(crate) fn drain_extent_query(
        &self,
        functor: Symbol,
        pattern: &QueryPattern,
    ) -> Result<Vec<StoredRow>, ExtentError> {
        // A materialized profile implies a mounted owner (registration writes both
        // atomically), so this lookup cannot be `None`.
        let owner = self
            .extents
            .owner(functor)
            .expect("mounted profile implies a mounted owner");
        let mut cursor = owner.query(self, pattern)?;
        let mut out = Vec::new();
        while let Some(next) = cursor.next(self) {
            // The read is the third place a row leaves a source, so it stamps the same
            // owner the two write seams do: `functor`, the mount this drain went to.
            out.push(next?.attach(functor));
        }
        Ok(out)
    }
}

/// Build a full-arity `functor(field: …)` [`Value::Entity`] — every declared
/// `field` grounded to its `selection` value, or `filler(index, field)`. The
/// shared shape behind both values-first read builders (WI-812):
/// [`KnowledgeBase::selection_query_pattern`] (the `&self` discrim pattern; filler
/// = a distinct synthetic wildcard) and [`KnowledgeBase::enumeration_goal`] (the
/// `&mut self` Resolve goal; filler = a fresh var). The FULL field set is
/// load-bearing — see either caller: the discrim tree / resolver unify a
/// full-arity pattern against a stored fact head, which the loader pads to full
/// arity (WI-716). `pos` is empty (a record functor). The caller guarantees every
/// `selection` key is one of `fields`, so each ungrounded slot is a free column.
fn full_arity_entity_pattern(
    functor: Symbol,
    fields: &[Symbol],
    selection: &[(Symbol, Value)],
    mut filler: impl FnMut(usize, Symbol) -> Value,
) -> Value {
    let named: Vec<(Symbol, Value)> = fields
        .iter()
        .enumerate()
        .map(|(i, &f)| {
            let v = selection
                .iter()
                .find(|(s, _)| *s == f)
                .map(|(_, v)| v.clone())
                .unwrap_or_else(|| filler(i, f));
            (f, v)
        })
        .collect();
    Value::Entity {
        functor,
        pos: std::rc::Rc::from(Vec::<Value>::new()),
        named: std::rc::Rc::from(named),
    }
}

/// Digest a named-field `selection` into the query contract's `bound`: the
/// accessor's public selection is `field = value` equalities (the shape callers
/// ground), keyed as [`ArgKey::Named`] — the only vocabulary a fact head's named
/// args and a source's `query_modes` share.
fn named_selection_as_bound(selection: &[(Symbol, Value)]) -> Vec<(ArgKey, Value)> {
    selection
        .iter()
        .map(|(s, v)| (ArgKey::Named(*s), v.clone()))
        .collect()
}

/// Whether `row`'s head functor is `functor`. A mounted source owns `functor`'s
/// reads and answers with its rows; this drops a row a broken / over-broad source
/// emitted under a foreign functor — the same guard the resolver applies through
/// its full-goal `match_view_value_pattern` re-unification. A non-functor row (a
/// bare scalar) is likewise not a row of `functor`.
fn row_has_functor(kb: &KnowledgeBase, row: &Value, functor: Symbol) -> bool {
    // `functor_sym` (WI-436) reads the head symbol off both a `Functor{Some(s)}`
    // and a bare `Ref(s)` spelling, so a nullary-constructor row is matched too.
    row.head(kb).functor_sym() == Some(functor)
}

// ── The shipped reference owner ────────────────────────────────

/// The reference `ExtentSource`: an enumerable + complete + stable in-memory
/// table, **seeded at construction**, read-only in this slice (it implements
/// `owned` + `query`; mutation arrives with the write seam). It exists so the
/// mounted path is real and tested — the conformance suite mounts it and drives
/// the query contract against it — and is also the owner-swap fixture and a
/// batteries-included mountable extent for embedders. NOT a test-only mock.
///
/// Declares two modes: enumeration (`required_ground: []`) and a by-key lookup
/// (`required_ground: [id_key]`). Each row's key is extracted from its content
/// at construction (content-to-key mapping), validated total (a seeded row that
/// lacks the key is a loud error), so keyed retrieval is exercised end to end.
#[derive(Debug)]
pub struct InMemoryExtentSource {
    functor_name: String,
    profile: ExtentProfile,
    /// Stable row ids deliberately do not track vector slots: retracting one
    /// row must not retarget a `FactRef` returned for any other row.
    rows: Vec<(usize, Value)>,
    next_row_id: usize,
}

impl InMemoryExtentSource {
    /// Mode index of the by-key lookup mode (mode 0 is enumeration).
    pub const BY_ID_MODE: usize = 1;
    /// Mode index of the enumeration mode.
    pub const ENUMERATE_MODE: usize = 0;

    /// Seed an in-memory table for `functor_name`, keyed by `id_key`. Every row
    /// must carry `id_key` (content-to-key mapping is total) — a row that does
    /// not is a loud [`ExtentError::Backend`], never silently dropped.
    pub fn new(
        kb: &KnowledgeBase,
        functor_name: impl Into<String>,
        id_key: ArgKey,
        rows: Vec<Value>,
    ) -> Result<Self, ExtentError> {
        for (i, row) in rows.iter().enumerate() {
            if arg_at(kb, row, id_key).is_none() {
                return Err(ExtentError::Backend(format!(
                    "InMemoryExtentSource: seeded row {i} lacks its key {id_key:?}"
                )));
            }
        }
        let profile = ExtentProfile {
            query_modes: vec![
                QueryMode {
                    required_ground: vec![],
                }, // ENUMERATE_MODE
                QueryMode {
                    required_ground: vec![id_key],
                }, // BY_ID_MODE
            ],
            enumerable: true,
            complete: true,
            stability: Stability::Stable,
        };
        let next_row_id = rows.len();
        let rows = rows.into_iter().enumerate().collect();
        Ok(Self {
            functor_name: functor_name.into(),
            profile,
            rows,
            next_row_id,
        })
    }
}

impl ExtentSource for InMemoryExtentSource {
    fn owned(&self) -> Vec<(String, ExtentProfile)> {
        vec![(self.functor_name.clone(), self.profile.clone())]
    }

    fn query(
        &self,
        kb: &KnowledgeBase,
        pattern: &QueryPattern,
    ) -> Result<Box<dyn ExtentCursor>, ExtentError> {
        // Trust the engine-chosen mode, but validate the index (loud, not a panic
        // index / silent empty). An out-of-range mode is an unsupported pattern.
        if pattern.mode >= self.profile.query_modes.len() {
            return Err(ExtentError::NoSupportedMode);
        }
        // Ground-equality pushdown: keep rows whose every `bound` slot matches.
        // This returns EXACTLY the matching rows (a complete table can afford the
        // strong end of the superset contract); a slower backend could ignore
        // `bound` and stream its whole extent, still sound.
        let matched: Vec<SourceRow> = self
            .rows
            .iter()
            .filter(|(_, row)| bound_matches(kb, row, &pattern.bound))
            .map(|(id, row)| SourceRow {
                row: row.clone(),
                key: RowKey::in_memory(*id),
            })
            .collect();
        Ok(Box::new(VecCursor {
            iter: matched.into_iter(),
        }))
    }

    fn persist(&mut self, row: &Value, _meta: Option<&Value>) -> Result<SourceRow, ExtentError> {
        let id = self.next_row_id;
        self.next_row_id = self
            .next_row_id
            .checked_add(1)
            .ok_or_else(|| ExtentError::Backend("InMemoryExtentSource row id exhausted".into()))?;
        self.rows.push((id, row.clone()));
        Ok(SourceRow {
            row: row.clone(),
            key: RowKey::in_memory(id),
        })
    }

    fn retract(&mut self, key: &RowKey) -> Result<bool, ExtentError> {
        let id = key.in_memory_id().ok_or_else(|| {
            ExtentError::Backend("InMemoryExtentSource received a foreign row key".into())
        })?;
        let Some(index) = self.rows.iter().position(|(row_id, _)| *row_id == id) else {
            return Ok(false);
        };
        self.rows.remove(index);
        Ok(true)
    }

    fn update(
        &mut self,
        key: &RowKey,
        new: &Value,
        _meta: Option<&Value>,
    ) -> Result<Option<SourceRow>, ExtentError> {
        let id = key.in_memory_id().ok_or_else(|| {
            ExtentError::Backend("InMemoryExtentSource received a foreign row key".into())
        })?;
        let Some((_, slot)) = self.rows.iter_mut().find(|(row_id, _)| *row_id == id) else {
            return Ok(None);
        };
        *slot = new.clone();
        Ok(Some(SourceRow {
            row: new.clone(),
            key: RowKey::in_memory(id),
        }))
    }
}

/// A cursor over a materialized `Vec<SourceRow>`. In-memory rows never error.
struct VecCursor {
    iter: std::vec::IntoIter<SourceRow>,
}

#[cfg(test)]
fn test_cursor_rows(rows: Vec<Value>) -> std::vec::IntoIter<SourceRow> {
    rows.into_iter()
        .enumerate()
        .map(|(index, row)| SourceRow {
            row,
            key: RowKey::in_memory(index),
        })
        .collect::<Vec<_>>()
        .into_iter()
}

impl ExtentCursor for VecCursor {
    fn next(&mut self, _kb: &KnowledgeBase) -> Option<Result<SourceRow, ExtentError>> {
        self.iter.next().map(Ok)
    }
}

/// Read a row's argument at `key` as a carrier-neutral view, or `None` when the
/// row has no such slot.
fn arg_at<'a>(
    kb: &'a KnowledgeBase,
    row: &'a Value,
    key: ArgKey,
) -> Option<crate::kb::term_view::ViewItem<'a>> {
    match key {
        ArgKey::Pos(i) => row.pos_arg(kb, i as usize),
        ArgKey::Named(s) => row.named_arg(kb, s),
    }
}

/// Whether `row` satisfies every ground equality in `bound`. A slot the row
/// lacks cannot equal its bound value, so the row is excluded (sound: it is a
/// genuine non-match of `slot = value`).
fn bound_matches(kb: &KnowledgeBase, row: &Value, bound: &[(ArgKey, Value)]) -> bool {
    bound.iter().all(|(key, want)| match arg_at(kb, row, *key) {
        Some(arg) => views_structurally_equal(kb, &arg, want),
        None => false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::SymbolKind;
    use crate::kb::term::{Literal, Term, Var};
    use smallvec::SmallVec;

    // ── Fixtures ───────────────────────────────────────────────

    const ID: Symbol = Symbol::from_raw(100);
    const NAME: Symbol = Symbol::from_raw(101);

    fn func() -> Symbol {
        Symbol::from_raw(200)
    }

    /// A `functor(id: <n>, name: <s>)` row. `named` ascending by symbol raw is
    /// the non-registered canonical order (`ID` < `NAME`).
    fn row(id: i64, name: &str) -> Value {
        Value::Entity {
            functor: func(),
            pos: [].into(),
            named: [(ID, Value::Int(id)), (NAME, Value::Str(name.to_string()))].into(),
        }
    }

    fn table() -> Vec<Value> {
        vec![row(1, "alpha"), row(2, "beta"), row(3, "gamma")]
    }

    /// A `functor(id, name)` row / table carrying a GIVEN functor — a realistic
    /// MOUNTED row whose head functor IS the mounted functor (as the resolver's
    /// re-unification requires, and `read_facts`'s functor re-filter now checks).
    /// The `row` / `table` fixtures above fix `func()`, fine for the direct-`query`
    /// conformance tests (they never re-filter on the functor); `read_facts`
    /// mounted tests need the functor to match the mount.
    fn row_f(functor: Symbol, id: i64, name: &str) -> Value {
        Value::Entity {
            functor,
            pos: [].into(),
            named: [(ID, Value::Int(id)), (NAME, Value::Str(name.to_string()))].into(),
        }
    }

    fn table_f(functor: Symbol) -> Vec<Value> {
        vec![
            row_f(functor, 1, "alpha"),
            row_f(functor, 2, "beta"),
            row_f(functor, 3, "gamma"),
        ]
    }

    fn source(kb: &KnowledgeBase) -> InMemoryExtentSource {
        InMemoryExtentSource::new(kb, "test.Item", ArgKey::Named(ID), table())
            .expect("well-formed seed")
    }

    /// Drive `source` the way the engine will (WI-797): select a mode from the
    /// ground slots (`None` → loud `NoSupportedMode`), then drain the cursor.
    fn engine_query(
        kb: &KnowledgeBase,
        src: &dyn ExtentSource,
        profile: &ExtentProfile,
        bound: Vec<(ArgKey, Value)>,
    ) -> Result<Vec<Value>, ExtentError> {
        let ground: Vec<ArgKey> = bound.iter().map(|(k, _)| *k).collect();
        let mode = profile
            .select_mode(&ground)
            .ok_or(ExtentError::NoSupportedMode)?;
        let pattern = QueryPattern { mode, bound };
        drain(kb, src.query(kb, &pattern)?)
    }

    fn drain(
        kb: &KnowledgeBase,
        mut cursor: Box<dyn ExtentCursor>,
    ) -> Result<Vec<Value>, ExtentError> {
        let mut out = Vec::new();
        while let Some(r) = cursor.next(kb) {
            out.push(r?.row);
        }
        Ok(out)
    }

    fn ids(kb: &KnowledgeBase, rows: &[Value]) -> Vec<i64> {
        let mut v: Vec<i64> = rows
            .iter()
            .map(
                |r| match arg_at(kb, r, ArgKey::Named(ID)).map(|a| a.to_value()) {
                    Some(Value::Int(n)) => n,
                    other => panic!("row without Int id: {other:?}"),
                },
            )
            .collect();
        v.sort();
        v
    }

    // ── Query contract: declared mode answers / undeclared refused ──

    #[test]
    fn declared_by_id_mode_answers() {
        let kb = KnowledgeBase::new();
        let src = source(&kb);
        let got = engine_query(
            &kb,
            &src,
            &src.profile,
            vec![(ArgKey::Named(ID), Value::Int(2))],
        )
        .expect("by_id is a declared mode");
        assert_eq!(ids(&kb, &got), vec![2]);
    }

    #[test]
    fn enumeration_mode_answers_whole_table() {
        let kb = KnowledgeBase::new();
        let src = source(&kb);
        // Via engine mode-selection (all-free goal → enumeration).
        let got = engine_query(&kb, &src, &src.profile, vec![]).expect("enumerable");
        assert_eq!(ids(&kb, &got), vec![1, 2, 3]);
        // And via a direct query on the declared enumeration mode index, pinning
        // the reference source's mode layout.
        let pattern = QueryPattern {
            mode: InMemoryExtentSource::ENUMERATE_MODE,
            bound: vec![],
        };
        let direct = drain(&kb, src.query(&kb, &pattern).unwrap()).unwrap();
        assert_eq!(ids(&kb, &direct), vec![1, 2, 3]);
    }

    #[test]
    fn undeclared_pattern_yields_no_supported_mode() {
        let kb = KnowledgeBase::new();
        let src = source(&kb);
        // Refusal is visible only on a source WITHOUT an enumeration mode (an
        // enumeration mode would answer any all-free goal). Use an oracle-shaped
        // profile: keyed-only, non-enumerable.
        let oracle = ExtentProfile {
            query_modes: vec![QueryMode {
                required_ground: vec![ArgKey::Named(ID)],
            }],
            enumerable: false,
            complete: true,
            stability: Stability::Stable,
        };
        // An all-free goal (enumeration) against a non-enumerable source: no mode
        // applies → the engine refuses it loud.
        assert_eq!(oracle.select_mode(&[]), None);
        let err = engine_query(&kb, &src, &oracle, vec![]).unwrap_err();
        assert!(matches!(err, ExtentError::NoSupportedMode));
    }

    #[test]
    fn out_of_range_mode_is_refused_by_query() {
        let kb = KnowledgeBase::new();
        let src = source(&kb);
        let bad = QueryPattern {
            mode: 99,
            bound: vec![],
        };
        assert!(matches!(
            src.query(&kb, &bad),
            Err(ExtentError::NoSupportedMode)
        ));
    }

    // ── Query contract: ground-equality pushdown ───────────────

    #[test]
    fn ground_equality_pushdown_filters_to_the_match() {
        let kb = KnowledgeBase::new();
        let src = source(&kb);
        // A by_id query pushes the `id = 3` equality down; InMemory returns
        // exactly the matching row (the strong end of the superset contract).
        let got = engine_query(
            &kb,
            &src,
            &src.profile,
            vec![(ArgKey::Named(ID), Value::Int(3))],
        )
        .unwrap();
        assert_eq!(ids(&kb, &got), vec![3]);
    }

    // ── Query contract: soundness (under-return fails / over-return passes) ──

    /// The soundness predicate: `query` must return a SUPERSET of the rows
    /// satisfying `bound`. Returns `Err` naming a missing row (the under-return
    /// violation this catches); over-return is fine and returns `Ok`.
    fn assert_query_superset(
        kb: &KnowledgeBase,
        src: &dyn ExtentSource,
        pattern: &QueryPattern,
        expected_matches: &[Value],
    ) -> Result<Vec<Value>, String> {
        let got = drain(kb, src.query(kb, pattern).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
        for want in expected_matches {
            if !got.iter().any(|g| views_structurally_equal(kb, g, want)) {
                return Err(format!(
                    "under-return: missing row satisfying bound: {want:?}"
                ));
            }
        }
        Ok(got)
    }

    /// A backend that drops the rows satisfying `bound` — the under-return bug,
    /// precisely: it returns exactly the NON-matches, so every genuine match is
    /// missing regardless of row order.
    struct UnderReturnSource {
        rows: Vec<Value>,
    }
    impl ExtentSource for UnderReturnSource {
        fn owned(&self) -> Vec<(String, ExtentProfile)> {
            vec![]
        }
        fn query(
            &self,
            kb: &KnowledgeBase,
            pattern: &QueryPattern,
        ) -> Result<Box<dyn ExtentCursor>, ExtentError> {
            let kept: Vec<Value> = self
                .rows
                .iter()
                .filter(|row| !bound_matches(kb, row, &pattern.bound))
                .cloned()
                .collect();
            Ok(Box::new(VecCursor {
                iter: test_cursor_rows(kept),
            }))
        }
    }

    /// A backend that ignores `bound` and streams its whole extent — over-return.
    struct OverReturnSource {
        rows: Vec<Value>,
    }
    impl ExtentSource for OverReturnSource {
        fn owned(&self) -> Vec<(String, ExtentProfile)> {
            vec![]
        }
        fn query(
            &self,
            _kb: &KnowledgeBase,
            _pattern: &QueryPattern,
        ) -> Result<Box<dyn ExtentCursor>, ExtentError> {
            Ok(Box::new(VecCursor {
                iter: test_cursor_rows(self.rows.clone()),
            }))
        }
    }

    #[test]
    fn under_return_fails_conformance() {
        let kb = KnowledgeBase::new();
        // Bound `id = 1`; the only match is row(1), which UnderReturnSource drops.
        let pattern = QueryPattern {
            mode: 0,
            bound: vec![(ArgKey::Named(ID), Value::Int(1))],
        };
        let bad = UnderReturnSource { rows: table() };
        let verdict = assert_query_superset(&kb, &bad, &pattern, &[row(1, "alpha")]);
        assert!(
            verdict.is_err(),
            "under-return must FAIL soundness: {verdict:?}"
        );
    }

    #[test]
    fn over_return_passes_conformance_and_caller_refilters() {
        let kb = KnowledgeBase::new();
        let pattern = QueryPattern {
            mode: 0,
            bound: vec![(ArgKey::Named(ID), Value::Int(2))],
        };
        let over = OverReturnSource { rows: table() };
        // Superset holds → PASSES (over-return is sound).
        let got = assert_query_superset(&kb, &over, &pattern, &[row(2, "beta")])
            .expect("over-return satisfies the superset contract");
        // The caller re-filters against `bound` (as the engine's re-unification
        // does), leaving exactly the true match.
        let refiltered: Vec<Value> = got
            .into_iter()
            .filter(|r| bound_matches(&kb, r, &pattern.bound))
            .collect();
        assert_eq!(ids(&kb, &refiltered), vec![2]);
    }

    #[test]
    fn in_memory_source_passes_conformance() {
        let kb = KnowledgeBase::new();
        let src = source(&kb);
        let pattern = QueryPattern {
            mode: InMemoryExtentSource::BY_ID_MODE,
            bound: vec![(ArgKey::Named(ID), Value::Int(2))],
        };
        assert_query_superset(&kb, &src, &pattern, &[row(2, "beta")])
            .expect("the reference source is sound");
    }

    // ── Content-to-key mapping validated at seed ───────────────

    #[test]
    fn seeding_a_keyless_row_is_a_loud_error() {
        let kb = KnowledgeBase::new();
        // A row lacking the `id` key — content-to-key mapping is total, so seeding
        // must refuse it loudly rather than silently drop it.
        let keyless = Value::Entity {
            functor: func(),
            pos: [].into(),
            named: [(NAME, Value::Str("orphan".into()))].into(),
        };
        let err = InMemoryExtentSource::new(&kb, "test.Item", ArgKey::Named(ID), vec![keyless])
            .unwrap_err();
        assert!(matches!(err, ExtentError::Backend(_)));
    }

    // ── Registration: single-owner, volatile-single-mode, deferred gates ──

    /// A minimal source owning one functor with a caller-chosen profile — for
    /// exercising `register_extent_owner`'s checks without a real backend.
    struct ProfiledSource {
        name: String,
        profile: ExtentProfile,
    }
    impl ExtentSource for ProfiledSource {
        fn owned(&self) -> Vec<(String, ExtentProfile)> {
            vec![(self.name.clone(), self.profile.clone())]
        }
        fn query(
            &self,
            _kb: &KnowledgeBase,
            _pattern: &QueryPattern,
        ) -> Result<Box<dyn ExtentCursor>, ExtentError> {
            Ok(Box::new(VecCursor {
                iter: test_cursor_rows(Vec::new()),
            }))
        }
    }

    fn stable_profile(modes: Vec<QueryMode>, enumerable: bool) -> ExtentProfile {
        ExtentProfile {
            query_modes: modes,
            enumerable,
            complete: true,
            stability: Stability::Stable,
        }
    }

    /// Define `qname` so `resolve_name_in_global` finds it (registration resolves
    /// owned names to symbols). `qname` must be DOTTED — that is the shape a host
    /// registration name has (WI-908).
    ///
    /// THE ROOT NAMESPACE IS DEFINED TOO, and it is not ceremony. WI-1075 made a bare
    /// dotted path purely RELATIVE: its head binds where the name is asked and the whole
    /// tail is appended to what the head denotes, so `test.Widget` is reachable only if
    /// its HEAD SEGMENT `test` is a symbol at the top level. Every LOADED KB has one —
    /// `scan_definitions` defines each dot-separated prefix of a declaration as an
    /// implicit namespace (spec §"Dotted names desugar to nested namespaces") — so a
    /// fixture without it was building a KB the loader cannot produce, and passing on
    /// the strength of the implicit absolute reading WI-1075 retired. (A host that
    /// genuinely wants the root can spell it `..test.Widget`; these fixtures instead
    /// model the KB a load produces.)
    ///
    /// The HEAD, not the last prefix: the relative reading appends `b.Widget` whole to
    /// what `a` denotes, so `a.b.Widget` needs `a` in scope and nothing else.
    fn define(kb: &mut KnowledgeBase, qname: &str) -> Symbol {
        let short = qname.rsplit('.').next().unwrap();
        let root_scope = kb.global_scope();
        let (head, _) = qname
            .split_once('.')
            .expect("a registration name is dotted");
        kb.symbols
            .define(head, head, SymbolKind::Namespace, root_scope);
        kb.symbols
            .define_qualified_only(short, qname, SymbolKind::Sort, root_scope)
    }

    #[test]
    fn happy_path_registers_owner_and_profile() {
        let mut kb = KnowledgeBase::new();
        let sym = define(&mut kb, "test.Widget");
        let src = ProfiledSource {
            name: "test.Widget".into(),
            profile: stable_profile(
                vec![QueryMode {
                    required_ground: vec![],
                }],
                true,
            ),
        };
        let id = kb
            .register_extent_owner(Box::new(src))
            .expect("stable+enumerable registers");
        assert!(kb.extent_owner(sym).is_some());
        assert!(kb.extent_profile(sym).is_some());
        // The SourceId indexes the slab.
        assert_eq!(id, SourceId(0));
    }

    #[test]
    fn unresolvable_name_is_loud() {
        let mut kb = KnowledgeBase::new();
        let src = ProfiledSource {
            name: "test.NeverDefined".into(),
            profile: stable_profile(
                vec![QueryMode {
                    required_ground: vec![],
                }],
                true,
            ),
        };
        let err = kb.register_extent_owner(Box::new(src)).unwrap_err();
        assert!(matches!(err, ExtentRegError::UnresolvableName(_)));
    }

    #[test]
    fn single_owner_is_enforced() {
        let mut kb = KnowledgeBase::new();
        define(&mut kb, "test.Widget");
        let mk = || ProfiledSource {
            name: "test.Widget".into(),
            profile: stable_profile(
                vec![QueryMode {
                    required_ground: vec![],
                }],
                true,
            ),
        };
        kb.register_extent_owner(Box::new(mk()))
            .expect("first owner");
        let err = kb.register_extent_owner(Box::new(mk())).unwrap_err();
        assert!(matches!(err, ExtentRegError::AlreadyOwned { .. }));
    }

    #[test]
    fn volatile_single_mode_is_enforced() {
        let mut kb = KnowledgeBase::new();
        define(&mut kb, "test.Feed");
        let two_modes = vec![
            QueryMode {
                required_ground: vec![],
            },
            QueryMode {
                required_ground: vec![ArgKey::Named(ID)],
            },
        ];
        let src = ProfiledSource {
            name: "test.Feed".into(),
            profile: ExtentProfile {
                query_modes: two_modes,
                enumerable: true,
                complete: true,
                stability: Stability::Volatile,
            },
        };
        let err = kb.register_extent_owner(Box::new(src)).unwrap_err();
        // The multi-mode violation surfaces as itself, ahead of the v1 volatile gate.
        assert!(matches!(
            err,
            ExtentRegError::VolatileMultiMode { modes: 2, .. }
        ));
    }

    #[test]
    fn volatile_is_refused_in_v1() {
        let mut kb = KnowledgeBase::new();
        define(&mut kb, "test.Feed");
        let src = ProfiledSource {
            name: "test.Feed".into(),
            profile: ExtentProfile {
                query_modes: vec![QueryMode {
                    required_ground: vec![ArgKey::Named(ID)],
                }],
                enumerable: true,
                complete: true,
                stability: Stability::Volatile,
            },
        };
        let err = kb.register_extent_owner(Box::new(src)).unwrap_err();
        assert!(matches!(err, ExtentRegError::VolatileUnsupported { .. }));
    }

    #[test]
    fn non_enumerable_is_refused_in_v1() {
        let mut kb = KnowledgeBase::new();
        define(&mut kb, "test.Oracle");
        let src = ProfiledSource {
            name: "test.Oracle".into(),
            profile: stable_profile(
                vec![QueryMode {
                    required_ground: vec![ArgKey::Named(ID)],
                }],
                false,
            ),
        };
        let err = kb.register_extent_owner(Box::new(src)).unwrap_err();
        assert!(matches!(err, ExtentRegError::NonEnumerable { .. }));
    }

    // ── select_mode: most-specific-first ───────────────────────

    #[test]
    fn select_mode_prefers_the_most_specific() {
        let profile = stable_profile(
            vec![
                QueryMode {
                    required_ground: vec![],
                },
                QueryMode {
                    required_ground: vec![ArgKey::Named(ID)],
                },
            ],
            true,
        );
        // All-free → only enumeration applies.
        assert_eq!(profile.select_mode(&[]), Some(0));
        // id ground → the keyed mode is more specific and wins.
        assert_eq!(profile.select_mode(&[ArgKey::Named(ID)]), Some(1));
    }

    // ── read_facts (WI-773): the values-first accessor ─────────

    /// A ground resident fact `wi(id: <n>, tag: <t>)` interned into `kb`, so
    /// `rules_by_functor` finds it — the resident counterpart of the `row`
    /// fixture (which builds a raw `Value` for the mounted path).
    fn assert_wi_fact(
        kb: &mut KnowledgeBase,
        f: Symbol,
        id_field: Symbol,
        tag_field: Symbol,
        id: i64,
        tag: &str,
    ) {
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        let id_t = kb.alloc(Term::Const(Literal::Int(id)));
        let tag_t = kb.alloc(Term::Const(Literal::String(tag.to_string())));
        let head = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::new(),
            named_args: [(id_field, id_t), (tag_field, tag_t)].into(),
        });
        kb.assert_fact(head, sort, domain, None, ClauseLabel::Runtime);
    }

    #[test]
    fn read_facts_reads_resident_facts_and_filters_by_selection() {
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("wi");
        let id_field = kb.intern("id");
        let tag_field = kb.intern("tag");
        for (id, tag) in [(1, "a"), (2, "b"), (3, "a")] {
            assert_wi_fact(&mut kb, f, id_field, tag_field, id, tag);
        }
        // Empty selection = enumeration: every fact.
        let all = kb
            .read_facts(f, &[], BodiedRulePolicy::Refuse)
            .expect("facts only");
        assert_eq!(all.len(), 3);
        // Named-field selection = superset filter: `tag = "a"` keeps two.
        let tagged_a = kb
            .read_facts(
                f,
                &[(tag_field, Value::Str("a".into()))],
                BodiedRulePolicy::Refuse,
            )
            .expect("facts only");
        assert_eq!(tagged_a.len(), 2);
        // A selection that matches nothing returns empty (not an error).
        let none = kb
            .read_facts(
                f,
                &[(tag_field, Value::Str("z".into()))],
                BodiedRulePolicy::Refuse,
            )
            .expect("facts only");
        assert!(none.is_empty());
    }

    #[test]
    fn read_facts_returns_values_not_rule_ids() {
        // The public read shape is values-first (057 R1): each returned row is the
        // fact's head `Value`, readable carrier-neutrally — never a `RuleId`.
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("wi");
        let id_field = kb.intern("id");
        let tag_field = kb.intern("tag");
        assert_wi_fact(&mut kb, f, id_field, tag_field, 7, "a");
        let rows = kb.read_facts(f, &[], BodiedRulePolicy::Refuse).unwrap();
        assert_eq!(rows.len(), 1);
        // The row is a usable value: its `id` field reads back as 7.
        match rows[0].named_arg(&kb, id_field).map(|a| a.to_value()) {
            Some(Value::Term { id, .. }) => {
                assert!(matches!(kb.get_term(id), Term::Const(Literal::Int(7))));
            }
            other => panic!("expected an id field, got {other:?}"),
        }
    }

    #[test]
    fn read_facts_refuse_names_the_bodied_rule() {
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("wi");
        let g = kb.intern("g");
        let id_field = kb.intern("id");
        let tag_field = kb.intern("tag");
        // A matching FACT is asserted FIRST, then the bodied rule — pinning the
        // WI-772 landmine: a fact enumerated ahead of the bodied rule must not
        // hide the refusal (the loop early-returns only on the bodied rule, never
        // on a selection match).
        assert_wi_fact(&mut kb, f, id_field, tag_field, 1, "a");
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        let x_sym = kb.intern("x");
        let x = kb.fresh_var(x_sym);
        let var_x = kb.alloc(Term::Var(Var::Global(x)));
        let head = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_elem((id_field, var_x), 1),
        });
        let body = kb.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(var_x, 1),
            named_args: SmallVec::new(),
        });
        kb.assert_rule(head, vec![body], sort, domain, None, ClauseLabel::Runtime);

        let err = kb.read_facts(f, &[], BodiedRulePolicy::Refuse).unwrap_err();
        match err {
            ExtentReadError::BodiedRule { functor, rule } => {
                assert_eq!(functor, "wi");
                // The message renders the rule (`head :- body`) so the caller
                // names the offender, not just "a bodied rule exists".
                assert!(rule.contains(":-"), "rendered as head :- body: {rule}");
                assert!(rule.contains('g'), "names the body atom: {rule}");
            }
            other => panic!("expected BodiedRule, got {other:?}"),
        }
    }

    #[test]
    fn read_facts_pushes_a_selection_down_through_the_discrim_tree() {
        // WI-812: a functor WITH a declared field schema takes the discrim
        // pushdown path (`selection_query_pattern` + `query_fact_heads`), not the
        // bucket scan. Correctness must match the scan for every selection shape.
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("Item");
        let id_field = kb.intern("id");
        let tag_field = kb.intern("tag");
        // Declaring the field schema is what routes reads through the discrim tree.
        kb.register_entity_fields(f, vec![id_field, tag_field]);
        for (id, tag) in [(1, "a"), (2, "b"), (3, "a")] {
            assert_wi_fact(&mut kb, f, id_field, tag_field, id, tag);
        }
        // Selection on the less-selective field: `tag = "a"` keeps two rows.
        let tagged_a = kb
            .read_facts(
                f,
                &[(tag_field, Value::Str("a".into()))],
                BodiedRulePolicy::Refuse,
            )
            .expect("facts only");
        assert_eq!(tagged_a.len(), 2);
        // Selection on the key field: `id = 2` keeps exactly one, and it is the
        // row whose `id` field is 2 (not some other row the pushdown misfiled).
        let by_id = kb
            .read_facts(f, &[(id_field, Value::Int(2))], BodiedRulePolicy::Refuse)
            .expect("facts only");
        assert_eq!(by_id.len(), 1);
        match by_id[0].named_arg(&kb, id_field).map(|a| a.to_value()) {
            Some(Value::Term { id, .. }) => {
                assert!(matches!(kb.get_term(id), Term::Const(Literal::Int(2))));
            }
            other => panic!("expected an id field of 2, got {other:?}"),
        }
        // A no-match selection is empty (not an error); empty selection enumerates.
        assert!(kb
            .read_facts(f, &[(id_field, Value::Int(9))], BodiedRulePolicy::Refuse)
            .unwrap()
            .is_empty());
        assert_eq!(
            kb.read_facts(f, &[], BodiedRulePolicy::Refuse)
                .unwrap()
                .len(),
            3
        );
        // A selection on a field the schema does NOT declare falls back to
        // enumeration + `bound_matches` (no fact carries it → empty), never a panic.
        let ghost = kb.intern("ghost");
        assert!(kb
            .read_facts(f, &[(ghost, Value::Int(1))], BodiedRulePolicy::Refuse)
            .unwrap()
            .is_empty());
    }

    #[test]
    fn read_facts_discrim_pushdown_with_multiple_wildcard_fields() {
        // WI-812: a THREE-field schema selected on ONE field leaves TWO wildcard
        // positions — the case the 2-field tests don't exercise. Pins that the
        // discrim walk collects each matching leaf exactly ONCE (no duplicate rows)
        // across multiple wildcard-skip descents, and returns exactly the matches.
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("Triple");
        let a = kb.intern("a");
        let b = kb.intern("b");
        let c = kb.intern("c");
        kb.register_entity_fields(f, vec![a, b, c]);
        let assert_triple = |kb: &mut KnowledgeBase, av: i64, bv: i64, cv: i64| {
            let sort = ClauseKind::Fact;
            let domain = kb.intern("test");
            let at = kb.alloc(Term::Const(Literal::Int(av)));
            let bt = kb.alloc(Term::Const(Literal::Int(bv)));
            let ct = kb.alloc(Term::Const(Literal::Int(cv)));
            let head = kb.alloc(Term::Fn {
                functor: f,
                pos_args: SmallVec::new(),
                named_args: SmallVec::from_slice(&[(a, at), (b, bt), (c, ct)]),
            });
            kb.assert_fact(head, sort, domain, None, ClauseLabel::Runtime);
        };
        // Two rows share a=1 (so the a-selection has two matches, each with distinct
        // b,c wildcards); one row has a=2.
        assert_triple(&mut kb, 1, 10, 100);
        assert_triple(&mut kb, 1, 20, 200);
        assert_triple(&mut kb, 2, 30, 300);
        // Select on `a` only → two wildcard fields (b, c). Exactly two rows, no dupes.
        let a1 = kb
            .read_facts(f, &[(a, Value::Int(1))], BodiedRulePolicy::Refuse)
            .expect("facts only");
        assert_eq!(
            a1.len(),
            2,
            "two a=1 rows, each collected once (no duplication)"
        );
        // Every returned row genuinely carries a=1 (the wildcards didn't smear).
        for row in &a1 {
            match row.named_arg(&kb, a).map(|x| x.to_value()) {
                Some(Value::Term { id, .. }) => {
                    assert!(matches!(kb.get_term(id), Term::Const(Literal::Int(1))));
                }
                other => panic!("expected a=1, got {other:?}"),
            }
        }
        // Select on the middle field `b` (wildcards a and c) → one row.
        let b20 = kb
            .read_facts(f, &[(b, Value::Int(20))], BodiedRulePolicy::Refuse)
            .expect("facts only");
        assert_eq!(b20.len(), 1);
    }

    #[test]
    fn has_bodied_rule_gate_tracks_assert_and_retract() {
        // WI-812: the O(1) gate mirrors "does this functor's bucket hold any bodied
        // rule?" across asserts and retracts — a COUNT, so removing one of several
        // bodied rules leaves it set.
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("wi");
        let g = kb.intern("g");
        let id_field = kb.intern("id");
        let tag_field = kb.intern("tag");

        // A pure table: facts only → gate is false.
        assert_wi_fact(&mut kb, f, id_field, tag_field, 1, "a");
        assert_wi_fact(&mut kb, f, id_field, tag_field, 2, "b");
        assert!(!kb.has_bodied_rule(f));

        // Assert two bodied rules under `f`.
        let mk_rule = |kb: &mut KnowledgeBase| {
            let sort = ClauseKind::Fact;
            let domain = kb.intern("test");
            let x = kb.fresh_var(id_field);
            let var_x = kb.alloc(Term::Var(Var::Global(x)));
            let head = kb.alloc(Term::Fn {
                functor: f,
                pos_args: SmallVec::new(),
                named_args: SmallVec::from_elem((id_field, var_x), 1),
            });
            let body = kb.alloc(Term::Fn {
                functor: g,
                pos_args: SmallVec::from_elem(var_x, 1),
                named_args: SmallVec::new(),
            });
            kb.assert_rule(head, vec![body], sort, domain, None, ClauseLabel::Runtime)
        };
        let r1 = mk_rule(&mut kb);
        assert!(kb.has_bodied_rule(f));
        let r2 = mk_rule(&mut kb);
        assert!(kb.has_bodied_rule(f));

        // Retracting ONE of two bodied rules leaves the gate set (count semantics).
        kb.retract(r1);
        assert!(kb.has_bodied_rule(f), "one bodied rule remains");
        // Retracting the last clears it — back to a pure table.
        kb.retract(r2);
        assert!(!kb.has_bodied_rule(f));
        // Idempotent double-retract must not underflow the count.
        kb.retract(r2);
        assert!(!kb.has_bodied_rule(f));
    }

    #[test]
    fn read_facts_refuses_a_bodied_rule_no_selection_would_match() {
        // WI-812: the blanket refusal is SELECTION-INDEPENDENT — the O(1) gate
        // fires even for a selection whose match is a plain fact and whose value
        // the bodied rule's head could never carry. This is the WI-770/772 blanket
        // contract the gate preserves after the row read stopped being a full scan.
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("Item");
        let g = kb.intern("g");
        let id_field = kb.intern("id");
        let tag_field = kb.intern("tag");
        kb.register_entity_fields(f, vec![id_field, tag_field]);
        assert_wi_fact(&mut kb, f, id_field, tag_field, 1, "a");
        // A bodied rule under `f` with a head `Item(id: ?x)` — a different arity, so
        // the `id = 1` selection below would never structurally reach it.
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        let x = kb.fresh_var(id_field);
        let var_x = kb.alloc(Term::Var(Var::Global(x)));
        let head = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_elem((id_field, var_x), 1),
        });
        let body = kb.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(var_x, 1),
            named_args: SmallVec::new(),
        });
        kb.assert_rule(head, vec![body], sort, domain, None, ClauseLabel::Runtime);

        // A selection that matches the fact (id = 1) still refuses, because the gate
        // is functor-wide, not selection-scoped.
        let err = kb
            .read_facts(f, &[(id_field, Value::Int(1))], BodiedRulePolicy::Refuse)
            .unwrap_err();
        assert!(matches!(err, ExtentReadError::BodiedRule { .. }));
    }

    #[test]
    fn read_facts_reads_a_mounted_extent_uniformly() {
        // The mounted arm answers through the SAME accessor — the caller does not
        // see that a source, not the discrim tree, produced the rows.
        let mut kb = KnowledgeBase::new();
        let item = define(&mut kb, "test.Item");
        let src = InMemoryExtentSource::new(&kb, "test.Item", ArgKey::Named(ID), table_f(item))
            .expect("well-formed seed");
        kb.register_extent_owner(Box::new(src))
            .expect("stable+enumerable registers");
        // Enumeration (empty selection) streams the whole table.
        let all = kb
            .read_facts(item, &[], BodiedRulePolicy::Refuse)
            .expect("enumerable");
        assert_eq!(ids(&kb, &all), vec![1, 2, 3]);
        // Selection pushdown: `id = 2` takes the keyed mode and returns one row.
        let one = kb
            .read_facts(item, &[(ID, Value::Int(2))], BodiedRulePolicy::Refuse)
            .expect("by-id is a declared mode");
        assert_eq!(ids(&kb, &one), vec![2]);
    }

    #[test]
    fn mounted_write_seam_uses_source_native_stable_references() {
        // A source-native reference is not a vector position: remove the first
        // row, then update the second one through the reference returned before
        // the retract. This pins the one mutation locator returned by the seam.
        let mut kb = KnowledgeBase::new();
        let item = define(&mut kb, "test.Item");
        let src = InMemoryExtentSource::new(&kb, "test.Item", ArgKey::Named(ID), Vec::new())
            .expect("an empty table is well-formed");
        kb.register_extent_owner(Box::new(src))
            .expect("stable+enumerable registers");

        let first = kb
            .assert_persistent(row_f(item, 1, "alpha"), None)
            .expect("source accepts an insert");
        let second = kb
            .assert_persistent(row_f(item, 2, "beta"), None)
            .expect("source accepts an insert");

        assert!(kb
            .retract_persistent(&first.reference)
            .expect("source accepts retract"));
        let replacement = kb
            .update_persistent(&second.reference, row_f(item, 2, "gamma"), None)
            .expect("source accepts update")
            .expect("second row remains live");

        let rows = kb
            .read_facts(item, &[], BodiedRulePolicy::Refuse)
            .expect("enumerable");
        assert_eq!(ids(&kb, &rows), vec![2]);
        assert!(views_structurally_equal(&kb, &rows[0], &replacement.row));
        assert!(kb
            .retract_persistent(&replacement.reference)
            .expect("replacement retracts"));
        assert!(kb
            .read_facts(item, &[], BodiedRulePolicy::Refuse)
            .unwrap()
            .is_empty());
    }

    /// A mounted owner that OVER-returns — it ignores `bound` and streams its
    /// whole table (a sound backend, 057 §"query contract" rule 3). Distinct from
    /// the test-only `OverReturnSource` above in that it `owned()`s a functor, so
    /// it can be MOUNTED and drive `read_facts`.
    struct OverReturningOwner {
        name: String,
        rows: Vec<Value>,
    }
    impl ExtentSource for OverReturningOwner {
        fn owned(&self) -> Vec<(String, ExtentProfile)> {
            vec![(
                self.name.clone(),
                stable_profile(
                    vec![
                        QueryMode {
                            required_ground: vec![],
                        },
                        QueryMode {
                            required_ground: vec![ArgKey::Named(ID)],
                        },
                    ],
                    true,
                ),
            )]
        }
        fn query(
            &self,
            _kb: &KnowledgeBase,
            _pattern: &QueryPattern,
        ) -> Result<Box<dyn ExtentCursor>, ExtentError> {
            Ok(Box::new(VecCursor {
                iter: test_cursor_rows(self.rows.clone()),
            }))
        }
    }

    #[test]
    fn read_facts_refilters_an_over_returning_mount() {
        // `read_facts`'s OWN superset re-filter — not the source's — is the guard
        // here: the owner streams all three rows regardless of the selection, so
        // the accessor must narrow to the true match itself. (InMemoryExtentSource
        // returns exact matches, so it cannot exercise this path.)
        let mut kb = KnowledgeBase::new();
        let item = define(&mut kb, "test.Item");
        let src = OverReturningOwner {
            name: "test.Item".into(),
            rows: table_f(item),
        };
        kb.register_extent_owner(Box::new(src))
            .expect("stable+enumerable registers");
        let got = kb
            .read_facts(item, &[(ID, Value::Int(2))], BodiedRulePolicy::Refuse)
            .expect("enumerable");
        assert_eq!(ids(&kb, &got), vec![2]);
    }

    #[test]
    fn read_facts_drops_a_foreign_functor_row_from_a_mount() {
        // A broken / over-broad source emits a row under the WRONG functor.
        // `read_facts`'s functor re-filter drops it — matching the resolver's
        // full-goal re-unification — so a foreign row carrying the selected key
        // does NOT leak through (the guard `bound_matches` alone would miss).
        let mut kb = KnowledgeBase::new();
        let item = define(&mut kb, "test.Item");
        let other = define(&mut kb, "test.Other");
        let rows = vec![
            row_f(item, 2, "beta"),     // correct functor, selected id
            row_f(other, 2, "foreign"), // FOREIGN functor, same id
        ];
        let src = OverReturningOwner {
            name: "test.Item".into(),
            rows,
        };
        kb.register_extent_owner(Box::new(src))
            .expect("stable+enumerable registers");
        let got = kb
            .read_facts(item, &[(ID, Value::Int(2))], BodiedRulePolicy::Refuse)
            .expect("enumerable");
        assert_eq!(got.len(), 1, "only the correctly-functored row survives");
        assert_eq!(got[0].head(&kb).functor_sym(), Some(item));
    }

    // ── read_facts_resolved (WI-774): the Resolve read ─────────────

    /// Assert a GUARDED bodied rule `f(id: <id>, tag: <tag>) :- guard()` — a
    /// realization-shaped derivation whose head is a row iff `guard()` succeeds.
    /// The shape WI-770's blanket refusal rejects and WI-774's Resolve evaluates.
    fn assert_guarded_wi_rule(
        kb: &mut KnowledgeBase,
        f: Symbol,
        id_field: Symbol,
        tag_field: Symbol,
        id: i64,
        tag: &str,
        guard: Symbol,
    ) {
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        let id_t = kb.alloc(Term::Const(Literal::Int(id)));
        let tag_t = kb.alloc(Term::Const(Literal::String(tag.to_string())));
        let head = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::new(),
            named_args: [(id_field, id_t), (tag_field, tag_t)].into(),
        });
        let body = kb.alloc(Term::Fn {
            functor: guard,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        kb.assert_rule(head, vec![body], sort, domain, None, ClauseLabel::Runtime);
    }

    /// Assert a nullary ground fact `f()` — a guard that succeeds.
    fn assert_nullary_fact(kb: &mut KnowledgeBase, f: Symbol) {
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        let head = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        kb.assert_fact(head, sort, domain, None, ClauseLabel::Runtime);
    }

    /// The sorted `id` ints of a set of resolved rows (each a reified
    /// `Value::Entity` whose `id` child is a `Const(Int)`).
    fn resolved_ids(kb: &KnowledgeBase, rows: &[Value], id_field: Symbol) -> Vec<i64> {
        let mut v: Vec<i64> = rows
            .iter()
            .filter_map(|r| match r.named_arg(kb, id_field).map(|a| a.to_value()) {
                Some(Value::Term { id, .. }) => match kb.get_term(id) {
                    Term::Const(Literal::Int(n)) => Some(*n),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        v.sort();
        v
    }

    #[test]
    fn read_facts_resolved_enumerates_resident_facts() {
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("wi");
        let id_field = kb.intern("id");
        let tag_field = kb.intern("tag");
        kb.register_entity_fields(f, vec![id_field, tag_field]);
        for (id, tag) in [(1, "a"), (2, "b")] {
            assert_wi_fact(&mut kb, f, id_field, tag_field, id, tag);
        }
        let all = kb.read_facts_resolved(f, &[]).expect("resolves");
        assert_eq!(resolved_ids(&kb, &all, id_field), vec![1, 2]);
    }

    #[test]
    fn read_facts_resolved_honors_a_passing_bodied_rule_guard() {
        // The genuine CONTRAST with `Refuse`: a bodied rule is RESOLVED, not
        // rejected, so its guard is honored. `enabled()` present → the derived row
        // (id 3) joins the resident facts.
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("wi");
        let id_field = kb.intern("id");
        let tag_field = kb.intern("tag");
        let enabled = kb.intern("enabled");
        kb.register_entity_fields(f, vec![id_field, tag_field]);
        assert_wi_fact(&mut kb, f, id_field, tag_field, 1, "a");
        assert_wi_fact(&mut kb, f, id_field, tag_field, 2, "b");
        assert_guarded_wi_rule(&mut kb, f, id_field, tag_field, 3, "c", enabled);
        assert_nullary_fact(&mut kb, enabled);
        let all = kb
            .read_facts_resolved(f, &[])
            .expect("resolves, guard honored");
        assert_eq!(resolved_ids(&kb, &all, id_field), vec![1, 2, 3]);
        // The SAME bodied rule is REFUSED by `Refuse` (the WI-770 shape) — proving
        // the two policies genuinely differ on a bodied candidate, not by accident.
        assert!(matches!(
            kb.read_facts(f, &[], BodiedRulePolicy::Refuse),
            Err(ExtentReadError::BodiedRule { .. })
        ));
    }

    #[test]
    fn read_facts_resolved_omits_a_row_whose_guard_fails() {
        // Guard `enabled()` ABSENT → the derived row does NOT appear, and (unlike
        // Refuse) resolving the bodied rule is NOT an error — the row is simply not
        // proved. This is the over-refusal WI-770 caused and WI-774 fixes.
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("wi");
        let id_field = kb.intern("id");
        let tag_field = kb.intern("tag");
        let enabled = kb.intern("enabled");
        kb.register_entity_fields(f, vec![id_field, tag_field]);
        assert_wi_fact(&mut kb, f, id_field, tag_field, 1, "a");
        assert_guarded_wi_rule(&mut kb, f, id_field, tag_field, 3, "c", enabled);
        // `enabled()` is NOT asserted → the guard fails.
        let all = kb.read_facts_resolved(f, &[]).expect("resolves");
        assert_eq!(resolved_ids(&kb, &all, id_field), vec![1]);
    }

    #[test]
    fn read_facts_resolved_grounds_a_selection_field() {
        // A named-field selection grounds that slot in the goal (a `Value::Str`
        // unifies with the fact's `Const(String)` field — the shape cpp-gen uses to
        // ground `LanguageMapping.language`).
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("wi");
        let id_field = kb.intern("id");
        let tag_field = kb.intern("tag");
        kb.register_entity_fields(f, vec![id_field, tag_field]);
        for (id, tag) in [(1, "a"), (2, "b"), (3, "a")] {
            assert_wi_fact(&mut kb, f, id_field, tag_field, id, tag);
        }
        let a = kb
            .read_facts_resolved(f, &[(tag_field, Value::Str("a".into()))])
            .expect("resolves");
        assert_eq!(resolved_ids(&kb, &a, id_field), vec![1, 3]);
    }

    #[test]
    fn read_facts_resolved_refuses_a_functor_without_a_field_schema() {
        // No registered entity-field schema → no full-arity goal can be built; a
        // loud refusal, not a silent empty read.
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("schemaless");
        let err = kb.read_facts_resolved(f, &[]).unwrap_err();
        assert!(matches!(err, ExtentReadError::NoFieldSchema { .. }));
    }

    #[test]
    fn read_facts_resolved_surfaces_an_underdetermined_field_as_a_var() {
        // WI-848: when a fact OMITS a required field, the loader var-fills it with a
        // fresh Global var (load.rs "Expand partial named args"). Resolving such a
        // fact reifies that field, and the variable comes back AS A VARIABLE
        // through the view (`ViewHead::Var`). Since WI-20260905-N20EZ the resolver
        // freshens a stored head var per match OFF the store (`Value::Var`), and
        // `read_facts_resolved` lowers it back to a `Term::Var` at this seam — the
        // `TermId`-based readers behind it (cpp-gen's `row_named_term`, `anthill
        // run`) read that as "maps nothing" / skip, as they always did. This row
        // reads carrier-neutrally on purpose: what is pinned is that the field is
        // a variable, neither dropped nor grounded to a stand-in.
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("wi");
        let id_field = kb.intern("id");
        let tag_field = kb.intern("tag");
        kb.register_entity_fields(f, vec![id_field, tag_field]);
        // A fact `wi(id: 1)` whose required `tag` is var-filled, exactly as the
        // loader leaves an omitted required field: a fresh Global var in the slot.
        let id_t = kb.alloc(Term::Const(Literal::Int(1)));
        let fill = kb.fresh_var(tag_field);
        let tag_v = kb.alloc(Term::Var(Var::Global(fill)));
        let head = kb.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::new(),
            named_args: [(id_field, id_t), (tag_field, tag_v)].into(),
        });
        let sort = ClauseKind::Fact;
        let domain = kb.intern("test");
        kb.assert_fact(head, sort, domain, None, ClauseLabel::Runtime);

        let rows = kb.read_facts_resolved(f, &[]).expect("resolves");
        assert_eq!(
            rows.len(),
            1,
            "the var-filled fact still enumerates one row"
        );
        let tag = rows[0]
            .named_arg(&kb, tag_field)
            .map(|a| a.to_value())
            .expect("the under-determined `tag` is present, not dropped");
        assert!(
            kb.value_is_unbound_var(&tag),
            "an under-determined field surfaces as a VARIABLE through the view, \
             on whichever carrier the resolver freshened it; got {tag:?}"
        );
    }
}
