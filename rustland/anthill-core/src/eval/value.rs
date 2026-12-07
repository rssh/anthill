//! Runtime value representation for the evaluator.
//!
//! Per proposal 026 §Values: scalars stay unboxed, transient tuples/entities
//! hold inline payloads, and `Value::Term(TermId)` wraps KB-resident data
//! that's already hash-consed. Promotion to `TermId` happens only at KB
//! boundaries (assert_fact, Modify writes, SharedStream caching).

use std::borrow::Cow;
use std::rc::Rc;

use crate::intern::Symbol;
use crate::kb::extent::FactRef;
use crate::kb::node_occurrence::NodeOccurrence;
use crate::kb::term::{TermId, Var, VarId};

pub use super::cell_arena::CellHandle;
pub use super::closure::ClosureHandle;
pub use super::dictionary::{BoxedDictionary, Dictionary};
pub use super::layer_arena::KbHandle;
pub use super::map_arena::MapHandle;
pub use super::stream::StreamHandle;
pub use super::subst_arena::SubstHandle;

#[derive(Clone, Debug)]
pub enum Value {
    // Unboxed scalars — zero alloc, zero hash lookup.
    Int(i64),
    /// Arbitrary-precision integer. Lives outside the hash-consed TermStore
    /// so in-flight arithmetic doesn't pay the alloc+refcount tax per
    /// intermediate value. Only promoted to `Value::Term(TermId)` at KB
    /// boundaries.
    BigInt(num_bigint::BigInt),
    Float(f64),
    Bool(bool),
    Str(String),
    Unit,

    // Anonymous tuple (no functor). Payloads are `Rc<[…]>` for the same
    // O(1)-clone reason as `Entity` below (and to avoid a self-referential
    // layout cycle).
    Tuple {
        pos: Rc<[Value]>,
        named: Rc<[(Symbol, Value)]>,
    },

    // Constructed entity (has a functor), transient until persisted. Zero
    // TermStore allocation unless/until it crosses a KB boundary.
    //
    // Invariant: `named` is sorted canonically (declared field order when
    // the functor is registered, `Symbol::index()` otherwise) — matches
    // the KB-side `Term::Fn { named_args }` invariant. Enforced at
    // construction in `finish_constructor`; `views_structurally_equal` relies
    // on it for positional named-arg compare.
    // Payloads are `Rc<[…]>` rather than `Vec<…>` so `Value::clone` is an
    // O(1) refcount bump instead of a deep copy. This matters because an
    // anthill list is a chain of `cons(head, tail)` entities: with `Vec`
    // payloads, cloning a list `Value` (on every arg-bind and variable
    // read) deep-copies the whole spine — O(N) per clone, O(N²) for a
    // recursive op threading a list. With `Rc<[…]>` the tail is shared, so
    // the clone is O(1). Read access is transparent via `Deref` to `[…]`;
    // build the `Vec` first (sorting `named` canonically) then `.into()`.
    Entity {
        functor: Symbol,
        pos: Rc<[Value]>,
        named: Rc<[(Symbol, Value)]>,
    },

    // Interpreter-owned handles. Each is an arena-refcounted smart
    // pointer — Clone bumps the slot's refcount, Drop decrements.
    Closure(ClosureHandle),
    /// WI-275 — a top-level operation referenced as a first-class function
    /// value (eta-expansion). A bare reference to an operation of arity ≥ 1 in
    /// value position (e.g. passing `inc` / `lt_int` to a `Function`-typed
    /// parameter) carries the operation symbol; applying it (`f(x)` / the
    /// closure-dispatch path) calls the operation, spreading a single tuple
    /// argument across a multi-parameter operation to match the
    /// `Function[(A, B), R]` ⇒ `op(a, b)` convention. WI-420: a `requires`-
    /// carrying op also captures the requirement dictionary it needs (`dict`),
    /// snapshotted at mint like a `Closure` snapshots `requirements`.
    OpRef {
        op: Symbol,
        /// WI-420: the dispatching requirement dict the op needs, evaluated at
        /// MINT in the eta-site frame (so an abstract requirement reads the
        /// enclosing `__req_*` and a concrete one builds from its `fact`), then
        /// installed into the callee frame at apply instead of forwarding the
        /// caller's. `None` only for a requires-free op (enclosing sort has no
        /// `requires`) or a namespace-level op; a requires-carrying eta captures
        /// a dict, INCLUDING a same-sort eta (its sort's `__req_self`) — an eta'd
        /// `OpRef` escapes to a foreign apply frame, so it cannot inherit.
        dict: Option<BoxedDictionary>,
        /// WI-857 — the op the CALL NAMED, when that differs from `op`. `op` is the
        /// RESOLVED target; `dict`'s layout is keyed by the SPEC it witnesses, and
        /// only the minter knows which that was. `None` means "the same" — an eta'd
        /// reference, whose captured dict is its own parent's bundle, so spec and
        /// provider coincide. `Dictionary.resolveOp` sets it: there `op` is the impl
        /// member while `dict` is a spec-instance dictionary carrying the spec's
        /// requires chain as its prefix, and reading the layout off `op` alone
        /// measures a spec dictionary against the provider's chain.
        named: Option<Symbol>,
        /// WI-1087 — the LABELS of the slot's `A` this reference was eta-lifted INTO, in
        /// `A`'s declared order, where that `A` is a tuple; `None` where it is not, or was
        /// never known. Which parameter takes which component is rule 6 of proposal 002
        /// (kernel-language §4.4): by label where the operation's parameter names are these
        /// labels, by position otherwise — `call_form::slot_components_of_params`, the one
        /// owner the typer read where it re-expressed the reference at its slot.
        ///
        /// It rides on the VALUE for the same reason `dict` does: the mapping is
        /// mint-time STATIC information the apply site cannot re-derive. The application
        /// hands the operation one tuple, which conforms to `A` by NAME and may present its
        /// components in another order (WI-803 made `<:` on a data tuple order-free), so
        /// reading it in source order hands parameter `i` the `i`-th WRITTEN component —
        /// measured, `f((x: 10, acc: 3))` at `A = (acc, x)` with `sub2(a, b) = a - b`
        /// answering 7 where the labels say 3 - 10. These labels are what
        /// `spread_eta_args` reads it by.
        ///
        /// The LAMBDA spelling of the same call has never needed them: an unannotated
        /// lambda ADOPTS `A` as its param type, so `Pattern::Tuple.labels` already
        /// carries `A`'s own names and `match_tuple_pattern` reads by them (WI-803).
        /// This is that channel for the operation spelling, which WI-784 requires to be
        /// interchangeable with it.
        ///
        /// TWO EDGES, found by review of WI-1087 and both DECIDED by **WI-1088**. The
        /// verdicts are here rather than only at the sites, because this field is where
        /// a reader meets them:
        ///
        ///  * IT IS PART OF THE VALUE'S STRUCTURAL IDENTITY, and `opref_shape`
        ///    (kb/term_view.rs) now lists it as the fourth key. Two `OpRef`s to one op
        ///    eta'd at `Function[A = (acc, x)]` and at `Function[A = (x, acc)]` answer
        ///    differently from one argument, so a representation dropping it merges two
        ///    distinct values — and that representation feeds fact dedup, where merging
        ///    DROPS A FACT (WI-815). The pair is REACHABLE, which is what settled it:
        ///    two independent slots ordering `A`'s labels differently mint exactly it,
        ///    and the refusal below does not touch them (it relates a slot to a value
        ///    flowing INTO it, and two independent slots are never so related). The keys
        ///    are DECLARED accessors, so the shape cost a fourth operation on the
        ///    reflect `OpRef` sort — `spreadLabels`, +2 facts on every corpus tier;
        ///  * THE MAPPING IS PINNED HERE, AT THE MINT, AND SURVIVES RE-TYPING — so a
        ///    second `Function` slot ordering the same labels differently is now
        ///    REFUSED, rather than silently overridden by the first slot's reading. It
        ///    was admitted because `Function`/`Function` conformance took the whole-`A`
        ///    (by-name, order-free since WI-803) reading alone; a `Function` slot's `A`
        ///    must satisfy the SPREAD reading too, where it is a parameter list and
        ///    order is identity. Since every arrow is a `Function` (WI-20261104-6HVXM)
        ///    that is the one relation of a function value at another function type
        ///    (`function_types_compatible`, kb/typing). Measured before WI-1088,
        ///    load-clean and running: `inner(sub2)` = 7 while `outer(sub2)` = -7 for the
        ///    same `inner`. The LAMBDA spelling answered that way BEFORE this field
        ///    existed — its mint-time mapping is `Pattern::Tuple.labels` — so the two
        ///    spellings agreed throughout (WI-784 holds), which is why the fix is on the
        ///    RELATION and covers both.
        spread_labels: Option<Rc<[Symbol]>>,
        /// WI-1091 — the OPERATION'S OWN `requires` slots (`op_dict_entries`' tail,
        /// after its parent sort's), evaluated at MINT in the eta-site frame exactly as
        /// `dict` is, and pushed into the callee frame at apply beside it. In CHAIN
        /// ORDER, one entry per slot; `None` in a slot is one the eta site could not
        /// project, which is simply not placed — the same policy `push_op_scoped_slots`
        /// applies to a written call. `None` (outer) for an operation that writes no
        /// `requires` of its own, which is nearly all of them.
        ///
        /// IT IS A SECOND CHANNEL AND NOT PART OF `dict`, for the reason
        /// `build_op_scoped_dicts` states: a dictionary is a SPEC INSTANCE, laid out by
        /// `DictLayout` and indexed by `requirement_at_sort`, whereas an op-scoped
        /// requirement is evidence about THIS CALL of THIS OPERATION and belongs to no
        /// instance. Appending it would make every layout reader op-aware for a thing no
        /// instance has.
        ///
        /// WHY IT RIDES ON THE VALUE rather than being re-resolved at apply. The apply
        /// frame is a stranger's (the HOF's), so the only alternative is to rebuild the
        /// chain from the RUNTIME ARGUMENT VALUES the way `requirements_for_value_
        /// directed_impl` does — and that loses what the eta site knows and the values do
        /// not: which providers the EXPECTED ARROW selected. `attach_eta_dispatch_dict`
        /// already computes `selected` (WI-844's §4.7 half: an eta carries no bracket, but
        /// the expected arrow's own bindings put the witness in σ) and threads it into the
        /// sort half; the op half is built by the SAME `build_op_scoped_dicts` from the
        /// SAME σ, so it cannot drift from it. Same argument as `dict`'s and as
        /// `spread_labels`': mint-time STATIC information the apply site cannot re-derive.
        ///
        /// NOT SEPARATELY DRIVEN, and said here rather than left to be assumed: the
        /// corpus has no eta of an op-scoped-`requires` operation into an arrow that
        /// NAMES a witness, so what `wi420_eta_concrete_member_evals` measures is the
        /// channel (an eta'd `List.member` finds its `__req_eq`), not the selection
        /// riding on it. The selection half is inherited from the one builder both halves
        /// call, which `wi841_call_site_selection_test`'s rows drive at a written call
        /// site — a shared producer, not a second implementation.
        ///
        /// PART OF THE VALUE'S STRUCTURAL IDENTITY (`term_view::opref_shape`'s fifth
        /// key), by WI-1088's rule: two `OpRef`s to one op carrying different evidence
        /// answer differently, and a representation that merges them DROPS A FACT
        /// (WI-815). It is the only distinguishing field for an eta of an operation whose
        /// SORT requires nothing — `List.member` is exactly that shape, so `dict` is
        /// `None` on both sides of any such pair.
        op_reqs: Option<Rc<[Option<Dictionary>]>>,
    },
    Stream(StreamHandle),
    /// First-class substitution — reference into an arena owned by the
    /// interpreter. Yielded by stream `splitFirst` and constructed by
    /// `Substitution.compose`; passed to `Substitution.apply`.
    Substitution(SubstHandle),
    /// First-class map — arena-refcounted handle into the per-interpreter
    /// MapArena. Type parameters are erased at runtime; the type checker
    /// guards against heterogeneous keys/values (proposal 035).
    Map(MapHandle),
    /// Mutable typed cell — arena-refcounted handle into the
    /// per-interpreter CellArena. Identity is the slot index (allocation-
    /// time uid); each `Cell.new` returns a fresh handle. The held value
    /// is mutated in place via `Cell.set`. See proposal 037 §2 +
    /// `docs/design/cell-runtime.md`.
    Cell(CellHandle),
    /// WI-SPGBP — a first-class `anthill.reflect.KB` value: an owning reference to one
    /// DISCARDABLE LAYER over the interpreter's knowledge base, minted by
    /// `KB.loaded(sources)` and consumed by `KB.execute`.
    ///
    /// It is a HANDLE and not a knowledge base, because the layer is applied to the
    /// interpreter's own KB in place — see `crate::kb::layer` for the measurement that
    /// settled that, and `crate::eval::layer_arena` for why the last drop only RETIRES
    /// the layer rather than discarding it on the spot. What the value owns is the right
    /// to keep the layer applied: a lazy `Stream[Solution]` from `execute` holds one, so
    /// the layer cannot be discarded out from under a search that has not finished.
    ///
    /// The AMBIENT KB is not this — `kb()` still answers a zero-field entity, and
    /// `execute(kb(), q)` means "the KB as it stands", layers and all.
    Kb(KbHandle),
    /// WI-780 / proposal 057 — an opaque, KB-session-scoped locator for one
    /// stored row. Unlike the former literal handle it never exposes a
    /// resident `RuleId`: its private payload selects either the resident
    /// implementation or an extent owner's native row key.
    FactRef(FactRef),

    // KB-sourced or already-committed data (hash-consed).
    //
    // A struct variant (not the old `Term(TermId)` tuple). Construct via
    // [`Value::term`] (also usable as a function value, e.g. `.map(Value::term)`);
    // match as `Value::Term { id, .. }`.
    Term {
        id: TermId,
    },

    /// WI-109 — a logic variable at the value level (flex `Global`,
    /// `DeBruijn`, or `Rigid`). Makes the `Term` ↔ `Value` round-trip
    /// lossless for variable-bearing terms: a `Term::Var` lifts to
    /// `Value::Var(var)` (kind-typed, structurally reconstructible) rather
    /// than surviving only as `Value::Term(tid)` or the lossy
    /// `Value::Entity { var_repr, name: "?x" }` reflect encoding. Arithmetic
    /// and comparison over a `Value::Var` is an error ("cannot evaluate over
    /// a variable"); `structural_eq` compares by `Var` equality;
    /// `alloc_from_value` routes it back to `Term::Var`.
    Var(Var),

    /// The value-level analog of `Term::Ref` — a named symbol as a first-class
    /// value. Same motivation as `Value::Var` one variant up, for the other
    /// leaf: a symbol had no direct `Value` carrier, so one had to ride as
    /// `Value::Term{Term::Ref(s)}` (interning a transient into the KB-lifetime
    /// `TermStore`), as `Value::Node(Expr::Ref(s))` (synthesizing an occurrence
    /// with a span it doesn't have), or as `Value::Entity{functor: c, [], []}`
    /// — which WI-436's `functor_view_head` does canonicalize to
    /// `ViewHead::Ref(c)`, but ONLY when `c` is a registered constructor, so it
    /// was never available for a sort, op, or param-place symbol.
    ///
    /// Views as `ViewHead::Ref(sym)` and promotes to `Term::Ref(sym)`, so it is
    /// indistinguishable from its hash-consed twin to every structural
    /// consumer — matching, unification, `goal_fingerprint`, discrim keys. That
    /// is the whole contract: this is a CARRIER choice, not a new kind of thing.
    ///
    /// `Ref` only, no `Ident` twin. `Term::Ident` is an as-yet-unresolved bare
    /// identifier — a parse/load-stage state, not a runtime value — and the one
    /// consumer that must see it (reflection over un-elaborated source) reads it
    /// through `Value::Node(Expr::Ident)`, which is unchanged. Minting an
    /// unresolved identifier as a runtime value would be a bug, so there is no
    /// variant to mint it with.
    SymbolRef(Symbol),

    /// WI-242 — positional content binding (operation body, rule head,
    /// or other NodeOccurrence). Reflection ops like `body_of`, `head_of`,
    /// `args_of` produce this; consumers walk the `Rc<NodeOccurrence>`
    /// tree directly. Atomic refcount on clone — no deep copy.
    /// See `docs/design/occurrence-as-value-type.md`.
    Node(Rc<NodeOccurrence>),

    /// WI-714 (proposal 052) — a rule cited by name as a first-class,
    /// composable query value: the typed, intensional face of a `LogicalQuery`.
    ///
    /// Why a dedicated variant (not a `Value::Entity`): `Relation` is an
    /// **abstract sort with no data constructor** — the same situation as
    /// `Stream`(`LogicalStream`) / `Map` / `Cell`. Nothing *builds* a `Relation`
    /// entity, so its values ride a **native carrier** variant that
    /// `runtime_carrier_sort` maps to `Relation` by fiat (exactly as
    /// `Value::Stream`→`LogicalStream`), and it is `Opaque` in the term view for
    /// the same reason those are — a native carrier is not structural data. (It is
    /// NOT "a handle for live state": a relation's content is a `LogicalQuery`,
    /// which is data. The load-bearing fact is only "constructor-less abstract
    /// sort → native carrier".) The one thing it carries that `Stream` lacks is the
    /// query; everything else (`splitFirst`/`takeN`/`find`/…) is inherited through
    /// `provides LogicalStream`.
    ///
    /// Two payloads:
    /// - `query` — a reflect `LogicalQuery` value (`pattern_query(head_atom)` for
    ///   a bare rule reference; the algebra increments wrap it in
    ///   `conjunction`/`guarded`/`disjunction`/… — the constructors of the same
    ///   ADT). Reaches [`crate::kb::KnowledgeBase::execute_typed_logical_query`] verbatim.
    /// - `columns` — the relation's free variables `(column name, VarId)` in head
    ///   declaration order: the schema `T`'s projection targets. The `VarId`s are
    ///   the fresh globals embedded in `query`'s goal atom, so an answer
    ///   substitution binds exactly them; `materialize_solution` reads each column
    ///   through these ids (1-collapsing to the element for one, `Unit` for zero).
    ///
    /// A `Relation` `provides LogicalStream[T, E]`, so it is consumed through the
    /// ordinary Stream API: `runtime_carrier_sort` maps it to `Relation`, and
    /// `Relation.splitFirst` (a host builtin) runs the query and pumps a
    /// [`crate::eval::stream::StreamSource::MaterializedResolver`] over `columns`.
    /// `Rc` payloads keep `clone` O(1) (an arg-bind / var-read cost).
    ///
    /// - `typed` — 077 S3.5c (question 4 (a)): the goals a typing gave the query, where one
    ///   did. A citation written in a body (`tag3(e)`) is typed where its body is, and its
    ///   goal is handed on with what that typing captured (the requirements it passes), opened
    ///   at the call's values; `project` and `rename` keep the operand's, the goals being the
    ///   same. `None` for a query a combinator assembles at run time (`where`, `join`, `union`,
    ///   `fix`, `negate`): it is typed where it runs, as a written query is, refusals included.
    Relation {
        query: Rc<Value>,
        columns: Rc<[(Symbol, VarId)]>,
        typed: Option<crate::kb::TypedQuery>,
    },
}

/// A hash-consed `TermId` is the universal `Value::Term` carrier (WI-373). Lets
/// the carrier-agnostic rule-assertion entries take `head: impl Into<Value>`
/// while every existing `TermId` caller passes its term unchanged.
impl From<TermId> for Value {
    fn from(t: TermId) -> Self {
        Value::term(t)
    }
}

impl Value {
    /// Construct a `Value::Term` — the universal hash-consed carrier. Also the way
    /// to use the `Term` constructor as a function value (`.map(Value::term)`),
    /// which the struct variant `Value::Term { .. }` cannot be.
    pub fn term(id: TermId) -> Value {
        Value::Term { id }
    }

    /// WI-714 — the normalizing constructor for the `Value::Node` carrier. A
    /// carrier must not redundantly wrap another, so an occurrence that already
    /// IS a value-carrier collapses instead of nesting: `node(Spliced(v)) = v`
    /// (a value wrapped in a node wrapped in a value is just the value), and
    /// `node(Var(x)) = Value::Var(x)` (a bare variable occurrence is a value-level
    /// variable). The carrier algebra then cancels — `Spliced(Node(occ))` and
    /// `node(Spliced(v))` undo each other — so no view or walker ever meets a
    /// doubly-wrapped carrier. Prefer this over a raw `Value::Node(occ)`.
    pub fn node(occ: Rc<NodeOccurrence>) -> Value {
        use crate::kb::node_occurrence::Expr;
        match occ.as_expr() {
            Some(Expr::Spliced(v)) => return v.clone(),
            Some(Expr::Var(var)) => return Value::Var(*var),
            _ => {}
        }
        Value::Node(occ)
    }

    /// WI-1025 — the READ counterpart of [`Self::node`]'s normalization: `self`
    /// with any `Node(Spliced(v))` wrapping cancelled, borrowed, iteratively.
    ///
    /// `Value::node` is the constructor that keeps a carrier from wrapping another,
    /// and its doc says to prefer it over a raw `Value::Node`. In practice **124
    /// sites build the raw form and one uses it**, so a reader that must not be
    /// fooled by a doubly-wrapped carrier cancels here instead of assuming the
    /// producer did. It matters because `occ_head` reads THROUGH a top-level
    /// `Spliced`, so the wrapper presents the INNER value's head while every
    /// by-`Expr` reader sees `Expr::Spliced` and falls through — which is exactly
    /// how a reader pair comes to accept a value it then cannot destructure.
    ///
    /// ITERATIVE, not recursive: this is `pub` and reachable from host code, and a
    /// wrapper chain is data. Every step strips one `Rc<NodeOccurrence>` layer, so
    /// it terminates on any finite occurrence.
    ///
    /// The `Expr::Var` half of `node`'s normalization is deliberately NOT mirrored:
    /// it changes the carrier (`Node → Value::Var`) rather than removing a wrapper,
    /// so it cannot be done by borrowing, and no reader needs it — a var occurrence
    /// and a `Value::Var` already view identically (`ViewHead::Var`).
    pub fn carried(&self) -> &Value {
        use crate::kb::node_occurrence::Expr;
        let mut cur = self;
        while let Value::Node(occ) = cur {
            match occ.as_expr() {
                Some(Expr::Spliced(inner)) => cur = inner,
                _ => break,
            }
        }
        cur
    }

    /// Scalar-leaf equality. Tuples / Entities / Closures / Streams
    /// compare as unequal here. For shape-aware, CARRIER-AGNOSTIC structural
    /// compare on any two `Value`s — including the cross-carrier `Value::Term`
    /// vs `Value::Node`/`Entity` case — use
    /// [`crate::kb::term_view::views_structurally_equal`] (needs `&KnowledgeBase`
    /// to decode a `Value::Term`). WI-486 removed the carrier-blind
    /// `Value::structural_eq` that silently called every cross-carrier pair
    /// unequal; `scalar_eq` survives only as the leaf primitive that comparator
    /// and a few ground-label dedups build on.
    pub fn scalar_eq(&self, other: &Value) -> bool {
        match (self, other) {
            (Value::Int(x), Value::Int(y)) => x == y,
            (Value::BigInt(x), Value::BigInt(y)) => x == y,
            (Value::Float(x), Value::Float(y)) => x == y,
            (Value::Bool(x), Value::Bool(y)) => x == y,
            (Value::Str(x), Value::Str(y)) => x == y,
            (Value::Unit, Value::Unit) => true,
            (Value::Term { id: x, .. }, Value::Term { id: y, .. }) => x == y,
            // WI-109: two value-level logic variables are equal iff they are
            // the same variable (kind + id; `VarId` compares by id only).
            (Value::Var(x), Value::Var(y)) => x == y,
            // Mirrors the `Term` arm above: hash-consing makes `Term::Ref(s)`
            // one id per symbol, so identity IS symbol equality. Without this
            // arm two values naming the SAME symbol compared unequal.
            (Value::SymbolRef(x), Value::SymbolRef(y)) => x == y,
            _ => false,
        }
    }

    /// Equality for a value that views as `ViewHead::Opaque`: its IDENTITY, since
    /// it has no shape to compare. Reached only from
    /// `views_structurally_equal`'s `(Opaque, Opaque)` arm.
    ///
    /// WI-1019 RE-FOUNDED THIS, and the correction is the useful part. It was
    /// introduced as a stopgap for `Value::OpRef`, which MEASURED as not equal to
    /// ITSELF — but that was not a missing equality, it was a missing SHAPE. An
    /// `OpRef` is two symbols and a dictionary, all three already `Value`-carried,
    /// so it now views structurally and never reaches here; likewise a
    /// dictionary, which WI-1045 then made an ordinary `Value::Entity` so it has
    /// no carrier of its own left to compare. Giving them a shape fixed equality
    /// AND the fingerprint at once, where this function could only ever fix the
    /// first — the head stayed payload-free, so two distinct `OpRef`s still
    /// shared one `goal_fingerprint`.
    ///
    /// So this is no longer a second compare path racing the structural one; it is
    /// the law for carriers that genuinely have no shape. Its coarse KEY is not a
    /// disagreement to repair: `is_opaque_free()` is false for such a key, so
    /// `value_fact_dedup_key` degrades to no-dedup rather than merging two rows.
    ///
    /// WHAT THE STOPGAP GOT WRONG BESIDES ITS FRAMING, kept because the shape of
    /// the mistake recurs: it compared two dictionaries with `ha.raw() == hb.raw()`
    /// while the handle's own doc said "Identity is `(arena, raw)`". It dropped the
    /// arena half, so two dictionaries from DIFFERENT interpreter arenas sharing a
    /// raw compared EQUAL — a false positive, the direction that merges facts
    /// (WI-815), and reachable because a fresh interpreter per call is the normal
    /// pattern. Content comparison has no such half to drop, which is one of the
    /// two hazards WI-1045 deleted rather than documented (there is no arena now).
    ///
    /// `FactRef` is the remaining answer and the type case: a row locator spelled
    /// in a private slot index (`RuleId` / `RowKey`) that has no `Value` carrier,
    /// so it is an identity to hold rather than a shape to present (proposal 005).
    /// Everything else stays `false`, INCLUDING against itself. That is not an
    /// endorsement — `Closure` / `Stream` / `Substitution` / `Map` are UNEXAMINED,
    /// and `Cell`'s content genuinely mutates behind its slot so only its slot
    /// identity could answer. WI-1019 measured what it changed and did not widen
    /// past it.
    pub fn opaque_carrier_eq(&self, other: &Value) -> bool {
        match (self, other) {
            (Value::FactRef(a), Value::FactRef(b)) => a.locates_same_row(b),
            _ => false,
        }
    }

    /// The native scalar carrier for a `Literal` — THE owner of that mapping.
    ///
    /// Total, and deliberately so: every `Literal` variant has an unboxed `Value`
    /// twin, which is what lets a `Const` head be folded to a value without asking
    /// whether it can be. `eval::Interpreter::literal_to_value` and
    /// `KnowledgeBase::fold_literals` both read it here rather than re-listing
    /// the five arms — a second copy is how the two would drift. (NOT `reify_value`,
    /// which deliberately has no `Const` fold: it is shared with the ACCEPT side and
    /// its own site argues at length that it must not have one.)
    pub fn from_literal(lit: crate::kb::term::Literal) -> Value {
        use crate::kb::term::Literal;
        match lit {
            Literal::Int(n) => Value::Int(n),
            Literal::Float(f) => Value::Float(f.into_inner()),
            Literal::Bool(b) => Value::Bool(b),
            Literal::String(s) => Value::Str(s),
            Literal::BigInt(n) => Value::BigInt(n),
        }
    }

    /// Unwrap the hash-consed `Value::Term` variant, panicking LOUDLY on any
    /// other carrier. WI-477: this replaces the old silent `as_term() ->
    /// Option<TermId>`, whose `None` on a `Value::Node`/`Entity`/scalar was read
    /// as "no term" and silently dropped the carrier (the binding-erasure class).
    /// Use this ONLY where a `Term` carrier is *guaranteed* (a branch already
    /// narrowed by `matches!(v, Value::Term(_))`, a fact head known hash-consed)
    /// or genuinely DEMANDED (a term-only boundary that cannot proceed otherwise)
    /// — so a stray non-`Term` is a bug that fails loud, never a silent skip. A
    /// caller that legitimately handles a non-`Term` carrier narrows explicitly
    /// (`if let Value::Term(t) = …`) or reads carrier-agnostically via `TermView`.
    pub fn expect_term(&self) -> TermId {
        match self {
            Value::Term { id, .. } => *id,
            other => panic!(
                "expect_term: expected a hash-consed Value::Term, got Value::{}",
                other.type_name(),
            ),
        }
    }

    /// The value a callable of ONE parameter takes from an application, `labels` being the
    /// labels the typer recorded for it where it became a value (kernel-language §4.4). An
    /// application hands its callable `A`'s components POSITIONALLY, so a positional tuple of as
    /// many components is relabelled to them, by position — `take2(get_a)`, `A = (Int64, Int64)`
    /// reaching `t: (a: Int64, b: Int64)`. `Ok(None)`, the value as it is, for a name-keyed tuple:
    /// the value of a type parameter's instance, handed as it is and typed with its own labels,
    /// which the callable reads it by. `Err`, naming what came, for a value that is no tuple and
    /// a positional tuple of another width: the application was typed at `labels`, so either is
    /// a broken hand-off, not a value to pass on.
    pub fn at_tuple_labels(
        &self,
        kb: &crate::kb::KnowledgeBase,
        labels: &[Symbol],
    ) -> Result<Option<Value>, String> {
        let Some(components) = self.tuple_components(kb) else {
            return Err(format!("{}, which is no tuple", self.type_name()));
        };
        if components.is_name_keyed() || labels.is_empty() {
            return Ok(None);
        }
        if components.len() != labels.len() {
            return Err(format!(
                "a tuple of {} components where {} were typed",
                components.len(),
                labels.len()
            ));
        }
        let values: Vec<Value> = components.iter().cloned().collect();
        Ok(Some(if TupleComponents::labels_are_positional(kb, labels) {
            Value::Tuple {
                pos: values.into(),
                named: Rc::from(Vec::new()),
            }
        } else {
            Value::Tuple {
                pos: Rc::from(Vec::new()),
                named: labels.iter().copied().zip(values).collect::<Vec<_>>().into(),
            }
        }))
    }

    /// WI-787: a tuple's components in SOURCE order, or `None` when this value is not
    /// a tuple ON ANY CARRIER (see "one read for every carrier" below). THE owning
    /// reader for the `pos ++ named` invariant — read a tuple's components through
    /// this, never off one half.
    ///
    /// `classify_ctor_arg` (eval/eval.rs) owns the SPLIT and documents why `pos`
    /// is always a source-order PREFIX and `named` the remainder in order; this
    /// is the reader side of that invariant. Reading one half alone silently
    /// sees a DIFFERENT tuple than was written — a name-keyed tuple presents as
    /// ZERO components to a `pos` reader. That is one bug twice over: WI-785 in
    /// `match_tuple_pattern`, WI-787 in `spread_eta_args`, where it made an
    /// OPERATION and a LAMBDA stop being interchangeable as function values.
    ///
    /// Positional ORDER is the whole content of the correspondence — a named
    /// tuple is an ORDERED PRODUCT, exempted from
    /// `canonicalize_record_named_args` because "source order IS its identity" —
    /// so a consumer that reorders these components is wrong even though it
    /// reads all of them.
    ///
    /// ## Why the two halves stay PUBLIC
    ///
    /// The obvious hardening — make `pos`/`named` private so every half-reader
    /// becomes a COMPILE ERROR — was considered and REFUSED, because legitimate
    /// half-readers exist and it would false-positive on all of them:
    /// `TermView for Value` (kb/term_view.rs) reads `pos` by INDEX in `pos_arg`
    /// and `named` by SYMBOL in `named_arg` / `named_keys`, which is the trait's
    /// contract — it mirrors `Term::Fn { pos_args, named_args }` and must keep
    /// the halves apart. `field_access` (eval/builtins.rs) reads BOTH but
    /// through different access paths (`named` by short name, `pos` by
    /// `positional_label_index`), so a flat component iterator cannot serve it
    /// either. Those reads are SANCTIONED; do not re-litigate them as bugs.
    ///
    /// What is left unenforced is therefore only future readers, which is what
    /// this accessor exists to reach — the invariant was documented in three doc
    /// blocks across two files and the prose demonstrably did not reach a reader
    /// 900 lines away in the same file.
    ///
    /// ## Why this does NOT generalize to `Value::Entity`
    ///
    /// `Entity` has the identical two-half LAYOUT but not the identical
    /// invariant: `finish_constructor` canonicalizes an entity's `named` into
    /// DECLARED FIELD order, while a tuple is exempted from that canonicalization
    /// precisely so its SOURCE order survives. `pos ++ named` therefore means
    /// source order for a `Tuple` and canonical order for an `Entity`, and one
    /// shared accessor would be a single iterator silently meaning two different
    /// things — exporting a source-order guarantee to a carrier that does not
    /// have it. `constructor_sub_values` (eval/pattern.rs) stays separate for
    /// this reason.
    ///
    /// ## ONE READ FOR EVERY CARRIER (WI-20260904-QQPQ2)
    ///
    /// A tuple does not only arrive as a `Value::Tuple`. A rule body hands its
    /// operands to the SLD→eval bridge on the carrier the resolver proved them on
    /// (`bridge_op_to_eval`, kb/resolve.rs), so a written `(a: 1, b: 2)` reaches a
    /// bridged operation as a `Value::Node` occurrence — and a fact-matched one as a
    /// `Value::Term`. This used to answer `None` for both, which is not "not a
    /// tuple": every tuple DESTRUCTURING in a bridged body failed. FOUR spellings,
    /// measured — a multi-binder lambda's parameter list, `match p case (x, y)`,
    /// `let (x, y) = p`, and the positional twin of the last two — each raised
    /// `MatchFailed`, which the bridge residualizes, so the enclosing rule FLOUNDERED
    /// where its operation-body twin answers.
    ///
    /// This is `constructor_sub_values`' repair (WI-20260827-3ZNBC) on the sibling
    /// reader: read the components through [`TermView`], so the arm serves every
    /// carrier instead of one. Kept behind ONE accessor rather than fixed at
    /// `match_tuple_pattern` alone, because [`TupleComponents::by_label_index`] is
    /// documented as the one rule two readers must agree on, and a per-site fallback
    /// would leave the NEXT reader with the `Value::Tuple`-only answer.
    ///
    /// `spread_eta_args` — the OTHER reader — is fixed by the same edit and DRIVEN, but
    /// its fixture had to route around a second defect to reach it: an operation NAME in
    /// a rule-body function slot is not callable at all (WI-20260904-833DK), so the
    /// obvious `apply2(sum2op, (a: 1, b: 2))` dies `UnknownOperation` before any argument
    /// is read. The row that does drive it mints the `OpRef` in an OPERATION body and
    /// threads the BRIDGED tuple in as a parameter —
    /// `wi_qqpq2_tuple_carrier_test::an_op_ref_spreads_a_bridged_tuple_and_keeps_its_labels`.
    ///
    /// THE NON-NATIVE CARRIER IS NORMALIZED INTO THE NATIVE LAYOUT, not merely
    /// forwarded, and the difference is measurable: a positional `(1, 2)` is
    /// `Tuple { pos: [1, 2], named: [] }` natively, while its occurrence twin is
    /// all-named with the synthetic `_1`/`_2` labels (`convert.rs`'s `TupleLiteral`
    /// build; the parser refuses a MIXED literal, so exactly one half is ever
    /// populated). Forwarding that as-is would make the two carriers disagree about
    /// [`TupleComponents::is_name_keyed`], which gates the by-label arm — so the `_N`
    /// half is put back where the native carrier holds it, through
    /// [`TupleComponents::labels_are_positional`], WI-790's owner of "these labels say
    /// positional tuple".
    pub fn tuple_components<'a>(
        &'a self,
        kb: &crate::kb::KnowledgeBase,
    ) -> Option<TupleComponents<'a>> {
        // The same carrier-algebra cancellation `constructor_sub_values` applies
        // (WI-1025), and here it is load-bearing rather than defensive: `occ_head`
        // reads THROUGH a top-level `Spliced` while `occ_named_keys` does not, so a
        // wrapped tuple occurrence would announce N named components and then hand
        // back an EMPTY key list — a head and a child walk disagreeing, which is a
        // short component list and not a refusal.
        match self.carried() {
            Value::Tuple { pos, named } => Some(TupleComponents {
                pos: Cow::Borrowed(pos),
                named: Cow::Borrowed(named),
            }),
            other => tuple_components_from_view(kb, other),
        }
    }

    pub fn type_name(&self) -> &'static str {
        match self {
            Value::Int(_) => "Int64",
            Value::BigInt(_) => "BigInt",
            Value::Float(_) => "Float",
            Value::Bool(_) => "Bool",
            Value::Str(_) => "String",
            Value::Unit => "Unit",
            Value::Tuple { .. } => "Tuple",
            Value::Entity { .. } => "Entity",
            Value::Closure(_) => "Closure",
            Value::OpRef { .. } => "OpRef",
            Value::Stream(_) => "Stream",
            Value::Substitution(_) => "Substitution",
            Value::Map(_) => "Map",
            Value::Cell(_) => "Cell",
            Value::Kb(_) => "KB",
            Value::FactRef(_) => "FactRef",
            Value::Term { .. } => "Term",
            Value::Node(_) => "Node",
            Value::Var(_) => "Var",
            Value::SymbolRef(_) => "SymbolRef",
            Value::Relation { .. } => "Relation",
        }
    }
}

/// WI-787: a borrowed view of a tuple's components as ONE sequence in source
/// order, handed out by [`Value::tuple_components`].
///
/// A handle rather than a bare iterator so the COUNT and the WALK come off the
/// same value. Every consumer tests arity before walking, and `Chain` is not an
/// `ExactSizeIterator`; handing back a bare chain would force a second accessor
/// for the count, and with it a second match on the value plus an unreachable
/// `expect` at each call site. Here [`TupleComponents::len`] is O(1) — the two
/// halves know their own lengths — and cannot be asked about a different value
/// than the one being walked.
pub struct TupleComponents<'a> {
    /// `Cow` because the components do not always LIVE in a `Value::Tuple`: a
    /// bridged rule-body operand carries its tuple as a `Value::Node` occurrence
    /// (or a `Value::Term`), whose components have to be read out through
    /// [`TermView`] and therefore owned. The native carrier still borrows and
    /// allocates nothing — see [`Value::tuple_components`].
    pos: Cow<'a, [Value]>,
    named: Cow<'a, [(Symbol, Value)]>,
}

/// [`Value::tuple_components`] for a tuple that is NOT a `Value::Tuple` — the
/// occurrence / term carriers a rule body's operands ride on.
///
/// Gated on the functor DENOTING `TupleLiteral` through [`dt::is`], the shared owner
/// of "does this name that desugar target" — the three carrier spellings (the
/// converter's marked address, a resolved KB symbol's qualified name, a hand-written
/// short name) are exactly what that function exists to collapse.
fn tuple_components_from_view<'a>(
    kb: &crate::kb::KnowledgeBase,
    value: &Value,
) -> Option<TupleComponents<'a>> {
    use crate::kb::term_view::{TermView, ViewHead};
    use crate::parse::desugar_target as dt;

    let ViewHead::Functor {
        functor: f,
        pos_arity,
        ..
    } = value.head(kb)
    else {
        return None;
    };
    if !dt::is(kb.qualified_name_of(f), dt::TUPLE_LITERAL) {
        return None;
    }

    let mut pos: Vec<Value> = Vec::with_capacity(pos_arity);
    for i in 0..pos_arity {
        // A slot BELOW the arity the head announced that does not read back is a
        // broken view, not an absent component — loud in debug, and NOT a tuple
        // rather than a silently SHORT component list, which would slide every
        // later component down one slot. Same stance as `constructor_sub_values`.
        let Some(arg) = value.pos_arg(kb, i) else {
            debug_assert!(
                false,
                "tuple_components_from_view: head announced {pos_arity} positional \
                 components but slot {i} does not read back",
            );
            return None;
        };
        pos.push(arg.to_value());
    }
    let keys = value.named_keys(kb);
    let mut named: Vec<(Symbol, Value)> = Vec::with_capacity(keys.len());
    for k in keys {
        // THE SAME STANCE AS THE POSITIONAL LOOP, and it did not have it at first —
        // `/code-review` caught the asymmetry. A key the view itself just handed over
        // that does not read back is a broken view, and answering `None` here would
        // mean "not a tuple", which reaches `match_tuple_pattern` as a DECLINED match
        // → `MatchFailed` → residualize: the exact failure this function exists to
        // remove, re-introduced quietly for a `named_keys` / `named_arg` disagreement.
        let Some(arg) = value.named_arg(kb, k) else {
            debug_assert!(
                false,
                "tuple_components_from_view: `named_keys` yielded {} but `named_arg` \
                 does not read it back",
                kb.local_name_of(k),
            );
            return None;
        };
        named.push((k, arg.to_value()));
    }

    // THE SYNTHETIC `_N` COMPONENTS GO BACK TO `pos`, so this carrier answers
    // `is_name_keyed` — and hands `iter()` its components in SOURCE order — the way the
    // native one does. The occurrence twin of `(1, 2)` is ALL-NAMED with `_1`/`_2`
    // labels (convert.rs's `TupleLiteral` build), while `finish_constructor` puts the
    // positionally-supplied components in `pos`; forwarding the view's halves unchanged
    // makes the two carriers disagree about which arm `match_tuple_pattern` takes.
    //
    // `labels_are_positional` is WI-790's owner of "these labels say positional tuple",
    // and it is asked about the LEADING RUN of `_N` labels, indexed where they actually
    // stand. `(1, b: 2)` — which arrives all-named as `[(_1, 1), (b, 2)]` — reconstructs
    // as `pos: [1], named: [(b, 2)]`, exactly what the native carrier holds, and a
    // user-written `(_2: x, _1: y)` stays name-keyed because the owner refuses an `_N`
    // that is not the synthetic name for its own index.
    //
    // IT WAS ASKED ABOUT THE FILTERED SUBSEQUENCE, AND THAT WAS A REORDERING BUG —
    // /code-review found it and DROVE it, against a comment here that called the shape
    // undrivable. Filtering renumbers: a `_1` written at slot 1 becomes index 0 of the
    // subsequence, passes the owner's test, and is promoted into `pos` — so `iter()`
    // yields it FIRST. `(x: 1, _1: 2)` destructured as `2 - 1` on this carrier and
    // `1 - 2` on the native one, one program with two answers, which is the disagreement
    // this whole function exists to remove. `_1` there is a USER label (CLAUDE.md: only
    // `_N` at its own index is synthetic), and the undrivable-shape note was about a
    // MIXED positional/named literal, which parse refuses — it said nothing about an
    // all-named literal one of whose labels happens to spell `_N`, and that is ordinary.
    //
    // THE RUN MUST BE A PREFIX, not a set: promoting a scattered `_N` moves it past the
    // user labels written before it. A `_N` after the run is a user label at the wrong
    // index and stays named, which leaves source order intact because `iter()` is
    // `pos ++ named`.
    //
    // A PREFIX PROMOTION BESIDE A USER LABEL CANNOT MAKE THE CARRIERS DISAGREE, and the
    // reason is structural — /code-review raised the shape (`(_1: 1, b: 2)`, where `_1` at
    // index 0 IS the synthetic spelling) and it is refuted rather than merely unmeasured.
    // With a user label still in the list all three questions a consumer asks answer alike
    // after the move: `iter()` is unchanged, since a prefix moved from `named` to `pos`
    // sits at the same place in `pos ++ named`; `is_name_keyed` is `!named.is_empty()` and
    // the user label keeps it TRUE on both carriers, so both take the by-label arm; and
    // `by_label("_1")` resolves to the same `iter()`-order index either way — by NAME out
    // of `named` before the move, by `positional_label_index` out of `pos` after it. The
    // one shape that does empty `named` is an ALL-synthetic list, which is
    // `an_all_synthetic_named_tuple_destructures_alike_on_both_carriers`. Pinned as
    // `a_synthetic_prefix_beside_a_user_label_agrees_on_both_carriers`, which passes on the
    // back-out too and says so: it is a negative control for a hypothesis, not a driver.
    //
    // Normalized through `short_name_of` on both sides, exactly as
    // `by_label_index`'s `_N` arm and `labels_are_positional` do — a label read off a
    // TYPE's field list can arrive qualified, and a reader that normalized one branch
    // and not the other is the inconsistency those two already record.
    let is_synthetic = |k: Symbol| {
        crate::intern::positional_label_index(crate::kb::typing::short_name_of(kb.local_name_of(k)))
            .is_some()
    };
    let keys: Vec<Symbol> = named.iter().map(|(k, _)| *k).collect();
    let synthetic_run = keys.iter().take_while(|k| is_synthetic(**k)).count();
    // BACK-OUT of the prefix rule, for whoever re-measures it: replace the two lines above
    // with a `.filter(is_synthetic)` collect and index the loop on `is_synthetic(k)` rather
    // than on `i < synthetic_run`. `a_user_written_underscore_label_is_not_promoted_and_
    // both_carriers_agree` then fails with the rule side answering 1 and the operation side
    // -1; its renamed-label control stays green.
    // `labels_are_positional` answers `false` for an empty slice, so a list that opens
    // with a user label declines here rather than needing its own guard.
    if pos.is_empty() && TupleComponents::labels_are_positional(kb, &keys[..synthetic_run]) {
        let mut promoted: Vec<Value> = Vec::with_capacity(synthetic_run);
        let mut rest: Vec<(Symbol, Value)> = Vec::new();
        for (i, (k, v)) in named.into_iter().enumerate() {
            if i < synthetic_run {
                promoted.push(v);
            } else {
                rest.push((k, v));
            }
        }
        return Some(TupleComponents {
            pos: Cow::Owned(promoted),
            named: Cow::Owned(rest),
        });
    }
    Some(TupleComponents {
        pos: Cow::Owned(pos),
        named: Cow::Owned(named),
    })
}

impl<'a> TupleComponents<'a> {
    /// How many components the tuple has, counting BOTH halves.
    pub fn len(&self) -> usize {
        self.pos.len() + self.named.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The components in SOURCE order — `pos` then `named`, per the invariant
    /// on [`Value::tuple_components`]. Allocation-free.
    pub fn iter(&self) -> impl Iterator<Item = &Value> {
        self.pos.iter().chain(self.named.iter().map(|(_, v)| v))
    }

    /// WI-803: does this tuple carry component NAMES at all?
    ///
    /// A tuple populates exactly one of its two halves (WI-786), so this splits the
    /// carrier cleanly: a NAME-keyed tuple can be read by label, a POSITIONAL one
    /// cannot — it has no names, and its slot order is the whole of what it says.
    /// That makes it the gate on the by-label destructuring arm.
    ///
    /// A positional carrier is not a degraded named one; reading it by slot is
    /// exact, not a fallback. It is also how a SPREAD call arrives: applying a
    /// two-binder closure as `f(3, 10)` gathers the arguments into
    /// `Tuple { pos: [3, 10], named: [] }` (`gather_closure_arg`) while the
    /// expected type is the named `(acc: Acc, x: Elem)` — so the labels are real
    /// and there is still nothing to key on. That shape is the COMMON one
    /// (`foldLeft` and every other two-binder callback), which makes this the arm
    /// most destructuring executions take, not a corner; a by-label read of it
    /// raised `MatchFailed` on every such program until this gate was added.
    ///
    /// THE INVARIANT THIS RESTS ON, stated because the arm is selected silently: a
    /// positional carrier reaching a LABELLED pattern always holds its components
    /// in the expected type's DECLARED order. It holds because the typer hands every
    /// application of a function value ONE tuple in `A`'s order — a named argument
    /// (`f(b: 10, a: 3)`) is placed at the component it names
    /// (`gather_args_into_tuple`, kernel-language §4.4) — and a host call's
    /// `gather_closure_arg` preserves the order it was given.
    ///
    /// WI-1087: the OPERATION-spelling side no longer rests on it. `spread_eta_args`
    /// used to share this dependency and now spreads through the labels the eta site
    /// attached (`Value::OpRef::spread_labels`), so a permuted value reaches the right
    /// parameter by name rather than by an order the carrier happened to hold. This
    /// arm keeps the dependency; the two spellings are no longer symmetric in it.
    pub fn is_name_keyed(&self) -> bool {
        !self.named.is_empty()
    }

    /// WI-803: the component a LABEL names, or `None` when the tuple has no such
    /// component. THE one rule for reading a tuple by name, shared by the two
    /// readers that must agree on it — `field_access` (`t.x`, eval/builtins.rs)
    /// and `match_tuple_pattern`'s by-label arm (eval/pattern.rs), which since
    /// WI-803 destructures by label rather than by slot.
    ///
    /// They MUST agree, and the codebase has already paid twice for two walks over
    /// one tuple diverging: WI-800 found the typer's expected-type threading and
    /// the conformance relation picking different components, and WI-805 found the
    /// relation and `field_access` doing the same on a duplicate label. A
    /// destructuring reader that resolved labels its own way would be the third.
    ///
    /// The rule, in the order `field_access` established:
    ///  1. scan `named` by SHORT name and take the FIRST match — short name, not
    ///     symbol identity, because a component's Symbol may carry a qualified path
    ///     the label does not;
    ///  2. otherwise read the synthetic `_N` convention through its owner
    ///     (`positional_label_index`, WI-790), which maps 1-based `_N` to `pos[N-1]`
    ///     and refuses `_0` / `_01` as USER labels — those are reachable only by (1).
    ///
    /// Both sides are normalized through `short_name_of`, the WI-672 owner of the
    /// one place short-name matching legitimately survives. Normalizing only the
    /// COMPONENT side (as this first did) is a half-rule: `match_tuple_pattern`
    /// hands over a label read off a TYPE's field list, and those symbols can
    /// arrive qualified — `project_type_component` compares the very same
    /// `named_tuple_fields` symbols with `same_label` rather than `==`, which is
    /// only necessary if they can. A qualified label would then have matched
    /// nothing and raised `MatchFailed` on a correct program.
    ///
    /// Step 2 cannot compete with step 1 for the same tuple, per the one-half
    /// invariant stated on [`Self::is_name_keyed`].
    pub fn by_label(&self, kb: &crate::kb::KnowledgeBase, label: &str) -> Option<&Value> {
        self.by_label_index(kb, label)
            .and_then(|i| self.component_at(i))
    }

    /// [`Self::by_label`]'s answer as a component INDEX, in [`Self::iter`] order
    /// (`pos` then `named`) — the owner of the rule, with `by_label` its
    /// value-returning face.
    ///
    /// The index exists because a caller resolving SEVERAL labels against one
    /// tuple has to know whether two of them landed on the SAME component, and a
    /// returned `&Value` cannot answer that. `match_tuple_pattern` needs exactly
    /// that: two binders served the same component is a match that binds one
    /// component twice and never reads another, which is a wrong answer rather
    /// than a failed match. Two labels can collide either by being equal or — since
    /// step 1 compares SHORT names — by being distinct qualified names sharing a
    /// last segment, and an index catches both without the caller re-deriving the
    /// comparison.
    pub fn by_label_index(&self, kb: &crate::kb::KnowledgeBase, label: &str) -> Option<usize> {
        let want = crate::kb::typing::short_name_of(label);
        for (i, (sym, _)) in self.named.iter().enumerate() {
            if crate::kb::typing::short_name_of(kb.local_name_of(*sym)) == want {
                return Some(self.pos.len() + i);
            }
        }
        // `want`, NOT the raw label. The doc above justifies normalizing because a
        // label read off a TYPE's field list can arrive qualified — and if that is
        // true it is true of a POSITIONAL tuple's `_N` fields too, so reading the
        // raw label here would normalize one branch and not the other and fail to
        // resolve `ns._1`. Asserting the premise on one branch while relying on its
        // negation on the other is the inconsistency this had.
        crate::intern::positional_label_index(want).filter(|i| *i < self.pos.len())
    }

    /// The component at an [`Self::iter`]-order index — the inverse of
    /// [`Self::by_label_index`], over the same `pos ++ named` sequence.
    pub fn component_at(&self, flat: usize) -> Option<&Value> {
        match self.pos.get(flat) {
            Some(v) => Some(v),
            None => self.named.get(flat - self.pos.len()).map(|(_, v)| v),
        }
    }

    /// WI-803: are these labels the SYNTHETIC `_1.._n` convention — i.e. does the
    /// expected type say "positional tuple"?
    ///
    /// Read through [`is_positional_label_at`](crate::intern::is_positional_label_at),
    /// WI-790's owner, which requires each label to be the synthetic name for ITS
    /// OWN index — so a USER label like `_0`, `_01`, or a `_2` written first is not
    /// one, and a genuinely name-keyed type is never mistaken for a positional one.
    ///
    /// This gates OUT the by-label arm, because for a positional type a label
    /// carries no information a slot does not: `_i` MEANS slot `i`. Reading such a
    /// type by label is not merely redundant, it FAILS whenever the value is
    /// name-keyed — the named scan finds no component called `_1`, and the `_N`
    /// fallback indexes a `pos` half that a name-keyed carrier leaves empty. The
    /// combination is reachable: a relation ROW is built all-named (see
    /// `spread_eta_args`, eval/eval.rs), so a row destructured against a positional
    /// tuple type has a name-keyed value and synthetic labels at once, and by-label
    /// would raise `MatchFailed` where reading in source order succeeds.
    pub fn labels_are_positional(kb: &crate::kb::KnowledgeBase, labels: &[Symbol]) -> bool {
        !labels.is_empty()
            && labels.iter().enumerate().all(|(i, l)| {
                crate::intern::is_positional_label_at(
                    crate::kb::typing::short_name_of(kb.local_name_of(*l)),
                    i,
                )
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kb::term_view::TermView;

    #[test]
    fn scalars_unboxed() {
        let kb = crate::kb::KnowledgeBase::new();
        assert_eq!(Value::Int(42).literal_int64(&kb), Some(42));
        assert_eq!(Value::Bool(true).literal_bool(&kb), Some(true));
        assert_eq!(Value::Int(1).type_name(), "Int64");
    }

    #[test]
    fn tuple_builds() {
        let t = Value::Tuple {
            pos: vec![Value::Int(1), Value::Int(2)].into(),
            named: Vec::new().into(),
        };
        match t {
            Value::Tuple { pos, .. } => assert_eq!(pos.len(), 2),
            _ => panic!(),
        }
    }

    // WI-109: value-level logic variables.
    mod var {
        use super::*;
        use crate::intern::Symbol;
        use crate::kb::term::VarId;

        fn global(id: u32, name: u32) -> Value {
            Value::Var(Var::Global(VarId::new(id, Symbol::from_raw(name))))
        }

        #[test]
        fn type_name_is_var() {
            assert_eq!(global(0, 0).type_name(), "Var");
            assert_eq!(Value::Var(Var::DeBruijn(0)).type_name(), "Var");
        }

        // WI-486: `Value::structural_eq` was removed; structural compare now
        // routes through the carrier-aware `views_structurally_equal` (an empty
        // KB suffices — var values carry no `Value::Term` to decode).
        use crate::kb::term_view::views_structurally_equal;
        use crate::kb::KnowledgeBase;

        #[test]
        fn same_var_is_equal_name_irrelevant() {
            let kb = KnowledgeBase::new();
            // VarId compares by id only — display name is irrelevant.
            assert!(views_structurally_equal(&kb, &global(7, 1), &global(7, 2)));
            assert!(global(7, 1).scalar_eq(&global(7, 1)));
        }

        #[test]
        fn distinct_vars_and_kinds_differ() {
            let kb = KnowledgeBase::new();
            assert!(!views_structurally_equal(&kb, &global(1, 0), &global(2, 0)));
            // Same numeric payload, different kind ⇒ not equal.
            assert!(!views_structurally_equal(
                &kb,
                &global(0, 0),
                &Value::Var(Var::DeBruijn(0))
            ));
            assert!(views_structurally_equal(
                &kb,
                &Value::Var(Var::DeBruijn(3)),
                &Value::Var(Var::DeBruijn(3))
            ));
        }

        #[test]
        fn var_not_equal_to_non_var() {
            let kb = KnowledgeBase::new();
            assert!(!views_structurally_equal(
                &kb,
                &global(0, 0),
                &Value::Int(0)
            ));
            assert!(!views_structurally_equal(
                &kb,
                &Value::Int(0),
                &global(0, 0)
            ));
        }
    }

    /// WI-803 — the by-label tuple reader, tested at the reader rather than
    /// end-to-end.
    ///
    /// These pin two guards that a /code-review of the first cut found, and that
    /// NO source-level program in this workspace can currently drive: the
    /// end-to-end fixtures written for them were control-run with each guard
    /// removed and PASSED, i.e. they were blind. Rather than ship a test that
    /// asserts nothing, the mechanism is exercised directly here — a tuple carrier
    /// and a label list, built by hand into the shapes the guards exist for.
    ///
    /// Both guards are therefore DEFENSIVE. That is stated, not hidden: the reader
    /// must not depend on a caller never handing it these shapes, because the
    /// carrier/label combinations are legal and the barriers that keep them out of
    /// today's programs are incidental (see `is_name_keyed`' invariant note).
    mod wi803_by_label_reader {
        use super::*;
        use crate::kb::KnowledgeBase;

        fn named_tuple(kb: &mut KnowledgeBase, fields: &[(&str, i64)]) -> Value {
            Value::Tuple {
                pos: Vec::new().into(),
                named: fields
                    .iter()
                    .map(|(n, v)| (kb.intern(n), Value::Int(*v)))
                    .collect::<Vec<_>>()
                    .into(),
            }
        }

        fn positional_tuple(vals: &[i64]) -> Value {
            Value::Tuple {
                pos: vals
                    .iter()
                    .map(|v| Value::Int(*v))
                    .collect::<Vec<_>>()
                    .into(),
                named: Vec::new().into(),
            }
        }

        /// A QUALIFIED synthetic label resolves against a positional tuple.
        ///
        /// `by_label` normalizes the component side to a short name because a label
        /// read off a TYPE's field list can arrive qualified. If that premise holds
        /// it holds for a positional tuple's `_N` fields too — so the `_N` branch
        /// must normalize as well. It first did not, and `ns._1` resolved to
        /// nothing while `ns.a` resolved fine: one branch asserting the premise and
        /// the other relying on its negation.
        #[test]
        fn qualified_positional_label_resolves_like_a_qualified_named_one() {
            let mut kb = KnowledgeBase::new();
            let t = positional_tuple(&[3, 10]);
            let c = t.tuple_components(&kb).expect("tuple");
            assert!(matches!(c.by_label(&kb, "_1"), Some(Value::Int(3))));
            assert!(
                matches!(c.by_label(&kb, "ns._1"), Some(Value::Int(3))),
                "a qualified `_N` must normalize to its short name, as the named scan does",
            );
            // Out of range stays None rather than falling through into `named`.
            assert!(c.by_label(&kb, "_5").is_none());
            let _ = &mut kb;
        }

        /// Synthetic labels cannot be resolved against a NAME-keyed carrier — which
        /// is why `labels_are_positional` gates the by-label arm OFF for them.
        ///
        /// Without that gate a positional tuple TYPE (whose fields ARE `_1.._n`)
        /// meeting a name-keyed value sends every label through a reader that finds
        /// no component called `_1` and then indexes an empty `pos` half, so the
        /// match fails where reading in source order succeeds. An all-named
        /// relation ROW is the shape that makes this reachable in principle.
        #[test]
        fn synthetic_labels_do_not_resolve_against_a_name_keyed_carrier() {
            let mut kb = KnowledgeBase::new();
            let t = named_tuple(&mut kb, &[("x", 1), ("y", 2)]);
            let c = t.tuple_components(&kb).expect("tuple");
            assert!(
                c.by_label(&kb, "_1").is_none(),
                "no component is called `_1` and `pos` is empty — this is exactly \
                 why the matcher must not route synthetic labels here",
            );
            let synthetic: Vec<Symbol> = ["_1", "_2"].iter().map(|n| kb.intern(n)).collect();
            assert!(TupleComponents::labels_are_positional(&kb, &synthetic));
        }

        /// `labels_are_positional` must recognize only the SYNTHETIC convention, or
        /// it would switch a genuinely name-keyed type onto the slot reader and
        /// reintroduce WI-788.
        #[test]
        fn only_synthetic_labels_count_as_positional() {
            let mut kb = KnowledgeBase::new();
            let named: Vec<Symbol> = ["a", "b"].iter().map(|n| kb.intern(n)).collect();
            assert!(!TupleComponents::labels_are_positional(&kb, &named));
            // `_2` written FIRST is a USER label (WI-790), not slot 2's synthetic name.
            let out_of_place: Vec<Symbol> = ["_2", "_1"].iter().map(|n| kb.intern(n)).collect();
            assert!(!TupleComponents::labels_are_positional(&kb, &out_of_place));
            // An empty list is not "positional" — it means the typer resolved nothing.
            assert!(!TupleComponents::labels_are_positional(&kb, &[]));
        }

        /// Two labels that collide land on the SAME index, which is what lets
        /// `match_tuple_pattern` refuse a double cover.
        #[test]
        fn colliding_labels_report_the_same_index() {
            let mut kb = KnowledgeBase::new();
            let t = named_tuple(&mut kb, &[("a", 1), ("b", 2)]);
            let c = t.tuple_components(&kb).expect("tuple");
            assert_eq!(c.by_label_index(&kb, "a"), c.by_label_index(&kb, "ns.a"));
            assert_ne!(c.by_label_index(&kb, "a"), c.by_label_index(&kb, "b"));
        }
    }
}
