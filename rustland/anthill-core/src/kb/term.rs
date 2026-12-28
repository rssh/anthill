/// Hash-consed term store with reference counting.
///
/// Terms are immutable. Structurally identical terms share the same `TermId`.
/// Reference counting cascades to subterms on release.
///
/// See: docs/stage0/rust-term-store-design.md §3.3, §4
use std::collections::HashMap;
use std::hash::{Hash, Hasher};

use ordered_float::OrderedFloat;
use smallvec::SmallVec;

use crate::intern::Symbol;

// ── Handles ─────────────────────────────────────────────────────

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TermId(u32);

impl TermId {
    pub fn index(self) -> usize {
        self.0 as usize
    }

    /// For a unit test that needs an id no store issued. Outside tests a `TermId` comes
    /// from the [`TermStore`] alone, as a parse id comes from the parse store alone.
    #[cfg(test)]
    pub(crate) fn from_raw(raw: u32) -> Self {
        TermId(raw)
    }

    pub fn raw(self) -> u32 {
        self.0
    }
}

/// Unique identity of a logic variable.
///
/// Within a single rule, all occurrences of `?x` share one `VarId`.
/// Across rules (or rule instantiations during deduction), `?x` gets a
/// fresh `VarId` each time — this is the standard "standardize apart" step.
///
/// The human-readable `name` is carried for debug/display purposes only;
/// `Eq` and `Hash` compare only the `id`, so two VarIds with the same
/// index but different names are considered equal (which can't happen in
/// practice since ids are unique).
#[derive(Clone, Copy, Debug)]
pub struct VarId {
    id: u32,
    name: Symbol,
}

impl VarId {
    pub fn new(id: u32, name: Symbol) -> Self {
        VarId { id, name }
    }

    pub fn raw(self) -> u32 {
        self.id
    }

    pub fn name(self) -> Symbol {
        self.name
    }
}

impl PartialEq for VarId {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for VarId {}

impl Hash for VarId {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

/// Is `name` the name of an ANONYMOUS variable — one written `?`, which names nothing and
/// ties nothing? The parser names it `_`; `?` and `?_` are the spellings a minted unknown
/// carries. One test for the loader, which reads a parsed variable's name, and the typer
/// (`anonymous_var_name`), which reads a KB variable's.
pub(crate) fn is_anonymous_var_spelling(name: &str) -> bool {
    matches!(name, "_" | "?" | "?_")
}

/// Variable representation: a de Bruijn index (stored terms),
/// a global id (during resolution), or a rigid id (introduced when
/// opening a `forall_impl` binder).
#[derive(Clone, Copy, Debug)]
pub enum Var {
    /// De Bruijn index — canonical representation in stored terms.
    /// Index 0 = bound by innermost enclosing binder.
    DeBruijn(u32),
    /// Global variable id — used during resolution after opening binders.
    /// "Flex" in λProlog terminology: freely unifiable with any term.
    Global(VarId),
    /// Rigid variable — introduced as a fresh witness when discharging
    /// a `forall_impl` body goal (proposal 025 §Auto-generated induction
    /// rules; WI-108). Unifies only with another `Rigid` carrying the same
    /// `VarId`; never with a flex or a concrete term. Equivalent to
    /// "Skolem constant" (resolution literature) or "eigenvariable"
    /// (sequent calculus).
    Rigid(VarId),
}

impl Var {
    pub fn is_debruijn(&self) -> bool {
        matches!(self, Var::DeBruijn(_))
    }

    pub fn is_global(&self) -> bool {
        matches!(self, Var::Global(_))
    }

    pub fn is_rigid(&self) -> bool {
        matches!(self, Var::Rigid(_))
    }

    pub fn as_global(&self) -> Option<VarId> {
        match self {
            Var::Global(vid) => Some(*vid),
            _ => None,
        }
    }

    pub fn as_rigid(&self) -> Option<VarId> {
        match self {
            Var::Rigid(vid) => Some(*vid),
            _ => None,
        }
    }

    pub fn debruijn_index(&self) -> Option<u32> {
        match self {
            Var::DeBruijn(n) => Some(*n),
            _ => None,
        }
    }

    /// Get a VarId for use in substitutions.
    /// For Global / Rigid: returns the VarId directly.
    /// For DeBruijn(n): returns a synthetic VarId with id = u32::MAX - n
    /// (reserved range, won't conflict with fresh vars that count up from 0).
    /// The name is only for display — VarId equality uses id only.
    pub fn as_vid(&self) -> VarId {
        match self {
            Var::Global(vid) => *vid,
            Var::Rigid(vid) => *vid,
            Var::DeBruijn(n) => VarId::new(u32::MAX - n, Symbol::from_raw(0)),
        }
    }

    /// Inverse of [`Var::as_vid`]'s De Bruijn encoding: if `vid` falls in the
    /// reserved synthetic range (`u32::MAX - n` for `n` in `0..arity`, as a
    /// discrim match records a matched De Bruijn position), return the De Bruijn
    /// index `n`; otherwise `None` (a real `Global`/`Rigid` VarId). The single
    /// decode of the `u32::MAX - n` scheme — its one caller
    /// ([`crate::kb::KnowledgeBase::with_fresh_vars`] body-rename) pairs with the encoder
    /// above so they cannot silently desync. (The former second site, the
    /// deleted `apply_eq_rules` / `instantiate_eq_rhs` RHS-rename, is now
    /// `fire_simp_equation`, which binds head vars directly via `match_view` and
    /// no longer uses this synthetic-DeBruijn scheme.) `arity == 0` (no synthetic
    /// vars) yields `None`.
    pub fn synthetic_debruijn_index(vid: VarId, arity: u32) -> Option<usize> {
        if arity > 0 && vid.raw() > u32::MAX - arity - 1 {
            Some((u32::MAX - vid.raw()) as usize)
        } else {
            None
        }
    }
}

impl PartialEq for Var {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Var::DeBruijn(a), Var::DeBruijn(b)) => a == b,
            (Var::Global(a), Var::Global(b)) => a == b,
            (Var::Rigid(a), Var::Rigid(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Var {}

impl Hash for Var {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Var::DeBruijn(n) => {
                0u8.hash(state);
                n.hash(state);
            }
            Var::Global(vid) => {
                1u8.hash(state);
                vid.hash(state);
            }
            Var::Rigid(vid) => {
                2u8.hash(state);
                vid.hash(state);
            }
        }
    }
}

// ── Term ────────────────────────────────────────────────────────

/// A term in the knowledge base. Implements `Eq + Hash` for hash-consing.
///
/// Functor names are a single interned `Symbol` carrying the fully-qualified
/// name (e.g. `"banking.deposit"`).  Two domains that each define `+` produce
/// distinct symbols (`"x.+"` vs `"y.+"`), so domain-scoped identity is
/// resolved before terms enter the store.  Spans live in the parse IR, not here.
///
/// There is no `Infix` variant — infix syntax (`a + b`, `x = y`) is desugared
/// to `Fn` calls (`add(a, b)`, `eq(x, y)`) eagerly in the parser's CST→IR
/// converter, so every downstream consumer sees only `Fn`.
///
/// `I` is the id a child is held by, which names the store the child lives in: the
/// hash-consed [`TermStore`]'s [`TermId`] by default, and the parse store's
/// [`ParseTermId`](crate::parse::ir::ParseTermId) for a parse term
/// ([`ParseTerm`](crate::parse::ir::ParseTerm)). A child read off a parse term is a
/// parse id by its type, so handing it to the other store does not compile.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term<I = TermId> {
    /// Literal constant: string, int, float, bool
    Const(Literal),
    /// Logic variable: `?x`. Uses `Var` representation — either a de Bruijn
    /// index (canonical in stored terms) or a global `VarId` (during resolution).
    Var(Var),
    /// Function application: `f(arg1, arg2, key: arg3)`.
    /// `functor` is the fully-qualified interned name of the function symbol.
    /// Positional args are stored in `pos_args`, named args in `named_args`
    /// (pre-sorted by `Symbol::index()` at construction time).
    Fn {
        functor: Symbol,
        pos_args: SmallVec<[I; 4]>,
        named_args: SmallVec<[(Symbol, I); 2]>,
    },
    /// Reference term: `Ref(name)`
    Ref(Symbol),
    /// Bottom: `⊥`
    Bottom,
    /// Bare identifier — resolves to Ref or Var later
    Ident(Symbol),
    /// WI-271 — parse-only: carries a tagged parse-IR payload
    /// (`ParseAux`) so the let_expr / apply Term::Fn can hold the
    /// annotation / type-args as a child (a `ParseTermId`) rather than via a
    /// side HashMap. Allocated only by the parse pass; the loader
    /// reads and lowers it before any KB-side allocation, so this
    /// variant **never** appears in the KB's hash-consed `TermStore`.
    /// KB-side consumers can `unreachable!()` on encounter.
    ParseAux(Box<crate::parse::ir::ParseAux>),
}

impl<I: Copy> Term<I> {
    /// Immediate child ids of this term.
    pub fn subterms(&self) -> SmallVec<[I; 4]> {
        match self {
            Term::Fn {
                pos_args,
                named_args,
                ..
            } => {
                let mut out: SmallVec<[I; 4]> = pos_args.iter().copied().collect();
                out.extend(named_args.iter().map(|&(_, id)| id));
                out
            }
            Term::Const(_) | Term::Var(_) | Term::Ref(_) | Term::Bottom | Term::Ident(_) => {
                SmallVec::new()
            }
            // Parse-only; never reachable in the KB-side hash-consed
            // store (the loader strips ParseAux before allocation).
            Term::ParseAux(_) => SmallVec::new(),
        }
    }

    /// Total arity (positional + named args). Only meaningful for `Fn` terms.
    pub fn arity(&self) -> usize {
        match self {
            Term::Fn {
                pos_args,
                named_args,
                ..
            } => pos_args.len() + named_args.len(),
            _ => 0,
        }
    }
}

// ── Literal ─────────────────────────────────────────────────────

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Literal {
    String(String),
    Int(i64),
    BigInt(num_bigint::BigInt),
    Float(OrderedFloat<f64>),
    Bool(bool),
}

// ── TermStore (hash-consed, refcounted) ─────────────────────────

pub struct TermStore {
    terms: Vec<Option<Term>>,
    hash_index: HashMap<Term, TermId>,
    refcounts: Vec<u32>,
    free_list: Vec<TermId>,
    /// WI-SPGBP — how many scoped-KB layers are currently applied. Non-zero suspends
    /// freeing entirely; see [`Self::release`] for why that is a soundness requirement.
    /// A COUNT, so nested layers lift the suspension only when the outermost goes.
    pinned: u32,
    /// Beside `terms`: does the term hold a variable at any depth ([`Self::holds_var`])?
    holds_var: Vec<bool>,
}

impl TermStore {
    /// WI-20260904-02ERR's acceptance instrument: how many LIVE `Term::Var(Global)` the
    /// store holds. A per-site inference variable hash-conses with nothing and nothing
    /// releases it, so before that ticket this count grew by one per un-annotated binder
    /// PER LOAD. Counting the kind directly — rather than the store's total length — is
    /// what makes the measurement immune to unrelated vocabulary the program also interns.
    pub fn global_var_count(&self) -> usize {
        self.terms
            .iter()
            .filter(|t| matches!(t, Some(Term::Var(Var::Global(_)))))
            .count()
    }
}

impl TermStore {
    pub fn new() -> Self {
        Self {
            terms: Vec::new(),
            hash_index: HashMap::new(),
            refcounts: Vec::new(),
            free_list: Vec::new(),
            pinned: 0,
            holds_var: Vec::new(),
        }
    }

    /// Does term `id` hold a variable, of any kind, at any depth? Known since the term was
    /// stored, so it costs a read: a walk that looks for a variable to replace, or to chase,
    /// has nothing to do in a term that holds none. A term is a graph, one part held at many
    /// places, and a walk down it takes a part once for each: a provider of a nested type holds
    /// the one beneath it twice at each level.
    pub(crate) fn holds_var(&self, id: TermId) -> bool {
        self.holds_var[id.index()]
    }

    /// WI-SPGBP — suspend freeing for the lifetime of one scoped-KB layer. Paired with
    /// [`Self::unpin`] by `KnowledgeBase::snapshot_scoped` / `restore_scoped`, which are
    /// the only callers and are themselves always paired (the failure path in
    /// `KB.loaded` restores before it raises).
    pub(crate) fn pin(&mut self) {
        self.pinned += 1;
    }

    /// Does a scoped-KB layer hold the store pinned ([`Self::pin`])? While one does, what is
    /// written to the KB is the layer's, and its discard takes it back.
    pub(crate) fn is_pinned(&self) -> bool {
        self.pinned > 0
    }

    /// WI-20261009-D0SD4 — an independent copy, for
    /// [`crate::kb::KnowledgeBase::deep_clone`]. NOT `Clone`, because one state must
    /// not be copied: `None` while a scoped-KB layer holds the store pinned. The
    /// snapshot that discards that layer is the interpreter's, so a copy would stay
    /// frozen for good. (And a `Clone` here would let `kb/layer.rs` list `terms` among
    /// its scoped fields, which it must never do.)
    pub(crate) fn duplicate(&self) -> Option<TermStore> {
        use crate::kb::deep_clone::plain;
        let TermStore {
            terms,
            hash_index,
            refcounts,
            free_list,
            pinned,
            holds_var,
        } = self;
        if *pinned > 0 {
            return None;
        }
        Some(TermStore {
            terms: plain(terms),
            hash_index: plain(hash_index),
            refcounts: plain(refcounts),
            free_list: plain(free_list),
            pinned: 0,
            holds_var: plain(holds_var),
        })
    }

    /// The other half of [`Self::pin`]. Saturating rather than asserting: an unmatched
    /// unpin would mean a snapshot was restored twice, which `restore_scoped`'s own
    /// `defs` length assertion already catches with a message that names the cause.
    pub(crate) fn unpin(&mut self) {
        self.pinned = self.pinned.saturating_sub(1);
    }

    /// Allocate a term, deduplicating via hash-consing.
    /// If an identical term exists, increments its refcount and returns it.
    /// The `TermId` of an ALREADY-INTERNED term, without interning it or touching its
    /// refcount — the read-only half of [`Self::alloc`] (WI-849 review).
    ///
    /// [`Self::alloc`] increments the refcount even on a hash-cons HIT, which is correct
    /// for a caller taking ownership but wrong for one that only wants to *name* a term
    /// it already holds through something else. Such a caller would inflate the count
    /// monotonically and keep the slot from ever being released.
    pub fn find(&self, term: &Term) -> Option<TermId> {
        self.hash_index.get(term).copied()
    }

    pub fn alloc(&mut self, term: Term) -> TermId {
        if let Some(&existing) = self.hash_index.get(&term) {
            self.refcounts[existing.index()] += 1;
            return existing;
        }
        // Increment refcounts on subterms
        for sub in term.subterms() {
            self.incref(sub);
        }
        let id = self.alloc_slot(term.clone());
        self.hash_index.insert(term, id);
        id
    }

    fn alloc_slot(&mut self, term: Term) -> TermId {
        let holds_var = match &term {
            Term::Var(_) => true,
            Term::Fn { pos_args, named_args, .. } => {
                pos_args.iter().any(|a| self.holds_var(*a)) || named_args.iter().any(|(_, a)| self.holds_var(*a))
            }
            // Said to hold one: no walk of the resolver's reaches a parse-only term.
            Term::ParseAux(_) => true,
            Term::Const(_) | Term::Ref(_) | Term::Ident(_) | Term::Bottom => false,
        };
        if let Some(id) = self.free_list.pop() {
            self.holds_var[id.index()] = holds_var;
            self.terms[id.index()] = Some(term);
            self.refcounts[id.index()] = 1;
            id
        } else {
            let id = TermId(self.terms.len() as u32);
            self.terms.push(Some(term));
            self.holds_var.push(holds_var);
            self.refcounts.push(1);
            id
        }
    }

    /// Increment the reference count for an existing term.
    pub fn incref(&mut self, id: TermId) {
        self.refcounts[id.index()] += 1;
    }

    /// Decrement refcount. If zero, free the slot and cascade to subterms.
    ///
    /// WI-SPGBP — A NO-OP WHILE THE STORE IS PINNED, and that is a soundness rule, not
    /// a tuning knob. A scoped-KB LAYER rolls `rules` back on discard but never rolls
    /// the term store back; the asymmetry is deliberate ([`crate::kb::layer`]). It holds
    /// only in one direction, though: ids that ESCAPE the layer stay valid because the
    /// store is monotone. An id can also RE-ENTER — a base fact retracted while the
    /// layer is live drops its head to refcount 0, the slot is freed and reissued to one
    /// of the layer's own terms, and the discard then reinstates that base row
    /// (`retracted: false`) pointing at a slot that now holds something else. Silently a
    /// different fact, or a panic in [`Self::get`] on a freed slot.
    ///
    /// So while a layer is applied nothing is freed at all — not even the refcount is
    /// decremented, because a slot left sitting at zero would be freed by the NEXT
    /// release after the pin lifts, resurrecting the same defect one step later. The
    /// cost is a leak bounded by what a layer's lifetime happened to release, which is
    /// the same currency [`crate::kb::layer`] already pays for the layer's own terms.
    pub fn release(&mut self, id: TermId) {
        if self.pinned > 0 {
            return;
        }
        let rc = &mut self.refcounts[id.index()];
        *rc = rc.saturating_sub(1);
        if *rc == 0 {
            if let Some(term) = self.terms[id.index()].take() {
                self.hash_index.remove(&term);
                self.free_list.push(id);
                for sub in term.subterms() {
                    self.release(sub);
                }
            }
        }
    }

    /// Get a reference to the term at the given id.
    pub fn get(&self, id: TermId) -> &Term {
        self.terms[id.index()]
            .as_ref()
            .expect("TermStore::get called on freed slot")
    }

    pub fn len(&self) -> usize {
        self.terms.len() - self.free_list.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn refcount(&self, id: TermId) -> u32 {
        self.refcounts[id.index()]
    }
}

impl Default for TermStore {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::Symbol;

    fn sym(n: u32) -> Symbol {
        // For testing only — bypass interner
        unsafe { std::mem::transmute(n) }
    }

    #[test]
    fn hash_consing_dedup() {
        let mut store = TermStore::new();
        let a = store.alloc(Term::Const(Literal::Int(42)));
        let b = store.alloc(Term::Const(Literal::Int(42)));
        assert_eq!(a, b);
        assert_eq!(store.refcount(a), 2);
    }

    #[test]
    fn release_cascades() {
        let mut store = TermStore::new();
        let inner = store.alloc(Term::Const(Literal::Int(1)));
        let outer = store.alloc(Term::Fn {
            functor: sym(0),
            pos_args: SmallVec::from_elem(inner, 1),
            named_args: SmallVec::new(),
        });
        // inner has refcount 2 (1 from alloc + 1 from being a subterm of outer)
        assert_eq!(store.refcount(inner), 2);
        store.release(outer);
        // outer freed, inner refcount decremented to 1
        assert_eq!(store.refcount(inner), 1);
    }

    #[test]
    fn infix_desugared_to_fn() {
        let mut store = TermStore::new();
        let a = store.alloc(Term::Const(Literal::Int(1)));
        let b = store.alloc(Term::Const(Literal::Int(2)));
        // a + b is represented as add(a, b)
        let sum = store.alloc(Term::Fn {
            functor: sym(0), // would be intern("add") in real use
            pos_args: SmallVec::from_slice(&[a, b]),
            named_args: SmallVec::new(),
        });
        let subs = store.get(sum).subterms();
        assert_eq!(subs.as_slice(), &[a, b]);
    }
}

// ── TermSource trait ────────────────────────────────────────────

/// Read-only view over a term graph plus the symbol table that names its
/// functors. Implemented by `KnowledgeBase` (hash-consed) and by
/// `ParsedFile` (parse-IR + parse-time symbol table), for a reader that holds
/// ids of the source's own store ([`TermSource::Id`]). The printer reads through `persistence::print::PrintView` instead,
/// which reads a value and an occurrence as well as a term (WI-20261022-DRGCP).
///
/// Distinct from `kb::term_view::TermView`, which abstracts unification
/// over `TermId` vs runtime `Value`.
pub trait TermSource {
    /// The id this source's terms are held by — [`TermId`] for the knowledge base,
    /// [`ParseTermId`](crate::parse::ir::ParseTermId) for a parsed file.
    type Id: Copy;
    fn term(&self, id: Self::Id) -> &Term<Self::Id>;
    fn sym_name(&self, sym: Symbol) -> &str;
    /// Fully-qualified name of a symbol — for collision-free functor matching
    /// (WI-173: distinguishing the type functor
    /// `anthill.prelude.TypeExtractor.Arrow` / `…EffectExpression.merge` from a
    /// user sort/entity that happens to share the short name `Arrow`/`merge`).
    /// Defaults to the short name for views with no qualified-name table
    /// (e.g. parse-side `ParsedFile`), which simply keeps the generic Fn form.
    fn qualified_name(&self, sym: Symbol) -> &str {
        self.sym_name(sym)
    }
}
