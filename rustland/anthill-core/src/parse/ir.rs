/// Parse IR — typed AST produced by tree-sitter conversion.
///
/// This is the intermediate representation between the tree-sitter CST
/// and the KnowledgeBase. All AST nodes live here.
///
/// Terms at parse time use `ParseTermId` into `SimpleTermStore` (a plain Vec,
/// no hash-consing). During loading into the KB, terms are re-allocated
/// into the hash-consed store.
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::Arc;

use smallvec::SmallVec;

use crate::intern::{Symbol, SymbolTable};
use crate::kb::term::{Term, TermSource, VarId};
use crate::span::Span;

// ── Simple term store (parse-time only) ─────────────────────────

/// The id of a term in a [`SimpleTermStore`]. It names a PLACE in the file: two terms
/// written alike are two ids. A knowledge-base [`TermId`](crate::kb::term::TermId) names
/// a STRUCTURE — its store is hash-consed, so terms built alike share one — and indexes
/// the other store. The two are separate types, so an id handed to the wrong store, or
/// to a table keyed by the other's ids, does not compile.
///
/// The three refusals below each fail with one error, E0308 at the id argument —
/// measured by compiling them as ordinary tests; stable rustdoc does not check the
/// code, so a row that failed for another reason would pass too. The first is the
/// back-out control: it names no new type, and it compiles while the parse store
/// indexes by `TermId`. The second and third name the parse types, so they pass only
/// beside them. The last row compiles either way by design: it is what keeps the
/// three from passing on a broken import.
///
/// ```compile_fail
/// use anthill_core::kb::term::TermId;
/// use anthill_core::parse::ir::SimpleTermStore;
/// fn read(store: &SimpleTermStore, id: TermId) {
///     let _ = store.get(id);
/// }
/// ```
///
/// Nor the other way, a parse id into the knowledge base's store:
/// ```compile_fail
/// use anthill_core::kb::KnowledgeBase;
/// use anthill_core::parse::ir::ParseTermId;
/// fn read(kb: &KnowledgeBase, id: ParseTermId) {
///     let _ = kb.get_term(id);
/// }
/// ```
///
/// And a child read off a parse term is a parse id, not a `TermId`:
/// ```compile_fail
/// use anthill_core::kb::term::{Term, TermId};
/// use anthill_core::parse::ir::ParseTerm;
/// fn first_child(t: &ParseTerm) -> Option<TermId> {
///     match t {
///         Term::Fn { pos_args, .. } => pos_args.first().copied(),
///         _ => None,
///     }
/// }
/// ```
///
/// What does compile is reading each store by its own id:
/// ```
/// use anthill_core::kb::term::Term;
/// use anthill_core::parse::ir::{ParseTermId, SimpleTermStore};
/// use anthill_core::span::Span;
/// let mut store = SimpleTermStore::new();
/// let leaf: ParseTermId = store.alloc(Term::Bottom, Span::default());
/// assert_eq!(store.get(leaf), &Term::Bottom);
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ParseTermId(u32);

impl ParseTermId {
    fn index(self) -> usize {
        self.0 as usize
    }
}

/// A term of the parse store: its children are [`ParseTermId`]s.
pub type ParseTerm = Term<ParseTermId>;

/// One slot in a written argument list — `f(a, k: b, c)` is
/// `[Positional, Named(k), Positional]`.
///
/// WI-20260909-C7ANM: this lives HERE, not in the converter that builds it, because
/// [`SimpleTermStore::arg_order`] records it for the loader. `Term::Fn` splits a
/// call's arguments into a positional list and a named list, which loses the
/// INTERLEAVING between the two — and the rule-head parameter form (060 §2.1) turns a
/// named argument into a positional column, so it is the one reader that needs the
/// written order back.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum ArgSlot {
    Positional,
    Named(Symbol),
}

/// Parse-time term paired with its source span. Bundling enforces the
/// every-term-has-a-span invariant the legacy occurrence side-table relies on (see
/// `docs/design/expr-occurrences.md`).
#[derive(Debug)]
pub struct ParseTermEntry {
    pub term: ParseTerm,
    pub span: Span,
}

/// A plain term store for parse time — no hash-consing or refcounting.
#[derive(Debug, Default)]
pub struct SimpleTermStore {
    entries: Vec<ParseTermEntry>,
    /// Inline description blocks attached to variables: ParseTermId → description texts.
    pub descriptions: HashMap<ParseTermId, Vec<String>>,
    /// WI-618: `Term::Fn` nodes MINTED by the parse pipeline rather than
    /// written as calls. THREE producer categories, not two:
    ///
    /// * the pratt operator desugar (`a + b` → `add/2`, `a -> b` → `arrow/2`,
    ///   `a -> b @ e` → `arrow_effect/3`, …; sole sanctioned alloc path:
    ///   `pratt::mint_op_node`);
    /// * the converter's accessor builds (`a.b` → `field_access/2`,
    ///   `a.m(…)` → `dot_apply`);
    /// * the converter's SURFACE-FORM MARKERS — a node standing for syntax that is
    ///   not a call at all. `?x: T` → `typed_var(?x, type: T)` is one
    ///   (WI-20260822-AK2AJ, whose two readers in `kb/load.rs` pair the name with
    ///   [`Self::is_minted`]); WI-20260822-AKKWF put the rest of the family here —
    ///   `if_expr`, `match_expr`, `match_branch`, `let_expr`, `lambda_expr`,
    ///   `proof_stmt` and the five `pattern_*` forms — because `kb/load.rs`'s
    ///   `visit_load` reads them back by NAME and then indexes their arguments by
    ///   POSITION, so a user-written call of the same name did not misreport, it
    ///   PANICKED THE LOADER. They are built through `convert::alloc_marker_term`,
    ///   which fuses the mint to the allocation and carries that change's census.
    ///
    /// A READER MUST NOT ASSUME A CATEGORY FROM THE FLAG. `is_minted` answers "the
    /// pipeline built this", nothing finer, and each reader pairs it with its own
    /// NAME or POSITION test to say WHICH mint it will act on. The flag is also not
    /// the only gate available: `dot_apply` is minted AND is a spelling the author
    /// may write (the dot-rule surface), so its two readers gate on SHAPE instead —
    /// a mint gate there would delete the spelling, measured.
    ///
    /// Where a message describes the flag it must describe the reachable population
    /// and not the producer set — `load::bodyless_declares_nothing_detail` says "its
    /// head functor is the DESUGARING's (`?x.m(?y)` carries `dot_apply`, `?a + ?b`
    /// carries `add`)", which stays true only because a marker can never BE a head
    /// (`rule_heads` is `commaSep1($._goal)` → `_term`, which reaches neither
    /// `visit_pattern`'s productions nor the expression forms; `typed_var_arg` sits
    /// only in `_positional_fn_arg`). A future marker reachable in head position must
    /// move that sentence. AKKWF's producer set kept it true and MEASURED that it
    /// did: 2 586 767 marker mints over the workspace corpus, 115 574 minted heads
    /// seen by the two head readers, no marker name among them.
    ///
    /// Provenance is the exact discriminator consumers need — e.g. the
    /// loader's bare-arrow lambda-typo diagnostics tell the infix `->` from a
    /// user-written `arrow(a, b)` call by this set, not by name/scope
    /// heuristics. Keyed by `ParseTermId`, so it relies on parse terms never being
    /// copied/re-allocated after mint — true today (the converter only wraps
    /// existing child ids; the loader never allocates into a parse store); a
    /// future rewrite pass that reconstructs subtrees must carry marks over.
    minted: HashSet<ParseTermId>,
    /// WI-710: `Term::Fn` nodes written as a BRACKETED type application in term
    /// position — `Cell[V = Int64]`, `Monad[M = Option]` (grammar node `application`,
    /// converted by `convert_instantiation_term`). Both a type application and a
    /// data-constructor call lower to `Term::Fn`, and their functors can even be the
    /// SAME symbol (`sort Leaf { entity Leaf(name: String) }` — the bare name resolves
    /// to the sort), so the loader cannot tell `Cell[V = Int64]` from `Leaf(name: x)`
    /// by shape: only the surface `[…]`-vs-`(…)` distinguishes them, and that is known
    /// only here. Recorded like [`Self::minted`], for the same reason — provenance the
    /// consumer needs is carried, not re-derived from name/scope heuristics.
    type_applications: HashSet<ParseTermId>,
    /// The type a term-position bracket WRITES, read off the same `application` node its
    /// [`Self::type_applications`] term was converted from — `Buf[W = Int64]` as the
    /// `TypeExpr` a type position holds; and a member read off one, paren-less (`Buf[T =
    /// Int64].T`), as the type member it names. Recorded for the outermost bracket of a term
    /// position (`convert_instantiation_term`, `convert_paren_less_citation`), where one may
    /// stand for a type: a rule head's parameter bound (`x: Buf[T = Int64]`,
    /// kernel-language.md §5.3), which is lowered as the `?x: T` spelling's annotation is.
    type_readings: HashMap<ParseTermId, TypeExpr>,
    /// WI-762: the named-tuple `Term::Fn` nodes this converter DESUGARED a
    /// distributive projection `x.(m1, …, mn)` into (§6.8; the sole producer is
    /// `BuildFrame::DistributiveProjection`). EVERY arity is recorded — since
    /// WI-20260818-YQB1Y a single member builds and marks `(m: x.m)` too, where it
    /// used to 1-collapse to the scalar `x.m` and leave nothing to mark.
    ///
    /// The desugaring distributes ONE receiver over the members, and until this set
    /// existed that fact was thrown away: the typer's relation-projection recognizer
    /// re-derived "these N fields share one receiver" from a SOURCE-SPAN comparison,
    /// which is an inference about a fact this file KNEW. Recorded like
    /// [`Self::minted`] / [`Self::type_applications`], for the same stated reason —
    /// provenance the consumer needs is carried, not re-derived.
    ///
    /// Unlike its two siblings this one is read by the TYPER, not the loader, so it
    /// is plumbed onward: `load.rs` reads it while building the occurrence and
    /// stores it on [`crate::kb::node_occurrence::Expr::Constructor`], the carrier
    /// that survives the typer's rebuilds.
    ///
    /// Governed by the same `ParseTermId`-stability caveat stated on [`Self::minted`] — a
    /// future rewrite pass that reconstructs parse subtrees must carry these marks
    /// over. That note is written once, there, and now governs all four sets.
    projections: HashSet<ParseTermId>,

    /// WI-1099: the `Fn{ListLiteral, …}` terms written as the BRACKET SURFACE `[a, b]`,
    /// as opposed to a call to the reflect entity by its name, `ListLiteral(a, b)`. The
    /// two are byte-identical once `remap_symbol` resolves the name, and only the
    /// surface tells them apart — the same shape, and the same remedy, as
    /// [`Self::type_applications`] (`Box[T = Int64]` vs `Box(value: 1)`, WI-927).
    ///
    /// The loader's list-literal lowering (`kb::load::list_literal_lowering`) reads it:
    /// WI-1096 made `[a, b]` lower to the `cons`/`nil` spine by default, and without
    /// this mark the by-name spelling lowered too — which made the reflect entity
    /// unwritable in a term position. Measured by
    /// `wi040_reserved_vocab_test::query_pattern_bare_list_literal_resolves_qualified`,
    /// which pins `ListLiteral(?x)` resolving to `anthill.reflect.ListLiteral` and went
    /// red the moment the query converter started lowering.
    collection_literals: HashSet<ParseTermId>,

    /// Proposal 060.1 §8.6: a rule-body goal written with the `require` keyword — `require
    /// WeakOrd[A]`, and `require up: WeakOrd[A]` with the name the body calls through and a
    /// citation's bracket binds. Recorded like [`Self::type_applications`]: only the surface
    /// says it.
    require_goals: HashMap<ParseTermId, Option<Symbol>>,

    /// WI-20260909-C7ANM: the WRITTEN argument order of a call whose argument list
    /// MIXES positional and named slots — the one shape `Term::Fn`'s positional/named
    /// SPLIT cannot express. Recorded like [`Self::minted`] / [`Self::type_applications`],
    /// for the same stated reason: provenance the consumer needs is carried, not
    /// re-derived.
    ///
    /// RECORDED ONLY FOR THE MIXED SHAPE, and that predicate is the whole contract: an
    /// all-positional list is its own order, and an all-named one keeps written order in
    /// `named_args` (the parse store does not sort — the KB's hash-consed store does).
    /// So an ABSENT entry means "the split is lossless here", not "nobody recorded it",
    /// and the reader may treat positional-then-named as written order exactly then.
    ///
    /// THE SLOTS COVER THE ARGUMENT LIST ONLY. A `ParseAux` named child the converter
    /// appends after the walk (`type_args`, `recv_type`) has no slot here, because it
    /// was not written in the list; every reader filters those out first
    /// (`named_child_survives_walk`).
    ///
    /// Governed by the `ParseTermId`-stability caveat stated on [`Self::minted`], like its
    /// three siblings.
    arg_order: HashMap<ParseTermId, SmallVec<[ArgSlot; 4]>>,

    /// WI-20260911-5G28A (L3): the zero-argument call `Fn{Sort.m, recv_type: …}` the
    /// converter lowers a PAREN-LESS bracketed citation `Sort[…].m` into — the same term
    /// the applied `Sort[…].m()` builds, so both spellings reach one lowering and the
    /// bracket is validated either way. Only the surface tells them apart, and the
    /// loader needs it: paren-less is a rule citation or an operation's call, so a marked
    /// node whose functor resolves to anything else is not read as a call the author did
    /// not write. Recorded like its siblings, for their reason.
    ///
    /// Each maps to the dot the same text makes with its receiver in parentheses,
    /// `(Sort[…]).m`, which any other member is read as (`Loader::citation_read_as_dot`):
    /// that dot reads a type member at the parameters the bracket binds, and refuses what
    /// a receiver that denotes a sort does not reach.
    paren_less_citations: HashMap<ParseTermId, ParseTermId>,

    /// The `dot_apply` a dot written WITHOUT PARENTHESES lowers to — `e.m`, `(Box).m`,
    /// and each member of `x.(a, b)` — where `e.m()` lowers to the same term with no
    /// arguments. Only the surface tells them apart, and the typer needs it: a member
    /// that takes arguments is a function value where one is expected when written
    /// without parentheses, and an arity error when written with them. Recorded like its
    /// siblings, for their reason.
    paren_less_dots: HashSet<ParseTermId>,
}

impl SimpleTermStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn alloc(&mut self, term: ParseTerm, span: Span) -> ParseTermId {
        let id = ParseTermId(self.entries.len() as u32);
        self.entries.push(ParseTermEntry { term, span });
        id
    }

    pub fn get(&self, id: ParseTermId) -> &ParseTerm {
        &self.entries[id.index()].term
    }

    pub fn span(&self, id: ParseTermId) -> Span {
        self.entries[id.index()].span
    }

    /// Give `id` the span of the node it stands for, where it was allocated before that span
    /// was known: an infix chain's outermost operator, minted from its operands' spans
    /// ([`super::pratt::desugar_infix_chain`]), spans the whole `infix_term`.
    pub(crate) fn set_span(&mut self, id: ParseTermId, span: Span) {
        self.entries[id.index()].span = span;
    }

    /// Whether `id` was allocated after the store held `len` terms ([`Self::len`]).
    pub(crate) fn allocated_since(&self, id: ParseTermId, len: usize) -> bool {
        id.index() >= len
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// WI-618: record that `id` was minted by the parse pipeline (a pratt operator
    /// node, a converter accessor node, or a converter surface-form marker such as
    /// `typed_var`), not written as a call. See the `minted` field — ADDING A PRODUCER
    /// IS A CENSUSED CHANGE, because each reader pairs the flag with a different
    /// name or position test.
    pub fn mark_minted(&mut self, id: ParseTermId) {
        self.minted.insert(id);
    }

    /// WI-618: was this `Term::Fn` minted by the parse pipeline (an infix/prefix
    /// operator, an accessor form, or a surface-form marker), as opposed to written
    /// as a call? It does NOT say which of the three — pair it with a name or a
    /// position test, as every reader does.
    pub fn is_minted(&self, id: ParseTermId) -> bool {
        self.minted.contains(&id)
    }

    /// WI-710: record that `id` was written as a bracketed type application
    /// (`Cell[V = Int64]`), not as a `(…)` call.
    pub fn mark_type_application(&mut self, id: ParseTermId) {
        self.type_applications.insert(id);
    }

    /// WI-710: was this `Term::Fn` written as a bracketed type application? The loader
    /// checks type ARGUMENTS only on these — a `(…)` call with a sort-named functor is a
    /// data constructor, whose named args are FIELDS.
    pub fn is_type_application(&self, id: ParseTermId) -> bool {
        self.type_applications.contains(&id)
    }

    /// Record that the goal `id` was written `require …`, under `name` where one is written.
    pub fn set_require_goal(&mut self, id: ParseTermId, name: Option<Symbol>) {
        self.require_goals.insert(id, name);
    }

    /// Was the goal `id` written `require …` — `Some(None)` bare, `Some(Some(up))` as
    /// `require up: …` — or not (`None`)?
    pub fn require_goal(&self, id: ParseTermId) -> Option<Option<Symbol>> {
        self.require_goals.get(&id).copied()
    }

    /// Record the type the bracket `id` writes ([`Self::type_readings`]).
    pub fn set_type_reading(&mut self, id: ParseTermId, ty: TypeExpr) {
        self.type_readings.insert(id, ty);
    }

    /// The type the term-position bracket `id` writes, if it is one.
    pub fn type_reading(&self, id: ParseTermId) -> Option<&TypeExpr> {
        self.type_readings.get(&id)
    }

    /// WI-762: record that `id` is the named tuple a MULTI-member distributive
    /// projection `x.(m1, …, mn)` desugared into.
    pub fn mark_projection(&mut self, id: ParseTermId) {
        self.projections.insert(id);
    }

    /// WI-762: was this named tuple DESUGARED from a distributive projection, as
    /// opposed to written as a tuple literal? The two are structurally identical
    /// once desugared — `x.(a, b)` and `(a: x.a, b: x.b)` build the same term — so
    /// only this bit tells them apart.
    pub fn is_projection(&self, id: ParseTermId) -> bool {
        self.projections.contains(&id)
    }

    /// WI-20260911-5G28A: record that `id` was written as the paren-less citation
    /// `Sort[…].m`, lowered to the zero-argument call, and that `dot` is `(Sort[…]).m` —
    /// see [`Self::paren_less_citations`].
    pub fn mark_paren_less_citation(&mut self, id: ParseTermId, dot: ParseTermId) {
        self.paren_less_citations.insert(id, dot);
    }

    /// WI-20260911-5G28A: was this call written paren-less, as `Sort[…].m`?
    pub fn is_paren_less_citation(&self, id: ParseTermId) -> bool {
        self.paren_less_citations.contains_key(&id)
    }

    /// The dot `(Sort[…]).m` of the paren-less citation `id`, `Sort[…].m`.
    pub fn paren_less_citation_dot(&self, id: ParseTermId) -> Option<ParseTermId> {
        self.paren_less_citations.get(&id).copied()
    }

    /// Every dot `(Sort[…]).m` paired with a paren-less citation.
    pub fn paren_less_citation_dots(&self) -> impl Iterator<Item = ParseTermId> + '_ {
        self.paren_less_citations.values().copied()
    }

    /// Record that the `dot_apply` `id` was written without parentheses — see
    /// [`Self::paren_less_dots`].
    pub fn mark_paren_less_dot(&mut self, id: ParseTermId) {
        self.paren_less_dots.insert(id);
    }

    /// Was this `dot_apply` written without parentheses, as `e.m`?
    pub fn is_paren_less_dot(&self, id: ParseTermId) -> bool {
        self.paren_less_dots.contains(&id)
    }

    /// WI-1099: record that `id` was written as the bracket surface `[a, b]`, not as a
    /// call to the reflect entity by name.
    pub fn mark_collection_literal(&mut self, id: ParseTermId) {
        self.collection_literals.insert(id);
    }

    /// WI-1099: was this `Fn{ListLiteral, …}` written as `[a, b]`? Only the bracket
    /// surface is the LIST literal the loader lowers; `ListLiteral(a, b)` written by
    /// name is the reflect entity and keeps its shape. See
    /// [`Self::collection_literals`] for why the distinction cannot be recovered from
    /// the term.
    pub fn is_collection_literal(&self, id: ParseTermId) -> bool {
        self.collection_literals.contains(&id)
    }

    /// WI-20260909-C7ANM: record the WRITTEN slot order of `id`'s argument list.
    ///
    /// A NO-OP unless the list actually MIXES positional and named slots — see the
    /// `arg_order` field for why that predicate is the contract and not an
    /// optimization. Recording it here rather than at each caller keeps the predicate
    /// in ONE place: a producer that hands over its slots cannot record a subset by
    /// accident.
    pub fn record_arg_order(&mut self, id: ParseTermId, slots: &[ArgSlot]) {
        let mixed = slots.iter().any(|s| matches!(s, ArgSlot::Positional))
            && slots.iter().any(|s| matches!(s, ArgSlot::Named(_)));
        if mixed {
            self.arg_order.insert(id, slots.iter().copied().collect());
        }
    }

    /// The written slot order of `id`'s argument list, or `None` when the
    /// positional/named split already IS that order (see [`Self::record_arg_order`]).
    pub fn arg_order(&self, id: ParseTermId) -> Option<&[ArgSlot]> {
        self.arg_order.get(&id).map(|v| v.as_slice())
    }

    /// Every allocated id, in allocation order. Holds no borrow of the store, so a walk
    /// may read the store through a wider borrow while it goes.
    pub fn ids(&self) -> impl Iterator<Item = ParseTermId> {
        (0..self.entries.len() as u32).map(ParseTermId)
    }

    /// Iterate every allocated `(ParseTermId, &Term)` in allocation order.
    /// Used by tests that need to find specific Term shapes (e.g.
    /// `Term::ParseAux`) without navigating from an Item field.
    pub fn iter(&self) -> impl Iterator<Item = (ParseTermId, &ParseTerm)> + '_ {
        self.ids().zip(self.entries.iter().map(|entry| &entry.term))
    }
}

// ── Parsed file (root) ─────────────────────────────────────────

#[derive(Debug)]
pub struct ParsedFile {
    pub items: Vec<Item>,
    /// WI-853: the file's TOP-LEVEL imports — the ones written outside any
    /// `namespace` / `sort` body. They arrive here rather than on an `Item`
    /// because their scope is the file's top level, which is the `<global>`
    /// scope every top-level `sort` / `fact` / `rule` is defined in; a
    /// `Namespace` / `SortWithBody` carries its own body's imports the same way,
    /// on the thing that OWNS the scope they enter.
    pub imports: Vec<Import>,
    pub symbols: SymbolTable,
    pub terms: SimpleTermStore,
    /// WI-745: the file's own source text, so a load error's byte span can be
    /// rendered as `line:col`. Filled by [`crate::parse::parse`]; a file
    /// constructed by other means (a test that hand-builds IR) leaves it empty,
    /// in which case span rendering degrades to `1:1` rather than failing.
    pub source: Arc<str>,
    /// WI-745: the on-disk path this file was read from, so a load error can
    /// name the FILE (`path:line:col: message`). The parser does not know the
    /// path, so it is `None` after [`crate::parse::parse`]; the caller that read
    /// the file stamps it via [`ParsedFile::with_path`]. An embedded set (the stdlib,
    /// a bundle) stamps each entry's label (`anthill/prelude/eq.anthill`,
    /// `anthill_stl::stdlib::parse_embedded_sources`); `None` for a synthetic source,
    /// which renders `line:col` with no path.
    pub path: Option<Arc<Path>>,
}

impl ParsedFile {
    /// WI-745: stamp the on-disk path this file was read from, so load errors it
    /// produces render `path:line:col: message`. Chainable after
    /// [`crate::parse::parse`].
    pub fn with_path(mut self, path: impl Into<Arc<Path>>) -> Self {
        self.path = Some(path.into());
        self
    }

    /// Source spans of every `Item::Fact` in this file, in source order.
    /// Persistence backends zip this with the loader's
    /// `LoadResult.fact_rule_ids` to record per-fact source locations for
    /// span-based retract. Recurses into namespace blocks so facts wrapped in
    /// a `namespace …` (e.g. a headerless fact file the file store loads into
    /// `anthill.stage0`) are matched in the same DFS order the loader asserts
    /// them.
    pub fn fact_spans(&self) -> Vec<Span> {
        fn collect(items: &[Item], out: &mut Vec<Span>) {
            for item in items {
                match item {
                    Item::Fact(f) => out.push(f.span),
                    Item::Namespace(ns) => collect(&ns.items, out),
                    _ => {}
                }
            }
        }
        let mut spans = Vec::new();
        collect(&self.items, &mut spans);
        spans
    }
}

impl TermSource for ParsedFile {
    type Id = ParseTermId;
    fn term(&self, id: ParseTermId) -> &ParseTerm {
        self.terms.get(id)
    }
    fn sym_name(&self, sym: Symbol) -> &str {
        self.symbols.local_name(sym)
    }
}

// ── Name (qualified, with span) ─────────────────────────────────

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Name {
    pub segments: SmallVec<[Symbol; 2]>,
    pub span: Span,
}

impl Name {
    pub fn simple(sym: Symbol, span: Span) -> Self {
        Self {
            segments: SmallVec::from_elem(sym, 1),
            span,
        }
    }

    pub fn qualified(segments: SmallVec<[Symbol; 2]>, span: Span) -> Self {
        Self { segments, span }
    }

    pub fn last(&self) -> Symbol {
        *self
            .segments
            .last()
            .expect("Name must have at least one segment")
    }

    pub fn is_simple(&self) -> bool {
        self.segments.len() == 1
    }
}

// ── Type expressions ────────────────────────────────────────────

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeExpr {
    /// Simple type: `Account`, `Int`
    Simple(Name),
    /// Parameterized type: `List[T=Int]`
    Parameterized {
        name: Name,
        bindings: Vec<SortBinding>,
    },
    /// A type member read off a bracket, `Box[V = Int64].V`: the member `member` of the
    /// sort `name` at the parameters `bindings` binds (kernel-language.md §5.4). Without
    /// a bracket the member is the dotted `Simple` name `Box.V`.
    Member {
        name: Name,
        bindings: Vec<SortBinding>,
        member: Name,
    },
    /// Type variable: `?` or `?name`, with zero or more inline descriptions.
    Variable {
        term_id: ParseTermId,
        descriptions: Vec<String>,
        /// Written `?` alone: a variable of this occurrence, tying it to nothing. `?_` and
        /// `?name` are variables of the declaration, the same one wherever they are written.
        fresh: bool,
    },
    /// Tuple type: `(Int, String)` or `(name: String, age: Int)`.
    /// Always named; converter fills _1, _2 for positional.
    Tuple(Vec<(Symbol, TypeExpr)>),
    /// Arrow type: `(A) -> B`, `(A, B) -> C @ E`, or `(A) -> B @ {E1, E2}`.
    /// `effects` empty means no annotation; single-effect surface and
    /// braced effect-set surface both lower into this Vec.
    ///
    /// Each param carries its optional `field_decl` name (spec §5.4: arrow
    /// params may be named, like named-tuple elements). `None` for an
    /// unnamed param (`(A, B) -> C`); the lowering then fills the 1-based
    /// positional name `_1`, `_2`, … (spec §4.5, matching plain tuples).
    Arrow {
        params: Vec<(Option<Symbol>, TypeExpr)>,
        return_type: Box<TypeExpr>,
        effects: Vec<TypeExpr>,
    },
    /// Denoted value-in-type (WI-302): a value standing in a type-argument
    /// position — `Modify[c]`, `Vector[Int, 3]`. Carries the parse expression
    /// `ParseTermId` for the value (like `Variable` carries `term_id`); lowered to
    /// `denoted(value: <occurrence>)` by building the value's occurrence via
    /// `convert_expr_term`. Mirrors reflect `Type.denoted(value: NodeOccurrence)`.
    Denoted(ParseTermId),
    /// WI-327: `-E` absence / lacks-constraint surface form (proposal 045
    /// §3, §Phase 2). Carries the inner effect TypeExpr. The loader
    /// lowers `EffectAbsent(t)` into the `absent(t)` `EffectExpression`
    /// builder; canonicalization preserves the wrapper so v1b row
    /// unification (the `_a_absent` slot in `decompose_effect_row`) can
    /// consume it.
    ///
    /// Only meaningful inside an effect-clause position. Other positions
    /// that see this variant should reject — the converter places it
    /// only in `TypeExpr::Arrow.effects` and `Operation.effects`.
    EffectAbsent(Box<TypeExpr>),
    /// WI-375 (proposal 045 §2): a WRITTEN effect-row in a type-argument value
    /// slot — `Stream[E = {}]`, `Stream[E = {Modify[c]}]`. The braced `{…}`
    /// surface (grammar `effect_row` node) lowered to the elements it lists,
    /// each an effect TypeExpr (a bare label `Simple`, an applied `Modify[c]`
    /// `Parameterized`/`Denoted`, or a `-E` `EffectAbsent`) — the same element
    /// shape as `Arrow.effects`. The empty row `{}` is `EffectRow(vec![])`.
    ///
    /// The loader lowers this to the KB `effects_rows(EffectExpression)` Type
    /// (the WI-320 bridge), so a producer can STATE the effect row structurally
    /// (`Stream[E = {}]` for a pure carrier). The converter places it ONLY as a
    /// `SortBinding.bound` (the grammar admits `{…}` only in `_common_type_expr`,
    /// the type-argument value slot).
    ///
    /// Row-vs-set classification: the effect-ROW reading is the only one wired —
    /// the loader lowers every type-argument braced row to `effects_rows`. The
    /// alternative (a SET literal value bound to a non-effects-kind param) is the
    /// unbuilt effect-SET-as-type-argument case (proposal 045 rejected it; WI-301
    /// superseded); a row mistakenly bound to a non-effects param is therefore
    /// caught downstream by the typer (the `EffectsRuntime[Effects]` kind bridge
    /// for genuine effect params; a type mismatch otherwise), not reclassified
    /// as a set here.
    EffectRow(Vec<TypeExpr>),
    /// WI-478 (proposal 048): a guarded effect-row element `E :- guard` — present
    /// iff its guard is not refuted (discharge is WI-067; this phase only parses +
    /// stores it). `label` is the guarded effect (the `_simple_effect`, a `Simple`
    /// label / `Parameterized` / `Denoted` application); `guard` is the guard's Horn
    /// body — a conjunction of goal terms over the operation's parameters (parse-store
    /// `ParseTermId`s, the same shape `convert_rule_body` produces). A bare `E :- p` stores
    /// `[p]`; a paren `( E :- p, q )` stores `[p, q]`. The loader lowers this to the
    /// `EffectExpression.guarded(label, guard: List[reflect.Term])` element; the empty
    /// guard `[]` is the degenerate `present(label)` case (not produced here — a bare
    /// label lowers to `present` directly).
    ///
    /// Only meaningful inside an effect-clause / effect-row position; the converter
    /// places it only where `EffectAbsent` / `EffectRow` are placed.
    EffectGuarded {
        label: Box<TypeExpr>,
        guard: Vec<ParseTermId>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SortBinding {
    /// Named binding: `Some(name)` for `T = Int`, `None` for positional `Int`.
    pub param: Option<Name>,
    pub bound: TypeExpr,
}

// ── Parse-only payloads embedded in Term::ParseAux ──────────────
//
// WI-271: parse-only data that needs to be addressable by `ParseTermId`
// (so the let_expr / apply parse `Term::Fn` can reference it as a
// child) but doesn't fit the structural Fn/Ref/Var/Const shapes.
// Lives in `SimpleTermStore` like every other parse `Term`; never
// enters the KB-side hash-consed store (the loader strips it before
// then). Designed as a single Term variant carrying a tagged enum so
// future parse-only payloads can be added without growing the `Term`
// enum further (e.g. the `descriptions` HashMap could collapse here).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ParseAux {
    /// A `let pat : T = …` annotation `T`.
    TypeExpr(TypeExpr),
    /// A type written as an entry of a bracket in a term, where no term shape holds it:
    /// the arrow in `Box[V = (Int64) -> Int64]`, the tuple in `Box[V = (a: Int64, b:
    /// String)]`, the row in `Spec[E = {}]`. It is the entry's value — an argument of the
    /// application it is written in, which every walk of that application lowers in
    /// place — where the other payloads here are read at the build site of the node that
    /// carries them and are no argument of it.
    EntryType(TypeExpr),
    /// A call-site `op[A = Int, B = String](…)` bindings list.
    SortBindings(Vec<SortBinding>),
    /// In-body / control-flow proof metadata (WI-538) — the
    /// `target` / `by <strategy>` / `using` clauses of a `proof_stmt`.
    /// Rides as a child of the `proof_stmt` parse `Term::Fn` beside the
    /// positional body (+ optional `conclude`) children; the loader
    /// reads it back off the parse term, resolves the names, and lowers
    /// it to an `Expr::Proof` occurrence.
    ProofStmt(ProofStmtIr),
}

/// Metadata of an in-body / control-flow proof (proposal 025
/// §"In-body and control-flow proofs", WI-538), carried as
/// [`ParseAux::ProofStmt`]. Mirrors the relevant subset of
/// [`ProofDecl`]; the goal (`conclude`) and continuation (`body`) ride
/// as term children, not here. Only the strategy *name* is kept (the
/// typer needs it to pick Tier-A `by derivation` vs Tier-B external);
/// strategy args are deferred.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ProofStmtIr {
    /// Proof name: a rule reference (short form, no `conclude`) or a
    /// citation handle (when `conclude` is present).
    pub target: Name,
    /// `by <strategy>` discharge tactic name (`derivation` / `z3` / …).
    /// `None` ⇒ an open obligation (contributes nothing to Γ).
    pub strategy_name: Option<Symbol>,
    /// `using <name-list>` cited lemmas (lexical-scope citation).
    pub using: Vec<Name>,
    pub span: Span,
}

// ── Literal (parse-time, with plain f64) ────────────────────────

#[derive(Clone, Debug, PartialEq)]
pub enum ParseLiteral {
    String(String),
    Int(i64),
    Float(f64),
    Bool(bool),
}

// ── Items ───────────────────────────────────────────────────────

#[derive(Debug)]
pub enum Item {
    // Kernel
    Namespace(Namespace),
    AbstractSort(AbstractSort),
    SortWithBody(SortWithBody),
    Rule(Rule),
    Operation(Operation),
    Const(Const),
    RequiresDecl(RequiresDecl),
    SortGoal(SortGoalDecl),
    // Sugar
    Entity(Entity),
    Fact(Fact),
    Constraint(Constraint),
    OperationBlock(OperationBlock),
    RuleBlock(RuleBlock),
    Describe(Describe),
    Proof(ProofDecl),
    ProvidesClause(ProvidesClause),
    ProvidesBlock(ProvidesBlock),
}

// ── Namespace ───────────────────────────────────────────────────

#[derive(Debug)]
pub struct Namespace {
    pub name: Name,
    /// WI-1072: the namespace's own `{< … >}` blocks. These are direct fields of
    /// `namespace_declaration`, not body items; the converter must both preserve them
    /// here and keep them out of `items`.
    pub descriptions: Vec<String>,
    pub imports: Vec<Import>,
    pub items: Vec<Item>,
    pub span: Span,
}

#[derive(Debug)]
pub struct Import {
    pub path: Name,
    pub kind: ImportKind,
}

#[derive(Debug, PartialEq)]
pub enum ImportKind {
    /// `import anthill.prelude.List` — import a specific name
    Plain,
    /// `import anthill.prelude.{List, Option}` — import selected names
    Selective(Vec<Name>),
    /// `import anthill.prelude.*` — import everything from namespace
    Wildcard,
}

// ── Sort ────────────────────────────────────────────────────────

#[derive(Debug)]
pub struct AbstractSort {
    pub visibility: Option<Visibility>,
    pub name: Name,
    pub definition: TypeExpr,
    /// Proposal 069 §1.4: the declared DEFAULT of a type or effect-row parameter —
    /// `sort T = ? default Int64`, `effects E = ? default {}`, or the bracket form's
    /// `sort Box[T = Int64]`. Only a parameter declaration carries one (its
    /// `definition` is a [`TypeExpr::Variable`]); the converter refuses the tail on an
    /// alias. A written type that leaves this parameter out takes the default.
    pub default: Option<TypeExpr>,
    pub descriptions: Vec<String>,
    pub meta: Option<MetaBlock>,
    pub span: Span,
}

/// Sort or enum declaration kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SortDeclKind {
    Sort,
    Enum,
}

impl SortDeclKind {
    /// The keyword as WRITTEN. A diagnostic that names a declaration has to spell
    /// it the way the author did — `sort` and `enum` load identically, so nothing
    /// downstream of the parse can recover which one is on the line.
    pub fn keyword(self) -> &'static str {
        match self {
            SortDeclKind::Sort => "sort",
            SortDeclKind::Enum => "enum",
        }
    }
}

#[derive(Debug)]
pub struct SortWithBody {
    pub kind: SortDeclKind,
    /// WI-451 (§5.4 non-rigid type-variable marker): this structured sort is a
    /// NON-RIGID TYPE PARAMETER (the higher-kinded carrier `F` of a spec),
    /// not a concrete nested sort. Set when desugared from an enclosing
    /// type-param list `sort Spec[F[T]]` (the HK param `F`) — its member sub-decls
    /// live in `items` as `sort T = ?`. The loader (WI-452) reads this to mint a
    /// backing var (`Spec.F ↦ ?F`); until then it is inert and `F` loads as a
    /// concrete nested sort (byte-identical to the body form). `false` for an
    /// ordinary `sort F { … }` — the marked/unmarked split is the distinction
    /// between a parameter-variable and a concrete nested sort.
    pub is_type_param: bool,
    /// Proposal 069 §1.4: the default of a HIGHER-KINDED type parameter (`sort
    /// Traverse[F[T] = List, A]`). Only a marked parameter (`is_type_param`) carries one.
    pub default: Option<TypeExpr>,
    pub visibility: Option<Visibility>,
    pub name: Name,
    pub descriptions: Vec<String>,
    pub imports: Vec<Import>,
    pub items: Vec<Item>,
    pub meta: Option<MetaBlock>,
    pub span: Span,
}

/// Backwards-compatible alias.
pub type EnumDecl = SortWithBody;

#[derive(Debug)]
pub struct FieldDecl {
    pub name: Symbol,
    pub ty: TypeExpr,
}

// ── Rule ────────────────────────────────────────────────────────

/// Proposal 077 §1–§2 — the provision a rule's `where` block belongs to: its spec as the clause
/// writes it (`provides SortDomain[T = Box[T = T]] :- SortDomain[T = T] where …`), and the names
/// the block's rules have. The provision's conditions are read off its row, where the typer reads
/// them (`load::sort_domain_block_conditions`).
#[derive(Debug, Clone)]
pub struct RuleProvision {
    pub spec: TypeExpr,
    /// The names the block's rules have, as written (`fill`, a helper's): what the block
    /// implements, read before any of its rules loads.
    pub names: Vec<Symbol>,
}

#[derive(Debug)]
pub struct Rule {
    /// The rule's citation label: the one written, or — for a rule that stores a clause
    /// and is written without one — the label the converter GENERATES for it, its head's
    /// name and a hash of its content (`pos-K3M9Q2XA`, WI-20261121-MVQP8, §4.1). Nothing
    /// after the converter tells the two apart. `None` only for a body-less rule that
    /// stores no clause — a 061 declaration, which a label is refused on, or one that
    /// declares nothing (`kb::load::rule_reading`).
    pub label: Option<Name>,
    /// WI-1072: declaration descriptions target the rule's citation label, or the
    /// predicate a body-less declaration declares.
    pub descriptions: Vec<String>,
    /// One or more positive head terms, or a single `RuleHead::Bottom`
    /// for denial. Mixing `Bottom` with positive heads is rejected at
    /// load time. Multi-head desugars conjunctively (proposal 032).
    pub heads: Vec<RuleHead>,
    /// WI-1129 (proposal 056 §2.3) — per head, PARALLEL to [`Self::heads`]: the index
    /// among that head's equation-LHS POSITIONAL arguments of a variadic capture
    /// (`rule fix(?r, ...?args) <=> fix_of(?r, ?args) @[simp]` → `Some(1)`), or `None`
    /// for the ordinary head.
    ///
    /// Decided ONCE, by the converter (`claim_rule_head_captures`), which is the only
    /// place that can see the `...` marker at all — the head TERM carries the capture
    /// variable as a plain positional argument, deliberately, so that the rule the
    /// loader asserts and the discrimination tree indexes has exactly the shape it
    /// would have without the marker. The loader therefore READS this rather than
    /// re-deriving conformance from the term, so a malformed head cannot get one
    /// verdict here and another there (the operation face's `capture_ok`, kb/load.rs,
    /// is the same discipline within one function).
    pub head_captures: Vec<Option<usize>>,
    pub body: Option<Vec<ParseTermId>>,
    pub meta: Option<MetaBlock>,
    /// Proposal 077 §1–§2 (WI-20261127-V69PS S2b) — the provision whose `where` block this rule is
    /// written in, as written (`SortDomain[T = Colour]`); `None` for every other rule. A block's
    /// rule is a rule of the block's own sort: the converter names it, and every application in
    /// the block's rules of a name a rule of the block has, `name#Spec` — a name no program can
    /// spell — so no name outside the block reaches it and no clause of it lands on a relation
    /// outside the block (077 §2, decided 2026-12-03).
    pub provision: Option<RuleProvision>,
    pub span: Span,
}

#[derive(Debug)]
pub enum RuleHead {
    Term(ParseTermId),
    Bottom,
}

// ── Operation ───────────────────────────────────────────────────

/// WI-20261122-517Y5 — one goal of an operation's `requires` / `ensures` clause: its term, and
/// the span the goal is WRITTEN over, which is not always the term's. A parenthesized goal
/// `(x > 0)` converts to its inner term, and a named requirement slot `plus: Monoid[T]`
/// (WI-840) to its type alone; `written` is the goal's own node in the clause, parentheses and
/// binder included. A diagnostic about the term keeps the term's span; a reader that quotes
/// the clause as written reads this one.
#[derive(Debug, Clone, Copy)]
pub struct ContractGoal {
    pub term: ParseTermId,
    pub written: Span,
}

#[derive(Debug)]
pub struct Operation {
    pub visibility: Option<Visibility>,
    pub name: Name,
    /// Operation-level type parameters from `operation foo[A, B](...)`.
    /// Each declares a fresh logical variable scoped to the operation,
    /// addressable by name at call sites via `foo[A = Int, B = String](args)`.
    pub type_params: Vec<TypeParam>,
    pub params: Vec<Param>,
    pub return_type: TypeExpr,
    /// One entry per written `requires` clause, each its goals in order.
    pub requires: Vec<Vec<ContractGoal>>,
    /// One entry per written `ensures` clause, each its goals in order.
    pub ensures: Vec<Vec<ContractGoal>>,
    pub effects: Vec<Effect>,
    pub body: Option<ParseTermId>,
    /// WI-1070: the operation's OWN `{< … >}` blocks, in source order — the peer of
    /// [`AbstractSort::descriptions`] / [`SortWithBody::descriptions`], reaching the KB
    /// as `anthill.reflect.DescriptionInfo` facts from `load_operation`. The grammar
    /// always accepted the blocks; with no field to hold them the converter dropped
    /// the text in silence, so the single most documentation-worthy declaration in the
    /// language was the one that could not carry documentation attached to itself
    /// (§4.1 makes a description block "preserved as KB facts").
    pub descriptions: Vec<String>,
    pub meta: Option<MetaBlock>,
    /// Proposal 066 (WI-20260919-1Z3E7) — `Some(spec)` when the operation is written
    /// inside `provides spec :- goals where … end`, the provision's MEMBER block. The
    /// converter flattens a block into ordinary carrier operations (a member is still
    /// `Carrier.op`, found by the same rules), so this field is the whole trace of the
    /// block: it is what puts the provision's `:- goals` in scope for this body, and
    /// the absence of it is what keeps them out of every other body of the carrier.
    pub provision: Option<TypeExpr>,
    pub span: Span,
}

/// One declared operation type parameter: its NAME, and the DEFAULT its declaration may
/// give it (`[T = Int64]`, proposal 069 §1.3).
#[derive(Clone, Debug, PartialEq)]
pub struct TypeParam {
    pub name: Symbol,
    pub span: Span,
    /// Proposal 074 stage 8 (§6, H2) — a HIGHER-KINDED parameter's own parameters, written with
    /// the sort's spelling (`lift[F[T]]` ⟹ `[T]`), in declaration order; empty for a parameter
    /// of a type. They only count the constructor's parameters, which a sort at it lines up by
    /// order (H4): the loader makes the parameter a marked carrier with them as its members.
    pub members: Vec<(Symbol, Span)>,
    /// Proposal 069 §1.3 (stage 2, WI-20261023-GBH5F) — the type a call takes for this
    /// parameter where its inference leaves it unbound. Read by the loader, which resolves
    /// it in the operation's scope (`OperationTypeParamDefault`), and by the typer, which
    /// installs it where WI-270's unconstrained-parameter refusal used to be raised. Until
    /// this stage the form was refused at the converter (WI-850): an earlier `Option` here
    /// had no reader, and a defaulted declaration loaded exactly as the bare one.
    pub default: Option<TypeExpr>,
    /// WI-840 (proposal 058 §4.7): `Some(k)` when this parameter was declared as a
    /// NAMED requirement slot in the operation's `requires` clause list
    /// (`requires plus: Monoid[T]`) rather than in its `[…]` bracket; `k` is the
    /// slot's position among the operation's requirement GOALS in source order —
    /// the same order `Operation::requires` holds them.
    ///
    /// Everything else about the parameter is ordinary: the binder is a type
    /// parameter like any other, which is what puts a call-site `f[plus = AddM](…)`
    /// under §4.2's rule (1) with no new selection surface. Why a POSITION rather
    /// than the spec, and which list it indexes at each level, is stated once on the
    /// table that stores it — `KnowledgeBase::named_requirement_slots`.
    pub requirement_slot: Option<usize>,
}

#[derive(Debug)]
pub struct Param {
    pub name: Symbol,
    pub ty: TypeExpr,
    /// WI-727 (proposal 056): `true` for a VARIADIC CAPTURE parameter — one marked
    /// `...name: R` that collects every named argument not matched to a declared
    /// parameter into a single named-tuple record. At most one, trailing (enforced
    /// in the loader). `false` for an ordinary parameter.
    pub rest: bool,
    /// Proposal 069 §1.1 — the value a call takes for this parameter where it leaves
    /// the parameter out (`low: Int64 = 0`). Lowered by the loader in the operation's
    /// scope, checked by the typer at the declaration, and inserted into each call
    /// that omits the parameter, so every call reaches its callee at full arity.
    pub default: Option<ParseTermId>,
    pub span: Span,
}

// ── Const (proposal 039 / WI-084) ───────────────────────────────

/// A term-level named constant: `const NAME: T [= EXPR]`. Monomorphic and
/// carrier-independent by design — no params, type-params, or effects (contrast
/// `Operation`). The declared type `ty` is MANDATORY (part of the name's
/// contract; not an inference target); the `value` body is OPTIONAL — absent for
/// a host-supplied constant whose value comes from a registered reflect fn.
#[derive(Debug)]
pub struct Const {
    pub visibility: Option<Visibility>,
    pub name: Name,
    pub ty: TypeExpr,
    /// The defining expression (`= EXPR`), or `None` for a host-supplied const.
    pub value: Option<ParseTermId>,
    /// WI-1070: the const's own `{< … >}` blocks — the same hole `Operation` had, and
    /// closed the same way (`load_const` emits the `DescriptionInfo` facts).
    /// `const_declaration` was modeled on `operation_declaration` down to the leading
    /// `description` repeat, so it inherited the drop along with the shape.
    pub descriptions: Vec<String>,
    pub meta: Option<MetaBlock>,
    pub span: Span,
}

// ── Requires declaration ────────────────────────────────────────

#[derive(Debug)]
pub struct RequiresDecl {
    /// WI-840 (proposal 058 §4.7): the slot's BINDER — `Some(O)` for the named form
    /// `requires O: Ord[T]`, `None` for the anonymous `requires Ord[T]`. A named slot
    /// is a type PARAMETER of the enclosing sort; `convert_requires_items` carries
    /// the reasoning and does the splice.
    pub binder: Option<Name>,
    pub type_expr: TypeExpr,
    pub span: Span,
}

/// Proposal 062: `requires <goal>` on a sort — a goal over the sort's type parameters
/// that every instance of the sort must satisfy (`requires is_entity_of(Trust,
/// TrustLevel)`). An item of its own rather than a [`RequiresDecl`]: a goal names no
/// spec, and the requirement relation that a `RequiresDecl` feeds is read as subtyping
/// and dispatch, which a goal is not.
#[derive(Debug)]
pub struct SortGoalDecl {
    /// The goal as written, a call of a relation.
    pub goal: ParseTermId,
    pub span: Span,
}

// ── Sugar: entity, fact, constraint ─────────────────────────────

#[derive(Debug)]
pub struct Entity {
    pub visibility: Option<Visibility>,
    pub name: Name,
    pub fields: Vec<FieldDecl>,
    /// WI-1072: the constructor declaration's own `{< … >}` blocks.
    pub descriptions: Vec<String>,
    pub meta: Option<MetaBlock>,
    pub span: Span,
}

#[derive(Debug)]
pub struct Fact {
    /// WI-20261121-MVQP8 — the fact's label. A fact is written with none, so it is always
    /// the generated one, its head's name and a hash of its content (`n-K3M9Q2XA`, §4.1):
    /// a `Fact` symbol in its scope, the target of its descriptions.
    pub label: Name,
    pub descriptions: Vec<String>,
    pub term: ParseTermId,
    pub meta: Option<MetaBlock>,
    pub span: Span,
}

#[derive(Debug)]
pub struct Constraint {
    /// The constraint's label: the one written, or the one the converter generates for a
    /// constraint written without one, as for a rule (`big-K3M9Q2XA`, WI-20261121-MVQP8).
    pub label: Name,
    /// WI-1072: declaration descriptions target the constraint label.
    pub descriptions: Vec<String>,
    pub body: ConstraintBody,
    pub meta: Option<MetaBlock>,
    pub span: Span,
}

/// WI-023: the shape of a constraint. The plain `[head] [:- guard]` denial form,
/// a quantified form (`forall/some/one/lone/no ?x [: cond] -: body`), or an
/// aggregation form (`count/sum/min/max(?x: cond -: body) op bound`).
#[derive(Debug)]
pub enum ConstraintBody {
    /// `constraint [label:] head [:- guard]` — the invariant/denial form.
    /// `guard = None` is the bare always-checked invariant. This is the only
    /// form the loader currently stores as an inert `Constraint` fact (its
    /// historical behavior); the others lower to a `LogicalQuery` guard.
    Denial {
        head: Vec<ParseTermId>,
        guard: Option<Vec<ParseTermId>>,
    },
    /// `forall/some/one/lone/no ?x [: condition] -: body`. `condition` is the
    /// conjunction of patterns gating the binder (`None` = no gate, the bare binder);
    /// `body` is the nested constraint the bound rows must satisfy.
    Quantified {
        quantifier: Quantifier,
        /// `?x`. Its name is carried for reflection; the guard engine identifies the variable
        /// structurally, not by its name — so a written `condition` must write it, or the
        /// loader refuses the constraint (WI-20261202-Q6WV3).
        binder: QuantifierBinder,
        condition: Option<QuantifierCondition>,
        body: Box<ConstraintBody>,
    },
    /// A leaf query body — a conjunction of patterns reached as the `-: body`
    /// of a quantifier when that body is not itself quantified.
    Patterns(Vec<ParseTermId>),
    /// `count/sum/min/max(?x: condition -: body) op bound`. Parsed and carried
    /// faithfully, but the guard engine cannot yet evaluate aggregation, so the
    /// loader reports it as a loud "not yet enforced" error (WI-023 decision)
    /// rather than registering a vacuously-true guard.
    Aggregation {
        aggregate: Aggregate,
        var: String,
        condition: Vec<ParseTermId>,
        body: Vec<ParseTermId>,
        op: CompareOp,
        bound: ParseTermId,
    },
}

/// A quantifier's binder, the `?x` of `forall ?x …`.
#[derive(Debug)]
pub enum QuantifierBinder {
    /// `?`: it names no variable, and no condition can write it.
    Anonymous,
    Named {
        /// The name, without its `?`.
        name: String,
        /// The clause variable it names — the one every `?x` of the constraint shares (the
        /// converter's variable scope; a quantifier inside the constraint cannot bind the name
        /// again). `None` where the constraint writes the name nowhere else. The loader's
        /// refusal compares THIS, not the name: a field a goal leaves out is filled with a
        /// variable named after the field (WI-20261202-Q6WV3).
        var: Option<VarId>,
    },
}

impl QuantifierBinder {
    /// The name as the `LogicalQuery`'s `var` slot carries it: empty for `?`.
    pub fn name(&self) -> &str {
        match self {
            QuantifierBinder::Anonymous => "",
            QuantifierBinder::Named { name, .. } => name,
        }
    }
}

/// A quantifier's written condition, `forall ?x: <condition> -: …`.
#[derive(Debug)]
pub struct QuantifierCondition {
    /// Its goals, in written order (never empty: the grammar's `rule_body` is `commaSep1`).
    pub goals: Vec<ParseTermId>,
    /// The goals as written, on one line, comments dropped — for a refusal to quote
    /// (WI-20261202-Q6WV3; a goal's own parse span does not cover a prefix operator).
    pub text: String,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Quantifier {
    Forall,
    Some,
    One,
    Lone,
    No,
}

impl Quantifier {
    /// The keyword the quantifier is written with.
    pub fn keyword(self) -> &'static str {
        match self {
            Quantifier::Forall => "forall",
            Quantifier::Some => "some",
            Quantifier::One => "one",
            Quantifier::Lone => "lone",
            Quantifier::No => "no",
        }
    }

    /// The `LogicalQuery` constructor name this quantifier lowers to.
    pub fn logical_query_functor(self) -> &'static str {
        match self {
            Quantifier::Forall => "forall_q",
            Quantifier::Some => "some_q",
            Quantifier::One => "one_q",
            Quantifier::Lone => "lone_q",
            Quantifier::No => "no_q",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aggregate {
    Count,
    Sum,
    Min,
    Max,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompareOp {
    Le,
    Ge,
    Lt,
    Gt,
    Eq,
    Ne,
}

// ── Sugar: blocks ───────────────────────────────────────────────

#[derive(Debug)]
pub struct OperationBlock {
    pub entries: Vec<Operation>,
    pub span: Span,
}

#[derive(Debug)]
pub struct RuleBlock {
    pub entries: Vec<Rule>,
    pub span: Span,
}

// ── Describe ────────────────────────────────────────────────────

#[derive(Debug)]
pub struct Describe {
    pub target: Name,
    pub contents: Vec<String>,
    pub span: Span,
}

// ── Common ──────────────────────────────────────────────────────

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    Internal,
    Public,
}

#[derive(Debug)]
pub struct Effect {
    pub type_expr: TypeExpr,
}

#[derive(Debug)]
pub struct MetaBlock {
    pub entries: Vec<MetaEntry>,
}

#[derive(Debug)]
pub struct MetaEntry {
    pub key: Name,
    pub value: ParseTermId,
}

// ── Proof construct (proposal 025) ──────────────────────────────

#[derive(Debug)]
pub struct ProofDecl {
    /// Name of the rule (or operation contract clause) being proved.
    pub target: Name,
    pub strategy: Option<ProofStrategy>,
    pub body: Option<ProofBody>,
    /// Cited-lemma rule names from the optional `using <name-list>`
    /// clause. The prove driver resolves each to a rule QN, renders
    /// the cited rule's body, and injects the result as
    /// `ProofConfig.assumptions` clauses for the discharge of this
    /// proof. Empty when the clause is absent.
    pub using: Vec<Name>,
    pub span: Span,
}

#[derive(Debug)]
pub struct ProofStrategy {
    /// "derivation" | "z3" | "test" | tool name
    pub name: Symbol,
    /// Optional tool args, named or positional. Each ParseTermId points into
    /// the file's SimpleTermStore. Named args are stored as
    /// `Term::FnArg::Named { name, value }` already.
    ///
    /// Legacy field. New consumers should read `tactic` (proposal 025.1
    /// Phase 2 IR). Kept for backwards compat with anthill-cli's
    /// dispatch path.
    pub args: Vec<ParseTermId>,
    /// Typed tactic term (proposal 025.1). Populated for `by z3(...)`
    /// blocks. For other strategies (derivation, test, ...) this is
    /// `None`. The conversion treats `by z3(logic: "LRA")` as the
    /// shorthand `by z3(tactic: smt(logic: "LRA"))`, so the field is
    /// always populated for `z3` even on the legacy syntax.
    pub tactic: Option<Tactic>,
    pub span: Span,
}

// ── Tactic IR (proposal 025.1 Phase 2) ──────────────────────────

/// A tactic term. Tactic terms are either bare identifiers (`smt`,
/// `simplify`), function applications (`smt(logic: "LRA")`,
/// `then(smt, qe)`), the `raw(...)` escape, or a `mapping` block.
#[derive(Debug, Clone)]
pub enum Tactic {
    /// Bare identifier — equivalent to a no-arg application.
    Bare(Symbol),
    /// `name(arg1, arg2, ...)` — covers `smt(...)`, `then(...)`,
    /// `or_else(...)`, `repeat(t, times: N)`, `induction(over: ...)`,
    /// `ranking(...)` and any pass-through Z3 tactic. The interpreter
    /// (Phase 3+) inspects the name and shape.
    App(Symbol, Vec<TacticArg>),
    /// `raw("(tactic-expr)")` — verbatim splice into Z3 input.
    Raw(String),
    /// `mapping { src -> tgt, ... }`.
    Mapping(MappingBlock),
}

#[derive(Debug, Clone)]
pub struct TacticArg {
    /// `Some(name)` for named args (`logic:`, `times:`, `over:`),
    /// `None` for positional args (combinator children, `raw`'s string).
    pub name: Option<Symbol>,
    pub value: TacticArgValue,
}

#[derive(Debug, Clone)]
pub enum TacticArgValue {
    Tactic(Box<Tactic>),
    String(String),
    Int(i64),
    Bool(bool),
    /// A `name`-shaped reference (e.g. `over: TransponderState`).
    /// Resolution happens at tactic-execution time.
    Name(Name),
}

#[derive(Debug)]
pub enum ProofBody {
    /// `:- hint1, hint2` — guided search hints (rule-name terms).
    Hints(Vec<ParseTermId>),
    /// `query "..."` (+ optional mapping block) — explicit external query.
    Query {
        text: String,
        mapping: Option<MappingBlock>,
    },
    /// Structured proof body (proposal 031): a sequence of inner step
    /// rules each carrying its own discharge tactic, plus an optional
    /// concluding `using ... by ...` clause that discharges the
    /// enclosing lemma's head under the accumulated step hypotheses.
    Structured {
        steps: Vec<ProofStep>,
        conclude: Option<ConcludeClause>,
    },
}

/// One step inside a structured proof body. The step is structurally
/// a single-arrow rule (proposal 032) plus optional `using` cites and
/// a mandatory `by <tactic>` discharge.
#[derive(Debug)]
pub struct ProofStep {
    pub rule: Rule,
    pub using: Vec<Name>,
    pub strategy: ProofStrategy,
    pub span: Span,
}

/// The trailing `[using ...] by <tactic>` clause that discharges the
/// enclosing proof's lemma under accumulated step hypotheses.
#[derive(Debug)]
pub struct ConcludeClause {
    pub using: Vec<Name>,
    pub strategy: ProofStrategy,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct MappingBlock {
    pub entries: Vec<MappingEntry>,
}

#[derive(Debug, Clone)]
pub struct MappingEntry {
    pub source: Name,
    /// rendered as a string in tool space (operator, identifier, etc.)
    pub target: String,
}

// ── Provides construct (proposal 025) ───────────────────────────

/// `provides Spec[T = X]` inside a sort/enum body.
/// Declares the enclosing sort satisfies the spec.
#[derive(Debug)]
pub struct ProvidesClause {
    pub spec: TypeExpr,
    /// WI-869 (058 §3.8) — the `:- goals` tail: conditions scoped to THIS provision
    /// instead of to the whole sort. Empty for the unconditioned form, which is what
    /// keeps every existing provision byte-identical.
    pub conditions: Vec<ProvisionConditionDecl>,
    /// WI-862 (058 §3.6, §4) — the `default` leading modifier. Sugar for the
    /// `DefaultProvider` row naming the ENCLOSING sort as this `(spec, carrier)`'s
    /// fallback; the carrier is not written here because 058 §3.6 derives it from the
    /// provision itself, which is precisely this clause.
    pub is_default: bool,
    /// Proposal 077 (kernel-language §8.7) — the clause's `where` block, by the names of the
    /// rules it writes (`fill`, a helper's), as written: `None` for a `provides` line with no
    /// block, which takes the sort's own rules of the names its spec declares; `Some` for a
    /// clause written with one, empty where the block writes operations alone.
    pub block_rules: Option<Vec<Symbol>>,
    pub span: Span,
}

/// One condition of a `provides … :- …` tail.
#[derive(Debug)]
pub struct ProvisionConditionDecl {
    /// WI-20261130-C77F3 — `Some(O)` for `O: Ord[T]`: the condition holds where the
    /// provider a type binds at the providing sort's named requirement slot `O` provides
    /// the spec. `None` for the plain `Ord[T]`, a requirement of the provision any
    /// provider answers.
    pub slot: Option<Name>,
    pub spec: TypeExpr,
}

/// Standalone `provides Spec language <lang> ... end` block.
#[derive(Debug)]
pub struct ProvidesBlock {
    pub spec: TypeExpr,
    pub language: Symbol,
    pub items: Vec<ProvidesItem>,
    pub span: Span,
}

#[derive(Debug)]
pub enum ProvidesItem {
    Rule(Rule),
    RuleBlock(RuleBlock),
    Fact(Fact),
    /// WI-862 (058 §4) — a nested spec claim, `provides PartialEq[T = Bool]` inside a
    /// `provides Bool language rust … end` binding block. The non-deprecated spelling of
    /// what [`ProvidesItem::Fact`] carried here: the block opens the CARRIER's scope, so
    /// both record a provision OF THE CARRIER.
    ProvidesClause(ProvidesClause),
    Proof(ProofDecl),
    Artifact(String),
    Carrier(Vec<CarrierBinding>),
    NamespaceMap(Vec<NamespaceMapEntry>),
    OperationMap(Vec<OperationMapEntry>),
    ConstMap(Vec<ConstMapEntry>),
}

#[derive(Debug)]
pub struct CarrierBinding {
    pub anthill_param: Symbol,
    pub host_type: ParseTermId,
}

#[derive(Debug)]
pub struct NamespaceMapEntry {
    pub anthill_namespace: Symbol,
    pub host_module: ParseTermId,
}

/// WI-876 — one `operation_map { compare: "ordered_compare" }` entry: the SHORT
/// name of an operation the block's carrier declares, and the host function that
/// realizes it. The operation-level peer of [`CarrierBinding`].
#[derive(Debug)]
pub struct OperationMapEntry {
    pub operation: Symbol,
    pub host_fn: ParseTermId,
}

/// WI-889 — one `const_map { infinity: "…" }` entry: the SHORT name of a bodyless
/// `const` the block's carrier declares, and the host expression that realizes it.
/// The const-level peer of [`OperationMapEntry`] — a `const` is not an operation, so
/// it cannot ride `operation_map`, whose reader refuses a non-operation (WI-876).
#[derive(Debug)]
pub struct ConstMapEntry {
    pub const_name: Symbol,
    pub host_fn: ParseTermId,
}

// ── Stage 0: import tools ───────────────────────────────────────
