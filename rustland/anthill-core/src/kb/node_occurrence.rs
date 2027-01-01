/// NodeOccurrence — KB-side positional wrapper for source content.
///
/// Per `docs/design/occurrence-as-value-type.md`. Replaces the arena+ID
/// the legacy occurrence side-table model: every child slot in an `Expr` is a
/// `Rc<NodeOccurrence>`, alternating `NodeOccurrence ⇄ NodeKind ⇄ Expr ⇄ NodeOccurrence`
/// all the way down. The tree is `Rc`-linked from the start so reflection
/// bindings are cheap (`Rc::clone`), eval can stash on its frame stack
/// without lifetime threading, and cross-pass identity is `Rc::ptr_eq`.
use smallvec::SmallVec;
use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::intern::Symbol;
use crate::parse::desugar_target as dt;
use crate::span::SourceSpan;

pub use super::occurrence::PassId;
use super::subst::Substitution;
use super::term::{Literal, Term, TermId, Var, VarId};
use super::typing::get_named_arg;
use super::{KnowledgeBase, RuleId};
use super::term_view::{TermView, ViewHead, ViewItem};
use crate::eval::value::Value;

// ── Origin ──────────────────────────────────────────────────────

/// Provenance of an `Expr`-kind occurrence — `Source` for user-written,
/// `Synthesized { from, by }` for those produced by a later pass with a
/// back-pointer (Rc, not ID) to the originating source occurrence and the
/// pass that synthesized it.
#[derive(Clone, Debug)]
pub enum OccurrenceOrigin {
    Source,
    Synthesized {
        from: Rc<NodeOccurrence>,
        by: PassId,
        /// The rule whose text this node is, when the node is the text of a rewrite
        /// spliced at `from`. `None` for a node a pass built, which has no text of its
        /// own. Read through [`NodeOccurrence::rewritten_by`].
        written_by: Option<RuleId>,
    },
}

// ── ApplyDispatch ───────────────────────────────────────────────

/// WI-1037 — what an apply site's `CallClass` tells a CALLER to do, decoded by
/// [`NodeOccurrence::apply_dispatch`].
///
/// The distinction that matters is not "which impl" but **whether the callee can be
/// entered without a requirement dictionary**. `classify_pin_or_apply_within` already
/// decides exactly that — it writes `ConcreteApplyWithin` the moment
/// `op_reads_requirement_slots(impl_sort)` and `PinNow` otherwise — and this type is
/// that decision carried to the consumer instead of being flattened into an
/// `Option<Symbol>` that both engines then had to re-derive by convention.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ApplyDispatch {
    /// `PinNow`: call this impl directly. Its parent sort reads no requirement
    /// slots, so a caller with no frame at all — the resolver's structural fold —
    /// may run it.
    Pin(Symbol),
    /// `ConcreteApplyWithin`: this impl is the target, but its parent sort reads
    /// requirement slots, so running it needs a dictionary installed in its frame. A
    /// caller that cannot install one must NOT fold it and must not fall back to the
    /// spelled functor either — the spelled functor is the spec op, whose body is the
    /// DEFAULT, and running that is the wrong answer rather than a missing one.
    NeedsDict(Symbol),
    /// No classification (a hand-built KB, a query goal the typer never saw), or a
    /// class that names no operation a caller may enter. Callers keep the functor
    /// the site is spelled with.
    Unclassified,
}

// ── NodeOccurrence ──────────────────────────────────────────────

/// Proposal 077 S3.5b — what a clause's typing wrote on a goal it cites
/// ([`NodeOccurrence::column_types`]): the goal's application with each argument the type its
/// relation's column is at there, and whether the typing refused the goal — for what an
/// argument writes, or for a type it leaves open. 077 S3.5d: a goal the typing refused is not
/// refused again where its routing finds nothing to pass; and `unheld`, whether the routing
/// refused it for a type its clause holds no `SortDomain` at, is not refused again where a
/// citation of the clause reads the goals that pass nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GoalColumnStamp {
    pub columns: TermId,
    pub refused: bool,
    pub unheld: bool,
}

/// Positional wrapper. Carries span + owner around content; the inner
/// `NodeKind` discriminates what kind of content (expression, rule head,
/// future kinds).
#[derive(Debug)]
pub struct NodeOccurrence {
    pub kind: NodeKind,
    pub span: SourceSpan,
    /// Symbol of the enclosing declaration (operation, rule label, ...).
    /// `None` for top-level / unknown context.
    pub owner: Option<Symbol>,
}

/// Iterative `Drop` for `NodeOccurrence`. The default Drop walks
/// every child `Rc<NodeOccurrence>` recursively, which costs one
/// host stack frame per source nesting level — fine for shallow
/// expressions but blows the default 2 MiB debug-build stack on the
/// 624-line typing_pass_spec.anthill (deeply nested let / match /
/// lambda chains). This implementation drains the entire subtree into
/// an explicit work stack: each iteration pops an `Rc`, tries to
/// unwrap it, and steals the unwrapped node's children before the
/// node drops naturally. Because we steal first, the natural Drop on
/// the unwrapped node finds an emptied `kind` and adds no further
/// frames; total host stack stays bounded at ~2 frames regardless of
/// source nesting.
impl Drop for NodeOccurrence {
    fn drop(&mut self) {
        let mut stack: Vec<Rc<NodeOccurrence>> = Vec::new();
        drain_node(self, &mut stack);
        while let Some(rc) = stack.pop() {
            if let Ok(mut inner) = Rc::try_unwrap(rc) {
                drain_node(&mut inner, &mut stack);
                // inner drops here; its kind has been emptied so the
                // recursive call into this Drop finds nothing to drain.
            }
            // Otherwise the Rc is shared — decrementing it leaves the
            // inner alive, no recursion to bound.
        }
    }
}

/// Extract every direct `Rc<NodeOccurrence>` child of `occ` into the
/// caller's work stack, replacing each slot with an empty
/// `Vec`/placeholder so the natural Drop of `occ` finds nothing to
/// recurse through.
fn drain_node(occ: &mut NodeOccurrence, stack: &mut Vec<Rc<NodeOccurrence>>) {
    match &mut occ.kind {
        NodeKind::Expr { expr, origin, .. } => {
            if let OccurrenceOrigin::Synthesized { from, .. } = origin {
                let placeholder = NodeOccurrence::new_expr(Expr::Bottom, empty_span(), None);
                stack.push(std::mem::replace(from, placeholder));
            }
            drain_expr_children(expr, stack);
        }
        NodeKind::Pattern { pattern, type_ann } => {
            // WI-819: the annotation is an occurrence child like any other —
            // drain it so a deeply nested type can't overflow the iterative Drop.
            if let Some(t) = type_ann.take() {
                stack.push(t);
            }
            drain_pattern_children(pattern, stack);
        }
        NodeKind::Type(tn) => drain_type_node(tn, stack),
        NodeKind::EffectExpr(en) => drain_effect_expr_node(en, stack),
        NodeKind::RuleHead { .. } => {}
    }
}

/// WI-342: steal the one `Rc<NodeOccurrence>` a poisoned [`TypeChild`] holds
/// onto the work stack, leaving a trivially-dropped placeholder behind — so
/// the iterative `Drop` bounds host-stack depth over a `Type`/`EffectExpr`
/// spine just as it does over `Expr`/`Pattern`. A ground child holds only a
/// `TermId` (no `Rc`, nothing to drain).
fn drain_type_child(child: &mut TypeChild, stack: &mut Vec<Rc<NodeOccurrence>>) {
    if let TypeChild::Node(rc) = child {
        let placeholder = NodeOccurrence::new_expr(Expr::Bottom, empty_span(), None);
        stack.push(std::mem::replace(rc, placeholder));
    }
}

/// WI-342: drain every `Rc<NodeOccurrence>` child of a [`TypeNode`] — the
/// `denoted` value occurrence and each poisoned `TypeChild` — mirroring
/// [`drain_expr_children`] for the `Type` carrier.
fn drain_type_node(tn: &mut TypeNode, stack: &mut Vec<Rc<NodeOccurrence>>) {
    match tn {
        // WI-20260904-02ERR: a leaf owns no `Rc`, so there is nothing to drain.
        TypeNode::Var(_) => {}
        TypeNode::Aliased { stands_for, .. } | TypeNode::Defaulted { stands_for, .. } => {
            drain_type_child(stands_for, stack)
        }
        TypeNode::Denoted { value } => {
            let placeholder = NodeOccurrence::new_expr(Expr::Bottom, empty_span(), None);
            stack.push(std::mem::replace(value, placeholder));
        }
        TypeNode::Parameterized { base, bindings } => {
            drain_type_child(base, stack);
            for (_, c) in bindings.iter_mut() {
                drain_type_child(c, stack);
            }
        }
        TypeNode::EffectsRows { effects_expr } => drain_type_child(effects_expr, stack),
        // `binders` is a `Value`-carried list of `denoted` places, whose `Value::Node`
        // leaves have their own iterative `Drop` — `NamedTuple`'s reason; nothing to hoist.
        TypeNode::Arrow {
            param,
            result,
            effects,
            binders: _,
        } => {
            drain_type_child(param, stack);
            drain_type_child(result, stack);
            drain_type_child(effects, stack);
        }
        TypeNode::ExprCarried { value, member } => {
            drain_type_child(value, stack);
            drain_type_child(member, stack);
        }
        TypeNode::NamedTuple { .. } => {
            // WI-361: `fields` is a `Value`-carried `List[TypeField]`. Its poisoned
            // leaves are `Value::Node`s whose own `Drop` is already iterative, and
            // the `Value::Entity` cons spine is shallow (tuple arity) — so there is
            // nothing to hoist onto the work stack here.
        }
        // WI-1083: the `body` is the deep child and is hoisted; `binders` is a
        // `Value`-carried list of bare variable terms — no `Value::Node` leaves at
        // all — so it needs no hoist, for `NamedTuple`'s reason one step stronger.
        // (c)'s `context` rides the same way: a `Value`-carried list whose `Value::Node`
        // leaves, if any, have their own iterative `Drop` — `NamedTuple`'s reason exactly.
        TypeNode::PolyType {
            binders: _,
            context: _,
            body,
        } => drain_type_child(body, stack),
    }
}

/// WI-342: drain every poisoned-child `Rc<NodeOccurrence>` of an
/// [`EffectExprNode`].
fn drain_effect_expr_node(en: &mut EffectExprNode, stack: &mut Vec<Rc<NodeOccurrence>>) {
    match en {
        EffectExprNode::Merge { left, right } => {
            drain_type_child(left, stack);
            drain_type_child(right, stack);
        }
        EffectExprNode::Present { label } | EffectExprNode::Absent { label } => {
            drain_type_child(label, stack)
        }
        EffectExprNode::Guarded { label, guard: _ } => {
            drain_type_child(label, stack);
            // `guard` is a `Value`-carried `List[reflect.Term]`; its `Value::Node`
            // leaves Drop iteratively and the cons spine is shallow — nothing to
            // hoist onto the work stack (as `TypeNode::NamedTuple`'s `fields`).
        }
        EffectExprNode::Open { tail } => drain_type_child(tail, stack),
        EffectExprNode::EmptyRow => {}
    }
}

/// WI-318: mirror of `drain_expr_children` for `Pattern`. Steals each
/// `Rc<NodeOccurrence>` child slot (sub-patterns + the Var `type_ann`)
/// into the caller's work stack, replacing each with an emptied
/// container so the natural `Drop` on the unwrapped node finds nothing
/// to recurse through.
fn drain_pattern_children(pat: &mut Pattern, stack: &mut Vec<Rc<NodeOccurrence>>) {
    match pat {
        // WI-819: `type_ann` moved to the enclosing occurrence; the caller
        // (`drain_node`) drains it alongside this call.
        Pattern::Var { .. } | Pattern::Wildcard | Pattern::Literal { .. } => {}
        Pattern::Constructor {
            pos_args,
            named_args,
            ..
        } => {
            for c in std::mem::take(pos_args) {
                stack.push(c);
            }
            for (_, c) in std::mem::take(named_args) {
                stack.push(c);
            }
        }
        // WI-803: `labels` holds Symbols — no Rc children to drain.
        Pattern::Tuple { positional, .. } => {
            for c in std::mem::take(positional) {
                stack.push(c);
            }
        }
    }
}

/// Steal every child `Rc<NodeOccurrence>` slot of `expr`, pushing the
/// owned Rcs onto `stack`. Vec-backed slots use `mem::take` (one
/// pointer swap per Vec, regardless of length); single-Rc slots use
/// `mem::replace` with a fresh `Expr::Bottom` placeholder. The
/// non-destructive [`for_each_child`] walker can't share this body
/// because routing it through a per-child callback would force one
/// slot replacement per Vec element instead of one per Vec — material
/// for the Drop hot path.
fn drain_expr_children(expr: &mut Expr, stack: &mut Vec<Rc<NodeOccurrence>>) {
    let mk_placeholder = || NodeOccurrence::new_expr(Expr::Bottom, empty_span(), None);
    match expr {
        Expr::Apply {
            pos_args,
            named_args,
            type_args,
            ..
        } => {
            for c in std::mem::take(pos_args) {
                stack.push(c);
            }
            for (_, c) in std::mem::take(named_args) {
                stack.push(c);
            }
            // WI-342 S4b: a denoted-bearing type-arg is a `Value::Node`
            // occurrence — drain it (symmetric with `Let.type_annotation`).
            for (_, v) in std::mem::take(type_args) {
                if let Value::Node(occ) = v {
                    stack.push(occ);
                }
            }
        }
        Expr::Constructor {
            pos_args,
            named_args,
            ..
        }
        | Expr::Instantiation {
            pos_args,
            named_args,
            ..
        }
        // Proposal 055: a type value's type ARGUMENTS are ordinary child
        // occurrences, so they drain like any other argument list.
        | Expr::TypeValue {
            pos_args,
            named_args,
            ..
        } => {
            for c in std::mem::take(pos_args) {
                stack.push(c);
            }
            for (_, c) in std::mem::take(named_args) {
                stack.push(c);
            }
        }
        Expr::If {
            condition,
            then_branch,
            else_branch,
        } => {
            stack.push(std::mem::replace(condition, mk_placeholder()));
            stack.push(std::mem::replace(then_branch, mk_placeholder()));
            stack.push(std::mem::replace(else_branch, mk_placeholder()));
        }
        // WI-819: three children, no annotation slot — the `: T` rides the
        // PATTERN occurrence and is drained by `drain_node`'s Pattern arm.
        Expr::Let {
            pattern,
            value,
            body,
        } => {
            stack.push(std::mem::replace(pattern, mk_placeholder()));
            stack.push(std::mem::replace(value, mk_placeholder()));
            stack.push(std::mem::replace(body, mk_placeholder()));
        }
        Expr::Match {
            scrutinee,
            branches,
        } => {
            stack.push(std::mem::replace(scrutinee, mk_placeholder()));
            for mut b in std::mem::take(branches) {
                stack.push(std::mem::replace(&mut b.pattern, mk_placeholder()));
                stack.push(std::mem::replace(&mut b.body, mk_placeholder()));
                if let Some(g) = b.guard.take() {
                    stack.push(g);
                }
            }
        }
        Expr::Lambda { param, body } => {
            stack.push(std::mem::replace(param, mk_placeholder()));
            stack.push(std::mem::replace(body, mk_placeholder()));
        }
        Expr::Proof { conclude, body, .. } => {
            if let Some(c) = conclude.take() {
                stack.push(c);
            }
            stack.push(std::mem::replace(body, mk_placeholder()));
        }
        Expr::LambdaWithin {
            param,
            body,
            requirements,
        } => {
            stack.push(std::mem::replace(param, mk_placeholder()));
            stack.push(std::mem::replace(body, mk_placeholder()));
            for r in std::mem::take(requirements) {
                stack.push(r);
            }
        }
        Expr::ListLit(es) | Expr::SetLit(es) => {
            for e in std::mem::take(es) {
                stack.push(e);
            }
        }
        Expr::TupleLit { positional, named } => {
            for e in std::mem::take(positional) {
                stack.push(e);
            }
            for (_, e) in std::mem::take(named) {
                stack.push(e);
            }
        }
        Expr::HoApply { predicate, args } => {
            stack.push(std::mem::replace(predicate, mk_placeholder()));
            for a in std::mem::take(args) {
                stack.push(a);
            }
        }
        Expr::DotApply {
            receiver,
            pos_args,
            named_args,
            type_args,
            ..
        } => {
            stack.push(std::mem::replace(receiver, mk_placeholder()));
            for c in std::mem::take(pos_args) {
                stack.push(c);
            }
            for (_, c) in std::mem::take(named_args) {
                stack.push(c);
            }
            for (_, v) in std::mem::take(type_args) {
                if let Value::Node(occ) = v {
                    stack.push(occ);
                }
            }
        }
        Expr::ApplyWithin {
            args,
            named_args,
            requirements,
            type_args,
            ..
        } => {
            for a in std::mem::take(args) {
                stack.push(a);
            }
            for (_, a) in std::mem::take(named_args) {
                stack.push(a);
            }
            for r in std::mem::take(requirements) {
                stack.push(r);
            }
            // WI-342 S4b: drain any denoted-bearing (`Value::Node`) type-arg.
            for (_, v) in std::mem::take(type_args) {
                if let Value::Node(occ) = v {
                    stack.push(occ);
                }
            }
        }
        Expr::HoApplyWithin {
            predicate,
            args,
            requirements,
        } => {
            stack.push(std::mem::replace(predicate, mk_placeholder()));
            for a in std::mem::take(args) {
                stack.push(a);
            }
            for r in std::mem::take(requirements) {
                stack.push(r);
            }
        }
        Expr::ConstructorWithin {
            pos_args,
            named_args,
            requirements,
            ..
        } => {
            for c in std::mem::take(pos_args) {
                stack.push(c);
            }
            for (_, c) in std::mem::take(named_args) {
                stack.push(c);
            }
            for r in std::mem::take(requirements) {
                stack.push(r);
            }
        }
        Expr::RequirementAtSort { chain, .. } => {
            stack.push(std::mem::replace(chain, mk_placeholder()));
        }
        Expr::Dictionary { subs, .. } => {
            for r in std::mem::take(subs) {
                stack.push(r);
            }
        }
        Expr::Const(_)
        | Expr::Spliced(_)
        | Expr::Ref(_)
        | Expr::Ident(_)
        | Expr::Var(_)
        | Expr::Bottom
        | Expr::VarRef { .. } => {}
    }
}

impl NodeOccurrence {
    /// Build a source-origin expression occurrence.
    pub fn new_expr(expr: Expr, span: SourceSpan, owner: Option<Symbol>) -> Rc<Self> {
        Self::new_expr_dot_chain(expr, span, owner, false)
    }

    /// WI-20260902-4NEKZ — [`Self::new_expr`], recording whether this node is the
    /// converter's own dot desugaring (see the `dot_chain` field).
    ///
    /// TWO callers can pass `true`, and they do NOT have the same authority. The loader's
    /// own stamp at the end of `build_body_atom_occurrence` reads the parse term's
    /// `is_minted` bit directly and is exact — and since WI-20260902-2SZ88 that is the
    /// path every ENTITY CONSTRUCTOR takes, because [`crate::kb::load`]'s
    /// `entity_ctor_expr` builds one from its parse node rather than re-deriving it from
    /// its term.
    ///
    /// WI-753 RETIRED THE SECOND CALLER. [`build_frame`]'s `UnknownFn` arm used to read a
    /// `HashSet<TermId>` filled by `Loader::parse_dot_chain_table`, whose hash-consed key
    /// forced a set difference that withheld the bit on a collision. Every written node is
    /// now built by the loader from its parse node, so the bit is stamped exactly or — for
    /// a materialized term, which the author never wrote — not at all; a reflect form the
    /// loader built and [`rebuild_reflect_node`] re-reads keeps its node's own bit.
    pub fn new_expr_dot_chain(
        expr: Expr,
        span: SourceSpan,
        owner: Option<Symbol>,
        dot_chain: bool,
    ) -> Rc<Self> {
        Self::new_expr_written(expr, span, owner, dot_chain, false)
    }

    /// [`Self::new_expr_dot_chain`], recording also whether the node was written without
    /// parentheses (see the `paren_less` field).
    pub fn new_expr_written(
        expr: Expr,
        span: SourceSpan,
        owner: Option<Symbol>,
        dot_chain: bool,
        paren_less: bool,
    ) -> Rc<Self> {
        Self::new_source_expr(expr, span, owner, dot_chain, paren_less, false)
    }

    /// A compound expression the loader built from its syntax (see the `compound_syntax`
    /// field).
    pub(crate) fn new_compound_syntax(expr: Expr, span: SourceSpan) -> Rc<Self> {
        Self::new_source_expr(expr, span, None, false, false, true)
    }

    fn new_source_expr(
        expr: Expr,
        span: SourceSpan,
        owner: Option<Symbol>,
        dot_chain: bool,
        paren_less: bool,
        compound_syntax: bool,
    ) -> Rc<Self> {
        Rc::new(NodeOccurrence {
            kind: NodeKind::Expr {
                expr,
                origin: OccurrenceOrigin::Source,
                dot_chain,
                paren_less,
                compound_syntax,
                classification: RefCell::new(None),
                op_dicts: RefCell::new(SmallVec::new()),
                closure_dicts: RefCell::new(SmallVec::new()),
                    clause_condition: Cell::new(None),
                    fact_key: Cell::new(None),
                    column_types: Cell::new(None),
                inferred_type: RefCell::new(None),
                lowered_receiver: RefCell::new(None),
                instance_conversion: RefCell::new(None),
                call_params: RefCell::new(None),
                instance_binders: RefCell::new(None),
                call_requirements: RefCell::new(None),
            },
            span,
            owner,
        })
    }

    /// WI-20260902-4NEKZ — is this node the converter's own desugaring of a dot? See the
    /// `dot_chain` field for what the question is and why shape cannot answer it.
    pub fn is_dot_chain(&self) -> bool {
        matches!(
            &self.kind,
            NodeKind::Expr {
                dot_chain: true,
                ..
            }
        )
    }

    /// Was this node written without parentheses? See the `paren_less` field.
    pub fn is_paren_less(&self) -> bool {
        matches!(
            &self.kind,
            NodeKind::Expr {
                paren_less: true,
                ..
            }
        )
    }

    /// Is this compound expression the one its syntax wrote? See the `compound_syntax`
    /// field.
    pub fn is_compound_syntax(&self) -> bool {
        matches!(
            &self.kind,
            NodeKind::Expr {
                compound_syntax: true,
                ..
            }
        )
    }

    /// WI-502 Step 3 — rebuild THIS `Expr` occurrence with a new `expr`,
    /// PRESERVING the typer-stamped `inferred_type` (and the `Synthesized`
    /// provenance origin). Every occurrence-rebuild path — De Bruijn open/close,
    /// substitution, simp reassembly — must use this instead of a bare
    /// `new_expr`/`synthesized_expr`, which hard-reset `inferred_type` to `None`:
    /// the "original WI-502 bug" that dropped the stamped type the instant a
    /// body was opened/renamed during resolution, so the occurrence sort-head read
    /// over the opened body read `None`.
    ///
    /// The carry is VERBATIM (σ is NOT applied to the type). That is sound for the
    /// occurrence sort-head read (`sort_functor_of_view` over `inferred_type`, e.g.
    /// the typer's `@[simp]` firing guard), which returns the type's SORT HEAD —
    /// invariant under the type-parameter refinement a child substitution performs
    /// (`cons(?h,?t): List[?T]` keeps head `List`). A node whose head is itself a
    /// type-var widens to `None`, never a stale concrete sort — so there is no
    /// silent drift (the M6 refresh-boundary guarantee holds by head-only reads,
    /// not by re-deriving the type, which is the deferred compute-once entry).
    /// On a non-`Expr` self (no `inferred_type` slot) the carry is a no-op.
    ///
    /// WI-1026 added the `CallClass` to what is carried — see
    /// [`carry_typer_stamps_from`](Self::carry_typer_stamps_from).
    /// WI-20260820-5R2XT — THE SPAN IS THIS NODE'S OWN, not `from`'s. It used to come
    /// from `from`, via [`Self::synthesized_expr`], which was indistinguishable while the
    /// two were always equal: every synthesized node was BUILT by `synthesized_expr`, and
    /// that constructor copies `from.span`. [`Self::reparented_from`] is the first
    /// constructor for which they differ — it changes what a node is an expansion OF
    /// without moving where it is — so a rebuild through `from` would have silently
    /// carried the re-parented node's location back onto its template, undoing
    /// WI-20260819-33H3P's answer at the next `@[simp]` reassembly / De Bruijn open. A
    /// rebuild of THIS occurrence keeps THIS occurrence's location, which is also what
    /// this method's name and its non-synthesized arm already said.
    pub fn rebuilt_expr(&self, expr: Expr) -> Rc<Self> {
        let rebuilt = match &self.kind {
            NodeKind::Expr {
                origin:
                    OccurrenceOrigin::Synthesized {
                        from,
                        by,
                        written_by,
                    },
                ..
            } => Rc::new(NodeOccurrence {
                kind: NodeKind::Expr {
                    expr,
                    origin: OccurrenceOrigin::Synthesized {
                        from: Rc::clone(from),
                        by: *by,
                        written_by: *written_by,
                    },
                    // WI-20260902-4NEKZ: CARRIED, like the origin beside it. A rebuild
                    // (De Bruijn open/close, substitution, `@[simp]` reassembly) is the
                    // same node with new children; dropping the bit here would make a
                    // rule body's dot chain stop reading as one the first time the
                    // resolver opened it — the silent-loss shape `inferred_type` was
                    // fixed for at WI-502.
                    dot_chain: self.is_dot_chain(),
                    paren_less: self.is_paren_less(),
                    compound_syntax: self.is_compound_syntax(),
                    classification: RefCell::new(None),
                    op_dicts: RefCell::new(SmallVec::new()),
                    closure_dicts: RefCell::new(SmallVec::new()),
                    clause_condition: Cell::new(None),
                    fact_key: Cell::new(None),
                    column_types: Cell::new(None),
                    inferred_type: RefCell::new(None),
                    lowered_receiver: RefCell::new(None),
                    instance_conversion: RefCell::new(None),
                    call_params: RefCell::new(None),
                    instance_binders: RefCell::new(None),
                    call_requirements: RefCell::new(None),
                },
                span: self.span,
                owner: self.owner,
            }),
            _ => NodeOccurrence::new_source_expr(
                expr,
                self.span,
                self.owner,
                self.is_dot_chain(),
                self.is_paren_less(),
                self.is_compound_syntax(),
            ),
        };
        rebuilt.carry_typer_stamps_from(self);
        rebuilt
    }

    /// WI-20260820-5R2XT — the name the AUTHOR wrote at this call site, when a MACRO
    /// lowered it into a call to something else: walk the provenance chain to the first
    /// `Source` ancestor and read its head.
    ///
    /// `macro_pass` is [`macro_expand_pass`](super::occurrence::macro_expand_pass), and
    /// the chain must cross a link stamped with it. That gate is the whole precision of
    /// this: the typer synthesizes plenty of nodes that are NOT macro expansions — a
    /// projection lowered to `project_run`, a dot lowered to `field_access` — and it
    /// stamps them `simp_pass` instead. MEASURED without the gate, both faces were wrong:
    /// an ordinary dot call `bx.getIt(1)` rendered `getIt (expanded to getIt)`, because a
    /// `DotApply`'s member symbol is not the operation symbol it resolves to but renders
    /// as the same short name; and `r.(a, b)` would have reported `TupleLiteral` — a
    /// constructor — as the operation the author called. Both were found by review.
    ///
    /// `None` when nothing macro-expanded into this node (every ordinary call), and when
    /// the source head names nothing — a literal, a variable reference: a lowering of a
    /// non-call.
    ///
    /// THE GATE IS CHAIN-GLOBAL — any link, not the first — and that is required, not
    /// convenient. MEASURED on `p.join(q, λ)` at the site that reads this: the typer
    /// re-wraps the spliced node twice under `simp_pass` before typing it, so the chain is
    /// `simp, simp, MACRO, simp, simp, Source` and the macro link sits at index 2. Gating
    /// on the first link — proposed in review — returns `None` for the very case this
    /// exists for.
    ///
    /// What chain-global cannot distinguish is a NON-macro lowering built `from` a
    /// macro-produced node: it would inherit the clause and name an operation the macro
    /// never spliced. That is unreachable today because the two typer lowerings which
    /// could do it fire only on a `DotApply` or a projection, while both macro builders
    /// (`make_apply`, `splice_query_runner`) produce an `Expr::Apply` — but that invariant
    /// lives in typing.rs and eval/builtins.rs, not here, so it is written down rather than
    /// relied on silently.
    pub fn surface_call_name(&self, macro_pass: PassId) -> Option<Symbol> {
        let mut crossed_macro = false;
        // `self`'s own link is read first, then the walk steps through owned `Rc`s.
        let mut node: Option<Rc<NodeOccurrence>> = match &self.kind {
            NodeKind::Expr {
                origin: OccurrenceOrigin::Synthesized { from, by, .. },
                ..
            } => {
                crossed_macro |= *by == macro_pass;
                Some(Rc::clone(from))
            }
            // Not a lowering at all.
            _ => return None,
        };
        // The chain is finite by construction (each link is built from an EXISTING
        // occurrence, so it cannot cycle) and short — expansion, template, redex.
        while let Some(n) = node {
            match &n.kind {
                NodeKind::Expr {
                    origin: OccurrenceOrigin::Synthesized { from, by, .. },
                    ..
                } => {
                    crossed_macro |= *by == macro_pass;
                    node = Some(Rc::clone(from));
                }
                NodeKind::Expr { expr, .. } => {
                    return crossed_macro.then(|| expr_head_name(expr)).flatten()
                }
                _ => return None,
            }
        }
        // Unreachable: every arm of the loop either returns or rebinds `node` to `Some`.
        // Written as `None` rather than `unreachable!` because it is a shape the compiler
        // requires, not a claim about the data.
        None
    }

    /// WI-20260820-5R2XT — this occurrence with its provenance RE-PARENTED onto `from`,
    /// keeping its own `expr`, span and typer stamps.
    ///
    /// WI-20260903-FCZ3N — `owner` IS THE CALLER'S TO STATE, and it is the one field the
    /// two callers disagree about. The macro expander re-parents a node the macro BUILT,
    /// which already knows the declaration it belongs to, and passes `result.owner`; the
    /// `@[simp]` splice re-parents a node the author wrote INSIDE A RULE onto a redex in
    /// some OTHER declaration's body, and passes `from.owner` — the tree the node is
    /// landing in, which is what `synthesized_expr` supplied for every node the term path
    /// minted. A silent `self.owner` default would have moved every spliced node's owner
    /// to the rule's (`None`, as the loader builds body atoms), quietly under readers in
    /// `typing` and `resolve` that ask which declaration a node sits in.
    ///
    /// THE FIRST CALLER is the macro expander (`simp_rewrite::try_expand_macro`); the
    /// second is `simp_rewrite::substitute_written_rhs` (WI-20260903-FCZ3N). A macro
    /// BUILDS its result, so it picks that result's `from` itself — and it can only pick
    /// among the occurrences it was handed, which are the redex's ARGUMENTS. The chain
    /// therefore ended at an argument and the redex was unreachable: MEASURED on
    /// `p.join(q, λ)`, the spliced `join_run` call chained to `VarRef(p)`, while the
    /// TEMPLATE it came from chained `conjoin_of` → `join` → `.join`. Re-parenting the
    /// result onto the template splices the two, so a consumer can walk from any expansion
    /// to the surface call the author wrote.
    ///
    /// THE SPAN IS DELIBERATELY NOT TAKEN FROM `from`, which is what
    /// [`Self::synthesized_expr`] would do — so this is the first constructor for which a
    /// node's span and its `from`'s differ. Where a synthesized node's location comes from
    /// is WI-20260819-33H3P's question, answered per-macro (`splice_query_runner` anchors
    /// on its first relation operand); this method answers only "what was this an
    /// expansion OF". Tying them would silently re-decide the other ticket — measured: it
    /// moves `join(p, q, λ)`'s refusal off the `p` operand and onto the whole call.
    ///
    /// That divergence is only as durable as every REBUILD of this node, which is why
    /// [`Self::rebuilt_expr`] had to stop reading the span off `from` too. Found by
    /// review, not by the arms: the drift needs a `@[simp]` reassembly or a De Bruijn open
    /// AFTER the splice, which no fixture here reaches.
    ///
    /// The caller gates on `self` being an `Expr` (only that kind carries an origin);
    /// a non-`Expr` result has neither a provenance to fix nor a surface name to recover,
    /// so it is left alone THERE rather than absorbed here.
    ///
    /// `written_by` is the rule whose text this node is, for a rewrite's right-hand side
    /// spliced at `from`; `None` for a result a macro built.
    pub fn reparented_from(
        &self,
        from: Rc<NodeOccurrence>,
        by: PassId,
        owner: Option<Symbol>,
        written_by: Option<RuleId>,
    ) -> Rc<Self> {
        let NodeKind::Expr { expr, .. } = &self.kind else {
            unreachable!("reparented_from: caller must gate on NodeKind::Expr")
        };
        // `expr.clone()` is shallow — every child slot is an `Rc`, so this copies the one
        // node's tag and its child pointers, not the tree.
        //
        // All four `RefCell`s are built empty and the two STAMPS are then carried by
        // `carry_typer_stamps_from` (`inferred_type` and the `CallClass`), exactly as
        // every other rebuild path does. The other one —
        // `lowered_receiver` — are typer output that does not exist yet: at the moment a
        // macro returns, this node has not been typed.
        let rebuilt = Rc::new(NodeOccurrence {
            kind: NodeKind::Expr {
                expr: expr.clone(),
                origin: OccurrenceOrigin::Synthesized {
                    from,
                    by,
                    written_by,
                },
                // WI-20260902-4NEKZ: carried, for the reason `rebuilt_expr` states.
                dot_chain: self.is_dot_chain(),
                paren_less: self.is_paren_less(),
                compound_syntax: self.is_compound_syntax(),
                classification: RefCell::new(None),
                op_dicts: RefCell::new(SmallVec::new()),
                closure_dicts: RefCell::new(SmallVec::new()),
                    clause_condition: Cell::new(None),
                    fact_key: Cell::new(None),
                    column_types: Cell::new(None),
                inferred_type: RefCell::new(None),
                lowered_receiver: RefCell::new(None),
                instance_conversion: RefCell::new(None),
                call_params: RefCell::new(None),
                instance_binders: RefCell::new(None),
                call_requirements: RefCell::new(None),
            },
            span: self.span,
            owner,
        });
        rebuilt.carry_typer_stamps_from(self);
        rebuilt
    }

    /// Proposal 069 §3 — this expression node, with `expr`, as a copy SPLICED at the call
    /// `at`: a parameter default the call takes. It carries `at`'s span and owner, so a
    /// diagnostic raised while the call types it points at the call it was typed for, and
    /// it is synthesized from `at`; nothing of the stored default is shared, so the stamps
    /// one call's typing writes are its own. The dot bits are the default's, as written.
    pub fn spliced_at(&self, expr: Expr, at: &Rc<NodeOccurrence>, by: PassId) -> Rc<Self> {
        Rc::new(NodeOccurrence {
            kind: NodeKind::Expr {
                expr,
                origin: OccurrenceOrigin::Synthesized {
                    from: Rc::clone(at),
                    by,
                    written_by: None,
                },
                dot_chain: self.is_dot_chain(),
                paren_less: self.is_paren_less(),
                compound_syntax: self.is_compound_syntax(),
                classification: RefCell::new(None),
                op_dicts: RefCell::new(SmallVec::new()),
                closure_dicts: RefCell::new(SmallVec::new()),
                    clause_condition: Cell::new(None),
                    fact_key: Cell::new(None),
                    column_types: Cell::new(None),
                inferred_type: RefCell::new(None),
                lowered_receiver: RefCell::new(None),
                instance_conversion: RefCell::new(None),
                call_params: RefCell::new(None),
                instance_binders: RefCell::new(None),
                call_requirements: RefCell::new(None),
            },
            span: at.span,
            owner: at.owner,
        })
    }

    /// WI-502 / WI-1026 — carry `src`'s TYPER-WRITTEN stamps onto this rebuilt
    /// occurrence: the `inferred_type` and the `CallClass`.
    ///
    /// ONE owner for both, because they are one invariant with two fields and
    /// they were separated by exactly one bug. WI-502 established the rule for
    /// `inferred_type` ("every occurrence-rebuild path must carry it, else the
    /// stamp is dropped the instant a body is opened/renamed during resolution")
    /// and wrote the carry at the three rebuild owners. The `classification`
    /// written beside it was left behind at all three, so a rule-body call the
    /// typer HAD pinned reached the resolver unclassified: `with_fresh_vars`
    /// opens the body's De Bruijn vars and `body_rename` substitutes the head
    /// match, and each rebuild reset the pin to `None`. MEASURED — `rule
    /// answer(?r) :- leaf().describe(?r)` carried `PinNow{impl = leafDescribe}`
    /// on its STORED body and `None` by the time `reduce_op_value` folded it,
    /// so it ran the spec's default `1` instead of the carrier's supplied `7`.
    ///
    /// The carry is VERBATIM for both. For the type that is the head-only-read
    /// argument in [`rebuilt_expr`]. For the classification the argument is
    /// REFINEMENT, and it has to be made per CALLER, because the three do not all
    /// refine:
    ///
    ///   * `open_debruijn_node` / `node_to_debruijn` / `substitute_occurrence` —
    ///     opening and substituting only bind a var to a value OF the carrier the
    ///     typer already saw, and the functor is copied through (`functor:
    ///     *functor` in all three `Expr::Apply` arms), so the pin still names the
    ///     right callee. A site whose carrier was not statically concrete was never
    ///     pinned at all (`statically_pinned_carrier` answers `None`), so there is
    ///     no stale pin to carry.
    ///   * `simp_rewrite::reassemble` — NOT a refinement, and it needs its own leg.
    ///     A `@[simp]` fire replaces a child with an arbitrary equational RHS, so a
    ///     rewritten receiver can name a different carrier than the pin was derived
    ///     from. Both drivers that reach it are nonetheless safe, for two different
    ///     reasons, and BOTH were checked rather than assumed: `simp_rewrite::run`
    ///     is the PRE-TYPER pass (`load.rs` — "guard-free, type-blind"), so no
    ///     classification exists yet and the carry is vacuous; the typer's own
    ///     firing site RE-TYPES the spliced subtree (`push_visit`'s continuation,
    ///     fuel-bounded by the load's `simp_limit` for exactly that fire→re-type recursion),
    ///     which overwrites the classification at any node whose input moved.
    ///
    /// ONLY these two fields are carried, and the exclusions are deliberate — the
    /// pattern below is EXHAUSTIVE (no `..`) so a fifth typer-written cell is a
    /// compile error here rather than the silent drop this ticket is about, which
    /// is the `Expr::Constructor.from_projection` discipline ("riding INSIDE the
    /// `Expr` makes every rebuild site a compile error until it decides"):
    ///
    ///   * WI-20260921-28TAT `op_dicts` IS CARRIED, and it is carried because it
    ///     ALREADY WAS: until that ticket it rode inside `ConcreteApplyWithin`, which
    ///     this carries verbatim, so leaving it behind when the field became a stamp
    ///     of its own would have been a silent behaviour change smuggled in under a
    ///     refactor. The refinement argument above covers it for the same reason it
    ///     covers the classification — opening/substituting binds a var to a value OF
    ///     the carrier the typer already saw, and the typer re-types a `@[simp]`
    ///     splice — and its cost is one `SmallVec` clone of at most two `Option<TermId>`.
    ///
    ///   * `lowered_receiver` — a `Weak` twin, same-pass-only, and by its own doc a
    ///     dropped twin means `None` is the HONEST answer. Carrying it would alias
    ///     a stale receiver, so this one must NOT be carried.
    ///
    /// No-op in both directions on a non-`Expr` kind, and per field: an unstamped
    /// `src` leaves this occurrence's slot alone rather than clearing it.
    /// MEASURED, because the `CallClass` clone here looks like a hot-path hazard and
    /// is not: over the whole `wi_tests` binary, **4,355,888 calls and 10 clones**
    /// (0.004 ms total), and ZERO `ResolvedRequiresNode` tree nodes — every
    /// `ConcreteApplyWithin` seen carried `resolved_tree: None`. The recursive deep
    /// clone that variant COULD cost is real in the type and never reached, so the
    /// per-call cost for the other 4.36M is one `RefCell::borrow`. `Rc<CallClass>`
    /// would make it a refcount bump; at 10 clones a suite that is insurance, not a
    /// measured win, and it is not taken here.
    pub fn carry_typer_stamps_from(&self, src: &NodeOccurrence) {
        // Both sides destructured ONCE, and the bound refs are what the carries use
        // — `src.inferred_type()` / `self.set_inferred_type()` would re-match both
        // kinds, four discriminant checks where the pattern already holds the cells.
        let (
            NodeKind::Expr {
                expr: _,
                origin: _,
                // WI-20260902-4NEKZ: NOT a typer stamp — it is set once at construction
                // and carried by the rebuild constructors, so it is spelled out here
                // (rather than elided with `..`) for the reason the two `_`s beside it
                // are: this destructuring is EXHAUSTIVE on purpose, so a new field has to
                // be decided about rather than silently skipped.
                dot_chain: _,
                paren_less: _,
                compound_syntax: _,
                classification: dst_class,
                op_dicts: dst_op_dicts,
                closure_dicts: dst_closure_dicts,
                clause_condition: dst_condition,
                fact_key: dst_fact_key,
                column_types: dst_column_types,
                inferred_type: dst_ty,
                lowered_receiver: _,
                instance_conversion: dst_conv,
                call_params: dst_params,
                instance_binders: dst_binders,
                call_requirements: dst_requirements,
            },
            NodeKind::Expr {
                expr: _,
                origin: _,
                dot_chain: _,
                paren_less: _,
                compound_syntax: _,
                classification: src_class,
                op_dicts: src_op_dicts,
                closure_dicts: src_closure_dicts,
                clause_condition: src_condition,
                fact_key: src_fact_key,
                column_types: src_column_types,
                inferred_type: src_ty,
                lowered_receiver: _,
                instance_conversion: src_conv,
                call_params: src_params,
                instance_binders: src_binders,
                call_requirements: src_requirements,
            },
        ) = (&self.kind, &src.kind)
        else {
            return;
        };
        if let Some(ty) = src_ty.borrow().as_ref() {
            *dst_ty.borrow_mut() = Some(ty.clone());
        }
        if let Some(c) = src_class.borrow().as_deref() {
            *dst_class.borrow_mut() = Some(Box::new(c.clone()));
        }
        // Same "an unstamped `src` leaves this slot alone" discipline as the two above:
        // empty is what an unstamped op-dict cell holds.
        let src_dicts = src_op_dicts.borrow();
        if !src_dicts.is_empty() {
            *dst_op_dicts.borrow_mut() = src_dicts.clone();
        }
        let src_closure_dicts = src_closure_dicts.borrow();
        if !src_closure_dicts.is_empty() {
            *dst_closure_dicts.borrow_mut() = src_closure_dicts.clone();
        }
        if let Some(condition) = src_condition.get() {
            dst_condition.set(Some(condition));
        }
        if let Some(key) = src_fact_key.get() {
            dst_fact_key.set(Some(key));
        }
        if let Some(columns) = src_column_types.get() {
            dst_column_types.set(Some(columns));
        }
        if let Some(conv) = src_conv.borrow().as_ref() {
            *dst_conv.borrow_mut() = Some(conv.clone());
        }
        if let Some(params) = src_params.borrow().as_ref() {
            *dst_params.borrow_mut() = Some(Rc::clone(params));
        }
        if let Some(binders) = src_binders.borrow().as_ref() {
            *dst_binders.borrow_mut() = Some(Rc::clone(binders));
        }
        if let Some(requirements) = src_requirements.borrow().as_ref() {
            *dst_requirements.borrow_mut() = Some(Rc::clone(requirements));
        }
    }

    /// Build a synthesized expression occurrence — span inherited from
    /// the originating source occurrence `from`.
    pub fn synthesized_expr(
        expr: Expr,
        from: Rc<NodeOccurrence>,
        by: PassId,
        owner: Option<Symbol>,
    ) -> Rc<Self> {
        Self::synthesized_expr_written(expr, from, by, owner, false)
    }

    /// [`Self::synthesized_expr`] of a call of `functor` at `pos_args` and `named_args`, with
    /// no receiver type and no type arguments — the shape of every read and marker a pass
    /// weaves into a body.
    pub fn synthesized_call(
        functor: Symbol,
        pos_args: Vec<Rc<NodeOccurrence>>,
        named_args: Vec<(Symbol, Rc<NodeOccurrence>)>,
        from: Rc<NodeOccurrence>,
        by: PassId,
        owner: Option<Symbol>,
    ) -> Rc<Self> {
        Self::synthesized_expr(
            Expr::Apply {
                recv_type: None,
                functor,
                pos_args,
                named_args,
                type_args: Vec::new(),
            },
            from,
            by,
            owner,
        )
    }

    /// [`Self::synthesized_expr`] for a call that stands for one written without
    /// parentheses (see the `paren_less` field): the call a dot on a sort-denoting
    /// receiver makes, which reads as the dot was written.
    pub fn synthesized_expr_written(
        expr: Expr,
        from: Rc<NodeOccurrence>,
        by: PassId,
        owner: Option<Symbol>,
        paren_less: bool,
    ) -> Rc<Self> {
        Self::synthesized(expr, from, by, owner, paren_less, false)
    }

    /// [`Self::synthesized_expr`] for a compound expression a pass builds in place of one
    /// the author wrote with its syntax: evaluated whole, as the operation body it is
    /// written as, wherever it stands — the construction a rule body's set literal is
    /// desugared to (WI-20260926-QCJ0B; see the `compound_syntax` field).
    pub(crate) fn synthesized_compound_expr(
        expr: Expr,
        from: Rc<NodeOccurrence>,
        by: PassId,
        owner: Option<Symbol>,
    ) -> Rc<Self> {
        Self::synthesized(expr, from, by, owner, false, true)
    }

    fn synthesized(
        expr: Expr,
        from: Rc<NodeOccurrence>,
        by: PassId,
        owner: Option<Symbol>,
        paren_less: bool,
        compound_syntax: bool,
    ) -> Rc<Self> {
        let span = from.span;
        Rc::new(NodeOccurrence {
            kind: NodeKind::Expr {
                expr,
                origin: OccurrenceOrigin::Synthesized {
                    from,
                    by,
                    written_by: None,
                },
                // WI-20260902-4NEKZ: NOT carried from `from`, and that is the difference
                // between this constructor and `rebuilt_expr`. A rebuild is the same node
                // with new children; a SYNTHESIS is a new node a pass decided to build —
                // the typer's own `field_access(recv, "field")` rewrite is the case — and
                // it is not the dot the author wrote even when it expands one.
                dot_chain: false,
                paren_less,
                compound_syntax,
                classification: RefCell::new(None),
                op_dicts: RefCell::new(SmallVec::new()),
                closure_dicts: RefCell::new(SmallVec::new()),
                    clause_condition: Cell::new(None),
                    fact_key: Cell::new(None),
                    column_types: Cell::new(None),
                inferred_type: RefCell::new(None),
                lowered_receiver: RefCell::new(None),
                instance_conversion: RefCell::new(None),
                call_params: RefCell::new(None),
                instance_binders: RefCell::new(None),
                call_requirements: RefCell::new(None),
            },
            span,
            owner,
        })
    }

    /// The [`PassId`] that SYNTHESIZED this occurrence, or `None` for a source
    /// (or rebuilt-from-source) node.
    ///
    /// WI-742 — provenance read as a first-class question rather than by matching
    /// `NodeKind::Expr { origin, .. }` at the asking site. A generated body goal is
    /// idempotent exactly when its producer can recognise its own output, and the
    /// recognisable thing has to be the PASS: a functor-presence test would let an
    /// author who writes the generated goal's functor by hand suppress the generation,
    /// silently.
    pub fn synthesized_by(&self) -> Option<PassId> {
        match &self.kind {
            NodeKind::Expr {
                origin: OccurrenceOrigin::Synthesized { by, .. },
                ..
            } => Some(*by),
            _ => None,
        }
    }

    /// The occurrence this one was SYNTHESIZED from, or `None` for a source (or
    /// rebuilt-from-source) node. A pass that replaces a node keeps the original here, so
    /// a later reader can ask what the author wrote.
    pub fn synthesized_from(&self) -> Option<&Rc<NodeOccurrence>> {
        match &self.kind {
            NodeKind::Expr {
                origin: OccurrenceOrigin::Synthesized { from, .. },
                ..
            } => Some(from),
            _ => None,
        }
    }

    /// Where the text this occurrence stands for was WRITTEN, in the body it sits in: its
    /// own span for a node the author wrote there, and for a node a pass put in that
    /// one's place the span at the end of its `Synthesized` chain. A rewrite's right-hand
    /// side keeps the span it has in its rule ([`Self::reparented_from`]), so the root of
    /// a body an equation rewrote at the top names the RULE's file, and this the body's.
    pub fn written_site(&self) -> SourceSpan {
        let mut node = self;
        // Finite and short: each link was built from an occurrence that already existed.
        while let Some(from) = node.synthesized_from() {
            node = from;
        }
        node.span
    }

    /// The rule whose text this occurrence is, when that is not where the occurrence now
    /// sits: it is the text of a rewrite spliced into another body, or a node a pass
    /// built from such text (the call a dot in it lowers to). `None` for text written
    /// where it stands. Of a rewrite inside a rewrite's text, the inner rule.
    ///
    /// A name the rule wrote is resolved when the rule loads, and a dot in its text only
    /// once its receiver has a type, at the redex; so the two questions asked of a dot
    /// there are asked through this. An `internal` member is visible to it from the
    /// rule's scope wherever the rule fires (`typing::written_scope`), and the operation
    /// it reaches is held to the rule's effect refusal (`typing::effectful_rewrite_call`).
    /// The arguments of the redex are spliced in as the occurrences they were, so the
    /// caller's text under a rewrite is still the caller's.
    pub fn rewritten_by(&self) -> Option<RuleId> {
        let mut node = self;
        loop {
            match &node.kind {
                NodeKind::Expr {
                    origin:
                        OccurrenceOrigin::Synthesized {
                            from, written_by, ..
                        },
                    ..
                } => match written_by {
                    Some(rule) => return Some(*rule),
                    None => node = from,
                },
                _ => return None,
            }
        }
    }

    /// Build a rule-head occurrence.
    pub fn new_rule_head(
        functor: Symbol,
        pos_args: Vec<TermId>,
        named_args: Vec<(Symbol, TermId)>,
        span: SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<Self> {
        Rc::new(NodeOccurrence {
            kind: NodeKind::RuleHead {
                functor,
                pos_args,
                named_args,
            },
            span,
            owner,
        })
    }

    /// Build an UNANNOTATED pattern occurrence (WI-318).
    pub fn new_pattern(pattern: Pattern, span: SourceSpan, owner: Option<Symbol>) -> Rc<Self> {
        Self::new_pattern_annotated(pattern, None, span, owner)
    }

    /// Build a pattern occurrence carrying a `: T` annotation (WI-819).
    ///
    /// `type_ann` must be an `Expr`-kind occurrence. Callers holding a type
    /// `Value` go through [`value_to_pattern_annotation`], which enforces it —
    /// see there for why a `Type`-kind node in this slot breaks collect/close
    /// lockstep rather than merely being untidy.
    pub fn new_pattern_annotated(
        pattern: Pattern,
        type_ann: Option<Rc<NodeOccurrence>>,
        span: SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<Self> {
        debug_assert!(
            type_ann
                .as_ref()
                .is_none_or(|t| matches!(t.kind, NodeKind::Expr { .. })),
            "WI-819: a pattern annotation must be Expr-kind (see value_to_pattern_annotation)"
        );
        Rc::new(NodeOccurrence {
            kind: NodeKind::Pattern { pattern, type_ann },
            span,
            owner,
        })
    }

    /// Build a Type occurrence (WI-342) — the `Value`-carried form of a
    /// `denoted`-containing `Type` entity.
    pub fn new_type(ty: TypeNode, span: SourceSpan, owner: Option<Symbol>) -> Rc<Self> {
        Rc::new(NodeOccurrence {
            kind: NodeKind::Type(ty),
            span,
            owner,
        })
    }

    /// Build an EffectExpression occurrence (WI-342).
    pub fn new_effect_expr(
        expr: EffectExprNode,
        span: SourceSpan,
        owner: Option<Symbol>,
    ) -> Rc<Self> {
        Rc::new(NodeOccurrence {
            kind: NodeKind::EffectExpr(expr),
            span,
            owner,
        })
    }

    /// If this occurrence wraps an expression, return it.
    pub fn as_expr(&self) -> Option<&Expr> {
        match &self.kind {
            NodeKind::Expr { expr, .. } => Some(expr),
            _ => None,
        }
    }

    /// If this occurrence wraps a pattern (WI-318), return it.
    pub fn as_pattern(&self) -> Option<&Pattern> {
        match &self.kind {
            NodeKind::Pattern { pattern, .. } => Some(pattern),
            _ => None,
        }
    }

    /// WI-819: this pattern occurrence's `: T` annotation, the ONE annotation
    /// channel. `None` for an unannotated pattern and for every non-Pattern
    /// occurrence.
    pub fn pattern_type_ann(&self) -> Option<&Rc<NodeOccurrence>> {
        match &self.kind {
            NodeKind::Pattern { type_ann, .. } => type_ann.as_ref(),
            _ => None,
        }
    }

    /// If this occurrence wraps a Type (WI-342), return it.
    pub fn as_type(&self) -> Option<&TypeNode> {
        match &self.kind {
            NodeKind::Type(ty) => Some(ty),
            _ => None,
        }
    }

    /// If this occurrence wraps an EffectExpression (WI-342), return it.
    pub fn as_effect_expr(&self) -> Option<&EffectExprNode> {
        match &self.kind {
            NodeKind::EffectExpr(e) => Some(e),
            _ => None,
        }
    }

    /// Record the typer's `CallClass` for this occurrence. Only `Expr`-kind
    /// occurrences carry typer metadata; rule heads ignore the call.
    /// WI-20260921-28TAT — is this occurrence UNCLASSIFIED? True for a non-Expr kind
    /// too, which is right for the one caller: it asks "did any dispatch arm claim this
    /// call", and a kind that cannot hold a classification did not.
    pub fn classification_is_none(&self) -> bool {
        match &self.kind {
            NodeKind::Expr { classification, .. } => classification.borrow().is_none(),
            _ => true,
        }
    }

    /// Proposal 073 §2 — record what this node's value becomes where it is used. One writer
    /// ([`super::typing::stamp_instance_conversions`]). No-op on non-Expr kinds.
    pub fn set_instance_conversion(&self, conversion: super::typing::InstanceConversion) {
        if let NodeKind::Expr {
            instance_conversion,
            ..
        } = &self.kind
        {
            *instance_conversion.borrow_mut() = Some(conversion);
        }
    }

    /// Does this node carry a conversion ([`Self::set_instance_conversion`])? The cheap
    /// question eval asks of every node it reduces.
    pub fn has_instance_conversion(&self) -> bool {
        match &self.kind {
            NodeKind::Expr {
                instance_conversion,
                ..
            } => instance_conversion.borrow().is_some(),
            _ => false,
        }
    }

    /// Proposal 074 §2 — the dictionary a `Dictionary.instance[…]()` call stamped by the typer
    /// delivers ([`super::typing::InstanceConversion::BuiltDictionary`]), or `None`.
    pub fn built_dictionary(&self) -> Option<TermId> {
        match &self.kind {
            NodeKind::Expr {
                instance_conversion,
                ..
            } => match &*instance_conversion.borrow() {
                Some(super::typing::InstanceConversion::BuiltDictionary { dict }) => Some(*dict),
                _ => None,
            },
            _ => None,
        }
    }

    /// The conversion [`Self::set_instance_conversion`] recorded, or `None`.
    pub fn instance_conversion(&self) -> Option<super::typing::InstanceConversion> {
        match &self.kind {
            NodeKind::Expr {
                instance_conversion,
                ..
            } => instance_conversion.borrow().clone(),
            _ => None,
        }
    }

    /// Proposal 073 §2 — record, on a lambda, its parameters that are instances and the slot
    /// each fills (see the `instance_binders` field). One writer, the typer's lambda arm, which
    /// also clears it (`None`) where a lambda typed again has none. No-op on non-Expr kinds.
    pub fn set_instance_binders(&self, binders: Option<Rc<[(Symbol, Symbol)]>>) {
        if let NodeKind::Expr {
            instance_binders, ..
        } = &self.kind
        {
            *instance_binders.borrow_mut() = binders;
        }
    }

    /// WI-20261216-P0R3N — record a rule body's call's own `requires` at its σ (see the
    /// `call_requirements` field). One writer, the typer. No-op on non-Expr kinds.
    pub fn set_call_requirements(&self, requirements: Rc<[crate::eval::value::Value]>) {
        if let NodeKind::Expr { call_requirements, .. } = &self.kind {
            *call_requirements.borrow_mut() = Some(requirements);
        }
    }

    /// The requirements [`Self::set_call_requirements`] recorded, or `None`.
    pub fn call_requirements(&self) -> Option<Rc<[crate::eval::value::Value]>> {
        match &self.kind {
            NodeKind::Expr { call_requirements, .. } => call_requirements.borrow().clone(),
            _ => None,
        }
    }

    /// The binders [`Self::set_instance_binders`] recorded, or `None`.
    pub fn instance_binders(&self) -> Option<Rc<[(Symbol, Symbol)]>> {
        match &self.kind {
            NodeKind::Expr {
                instance_binders, ..
            } => instance_binders.borrow().clone(),
            _ => None,
        }
    }

    /// Proposal 073 §2 — record a call's parameters as its σ reads them. One writer, the
    /// typer where it completes the call. No-op on non-Expr kinds.
    pub fn set_call_params(&self, params: Rc<[(Symbol, crate::eval::value::Value)]>) {
        if let NodeKind::Expr { call_params, .. } = &self.kind {
            *call_params.borrow_mut() = Some(params);
        }
    }

    /// The parameters [`Self::set_call_params`] recorded, or `None`.
    pub fn call_params(&self) -> Option<Rc<[(Symbol, crate::eval::value::Value)]>> {
        match &self.kind {
            NodeKind::Expr { call_params, .. } => call_params.borrow().clone(),
            _ => None,
        }
    }

    /// The typer's `CallClass` for this occurrence, copied out — for a reader that must ask
    /// which dictionary a call reads as well as where it goes (the resolver's unfold, which
    /// hands a call it hoists out of an operation body the dictionaries that body's frame
    /// holds). `None` for an unclassified call and a non-Expr kind.
    pub(crate) fn call_class(&self) -> Option<super::typing::CallClass> {
        match &self.kind {
            NodeKind::Expr { classification, .. } => classification.borrow().as_deref().cloned(),
            _ => None,
        }
    }

    pub fn set_classification(&self, class: super::typing::CallClass) {
        if let NodeKind::Expr { classification, .. } = &self.kind {
            *classification.borrow_mut() = Some(Box::new(class));
        }
    }

    /// Is this occurrence an operation taken as a function value (`CallClass::EtaOpRef`), and
    /// if so the labels of the slot's `A` it was taken at — `Some(None)` where that `A` is no
    /// tuple, or was not known where the reference was typed.
    pub fn eta_slot_labels(&self) -> Option<Option<Rc<[Symbol]>>> {
        match &self.kind {
            NodeKind::Expr { classification, .. } => match classification.borrow().as_deref() {
                Some(super::typing::CallClass::EtaOpRef { spread_labels, .. }) => {
                    Some(spread_labels.clone())
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// Record the slot's `A` labels an operation taken as a function value meets, where a
    /// call learned that `A` after the reference was typed (rule 6 of proposal 002). A no-op
    /// on an occurrence that is no such reference.
    pub fn set_eta_slot_labels(&self, labels: Option<Rc<[Symbol]>>) {
        if let NodeKind::Expr { classification, .. } = &self.kind {
            if let Some(super::typing::CallClass::EtaOpRef { spread_labels, .. }) =
                classification.borrow_mut().as_deref_mut()
            {
                *spread_labels = labels;
            }
        }
    }

    /// WI-218/WI-1026/WI-1037 — the operation this apply site dispatches to, and
    /// **what the caller owes it**. The READER paired with
    /// [`set_classification`](Self::set_classification), shared by both engines.
    ///
    /// WI-1026 lifted the decode here from `eval.rs` because the RESOLVER needs it
    /// too: `reduce_op_value` was folding `op_body_node(functor)` — a defaulted spec
    /// op's own DEFAULT — over a call the typer had already pinned to the carrier's
    /// supplied implementation. MEASURED: `rule answer(?r) :- leaf().describe(?r)`
    /// answered `1` where the identical call in an operation body answered `7`.
    ///
    /// **WHY THE VERDICT IS A TYPE AND NOT AN `Option<Symbol>`.** It used to be one,
    /// answering `Some` for `PinNow` alone and `None` for everything else — which
    /// merged "no target" with "a target you must not call bare", two questions the
    /// resolver decides differently ([`ApplyDispatch::NeedsDict`]). Under the merge
    /// `reduce_op_value` kept the spelled functor for a `ConcreteApplyWithin` site
    /// and folded the SPEC'S DEFAULT: WI-1037's whole defect, and one an
    /// `Option<Symbol>` cannot even express the fix for. It is also the shape the
    /// implementation guard on WI-1037 asked for — the decode below has no `_` arm,
    /// so a sixth `CallClass` is a COMPILE ERROR here rather than a silent
    /// `Unclassified`, and eval's own decode (`eval.rs`'s `Expr::Apply`) is
    /// exhaustive for the same reason.
    pub fn apply_dispatch(&self) -> ApplyDispatch {
        use super::typing::CallClass;
        let NodeKind::Expr { classification, .. } = &self.kind else {
            return ApplyDispatch::Unclassified;
        };
        match classification.borrow().as_deref() {
            None => ApplyDispatch::Unclassified,
            Some(CallClass::PinNow { impl_op_sym, .. }) => ApplyDispatch::Pin(*impl_op_sym),
            Some(CallClass::ConcreteApplyWithin { fn_target_sym, .. }) => {
                ApplyDispatch::NeedsDict(*fn_target_sym)
            }
            // Named, not caught by a `_`: each of these DOES describe the call,
            // and none of them names an operation a caller may enter directly.
            // `DeferToRequirement` reads the impl out of a frame slot at dispatch time
            // (there is no target until the frame exists), `DeferToDictionary` out of
            // the dictionary it evaluates there; `UnresolvedSpecOp` is a
            // diagnostic tag whose call resolves to nothing; `EtaOpRef` is a function
            // VALUE being minted, not a call being made.
            Some(CallClass::DeferToRequirement { .. })
            | Some(CallClass::DeferToDictionary { .. })
            | Some(CallClass::OnInstance { .. })
            | Some(CallClass::UnresolvedSpecOp { .. })
            | Some(CallClass::EtaOpRef { .. }) => ApplyDispatch::Unclassified,
        }
    }

    /// The dictionary the typer built for a `ConcreteApplyWithin` call (its
    /// [`CalleeFrame::Dict`](super::typing::CalleeFrame::Dict)), with the spec operation the
    /// call dispatches and the provider the resolved tree names — what eval's apply enters
    /// the callee through (`start_apply_same_sort`). `None` for any other class, a frame the
    /// typer built no dictionary for, and a tree that pins no provider.
    /// The parent-bundle dictionary the typer built for a `ConcreteApplyWithin` call that
    /// dispatches nothing — a call into another sort's operation at a concrete instance
    /// (`CalleeFrame::Dict` with no resolved spec tree, WI-415): what the callee's frame of
    /// sort-level dictionaries is, entered as its own sort's dictionary.
    pub fn parent_bundle_dict(&self) -> Option<TermId> {
        use super::typing::{CallClass, CalleeFrame};
        let NodeKind::Expr { classification, .. } = &self.kind else {
            return None;
        };
        match classification.borrow().as_deref() {
            Some(CallClass::ConcreteApplyWithin {
                resolved_tree: None,
                frame: CalleeFrame::Dict(dict),
                ..
            }) => Some(*dict),
            _ => None,
        }
    }

    pub fn classified_dispatch(&self) -> Option<(Symbol, Symbol, TermId)> {
        use super::typing::{CallClass, CalleeFrame};
        let NodeKind::Expr { classification, .. } = &self.kind else {
            return None;
        };
        match classification.borrow().as_deref() {
            Some(CallClass::ConcreteApplyWithin {
                spec_op_sym,
                resolved_tree: Some(tree),
                frame: CalleeFrame::Dict(dict),
                ..
            }) => Some((*spec_op_sym, tree.impl_sort()?, *dict)),
            _ => None,
        }
    }

    /// The `PinNow` target alone — [`apply_dispatch`](Self::apply_dispatch) narrowed
    /// to the one verdict a caller with NO frame may act on. Eval's plain-apply arm
    /// reads this, and it is correct THERE only because the two classes that need a
    /// requirements channel are matched earlier and routed to starts that install
    /// one; see that arm.
    /// The operation a classified call enters, where the typer decided it: a `PinNow`'s
    /// member, a `ConcreteApplyWithin`'s target. `None` for a call whose member is chosen
    /// where it runs, and an unclassified one.
    pub fn classified_target(&self) -> Option<Symbol> {
        match self.call_class()? {
            super::typing::CallClass::PinNow { impl_op_sym, .. } => Some(impl_op_sym),
            super::typing::CallClass::ConcreteApplyWithin { fn_target_sym, .. } => {
                Some(fn_target_sym)
            }
            _ => None,
        }
    }

    pub fn classified_apply_target(&self) -> Option<Symbol> {
        match self.apply_dispatch() {
            ApplyDispatch::Pin(s) => Some(s),
            ApplyDispatch::NeedsDict(_) | ApplyDispatch::Unclassified => None,
        }
    }



    /// WI-20260921-28TAT — record the operation-level `requires` evidence this call
    /// site owes its callee. One writer ([`super::typing::stamp_op_scoped_dicts`]); see
    /// the field for why this is a stamp rather than a `CallClass` field. No-op on
    /// non-Expr kinds.
    pub fn set_op_dicts(&self, dicts: SmallVec<[Option<TermId>; 2]>) {
        if let NodeKind::Expr { op_dicts, .. } = &self.kind {
            *op_dicts.borrow_mut() = dicts;
        }
    }

    /// The op-scoped evidence stamped by [`Self::set_op_dicts`], or empty — for a
    /// callee that declares no `requires` of its own, for a non-Expr occurrence, and
    /// for a hand-built fixture the typer never walked.
    pub fn op_dicts(&self) -> SmallVec<[Option<TermId>; 2]> {
        match &self.kind {
            NodeKind::Expr { op_dicts, .. } => op_dicts.borrow().clone(),
            _ => SmallVec::new(),
        }
    }

    /// WI-20260929-6NMGQ — hand the lambda this application applies the dictionary
    /// `dict` under `slot`, in place of one already handed under that slot. No-op on
    /// non-Expr kinds. See the `closure_dicts` field.
    pub fn hand_closure_dict(&self, slot: Symbol, dict: TermId) {
        if let NodeKind::Expr { closure_dicts, .. } = &self.kind {
            let mut dicts = closure_dicts.borrow_mut();
            match dicts.iter_mut().find(|(s, _)| *s == slot) {
                Some(entry) => entry.1 = dict,
                None => dicts.push((slot, dict)),
            }
        }
    }

    /// The dictionaries [`Self::hand_closure_dict`] recorded, or empty.
    pub fn closure_dicts(&self) -> SmallVec<[(Symbol, TermId); 1]> {
        match &self.kind {
            NodeKind::Expr { closure_dicts, .. } => closure_dicts.borrow().clone(),
            _ => SmallVec::new(),
        }
    }

    /// Record that the typer left this rule-body call's requirement to its clause. One writer
    /// ([`super::typing::leave_to_the_clause`]). No-op on non-Expr kinds.
    pub fn set_clause_condition(&self, condition: super::typing::ClauseCondition) {
        if let NodeKind::Expr { clause_condition, .. } = &self.kind {
            clause_condition.set(Some(condition));
        }
    }

    /// The condition [`Self::set_clause_condition`] recorded, or `None`.
    pub fn clause_condition(&self) -> Option<super::typing::ClauseCondition> {
        match &self.kind {
            NodeKind::Expr { clause_condition, .. } => clause_condition.get(),
            _ => None,
        }
    }

    /// Proposal 077 S3.4 — record the type this rule-body goal over a relation of facts is at,
    /// in its clause's terms (`HeadTypes(…)`, 060 §6), or the types of the rules that the load chose
    /// for a goal on rules of different types (060 §4), or clear it. One writer
    /// ([`super::typing::stamp_fact_goal_keys`]). No-op on non-Expr kinds.
    pub fn set_fact_key(&self, key: Option<TermId>) {
        if let NodeKind::Expr { fact_key, .. } = &self.kind {
            fact_key.set(key);
        }
    }

    /// The key [`Self::set_fact_key`] recorded, or `None`.
    pub fn fact_key(&self) -> Option<TermId> {
        match &self.kind {
            NodeKind::Expr { fact_key, .. } => fact_key.get(),
            _ => None,
        }
    }

    /// Proposal 077 S3.5b — record the types this goal puts its relation's columns at, in its
    /// clause's terms, or clear them. One writer ([`super::typing::stamp_goal_column_types`]).
    /// No-op on non-Expr kinds.
    pub fn set_column_types(&self, columns: Option<GoalColumnStamp>) {
        if let NodeKind::Expr { column_types, .. } = &self.kind {
            column_types.set(columns);
        }
    }

    /// The types [`Self::set_column_types`] recorded, or `None`.
    pub fn column_types(&self) -> Option<GoalColumnStamp> {
        match &self.kind {
            NodeKind::Expr { column_types, .. } => column_types.get(),
            _ => None,
        }
    }

    /// Record the typer's inferred type for this occurrence (WI-284).
    /// Only `Expr`-kind occurrences carry typer metadata; rule heads
    /// ignore the call. Idempotent under re-typing — the last (most
    /// refined, e.g. expected-hint-constrained) type wins. WI-342: the
    /// inferred type is carrier-agnostic (`Value`) — a denoted-bearing type
    /// (a lambda arrow carrying `Modify[c]`) is stored as `Value::Node`
    /// rather than re-grounded; the sort-head read (`sort_functor_of_view` over
    /// this) widens it via [`crate::kb::term_view::TermView`].
    pub fn set_inferred_type(&self, ty: Value) {
        if let NodeKind::Expr { inferred_type, .. } = &self.kind {
            *inferred_type.borrow_mut() = Some(ty);
        }
    }

    /// The typer's inferred type for this occurrence, if typed (WI-284).
    /// `None` for rule heads, not-yet-typed occurrences, or ill-typed
    /// nodes. The basis for the occurrence's sort-head read
    /// (`sort_functor_of_view` over this).
    pub fn inferred_type(&self) -> Option<Value> {
        match &self.kind {
            NodeKind::Expr { inferred_type, .. } => inferred_type.borrow().clone(),
            _ => None,
        }
    }

    /// WI-762: record this receiver occurrence's LOWERED twin — see
    /// [`NodeKind::Expr::lowered_receiver`]. Called only from the `DotApply` typing
    /// frame, on the occurrence held in the dot's receiver slot. Stored WEAKLY; the
    /// twin is kept alive by the typing result that owns it.
    pub fn set_lowered_receiver(&self, lowered: &Rc<NodeOccurrence>) {
        if let NodeKind::Expr {
            lowered_receiver, ..
        } = &self.kind
        {
            *lowered_receiver.borrow_mut() = Some(Rc::downgrade(lowered));
        }
    }

    /// WI-762: this receiver occurrence's lowered twin, if the `DotApply` frame has
    /// typed it and the twin is still alive. `None` for a non-`Expr` kind, a
    /// receiver no dot has been typed against, or a twin already dropped — the sole
    /// consumer reads it during the same typing pass that wrote it, while the twin
    /// is still owned by that field's `TypeResult`, so a dropped twin means the
    /// caller is off that path and `None` is the honest answer for it too.
    pub fn lowered_receiver(&self) -> Option<Rc<NodeOccurrence>> {
        match &self.kind {
            NodeKind::Expr {
                lowered_receiver, ..
            } => lowered_receiver.borrow().as_ref().and_then(Weak::upgrade),
            _ => None,
        }
    }
}

// ── NodeKind ────────────────────────────────────────────────────

/// What kind of content this occurrence holds. The wrapper (span, owner)
/// is uniform; the kind discriminates the structural payload.
#[derive(Debug)]
pub enum NodeKind {
    /// Expression content — operation/lambda bodies, conditional branches,
    /// match arms, let values/bodies, etc.
    Expr {
        expr: Expr,
        origin: OccurrenceOrigin,
        /// WI-20260902-4NEKZ — was this node the CONVERTER's own desugaring of a dot
        /// (`ns.rel` → `field_access(ns, Ident(rel))`), rather than a call the author
        /// wrote to a functor spelled `field_access`?
        ///
        /// THE PARSE TERM'S `is_minted` BIT, CARRIED. The loader answers this by
        /// PROVENANCE (`SimpleTermStore::is_minted`, [`load::dotted_citation_name`]'s
        /// first gate) and the occurrence had no way to record it, so a consumer working
        /// on occurrences could only ask by SHAPE — and shape cannot tell the two apart.
        /// MEASURED: a hand-written `anthill.reflect.field_access(ns, rel)` and the
        /// desugaring of `ns.rel` reach the typer as byte-identical `Expr::Apply` nodes,
        /// down to the receiver being a resolved `Ref` and the selector a bare `Ident`,
        /// for a one-segment receiver. Reading a written builtin call as a name is
        /// WI-20260901-92VA4's defect, which is why the loader has the gate at all.
        ///
        /// `false` everywhere else, including every synthesized node: the typer's own
        /// `field_access(recv, "field")` rewrite (WI-759) is a call it MEANT to build,
        /// not a dot the author wrote, and no reader of this flag wants it.
        dot_chain: bool,
        /// Was this call, or this dot, written WITHOUT PARENTHESES — `Box.inc`,
        /// `Box[V = Int64].inc`, `t.inc` — rather than as `Box.inc()`? Both build the
        /// same node with no arguments, and they differ for a member that takes
        /// arguments: without parentheses it is a function value where one is expected,
        /// with them an arity error. Set by the loader from the parse store and carried
        /// by every rebuild, as `dot_chain` is; a synthesized node takes it only where
        /// its builder passes it on (the call a dot on a sort-denoting receiver makes).
        paren_less: bool,
        /// Was this `if` / `let` / `match` / lambda / in-body proof built by the loader
        /// from the compound expression's SYNTAX, rather than from its reflect constructor
        /// written as a call (`anthill.reflect.Expr.if_expr(cond: …, …)`)? In a rule body
        /// both build the same node, and they mean different things: the syntax is code,
        /// evaluated where it is written (kernel-language §5.9), and the constructor is
        /// data. The parse store's mint, carried, as `dot_chain` is; `false` on every node
        /// built from a term and on every synthesized one.
        compound_syntax: bool,
        /// Typer-attached classification (WI-231). Mutable because the
        /// typer writes after construction while other walkers may hold
        /// shared `Rc` references to this occurrence.
        classification: RefCell<Option<Box<super::typing::CallClass>>>,
        /// WI-20260921-28TAT — the OPERATION-LEVEL `requires` evidence this call site
        /// owes its callee: one entry per op-scoped slot of the callee
        /// ([`super::typing::op_dict_entries`]' tail), in chain order, each the
        /// dictionary expression that fills it. Empty for the ~all of operations that
        /// declare no `requires` of their own.
        ///
        /// A STAMP AND NOT A FIELD OF `CallClass`, which is where it lived until this
        /// ticket, and the move is the fix rather than tidying. Every `CallClass`
        /// variant is a DISPATCH REWRITE — "send this call somewhere else". An
        /// operation-level `requires` is an INPUT THE CALLER OWES THE CALLEE, a fact
        /// about the callee's SIGNATURE; nothing about where a call dispatches should
        /// decide whether an input is supplied. Carried inside
        /// `ConcreteApplyWithin`, an operation that HAS a requirement but needs NO
        /// rewrite fell between the two and got NOTHING — silently, with no
        /// diagnostic: `Error.reify requires TypeValue[T = T1]` loaded clean and
        /// measured `reqs=[]` at its dispatch site. See
        /// [`super::typing::stamp_op_scoped_dicts`] for the one writer.
        op_dicts: RefCell<SmallVec<[Option<TermId>; 2]>>,
        /// WI-20260929-6NMGQ — the dictionaries an application of a LAMBDA hands it: one
        /// per requirement the lambda's quantified type carries in its context (a call in
        /// its body at the type of an unannotated parameter), keyed by the slot the call
        /// reads, each the dictionary expression evaluated where this application runs.
        /// `ho_apply_within(f, args, requirements)`, held as a stamp on the application
        /// for the reason `op_dicts` is one: the dictionary is chosen once the walk has
        /// solved the use's type, after this node is built. Empty everywhere else.
        /// [`super::typing::WalkSolutions`]' discharge is the one writer.
        closure_dicts: RefCell<SmallVec<[(Symbol, TermId); 1]>>,
        /// A rule-body call's requirement the typer left to its clause, which the requirement
        /// inference weaves (requirement-channel.md §5.2's conditional class). `None` for
        /// every other call: pinned, refused, value-directed, or owing nothing. Beside the
        /// `CallClass` rather than in it: a call whose chain the clause supplies keeps its
        /// `ConcreteApplyWithin`, which eval reads.
        clause_condition: Cell<Option<super::typing::ClauseCondition>>,
        /// Proposal 077 S3.4 (060.1 §9 item 4, §8.13) — on a rule body's goal over a relation of
        /// FACTS whose type leaves a slot open, the type the goal is at, in the clause's own
        /// terms: `HeadTypes(t₁, …, tₙ)`, a type for each column, a clause type parameter by its
        /// De Bruijn index, or `__any_type` where the goal is at every instance. Written by the
        /// rule typing pass ([`super::typing::stamp_fact_goal_keys`]) once the clause is typed;
        /// read by the routing pass, which puts it in the goal's citation marker with each
        /// parameter's `SortDomain` dictionary in its place. `None` on every other node.
        fact_key: Cell<Option<TermId>>,
        /// Proposal 077 S3.5b (060.1 §9 item 5) — on a goal the clause's typing cites (a rule
        /// body's, a typed query's), the types it puts its relation's columns at, in the terms of
        /// the clause typing's stamps on its leaves (`inferred_type`): the goal's application with
        /// each argument its column's type. A part is a type, a variable of the typing (a type
        /// parameter of the clause is the variable its leaves hold), or `__any_type` where the
        /// goal is at every instance (060.1 §8.20). Written by the typing pass
        /// ([`super::typing::stamp_goal_column_types`]); read by the routing pass for what a typed
        /// column's parameter read is passed. `None` on every other node.
        column_types: Cell<Option<GoalColumnStamp>>,
        /// Typer-attached inferred type for this occurrence (WI-284):
        /// the `TypeResult.ty` the typer computes but historically
        /// discarded. Kept here — a third per-node annotation alongside
        /// `classification` / `op_dicts` — so the type-directed
        /// `@[simp]` engine can read each occurrence's least declared sort
        /// (`sort_functor_of_view` over `inferred_type`) without recomputing. Written
        /// by the typer's `Stamp` work-frame once a node's `TypeResult`
        /// is finalized; `None` until typed, or when the node is ill-typed.
        inferred_type: RefCell<Option<Value>>,
        /// WI-762: for an occurrence sitting in a dot's RECEIVER slot — the typer's
        /// own LOWERED twin of it. Written by the `DotApply` work-frame: `recv.node`
        /// is what the receiver typed INTO (for a computed receiver `r.where(λ)`
        /// that is the WI-722 macro's `where_run` rewrite, the only form eval can
        /// run; for a leaf it is the leaf itself). `None` until that frame runs.
        ///
        /// Exists so a consumer that must SPLICE the receiver elsewhere — the
        /// relation-projection recognizer, which rebuilds it into a `project_run`
        /// call — can READ the lowered form instead of RE-DERIVING it. It used to
        /// re-derive it by scanning `pos_args[0]` of whatever a sibling field had
        /// typed into and cross-checking by type equality: correct in practice, but
        /// an inference about a fact the frame already knew. Handing eval the RAW
        /// receiver instead raised `unhandled Expr variant in eval: DotApply`.
        ///
        /// `Weak`, NOT `Rc`, and that is load-bearing rather than cautious. The
        /// write is deliberately UNCONDITIONAL — the reader must tell "this leaf
        /// lowers to itself" from "no dot was ever typed here", and a guarded write
        /// collapses those — but in the leaf case `recv.node` IS this very node, so
        /// a strong handle would store an `Rc` to SELF and the refcount could never
        /// reach zero. The computed case is no better: a synthesized twin holds a
        /// strong `OccurrenceOrigin::Synthesized { from }` back-pointer to this
        /// node, closing a two-node cycle. Neither is reachable by the hand-rolled
        /// [`drain_node`] walk, which drains `origin.from` and the `expr` children
        /// and matches the annotation slots with `..` — so the leak would be
        /// permanent AND invisible to the machinery written to prevent exactly it.
        /// A `Weak` has no such failure mode and needs no draining.
        ///
        /// Deliberately does NOT also carry the type: `set_inferred_type` records it
        /// on the same node three lines away (and the `Stamp` frame does so in the
        /// leaf case, where this node and the twin are one), so a second copy would
        /// be two facts that must agree with nothing enforcing it.
        lowered_receiver: RefCell<Option<Weak<NodeOccurrence>>>,
        /// Proposal 073 §2 — what this node's value becomes where it is used: paired with
        /// the dictionary of the instance it is, where a value of a known sort meets an
        /// abstract type, or converted through a constructor's fields. `None` everywhere a
        /// value is used at its own type. Written by the typer's instance pass
        /// ([`super::typing::stamp_instance_conversions`]); read by eval where the node is
        /// reduced.
        instance_conversion: RefCell<Option<super::typing::InstanceConversion>>,
        /// Proposal 073 §2 — on a call of an operation, the operation's parameters as the
        /// call's σ reads them once it is complete: `List.append`'s `xs: List[T = A]` is
        /// `List[T = Sp]` at a call whose arguments join at `Sp`. What the instance pass
        /// converts each argument to ([`super::typing::stamp_instance_conversions`]). Written
        /// by the typer where it completes the call; `None` on every other node.
        call_params: RefCell<Option<Rc<[(Symbol, crate::eval::value::Value)]>>>,
        /// Proposal 073 §2 — on a lambda, each parameter typed at a spec over a parameter
        /// (`lambda (x: Additive, a: x.T, b: x.T) -> a + b`) with the frame slot its value
        /// fills where the lambda is applied: the body's calls at `x.T` read that slot. Written
        /// by the typer's lambda arm; `None` on every other node.
        instance_binders: RefCell<Option<Rc<[(Symbol, Symbol)]>>>,
        /// WI-20261216-P0R3N — on a rule body's call, its operation's own `requires` at the
        /// call's σ, one per op-scoped slot in chain order: `Unit[T = E]` for `Pc2.both()`'s
        /// `requires Unit[T = Element]` under a requirement writing `Element = E`. What the
        /// weave routes to a condition of the clause where the call is dispatched through the
        /// clause's dictionary (`infer_rule_body_requirements`): the call meets them as any
        /// call does (kernel-language §8.7). Written by the typer where it types a rule body's
        /// call with an own half; `None` on every other node.
        call_requirements: RefCell<Option<Rc<[crate::eval::value::Value]>>>,
    },
    /// Rule head — positional wrapper around a Term-shaped head pattern.
    /// Args are `TermId` (KB-position content); the wrap exists for span
    /// + owner metadata only.
    RuleHead {
        functor: Symbol,
        pos_args: Vec<TermId>,
        named_args: Vec<(Symbol, TermId)>,
    },
    /// Pattern content — a match-time matcher (var binding, wildcard,
    /// literal, constructor destructure, tuple destructure). Patterns
    /// are not expressions: they have their own grammar (per `_pattern`
    /// in tree-sitter grammar.js — `pattern_var` / `pattern_wildcard` /
    /// `pattern_literal` / `pattern_constructor` / `pattern_tuple`) and
    /// are consumed by `eval/pattern.rs::match_pattern`, not the
    /// evaluator. WI-318: lifted from a TermId field on Lambda/Let/
    /// MatchBranch into a sibling NodeKind so the De Bruijn opener/
    /// closer + simp walkers handle pattern children uniformly via
    /// `for_each_pattern_child` + `reassemble_pattern`, dropping the
    /// per-pattern-field special-case arms that existed in the
    /// term-stored era.
    ///
    /// WI-819: `type_ann` is the pattern's `: T` annotation, and it is the
    /// ONLY one — `Expr::Let.type_annotation` is gone. It sits HERE, on the
    /// occurrence, rather than on any `Pattern` variant, and that placement is
    /// the whole point: an annotation is written about a pattern OCCURRENCE
    /// (`let p: T = e`), so which variant `p` happens to be must not decide
    /// whether the annotation has a home. It previously did — `type_ann` was
    /// declared on `Pattern::Var` ALONE, so `let x: T` landed on the pattern
    /// while `let (a, b): T` had to land on a second slot on the `let`, and the
    /// two channels drifted: the outer one rode NEITHER carrier after WI-342 T8
    /// / WI-814 deleted its term slot, so `let x: Int64 = 1` and
    /// `let x: String = 1` compared structurally EQUAL and shared a (now
    /// CACHEABLE) `GoalKey`.
    ///
    /// THE RULE, stated because the ticket asked for it: EVERY pattern may be
    /// annotated, including the ones that bind nothing. `let _: T = e` asserts
    /// the value's type and binds nothing — meaningful, and the grammar already
    /// admits it (`let_chain`, grammar.js). `let 5: Int64 = e` is odd but
    /// harmless. Hanging the slot on the occurrence makes this structural
    /// rather than a per-variant policy: there is no variant to exclude.
    ///
    /// Always an `Expr`-KIND occurrence (a TYPE expression — proposal 027.1
    /// types-are-terms), never `Type`-kind: the DeBruijn / σ / var-collect
    /// walkers reach a pattern's children through the generic occurrence walk,
    /// which asserts on a `Type`-kind node (the type-field→occurrence-child
    /// migration is still deferred — see `occurrence_has_unbound_var`). A
    /// `denoted`-bearing annotation therefore lowers through
    /// `value_to_term` + `expr_leaf_occ` on the way in, which is
    /// LOSSLESS since WI-390 and is exactly what the WI-517 binder channel has
    /// always done. The "a denoted type cannot be hash-consed" reasoning that
    /// once justified a second `Value`-only channel is false; do not revive it.
    Pattern {
        pattern: Pattern,
        type_ann: Option<Rc<NodeOccurrence>>,
    },
    /// Type content (WI-342). The `Value`-carried form of a `Type` entity
    /// whose subtree transitively contains a `denoted` (so it cannot be a
    /// hash-consed `Term` — the carrier rule, see
    /// `docs/design/entity-term-mapping.md` §1). Mirrors the
    /// `Type` sort (`stdlib/anthill/prelude/sort.anthill`). Sibling NodeKind
    /// per the WI-318 `Pattern` precedent: a distinct stdlib sort gets a
    /// distinct NodeKind. The poisoned spine is `Rc<NodeOccurrence>`-linked
    /// (uniform with `Expr`/`Pattern`, so `TermView` / `Drop` / occurrence
    /// substitution read it through the existing machinery); ground subtrees
    /// stay hash-consed `TermId` (carried in `TypeChild::Interned`).
    Type(TypeNode),
    /// EffectExpression content (WI-342). The sibling carrier for the
    /// `EffectExpression` sort, reached because a `denoted`-bearing effect
    /// label (`{-Modify[c]}`) poisons its containing row upward — the row is
    /// itself `Value`-carried (design doc §2). Kept a distinct NodeKind from
    /// `Type` because `EffectExpression` is a distinct sort.
    EffectExpr(EffectExprNode),
}

// ── Expr ────────────────────────────────────────────────────────

/// Structural expression IR. Every child slot is itself a
/// `Rc<NodeOccurrence>`; patterns stay as `TermId` (pattern reform is a
/// separate concern). Tagged-union over the apply / match / if / let /
/// lambda / instantiation / literal / requirement-rewrite forms.
#[derive(Debug, Clone)]
pub enum Expr {
    /// Direct function application — `apply(fn = f, args = [a, b])`.
    Apply {
        functor: Symbol,
        pos_args: Vec<Rc<NodeOccurrence>>,
        named_args: Vec<(Symbol, Rc<NodeOccurrence>)>,
        /// Call-site operation type arguments (`op[T = Int](args)`).
        /// Each entry: `(Some(name), type)` for `T = Int`, or
        /// `(None, type)` for positional `Int`. Empty for untyped calls.
        /// WI-342 S4b: a carrier-agnostic `Value` — a value-in-type type-arg
        /// (the `3` in `g[3](x)`) rides as `Value::Node` once `make_denoted`
        /// is retired; a ground type-arg is `Value::Term`. Treated by the
        /// DeBruijn/σ walkers via the carrier-agnostic `*_value_type` helpers
        /// (a `Value::Node` type carries no vars, so it passes through).
        type_args: Vec<(Option<Symbol>, Value)>,
        /// WI-20260829-W6JH0 — proposal 035 form (3): the COMPANION RECEIVER's
        /// instantiation type, `Map[K = String, V = Int64]` in
        /// `Map[K = String, V = Int64].empty()`. `None` for every other call shape.
        ///
        /// A SEPARATE FIELD FROM `type_args`, because the two say different things
        /// about the call and only one of them can be honoured today. `type_args`
        /// BINDS the callee's type parameters (and, through `call_bracket_scopes`,
        /// its parent sort's) for the duration of the call; this one says what the
        /// call's RESULT is, which is what 035 means by "method dispatch on it
        /// produces values typed at those bindings". Merging them would not work: a
        /// binding that only enters the call's substitution evaporates on a
        /// constructor, whose bare self-sort return is deliberately left untied
        /// (WI-1082, "NO SELF PARAMETER, NO TIE") — MEASURED, `Map.empty[K = Bool,
        /// V = Bool]()` reaches `type_args` and still accepts a `String` key.
        recv_type: Option<Value>,
    },
    /// Proposal 055 §2 / `docs/design/055-implementation.md` §1 — a NOMINAL TYPE
    /// EXPRESSION standing in a VALUE position: a bare sort / standalone-entity
    /// reference (`Cell`, `WorkItem`) or a sort-headed BRACKET application
    /// (`Cell[V = Int64]`). It denotes a value of the reflect `Type` sort.
    ///
    /// MINTED BY THE LOADER, ONCE, FROM THE RESOLVED HEAD, and never re-derived.
    /// §1 separates two questions — DENOTATION ("does this denote a `Type` here?")
    /// and VALIDATION ("does the enclosing expression accept one?") — and this
    /// variant IS the recorded answer to the first. No consumer may ask it again
    /// from the expected sort, from `kind_of(head)`, or from the term carrier.
    ///
    /// A VARIANT RATHER THAN A FLAG ON [`Expr::Apply`] / [`Expr::VarRef`],
    /// deliberately. Those two shapes are what a type value used to arrive as, and
    /// every reader that had to recognise one asked the symbol table itself
    /// (`kind_of(..) == Sort`) at four separate sites: the typer's bare-reference
    /// and sort-application arms, and eval's twins of both. Four readers agreeing
    /// about a shape is not one decision, it is four that can drift; a distinct
    /// variant makes `Apply { functor: <a sort> }` an ILLEGAL STATE instead.
    ///
    /// `pos_args` / `named_args` are the type arguments AS WRITTEN and are EMPTY for
    /// the bare form. The two faces are deliberately not normalized into one: a bare
    /// `Cell` backs onto `Ref(Cell)` and an applied `Cell[V = ?]` onto `Fn{Cell, …}`,
    /// which do NOT unify (proposal 055 §7 — the WI-206 lesson), so their difference
    /// is carried by the argument list rather than erased here and re-invented later.
    ///
    /// NOT carried through `materialize_from_handle` (term → occurrence): the term
    /// encoding is unchanged by this variant, so a round-trip returns the old
    /// `apply(…)` / `var_ref(…)` shape. That is structural rather than a gap, and it
    /// is the same argument [`Expr::Constructor::from_projection`] makes at its own
    /// site: operation bodies are STORED as occurrences (`op_body_node`), so a typed
    /// body never round-trips through a `Term` and back.
    TypeValue {
        /// The resolved sort / standalone-entity symbol the head named.
        head: Symbol,
        /// Type arguments written positionally — `Cell[Int64]`.
        pos_args: Vec<Rc<NodeOccurrence>>,
        /// Type arguments written by parameter name — `Cell[V = Int64]`.
        named_args: Vec<(Symbol, Rc<NodeOccurrence>)>,
    },
    /// Higher-order application — `predicate(args...)` where predicate is
    /// an expression rather than a known operation symbol.
    HoApply {
        predicate: Rc<NodeOccurrence>,
        args: Vec<Rc<NodeOccurrence>>,
    },
    /// Entity construction — `MyEntity(field: value)`.
    Constructor {
        name: Symbol,
        pos_args: Vec<Rc<NodeOccurrence>>,
        named_args: Vec<(Symbol, Rc<NodeOccurrence>)>,
        /// WI-762: this is the `TupleLiteral` a MULTI-member distributive
        /// projection `x.(m1, …, mn)` desugared into (§6.8), not a tuple written
        /// as one. Set by the loader from `SimpleTermStore::is_projection`; `false`
        /// for every other constructor, including a hand-written tuple whose fields
        /// happen to be column accesses on one receiver.
        ///
        /// A FIELD OF THE `Expr` rather than a slot beside it, deliberately. Note
        /// what the reason is NOT: [`NodeOccurrence::rebuilt_expr`] does carry the
        /// beside-the-`Expr` state it knows about — `Synthesized` provenance AND
        /// `inferred_type` — so "rebuilds drop side slots" would be false. The reason
        /// is that `rebuilt_expr` is not the only rebuild path: `substitute_occurrence`
        /// (`node_occurrence.rs`), `term_view`, `resolve`, and `body_specialize` build
        /// replacement nodes with `new_expr` / `synthesized_expr` directly, and each
        /// beside-slot must be re-carried at every one of them by hand. Missing one is
        /// SILENT, and here it re-reads a projection as a tuple of independent
        /// single-column relations — the exact mis-typing WI-732 removed. Riding
        /// INSIDE the `Expr` makes every rebuild site a compile error until it decides.
        ///
        /// NOT carried by `materialize_from_handle` (term → occurrence), which has no
        /// parse provenance to read. That is structural rather than a gap: op and rule
        /// bodies are stored AS OCCURRENCES (`op_body_node` / `rule_body_nodes`) and
        /// persistence stores facts, not bodies, so a typed body never round-trips
        /// through a `Term` and back. (The weaker argument — "by the time anything
        /// materializes the projection is already a `project_run` call" — is a claim
        /// about pass ordering that nothing checks; the structural one does not decay.)
        from_projection: bool,
        /// The receiver the construction is called at — a written `Box[V = Int64].mk(5)`,
        /// or a constructor named through an alias that fixes parameters, `CA.mk(5)` —
        /// which binds the sort's parameters for it as [`Expr::Apply`]'s `recv_type` does
        /// for an operation call. `None` for a construction that names no instance. Set in
        /// an operation body only: a constructor in a rule body is a term the clause
        /// matches and takes none.
        ///
        /// A field of the `Expr` for the reason `from_projection` is one: every rebuild
        /// site decides whether it carries it.
        recv_type: Option<Value>,
        /// The bracket written on the constructor itself — `Box.mk[V = Int64](5)` — as
        /// [`Expr::Apply`]'s `type_args` carries an operation call's. A constructor
        /// declares no type parameters, so each entry binds a parameter of its sort.
        /// Empty for a construction that writes none, and set in an operation body only,
        /// as `recv_type` is.
        type_args: Vec<(Option<Symbol>, Value)>,
    },
    /// `match` expression with branches.
    Match {
        scrutinee: Rc<NodeOccurrence>,
        branches: Vec<MatchBranch>,
    },
    /// `if cond then ... else ...` expression.
    If {
        condition: Rc<NodeOccurrence>,
        then_branch: Rc<NodeOccurrence>,
        else_branch: Rc<NodeOccurrence>,
    },
    /// `let pat = value in body`. WI-318: `pattern` is a Pattern-kind
    /// occurrence (typically `Pattern::Var { name }`).
    ///
    /// WI-819: there is NO `type_annotation` field. The `let p: T = …`
    /// annotation (WI-185) rides the PATTERN occurrence's `type_ann`, the one
    /// annotation channel — see [`NodeKind::Pattern`]. It lived here only
    /// because `type_ann` used to be declared on `Pattern::Var` alone, which
    /// left a non-`Var` pattern nowhere to put it; a slot that exists to
    /// compensate for another slot's narrowness is the defect, not the fix.
    /// Do not restore it: a second channel would immediately re-open the
    /// question of which one a reader must consult, and this one had no term
    /// carrier at all after WI-342 T8 / WI-814.
    Let {
        pattern: Rc<NodeOccurrence>,
        value: Rc<NodeOccurrence>,
        body: Rc<NodeOccurrence>,
    },
    /// Lambda — `(param) => body`. WI-318: `param` is a Pattern-kind
    /// occurrence (typically `Pattern::Var { name }`
    /// for `lambda x -> ...` or `Pattern::Tuple` for
    /// `lambda (a, b) -> ...`).
    Lambda {
        param: Rc<NodeOccurrence>,
        body: Rc<NodeOccurrence>,
    },
    /// In-body / control-flow proof (proposal 025 §"In-body and
    /// control-flow proofs", WI-538) — `proof <target> [by <strategy>]
    /// [conclude <P>] end <body>`. The Tier-2 fallback for guarded-effect
    /// discharge: the typer proves the goal (the `conclude` occurrence if
    /// present, else the `target` rule's head) from the local Γ
    /// (`prove_from_gamma`), and on success `assume`s it into Γ for
    /// `body` — the proof-as-producer modification rule (proposal 050).
    Proof {
        /// Proof name: a rule reference (no `conclude`) or a citation
        /// handle (with `conclude`). Resolved at load (see
        /// `Expr::Proof` lowering).
        target: Symbol,
        /// `by <strategy>` tactic name (`derivation` ⇒ Tier-A inline;
        /// any other ⇒ Tier-B external). `None` ⇒ open obligation
        /// (contributes nothing to Γ).
        strategy: Option<Symbol>,
        /// `using` cited lemmas (resolved), for lexical-scope citation.
        using: Vec<Symbol>,
        /// The inline goal `conclude <P>`; `None` ⇒ goal is the `target`
        /// rule's head.
        conclude: Option<Rc<NodeOccurrence>>,
        /// The continuation expression after the proof.
        body: Rc<NodeOccurrence>,
    },
    /// Generic instantiation — `Name { bindings }`.
    Instantiation {
        name: Symbol,
        pos_args: Vec<Rc<NodeOccurrence>>,
        named_args: Vec<(Symbol, Rc<NodeOccurrence>)>,
    },
    /// Method-call (dot) syntax — `receiver.name(args)` or `receiver.name`
    /// (WI-278). A pre-dispatch form emitted by the converter for
    /// value-receiver dot forms: the operation isn't resolved yet, only the
    /// textual member `name` and the receiver expression are known. The
    /// typer dispatches it (WI-279, proposal 043 §6) — once the receiver's
    /// least sort is known — by synthesizing an `Apply(op, [receiver, …args])`
    /// when `name` resolves to an operation declared on that sort, then
    /// re-typing that apply. No match ⇒ a `DotDispatchNoMatch` error at the
    /// dot's source span. `name`-less field access has empty arg lists; a
    /// method call carries its positional / named args.
    DotApply {
        receiver: Rc<NodeOccurrence>,
        name: Symbol,
        pos_args: Vec<Rc<NodeOccurrence>>,
        named_args: Vec<(Symbol, Rc<NodeOccurrence>)>,
        /// The call-site type arguments written on the dot — `red().score[Score =
        /// ByHeat]()` — in [`Expr::Apply`]'s `type_args` shape. The typer hands them to
        /// the call the dot resolves to, and refuses them where the dot resolves to no
        /// operation call (a field, a column, a type member, a dot rule, a receiver that
        /// denotes a sort). Set where a call's bracket is read (an operation body, a
        /// const's value, a rule body's compound expression); empty elsewhere, where the
        /// end-of-file sweep refuses the bracket.
        type_args: Vec<(Option<Symbol>, Value)>,
    },
    /// List literal `[a, b, c]`.
    ListLit(Vec<Rc<NodeOccurrence>>),
    /// Set literal `{a, b, c}`.
    SetLit(Vec<Rc<NodeOccurrence>>),
    /// Tuple literal `(a, b, key: c)`.
    TupleLit {
        positional: Vec<Rc<NodeOccurrence>>,
        named: Vec<(Symbol, Rc<NodeOccurrence>)>,
    },

    // ── Post-elaboration forms (req_insertion / typer rewrites) ─────
    /// `apply_within` — function application with a requirements channel.
    ApplyWithin {
        functor: Symbol,
        args: Vec<Rc<NodeOccurrence>>,
        named_args: Vec<(Symbol, Rc<NodeOccurrence>)>,
        requirements: Vec<Rc<NodeOccurrence>>,
        /// Call-site operation type arguments (`op[T = Int](args)`),
        /// mirroring `Expr::Apply.type_args` (WI-272). Each entry is
        /// `(Some(name), type)` for `T = Int`, or `(None, type)` for
        /// positional `Int`. Empty when the call site doesn't bind any
        /// (the typer-resolved values for inferred slots live in
        /// `NodeKind::Expr`'s typer stamps).
        /// WI-342 S4b: carrier-agnostic `Value`, mirroring `Apply.type_args`.
        type_args: Vec<(Option<Symbol>, Value)>,
    },
    /// Higher-order `apply_within`.
    HoApplyWithin {
        predicate: Rc<NodeOccurrence>,
        args: Vec<Rc<NodeOccurrence>>,
        requirements: Vec<Rc<NodeOccurrence>>,
    },
    /// Constructor with a requirements channel.
    ConstructorWithin {
        name: Symbol,
        pos_args: Vec<Rc<NodeOccurrence>>,
        named_args: Vec<(Symbol, Rc<NodeOccurrence>)>,
        requirements: Vec<Rc<NodeOccurrence>>,
    },
    /// Lambda carrying captured requirements. WI-318: `param` is a
    /// Pattern-kind occurrence (see `Lambda.param`).
    LambdaWithin {
        param: Rc<NodeOccurrence>,
        body: Rc<NodeOccurrence>,
        requirements: Vec<Rc<NodeOccurrence>>,
    },
    /// `requirement_at_sort(chain, slot)` projection.
    RequirementAtSort {
        chain: Rc<NodeOccurrence>,
        slot: i64,
    },
    /// The dictionary construction node, `Dictionary(sub₀ … subₙ₋₁, impl: S)`.
    ///
    /// WI-1045 — ONE SPELLING with the VALUE it evaluates to
    /// (`requirement-channel.md` §9): same functor
    /// (`anthill.realization.runtime.Dictionary`), same key set (positional
    /// sub-dictionaries, one named `impl`). It was
    /// `construct_requirement(impl_functor =, requirements = <list>)` — a second
    /// constructor for one thing, whose key names and child carrier both differed
    /// from the value's.
    Dictionary {
        impl_sort: Symbol,
        subs: Vec<Rc<NodeOccurrence>>,
        /// A tuple's `TypeValue` instance's labels, one per sub, in the tuple type's order
        /// (`eval::dictionary::Dictionary::build_labelled`); `None` for every other.
        labels: Option<Rc<[Symbol]>>,
        /// The application the dictionary is for, the spec view `SortView(Spec, …)`, where its
        /// provider provides the spec at more than one (`eval::dictionary::Dictionary::
        /// build_at`); `None` for every other.
        at: Option<TermId>,
        /// What the dictionary runs for each operation of its spec, chosen where the node was
        /// built (`typing::dictionary_operations`, WI-20261216-P0R3N); none for a spec with no
        /// operation. The value it evaluates to holds the same value.
        ops: crate::eval::dictionary::DictionaryOps,
    },
    /// `var_ref(name)` — a body reading a `__req_*` requirement param.
    VarRef {
        name: Symbol,
    },

    // ── Leaves ──────────────────────────────────────────────────────
    Var(Var),
    Const(Literal),
    /// WI-714 (proposal 052) — a pre-built `Value` spliced into the occurrence
    /// tree by a compile-time macro (`guarded_of`). Evaluates to the carried
    /// value verbatim: the Value-carrier generalization of `Const(Literal)`,
    /// letting a macro hand a computed value (a `LogicalQuery` goal recipe) to a
    /// runtime builtin (`where_run`) without a hash-consed round-trip. A leaf —
    /// no occurrence children — and structurally `Opaque` in `TermView` (a
    /// pre-evaluated node, like the native carriers `Relation`/`Stream`).
    Spliced(Value),
    Ref(Symbol),
    Ident(Symbol),
    Bottom,
}

// WI-078 (proposal 027, Phase A step a): `Clone` so a `MatchDispatch`
// `AwaitState` — and the `Frame`/`ActivationStack` above it — can be snapshotted
// for continuation capture (`snapshot_eval_state`). All fields are already
// cloneable (`Rc`/`Option<Rc>`/`SourceSpan`).
#[derive(Debug, Clone)]
pub struct MatchBranch {
    /// WI-318: pattern is now a Pattern-kind occurrence (or
    /// `Expr::Var`-kind for reflection meta-vars). Walked structurally
    /// by `for_each_child` via the `Match` arm.
    pub pattern: Rc<NodeOccurrence>,
    pub guard: Option<Rc<NodeOccurrence>>,
    pub body: Rc<NodeOccurrence>,
    pub span: SourceSpan,
}

// ── Pattern ─────────────────────────────────────────────────────

/// Structural pattern IR (WI-318). One-to-one with the surface
/// `_pattern` non-terminal in tree-sitter `grammar.js`
/// (`pattern_var` / `pattern_wildcard` / `pattern_literal` /
/// `pattern_constructor` / `pattern_tuple`). Each sub-pattern slot is
/// itself an `Rc<NodeOccurrence>` whose `.kind` is
/// `NodeKind::Pattern(...)` — so opener / closer / simp walkers handle
/// pattern children via the same `for_each_*_child` + reassemble
/// shape they use for `Expr`.
///
/// Patterns do NOT contain `Term::Var(DeBruijn)` in any production
/// path (the grammar's `pattern_var` is a bare identifier — see
/// `tree-sitter-anthill/grammar.js:975`); the binding name is a
/// `Symbol`, resolved as a frame-local at eval time, not as a rule
/// logical-var.
///
/// WI-819: a `: T` annotation is NOT a field of any variant here — it hangs on
/// the enclosing [`NodeKind::Pattern`] occurrence, uniformly for all five
/// shapes. See that doc for why (`Var`-only was what forced a second,
/// carrier-less annotation channel onto `Expr::Let`).
#[derive(Debug)]
pub enum Pattern {
    /// `pattern_var p` — bind the scrutinee to a frame-local named
    /// `name`.
    Var { name: Symbol },
    /// `_` — match anything, bind nothing.
    Wildcard,
    /// `42`, `"hi"`, `true`, etc. — match by literal value.
    Literal { value: Literal },
    /// `Cons(h, t)` — destructure an entity / tagged-term scrutinee.
    Constructor {
        name: Symbol,
        pos_args: Vec<Rc<NodeOccurrence>>,
        named_args: Vec<(Symbol, Rc<NodeOccurrence>)>,
    },
    /// `(a, b)` — destructure a tuple scrutinee.
    Tuple {
        /// The binder list, in written order. ALWAYS authoritative for how many
        /// binders this pattern writes and which sub-pattern is which — `labels`
        /// only says which COMPONENT each one selects.
        positional: Vec<Rc<NodeOccurrence>>,
        /// WI-803: the component NAME each binder selects, resolved by the typer
        /// from the pattern's expected named-tuple type
        /// (`bind_and_label_pattern`), and read by `match_tuple_pattern` to fetch
        /// components BY LABEL instead of by slot.
        ///
        /// Either EMPTY — the typer had no tuple type for this pattern, so the
        /// matcher falls back to reading the value's own component order — or
        /// exactly as long as `positional`, one label per binder. Never partially
        /// filled; the matcher `debug_assert`s the invariant it relies on.
        ///
        /// This is what makes a permuted value safe to destructure, and so what
        /// let `TupleAlign::DATA` become fully name-keyed (WI-788 → WI-804 →
        /// WI-803). A binder name is still a fresh binder, NOT a selector: the
        /// label comes from the TYPE's component at that slot, never from what the
        /// binder happens to be called.
        ///
        /// Deliberately a SIBLING of `positional` rather than a re-slotting of the
        /// sub-patterns into a `named` half (which is how WI-803's ticket sketched
        /// it, and which this replaced). Every reader of a tuple pattern's binder
        /// list — `binder_arity` here, `lambda_binder_slots` and
        /// `bind_and_label_pattern` in kb/typing.rs, `destructure_bindings`'
        /// leaf-selector walk — reads `positional`, and moving the sub-patterns out
        /// of it would have left each of those reading an EMPTY list with no type
        /// error to say so. Labelling is an annotation on the list, not a different
        /// list.
        labels: Vec<Symbol>,
    },
}

impl Pattern {
    /// How many BINDERS this pattern writes when it stands as a parameter list:
    /// a tuple pattern is the list (`lambda (a, b) -> …` writes two), and every
    /// other pattern binds exactly ONE value (`lambda x`, `lambda _`, a
    /// constructor or literal pattern, and — WI-620 — the grouped `lambda (x)`,
    /// which unwraps to `x` at conversion rather than becoming a 1-tuple).
    ///
    /// ONE definition, deliberately shared by the two sides that must agree on
    /// it: the TYPER reads it as the size of the lambda's own tuple (kernel-language
    /// §4.4, "A lambda's tuple is its pattern's" — `lambda_own_tuple`,
    /// `callable_written_at_slot`) and the RUNTIME decides how many arguments a closure
    /// accepts (`gather_closure_arg`, WI-784). A disagreement between those two is not a
    /// cosmetic drift — it is a program that typechecks and then traps at eval,
    /// which is exactly the defect WI-784 removed. Keep them on this one rule.
    ///
    /// WI-803: `labels` does not enter the count. It annotates the binder list
    /// with the component each entry selects; it does not add binders, and the
    /// invariant is that it is empty or exactly `positional.len()` long.
    pub fn binder_arity(&self) -> usize {
        match self {
            Pattern::Tuple { positional, .. } => positional.len(),
            _ => 1,
        }
    }
}

// ── TypeNode / EffectExprNode (WI-342) ──────────────────────────

/// A child slot of a [`TypeNode`] / [`EffectExprNode`] — either an **interned**
/// hash-consed subtree (no `denoted` beneath it, so it stays a `TermId`) or a
/// **poisoned** subtree on the `denoted` spine, carried as a sibling
/// `Rc<NodeOccurrence>` (a `NodeKind::Type` or `NodeKind::EffectExpr`). The
/// minimal-`Value`-spine principle: only the path from a container down to a
/// `denoted` is `Value`-carried; everything else stays interned.
///
/// **`Interned`, NOT `Ground` — the variant was renamed because the word meant two
/// things in one crate.** Here the question is HASH-CONSABILITY, and the opposite of
/// this arm is POISONED, not variable-bearing. Elsewhere `ground` is the LOGICAL
/// property — `resolved_type_is_ground`, `GroundCheck::Ground`, `BuiltinTag::Ground`
/// behind `anthill.reflect.ground` — meaning no variable anywhere, so a relation may
/// decide. The two disagree on exactly one shape and it is a common one: a
/// `Term::Var(Var::Global(v))` type is INTERNED (a `TermId`, no `denoted`) and is NOT
/// ground. Under the old name the doc below said `type_var` is "always ground", which
/// is true only in this arm's sense and false in the other.
///
/// `Rc<NodeOccurrence>` (not `Box<TypeNode>`) so a poisoned child is read
/// through `TermView::pos_arg`/`named_arg` as a `ViewItem::Node`, drained by
/// the iterative `Drop`, and spliced by `substitute_occurrence` — exactly the
/// machinery `Expr`/`Pattern` children already use.
#[derive(Clone, Debug)]
pub enum TypeChild {
    Interned(TermId),
    Node(Rc<NodeOccurrence>),
}

/// WI-20260904-02ERR: WIDEN a type occurrence back to a `Value`, restoring the
/// VALUE-POSITION spelling of a variable.
///
/// THE INVARIANT: a BARE type variable in VALUE position is `Value::Var`; [`TypeNode::Var`]
/// is only its NESTED spelling inside the `TypeChild`/`TypeNode` spine. That split is what
/// makes substitution total — σ resolves a `Value::Var` directly, and a nested one is
/// resolved by [`map_type_child`], which returns a `TypeChild` and so CAN change carrier
/// when the binding arrives. Neither σ walk can re-carry a variable that is the WHOLE
/// occurrence, so one must never escape into value position.
///
/// EVERY WIDENING OUT OF THE SPINE MUST GO THROUGH HERE. `/code-review` found two that did
/// not — `typing::view_item_value` (reached from `type_child_view_item`, i.e. any
/// `TermView` read of an arrow's param) and the projection elimination's occurrence walk
/// (since WI-20260929-0RP29 one walk over `extract_type`, whose reads come through here) —
/// and the symptom
/// is a WRONG ACCEPT, not a crash: an un-annotated lambda's param read back as
/// `Value::Node(var)` is not resolved by `walk_type_deep_value`, so `resolved_type_is_ground`
/// answers false and `arrow_params_compatible` never runs. That is the WI-836 / WI-1084 hole
/// reopened on a new carrier.
pub fn occurrence_as_type_value(occ: &Rc<NodeOccurrence>) -> crate::eval::value::Value {
    use crate::eval::value::Value;
    match &occ.kind {
        NodeKind::Type(TypeNode::Var(v)) => Value::Var(*v),
        _ => Value::Node(Rc::clone(occ)),
    }
}

/// [`occurrence_as_type_value`] for a whole `TypeChild`.
pub fn type_child_as_value(child: &TypeChild) -> crate::eval::value::Value {
    match child {
        TypeChild::Interned(t) => crate::eval::value::Value::term(*t),
        TypeChild::Node(o) => occurrence_as_type_value(o),
    }
}

/// Structural `Type`-sort IR (WI-342). One arm per `Type` entity variant that
/// can sit on a `denoted` spine for the first migrated producer
/// (`{-Modify[c]}`). THE MEMBERSHIP RULE: a form gets an arm here iff it can
/// TRANSITIVELY CONTAIN a `denoted`, OR needs an identity of its own. `sort_ref` and
/// `nothing` are LEAVES that satisfy neither — no children, so no `denoted` can ever be
/// beneath them, and each is shared across every signature that names it — which is why
/// they have no arm and always ride [`TypeChild::Interned`]. That is also the answer to
/// "why is a `Ref` not a `Node`": not a preference for interning, but that it can never
/// need the other carrier. `type_var` USED to be listed here and no longer is; see
/// [`TypeNode::Var`].
///
/// (The old wording listed `named_tuple` here as unrepresented, which is STALE:
/// [`TypeNode::NamedTuple`] exists — a tuple has children, so it can carry a `denoted`.
/// The list was "variants the slice doesn't yet mint" and outlived its slice.)
///
/// THE RULE WAS EXTENDED, deliberately, by WI-20260904-02ERR: [`TypeNode::Var`] is a LEAF
/// with an arm. The membership rule now reads "a form gets an arm iff it can TRANSITIVELY
/// CONTAIN a `denoted`, OR needs an identity of its own". The second clause is the
/// carrier rule WI-20260904-DTY3B settled — the carrier is chosen by whether a subtree is
/// WORTH SHARING, not by whether it is CAPABLE of being shared — and a per-site-unique
/// type variable is never worth sharing. `sort_ref` and `nothing` remain LEAVES WITHOUT an
/// arm under the first clause, and interning is what genuinely pays for them: `Int64`
/// across 500 signatures is one `TermId` against 500 identity-bearing `Rc`s.
///
/// "carry no `denoted`", not "are always ground", which is what this said: `type_var`
/// is not ground in the LOGICAL sense at all. See [`TypeChild`] for the two readings
/// the old wording ran together.
#[derive(Debug)]
pub enum TypeNode {
    /// `type_var(v)` — a TYPE VARIABLE carried per-site instead of interned
    /// (WI-20260904-02ERR). A LEAF: it can never contain a `denoted`, so it is here under
    /// the membership rule's SECOND clause — it needs an identity of its own.
    ///
    /// WHY IT IS NOT A `TermId`. A `Var::Global` is minted fresh per site, so
    /// `Term::Var(Global(v))` hash-conses with nothing and is never released — one pinned
    /// `TermStore` slot per binder PER LOAD, unbounded in a process that loads repeatedly
    /// (an embedder, a long-lived CLI session). That is CLAUDE.md's "transient terms are
    /// deliberately NOT interned", applied to the one form that was still violating it.
    ///
    /// WHICH `Var` KINDS REACH HERE IS A POLICY AT THE MINT, not a limit of this arm:
    /// `DeBruijn` is the canonical variable of every STORED rule and is therefore
    /// heavily shared — worth interning, and left interned. See
    /// [`crate::kb::KnowledgeBase::make_type_var_occ`] for the decision and its reason.
    ///
    /// A container holding one becomes non-interned by the SAME predicate a `denoted`
    /// child triggers (`matches!(c, TypeChild::Node(_))`), so no container needed a new
    /// case for this.
    Var(Var),
    /// `denoted(value: NodeOccurrence)` — the poison source. `value` is an
    /// `Expr`-kind occurrence (e.g. `Expr::Ref(c)`), identity-bearing and
    /// span-carrying, which is exactly why its containers cannot hash-cons.
    Denoted { value: Rc<NodeOccurrence> },
    /// `parameterized(base, bindings)` — `base` is usually a ground
    /// `sort_ref`; a binding's value is what carries the `denoted`.
    Parameterized {
        base: TypeChild,
        bindings: Vec<(Symbol, TypeChild)>,
    },
    /// `effects_rows(effects_expr: EffectExpression)` — the bridge from the
    /// `EffectExpression` sort into a `Type` slot; `effects_expr` wraps a
    /// `NodeKind::EffectExpr` child.
    EffectsRows { effects_expr: TypeChild },
    /// `arrow(param, result, effects)` — `Function[A = param, B = result, E = effects]`
    /// (kernel-language §4.4, "Every arrow is a `Function`"). `param` is the tuple `A`: the
    /// parameter list `(p₁: T₁, …, pₙ: Tₙ)` for n ≠ 1, the parameter's type for one, `()` for
    /// none. No parameter count stands beside it, so `((a: A, b: B)) -> R` and
    /// `(a: A, b: B) -> R` are one term.
    ///
    /// `binders` are the arrow's own parameters by position: a `Value`-carried
    /// `List[Term]`, each the place as a type holds it (`denoted`, what a row label
    /// `Modify[k]` holds) or the positional label `_i` at a position that binds no single
    /// name. A label of the row is aligned to another arrow's parameter by its index here,
    /// whatever expression the value came through, and two arrows are compared with their
    /// parameters matched by it. An arrow formed from a lambda or an operation records them,
    /// and so does a written one whose row names one — an operation's callback parameter by
    /// the places registered for it (`<op>.f.a`), any other by fresh ones. It lives outside
    /// `param`: for one parameter `param` is the parameter's type, which a type variable may
    /// be bound to.
    Arrow {
        param: TypeChild,
        result: TypeChild,
        effects: TypeChild,
        binders: Option<Value>,
    },
    /// `named_tuple(fields: List[TypeField])` — a tuple type whose fields are
    /// `TypeField(name, type)` records. WI-342: minted when a tuple literal has a
    /// field whose type is `denoted`-bearing (a `Value::Node`, e.g. a tuple element
    /// that is a lambda carrying `Modify[c]`). WI-361: `fields` is a `Value`-carried
    /// `List[TypeField]` mirroring the hash-consed term form `make_named_tuple_type`
    /// builds — a ground field type rides as `Value::Term`, a poisoned one as
    /// `Value::Node` — so `TermView` reads this carrier and its term twin
    /// identically (one `fields` child; no special-cased reader).
    NamedTuple { fields: Value },
    /// WI-1083 — `poly_type(binders, body)`, a UNIVERSALLY quantified type. `body` is
    /// the quantified type (an `Arrow`, at the one mint site there is); `binders` is a
    /// `Value`-carried `List[Term]` of the bound VARIABLES — mirroring
    /// [`TypeNode::NamedTuple`]'s `fields`, so a binder rides as `Value::Term` and
    /// `TermView` reads this child the same way on either carrier.
    ///
    /// THE BINDERS ARE VARIABLES, NOT NAMES, and the reason is WI-1079's rule read one
    /// level up: `id` is a variable's identity and `name` is not, so a name-keyed
    /// binder list could not say WHICH occurrences of `body` it binds — which is a
    /// binder's whole content. See the `PolyType` entity doc in
    /// `stdlib/anthill/prelude/sort.anthill`.
    ///
    /// `context` IS THE `=>` OF `∀a. C a => t` and is empty except where (c) put it there.
    ///
    /// ALWAYS A `Value::Node`, never a hash-consed term: the body is an arrow, and
    /// `make_arrow_value` mints one unconditionally as an occurrence (the
    /// representation note disclaims hash-consing for binders). There is deliberately
    /// no term twin to keep in step.
    PolyType {
        binders: Value,
        /// WI-20260904-50B2K part (c) — the CONSTRAINTS on the binders (`∀a. C a => t`),
        /// a `Value`-carried `List[Term]` read exactly like `binders`. EMPTY for every
        /// producer that predates (c), which is what keeps a plain ∀ unchanged. See the
        /// `PolyType` entity doc in `stdlib/anthill/prelude/sort.anthill` for why a
        /// context is NOT the per-binder bound §5.4 has no spelling for.
        context: Value,
        body: TypeChild,
    },
    /// `expr_carried(value, member)` — the Node carrier for an expression-carried
    /// type projection whose receiver is COMPOUND (a field path `a.b`, not a single
    /// value ref). The ground single-ref form `s.T` rides a hash-consed
    /// `Fn{ExprCarried, value: Ref(s), member: Ref(M)}` term (no Node — see
    /// `KnowledgeBase::make_expr_carried`); THIS carrier is for `a.b.T`, where the
    /// receiver is itself an occurrence (a `DotApply` field access — now structural,
    /// WI-397). `value` is the receiver occurrence (`TypeChild::Node`); `member` is
    /// the projected type member as `TypeChild::Interned(Ref(sym))` — mirroring the
    /// term form so `TermView` reads both carriers identically.
    ExprCarried { value: TypeChild, member: TypeChild },
    /// A type written through a type ALIAS: `alias` is the name as written (`IntBox`), and
    /// `stands_for` the type it stands for (`Box[V = Int64]`), read off the alias's
    /// declaration where the name was lowered.
    ///
    /// It is here under the membership rule's second clause — it needs an identity of its
    /// own: the name written at this place, which the shared term of the type it stands
    /// for cannot say.
    ///
    /// NO `Type` ENTITY VARIANT IS BEHIND IT. Every structural read — [`TermView`]'s head,
    /// keys and children, the index, unification — is the read of `stands_for`, so an
    /// alias is invisible to whatever asks what the type is. The name is read by
    /// [`written_alias`] alone, for a message.
    Aliased { alias: Symbol, stands_for: TypeChild },
    /// A parameter slot the author LEFT OUT, holding the parameter's declared default
    /// (proposal 069 §1.4): `E = {}` of a written `Function[A, B]`, under `effects E = ?
    /// default {}`. `param` is the parameter, `stands_for` the default as this
    /// application instantiated it.
    ///
    /// It is here for the same reason [`Self::Aliased`] is: what was written at this place
    /// — nothing — is a fact the shared term of the default cannot say. Every structural
    /// read is the read of `stands_for`, so the slot IS the default to whatever asks what
    /// the type is; what asks what was written is the carrier rule
    /// (`check_sort_parameter_carriers`, which reads the slot as left out). A default that
    /// is a VARIABLE is never wrapped, as an alias of a type parameter is not
    /// (`Loader::bare_alias_read`): the readers that ask whether a type is a variable match
    /// it by carrier.
    Defaulted { param: Symbol, stands_for: TypeChild },
}

impl TypeNode {
    /// The type a transparent wrapper stands for — [`Self::Aliased`]'s and
    /// [`Self::Defaulted`]'s — whose every structural read is that type's.
    pub fn stands_for(&self) -> Option<&TypeChild> {
        match self {
            TypeNode::Aliased { stands_for, .. } | TypeNode::Defaulted { stands_for, .. } => {
                Some(stands_for)
            }
            _ => None,
        }
    }
}

/// Is `v` a slot its author left out, filled from the parameter's default
/// ([`TypeNode::Defaulted`])?
pub fn is_default_fill(v: &crate::eval::value::Value) -> bool {
    matches!(v, crate::eval::value::Value::Node(occ)
        if matches!(occ.as_type(), Some(TypeNode::Defaulted { .. })))
}

/// The alias a type was written through, when `occ` is one ([`TypeNode::Aliased`]) —
/// `IntBox` of a type written `IntBox`. `None` for any other occurrence, and for a sort
/// that stands for itself (the node-carrier control's wrapper), which is no alias.
pub fn written_alias(kb: &KnowledgeBase, occ: &NodeOccurrence) -> Option<Symbol> {
    let NodeKind::Type(TypeNode::Aliased { alias, stands_for }) = &occ.kind else {
        return None;
    };
    let stands_for_itself = matches!(
        stands_for,
        TypeChild::Interned(t) if matches!(kb.get_term(*t), Term::Ref(s) if s == alias)
    );
    (!stands_for_itself).then_some(*alias)
}

/// Structural `EffectExpression`-sort IR (WI-342). Mirrors the row algebra
/// (`merge`/`present`/`absent`/`open`/`empty_row`) in
/// `stdlib/anthill/prelude/sort.anthill`.
#[derive(Debug)]
pub enum EffectExprNode {
    /// `merge(left, right)` — row union; the canonical form right-folds atoms.
    Merge { left: TypeChild, right: TypeChild },
    /// `present(label: Type)` — a single present effect label.
    Present { label: TypeChild },
    /// `guarded(label: Type, guard: List[reflect.Term])` — a CONDITIONAL present
    /// effect (proposal 048 / WI-478): present iff `guard` is not refuted at the
    /// call site (discharge is WI-067; conservatively present until then). `label`
    /// is the effect `Type` (as in `Present`); `guard` is a `Value`-carried
    /// `List[reflect.Term]` of goal terms — mirroring [`TypeNode::NamedTuple`]'s
    /// `fields: Value`, so a ground guard rides as `Value::Term` and a denoted /
    /// occurrence-bearing one as `Value::Node`, read identically through `TermView`.
    Guarded { label: TypeChild, guard: Value },
    /// `absent(label: Type)` — a `-e` absence guarantee.
    Absent { label: TypeChild },
    /// `open(tail: Type)` — a row-variable tail.
    Open { tail: TypeChild },
    /// `empty_row` — the closed empty row (ground; no children).
    EmptyRow,
}

impl EffectExprNode {
    /// The constructor this node is — the one classification
    /// ([`crate::kb::effect_ctor`], WI-20260930-K5KQ9), so the view reads the node's
    /// functor and fields off it and spells neither.
    pub fn ctor(&self) -> crate::kb::effect_ctor::EffectCtor {
        use crate::kb::effect_ctor::EffectCtor;
        match self {
            EffectExprNode::Merge { .. } => EffectCtor::Merge,
            EffectExprNode::Present { .. } => EffectCtor::Present,
            EffectExprNode::Guarded { .. } => EffectCtor::Guarded,
            EffectExprNode::Absent { .. } => EffectCtor::Absent,
            EffectExprNode::Open { .. } => EffectCtor::Open,
            EffectExprNode::EmptyRow => EffectCtor::EmptyRow,
        }
    }

    /// The node's children in its constructor's declared field order — `ctor().fields()[i]`
    /// names `children()[i]` — so a reader keyed by field takes the child by position and
    /// spells no field of its own.
    pub fn children(&self) -> SmallVec<[EffectChild<'_>; 2]> {
        match self {
            EffectExprNode::Merge { left, right } => {
                SmallVec::from_buf([EffectChild::Type(left), EffectChild::Type(right)])
            }
            EffectExprNode::Present { label } | EffectExprNode::Absent { label } => {
                smallvec::smallvec![EffectChild::Type(label)]
            }
            EffectExprNode::Guarded { label, guard } => {
                SmallVec::from_buf([EffectChild::Type(label), EffectChild::Goals(guard)])
            }
            EffectExprNode::Open { tail } => smallvec::smallvec![EffectChild::Type(tail)],
            EffectExprNode::EmptyRow => SmallVec::new(),
        }
    }
}

/// A child of an [`EffectExprNode`]: a type, or the goals a `guarded` atom's guard holds
/// (a `List[reflect.Term]`, which is no type).
#[derive(Clone, Copy)]
pub enum EffectChild<'a> {
    Type(&'a TypeChild),
    Goals(&'a Value),
}

/// Walk a NodeOccurrence tree top-down, invoking `visit(occ, class)`
/// at every `NodeKind::Expr` whose `classification` RefCell is set.
/// Children of every Expr variant are visited regardless of whether
/// the parent itself was classified — so deeply-nested classified
/// applies are still surfaced.
///
/// Used by `kb::req_insertion::run` to find classified call sites in
/// `kb.op_bodies` post-WI-251. Public so tests + tooling can iterate
/// classifications without re-implementing the walk.
/// Pre-order traversal of a NodeOccurrence tree: invoke `visit` on
/// every node whose `classification` RefCell is set. Iterative — uses
/// an explicit work-stack so deeply-nested let / match / lambda
/// chains stay flat on the host stack regardless of source nesting
/// depth.
pub fn visit_classifications(
    root: &Rc<NodeOccurrence>,
    visit: &mut impl FnMut(&Rc<NodeOccurrence>, &super::typing::CallClass),
) {
    let mut stack: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(32);
    stack.push(Rc::clone(root));
    while let Some(occ) = stack.pop() {
        let NodeKind::Expr {
            expr,
            classification,
            ..
        } = &occ.kind
        else {
            continue;
        };
        if let Some(c) = classification.borrow().as_deref() {
            visit(&occ, c);
        }
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
}

/// WI-1129 (proposal 056 §2.3) — the LABELS of [`for_each_child`]'s children, in
/// that same order and always of that same length: what 056 §2.3 calls an
/// occurrence's "component names". A macro handed the rule-head capture record
/// needs to ENUMERATE its components — the captured labels are the caller's column
/// names, so it cannot know them to ask `term_field` for one by name — and reuse
/// each component's occurrence, which is what makes the two lists a pair.
///
/// **Mirrors [`for_each_child`] PER VARIANT, and must keep doing so.** Each arm
/// below reads the variant's OWN field lengths, in the order that variant yields
/// its children — it does not infer a shape from the count. That distinction is the
/// whole correctness argument: the naming forms are NOT uniformly
/// `positional ++ named`. An `ApplyWithin` yields `args ++ named_args ++
/// requirements`, so a "the named ones are the last k children" rule would hand the
/// author's `x:` label to a requirement dictionary and label the real argument `_3`
/// — same length, wrong content, and the caller's parallelism `debug_assert` cannot
/// see it. (MEASURED: that is what an earlier count-derived version did, found by
/// `/code-review`.)
///
/// A variant with no named channel — and every future one, until it is added here —
/// takes the `_` arm and is labelled positionally end to end, which is honest for
/// `If` / `Let` / `Match` / a list literal and is at worst uninformative for a new
/// naming form. `child_count` is the caller's own [`for_each_child`] count and is
/// used only to fill that tail, so a drift in LENGTH still trips the caller's
/// assert.
///
/// A child with no label of its own is `_1`-based `positional_label` — §4.5's
/// positional-component convention, the same names a positional tuple component
/// answers to — so `_2` genuinely means "the second slot", not "unlabelled". The
/// slot is the CHILD's, not the written argument's, and the two differ where a form
/// leads with something that is not an argument: a `DotApply`'s receiver is `_1` and
/// its first written argument `_2`, as is an `HoApply`'s predicate.
pub fn child_labels(kb: &KnowledgeBase, expr: &Expr, child_count: usize) -> Vec<String> {
    const NONE: &[(Symbol, Rc<NodeOccurrence>)] = &[];
    // `(children yielded BEFORE the named ones, the named ones)`. Anything a variant
    // yields AFTER its named args — an `*Within`'s requirements channel — is picked
    // up by the positional tail below, at its own child index.
    let (lead, named): (usize, &[(Symbol, Rc<NodeOccurrence>)]) = match expr {
        Expr::Apply {
            pos_args,
            named_args,
            ..
        }
        | Expr::Constructor {
            pos_args,
            named_args,
            ..
        }
        | Expr::Instantiation {
            pos_args,
            named_args,
            ..
        }
        | Expr::ConstructorWithin {
            pos_args,
            named_args,
            ..
        }
        // Proposal 055: a type value HAS a named channel (`Cell[V = Int64]`), so it
        // needs its own arm rather than the `_` tail — the tail labels every child
        // positionally, which would hand a type PARAMETER's name away as `_2`.
        | Expr::TypeValue {
            pos_args,
            named_args,
            ..
        } => (pos_args.len(), named_args),
        Expr::ApplyWithin {
            args, named_args, ..
        } => (args.len(), named_args),
        // The receiver is yielded first and is not an argument, so it takes `_1`.
        Expr::DotApply {
            pos_args,
            named_args,
            ..
        } => (1 + pos_args.len(), named_args),
        Expr::TupleLit { positional, named } => (positional.len(), named),
        _ => (child_count, NONE),
    };
    let mut out: Vec<String> = (0..lead).map(crate::intern::positional_label).collect();
    // The SHORT name: a named argument's label is registered qualified
    // (`<op>.<param>`) at some producers and bare at others, and what the author
    // wrote — and what `term_field` matches on — is the last segment.
    out.extend(
        named
            .iter()
            .map(|(label, _)| super::typing::short_name_of(kb.local_name_of(*label)).to_string()),
    );
    for i in out.len()..child_count {
        out.push(crate::intern::positional_label(i));
    }
    out
}

/// Canonical non-destructive walker over the direct
/// `Rc<NodeOccurrence>` children of an `Expr`. Invokes `f` once per
/// child slot, in a fixed per-variant order (field order: positional
/// then named; for `Match`, scrutinee then each branch's body then
/// guard). That order is load-bearing: `simp_rewrite::reassemble`
/// consumes children positionally and relies on it matching this
/// enumeration. Pre/post-order *across the tree* is still the caller's
/// concern — drive your own work-stack for that.
///
/// WI-1129: [`child_labels`] answers "what is each of these children CALLED", over
/// the same order and the same length.
#[inline]
pub fn for_each_child(expr: &Expr, mut f: impl FnMut(&Rc<NodeOccurrence>)) {
    match expr {
        Expr::Apply {
            pos_args,
            named_args,
            ..
        }
        | Expr::Constructor {
            pos_args,
            named_args,
            ..
        }
        | Expr::Instantiation {
            pos_args,
            named_args,
            ..
        }
        // Proposal 055: the type arguments of `Cell[V = Int64]` in value position.
        // Yielded here — and labelled by [`child_labels`]'s matching arm — because
        // they ARE occurrences a walker must reach; what they are NOT is a value
        // expression, which is the enclosing node's business, not this walk's.
        | Expr::TypeValue {
            pos_args,
            named_args,
            ..
        } => {
            for c in pos_args.iter() {
                f(c);
            }
            for (_, c) in named_args.iter() {
                f(c);
            }
        }
        Expr::If {
            condition,
            then_branch,
            else_branch,
        } => {
            f(condition);
            f(then_branch);
            f(else_branch);
        }
        Expr::Let {
            pattern,
            value,
            body,
            ..
        } => {
            f(pattern);
            f(value);
            f(body);
        }
        Expr::Match {
            scrutinee,
            branches,
        } => {
            f(scrutinee);
            for b in branches.iter() {
                f(&b.pattern);
                f(&b.body);
                if let Some(g) = &b.guard {
                    f(g);
                }
            }
        }
        Expr::Lambda { param, body } => {
            f(param);
            f(body);
        }
        Expr::Proof { conclude, body, .. } => {
            // WI-538: child order conclude?, body — must match
            // `drain_expr_children` and `simp_rewrite::reassemble`.
            if let Some(c) = conclude {
                f(c);
            }
            f(body);
        }
        Expr::ListLit(es) | Expr::SetLit(es) => {
            for e in es.iter() {
                f(e);
            }
        }
        Expr::TupleLit { positional, named } => {
            for e in positional.iter() {
                f(e);
            }
            for (_, e) in named.iter() {
                f(e);
            }
        }
        Expr::HoApply { predicate, args } => {
            f(predicate);
            for a in args.iter() {
                f(a);
            }
        }
        Expr::DotApply {
            receiver,
            pos_args,
            named_args,
            ..
        } => {
            f(receiver);
            for c in pos_args.iter() {
                f(c);
            }
            for (_, c) in named_args.iter() {
                f(c);
            }
        }
        Expr::ApplyWithin {
            args,
            named_args,
            requirements,
            ..
        } => {
            for a in args.iter() {
                f(a);
            }
            for (_, a) in named_args.iter() {
                f(a);
            }
            for r in requirements.iter() {
                f(r);
            }
        }
        Expr::HoApplyWithin {
            predicate,
            args,
            requirements,
        } => {
            f(predicate);
            for a in args.iter() {
                f(a);
            }
            for r in requirements.iter() {
                f(r);
            }
        }
        Expr::ConstructorWithin {
            pos_args,
            named_args,
            requirements,
            ..
        } => {
            for c in pos_args.iter() {
                f(c);
            }
            for (_, c) in named_args.iter() {
                f(c);
            }
            for r in requirements.iter() {
                f(r);
            }
        }
        Expr::LambdaWithin {
            param,
            body,
            requirements,
        } => {
            f(param);
            f(body);
            for r in requirements.iter() {
                f(r);
            }
        }
        Expr::RequirementAtSort { chain, .. } => f(chain),
        Expr::Dictionary { subs, .. } => {
            for r in subs.iter() {
                f(r);
            }
        }
        Expr::Const(_)
        | Expr::Spliced(_)
        | Expr::Ref(_)
        | Expr::Ident(_)
        | Expr::Var(_)
        | Expr::Bottom
        | Expr::VarRef { .. } => {}
    }
}

/// WI-318: mirror of `for_each_child` for `Pattern`. Invokes `f` once
/// per direct `Rc<NodeOccurrence>` child slot of a pattern occurrence, in a
/// fixed order: the sub-patterns (positional then named), then the WI-819
/// `type_ann` LAST.
///
/// THE ORDER IS LOAD-BEARING TWICE OVER. `reassemble_pattern` consumes children
/// positionally and relies on it matching this enumeration — and, less
/// obviously, it must match the order the TERM twin stores its children in,
/// because the two carriers' var collectors have to agree. `pattern_to_term`
/// APPENDS `type_ann` (and `pattern_shape` declares it last), so an earlier cut
/// that enumerated it FIRST here made the carriers disagree for any annotated
/// `Constructor` / `Tuple`: the occurrence walk reported an annotation's vars
/// before the sub-pattern binders' while the term walk reported them after,
/// diverging the `var_order` that `assert_rule_debruijn_with_nodes` requires
/// both sides to share. `Pattern::Var` hid it — it has no sub-patterns, so both
/// orders coincide.
///
/// Takes the OCCURRENCE, not `(&Pattern, Option<&annotation>)`, so that omitting
/// the annotation is UNREPRESENTABLE. An earlier cut of WI-819 split the two
/// arguments and claimed the split forced each caller to pass the annotation
/// along; that reasoning was simply wrong — `for_each_pattern_child(pat, None,
/// f)` compiles, so the split PERMITTED the very silent skip it advertised
/// against (a `Global` inside an annotation left uncollected / unclosed), while
/// taxing all twelve call sites, none of which ever wants an annotation other
/// than the occurrence's own. Reading it here is what actually enforces the
/// invariant. Sub-pattern-only walks that legitimately exclude it call
/// [`for_each_subpattern`] by name.
#[inline]
/// Every NAME an expression tree refers to: a reference (`Ref`, `Ident`, `VarRef`), a
/// variable (`?x` reads `x`, kernel-language.md §4.8) and the callee an application
/// names, at any depth, patterns' annotations included. A name a binder inside the tree
/// declares is a symbol of its own (the loader's per-site binder), so a reference to it is
/// never mistaken for an outer one of its spelling.
pub fn for_each_named_reference(occ: &Rc<NodeOccurrence>, mut f: impl FnMut(Symbol)) {
    let mut work: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(occ)];
    while let Some(node) = work.pop() {
        if let Some(expr) = node.as_expr() {
            match expr {
                Expr::Ref(s) | Expr::Ident(s) | Expr::VarRef { name: s } => f(*s),
                Expr::Var(Var::Global(v)) => f(v.name()),
                Expr::Apply { functor, .. } | Expr::ApplyWithin { functor, .. } => f(*functor),
                _ => {}
            }
            for_each_child(expr, |c| work.push(Rc::clone(c)));
        } else if node.as_pattern().is_some() {
            for_each_pattern_child(&node, |c| work.push(Rc::clone(c)));
        }
    }
}

pub fn for_each_pattern_child(occ: &NodeOccurrence, mut f: impl FnMut(&Rc<NodeOccurrence>)) {
    let NodeKind::Pattern { pattern, type_ann } = &occ.kind else {
        return;
    };
    for_each_subpattern(pattern, &mut f);
    if let Some(t) = type_ann {
        f(t);
    }
}

/// Every name a pattern binds: each `Pattern::Var` in it and its sub-patterns, in source
/// order. Not its annotation, which is a type and binds nothing.
pub fn for_each_pattern_binder(pattern: &Rc<NodeOccurrence>, mut f: impl FnMut(Symbol)) {
    let mut work: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(pattern)];
    while let Some(p) = work.pop() {
        let Some(pat) = p.as_pattern() else { continue };
        if let Pattern::Var { name, .. } = pat {
            f(*name);
        }
        let mut subs: Vec<Rc<NodeOccurrence>> = Vec::new();
        for_each_subpattern(pat, |c| subs.push(Rc::clone(c)));
        work.extend(subs.into_iter().rev());
    }
}

/// The SUB-PATTERN children of a pattern, excluding the WI-819 annotation —
/// the per-variant half of [`for_each_pattern_child`]. Separate because two
/// callers rebuild a pattern from its sub-patterns and supply the annotation
/// themselves (`with_pattern_annotation` replaces it;
/// `reassemble_pattern_subpatterns` carries it across), and asking them to
/// enumerate an annotation only to discard it is what produced the
/// prepend-then-strip round trip this replaced.
#[inline]
pub fn for_each_subpattern(pat: &Pattern, mut f: impl FnMut(&Rc<NodeOccurrence>)) {
    match pat {
        Pattern::Var { .. } | Pattern::Wildcard | Pattern::Literal { .. } => {}
        Pattern::Constructor {
            pos_args,
            named_args,
            ..
        } => {
            for c in pos_args.iter() {
                f(c);
            }
            for (_, c) in named_args.iter() {
                f(c);
            }
        }
        // WI-803: `labels` holds Symbols, not occurrences — no children there.
        Pattern::Tuple { positional, .. } => {
            for c in positional.iter() {
                f(c);
            }
        }
    }
}

// WI-342: non-destructive `for_each_*` walkers over Type/EffectExpr children
// (the twins of `for_each_child` / `for_each_pattern_child`) are intentionally
// NOT added in this slice — the only consumers would be the rule-body var
// collectors / rewriters, which are deferred to P3 (see the symmetry note in
// `occurrence_has_unbound_var`). The destructive `Drop` analogs (`drain_type_
// node` / `drain_effect_expr_node`) ARE present because `Drop` totality is
// mandatory the moment the variants exist.

/// WI-318: mirror of `simp_rewrite::reassemble` for a `Pattern`-kind
/// occurrence. Replaces each child slot by consuming `new_children` in
/// `for_each_pattern_child` order; returns `occ` unchanged (same `Rc`)
/// when no child moved. Used by `open_debruijn_node` /
/// `node_to_debruijn` after walking a Pattern's children — patterns
/// have no DeBruijn vars at their own structure (names are Symbols,
/// literals are values), so the parent walker only needs to rebuild
/// when a child Expr-kind type_ann was rewritten.
pub fn reassemble_pattern(
    occ: &Rc<NodeOccurrence>,
    new_children: &[Rc<NodeOccurrence>],
) -> Rc<NodeOccurrence> {
    reassemble_pattern_at(occ, new_children, occ.owner)
}

/// WI-20260903-FC2X4 — [`reassemble_pattern`] STATING THE OWNER, for a caller that is
/// moving the node into another declaration's tree.
///
/// The pattern twin of [`NodeOccurrence::reparented_from`]'s `owner` argument, and it
/// exists for that method's reason: `owner` says which declaration a node SITS IN, and a
/// walk that relocates a subtree has to state it rather than inherit it. `@[simp]`'s
/// splice ([`crate::kb::simp_rewrite`]) is the caller — it re-parents every `Expr` node of
/// a fired RHS onto the redex, and a `NodeKind::Pattern` beside them (a lambda's binder, a
/// `match` arm's pattern) went through the plain `reassemble_pattern` and kept the RULE's
/// owner, so parent and child disagreed about the declaration they are in.
///
/// A CHANGED OWNER IS A CHANGE, so the same-`Rc` fast path below does not fire on it —
/// otherwise a binder with no sub-patterns and no annotation (`Pattern::Var`, which has
/// zero children) would be handed back verbatim, sharing the stored rule's node and its
/// owner across every fire.
pub fn reassemble_pattern_at(
    occ: &Rc<NodeOccurrence>,
    new_children: &[Rc<NodeOccurrence>],
    owner: Option<Symbol>,
) -> Rc<NodeOccurrence> {
    let (pat, ann) = match &occ.kind {
        NodeKind::Pattern { pattern, type_ann } => (pattern, type_ann),
        _ => return Rc::clone(occ),
    };
    // Detect any move first; if every new child is ptr-eq to the
    // original, reuse `occ`. Otherwise rebuild.
    let mut changed = owner != occ.owner;
    {
        let mut i = 0;
        for_each_pattern_child(occ, |c| {
            if !Rc::ptr_eq(c, &new_children[i]) {
                changed = true;
            }
            i += 1;
        });
    }
    if !changed {
        return Rc::clone(occ);
    }
    let mut idx = 0;
    let mut take = || {
        let c = Rc::clone(&new_children[idx]);
        idx += 1;
        c
    };
    let new_pat = match pat {
        Pattern::Var { name } => Pattern::Var { name: *name },
        Pattern::Wildcard => Pattern::Wildcard,
        Pattern::Literal { value } => Pattern::Literal {
            value: value.clone(),
        },
        Pattern::Constructor {
            name,
            pos_args,
            named_args,
        } => {
            let pos: Vec<Rc<NodeOccurrence>> = pos_args.iter().map(|_| take()).collect();
            let named: Vec<(Symbol, Rc<NodeOccurrence>)> =
                named_args.iter().map(|(s, _)| (*s, take())).collect();
            Pattern::Constructor {
                name: *name,
                pos_args: pos,
                named_args: named,
            }
        }
        Pattern::Tuple { positional, labels } => {
            let pos: Vec<Rc<NodeOccurrence>> = positional.iter().map(|_| take()).collect();
            // WI-803: `labels` is carried across, not recomputed. A rebuilt binder
            // list that dropped it would silently fall back to reading the value's
            // own component order — which is the WI-788 wrong answer, and the one
            // thing this reassembly must not do. It survives every walker that goes
            // through here: De Bruijn open/close and `substitute_occurrence`.
            Pattern::Tuple {
                positional: pos,
                labels: labels.clone(),
            }
        }
    };
    // WI-819: the annotation is the LAST child for every variant — taken after
    // the per-variant arms, exactly as `for_each_pattern_child` enumerates it.
    let new_ann = ann.as_ref().map(|_| take());
    NodeOccurrence::new_pattern_annotated(new_pat, new_ann, occ.span, owner)
}

// ── De Bruijn opening (rule-body atoms) ─────────────────────────

/// WI-246: open a De Bruijn-encoded rule-body-atom occurrence into a
/// fresh-Global one — the occurrence analog of `term_from_debruijn`
/// (`mod.rs`), and faithful to it (that opener is itself recursive via
/// `map_fn_children`). Replaces each `Expr::Var(Var::DeBruijn(i))` leaf
/// with `Expr::Var(Var::Global(fresh[i]))`; unchanged subtrees keep their
/// `Rc` (only the ancestor chain to a remapped var is rebuilt).
///
/// Rule body atoms are usually predicate applications — `Apply`/`Constructor`/
/// `Instantiation`/`HoApply` over leaves — but reflection / typing rules match
/// expression structure as data, so a body atom can also carry control-flow /
/// post-elaboration forms (`Match`/`If`/`Let`/`Lambda`/… materialized as
/// reflect-`Expr` data — WI-296). Those are opened generically via
/// `for_each_child` + `simp_rewrite::reassemble`. Recursion depth is bounded by
/// the atom's structure.
pub fn open_debruijn_node(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    fresh: &[VarId],
) -> Rc<NodeOccurrence> {
    // WI-318: a Pattern-kind occurrence walks its children uniformly
    // (Pattern's own structure has no DeBruijn vars — names are
    // Symbols, literals are values). DeBruijn vars live only in
    // Expr-kind child slots like the Var's `type_ann`; recurse into
    // those via `for_each_pattern_child` + `reassemble_pattern`.
    if occ.as_pattern().is_some() {
        let mut opened: Vec<Rc<NodeOccurrence>> = Vec::new();
        for_each_pattern_child(occ, |c| opened.push(open_debruijn_node(kb, c, fresh)));
        return reassemble_pattern(occ, &opened);
    }
    // WI-378 step 2 / WI-342-P3: open DeBruijn vars inside a Type/EffectExpr
    // occurrence's spine — the inverse of `node_to_debruijn`'s Type arm.
    if matches!(occ.kind, NodeKind::Type(_) | NodeKind::EffectExpr(_)) {
        return rewrite_type_occurrence(&OpenTypeRewrite { fresh }, kb, occ)
            .unwrap_or_else(|| Rc::clone(occ));
    }
    let Some(expr) = occ.as_expr() else {
        return Rc::clone(occ);
    };
    let rebuilt: Option<Expr> = match expr {
        Expr::Var(Var::DeBruijn(idx)) => fresh
            .get(*idx as usize)
            .map(|&vid| Expr::Var(Var::Global(vid))),
        // WI-20260911-5G28A — a `Spliced` TERM is a leaf to `for_each_child` (it carries
        // a `Value`, not child occurrences), so the generic recursion below cannot reach
        // a De Bruijn var inside it. Without this arm such a term would carry the SAME
        // variable into every firing of the rule, and one caller's binding would refute
        // the next caller's.
        //
        // EVERY CARRIER, through the value rewrite the type channels share
        // ([`map_value_type`]): a term, an occurrence, an entity spine. A term opens OFF
        // THE STORE ([`OpenSplicedValue`] says why); a splice with no De Bruijn index in it
        // is returned unchanged. The off-store opening is driven by
        // `wi_shed7_fillable_test::a_typed_head_interns_nothing_per_firing`; the carriers
        // other than a term are not — restricted to `Value::Term`, no row of `anthill-core`
        // fails (MEASURED) — and are walked so that open, close and σ read a splice alike.
        Expr::Spliced(v) => {
            let (opened, changed) = map_value_type(&OpenSplicedValue(OpenTypeRewrite { fresh }), kb, v);
            // EVERY INDEX MUST HAVE BEEN IN RANGE. The opening keeps an index the frame
            // does not cover as a `Var::DeBruijn`, silently — and `type_head` classifies
            // that as `TypeHead::Error`, so an unopened index would ride into the goal and
            // be read as a malformed type rather than as the variable it is. The frame
            // this opens against is the rule's own (`with_fresh_vars` mints `arity` of
            // them), so a leftover means the stored bound was closed against a DIFFERENT
            // frame than the one being opened — the exact drift
            // `load::expand_rule_head_bound_type_params`' own error guards from the other
            // side. Raised by `/code-review`.
            debug_assert!(
                !kb.mentions_debruijn(&opened),
                "a spliced value kept a De Bruijn index its frame does not cover: it was \
                 closed against a different frame than this opening",
            );
            changed.then(|| Expr::Spliced(opened))
        }
        // WI-298: Apply.type_args is a TermId field that can carry DeBruijn
        // vars from the rule's shared space — open it via `term_from_debruijn`
        // alongside the occurrence children, mirroring `close_type_args` on
        // the closing side (`node_to_debruijn`).
        Expr::Apply {
            functor,
            pos_args,
            named_args,
            type_args,
            recv_type,
        } => {
            let (pos, c1) = open_vec(kb, pos_args, fresh);
            let (named, c2) = open_named(kb, named_args, fresh);
            let (ta, c3) = open_type_args(kb, type_args, fresh);
            // WI-20260829-W6JH0: the receiver type is a type `Value` on exactly the
            // footing of ONE `type_args` entry, so it takes the same per-value walk.
            // Skipping it would leave a DeBruijn var inside `Map[K = T]` closed while
            // every other type position on the call was opened.
            let (rt, c4) = match recv_type {
                Some(v) => {
                    let (nv, ch) = open_value_type(kb, v, fresh);
                    (Some(nv), ch)
                }
                None => (None, false),
            };
            (c1 || c2 || c3 || c4).then(|| Expr::Apply {
                recv_type: rt,
                functor: *functor,
                pos_args: pos,
                named_args: named,
                type_args: ta,
            })
        }
        Expr::Constructor {
            name,
            pos_args,
            named_args,
            from_projection,
            recv_type,
            type_args,
        } => {
            let (pos, c1) = open_vec(kb, pos_args, fresh);
            let (named, c2) = open_named(kb, named_args, fresh);
            let (rt, c3) = walk_recv_type(recv_type, |v| open_value_type(kb, v, fresh));
            let (ta, c4) = open_type_args(kb, type_args, fresh);
            (c1 || c2 || c3 || c4).then(|| Expr::Constructor {
                name: *name,
                pos_args: pos,
                named_args: named,
                from_projection: *from_projection,
                recv_type: rt,
                type_args: ta,
            })
        }
        Expr::Instantiation {
            name,
            pos_args,
            named_args,
        } => {
            let (pos, c1) = open_vec(kb, pos_args, fresh);
            let (named, c2) = open_named(kb, named_args, fresh);
            (c1 || c2).then(|| Expr::Instantiation {
                name: *name,
                pos_args: pos,
                named_args: named,
            })
        }
        // A dot's bracket is the type channel of the call it resolves to, opened as
        // `Apply`'s is.
        Expr::DotApply {
            receiver,
            name,
            pos_args,
            named_args,
            type_args,
        } => {
            let r = open_debruijn_node(kb, receiver, fresh);
            let (pos, c2) = open_vec(kb, pos_args, fresh);
            let (named, c3) = open_named(kb, named_args, fresh);
            let (ta, c4) = open_type_args(kb, type_args, fresh);
            let c1 = !Rc::ptr_eq(&r, receiver);
            (c1 || c2 || c3 || c4).then(|| Expr::DotApply {
                receiver: r,
                name: *name,
                pos_args: pos,
                named_args: named,
                type_args: ta,
            })
        }
        Expr::HoApply { predicate, args } => {
            let p = open_debruijn_node(kb, predicate, fresh);
            let (a, c2) = open_vec(kb, args, fresh);
            let c1 = !Rc::ptr_eq(&p, predicate);
            (c1 || c2).then(|| Expr::HoApply {
                predicate: p,
                args: a,
            })
        }
        // WI-819: NO explicit `Expr::Let` arm. It existed only for
        // `type_annotation`, a `Value` field the generic `for_each_child` walk
        // does not enumerate. The annotation now rides the PATTERN occurrence
        // as an ordinary Expr-kind child, so the pattern arm at the top of this
        // function opens it, and `let`'s three occurrence children need nothing
        // beyond the `_` arm below.
        // WI-298: ApplyWithin.type_args mirrors Apply.type_args; the generic
        // `_` arm below would leave them un-remapped because `for_each_child`
        // doesn't enumerate TermId fields. Explicit arm closes that gap and
        // mirrors `node_to_debruijn`'s ApplyWithin handling.
        Expr::ApplyWithin {
            functor,
            args,
            named_args,
            requirements,
            type_args,
        } => {
            let (a, c1) = open_vec(kb, args, fresh);
            let (named, c2) = open_named(kb, named_args, fresh);
            let (reqs, c3) = open_vec(kb, requirements, fresh);
            let (ta, c4) = open_type_args(kb, type_args, fresh);
            (c1 || c2 || c3 || c4).then(|| Expr::ApplyWithin {
                functor: *functor,
                args: a,
                named_args: named,
                requirements: reqs,
                type_args: ta,
            })
        }
        // WI-296: a *child-bearing* form CAN occur at a rule-body atom
        // position — reflection / typing rules match expression structure as
        // data (e.g. `occurrence_term(?e, lambda(param: …, body: ?b))`,
        // `…match_expr(scrutinee: ?s, …)`). The materializer (`visit_fn`)
        // builds these as `Expr::Match`/`If`/`Let`/`Lambda`/… so we must open
        // their children rather than assert they can't appear. Open each
        // child (in `for_each_child` source order) and `reassemble`; genuine
        // leaves enumerate no children, so `reassemble` returns `occ`
        // unchanged.
        _ => {
            let mut opened: Vec<Rc<NodeOccurrence>> = Vec::new();
            for_each_child(expr, |c| opened.push(open_debruijn_node(kb, c, fresh)));
            return super::simp_rewrite::reassemble(occ, &opened);
        }
    };
    match rebuilt {
        // WI-502 Step 3: carry the stamped `inferred_type` through the rebuild.
        Some(e) => occ.rebuilt_expr(e),
        None => Rc::clone(occ),
    }
}

/// WI-246: the inverse of [`open_debruijn_node`] — close a fresh-Global
/// rule-body-atom occurrence into its De Bruijn form, the occurrence analog of
/// `KnowledgeBase::term_to_debruijn`. Replaces each `Expr::Var(Var::Global(vid))`
/// leaf whose `vid` is in `var_order` with `Expr::Var(Var::DeBruijn(idx))`,
/// using the SAME index convention as `term_to_debruijn`
/// (`idx = var_order.len() - 1 - position`), so a body built natively in the
/// loader (Global vars) lands in the De Bruijn form `with_fresh_vars` opens.
/// Globals not in `var_order` (e.g. an entity-expansion fresh var that the
/// rule's var collection also saw — it WILL be in `var_order`) are kept; a
/// genuinely-free Global stays Global. Unchanged subtrees keep their `Rc`.
///
/// This is the precise inverse of [`open_debruijn_node`] (the close/open
/// round-trip the resolver relies on). It rewrites `Var` leaves inside
/// `Rc<NodeOccurrence>` children AND inside the remaining `TermId`-typed
/// occurrence fields — `Apply`/`ApplyWithin.type_args` (post-WI-319 the pattern
/// slots — Lambda/LambdaWithin.param, Let.pattern, MatchBranch.pattern — are
/// themselves Pattern-kind `Rc<NodeOccurrence>` children, no longer TermId; and
/// WI-819 retired `Let.type_annotation`, whose replacement is an ordinary
/// Expr-kind child of the pattern occurrence) — by running those through
/// `KnowledgeBase::term_to_debruijn` (hence `&mut self`). So a body atom is
/// fully De Bruijn-closed regardless of where its vars live, matching what the
/// prior `materialize(term_to_debruijn(t))` path produced (a var nested in such
/// a field is now in the rule's De Bruijn key space, e.g. for the typer).
/// WI-298 makes [`open_debruijn_node`] OPEN the same `TermId` fields back
/// symmetrically — the close/open round-trip is now uniform across child
/// occurrences and TermId fields.
pub fn node_to_debruijn(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    var_order: &[VarId],
) -> Rc<NodeOccurrence> {
    // WI-318: pattern occurrences walk uniformly — see the mirror
    // comment on `open_debruijn_node` for the rationale.
    if occ.as_pattern().is_some() {
        let mut closed: Vec<Rc<NodeOccurrence>> = Vec::new();
        for_each_pattern_child(occ, |c| closed.push(node_to_debruijn(kb, c, var_order)));
        return reassemble_pattern(occ, &closed);
    }
    // WI-378 step 2 / WI-342-P3: close vars inside a Type/EffectExpr occurrence's
    // spine (ground `TermId` children via `term_to_debruijn`, child occurrences by
    // recursion). The shared structural walk keeps close/open/σ in lockstep.
    if matches!(occ.kind, NodeKind::Type(_) | NodeKind::EffectExpr(_)) {
        return rewrite_type_occurrence(&CloseTypeRewrite { var_order }, kb, occ)
            .unwrap_or_else(|| Rc::clone(occ));
    }
    let Some(expr) = occ.as_expr() else {
        return Rc::clone(occ);
    };
    let rebuilt: Option<Expr> = match expr {
        Expr::Var(Var::Global(vid)) => var_order
            .iter()
            .position(|v| v == vid)
            .map(|pos| Expr::Var(Var::DeBruijn((var_order.len() - 1 - pos) as u32))),
        // A term carried on the node is a leaf to `for_each_child`, so the generic
        // recursion below cannot reach a variable inside it: a structural type written
        // as a bracket's entry under a rule's compound expression — `(?a) -> Int64` in
        // `let t = Box[V = (?a) -> Int64]` — rides as its lowered type. Closed here as
        // [`open_debruijn_node`]'s arm for the same node opens it; left a global, the
        // variable was the one the loader minted in every firing of the rule.
        //
        // On every carrier, as the opener walks it; no row reaches a splice other than a
        // term here (restricted to `Value::Term`, no row of `anthill-core` fails — MEASURED).
        Expr::Spliced(v) => {
            let (closed, changed) = close_value_type(kb, v, var_order);
            changed.then(|| Expr::Spliced(closed))
        }
        Expr::Apply {
            functor,
            pos_args,
            named_args,
            type_args,
            recv_type,
        } => {
            let (pos, c1) = close_vec(kb, pos_args, var_order);
            let (named, c2) = close_named(kb, named_args, var_order);
            let (ta, c3) = close_type_args(kb, type_args, var_order);
            // WI-20260829-W6JH0 — the σ/DeBruijn twin of `open_value_type` above.
            let (rt, c4) = match recv_type {
                Some(v) => {
                    let (nv, ch) = close_value_type(kb, v, var_order);
                    (Some(nv), ch)
                }
                None => (None, false),
            };
            (c1 || c2 || c3 || c4).then(|| Expr::Apply {
                recv_type: rt,
                functor: *functor,
                pos_args: pos,
                named_args: named,
                type_args: ta,
            })
        }
        Expr::Constructor {
            name,
            pos_args,
            named_args,
            from_projection,
            recv_type,
            type_args,
        } => {
            let (pos, c1) = close_vec(kb, pos_args, var_order);
            let (named, c2) = close_named(kb, named_args, var_order);
            let (rt, c3) = walk_recv_type(recv_type, |v| close_value_type(kb, v, var_order));
            let (ta, c4) = close_type_args(kb, type_args, var_order);
            (c1 || c2 || c3 || c4).then(|| Expr::Constructor {
                name: *name,
                pos_args: pos,
                named_args: named,
                from_projection: *from_projection,
                recv_type: rt,
                type_args: ta,
            })
        }
        Expr::Instantiation {
            name,
            pos_args,
            named_args,
        } => {
            let (pos, c1) = close_vec(kb, pos_args, var_order);
            let (named, c2) = close_named(kb, named_args, var_order);
            (c1 || c2).then(|| Expr::Instantiation {
                name: *name,
                pos_args: pos,
                named_args: named,
            })
        }
        Expr::HoApply { predicate, args } => {
            let p = node_to_debruijn(kb, predicate, var_order);
            let (a, c2) = close_vec(kb, args, var_order);
            let c1 = !Rc::ptr_eq(&p, predicate);
            (c1 || c2).then(|| Expr::HoApply {
                predicate: p,
                args: a,
            })
        }
        // Reflect-data forms with `TermId`-typed pattern/param fields: close
        // both their occurrence children and those `TermId` fields (the latter
        // via `term_to_debruijn`), so a var living in a pattern/param is closed
        // to the same De Bruijn space as the rest of the rule.
        // WI-318: pattern is now a Pattern-kind Rc<NodeOccurrence>,
        // walked structurally by the pattern arm at the top of this function.
        // WI-819: `Expr::Let` has no explicit arm any more — its only reason
        // was the `type_annotation` field, which now rides the pattern
        // occurrence and closes with it. See the mirror note in
        // `open_debruijn_node`.
        // WI-318: Lambda / LambdaWithin no longer have a TermId-typed
        // param — the param is now a Pattern-kind Rc<NodeOccurrence>
        // that walks via the generic `for_each_child` + `reassemble`
        // path below. The explicit arms here are gone; fall-through
        // handles them uniformly.
        // WI-318: MatchBranch.pattern is now a Pattern-kind occurrence —
        // close it via the recursive node walker like any other child.
        // (Was: `kb.term_to_debruijn(br.pattern, var_order)`.)
        Expr::Match {
            scrutinee,
            branches,
        } => {
            let s = node_to_debruijn(kb, scrutinee, var_order);
            let mut changed = !Rc::ptr_eq(&s, scrutinee);
            let mut new_branches: Vec<MatchBranch> = Vec::with_capacity(branches.len());
            for br in branches {
                let new_pattern = node_to_debruijn(kb, &br.pattern, var_order);
                if !Rc::ptr_eq(&new_pattern, &br.pattern) {
                    changed = true;
                }
                let guard = match &br.guard {
                    Some(g) => {
                        let ng = node_to_debruijn(kb, g, var_order);
                        if !Rc::ptr_eq(&ng, g) {
                            changed = true;
                        }
                        Some(ng)
                    }
                    None => None,
                };
                let body = node_to_debruijn(kb, &br.body, var_order);
                if !Rc::ptr_eq(&body, &br.body) {
                    changed = true;
                }
                new_branches.push(MatchBranch {
                    pattern: new_pattern,
                    guard,
                    body,
                    span: br.span,
                });
            }
            changed.then(|| Expr::Match {
                scrutinee: s,
                branches: new_branches,
            })
        }
        Expr::ApplyWithin {
            functor,
            args,
            named_args,
            requirements,
            type_args,
        } => {
            let (a, c1) = close_vec(kb, args, var_order);
            let (named, c2) = close_named(kb, named_args, var_order);
            let (reqs, c3) = close_vec(kb, requirements, var_order);
            let (ta, c4) = close_type_args(kb, type_args, var_order);
            (c1 || c2 || c3 || c4).then(|| Expr::ApplyWithin {
                functor: *functor,
                args: a,
                named_args: named,
                requirements: reqs,
                type_args: ta,
            })
        }
        Expr::DotApply {
            receiver,
            name,
            pos_args,
            named_args,
            type_args,
        } => {
            let r = node_to_debruijn(kb, receiver, var_order);
            let (pos, c2) = close_vec(kb, pos_args, var_order);
            let (named, c3) = close_named(kb, named_args, var_order);
            let (ta, c4) = close_type_args(kb, type_args, var_order);
            let c1 = !Rc::ptr_eq(&r, receiver);
            (c1 || c2 || c3 || c4).then(|| Expr::DotApply {
                receiver: r,
                name: *name,
                pos_args: pos,
                named_args: named,
                type_args: ta,
            })
        }
        // Remaining child-bearing forms carry NO `TermId`-typed var fields
        // (If / collection literals / *Within without param /
        // RequirementAtSort / Dictionary): close their occurrence
        // children generically and reassemble, mirroring `open_debruijn_node`.
        _ => {
            let mut closed: Vec<Rc<NodeOccurrence>> = Vec::new();
            for_each_child(expr, |c| closed.push(node_to_debruijn(kb, c, var_order)));
            return super::simp_rewrite::reassemble(occ, &closed);
        }
    };
    match rebuilt {
        // WI-502 Step 3: carry the stamped `inferred_type` through the rebuild.
        Some(e) => occ.rebuilt_expr(e),
        None => Rc::clone(occ),
    }
}

fn close_vec(
    kb: &mut KnowledgeBase,
    items: &[Rc<NodeOccurrence>],
    var_order: &[VarId],
) -> (Vec<Rc<NodeOccurrence>>, bool) {
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len());
    for c in items {
        let r = node_to_debruijn(kb, c, var_order);
        changed |= !Rc::ptr_eq(&r, c);
        out.push(r);
    }
    (out, changed)
}

fn close_named(
    kb: &mut KnowledgeBase,
    items: &[(Symbol, Rc<NodeOccurrence>)],
    var_order: &[VarId],
) -> (Vec<(Symbol, Rc<NodeOccurrence>)>, bool) {
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len());
    for (s, c) in items {
        let r = node_to_debruijn(kb, c, var_order);
        changed |= !Rc::ptr_eq(&r, c);
        out.push((*s, r));
    }
    (out, changed)
}

/// Close vars inside a call site's `type_args` (`(name?, type-Value)` pairs)
/// via the carrier-agnostic `close_value_type` (WI-342 S4b): a ground
/// `Value::Term` closes through `term_to_debruijn`; a `Value::Node` type
/// passes through unchanged (it carries no vars).
fn close_type_args(
    kb: &mut KnowledgeBase,
    items: &[(Option<Symbol>, Value)],
    var_order: &[VarId],
) -> (Vec<(Option<Symbol>, Value)>, bool) {
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len());
    for (name, v) in items {
        let (nv, ch) = close_value_type(kb, v, var_order);
        changed |= ch;
        out.push((*name, nv));
    }
    (out, changed)
}

/// WI-342/WI-378: DeBruijn-close the vars of a carrier-agnostic type `Value` —
/// a thin delegate to the shared [`map_value_type`] (a `Value::Node` now descends
/// the Type/EffectExpr spine; a `NamedTuple.fields` `Entity`/`Tuple` cons-list
/// recurses into its element field types). Twin of `open_value_type`.
pub(crate) fn close_value_type(
    kb: &mut KnowledgeBase,
    v: &Value,
    var_order: &[VarId],
) -> (Value, bool) {
    map_value_type(&CloseTypeRewrite { var_order }, kb, v)
}

fn open_vec(
    kb: &mut KnowledgeBase,
    items: &[Rc<NodeOccurrence>],
    fresh: &[VarId],
) -> (Vec<Rc<NodeOccurrence>>, bool) {
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len());
    for c in items {
        let r = open_debruijn_node(kb, c, fresh);
        changed |= !Rc::ptr_eq(&r, c);
        out.push(r);
    }
    (out, changed)
}

fn open_named(
    kb: &mut KnowledgeBase,
    items: &[(Symbol, Rc<NodeOccurrence>)],
    fresh: &[VarId],
) -> (Vec<(Symbol, Rc<NodeOccurrence>)>, bool) {
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len());
    for (s, c) in items {
        let r = open_debruijn_node(kb, c, fresh);
        changed |= !Rc::ptr_eq(&r, c);
        out.push((*s, r));
    }
    (out, changed)
}

/// WI-298/WI-342 S4b: open DeBruijn vars inside a call site's `type_args`
/// (`(name?, type-Value)` pairs) via the carrier-agnostic `open_value_type` —
/// the opener twin of `close_type_args`. A ground `Value::Term` opens through
/// `term_from_debruijn`; a `Value::Node` type passes through unchanged.
fn open_type_args(
    kb: &mut KnowledgeBase,
    items: &[(Option<Symbol>, Value)],
    fresh: &[VarId],
) -> (Vec<(Option<Symbol>, Value)>, bool) {
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len());
    for (name, v) in items {
        let (nv, ch) = open_value_type(kb, v, fresh);
        changed |= ch;
        out.push((*name, nv));
    }
    (out, changed)
}

/// A receiver type through one of the type-channel walks — the opener, the closer, the σ
/// substitution — with whether it changed.
fn walk_recv_type(
    recv_type: &Option<Value>,
    walk: impl FnOnce(&Value) -> (Value, bool),
) -> (Option<Value>, bool) {
    match recv_type {
        Some(v) => {
            let (walked, changed) = walk(v);
            (Some(walked), changed)
        }
        None => (None, false),
    }
}

/// WI-342/WI-378: DeBruijn-open the vars of a carrier-agnostic type `Value` — the
/// inverse of `close_value_type`, delegating to the shared [`map_value_type`]
/// (a ground `Value::Term` via `term_from_debruijn`; a `Value::Node` descends the
/// type spine; a `NamedTuple.fields` cons-list recurses). Used by
/// `Apply`/`ApplyWithin.type_args` (`open_type_args`) — the sole remaining type
/// FIELD, since WI-819 moved a `let`'s annotation onto the pattern occurrence,
/// where it opens as an ordinary child.
pub(crate) fn open_value_type(
    kb: &mut KnowledgeBase,
    v: &Value,
    fresh: &[VarId],
) -> (Value, bool) {
    map_value_type(&OpenTypeRewrite { fresh }, kb, v)
}

// ── Type / EffectExpr var rewrite (WI-378 step 2 / WI-342-P3) ────
//
// A `Type` / `EffectExpression` occurrence is a `Value`-carried type whose
// `denoted` spine forbids hash-consing. Until this slice the three rule-var
// rewriters (`node_to_debruijn` close, `open_debruijn_node` open,
// `substitute_occurrence` σ) treated such an occurrence as opaque — they
// early-returned on a non-`Expr` node, so a logical var living in a `TypeChild`
// (a parameter binding `Vector[Int, ?n]`, an effect label `Modify[?c]`) was
// neither closed, opened, nor substituted. The var-collector likewise skipped
// it. No producer mints such a var today (denoteds are `Ref`/`Const`, type-vars
// stay ground `TypeChild::Interned` — see the carrier rule), so this is
// forward-correct substrate; wiring it lets the same machinery handle a type
// occurrence the moment a dependent-type producer (WI-373 gap 1) emits one.
//
// All three rewriters share ONE structural walk (`map_type_node` /
// `map_effect_node`) parameterized by [`TypeChildRewrite`] — each supplies how
// to rewrite a ground `TermId`, a child occurrence, and the `Value`-carried
// `NamedTuple.fields` — so the close/open/σ trio cannot drift out of lockstep
// over the type spine (the WI-378 anti-lockstep goal).

/// The per-carrier leaf operation a Type/EffectExpr structural rewrite needs:
/// how to rewrite a ground `TermId` and how to rewrite a child occurrence.
/// `Value`-carried children (`NamedTuple.fields`) are handled uniformly by
/// [`map_value_type`] in terms of these two leaves — so close/open/σ share ONE
/// definition of "rewrite a type Value" and cannot drift (the WI-378 goal).
trait TypeChildRewrite {
    /// Rewrite a ground type child (a hash-consed `TermId`); `bool` = changed.
    ///
    /// THE ANSWER IS A TYPE TERM ON EVERY REWRITER, and for σ that is a CONCLUSION rather
    /// than a restriction — see [`SubstTypeRewrite::term`], which reads σ carrier-neutrally
    /// and lowers what it finds back into this carrier because a type position is READ on
    /// it (WI-20260903-H054K).
    fn term(&self, kb: &mut KnowledgeBase, t: TermId) -> (TermId, bool);
    /// Rewrite a `Rc<NodeOccurrence>` child — a nested Type/EffectExpr node or a
    /// `Denoted` value occurrence — by recursing the owning rewriter.
    fn node(&self, kb: &mut KnowledgeBase, n: &Rc<NodeOccurrence>) -> Rc<NodeOccurrence>;
    /// WI-20260904-02ERR: rewrite a per-site type VARIABLE leaf ([`TypeNode::Var`]).
    ///
    /// Returns a `TypeChild` rather than a `TypeNode` because answering can change the
    /// CARRIER: a bound `?T` becomes the interned type it denotes. THE DEFAULT KEEPS THE
    /// LEAF, which is right for every rewriter that carries no bindings — only σ overrides
    /// it. That default is also why adding this hook could not silently change behaviour
    /// for the other implementors.
    fn var(&self, _kb: &mut KnowledgeBase, _v: Var, occ: &Rc<NodeOccurrence>) -> (TypeChild, bool) {
        (TypeChild::Node(Rc::clone(occ)), false)
    }
    /// WI-20260925-SHED7 — rewrite a hash-consed term a VALUE carries ([`map_value_type`]'s
    /// `Value::Term` arm). The answer is a value, so it may take another carrier.
    ///
    /// THE DEFAULT IS [`Self::term`]'S INTERNED ANSWER, and every rewriter whose value can
    /// reach a `TypeChild` slot keeps it: that slot takes a `Term` or a `Node` and nothing
    /// else (WI-20260904-RB0Z5). Only [`OpenSplicedValue`] overrides it.
    fn value_term(&self, kb: &mut KnowledgeBase, t: TermId) -> (Value, bool) {
        let (nt, ch) = self.term(kb, t);
        (Value::term(nt), ch)
    }
    /// A type variable on the value carrier ([`map_value_type`]'s `Value::Var` arm, a
    /// `NamedTuple` field's): [`Self::var`]'s answer, handed back as a value. The default
    /// builds the occurrence `var` reads; a rewriter that can tell a variable it leaves alone
    /// without one says so first ([`Self::leaves_var`]).
    fn value_var(&self, kb: &mut KnowledgeBase, v: Var) -> (Value, bool) {
        if self.leaves_var(kb, v) {
            return (Value::Var(v), false);
        }
        let occ = kb.make_type_var_occ(v, empty_span(), None);
        match self.var(kb, v, &occ) {
            (child, true) => (type_child_as_value(&child), true),
            (_, false) => (Value::Var(v), false),
        }
    }
    /// Does [`Self::var`] keep `v` as it is? Asked before an occurrence is built for it; the
    /// default asks `var`, so a rewriter that overrides `var` alone is still asked.
    fn leaves_var(&self, _kb: &KnowledgeBase, _v: Var) -> bool {
        false
    }
}

fn map_type_child<R: TypeChildRewrite>(
    r: &R,
    kb: &mut KnowledgeBase,
    child: &TypeChild,
) -> (TypeChild, bool) {
    match child {
        TypeChild::Interned(t) => {
            let (nt, ch) = r.term(kb, *t);
            (TypeChild::Interned(nt), ch)
        }
        // WI-20260904-02ERR: THE CARRIER-CHANGING ARM, and the reason the var rewrite lives
        // here rather than in [`map_type_node`]. A `TypeNode::Var` occurrence stands where
        // an interned `Term::Var` stood before, so it must answer σ the SAME way
        // [`subst_type_term`]'s `Term::Var(Global)` arm does:
        //
        //   UNBOUND -> keep the leaf. Identical to that arm's `None => t`, and it is the
        //     case worth having the carrier for: nothing is interned, so a per-site `?T`
        //     that never gets bound costs no `TermStore` slot at all.
        //   BOUND   -> the type the binding DENOTES, interned. Interning is right here: the
        //     answer is a real shared type (`Int64`), not a per-site variable. `⊥` when the
        //     binding denotes no type, which is `subst_type_term`'s own loud answer.
        //
        // Asking through `r.var` keeps this a property of the REWRITER: a non-σ rewriter
        // (`substitute_ref_syms_occ`'s, the De Bruijn openers) has no bindings to consult
        // and its default keeps the leaf.
        TypeChild::Node(n) if matches!(&n.kind, NodeKind::Type(TypeNode::Var(_))) => {
            let NodeKind::Type(TypeNode::Var(v)) = &n.kind else {
                unreachable!("guarded by the arm's `matches!`")
            };
            r.var(kb, *v, n)
        }
        TypeChild::Node(n) => {
            let nn = r.node(kb, n);
            let ch = !Rc::ptr_eq(&nn, n);
            (TypeChild::Node(nn), ch)
        }
    }
}

fn map_type_node<R: TypeChildRewrite>(
    r: &R,
    kb: &mut KnowledgeBase,
    tn: &TypeNode,
) -> (TypeNode, bool) {
    match tn {
        // WI-20260904-02ERR: UNCHANGED HERE, DELIBERATELY, and this is the one arm whose
        // reason is not "a leaf has no children". Substituting a variable can CHANGE ITS
        // CARRIER — `?T` bound to `Int64` becomes an interned type — and this function
        // returns a `TypeNode`, which cannot express that. The rewrite therefore lives one
        // level up in [`map_type_child`], which returns a `TypeChild` and so can hand back
        // `Interned`. A BARE type variable in VALUE position never reaches here either: it
        // rides `Value::Var`, which σ already substitutes (`subst_var_leaf`).
        TypeNode::Var(v) => (TypeNode::Var(*v), false),
        // The name stays; the type it stands for is rewritten as any child is.
        TypeNode::Aliased { alias, stands_for } => {
            let (ns, ch) = map_type_child(r, kb, stands_for);
            (
                TypeNode::Aliased {
                    alias: *alias,
                    stands_for: ns,
                },
                ch,
            )
        }
        // The slot stays one its author left out; the default is rewritten as any child is.
        TypeNode::Defaulted { param, stands_for } => {
            let (ns, ch) = map_type_child(r, kb, stands_for);
            (
                TypeNode::Defaulted {
                    param: *param,
                    stands_for: ns,
                },
                ch,
            )
        }
        TypeNode::Denoted { value } => {
            let nv = r.node(kb, value);
            let ch = !Rc::ptr_eq(&nv, value);
            (TypeNode::Denoted { value: nv }, ch)
        }
        TypeNode::Parameterized { base, bindings } => {
            let (nbase, mut changed) = map_type_child(r, kb, base);
            let mut nbind = Vec::with_capacity(bindings.len());
            for (s, c) in bindings {
                let (nc, ch) = map_type_child(r, kb, c);
                changed |= ch;
                nbind.push((*s, nc));
            }
            (
                TypeNode::Parameterized {
                    base: nbase,
                    bindings: nbind,
                },
                changed,
            )
        }
        TypeNode::EffectsRows { effects_expr } => {
            let (ne, ch) = map_type_child(r, kb, effects_expr);
            (TypeNode::EffectsRows { effects_expr: ne }, ch)
        }
        TypeNode::Arrow {
            param,
            result,
            effects,
            binders,
        } => {
            let (np, c1) = map_type_child(r, kb, param);
            let (nr, c2) = map_type_child(r, kb, result);
            let (nf, c3) = map_type_child(r, kb, effects);
            // `binders` is mapped rather than copied so this stays one uniform walk over
            // every child (the WI-378 map/collect/close/open lockstep): a list of the arrow's
            // own places, which no rewrite of a type variable reaches.
            let (nb, c5) = match binders {
                Some(b) => {
                    let (nb, ch) = map_value_type(r, kb, b);
                    (Some(nb), ch)
                }
                None => (None, false),
            };
            (
                TypeNode::Arrow {
                    param: np,
                    result: nr,
                    effects: nf,
                    binders: nb,
                },
                c1 || c2 || c3 || c5,
            )
        }
        TypeNode::ExprCarried { value, member } => {
            let (nv, c1) = map_type_child(r, kb, value);
            let (nm, c2) = map_type_child(r, kb, member);
            (
                TypeNode::ExprCarried {
                    value: nv,
                    member: nm,
                },
                c1 || c2,
            )
        }
        TypeNode::NamedTuple { fields } => {
            let (nf, ch) = map_value_type(r, kb, fields);
            (TypeNode::NamedTuple { fields: nf }, ch)
        }
        // WI-1083 — BINDERS AND BODY ARE MAPPED TOGETHER, which is what keeps the
        // node well-formed under a rewrite: a binder's content is that it names
        // occurrences of `body`, so rewriting one list without the other would leave
        // a binder naming nothing. Under the rewriters that reach here (close / open
        // / σ, all of which act on FREE variables) that is an alpha-rename.
        //
        // It is NOT capture-avoiding, and no producer reaches it today: the one mint
        // site is the eta lift and every consumer instantiates the ∀ away
        // (`instantiate_poly_type`) before a rewriter can see it. A σ that mapped a
        // binder onto a variable already free in `body` would capture; that is the
        // case to handle if a PolyType ever survives into a rewritten position.
        TypeNode::PolyType {
            binders,
            context,
            body,
        } => {
            let (nb, c1) = map_value_type(r, kb, binders);
            // WI-20260904-50B2K part (c): the context is REWRITTEN, not passed through. It
            // is stated over the binders (`Additive[T = ?a]`), so a rewriter that renamed
            // `?a` in `binders` and `body` and not here would leave a constraint about a
            // variable that no longer occurs — WI-378's collect/close/open/σ lockstep.
            let (nctx, c2) = map_value_type(r, kb, context);
            let (nbody, c3) = map_type_child(r, kb, body);
            (
                TypeNode::PolyType {
                    binders: nb,
                    context: nctx,
                    body: nbody,
                },
                c1 || c2 || c3,
            )
        }
    }
}

/// Rewrite a type-position `Value` under a [`TypeChildRewrite`] — the single
/// definition of "rewrite the vars of a type Value", shared by `close`/`open`/`σ`
/// (`close_value_type` / `open_value_type` / `subst_value_type` are thin
/// delegates). A ground `Value::Term` runs the leaf `term` op; a `Value::Node`
/// recurses the `node` rewriter (which now descends Type/EffectExpr spines); a
/// `Value::Entity`/`Tuple` (the `NamedTuple.fields` `List[TypeField]` cons-list,
/// whose element field-types can themselves be `Value::Term`/`Value::Node`)
/// recurses into its children — matching the head-side `close_value_head_debruijn`
/// and the occurs-check, which also descend that cons-list. A `Value::Var` (a field
/// type that is a variable) is rewritten by the rewriter's `var`. A scalar / other
/// carrier has no vars (no-op).
fn map_value_type<R: TypeChildRewrite>(r: &R, kb: &mut KnowledgeBase, v: &Value) -> (Value, bool) {
    match v {
        Value::Term { id: t, .. } => r.value_term(kb, *t),
        Value::Node(occ) => {
            let nn = r.node(kb, occ);
            let ch = !Rc::ptr_eq(&nn, occ);
            (Value::Node(nn), ch)
        }
        Value::Entity {
            functor,
            pos,
            named,
            ..
        } => {
            let (npos, c1) = map_value_seq(r, kb, pos);
            let (nnamed, c2) = map_value_named(r, kb, named);
            // Reuse the original (cheap Rc bump) when no child var changed — the
            // ptr-eq economy the Type/Expr rewriters keep.
            if c1 || c2 {
                (
                    Value::Entity {
                        functor: *functor,
                        pos: Rc::from(npos),
                        named: Rc::from(nnamed),
                    },
                    true,
                )
            } else {
                (v.clone(), false)
            }
        }
        Value::Tuple { pos, named, .. } => {
            let (npos, c1) = map_value_seq(r, kb, pos);
            let (nnamed, c2) = map_value_named(r, kb, named);
            if c1 || c2 {
                (
                    Value::Tuple {
                        pos: Rc::from(npos),
                        named: Rc::from(nnamed),
                    },
                    true,
                )
            } else {
                (v.clone(), false)
            }
        }
        // A type variable on the value carrier, a `NamedTuple` field's
        // ([`occurrence_as_type_value`]): rewritten by the rewriter's `var`, as the
        // `TypeNode::Var` it stands for is, and handed back on the value carrier.
        Value::Var(var) => r.value_var(kb, *var),
        // Scalars / runtime carriers hold no type vars — leave untouched.
        other => (other.clone(), false),
    }
}

fn map_value_seq<R: TypeChildRewrite>(
    r: &R,
    kb: &mut KnowledgeBase,
    items: &[Value],
) -> (Vec<Value>, bool) {
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len());
    for c in items {
        let (nc, ch) = map_value_type(r, kb, c);
        changed |= ch;
        out.push(nc);
    }
    (out, changed)
}

fn map_value_named<R: TypeChildRewrite>(
    r: &R,
    kb: &mut KnowledgeBase,
    items: &[(Symbol, Value)],
) -> (Vec<(Symbol, Value)>, bool) {
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len());
    for (s, c) in items {
        let (nc, ch) = map_value_type(r, kb, c);
        changed |= ch;
        out.push((*s, nc));
    }
    (out, changed)
}

fn map_effect_node<R: TypeChildRewrite>(
    r: &R,
    kb: &mut KnowledgeBase,
    en: &EffectExprNode,
) -> (EffectExprNode, bool) {
    match en {
        EffectExprNode::Merge { left, right } => {
            let (nl, c1) = map_type_child(r, kb, left);
            let (nr, c2) = map_type_child(r, kb, right);
            (
                EffectExprNode::Merge {
                    left: nl,
                    right: nr,
                },
                c1 || c2,
            )
        }
        EffectExprNode::Present { label } => {
            let (nl, ch) = map_type_child(r, kb, label);
            (EffectExprNode::Present { label: nl }, ch)
        }
        EffectExprNode::Guarded { label, guard } => {
            let (nl, c1) = map_type_child(r, kb, label);
            let (ng, c2) = map_value_type(r, kb, guard);
            (
                EffectExprNode::Guarded {
                    label: nl,
                    guard: ng,
                },
                c1 || c2,
            )
        }
        EffectExprNode::Absent { label } => {
            let (nl, ch) = map_type_child(r, kb, label);
            (EffectExprNode::Absent { label: nl }, ch)
        }
        EffectExprNode::Open { tail } => {
            let (nt, ch) = map_type_child(r, kb, tail);
            (EffectExprNode::Open { tail: nt }, ch)
        }
        EffectExprNode::EmptyRow => (EffectExprNode::EmptyRow, false),
    }
}

/// Rebuild a Type/EffectExpr occurrence under a [`TypeChildRewrite`], reusing the
/// original `Rc` when nothing in the spine changed (the same ptr-eq economy the
/// `Expr`/`Pattern` rewriters use).
fn rewrite_type_occurrence<R: TypeChildRewrite>(
    r: &R,
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
) -> Option<Rc<NodeOccurrence>> {
    match &occ.kind {
        NodeKind::Type(tn) => {
            let (ntn, changed) = map_type_node(r, kb, tn);
            changed.then(|| NodeOccurrence::new_type(ntn, occ.span, occ.owner))
        }
        NodeKind::EffectExpr(en) => {
            let (nen, changed) = map_effect_node(r, kb, en);
            changed.then(|| NodeOccurrence::new_effect_expr(nen, occ.span, occ.owner))
        }
        _ => None,
    }
}

/// `t`, a type as a type position holds it, in the canon a clause binding holds it in: a
/// type parameter is its NAME there (`Ref(S)`), where a type position has its variable.
/// Any other variable — a slot left open — is the variable it is in both.
///
/// A ROW'S TAIL IS LEFT A VARIABLE (`open(?E)`), as a type position holds it: the row
/// readers fold a tail as a variable, never a name, and the member rule reads a row slot
/// naming its own row by it. Rewritten to `Ref(EC)` the tail was a parameter written
/// inside its own slot, and `provides Holder[C = CR]` over `sort CR = Car[EC = {EC,
/// Error[Foo]}, V = V]` was refused where the same binding written out answers (MEASURED).
/// A row's LABELS are types, and a parameter in one is its name as anywhere else
/// (`Error[T = A]`), which the provision lookup binds as it binds one in a parameter.
pub(crate) fn type_in_clause_canon(kb: &mut KnowledgeBase, t: TermId) -> TermId {
    match kb.get_term(t).clone() {
        Term::Var(Var::Global(vid)) => match kb.type_param_of_canonical_var(vid) {
            Some(param) => kb.make_sort_ref(param),
            None => t,
        },
        Term::Fn { functor, .. } if is_open_row_atom(kb, functor) => t,
        Term::Fn { .. } => kb.map_fn_children(t, type_in_clause_canon),
        _ => t,
    }
}

/// Is `functor` a row's tail atom, `open(tail)`?
fn is_open_row_atom(kb: &KnowledgeBase, functor: Symbol) -> bool {
    kb.effect_ctor(functor) == Some(crate::kb::effect_ctor::EffectCtor::Open)
}

/// [`type_in_clause_canon`] of a type on whatever carrier it rides: a type that holds a
/// value rides an occurrence, and its hash-consed children are put in the canon by it.
pub(crate) fn value_in_clause_canon(kb: &mut KnowledgeBase, v: Value) -> Value {
    match v {
        Value::Term { id, .. } => Value::term(type_in_clause_canon(kb, id)),
        Value::Node(occ) => Value::Node(ClauseCanonRewrite.node(kb, &occ)),
        other => panic!("a written type rides a term or an occurrence, got {other:?}"),
    }
}

/// The occurrence walk of [`type_in_clause_canon`], leaving a row's tail as it does.
struct ClauseCanonRewrite;
impl TypeChildRewrite for ClauseCanonRewrite {
    fn term(&self, kb: &mut KnowledgeBase, t: TermId) -> (TermId, bool) {
        let nt = type_in_clause_canon(kb, t);
        (nt, nt != t)
    }
    fn node(&self, kb: &mut KnowledgeBase, n: &Rc<NodeOccurrence>) -> Rc<NodeOccurrence> {
        if matches!(n.kind, NodeKind::EffectExpr(EffectExprNode::Open { .. })) {
            return Rc::clone(n);
        }
        rewrite_type_occurrence(self, kb, n).unwrap_or_else(|| Rc::clone(n))
    }
    /// The term arm's variable, on the occurrence carrier. No lowering puts a parameter's
    /// variable there today — a type position interns it (`Loader::type_param_var`), and a
    /// `TypeNode::Var` is a per-site variable — so no row drives this; it is here so the
    /// canon does not depend on which carrier a variable rides.
    fn var(&self, kb: &mut KnowledgeBase, v: Var, occ: &Rc<NodeOccurrence>) -> (TypeChild, bool) {
        let param = match v {
            Var::Global(vid) => kb.type_param_of_canonical_var(vid),
            _ => None,
        };
        match param {
            Some(param) => (TypeChild::Interned(kb.make_sort_ref(param)), true),
            None => (TypeChild::Node(Rc::clone(occ)), false),
        }
    }
    fn leaves_var(&self, kb: &KnowledgeBase, v: Var) -> bool {
        !matches!(v, Var::Global(vid) if kb.type_param_of_canonical_var(vid).is_some())
    }
}

struct CloseTypeRewrite<'a> {
    var_order: &'a [VarId],
}
impl TypeChildRewrite for CloseTypeRewrite<'_> {
    fn term(&self, kb: &mut KnowledgeBase, t: TermId) -> (TermId, bool) {
        let nt = kb.term_to_debruijn(t, self.var_order);
        (nt, nt != t)
    }
    fn node(&self, kb: &mut KnowledgeBase, n: &Rc<NodeOccurrence>) -> Rc<NodeOccurrence> {
        node_to_debruijn(kb, n, self.var_order)
    }
    /// WI-20260904-02ERR — CLOSING A VAR LEAF, and the default hook is WRONG here.
    ///
    /// The default keeps the leaf, which is right only for a rewriter carrying no
    /// bindings; this one carries `var_order`. `/code-review` caught the lockstep break:
    /// [`collect_type_node_vars`] was taught to SEE a `TypeNode::Var` while this side was
    /// not taught to CLOSE it, and those two are documented structural twins — "the var set
    /// gathered there is exactly the set `node_to_debruijn` later closes". A `Global` that
    /// survives closing aliases across invocations (the WI-819 failure).
    ///
    /// IT CLOSES TO THE INTERNED CARRIER ON PURPOSE. A De Bruijn index is the canonical
    /// variable of every stored rule — the heavily-shared structure interning exists for —
    /// so `type_var_child`'s policy sends it to `TypeChild::Interned`, and going through
    /// `term` here is exactly the pre-WI-20260904-02ERR path for this var.
    fn var(&self, kb: &mut KnowledgeBase, v: Var, occ: &Rc<NodeOccurrence>) -> (TypeChild, bool) {
        let t = kb.alloc_or_find_var_term(v);
        let (nt, changed) = self.term(kb, t);
        if changed {
            (TypeChild::Interned(nt), true)
        } else {
            (TypeChild::Node(Rc::clone(occ)), false)
        }
    }
    /// A variable `var_order` does not name is left as it is, and is not interned to find so.
    fn leaves_var(&self, _kb: &KnowledgeBase, v: Var) -> bool {
        !matches!(v, Var::Global(vid) if self.var_order.contains(&vid))
    }
}

struct OpenTypeRewrite<'a> {
    fresh: &'a [VarId],
}
impl TypeChildRewrite for OpenTypeRewrite<'_> {
    fn term(&self, kb: &mut KnowledgeBase, t: TermId) -> (TermId, bool) {
        let nt = kb.term_from_debruijn(t, self.fresh);
        (nt, nt != t)
    }
    fn node(&self, kb: &mut KnowledgeBase, n: &Rc<NodeOccurrence>) -> Rc<NodeOccurrence> {
        open_debruijn_node(kb, n, self.fresh)
    }
    /// WI-20260904-02ERR — the OPEN twin of [`CloseTypeRewrite::var`], and it must move with
    /// it: a rewriter that closes a var leaf but cannot open one is half a round trip.
    /// Opening yields a fresh `Global`, so the result takes the OCCURRENCE carrier — the
    /// same policy `KnowledgeBase::type_var_child` states, reached the same way.
    fn var(&self, kb: &mut KnowledgeBase, v: Var, occ: &Rc<NodeOccurrence>) -> (TypeChild, bool) {
        let Var::DeBruijn(_) = v else {
            return (TypeChild::Node(Rc::clone(occ)), false);
        };
        let t = kb.alloc_or_find_var_term(v);
        let (nt, changed) = self.term(kb, t);
        if !changed {
            return (TypeChild::Node(Rc::clone(occ)), false);
        }
        let opened = match kb.get_term(nt) {
            Term::Var(w) => *w,
            _ => return (TypeChild::Interned(nt), true),
        };
        (kb.type_var_child(opened, occ.span, occ.owner), true)
    }
    fn leaves_var(&self, _kb: &KnowledgeBase, v: Var) -> bool {
        !matches!(v, Var::DeBruijn(_))
    }
}

/// WI-20260925-SHED7 — [`OpenTypeRewrite`] for a value spliced into a rule body
/// (`Expr::Spliced`), which is read as a value and never put in a `TypeChild` slot. Its
/// term leaf opens OFF THE STORE: a fresh variable never deduplicates, so the interned
/// opening grew the hash-consed store at every firing of the rule — a typed head's spliced
/// bound (`List[T = ?t]`, the sort's own `T`) interned the variable and each node above it
/// (`rule typed(?w: List) :- ?w <=> []` 4 terms a query against its untyped twin's 2). The
/// transient substitution answer links use (WI-20260905-N20EZ) rebuilds the spine as a
/// `Value::Entity` over `Value::Var` leaves and shares every subterm with no index in it.
struct OpenSplicedValue<'a>(OpenTypeRewrite<'a>);
impl TypeChildRewrite for OpenSplicedValue<'_> {
    fn term(&self, kb: &mut KnowledgeBase, t: TermId) -> (TermId, bool) {
        self.0.term(kb, t)
    }
    fn node(&self, kb: &mut KnowledgeBase, n: &Rc<NodeOccurrence>) -> Rc<NodeOccurrence> {
        self.0.node(kb, n)
    }
    fn var(&self, kb: &mut KnowledgeBase, v: Var, occ: &Rc<NodeOccurrence>) -> (TypeChild, bool) {
        self.0.var(kb, v, occ)
    }
    fn leaves_var(&self, kb: &KnowledgeBase, v: Var) -> bool {
        self.0.leaves_var(kb, v)
    }
    fn value_term(&self, kb: &mut KnowledgeBase, t: TermId) -> (Value, bool) {
        if !kb.term_mentions_debruijn(t) {
            return (Value::term(t), false);
        }
        let fresh = self.0.fresh;
        let opened = kb.substitute_vars_transient(t, &mut |_, v| match v {
            Var::DeBruijn(i) => fresh.get(*i as usize).map(|&vid| Value::Var(Var::Global(vid))),
            _ => None,
        });
        let changed = !matches!(opened, Value::Term { id, .. } if id == t);
        (opened, changed)
    }
}

/// WI-20260903-H054K — σ OVER A TYPE-POSITION TERM, READING σ CARRIER-NEUTRALLY.
///
/// [`KnowledgeBase::apply_subst`] with ONE ARM CHANGED, and that arm is the whole ticket.
/// `apply_subst` is term-world and documents its own drop: "a non-`Term` carrier (a
/// `Value::Node`) can't be a `Term` child, so a var bound to one stays the var". In a type
/// position that is a SILENT DROP, not a conservative no-op — the leaf it keeps is the
/// throwaway `fresh` global the equation was opened against, and A FREE VARIABLE UNIFIES
/// WITH ANYTHING. The typer's `@[simp]` fire binds EVERY rule variable to a `Value::Node` (a
/// redex's children ARE occurrences, WI-246), so a `@[simp]` RHS writing `Map[K = ?k, V =
/// Int64].empty()` typed a wrong program clean while its ground twin `Map[K = Bool, …]`
/// reported the mismatch.
///
/// THE `Fn` WALK IS `apply_subst`'S OWN (`map_fn_children`), shared rather than restated:
/// same structural sharing when nothing changed, same child order, same hash-consing. Only
/// the VAR arm differs, and it differs by reading σ through
/// [`Substitution::resolve_as_value`] — which sees every carrier — instead of narrowing to
/// `Value::Term` on the way in.
///
/// ── WHY NOT `KnowledgeBase::reify`, THE KB'S OWN CARRIER-NEUTRAL σ ──────────
///
/// Because it answers a GOAL's question, and this is a TYPE's. Composing it with the
/// occurrence→term boundary is the obvious fix and it is wrong TWICE, both measured on the
/// ticket's own `Map[K = ?k, V = Int64].empty()` skeleton:
///
///  1. `reify`'s answer for `Map[V = Int64, K = ?k]` with `?k ↦ Node(TypeValue{Bool})` is a
///     `Value::Entity` — `fn_value` promotes any application with a non-leaf child — and a
///     `Value::Entity` in a TYPE position is a carrier the type layer does not read:
///     `resolved_type_is_ground_g`'s `_ => false` calls it non-ground, so
///     `validate_arg_against_param` SKIPS the check. The row stays at ZERO. Delivering the
///     binding on a carrier every reader skips only MOVES the drop.
///  2. [`try_occurrence_to_term`] answers "does this have a GOAL-TERM shape", which is a
///     strictly wider question than "does this denote a TYPE" — so every value-world
///     expression that HAS a goal shape lowers to a bogus pseudo-type, and because a `Fn` /
///     `Ref` term IS ground it is then checked and NAMED. Measured, all four loading clean
///     before this ticket: `mkv(idk("z"))` → `expected idk`, `mkv(s)` → `expected
///     var_ref[name = s]`, `mkv([1, 2])` → `expected ListLiteral`, and
///     `mkv(Map[K = Bool].empty())` → `expected empty` (that arm drops `recv_type` too).
///     Two of those leak the internal reflect encoding into a user-facing diagnostic and
///     all four name a type the author never wrote. Found by `/code-review`.
///
/// So the gate is [`type_denoted_by`], which asks the type question directly.
fn subst_type_term(kb: &mut KnowledgeBase, t: TermId, subst: &Substitution) -> TermId {
    match kb.get_term(t).clone() {
        Term::Var(Var::Global(vid)) => match subst.resolve_as_value(vid) {
            // UNBOUND: keep the leaf, exactly as `apply_subst` does — and NOT `⊥`, which is
            // what the value-position twin (`simp_rewrite::bottom_out_unbound`) writes for a
            // rule variable the match did not bind. The asymmetry is the two positions asking
            // DIFFERENT QUESTIONS, and it is measured rather than assumed (/code-review
            // raised it as a gap): in a VALUE position an unbound variable leaves the RHS
            // with nothing to splice, while in a TYPE position it is the spelling for an
            // UNCONSTRAINED slot — §"Expansion during unification" makes `Map[K = ?]`,
            // `Map[K = ?k]` with `?k` used once, and omitting the binding altogether "all
            // mean the same thing and … checked alike". MEASURED: all three GROUND spellings
            // load clean, so the rule-variable spelling loading clean is AGREEMENT with its
            // ground twin, not a hole. Bottoming it out would refuse a legal type.
            None => t,
            Some(bound) => {
                let bound = bound.clone();
                type_denoted_by(kb, &bound).unwrap_or_else(|| kb.alloc(Term::Bottom))
            }
        },
        Term::Var(Var::DeBruijn(_)) => t,
        Term::Fn { .. } => kb.map_fn_children(t, |kb, c| subst_type_term(kb, c, subst)),
        _ => t,
    }
}

/// WI-20260903-H054K — THE TYPE A σ BINDING DENOTES, or `None` when it denotes none.
///
/// THE QUESTION IS "DOES THIS DENOTE A TYPE", and it is deliberately NOT
/// [`try_occurrence_to_term`]'s. That function is the occurrence→GOAL-TERM boundary: it
/// answers for a lambda with `None` but for an operation CALL, a `var_ref` and a list
/// literal with a perfectly good term — which, standing in a type position, is a ground
/// pseudo-type a diagnostic then names (see [`subst_type_term`]'s measurements). Every
/// carrier that reaches this and is not one of the shapes below is a runtime VALUE, and the
/// caller writes `⊥` for it.
///
/// `⊥` RATHER THAN THE VARIABLE, deliberately and loudly. It is the same word
/// [`crate::kb::simp_rewrite`]'s `bottom_out_unbound` writes one call out for the
/// neighbouring "this instantiation has no value to put here", and `Term::Bottom` is GROUND
/// (`type_value_is_ground_g`), so it is CHECKED and reported where keeping the un-denoting
/// carrier would restore the silent skip this whole ticket removes.
pub(crate) fn type_denoted_by(kb: &mut KnowledgeBase, v: &Value) -> Option<TermId> {
    match v {
        // Already a type term — this is `apply_subst`'s own arm, unchanged.
        Value::Term { id, .. } => Some(*id),
        // §4.5 VALUE-IN-TYPE: a constant standing in type position IS a type (`Vector[Int64,
        // 3]`), there being no singleton types; and a value-level logical variable is a type
        // variable here. `alloc_from_value` owns which carriers have a term form and is
        // TOTAL on exactly this set, so a failure is a broken invariant and says so — the
        // same call `KnowledgeBase::fn_value` makes about the same function.
        Value::Int(_)
        | Value::BigInt(_)
        | Value::Float(_)
        | Value::Bool(_)
        | Value::Str(_)
        | Value::SymbolRef(_)
        | Value::Var(_) => Some(
            kb.alloc_from_value(v)
                .unwrap_or_else(|e| panic!("a leaf carrier did not lower: {e:?}")),
        ),
        Value::Node(occ) => type_denoted_by_occurrence(kb, &Rc::clone(occ)),
        // Every remaining carrier is a runtime VALUE — an entity, a tuple, a closure, a
        // stream, a relation, a requirement dictionary. None of them denotes a type.
        _ => None,
    }
}

/// [`type_denoted_by`] for the occurrence carrier. Six shapes denote a type — a `Type` /
/// `EffectExpression` spine, proposal 055's classified `TypeValue`, a logical variable, a
/// §4.5 value-in-type constant, a carried value that denotes one, and a TUPLE literal (the
/// structural type, which has no nominal name to be classified by) — and nothing else an
/// occurrence can be does.
/// The pass a READ OF A TYPE PARAMETER AS A VALUE is lowered by — `K` in a body becoming
/// the slot dispatch `TypeValue.type_value[T = K]()` that answers it, synthesized from the
/// read (proposal 065 §1). [`type_denoted_by_occurrence`] reads such a node as the read.
pub(crate) const TYPE_VALUE_READ_PASS: &str = "anthill.kb.passes.type_value_read";

fn type_denoted_by_occurrence(kb: &mut KnowledgeBase, occ: &Rc<NodeOccurrence>) -> Option<TermId> {
    // A LOWERED READ DENOTES THE PARAMETER IT READS. Typing lowers `K` read as a value to the
    // dispatch that answers it, and a rewrite typed after its arguments may then move the
    // argument into a TYPE position — `rule mkq(?k) <=> Map[K = ?k, V = Int64].empty()` over
    // `mkq(K)` — where the dispatch is no type: `put(mkq(K), x, 1)` was refused under the
    // clause that backs the read (`put.key: expected bottom`) and ran without one (MEASURED,
    // a bracket's `K` and a signature's `?k` alike; WI-20260911-VNQTR). Moved into a VALUE
    // position it stays the dispatch.
    if let NodeKind::Expr {
        origin: OccurrenceOrigin::Synthesized { from, by, .. },
        ..
    } = &occ.kind
    {
        let lowering = kb
            .symbols
            .lookup(TYPE_VALUE_READ_PASS)
            .map(crate::kb::occurrence::PassId::from_symbol);
        if lowering == Some(*by) {
            return type_denoted_by_occurrence(kb, &Rc::clone(from));
        }
    }
    // A `Type` / `EffectExpression` occurrence IS a type, and WI-390 lowers its spine
    // faithfully. This is the one place the lowering gives something up: the type layer
    // READS that carrier, so keeping it would preserve a `denoted`'s span. It cannot be kept
    // without widening [`TypeChildRewrite::term`] past what `TypeChild` can hold, and it is
    // not a regression — such a binding was DROPPED outright before this ticket. Widen the
    // leaf when a reader wants that span, not before.
    if occ.as_type().is_some() || occ.as_effect_expr().is_some() {
        return try_occurrence_to_term(kb, occ);
    }
    match occ.as_expr()? {
        // Proposal 055's classified nominal type VALUE — the shape a type name written at a
        // value position arrives as, and the shape the ticket's own program supplies.
        Expr::TypeValue { .. } => try_occurrence_to_term(kb, occ),
        // A logical variable — a type variable in this position.
        Expr::Var(_) => try_occurrence_to_term(kb, occ),
        // §4.5 value-in-type, on the occurrence carrier: `3` in `Vec[N = 3]` rides as
        // `Expr::Const` (WI-404).
        Expr::Const(_) => try_occurrence_to_term(kb, occ),
        // A value carried on the node denotes what the value denotes: a structural type
        // written as a bracket's entry in an operation body (`(Int64) -> Int64` in
        // `Box[V = (Int64) -> Int64]`) rides as its lowered type.
        Expr::Spliced(v) => type_denoted_by(kb, v),
        // A TUPLE TYPE — `(Int64, Bool)`, `(a: Int64, b: Bool)`, and either nested. A
        // STRUCTURAL type has no nominal name, so it does NOT arrive classified as
        // `Expr::TypeValue`; it arrives as the tuple literal it is spelled as, and this is
        // the arm that reads it as the type it denotes.
        //
        // NOT `try_occurrence_to_term`, whose twin for this shape is the reflect
        // `TupleLiteral(_1: …)` DATUM — a different term from the `NamedTuple{fields}` the
        // loader builds for the same type written in a type position, so the two spellings
        // would disagree about what `Map[K = (Int64, Bool)]` means. `make_named_tuple_type`
        // is the loader's own builder (`load.rs`'s arrow-parameter arm calls it), and the
        // field keys are minted the same way: written names as written, positionals through
        // `intern::positional_label` (WI-790 owns that convention).
        //
        // FOUND BY CENSUSING THE SHAPES AN AUTHOR CAN WRITE against their ground twins, not
        // by reading: with this arm missing, `Map[K = (Int64, Bool)]` reached through a rule
        // variable FALSELY REFUSED a correct program (`expected bottom, got (_1: Int64, _2:
        // Bool)`) while the ground spelling loaded clean — the exact failure this ticket
        // calls THE WRONG FIX. (/code-review found the tuple; the census found the named and
        // nested ones beside it.)
        Expr::TupleLit { positional, named } => tuple_type_denoted(kb, positional, named),
        // …AND THE SAME TYPE IN ITS OTHER SPELLING. A written `(…)` reaches an operation
        // body as the reflect `TupleLiteral(_1: …, name: …)` CONSTRUCTOR (WI-1014 Part B:
        // "ALL-NAMED, zero positional, positionals carrying `_N` labels") and as
        // [`Expr::TupleLit`] on the materialize-from-term path. Both carriers must key alike
        // (WI-1016) or one written type decides two ways depending on which producer built
        // the node — so they share `tuple_type_denoted` rather than each restating it. The
        // `@[simp]` redex supplies the CONSTRUCTOR spelling; that is the one measured.
        //
        // The `named` list is read as-is: the loader has already put the `_N` labels on the
        // positionals, which is exactly the keying `tuple_type_denoted` would mint. A
        // distributive projection desugars into this same constructor (WI-762) and is NOT a
        // type — it needs no guard here, because its children are field accesses and the
        // recursion refuses them, which is a structural answer rather than a flag to keep in
        // step.
        Expr::Constructor {
            name,
            pos_args,
            named_args,
            ..
        } if kb.try_resolve_symbol(dt::qualified(dt::TUPLE_LITERAL)) == Some(*name) => {
            tuple_type_denoted(kb, pos_args, named_args)
        }
        // NO `Expr::Ref(s) if kind_of(s) == Sort` ARM, and that is a decision rather than an
        // omission. An earlier cut had one — a bare name admitted when the symbol table says
        // it is a sort — and it is exactly the reader [`Expr::TypeValue`]'s own doc exists to
        // abolish: "every reader that had to recognise one asked the symbol table itself
        // (`kind_of(..) == Sort`) at four separate sites … four readers agreeing about a
        // shape is not one decision, it is four that can drift". The classification IS the
        // recorded answer, so this asks it and nothing else. MEASURED, four spellings, every
        // one arriving classified: a bare `Bool` in an operation body, a nested
        // `Map[K = Bool, V = Int64]`, and (both refused earlier, at name resolution) a
        // rule-body goal and a qualified `anthill.prelude.Bool`. The arm never fired.
        _ => None,
    }
}

struct SubstTypeRewrite<'a> {
    subst: &'a Substitution,
}
impl TypeChildRewrite for SubstTypeRewrite<'_> {
    /// WI-20260903-H054K — [`subst_type_term`], not `KnowledgeBase::apply_subst`. That one
    /// is term-world and DROPS a var bound to a non-`Term` carrier, which in a type
    /// position silently typed a wrong program clean; its replacement reads σ
    /// carrier-neutrally and asks what TYPE the binding denotes. The measurements — and why
    /// the KB's OWN carrier-neutral σ is the wrong tool here — are at that function.
    fn term(&self, kb: &mut KnowledgeBase, t: TermId) -> (TermId, bool) {
        let nt = subst_type_term(kb, t, self.subst);
        (nt, nt != t)
    }
    fn node(&self, kb: &mut KnowledgeBase, n: &Rc<NodeOccurrence>) -> Rc<NodeOccurrence> {
        substitute_occurrence(kb, n, self.subst)
    }
    /// WI-20260904-02ERR: the occurrence-carried twin of [`subst_type_term`]'s
    /// `Term::Var(Global)` arm — deliberately the same two answers, so a variable behaves
    /// identically whichever carrier it arrived on.
    fn var(&self, kb: &mut KnowledgeBase, v: Var, occ: &Rc<NodeOccurrence>) -> (TypeChild, bool) {
        let Var::Global(vid) = v else {
            // DeBruijn/Rigid: `subst_type_term` leaves both alone (`Term::Var(DeBruijn) => t`,
            // and Rigid falls to its `_ => t`).
            return (TypeChild::Node(Rc::clone(occ)), false);
        };
        match self.subst.resolve_as_value(vid) {
            // UNBOUND keeps the leaf — and keeps it UNINTERNED, which is the whole point.
            None => (TypeChild::Node(Rc::clone(occ)), false),
            // A VAR-TO-VAR BINDING KEEPS THE OCCURRENCE CARRIER. `/code-review`: routing it
            // through `type_denoted_by` would hit that function's `Value::Var` arm, which
            // `alloc_from_value`s a `Term::Var` — re-interning the very per-site global this
            // ticket exists to keep out of the store, on a chain (`?T ↦ ?U`) that unification
            // produces routinely.
            Some(Value::Var(w @ Var::Global(_))) => {
                let w = *w;
                (
                    TypeChild::Node(kb.make_type_var_occ(w, occ.span, occ.owner)),
                    true,
                )
            }
            Some(bound) => {
                let bound = bound.clone();
                let t = type_denoted_by(kb, &bound).unwrap_or_else(|| kb.alloc(Term::Bottom));
                (TypeChild::Interned(t), true)
            }
        }
    }
    /// An unbound variable, or one σ does not read (`DeBruijn`, `Rigid`), is kept.
    fn leaves_var(&self, _kb: &KnowledgeBase, v: Var) -> bool {
        !matches!(v, Var::Global(vid) if self.subst.resolve_as_value(vid).is_some())
    }
}

/// WI-20260903-H054K — the NAMED-TUPLE TYPE a tuple spelling denotes, shared by the two
/// occurrence carriers a written `(…)` can arrive on.
///
/// `make_named_tuple_type` is the LOADER's own builder — `load.rs`'s arrow-parameter arm
/// calls it for the same source — and the field keys are minted the same way: a written name
/// as written, a positional through `intern::positional_label`, which WI-790 owns. That
/// matters more than it looks: the alternative, `try_occurrence_to_term`, has a perfectly
/// good twin for this shape and it is the reflect `TupleLiteral(_1: …)` DATUM, a different
/// term from the type the loader builds for `Map[K = (Int64, Bool)]` written out. Using it
/// would make the two spellings of one type disagree.
///
/// `None` as soon as any element denotes no type, so `(Int64, someCall())` is refused whole
/// rather than half-built.
fn tuple_type_denoted(
    kb: &mut KnowledgeBase,
    positional: &[Rc<NodeOccurrence>],
    named: &[(Symbol, Rc<NodeOccurrence>)],
) -> Option<TermId> {
    let mut fields: Vec<(Symbol, TermId)> = Vec::with_capacity(positional.len() + named.len());
    for (n, c) in named {
        fields.push((*n, type_denoted_by_occurrence(kb, c)?));
    }
    for (i, c) in positional.iter().enumerate() {
        let key = kb.intern(&crate::intern::positional_label(i));
        fields.push((key, type_denoted_by_occurrence(kb, c)?));
    }
    Some(kb.make_named_tuple_type(&fields))
}

/// WI-246: does the occurrence contain any `Expr::Var(Var::Global)` leaf?
/// In a σ-substituted goal occurrence every remaining Global-var leaf is
/// unbound (bound ones were spliced by [`substitute_occurrence`]), so this is
/// the occurrence analog of `KnowledgeBase::is_ground`'s "has unbound var"
/// test. Iterative pre-order — flat host stack regardless of nesting.
///
/// WI-298: also descends into `NodeKind::Pattern` occurrences via
/// `for_each_pattern_child` so a Global living in a pattern's nested
/// type-annotation Expr child is detected — symmetric with
/// `node_to_debruijn` / `open_debruijn_node`, which both walk Pattern
/// children uniformly.
///
/// TAKES σ AND THE KB FOR ONE CARRIER: `Expr::Spliced`. `for_each_child` yields
/// `Rc<NodeOccurrence>` children and a spliced node's payload is a `Value`, so the
/// walk structurally CANNOT descend it — `Spliced` sits in `for_each_child`'s
/// no-children arm. That was invisible while a spliced payload was rare, but since
/// WI-20260905-N20EZ `subst_var_leaf` splices EVERY compound answer link
/// (`Value::Entity` over `Value::Var` leaves), so the common case moved onto the
/// blind carrier: a `not(chk(?p))` whose `?p` links to `Box(v: ?f)` with `?f`
/// unbound read as GROUND and NAF ran over a non-ground goal instead of
/// delaying-and-rotating (found by /code-review). Before N20EZ the same link was a
/// rebuilt `Value::Term`, `subst_var_leaf` took the `Term` path, and
/// `materialize_from_handle` produced real `Expr::Var` leaves this walk did see.
/// So the spliced payload is asked as a VALUE, via the σ-aware owner
/// [`KnowledgeBase::value_is_ground`], which reads every carrier.
pub fn occurrence_has_unbound_var(
    kb: &KnowledgeBase,
    subst: &crate::kb::subst::Substitution,
    root: &Rc<NodeOccurrence>,
) -> bool {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(root)];
    while let Some(occ) = stack.pop() {
        match &occ.kind {
            NodeKind::Expr { expr, .. } => match expr {
                Expr::Var(Var::Global(_)) => return true,
                // The one carrier `for_each_child` cannot descend — ask the value.
                Expr::Spliced(v) => {
                    if !kb.value_is_ground(v, subst) {
                        return true;
                    }
                }
                _ => for_each_child(expr, |c| stack.push(Rc::clone(c))),
            },
            NodeKind::Pattern { .. } => {
                for_each_pattern_child(&occ, |c| stack.push(Rc::clone(c)));
            }
            NodeKind::RuleHead { .. } => {}
            // A type in a goal — a sort's goal with its parameter substituted by the type
            // an instance binds (proposal 062), `not(is_entity_of(Int64, TrustLevel))` with
            // `Int64` on the occurrence an alias writes — is walked by the type-field walk
            // (`collect_value_type`), which `for_each_child` does not reach, and each of
            // its variables is asked through σ as an answer link's is.
            NodeKind::Type(_) | NodeKind::EffectExpr(_) => {
                let mut vars = Vec::new();
                let mut seen = std::collections::HashSet::new();
                collect_value_type(kb, &Value::Node(Rc::clone(&occ)), &mut vars, &mut seen);
                if vars
                    .iter()
                    .any(|&v| !kb.value_is_ground(&Value::Var(Var::Global(v)), subst))
                {
                    return true;
                }
            }
        }
    }
    false
}

/// The OPAQUE-SKOLEM analogue of [`occurrence_has_var_ref`], and it exists for the
/// reason that function's neighbour records: two predicates that disagree about what
/// counts as a universal are worse than either being wrong alone.
///
/// `value_mentions_opaque_skolem` walked a `Value::Node` through the generic
/// `head`/`pos_arg`/`named_arg` reader, which supplies NOTHING for the occurrence forms
/// `occ_head` deliberately reports as `ViewHead::Opaque` — `Expr::ApplyWithin`, a rule-head
/// occurrence, any literal whose reflect functor is absent. A skolem under one of those was
/// invisible to the gate, and the closed-world verdict about an eigenvariable stood. This
/// walks the occurrence tree itself, exactly as the `var_ref` sibling does.
pub fn occurrence_mentions_opaque_skolem(
    kb: &KnowledgeBase,
    subst: &crate::kb::subst::Substitution,
    skolems: &std::collections::HashSet<crate::intern::Symbol>,
    root: &Rc<NodeOccurrence>,
) -> bool {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(root)];
    while let Some(occ) = stack.pop() {
        match &occ.kind {
            NodeKind::Expr { expr, .. } => match expr {
                // The two symbol-bearing leaves: a contract skolem is minted as a
                // `Term::Ref`, and `Ident` is included for the same conservative reason
                // `term_mentions_opaque_skolem` accepts it.
                Expr::Ref(name) | Expr::Ident(name) => {
                    if skolems.contains(name) {
                        return true;
                    }
                }
                Expr::Spliced(v) => {
                    if kb.value_mentions_opaque_skolem(v, subst, skolems) {
                        return true;
                    }
                }
                _ => for_each_child(expr, |c| stack.push(Rc::clone(c))),
            },
            NodeKind::Pattern { .. } => {
                for_each_pattern_child(&occ, |c| stack.push(Rc::clone(c)));
            }
            // DESCENDED, unlike the `var_ref` sibling, and the asymmetry is the point:
            // a rule head carries `pos_args` / `named_args` as TERMS, which is exactly
            // the carrier a contract skolem (`Term::Ref`) lives in. The sibling skips
            // this arm because a `var_ref` binder reference lives in bodies; a skolem
            // does not have that restriction.
            //
            // NOT DRIVEN, and the direction is why it is here anyway. Missing a skolem
            // lets a closed-world verdict about an eigenvariable stand — the shape that
            // produced this change's one unsound contract discharge. Finding one that
            // does not decide anything costs at most a reconsideration the second gate
            // then declines. The over-approximation is safe; the under-approximation is
            // not.
            NodeKind::RuleHead {
                pos_args,
                named_args,
                ..
            } => {
                if pos_args
                    .iter()
                    .any(|t| kb.term_mentions_opaque_skolem_pub(*t, subst, skolems))
                    || named_args
                        .iter()
                        .any(|(_, t)| kb.term_mentions_opaque_skolem_pub(*t, subst, skolems))
                {
                    return true;
                }
            }
            NodeKind::Type(_) | NodeKind::EffectExpr(_) => {}
        }
    }
    false
}

/// WI-067 / proposal 050: does an occurrence reference a binder / parameter via
/// an `Expr::VarRef` (the node-carrier twin of the `var_ref(name)` term)? The
/// open-world-parameter floundering gate (`resolve.rs` `step_naf` / `step_builtin`)
/// reads a Γ goal/guard carried as a `Value::Node` through this; the `Value::Term`
/// twin is `KnowledgeBase::value_has_open_world_ref` (its `term_has_var_ref`
/// helper). The two carriers are symmetric: both match ONLY the canonical binder
/// form (`Expr::VarRef` / the `var_ref` functor), never a bare `Ref`/`Ident` — a
/// guard's binders are normalized to that form and `Γ` is built with it
/// (`binder_ref_value`), while a bare `Ref` is a closed datum (sort/op/const).
/// Pre-order child walk.
///
/// WI-756 — THE SYMMETRY IS CONDITIONAL, and the condition belongs to the
/// CALLER. The term twin never *sees* a constructor `var_ref`, because the
/// goal-lowering boundary strips it ([`try_occurrence_to_term`]'s WI-592 arm: a
/// `var_ref` naming a constructor is a closed datum and lowers to `Ref`); this
/// occurrence walk has no such boundary and answers `true` for one. So the two
/// agree only on a goal that CROSSED that boundary. A `Value::Node` goal handed
/// to the resolver straight off the source tree — as WI-538's in-body
/// `proof … conclude P` did — has its nullary constructors read as open-world
/// binders and force-delays, deciding nothing for any carrier. The fix is at the
/// caller (lower the goal — `typing::in_body_proof_goal`), NOT here: narrowing
/// this predicate alone would let the builtin run over operands whose VIEW still
/// heads as `var_ref`, so `eq`'s dispatch index would miss the carrier entirely
/// and a custom-`eq` carrier would be decided STRUCTURALLY — trading a
/// conservative non-answer for a wrong one.
///
/// Takes σ and the KB for `Expr::Spliced` alone, for the reason spelled out on
/// [`occurrence_has_unbound_var`]: the payload is a `Value`, so `for_each_child`
/// cannot reach it, and a `var_ref` buried in a spliced compound would let the
/// NAF / builtin gate read the goal as closed and succeed where it must FLOUNDER.
pub fn occurrence_has_var_ref(
    kb: &KnowledgeBase,
    subst: &crate::kb::subst::Substitution,
    var_ref: crate::intern::Symbol,
    root: &Rc<NodeOccurrence>,
) -> bool {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(root)];
    while let Some(occ) = stack.pop() {
        match &occ.kind {
            NodeKind::Expr { expr, .. } => match expr {
                Expr::VarRef { .. } => return true,
                Expr::Spliced(v) => {
                    if kb.value_has_open_world_ref_inner(v, var_ref, subst) {
                        return true;
                    }
                }
                _ => for_each_child(expr, |c| stack.push(Rc::clone(c))),
            },
            NodeKind::Pattern { .. } => {
                for_each_pattern_child(&occ, |c| stack.push(Rc::clone(c)));
            }
            NodeKind::RuleHead { .. } => {}
            NodeKind::Type(_) | NodeKind::EffectExpr(_) => {}
        }
    }
    false
}

/// Collect the distinct `Var::Global` ids occurring in an occurrence (deduped
/// via `seen`), recursing into children. The occurrence twin of the term-side
/// `collect_vars_rec` — which likewise collects only `Var::Global` (Rigid /
/// DeBruijn ignored). Used by `with_fresh_vars`'s legacy path to gather a
/// rule's body vars without reading the term body (WI-246).
///
/// WI-298: also descends into `NodeKind::Pattern` occurrences via
/// `for_each_pattern_child` — symmetric with `node_to_debruijn` and
/// `open_debruijn_node`. Without this descent a Global living only in a
/// pattern's nested type-annotation Expr child would escape the legacy
/// rule-body var collection.
pub(super) fn collect_occurrence_global_vars(
    root: &Rc<NodeOccurrence>,
    vars: &mut Vec<VarId>,
    seen: &mut std::collections::HashSet<u32>,
) {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(root)];
    while let Some(occ) = stack.pop() {
        match &occ.kind {
            NodeKind::Expr { expr, .. } => match expr {
                Expr::Var(Var::Global(vid)) => {
                    if seen.insert(vid.raw()) {
                        vars.push(*vid);
                    }
                }
                _ => for_each_child(expr, |c| stack.push(Rc::clone(c))),
            },
            NodeKind::Pattern { .. } => {
                for_each_pattern_child(&occ, |c| stack.push(Rc::clone(c)));
            }
            NodeKind::RuleHead { .. } => {}
            // WI-378 step 2 / WI-342-P3: see the note in `occurrence_has_unbound_var`
            // — type-position vars are walked via `collect_value_type`; a type
            // occurrence reaching this no-`kb` `for_each_child` walk awaits the
            // type-field→child migration (which must thread `kb`), so it panics, in every
            // build (WI-20261221-0H36M): skipping it left the child's variables unfreshened.
            NodeKind::Type(_) | NodeKind::EffectExpr(_) => {
                panic!("type/effect occurrence in for_each_child var walk (type-field migration must thread kb here)");
            }
        }
    }
}

/// Forward-order twin of [`collect_occurrence_global_vars`]: collects the
/// distinct `Var::Global` ids in first-occurrence order matching the term-side
/// `collect_vars_rec` (positional args before named, depth-first, siblings
/// left-to-right) — NOT the stack-reversed sibling order of the legacy resolver
/// collector. Load-time De Bruijn numbering is assigned from this order, so it
/// must mirror the term walk it replaced — otherwise rule-body numbering (and
/// the occurrence-hashed rule cache key, WI-246) would shift. Used by
/// `finalize_rule_debruijn_nodes` to gather a rule's vars from head + occurrence
/// body without ever building the dropped term body.
///
/// CRUCIAL: must collect EVERY var that [`node_to_debruijn`] later closes,
/// otherwise an uncollected var stays a stray `Global` in the stored rule body
/// (escaping per-call freshening) and arity undercounts it. `for_each_child`
/// reaches only `Rc<NodeOccurrence>` children, so the reflect-data forms that
/// carry vars in `TermId`-typed pattern / param / type-annotation / type-arg
/// fields (`Let` / `Lambda` / `LambdaWithin` / `Match` / `Apply` / `ApplyWithin`
/// — see `node_to_debruijn`) need those fields walked term-side too. They are
/// collected AFTER the occurrence children so a var that ALSO appears in a
/// collectible child position keeps that earlier first-occurrence slot (a strict
/// no-op for such vars); only vars living *exclusively* in a `TermId` field are
/// newly appended.
pub(super) fn collect_occurrence_global_vars_ordered(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    vars: &mut Vec<VarId>,
    seen: &mut std::collections::HashSet<u32>,
) {
    match &occ.kind {
        NodeKind::Expr { expr, .. } => match expr {
            Expr::Var(Var::Global(vid)) => {
                if seen.insert(vid.raw()) {
                    vars.push(*vid);
                }
            }
            // A spliced value is a leaf to `for_each_child`, and `node_to_debruijn` closes the
            // variables in it, so they are counted here. The variable that the omitted `T1` of
            // `AP[]` gets, over `sort AP[T1, T2 = T1]`, stands in the clause in no other place:
            // uncounted, every use of the clause shared it.
            Expr::Spliced(v) => collect_value_type(kb, v, vars, seen),
            _ => {
                for_each_child(expr, |c| {
                    collect_occurrence_global_vars_ordered(kb, c, vars, seen)
                });
                collect_expr_termid_field_vars(kb, expr, vars, seen);
            }
        },
        // WI-298: descend into Pattern children so a Global living only in
        // a pattern's nested type-annotation Expr leaf is collected. Without
        // this descent the loader's first-occurrence-order arity walk would
        // miss it, leaving the rule's `node_to_debruijn` close to misplace
        // the var (or worse, undercount arity). Symmetric with
        // `node_to_debruijn`'s Pattern arm.
        NodeKind::Pattern { .. } => {
            for_each_pattern_child(occ, |c| {
                collect_occurrence_global_vars_ordered(kb, c, vars, seen)
            });
        }
        NodeKind::RuleHead { .. } => {}
        // WI-378 step 2 / WI-342-P3: this collector's type-position vars are
        // gathered by `collect_expr_termid_field_vars` → `collect_value_type`,
        // which now descends a Type/EffectExpr occurrence (symmetric with the
        // `*_value_type` rewriters). A type occurrence reaching THIS direct
        // `for_each_child` arm awaits the type-field→child migration (which must
        // thread `kb`); until then it would undercount arity, so it panics, in every build
        // (WI-20261221-0H36M).
        NodeKind::Type(_) | NodeKind::EffectExpr(_) => {
            panic!("type/effect occurrence in for_each_child var walk (type-field migration must thread kb here)");
        }
    }
}

/// Collect `Var::Global` ids from an `Expr`'s type-positional fields — the
/// `type_args` that `for_each_child` does not descend but `node_to_debruijn`
/// closes. (WI-819: `Let.type_annotation` was the other one; it is now an
/// ordinary Expr-kind child of the pattern occurrence, collected by the caller's
/// `for_each_pattern_child` descent.) The COLLECT twin of the closer's
/// `close_type_args`: it walks the SAME fields and reads each type `Value`
/// through [`collect_value_type`] (twin of `close_value_type`), so the var set
/// gathered here is exactly the set `node_to_debruijn` later closes — the
/// "keep in lockstep with `node_to_debruijn`" constraint is now structural
/// (twin functions), not a hand-maintained parallel (WI-378 step 1).
fn collect_expr_termid_field_vars(
    kb: &KnowledgeBase,
    expr: &Expr,
    vars: &mut Vec<VarId>,
    seen: &mut std::collections::HashSet<u32>,
) {
    match expr {
        Expr::Apply { type_args, .. }
        | Expr::ApplyWithin { type_args, .. }
        | Expr::DotApply { type_args, .. } => collect_type_args_vars(kb, type_args, vars, seen),
        // WI-819: `Expr::Let` has no type-positional field any more. Its
        // annotation is an ordinary Expr-kind child of the PATTERN occurrence,
        // so the caller's `for_each_pattern_child` descent collects it — the
        // same walk, one altitude down.
        // WI-318: Lambda / LambdaWithin params and MatchBranch.pattern are
        // Pattern-kind occurrences walked by `for_each_child` in the caller.
        _ => {}
    }
}

/// Collect the free Global vars of a type `Value` — the COLLECT twin of
/// [`map_value_type`] (used by `close`/`open`/`σ`), walking the SAME carriers so
/// the var set gathered here is exactly the set those rewriters close (WI-378).
/// A `Value::Term` reads via `collect_vars_rec`; a `Value::Node` descends the
/// Type/EffectExpr spine; a `Value::Entity`/`Tuple` (the `NamedTuple.fields`
/// `List[TypeField]` cons-list) recurses into its element field types; a `Value::Var` (a
/// field type that is a variable) is collected; scalars / other carriers contribute nothing.
///
/// `pub(super)` for WI-1078, which asks this exact question of a declared signature
/// (which variables does this type mention?) and must get the SAME answer the
/// rewriters do. Its first cut hand-rolled a second walk and lost the `Entity`/`Tuple`
/// arm and the `Denoted` payload — an under-collection that reads a bound variable as
/// existential and skolemizes it. One walk, one answer.
pub(super) fn collect_value_type(
    kb: &KnowledgeBase,
    v: &Value,
    vars: &mut Vec<VarId>,
    seen: &mut std::collections::HashSet<u32>,
) {
    match v {
        Value::Term { id: t, .. } => kb.collect_vars_rec(t, vars, seen),
        Value::Node(occ) => collect_type_or_expr_node_vars(kb, occ, vars, seen),
        // A type variable on the value carrier: a field type of a `NamedTuple` list
        // ([`occurrence_as_type_value`]), as a lambda's own tuple of unannotated binders
        // holds one. Collected as its `TypeNode::Var` and `Term::Var` twins are.
        Value::Var(Var::Global(vid)) => {
            if seen.insert(vid.raw()) {
                vars.push(*vid);
            }
        }
        Value::Entity { pos, named, .. } | Value::Tuple { pos, named, .. } => {
            for c in pos.iter() {
                collect_value_type(kb, c, vars, seen);
            }
            for (_, c) in named.iter() {
                collect_value_type(kb, c, vars, seen);
            }
        }
        _ => {}
    }
}

/// Collect the free Global vars from a child occurrence sitting inside a
/// Type/EffectExpr spine: it is itself a `Type` node, an `EffectExpr` node, or
/// an `Expr` (a `Denoted` value, e.g. `Expr::Ref`). Dispatch on its kind — the
/// COLLECT analog of the `node` arm of [`map_type_node`] (used by the
/// rewriters). Mirrors the structural walk so collect/close/open/σ stay in
/// lockstep over the type spine (WI-378).
fn collect_type_or_expr_node_vars(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    vars: &mut Vec<VarId>,
    seen: &mut std::collections::HashSet<u32>,
) {
    match &occ.kind {
        NodeKind::Type(tn) => collect_type_node_vars(kb, tn, vars, seen),
        NodeKind::EffectExpr(en) => collect_effect_node_vars(kb, en, vars, seen),
        // A `Denoted` value (or any other) occurrence is an `Expr` — collect via
        // the ordered Expr walk so first-occurrence order matches the term walk.
        _ => collect_occurrence_global_vars_ordered(kb, occ, vars, seen),
    }
}

/// Collect Global vars in one [`TypeChild`] — ground term via `collect_vars_rec`,
/// child occurrence by recursion. COLLECT twin of [`map_type_child`].
fn collect_type_child(
    kb: &KnowledgeBase,
    child: &TypeChild,
    vars: &mut Vec<VarId>,
    seen: &mut std::collections::HashSet<u32>,
) {
    match child {
        TypeChild::Interned(t) => kb.collect_vars_rec(t, vars, seen),
        TypeChild::Node(n) => collect_type_or_expr_node_vars(kb, n, vars, seen),
    }
}

/// COLLECT twin of [`map_type_node`]: walk a `TypeNode`'s children gathering
/// Global vars (WI-378 step 2 / WI-342-P3).
fn collect_type_node_vars(
    kb: &KnowledgeBase,
    tn: &TypeNode,
    vars: &mut Vec<VarId>,
    seen: &mut std::collections::HashSet<u32>,
) {
    match tn {
        // WI-20260904-02ERR: THE VAR LEAF IS THE THING THIS WALK COLLECTS. Before the
        // occurrence carrier existed the same variable was an interned `Term::Var` reached
        // through `collect_type_child`'s `Interned` arm; missing it here would make the
        // walk blind to exactly the vars that moved carrier. Only a flex `Global` is
        // collected, matching `collect_vars_rec`.
        TypeNode::Var(Var::Global(vid)) => {
            if seen.insert(vid.raw()) {
                vars.push(*vid);
            }
        }
        TypeNode::Var(_) => {}
        TypeNode::Aliased { stands_for, .. } | TypeNode::Defaulted { stands_for, .. } => {
            collect_type_child(kb, stands_for, vars, seen)
        }
        TypeNode::Denoted { value } => collect_type_or_expr_node_vars(kb, value, vars, seen),
        TypeNode::Parameterized { base, bindings } => {
            collect_type_child(kb, base, vars, seen);
            for (_, c) in bindings {
                collect_type_child(kb, c, vars, seen);
            }
        }
        TypeNode::EffectsRows { effects_expr } => collect_type_child(kb, effects_expr, vars, seen),
        TypeNode::Arrow {
            param,
            result,
            effects,
            binders,
        } => {
            collect_type_child(kb, param, vars, seen);
            collect_type_child(kb, result, vars, seen);
            collect_type_child(kb, effects, vars, seen);
            // The arrow's own places — contribute no vars, walked for lockstep.
            if let Some(b) = binders {
                collect_value_type(kb, b, vars, seen);
            }
        }
        TypeNode::ExprCarried { value, member } => {
            collect_type_child(kb, value, vars, seen);
            collect_type_child(kb, member, vars, seen);
        }
        TypeNode::NamedTuple { fields } => collect_value_type(kb, fields, vars, seen),
        // WI-1083 — A BOUND VARIABLE IS NOT A FREE ONE, and that is the whole content
        // of the binder list. This walk answers "which variables does this type leave
        // for someone else to bind" (WI-378's σ rewriters, WI-1078's bound-vs-unbound
        // classification), so the body's occurrences of a binder must NOT be reported:
        // a `∀A. (x: A) -> A` constrains nobody about `A`.
        //
        // Collected into a LOCAL accumulator with its own `seen` so the filter can run
        // before anything reaches the caller's — pushing then removing would corrupt
        // `seen` for a variable the caller had already recorded from a sibling.
        TypeNode::PolyType {
            binders,
            context,
            body,
        } => {
            let mut bound: Vec<VarId> = Vec::new();
            let mut bound_seen = std::collections::HashSet::new();
            collect_value_type(kb, binders, &mut bound, &mut bound_seen);
            let mut inner: Vec<VarId> = Vec::new();
            let mut inner_seen = std::collections::HashSet::new();
            collect_type_child(kb, body, &mut inner, &mut inner_seen);
            // WI-20260904-50B2K part (c): the context sits INSIDE the quantifier, so its
            // variables are subject to the same subtraction as the body's — a constraint
            // over a bound variable contributes nothing free, and one over an OUTER
            // variable is free exactly as the body's would be.
            collect_value_type(kb, context, &mut inner, &mut inner_seen);
            for vid in inner {
                if bound.iter().any(|b| b.raw() == vid.raw()) {
                    continue;
                }
                if seen.insert(vid.raw()) {
                    vars.push(vid);
                }
            }
        }
    }
}

/// COLLECT twin of [`map_effect_node`].
fn collect_effect_node_vars(
    kb: &KnowledgeBase,
    en: &EffectExprNode,
    vars: &mut Vec<VarId>,
    seen: &mut std::collections::HashSet<u32>,
) {
    match en {
        EffectExprNode::Merge { left, right } => {
            collect_type_child(kb, left, vars, seen);
            collect_type_child(kb, right, vars, seen);
        }
        EffectExprNode::Present { label } | EffectExprNode::Absent { label } => {
            collect_type_child(kb, label, vars, seen)
        }
        EffectExprNode::Guarded { label, guard } => {
            collect_type_child(kb, label, vars, seen);
            collect_value_type(kb, guard, vars, seen);
        }
        EffectExprNode::Open { tail } => collect_type_child(kb, tail, vars, seen),
        EffectExprNode::EmptyRow => {}
    }
}

/// Collect twin of [`close_type_args`].
fn collect_type_args_vars(
    kb: &KnowledgeBase,
    items: &[(Option<Symbol>, Value)],
    vars: &mut Vec<VarId>,
    seen: &mut std::collections::HashSet<u32>,
) {
    for (_, v) in items {
        collect_value_type(kb, v, vars, seen);
    }
}

// WI-815 deleted WI-471's `cached_term`, the `NodeOccurrence::term_cache` it
// memoized into, and the `KbId` / `KnowledgeBase::id` stamp that existed only to
// keep a memoized `TermId` from being read against the wrong store. This is the
// only surviving mention IN CODE (`docs/proposals/048-conditional-effects.md` also
// referenced the WI-471 caching and has been corrected to stop prescribing it): WI-471 built the cache, WI-472 keyed
// value-fact dedup off it, WI-473 was filed to drain the term-store `+1` it
// pinned but could never release, and WI-815 removed the need for all three by
// making the one caller (`KnowledgeBase::value_fact_dedup_key`) key on a
// `GoalKey` fingerprint instead — see that function, and
// `docs/design/value-facts-carrier-agnostic-resolver.md` §Delivered.

/// WI-246: reify an occurrence to a hash-consed `TermId` — the reverse of
/// [`materialize_from_handle`] — where the caller's occurrence HAS a term form by
/// construction: the specializer's skeletons, a constructor spine over fresh variables it
/// builds itself (`body_specialize`), and the annotation the typer reads, through
/// [`pattern_annotation_term`]. One without is a panic in every build, naming it
/// (WI-20261221-0H36M), where a release build reified it to `⊥` and a debug build
/// asserted. A caller that reads a value a PROGRAM writes — a goal's argument, an effect's
/// guard — asks [`try_occurrence_to_term`] and answers `None` in its own channel.
pub fn occurrence_to_term(kb: &mut KnowledgeBase, occ: &Rc<NodeOccurrence>) -> TermId {
    try_occurrence_to_term(kb, occ).unwrap_or_else(|| {
        panic!(
            "occurrence_to_term: an occurrence with no term form ({:?}) reached a caller \
             whose producer gives it one",
            occ.as_expr().map(std::mem::discriminant),
        )
    })
}

/// The term of a pattern's annotation (`let p: T`, a binder's `(x: T)`) as the typer reads
/// it ([`pattern_annotation_value`]), which has one. The slot's two producers lower a
/// written type and `expect` its term (`Loader::lower_pattern_annotation`,
/// [`value_to_pattern_annotation`]); a macro builds no pattern — its one builder is
/// `make_apply`, over occurrences it was given, each with its annotation as loaded, and a
/// macro's reflect `Expr` value is not spliced (`simp_rewrite::try_expand_macro`, proposal
/// 043.1's open question — a conversion of one owes this slot a term form); and σ does not
/// splice a value into one the typer reads: MEASURED
/// 2026-12-22, the grammar refuses a rule variable written as an annotation
/// (`lambda (y: ?v) -> y`, `let y: ?v = 1` in a `@[simp]` rule's right side), and an `if` or
/// a `lambda` in a written type; a sort's `T` written there (`rule wrap(?x) <=>
/// apply1(lambda (y: T) -> y, ?x) @[simp]` in `sort Box[T]`) is not in σ's domain, and the
/// rule fired at a `lambda` argument loads clean; and what the typer binds an annotation's
/// type parameters to is a type (`let y: T = x` at a `lambda` argument loads clean). One
/// without is a panic in every build, naming it (WI-20261221-0H36M), where a
/// release build typed the binder at `⊥` and a debug build asserted. The reifier,
/// [`pattern_to_term`], answers `None` for one instead, as [`try_occurrence_to_term`]
/// promises for any occurrence.
fn pattern_annotation_term(kb: &mut KnowledgeBase, ann: &Rc<NodeOccurrence>) -> TermId {
    try_occurrence_to_term(kb, ann).unwrap_or_else(|| {
        panic!(
            "a pattern's annotation has no term form ({:?}); both its producers lower a \
             written type and expect one",
            ann.as_expr().map(std::mem::discriminant),
        )
    })
}

/// WI-297: total variant of [`occurrence_to_term`] — returns `None` for a
/// child-bearing control-flow form (`If`/`Let`/`Match`/`Lambda`/`HoApply`/…)
/// instead of asserting. `Bottom`/absent reify to `⊥` (`Some`). Used by
/// `occurrence_term`'s arg reification, where a reflection pattern of such a
/// form is simply not yet supported (no match) rather than a bug.
///
/// WI-298: a `NodeKind::Pattern` occurrence reifies via `pattern_to_term`
/// to its reflect-Term shape (var_pattern / wildcard / literal_pattern /
/// constructor_pattern / tuple_pattern); the latter recursively converts
/// nested Expr-kind type-annotation children via `occurrence_to_term`,
/// so a var inside a Pattern's annotation lands as `Term::Var`. Without
/// this route a Pattern child reached as a sub-occurrence would have
/// fallen to the `None => kb.alloc(Term::Bottom)` arm below — silently
/// reifying to ⊥ instead of the reflect-Pattern shape callers expect.
/// (Note: `pattern_to_term` resolves `anthill.reflect.Pattern.*` symbols,
/// so this path requires a prelude-loaded KB; the existing in-tree
/// callers — `occurrence_term` builtins in resolve.rs and the typer —
/// always run on such a KB.)
///
/// **DO NOT "FINISH" THE `None` ARMS** (the args-bearing `DotApply`, `Match` /
/// `If` / `Let` / `Lambda`, the `*Within` family). NOTE `SetLit` / `TupleLit` are
/// NOT among them — an earlier draft of this list copied them across from
/// `occ_head`'s `Opaque` table, which answers a DIFFERENT question; WI-559 gave
/// both real reifier arms ~110 lines below, and it is only their VIEW that is
/// still opaque (WI-1014). Each
/// `None` is the back-pressure that keeps a CONSUMER carrier-neutral; widening
/// the reifier relieves it and re-entrenches the conversion the standing reify
/// audit is removing. Every step of that audit — WI-348, WI-482, WI-621, WI-678,
/// WI-692, and WI-815, which deleted this function's memoizing `cached_term`
/// wrapper — removed a CALLER instead. A consumer that wants structural identity
/// wants `term_view::goal_fingerprint`, which reads any carrier and allocates
/// nothing; this function is for genuine `TermId` demands only.
pub fn try_occurrence_to_term(kb: &mut KnowledgeBase, occ: &Rc<NodeOccurrence>) -> Option<TermId> {
    if let NodeKind::Pattern { .. } = &occ.kind {
        return pattern_to_term(kb, occ);
    }
    // WI-390: a Type / EffectExpr occurrence lowers faithfully to its hash-consed
    // term twin (mirroring the `make_*_type` builders), so a denoted-bearing type
    // round-trips through the term store instead of the former `None`→⊥ loss.
    // (A denoted's value is a qualified `Expr::Ref` — a globally-unique
    // Param/Field/CallbackParam place — which lowers to a bare `Term::Ref`, correct
    // because the qualified symbol IS the binding-site identity. A genuinely-local
    // `Expr::VarRef` (an unqualified lambda/`let` binder; no producer mints one in a
    // denoted today) is the deferred case: it would need `make_positioned` with a
    // resolved `pos`, so a bare `VarRef` reaching here stays a non-goal `None`.)
    // A type with a part that has no term form — a value in it that is an `if`, a
    // lambda — has none either, and is `None` ([`type_node_to_term`]).
    if let Some(tn) = occ.as_type() {
        return type_node_to_term(kb, tn);
    }
    if let Some(en) = occ.as_effect_expr() {
        return effect_node_to_term(kb, en);
    }
    Some(match occ.as_expr() {
        Some(Expr::Var(v)) => kb.alloc(Term::Var(*v)),
        Some(Expr::Const(lit)) => kb.alloc(Term::Const(lit.clone())),
        Some(Expr::Ref(s)) => kb.alloc(Term::Ref(*s)),
        Some(Expr::Ident(s)) => kb.alloc(Term::Ident(*s)),
        // WI-1013: a CALL-SITE TYPE-ARGUMENT bracket lowers to ONE extra named arg
        // under `type_args`, so the twin carries what the view now presents (WI-425).
        // Byte-identical to `occ_build_fn` when the channel is empty.
        Some(Expr::Apply {
            functor,
            pos_args,
            named_args,
            type_args,
            // WI-20260829-W6JH0 — the form-(3) receiver type is NOT carried into the
            // term twin, and that is the same call [`Expr::TypeValue`]'s doc makes for
            // itself one variant down: the twin is the RUNTIME / matching shape, and
            // proposal 035 §"Runtime: type erasure" says a Map's K and V "do not need
            // to be observable at runtime — heterogeneity only matters to the type
            // checker". Carrying it would give `Map[K = Bool].empty()` a different
            // discrimination key from `Map.empty()` for a distinction no resolver step
            // can act on. Operation bodies are stored as occurrences, so a typed body
            // never round-trips through a `Term` and back to lose it.
            recv_type: _,
        }) => {
            return occ_build_apply(kb, *functor, pos_args, named_args, type_args);
        }
        // Proposal 055 — a classified nominal type value's term twin. The APPLIED face
        // is the `apply(fn: Ref(S), args: […])` its `Expr::Apply` built (no `type_args`
        // channel — a type application's bracket IS its argument list). The BARE face is
        // `Ref(S)`, which is the WI-592 rule one arm down applied to the case that arm
        // could not name: a `var_ref` whose name is a CONSTRUCTOR lowers to a bare `Ref`
        // because a constructor is a closed datum the resolver must be able to DECIDE
        // rather than flounder on, and a SORT is a closed datum by the identical
        // argument. The classification is what makes that safe to say here — the arm
        // below has to ask `is_constructor_symbol`; this one is already told.
        //
        // IT IS ALSO THE ONLY SHAPE THAT AGREES WITH THE OTHER TWO PRODUCERS of this
        // node's term. Eval's `Expr::TypeValue` arm delivers `Term::Ref(head)` and
        // `resolve::anf_flatten`'s bare arm emits `Expr::Ref(head)`; an unconditional
        // `make_var_ref_term` here would disagree with both. MEASURED (found by
        // /code-review): a bare name reaches the classification down TWO routes — as an
        // `Expr::Ident`/`VarRef` (whose old twin was `var_ref(name: Ref(S))`) and, for a
        // bracket ARGUMENT, as an `Expr::Ref` (whose old twin was `Ref(S)`) — so no
        // single unconditional answer preserves both, and `Cell[V = Int64]` was lowering
        // to `Cell(V: var_ref(name: Ref(Int64)))` where it used to lower to
        // `Cell(V: Ref(Int64))`. `Ref` is the face proposal 055 §7 names, the face eval
        // produces, and the one that does not make a decidable argument flounder.
        Some(Expr::TypeValue {
            head,
            pos_args,
            named_args,
        }) => {
            if pos_args.is_empty() && named_args.is_empty() {
                kb.alloc(Term::Ref(*head))
            } else {
                return occ_build_fn(kb, *head, pos_args, named_args);
            }
        }
        // A constructor lowers to the canonical entity form, as the view presents it —
        // see [`canonical_ctor_args`].
        Some(Expr::Constructor {
            name,
            pos_args,
            named_args,
            ..
        }) => {
            return match canonical_ctor_args(kb, *name, pos_args, named_args) {
                Some(slots) => {
                    let mut named: smallvec::SmallVec<[(Symbol, TermId); 2]> =
                        smallvec::SmallVec::new();
                    for (field, child) in slots {
                        named.push((field, try_occurrence_to_term(kb, child)?));
                    }
                    Some(kb.alloc(Term::Fn {
                        functor: *name,
                        pos_args: smallvec::SmallVec::new(),
                        named_args: named,
                    }))
                }
                None => occ_build_fn(kb, *name, pos_args, named_args),
            };
        }
        // WI-1045's third carrier, back to the first: a dictionary node lowers to the term
        // `visit_fn` read it from, as the view presents it — positional sub-dictionaries, `impl`,
        // a tuple's `labels` and an application's `at`, in the value's key order. A goal holding
        // a pair `term_ser` read (`Instance(Dictionary(impl: Car), car(n: 1))`) is written so in
        // a proof (WI-20261129-AAGB8); it had no term form.
        Some(Expr::Dictionary {
            impl_sort,
            subs,
            labels,
            at,
            ops,
        }) => {
            use super::term_view::{dictionary_at_key, dictionary_labels_key, dictionary_ops_key, dictionary_view_syms};
            // A knowledge base that never loaded `Dictionary` builds none: no term form.
            let (functor, impl_key) = dictionary_view_syms(kb)?;
            let mut pos: smallvec::SmallVec<[TermId; 4]> = smallvec::SmallVec::new();
            for sub in subs {
                pos.push(try_occurrence_to_term(kb, sub)?);
            }
            let mut named: smallvec::SmallVec<[(Symbol, TermId); 2]> = smallvec::SmallVec::new();
            named.push((impl_key, kb.alloc(Term::Ref(*impl_sort))));
            if let Some(labels) = labels {
                let value = crate::eval::dictionary::labels_value(labels);
                named.push((dictionary_labels_key(kb)?, value_to_term(kb, &value).ok()?));
            }
            if let Some(at) = at {
                named.push((dictionary_at_key(kb)?, *at));
            }
            if !ops.is_empty() {
                named.push((dictionary_ops_key(kb)?, value_to_term(kb, ops.as_value()).ok()?));
            }
            kb.canonicalize_record_named_args(functor, &mut named);
            kb.alloc(Term::Fn {
                functor,
                pos_args: pos,
                named_args: named,
            })
        }
        Some(Expr::Instantiation {
            name,
            pos_args,
            named_args,
        }) => {
            return occ_build_fn(kb, *name, pos_args, named_args);
        }
        // WI-302 (WI-390 lossless lowering): a value FIELD-PATH (`c.contents`,
        // the carried value of a compound `denoted`) lowers to its `dot_apply`
        // term twin — `dot_apply(receiver, name, args: nil)` — built BYTE-IDENTICAL
        // to the loader's `LoadBuildFrame::DotApply` (same functor, same
        // `[receiver, name, args]` key order, same nullary-`nil` args list), so the
        // WI-425 occurrence↔term isomorphism holds and a compound-denoted-bearing
        // type round-trips through the term store instead of asserting to `⊥`. Only
        // the ARG-LESS field access is minted in a denoted; an args-bearing dot CALL
        // stays a non-goal `None` (reified by the `_` arm — not minted here).
        Some(Expr::DotApply {
            receiver,
            name,
            pos_args,
            named_args,
            type_args,
        }) if pos_args.is_empty() && named_args.is_empty() && type_args.is_empty() => {
            let recv = try_occurrence_to_term(kb, receiver)?;
            let dot_apply = kb.resolve_symbol(dt::qualified(dt::DOT_APPLY));
            let name_ref = kb.alloc(Term::Ref(*name));
            let args_nil = kb.build_list(&[]);
            let (k_receiver, k_name, k_args) =
                (kb.intern("receiver"), kb.intern("name"), kb.intern("args"));
            kb.alloc(Term::Fn {
                functor: dot_apply,
                pos_args: smallvec::SmallVec::new(),
                named_args: smallvec::SmallVec::from_slice(&[
                    (k_receiver, recv),
                    (k_name, name_ref),
                    (k_args, args_nil),
                ]),
            })
        }
        // WI-537: a `var_ref(name)` lowers to its reflect term twin
        // `Fn{Expr.var_ref, name: Ref(name)}` — the inverse of `build_expr_leaf`,
        // byte-identical to its `TermView` view (`occ_head` reads VarRef as
        // `Functor{var_ref}` with the same `name: Ref` child). So a Γ goal/fact
        // over a binder round-trips through the term store instead of the former
        // non-goal `None` — which
        // tripped this function's debug_assert and reified the binder to ⊥.
        // WI-592: a `var_ref` whose `name` is a CONSTRUCTOR is not a binder
        // variable — it is a ground datum, so it lowers to a bare `Ref(name)`.
        // Op-body lowering wraps EVERY bare identifier — params AND nullary
        // constructors (`risky(Green)`) — as `var_ref` (`load_var_ref`), and the
        // Γ floundering gate (`value_has_open_world_ref`) treats every `var_ref`
        // as an open-world variable; so a guarded-effect guard / precondition
        // over a constructor ARGUMENT (`{ Boom :- eq(c, Red) }` at `risky(Green)`)
        // would flounder instead of being DECIDED (resolve.rs: a constructor "is
        // a closed datum … must still be able to DECIDE, not flounder"). Telling
        // the two apart at this goal-lowering boundary keeps the carried
        // OCCURRENCE a `var_ref` (so the typer's `ArgPlaces::vars` re-key still
        // sees the binder shape, WI-459/WI-481) while the lowered GOAL TERM is the
        // decidable `Ref` the resolver needs. A genuine binder stays `var_ref`
        // (flounder is the sound default for a runtime-unknown). `Const` is
        // deliberately NOT included: a const NAMES a value, so a structural
        // `Ref(const)` comparison without folding would be unsound — it stays
        // `var_ref` (conservatively kept).
        // WI-756: this arm is why a goal MUST cross this boundary before the
        // resolver sees it. `typing::in_body_proof_goal` was added to make
        // WI-538's `conclude P` do so — without it, `conclude eq(Red, Red)` never
        // discharged, the constructors having stayed open-world `var_ref`s. See
        // `occurrence_has_var_ref`'s note for why the gate is not the fix site.
        Some(Expr::VarRef { name }) if kb.is_constructor_symbol(*name) => {
            kb.alloc(Term::Ref(*name))
        }
        Some(Expr::VarRef { name }) => kb.make_var_ref_term(*name),
        // WI-027: a list literal `[…]` reifies to its `ListLiteral(…)` term twin
        // — the inverse of the `"ListLiteral" => Expr::ListLit` occurrence build —
        // so a goal (or a `forall ?x in […]` quantifier) carrying a
        // non-desugared list literal round-trips through the term store instead
        // of asserting to ⊥. Pure data, legitimately hash-consable.
        Some(Expr::ListLit(elems)) => {
            let functor = kb.resolve_symbol(dt::qualified(dt::LIST_LITERAL));
            return occ_build_fn(kb, functor, elems, &[]);
        }
        // WI-559: a set literal `{…}` reifies to its `SetLiteral(…)` term twin
        // (elements in `pos_args`, like `ListLiteral`) — the inverse of the
        // `"SetLiteral" => Expr::SetLit` occurrence build. Without this arm a
        // set literal reaching reify fell to the `_ => None` non-goal arm and
        // hit `occurrence_to_term`'s debug_assert / silent ⊥.
        Some(Expr::SetLit(elems)) => {
            let functor = kb.resolve_symbol(dt::qualified(dt::SET_LITERAL));
            return occ_build_fn(kb, functor, elems, &[]);
        }
        // WI-559: a tuple literal `(…)` reifies to its `TupleLiteral(…)` term
        // twin — elements ride in `named_args` (positional → `_1`/`_2` labels),
        // the inverse of the `"TupleLiteral" => Expr::TupleLit` build. Same
        // motivation as `SetLit` above.
        //
        // WI-1014 follow-up: THE COMMENT WAS RIGHT AND THE CODE WAS NOT. It
        // passed `positional` through as POSITIONAL args, while the parser
        // (`parse/convert.rs`, `BuildFrame::TupleLiteral`) labels every
        // positional `_N` and emits `pos_args: []` — which is what the SPEC
        // requires: `docs/kernel-language.md` §Tuple sorts, "Positional syntax is
        // sugar for auto-generated names `_1`, `_2`, …", "one-based and
        // canonical", and "Tuple literals are represented as `TupleLiteral(...)`
        // terms with named args". THE SPEC SAID SO ALL ALONG; this arm was
        // written by reading sibling CODE instead, which is how it disagreed with
        // every other producer. So one source produced two
        // different terms depending on which path built it, the cross-carrier
        // disagreement WI-425 calls a wrong answer. The parser and the spec agree
        // with each other, so this side moves.
        //
        // Labels minted through `intern::positional_label` — WI-790 owns the
        // `_N` convention and a local `format!` is how the two spellings drift.
        // Order mirrors the parser exactly: declared `named` first, then the
        // labelled positionals. (The parser REFUSES a mix, so in practice one of
        // the two lists is empty and this is just source order — which is the
        // tuple's identity, WI-788.)
        Some(Expr::TupleLit { positional, named }) => {
            let functor = kb.resolve_symbol(dt::qualified(dt::TUPLE_LITERAL));
            let mut all: Vec<(Symbol, Rc<NodeOccurrence>)> = named.clone();
            for (i, child) in positional.iter().enumerate() {
                let label = kb.intern(&crate::intern::positional_label(i));
                all.push((label, Rc::clone(child)));
            }
            return occ_build_fn(kb, functor, &[], &all);
        }
        // WI-20260910-FDPJ8 — A WOVEN CALL HAS A TERM TWIN, and until this ticket it
        // fell to the `_ => return None` below as a "child-bearing / non-goal form".
        //
        // THE HEAD AND THE TWIN LAND TOGETHER, deliberately. `term_view` now heads an
        // `Expr::ApplyWithin` as `Functor{apply_within, 0, 3|4}` instead of `Opaque`;
        // a head with no twin here would not be agreement, only a DIFFERENT
        // disagreement — the view announcing children that `occurrence_to_term`
        // answers `Bottom` for, which is the partial-twin shape WI-815 hardened
        // `fingerprint_into` against.
        //
        // THE SHAPE IS THE ENTITY'S, not this function's invention: `entity
        // apply_within(fn: Symbol, args: List[ApplyArg], requirements:
        // List[NodeOccurrence], type_args: Option[T = List[type_arg]])`. It is what
        // `record_apply_within_concrete` writes, what `visit_fn`'s `"apply_within"` arm
        // reads back, and what the view presents — one declaration, three producers.
        // Canonicalized through `canonicalize_record_named_args` for the same reason
        // that producer is: the declared order is the discrim tree's order.
        //
        // `type_args` OMITTED WHEN EMPTY, mirroring the view's conditional key and
        // `occ_build_apply`'s own "empty channel ⇒ IDENTICAL to `occ_build_fn`" rule —
        // so a bracket-less woven call keeps exactly the 3-key term its producer
        // writes today, and its `TermId` and discrim keying do not move.
        Some(Expr::ApplyWithin {
            functor,
            args,
            named_args,
            requirements,
            type_args,
        }) => {
            let aw = kb.resolve_symbol("anthill.reflect.Expr.apply_within");
            let fn_ref = kb.alloc(Term::Ref(*functor));
            let args_list = apply_arg_list_term(kb, args, named_args)?;
            let mut reqs: Vec<TermId> = Vec::with_capacity(requirements.len());
            for r in requirements {
                reqs.push(try_occurrence_to_term(kb, r)?);
            }
            let reqs_list = kb.build_list(&reqs);
            let (k_fn, k_args, k_reqs) = (
                kb.intern("fn"),
                kb.intern("args"),
                kb.intern("requirements"),
            );
            let mut named: smallvec::SmallVec<[(Symbol, TermId); 2]> =
                smallvec::SmallVec::from_slice(&[
                    (k_fn, fn_ref),
                    (k_args, args_list),
                    (k_reqs, reqs_list),
                ]);
            if !type_args.is_empty() {
                let list = type_args_list_term(kb, type_args)?;
                named.push((kb.intern("type_args"), list));
            }
            kb.canonicalize_record_named_args(aw, &mut named);
            kb.alloc(Term::Fn {
                functor: aw,
                pos_args: smallvec::SmallVec::new(),
                named_args: named,
            })
        }
        Some(Expr::Bottom) | None => kb.alloc(Term::Bottom),
        // A spliced value — the goal walk's carrier for an answer link's `Entity`
        // spine under another compound (`take(pair(?p, 1))` with `?p` linked to
        // `Box(v: ?f)`, WI-20260905-N20EZ) — lowers through the one value→term
        // boundary; a carrier with no term form is a non-goal `None` exactly as a
        // child-bearing form is. The goal readers that came here — the head match
        // (WI-20261023-W2JP7), `ho_apply` and the query lowerer (WI-20261030-BXMPK) —
        // carry a goal on its own carrier now; what asks needs a term (a type, a
        // simp RHS's stored encoding).
        Some(Expr::Spliced(v)) => {
            let v = v.clone();
            return value_to_term(kb, &v).ok();
        }
        // Child-bearing / non-goal form: no goal-term shape.
        _ => return None,
    })
}

/// WI-297: build a `cons(head:, tail:) | nil` list whose elements are the
/// given child occurrences — used by `sub_occurrences`. Only the spine is
/// constructed (as `Expr::Constructor` cons cells); the elements keep their
/// identity (the passed `Rc`s). Named args are stored canonically (sorted by
/// symbol index) to match the `Value`/discrim-tree invariant. `span` (the
/// parent's) is reused for the synthesized cells.
pub fn build_occurrence_cons_list(
    kb: &KnowledgeBase,
    items: Vec<Rc<NodeOccurrence>>,
    span: SourceSpan,
    nil_sym: Symbol,
    cons_sym: Symbol,
    head_sym: Symbol,
    tail_sym: Symbol,
) -> Rc<NodeOccurrence> {
    // Nullary `nil` follows the Ref convention (bare `nil` loads as
    // `Term::Ref`), so build it as an `Expr::Ref` leaf — not a 0-ary
    // `Constructor` (which would read as a `Functor` and miss a `nil` pattern).
    let mut list = NodeOccurrence::new_expr(Expr::Ref(nil_sym), span, None);
    for item in items.into_iter().rev() {
        // Canonical (declared `cons(head, tail)`) field order — the
        // order-sensitive discrim matcher requires it to align with the loaded
        // pattern (not interning order). See `KnowledgeBase::canonicalize_record_named_args`.
        let mut named = vec![(head_sym, item), (tail_sym, list)];
        kb.canonicalize_record_named_args(cons_sym, &mut named);
        list = NodeOccurrence::new_expr(
            Expr::Constructor {
                name: cons_sym,
                pos_args: Vec::new(),
                named_args: named,
                from_projection: false,
                recv_type: None,
                type_args: Vec::new(),
            },
            span,
            None,
        );
    }
    list
}

/// A constructor application in THE CANONICAL ENTITY FORM
/// (docs/design/entity-term-mapping.md §2): every argument named, in declaration order,
/// a positional one at the declared field no named argument took —
/// [`KnowledgeBase::positional_to_named_plan`], the rank rule every other producer of an
/// entity uses, then [`KnowledgeBase::canonicalize_record_named_args`].
///
/// AN OPERATION BODY'S NODE IS STORED AS WRITTEN — its arguments are evaluated in that
/// order and a code generator emits that spelling — and it is read as a TERM in the
/// canonical form: by the view ([`crate::kb::term_view`]'s `occ_*` readers) and by the
/// twin ([`try_occurrence_to_term`]), which present one shape. Read as written, `Box.mk(4)`
/// was `mk(4)` beside the `mk(v: ?v)` every pattern and every other carrier holds, and
/// `pair(b: 2, a: 7)` kept its keys in that order beside a `pair(a: ?a, b: ?b)`. The
/// shape is the identity (the discrimination key, which descends named keys in the order
/// given; the arity fail-fast of a unify; the hash-consed twin): a `@[simp]` equation
/// over `open(mk(v: ?v))` did not fire on `Box.open(Box.mk(4))`, and `requires
/// Pair.big(p)` was not provable at `need(Pair.pair(b: 2, a: 7))`, where the same calls
/// written named, in order, did and was. The evaluator canonicalizes the VALUE it builds
/// (`finish_constructor`); this is the same node before it is evaluated.
///
/// `None` where the written shape is the shape. With a positional argument: a functor
/// the plan skips (no declared field, a reflect form whose positional shape is its
/// encoding), and more positional arguments than unfilled fields, which the load refuses
/// where it is written. With none: named arguments already in declaration order, fewer
/// than two of them, and a functor with no field schema
/// ([`KnowledgeBase::named_out_of_declared_order`]). A named tuple's written order is its
/// identity, and the canonicalizer leaves it.
///
/// DERIVED AT THE READ, NOT KEPT ON THE NODE (WI-20261011-12VZB). A misordered named
/// list is told from a canonical one only by the field list, so the all-named case is a
/// lookup where the positional one reads `pos_args` for nothing. Measured before it was
/// taken, by counting the reads: the only reader the order reaches is the key list
/// (`occ_named_keys`) and the twin — the head counts and a child is found by name — and
/// that reader meets a constructor node of two or more named arguments 44 times in a
/// load of the standard library, 188 times with anthill-todo's sources, and not once
/// more under a resolution over thirty-element lists, whose cells are not this node (a
/// rule body's constructor is the loader's canonical application). A fact kept on the
/// node would be owed by every site that builds one, and wrong in silence at the site
/// that forgot.
pub(crate) fn canonical_ctor_args<'a>(
    kb: &KnowledgeBase,
    name: Symbol,
    pos_args: &'a [Rc<NodeOccurrence>],
    named_args: &'a [(Symbol, Rc<NodeOccurrence>)],
) -> Option<smallvec::SmallVec<[(Symbol, &'a Rc<NodeOccurrence>); 4]>> {
    let fields = if pos_args.is_empty() {
        if !kb.named_out_of_declared_order(name, named_args) {
            return None;
        }
        smallvec::SmallVec::new()
    } else {
        positional_ctor_fields(kb, name, pos_args.len(), named_args)?
    };
    let mut slots: smallvec::SmallVec<[(Symbol, &'a Rc<NodeOccurrence>); 4]> =
        named_args.iter().map(|(s, c)| (*s, c)).collect();
    slots.extend(fields.iter().copied().zip(pos_args.iter()));
    kb.canonicalize_record_named_args(name, &mut slots);
    Some(slots)
}

/// The declared fields a constructor application's `pos_count` positional arguments fill,
/// in argument order — the positional half of [`canonical_ctor_args`]' gate, and all
/// that the two readers which supply no child need of it: the head counts them, and the
/// positional reader answers nothing where there are any. Neither asks about the order
/// of the named arguments, which changes no count.
///
/// EVERY ARM OF THE PLAN IS NAMED. `Skip` is a functor whose written shape is its shape.
/// `OverArity` is a node the load refuses where it is written (`constructor 'pair' given
/// 3 positional argument(s) but has 2 unfilled field(s)` — measured, with no reader
/// here in the way). A reader has no error channel and may meet the node before that
/// refusal ends the load, so it presents it as written and the refusal is the one thing
/// said about it. The evaluator and the body unfold, which meet the same arm only on a
/// broken invariant, raise and assert.
pub(crate) fn positional_ctor_fields(
    kb: &KnowledgeBase,
    name: Symbol,
    pos_count: usize,
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Option<smallvec::SmallVec<[Symbol; 4]>> {
    if pos_count == 0 {
        return None;
    }
    let named_syms: smallvec::SmallVec<[Symbol; 2]> = named_args.iter().map(|(s, _)| *s).collect();
    match kb.positional_to_named_plan(name, &named_syms, pos_count) {
        crate::kb::resolve::PositionalPlan::Assign(fields) => Some(fields),
        crate::kb::resolve::PositionalPlan::Skip => None,
        crate::kb::resolve::PositionalPlan::OverArity { .. } => None,
    }
}

/// `None` when any CHILD is a non-goal form — the try contract is RECURSIVE
/// (WI-818 review). A guard σ maps a callee param to its whole argument
/// expression, which may carry a lambda (`head(map(xs, lambda (x: …) -> …))`);
/// converting children through the asserting [`occurrence_to_term`] tripped
/// its debug_assert (release: silently reified the child to ⊥) instead of
/// letting [`build_call_guard_sigma`] decline the arg and keep the guarded
/// effect conservatively.
fn occ_build_fn(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Option<TermId> {
    occ_build_fn_with(kb, functor, pos_args, named_args, None)
}

/// [`occ_build_fn`] with one already-lowered named arg APPENDED after the occurrence
/// children — the shape `Expr::Apply`'s type-args slot needs (WI-1013) and the only
/// thing that distinguishes its twin from a plain call's. Appended, not merged into a
/// canonical order, exactly as `occ_build_fn` stores its own named args verbatim.
fn occ_build_fn_with(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    extra: Option<(Symbol, TermId)>,
) -> Option<TermId> {
    let mut pos: smallvec::SmallVec<[TermId; 4]> = smallvec::SmallVec::new();
    for c in pos_args {
        pos.push(try_occurrence_to_term(kb, c)?);
    }
    let mut named: smallvec::SmallVec<[(Symbol, TermId); 2]> = smallvec::SmallVec::new();
    for (s, c) in named_args {
        named.push((*s, try_occurrence_to_term(kb, c)?));
    }
    named.extend(extra);
    Some(kb.alloc(Term::Fn {
        functor,
        pos_args: pos,
        named_args: named,
    }))
}

/// WI-1013: an `Expr::Apply`'s term twin — [`occ_build_fn`] plus, when the CALL-SITE
/// TYPE-ARGUMENT channel is non-empty, ONE extra named arg `type_args:
/// List[type_arg]`. That is the slot `reflect.anthill` declares and the loader's
/// `type_args_term_handle` already builds for the WRAPPED twin, reused here so the
/// DIRECT spelling carries the same information the occurrence does — the view
/// (`term_view::apply_type_args_child`) presents byte-identically what this builds,
/// which is the WI-425 isomorphism the fix turns on.
///
/// Empty channel ⇒ IDENTICAL to `occ_build_fn`, so every bracket-less call keeps its
/// existing `TermId` and its existing discrim keying.
///
/// `None` when a bound type is one of `value_to_term`'s honest residues (an opaque
/// runtime handle, `Unit`/`Tuple`) — the same recursive try-contract the arg children
/// already have. A partial twin would announce `named_arity` children and supply a ⊥,
/// which is the shape defect WI-815 hardened `fingerprint_into` against.
fn occ_build_apply(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    type_args: &[(Option<Symbol>, Value)],
) -> Option<TermId> {
    let slot = if type_args.is_empty() {
        None
    } else {
        let list = type_args_list_term(kb, type_args)?;
        // The RESOLVED `type_arg` constructor, not the interned name `type_args` — the
        // key must not be spellable as an argument label, or a call carrying both a
        // bracket and a `type_args:` argument (which WI-839 pinned as legal) would grow
        // two same-keyed children. `term_view::apply_type_args_key` is the other half
        // and must agree.
        Some((kb.resolve_symbol("anthill.reflect.type_arg"), list))
    };
    occ_build_fn_with(kb, functor, pos_args, named_args, slot)
}

/// WI-20260910-FDPJ8 — the `List[ApplyArg]` term for a call's ARGUMENTS: one
/// `ApplyArg(name: none() | some(value: Ref(k)), value: <arg>)` per argument,
/// positionals first in written order, then the named ones, on the prelude cons/nil
/// spine.
///
/// The term-side twin of `term_view::apply_arg_cell_list`, and the loader's
/// `mk_apply_arg` + `build_list` encoding written once more because that one is a
/// method on the loader's own symbol cache. `None` propagates from a child with no
/// goal-term shape, the same recursive try-contract [`occ_build_fn_with`] has.
fn apply_arg_list_term(
    kb: &mut KnowledgeBase,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Option<TermId> {
    let cell_sym = kb.resolve_symbol("anthill.reflect.ApplyArg");
    let (k_name, k_value) = (kb.intern("name"), kb.intern("value"));
    let mut cells: Vec<TermId> = Vec::with_capacity(pos_args.len() + named_args.len());
    for (label, child) in pos_args
        .iter()
        .map(|c| (None, c))
        .chain(named_args.iter().map(|(k, c)| (Some(*k), c)))
    {
        let name_term = match label {
            Some(k) => {
                let name_ref = kb.alloc(Term::Ref(k));
                crate::kb::load::build_some(kb, name_ref)
            }
            None => crate::kb::load::build_none(kb),
        };
        let value_term = try_occurrence_to_term(kb, child)?;
        cells.push(kb.alloc(Term::Fn {
            functor: cell_sym,
            pos_args: smallvec::SmallVec::new(),
            named_args: smallvec::SmallVec::from_slice(&[
                (k_name, name_term),
                (k_value, value_term),
            ]),
        }));
    }
    Some(kb.build_list(&cells))
}

/// WI-1013: the `List[type_arg]` term for a call's type-argument bindings — one
/// `type_arg(name: some(value: Ref(k)) | none(), value: <bound type>)` per entry, in
/// written order, on the prelude cons/nil spine. The same encoding
/// `type_args_term_handle` uses, minus its `Value::Node` omission: WI-390 made a
/// denoted-bearing value lowerable, so dropping one here would re-open the loss.
fn type_args_list_term(
    kb: &mut KnowledgeBase,
    entries: &[(Option<Symbol>, Value)],
) -> Option<TermId> {
    let type_arg_sym = kb.resolve_symbol("anthill.reflect.type_arg");
    let (k_name, k_value) = (kb.intern("name"), kb.intern("value"));
    let mut cells: Vec<TermId> = Vec::with_capacity(entries.len());
    for (param, bound) in entries {
        let name_term = match param {
            Some(p) => {
                let name_ref = kb.alloc(Term::Ref(*p));
                crate::kb::load::build_some(kb, name_ref)
            }
            None => crate::kb::load::build_none(kb),
        };
        let value_term = value_to_term(kb, bound).ok()?;
        cells.push(kb.alloc(Term::Fn {
            functor: type_arg_sym,
            pos_args: smallvec::SmallVec::new(),
            named_args: smallvec::SmallVec::from_slice(&[
                (k_name, name_term),
                (k_value, value_term),
            ]),
        }));
    }
    Some(kb.build_list(&cells))
}

// ── WI-390: faithful Value/occurrence → Term lowering ───────────

/// A [`TypeChild`] → `TermId`: a ground child passes through verbatim, a
/// poisoned (`denoted`-bearing) child lowers via [`try_occurrence_to_term`] — `None` for
/// one with no term form, which makes the type it is in have none.
fn type_child_to_term(kb: &mut KnowledgeBase, child: &TypeChild) -> Option<TermId> {
    match child {
        TypeChild::Interned(t) => Some(*t),
        TypeChild::Node(occ) => try_occurrence_to_term(kb, occ),
    }
}

/// WI-390: lower a `Type`-sort occurrence to its hash-consed term twin, mirroring
/// the `make_*_type` builders so a `value_to_term(occ)` is byte-identical to the
/// loader's ground build of the same type. Arrows reuse the *non*-canonicalizing
/// [`KnowledgeBase::make_arrow_from_effects_rows`] (the `effects` child is already
/// a canonical `effects_rows`; re-canonicalizing would change bytes).
///
/// `None` where a part of the type has no term form — a value in it that is an `if`, a
/// lambda, a closure — so [`value_to_term`] answers `Err` for the whole type and its caller
/// decides, rather than a `⊥` standing in that part.
fn type_node_to_term(kb: &mut KnowledgeBase, tn: &TypeNode) -> Option<TermId> {
    Some(match tn {
        // WI-20260904-02ERR: this function's whole job is "give me the hash-consed twin",
        // so interning here is the CALLER's request, not the leak the ticket removes.
        TypeNode::Var(v) => kb.alloc_or_find_var_term(*v),
        // The hash-consed twin is the type's: a term has no place for the written name.
        TypeNode::Aliased { stands_for, .. } | TypeNode::Defaulted { stands_for, .. } => {
            type_child_to_term(kb, stands_for)?
        }
        TypeNode::Denoted { value } => {
            let v = try_occurrence_to_term(kb, value)?;
            kb.make_denoted(v)
        }
        TypeNode::Parameterized { base, bindings } => {
            let base_t = type_child_to_term(kb, base)?;
            let mut binding_ts: Vec<(Symbol, TermId)> = Vec::with_capacity(bindings.len());
            for (s, c) in bindings {
                binding_ts.push((*s, type_child_to_term(kb, c)?));
            }
            kb.make_parameterized_type(base_t, &binding_ts)
        }
        TypeNode::EffectsRows { effects_expr } => {
            let e = type_child_to_term(kb, effects_expr)?;
            kb.make_effects_rows_type(e)
        }
        TypeNode::Arrow {
            param,
            result,
            effects,
            binders,
        } => {
            let p = type_child_to_term(kb, param)?;
            let r = type_child_to_term(kb, result)?;
            let e = type_child_to_term(kb, effects)?;
            // The arrow's own binders, the list of its places, cross to the term twin as-is,
            // so the two carriers stay structurally identical — `GoalKey` identity and
            // discrim keys both depend on that.
            let b = match binders {
                Some(b) => Some(value_to_term(kb, b).ok()?),
                None => None,
            };
            kb.make_arrow_from_effects_rows_binders(p, r, e, b)
        }
        TypeNode::ExprCarried { value, member } => {
            // A compound-receiver projection is ELIMINATED to a concrete type before
            // term-lowering, so this faithful twin (mirroring the single-ref
            // `make_expr_carried`) is rarely hit; it keeps the lowering total. The
            // receiver lowers via the shared child path; `member` is a ground
            // `Ref(sym)` by construction.
            let v = type_child_to_term(kb, value)?;
            let member_sym = match member {
                TypeChild::Interned(t) => match kb.get_term(*t) {
                    Term::Ref(s) => Some(*s),
                    _ => None,
                },
                TypeChild::Node(_) => None,
            };
            match member_sym {
                Some(s) => kb.make_expr_carried(v, s),
                None => {
                    // Non-Ref member — unreachable via `make_expr_carried_occ` (always a
                    // ground `Ref`). Rebuild the `ExprCarried` Fn faithfully (mirroring
                    // `make_expr_carried`'s shape) rather than silently dropping the
                    // member projection to `v` (loud-over-silent).
                    let m = type_child_to_term(kb, member)?;
                    let ec = kb.resolve_symbol("anthill.prelude.TypeExtractor.ExprCarried");
                    let vk = kb.intern("value");
                    let mk = kb.intern("member");
                    let mut named: smallvec::SmallVec<[(Symbol, TermId); 2]> =
                        smallvec::SmallVec::new();
                    named.push((vk, v));
                    named.push((mk, m));
                    // Canonicalize via the same funnel as `make_expr_carried` (WI-299) so this
                    // hand-built twin shares the declared-field-order layout — else the two
                    // would hash-cons to distinct `ExprCarried` TermIds for the same logical
                    // projection and the positional discrim matcher would silently miss.
                    kb.make_entity_term(ec, smallvec::SmallVec::new(), named)
                }
            }
        }
        TypeNode::NamedTuple { fields } => {
            // `fields` is a `Value`-carried `List[NamedTupleElement]` (structurally
            // the same list `make_named_tuple_type` builds), so lower it via
            // `value_to_term` and wrap in the `NamedTuple` functor.
            let fields_t = value_to_term(kb, fields).ok()?;
            let nt_sym = kb.resolve_symbol("anthill.prelude.TypeExtractor.NamedTuple");
            let fields_key = kb.intern("fields");
            let mut named_args: smallvec::SmallVec<[(Symbol, TermId); 2]> =
                smallvec::SmallVec::new();
            named_args.push((fields_key, fields_t));
            kb.alloc(Term::Fn {
                functor: nt_sym,
                pos_args: smallvec::SmallVec::new(),
                named_args,
            })
        }
        // WI-1083 — a faithful twin, built the way the `NamedTuple` arm above builds
        // its own, so a materializing consumer (`occurrence_to_term`) gets the ∀ and
        // not a silently unwrapped body. There is NO `make_poly_type` term builder to
        // mirror, deliberately: a PolyType always rides the occurrence carrier (its
        // body is an arrow, which `make_arrow_value` mints as a `Value::Node`
        // unconditionally), so this lowering is the only place the term shape exists
        // and canonicalization has nothing to agree with.
        TypeNode::PolyType {
            binders,
            context,
            body,
        } => {
            let binders_t = value_to_term(kb, binders).ok()?;
            let context_t = value_to_term(kb, context).ok()?;
            let body_t = type_child_to_term(kb, body)?;
            let pt_sym = kb.resolve_symbol("anthill.prelude.TypeExtractor.PolyType");
            let binders_key = kb.intern("binders");
            let context_key = kb.intern("context");
            let body_key = kb.intern("body");
            let mut named: smallvec::SmallVec<[(Symbol, TermId); 2]> = smallvec::SmallVec::new();
            named.push((binders_key, binders_t));
            named.push((context_key, context_t));
            named.push((body_key, body_t));
            // Through the same declared-field-order funnel the `ExprCarried` fallback
            // above uses (WI-299), so the two spellings of one type hash-cons alike.
            kb.make_entity_term(pt_sym, smallvec::SmallVec::new(), named)
        }
    })
}

/// WI-390: lower an `EffectExpression`-sort occurrence to its term twin, mirroring
/// the `make_effect_expression_*` builders. `None` where a part has no term form, as
/// [`type_node_to_term`].
fn effect_node_to_term(kb: &mut KnowledgeBase, en: &EffectExprNode) -> Option<TermId> {
    Some(match en {
        EffectExprNode::Merge { left, right } => {
            let l = type_child_to_term(kb, left)?;
            let r = type_child_to_term(kb, right)?;
            kb.make_effect_expression_merge(l, r)
        }
        EffectExprNode::Present { label } => {
            let l = type_child_to_term(kb, label)?;
            kb.make_effect_expression_present(l)
        }
        EffectExprNode::Guarded { label, guard } => {
            let l = type_child_to_term(kb, label)?;
            // `guard` is a `Value`-carried `List[reflect.Term]`; lowered through the
            // `value_to_term` boundary, as `NamedTuple`'s `fields`.
            let guard_t = value_to_term(kb, guard).ok()?;
            kb.make_effect_expression_guarded(l, guard_t)
        }
        EffectExprNode::Absent { label } => {
            let l = type_child_to_term(kb, label)?;
            kb.make_effect_expression_absent(l)
        }
        EffectExprNode::Open { tail } => {
            let t = type_child_to_term(kb, tail)?;
            kb.make_effect_expression_open(t)
        }
        EffectExprNode::EmptyRow => kb.make_effect_expression_empty_row(),
    })
}

/// WI-819 — lower a type `Value` into the `Expr`-kind occurrence a pattern's
/// `type_ann` slot holds. THE producer side of the one annotation channel: both
/// `let p: T = …` and a WI-517 binder `(x: T)` arrive here.
///
/// ALWAYS `Expr`-kind, including for a `denoted`-bearing type, and that is a
/// REQUIREMENT rather than a convenience. The slot is an ordinary occurrence
/// child, so the DeBruijn / σ / var-collect walkers reach it through the generic
/// occurrence walk — and that walk is `Type`-BLIND: `node_to_debruijn` closes
/// vars inside a `Type`-kind node via `rewrite_type_occurrence`, while
/// `collect_occurrence_global_vars_ordered` asserts on one and collects nothing.
/// A `Type`-kind occurrence here therefore breaks collect/close lockstep — a
/// stray `Global` left in a stored rule body, and an undercounted arity.
/// MEASURED: `wi819_annotation_is_expr_kind_so_collect_and_close_agree` fails on
/// exactly that when the carrier is passed through instead of lowered.
///
/// An earlier cut of WI-819 DID pass `Value::Node` through, to keep a compound
/// type projection (`s.cell.T`) on the carrier `eliminate_type_projections`
/// routed to the compound-receiver resolver. That was fixing the wrong end: the
/// elimination is one carrier-neutral walk (WI-20260929-0RP29) that resolves every
/// receiver through the same resolver, so both carriers give the same answer and the
/// annotation no longer has to carry a shape merely to be understood downstream.
///
/// [`value_to_term`] is the total `Value → Term` boundary (WI-390 — a
/// `denoted`-bearing type lowers losslessly through `occurrence_to_term`), and
/// `expr_leaf_occ` is the inverse `term_to_param_occurrence` has always
/// used to read a binder's annotation back.
///
/// An annotation is a type written at a `let` or a binder, or one the typer read a
/// projection of it to; a value in a written type is a literal, a name or a field path,
/// each of which has a term form. One that has none is a defect of the reader that built
/// it, and panics here, naming it.
pub fn value_to_pattern_annotation(
    kb: &mut KnowledgeBase,
    v: &Value,
    span: SourceSpan,
) -> Rc<NodeOccurrence> {
    let tid = value_to_term(kb, v).expect("a pattern annotation is a type, which has a term");
    expr_leaf_occ(kb, &Src::Term(tid), span)
}

/// WI-819 — rebuild a pattern occurrence from its SUB-PATTERNS plus an explicit
/// annotation. The one owner of the "annotation is the LAST child" layout, so no
/// caller has to reproduce it.
///
/// `new_ann` is what the rebuilt occurrence carries, independent of what `occ`
/// carried: [`with_pattern_annotation`] passes a replacement,
/// [`reassemble_pattern_subpatterns`] passes `occ`'s own. Taking it explicitly is
/// what removes the precondition an earlier cut relied on — that one wrote
/// `children[0] = ann` over a list it assumed already had an annotation slot,
/// which in RELEASE (the `debug_assert` being the only guard) silently shifted
/// every sub-pattern by one and dropped the last, on any unannotated pattern.
fn rebuild_pattern_with(
    occ: &Rc<NodeOccurrence>,
    new_subpatterns: &[Rc<NodeOccurrence>],
    new_ann: Option<Rc<NodeOccurrence>>,
) -> Rc<NodeOccurrence> {
    let NodeKind::Pattern { pattern, type_ann } = &occ.kind else {
        return Rc::clone(occ);
    };
    debug_assert_eq!(
        new_subpatterns.len(),
        {
            let mut n = 0;
            for_each_subpattern(pattern, |_| n += 1);
            n
        },
        "rebuild_pattern_with: sub-pattern count must match the pattern's own"
    );
    let mut children: Vec<Rc<NodeOccurrence>> =
        Vec::with_capacity(new_subpatterns.len() + usize::from(new_ann.is_some()));
    children.extend(new_subpatterns.iter().cloned());
    // The annotation goes LAST, mirroring `for_each_pattern_child`. When the
    // annotation is being ADDED or REMOVED, `reassemble_pattern`'s own
    // "reuse when nothing moved" scan cannot apply (the child COUNT changed), so
    // that case rebuilds unconditionally below.
    let ann_changed = match (type_ann, &new_ann) {
        (Some(a), Some(b)) => !Rc::ptr_eq(a, b),
        (None, None) => false,
        _ => true,
    };
    if let Some(a) = &new_ann {
        children.push(Rc::clone(a));
    }
    if !ann_changed {
        return reassemble_pattern(occ, &children);
    }
    // Count changed or the annotation was replaced: rebuild through
    // `reassemble_pattern` on a child list that DOES match the current
    // enumeration, then swap the annotation in. `reassemble_pattern` rebuilds the
    // variant (it cannot reuse `occ`, since a rebuilt occurrence is required to
    // carry the new annotation), so this is one allocation either way.
    let mut cur: Vec<Rc<NodeOccurrence>> = new_subpatterns.to_vec();
    if let Some(a) = type_ann {
        cur.push(Rc::clone(a));
    }
    let rebuilt = reassemble_pattern(occ, &cur);
    let NodeKind::Pattern { pattern: p, .. } = &rebuilt.kind else {
        return rebuilt;
    };
    let mut subs: Vec<Rc<NodeOccurrence>> = Vec::new();
    for_each_subpattern(p, |c| subs.push(Rc::clone(c)));
    let mut children2: Vec<Rc<NodeOccurrence>> = subs;
    if let Some(a) = &new_ann {
        children2.push(Rc::clone(a));
    }
    reassemble_pattern_forcing(&rebuilt, &children2, new_ann)
}

/// Rebuild `occ`'s variant from `children` (sub-patterns, annotation last) with
/// `new_ann` as the annotation, WITHOUT the reuse-when-unmoved shortcut — used
/// when the annotation itself changed, which that shortcut cannot detect.
fn reassemble_pattern_forcing(
    occ: &Rc<NodeOccurrence>,
    children: &[Rc<NodeOccurrence>],
    new_ann: Option<Rc<NodeOccurrence>>,
) -> Rc<NodeOccurrence> {
    let NodeKind::Pattern { pattern: pat, .. } = &occ.kind else {
        return Rc::clone(occ);
    };
    let mut idx = 0;
    let mut take = || {
        let c = Rc::clone(&children[idx]);
        idx += 1;
        c
    };
    let new_pat = match pat {
        Pattern::Var { name } => Pattern::Var { name: *name },
        Pattern::Wildcard => Pattern::Wildcard,
        Pattern::Literal { value } => Pattern::Literal {
            value: value.clone(),
        },
        Pattern::Constructor {
            name,
            pos_args,
            named_args,
        } => {
            let pos: Vec<Rc<NodeOccurrence>> = pos_args.iter().map(|_| take()).collect();
            let named: Vec<(Symbol, Rc<NodeOccurrence>)> =
                named_args.iter().map(|(s, _)| (*s, take())).collect();
            Pattern::Constructor {
                name: *name,
                pos_args: pos,
                named_args: named,
            }
        }
        Pattern::Tuple { positional, labels } => {
            let pos: Vec<Rc<NodeOccurrence>> = positional.iter().map(|_| take()).collect();
            Pattern::Tuple {
                positional: pos,
                labels: labels.clone(),
            }
        }
    };
    NodeOccurrence::new_pattern_annotated(new_pat, new_ann, occ.span, occ.owner)
}

/// WI-819 — rebuild a pattern occurrence with a REPLACED `: T` annotation,
/// leaving its sub-patterns (and their own annotations) untouched.
///
/// Exists for the typer's `let` arm, which rewrites the annotation before
/// binding: WI-399 discharges an expression-carried projection (`let k: s.T`
/// ⟹ `String`) and WI-400 canonicalizes the projection's receiver through the
/// env's let-aliases. The REWRITTEN type is what the binder must be bound at,
/// and — since WI-819 — the binder reads its type from this very slot, so
/// leaving the raw `s.T` here makes WI-794's binder-annotation check compare the
/// eliminated context type against the un-eliminated annotation and report a
/// contradiction between a type and itself.
pub fn with_pattern_annotation(
    occ: &Rc<NodeOccurrence>,
    ann: Rc<NodeOccurrence>,
) -> Rc<NodeOccurrence> {
    let NodeKind::Pattern { pattern, .. } = &occ.kind else {
        return Rc::clone(occ);
    };
    let mut subs: Vec<Rc<NodeOccurrence>> = Vec::new();
    for_each_subpattern(pattern, |c| subs.push(Rc::clone(c)));
    rebuild_pattern_with(occ, &subs, Some(ann))
}

/// WI-819: [`reassemble_pattern`] for a caller that rebuilt only the SUB-PATTERN
/// children, carrying `occ`'s own annotation across unchanged.
///
/// The typer's `bind_and_label_pattern` rebinds sub-patterns and never touches
/// the annotation, so this is its shape.
pub fn reassemble_pattern_subpatterns(
    occ: &Rc<NodeOccurrence>,
    new_subpatterns: &[Rc<NodeOccurrence>],
) -> Rc<NodeOccurrence> {
    let ann = occ.pattern_type_ann().map(Rc::clone);
    rebuild_pattern_with(occ, new_subpatterns, ann)
}

/// WI-819 — read a pattern occurrence's `type_ann` back as the type `Value` the
/// typer consumes. The inverse of [`value_to_pattern_annotation`], carrier for
/// carrier; the ONE reader, replacing the split between
/// `Expr::Let.type_annotation` (already a `Value`) and the binder channel's
/// `occurrence_to_term` re-grounding.
///
/// `None` for an annotation that names a sort the loader could not resolve: that name was
/// refused where it was written, and the binder is read as unannotated. Read, the annotation
/// was refused again by every check that compared it (`expected Relation[…], got
/// Relation[…]` under a missing import), and every use of the binder after it.
pub fn pattern_annotation_value(kb: &mut KnowledgeBase, ann: &Rc<NodeOccurrence>) -> Option<Value> {
    // A type its author wrote through a type alias is carried whole, name and all
    // ([`written_pattern_annotation`]).
    let written = match ann.as_expr() {
        Some(Expr::Spliced(written @ Value::Node(ty))) if ty.as_type().is_some() => written.clone(),
        _ => Value::term(pattern_annotation_term(kb, ann)),
    };
    (!crate::kb::typing::type_mentions_unresolved_name(kb, &written)).then_some(written)
}

/// The annotation occurrence of a binder whose type was written through a type alias: the
/// type VALUE itself, carried whole, so the binder keeps the name beside the type it
/// stands for ([`TypeNode::Aliased`]). The pattern's TERM holds the type alone
/// ([`value_to_term`] of the same value), so the two say one type by construction.
///
/// `None` for a type that holds no alias node — the term says all of it — and for one
/// that holds a variable: the walks that open and close a stored body read a carried
/// value as a leaf, which a closed type is.
///
/// `Expr`-kind, as [`value_to_pattern_annotation`] requires of this slot.
pub fn written_pattern_annotation(
    kb: &KnowledgeBase,
    v: &Value,
    span: SourceSpan,
) -> Option<Rc<NodeOccurrence>> {
    (value_holds_alias_node(v) && super::typing::type_is_ground(kb, v))
        .then(|| NodeOccurrence::new_expr(Expr::Spliced(v.clone()), span, None))
}

/// Does this type value hold a [`TypeNode::Aliased`] node anywhere? Every kind of type and
/// effect node answers for itself, so a new one has to.
pub(crate) fn value_holds_alias_node(v: &Value) -> bool {
    fn child(c: &TypeChild) -> bool {
        matches!(c, TypeChild::Node(n) if occ(n))
    }
    fn occ(n: &NodeOccurrence) -> bool {
        match &n.kind {
            NodeKind::Type(ty) => match ty {
                TypeNode::Aliased { .. } => true,
                TypeNode::Defaulted { stands_for, .. } => child(stands_for),
                // A variable, and a value: neither is written through a type alias.
                TypeNode::Var(_) | TypeNode::Denoted { .. } => false,
                TypeNode::Parameterized { base, bindings } => {
                    child(base) || bindings.iter().any(|(_, c)| child(c))
                }
                TypeNode::Arrow {
                    param,
                    result,
                    effects,
                    binders: _,
                } => child(param) || child(result) || child(effects),
                TypeNode::EffectsRows { effects_expr } => child(effects_expr),
                TypeNode::NamedTuple { fields } => value_holds_alias_node(fields),
                TypeNode::PolyType {
                    binders: _,
                    context,
                    body,
                } => child(body) || value_holds_alias_node(context),
                TypeNode::ExprCarried { value, member } => child(value) || child(member),
            },
            NodeKind::EffectExpr(effect) => match effect {
                EffectExprNode::Merge { left, right } => child(left) || child(right),
                EffectExprNode::Present { label }
                | EffectExprNode::Absent { label }
                | EffectExprNode::Guarded { label, guard: _ } => child(label),
                EffectExprNode::Open { tail } => child(tail),
                EffectExprNode::EmptyRow => false,
            },
            // An expression or a pattern is no type.
            _ => false,
        }
    }
    match v {
        Value::Node(n) => occ(n),
        Value::Entity { pos, named, .. } | Value::Tuple { pos, named } => {
            pos.iter().any(value_holds_alias_node)
                || named.iter().any(|(_, c)| value_holds_alias_node(c))
        }
        _ => false,
    }
}

/// A pattern occurrence with the annotations its author wrote through a type alias put on
/// the binders that carry them: `root` on the pattern itself (`let p: T`), and each of
/// `binders` on the typed binder it is keyed by (`(x: T)`), removed as it is placed.
pub(crate) fn with_written_annotations(
    occ: &Rc<NodeOccurrence>,
    root: Option<Rc<NodeOccurrence>>,
    binders: &mut std::collections::HashMap<Symbol, Rc<NodeOccurrence>>,
) -> Rc<NodeOccurrence> {
    let NodeKind::Pattern { pattern, type_ann } = &occ.kind else {
        return Rc::clone(occ);
    };
    let mut subs: Vec<Rc<NodeOccurrence>> = Vec::new();
    for_each_subpattern(pattern, |c| subs.push(with_written_annotations(c, None, binders)));
    let own = match pattern {
        Pattern::Var { name } => binders.remove(name),
        _ => None,
    };
    rebuild_pattern_with(occ, &subs, root.or(own).or_else(|| type_ann.clone()))
}

/// WI-390 — the faithful, total `Value → Term` boundary. `Ok(term)` for the
/// **structural subset**: a `Value::Node` lowers via the now-lossless
/// [`try_occurrence_to_term`] (so a denoted-bearing type round-trips), an `Entity`
/// recurses through `value_to_term` (a nested `Node` lowers, not errors), and the
/// scalar / `Term` / `Var` leaves reuse [`KnowledgeBase::alloc_from_value`].
/// A tuple value lowers to its `TupleLiteral(_1: …)` term
/// ([`KnowledgeBase::tuple_value_term`]), its components through this function.
/// `Err` for the opaque runtime handles (`Closure`/`Stream`/`Map`/`Cell`/
/// `Substitution`/`Requirement`) and an occurrence with no term form (a lambda, an
/// `if`, a `let`, a `match`) — the honest residue, never a panic or a lossy term. Unlike `alloc_from_value` (which
/// rejects *every* `Node`), this is `Node`-aware: it is the one converter to use
/// where a value-in-type may ride (e.g. a `requires`/`provides` spec).
///
/// A TYPE has a term form: a value written in a type is a literal, a name or a field path,
/// and the typer builds its types of written ones. So a caller that lowers a type for a
/// destination that holds a term — a column, a pattern's annotation, a walk over terms —
/// `expect`s it ("… is a type, which has a term"); `Err` there is a defect of the reader that
/// built the type. MEASURED, WI-20261030-0JWYF: no row of the suite and no probe of that
/// ticket reached one; the one type a program writes with no term form, a `domain(?x, T)`
/// goal's `T` (`lambda () -> 1`, an `if`), is refused where the clause typing reads it.
pub fn value_to_term(
    kb: &mut KnowledgeBase,
    v: &Value,
) -> Result<TermId, crate::kb::execute::LowerError> {
    match v {
        // A value-in-type occurrence — lossless via occurrence_to_term (WI-390). Through the
        // TOTAL twin, not the asserting `occurrence_to_term`, whose contract is goal atoms
        // only: an operand the SLD→eval bridge hands an operation on its own carrier
        // (WI-20260827-3ZNBC) can be a lambda or an `if`, and a query leaf holding one reached
        // the `debug_assert!` — a panic in a debug build, a `⊥` query in release
        // (WI-20260925-PRVA2). Refused like the other term-less carriers.
        Value::Node(occ) => try_occurrence_to_term(kb, occ)
            .ok_or(crate::kb::execute::LowerError::UnsupportedVariant("Node")),
        // Recurse via value_to_term (NOT alloc_from_value) so a nested Node child
        // lowers faithfully instead of erroring. Canonical named-arg order mirrors
        // alloc_from_value (declared field order, else Symbol::index()).
        Value::Entity {
            functor,
            pos,
            named,
            ..
        } => {
            let mut pos_args: smallvec::SmallVec<[TermId; 4]> = smallvec::SmallVec::new();
            for p in pos.iter() {
                pos_args.push(value_to_term(kb, p)?);
            }
            let mut named_args: smallvec::SmallVec<[(Symbol, TermId); 2]> =
                smallvec::SmallVec::new();
            for (sym, nv) in named.iter() {
                named_args.push((*sym, value_to_term(kb, nv)?));
            }
            // WI-500: desugar positional → named (the shared rank-among-not-named
            // rule) BEFORE the canonical sort, so a positional entity lowers to the
            // SAME named shape the loader / discrim tree key on — mirrors
            // `alloc_from_value`.
            let named_syms: smallvec::SmallVec<[Symbol; 2]> =
                named_args.iter().map(|(s, _)| *s).collect();
            match kb.positional_to_named_plan(*functor, &named_syms, pos_args.len()) {
                crate::kb::resolve::PositionalPlan::Skip => {}
                crate::kb::resolve::PositionalPlan::Assign(fields) => {
                    for (i, pv) in std::mem::take(&mut pos_args).into_iter().enumerate() {
                        named_args.push((fields[i], pv));
                    }
                }
                crate::kb::resolve::PositionalPlan::OverArity { declared, unfilled } => {
                    return Err(crate::kb::execute::LowerError::OverArityConstructor {
                        functor: kb.local_name_of(*functor).to_string(),
                        given: pos_args.len(),
                        unfilled,
                        declared: declared
                            .iter()
                            .map(|s| kb.local_name_of(*s).to_string())
                            .collect::<Vec<_>>()
                            .join(", "),
                    });
                }
            }
            // Canonical named-arg order via the shared `canonicalize_record_named_args` (the
            // single source of truth the discrim tree matches against) — declared
            // field order, else `Symbol::index()`.
            kb.canonicalize_record_named_args(*functor, &mut named_args);
            Ok(kb.alloc(Term::Fn {
                functor: *functor,
                pos_args,
                named_args,
            }))
        }
        // Through `value_to_term` (NOT alloc_from_value), so a `Node` component lowers.
        Value::Unit => kb.tuple_value_term(&[], &[], value_to_term),
        Value::Tuple { pos, named } => kb.tuple_value_term(pos, named, value_to_term),
        // Scalars / Term / Var convert; the opaque handles error — identical to
        // alloc_from_value, and none of these carry a Node, so reuse it.
        other => kb.alloc_from_value(other),
    }
}

/// WI-20260906-7YPGM — a goal / operand `Value` as the OCCURRENCE its readers
/// fold. The carrier-neutral front for the three resolver sites that must hand
/// [`crate::kb::resolve`]'s `reduce_op_value` (or its own case-split) a
/// `Value::Node`: the WI-580 Bool relational view, the WI-938 arity+1 functional
/// view, and `op_call_as_occ`.
///
/// It exists because 7YPGM made the `Value::Entity` carrier a GOAL carrier. The
/// resolver's lazy goal walk keeps a σ-moved application off the hash-consed store
/// ([`KnowledgeBase::reify_value_transient`]), so what used to arrive at those three
/// sites as a `Value::Term` — materialized there by [`materialize_from_handle`] —
/// now commonly arrives as an `Entity` spine. Each of them read `Term` and `Node`
/// only, and each answered NOTHING for anything else: measured, `constraint c: no
/// ?ls: Box(items: ?ls) -: contains(?ls, "z")` loaded clean over a row that
/// violates it (`wi_dqd5w_spec_op_relational_view_test`).
///
/// TOTAL, AND IT READS THE VIEW RATHER THAN ENUMERATING CARRIERS. Exactly two
/// carriers are named, because exactly two own a materializer of their own: a
/// `Node` IS an occurrence, and a `Term` has [`materialize_from_handle`]. Every
/// other carrier is asked [`crate::kb::term_view::TermView::head`] — an application
/// with a functor becomes that application, reading its children through `pos_arg` /
/// `named_arg`; anything else is its `Expr` leaf ([`scalar_value_expr`]) or rides
/// the `Expr::Spliced` carrier WI-1040 added for exactly that. So `Entity`, `Tuple`
/// and any carrier added later are handled by the same three lines, and a caller
/// that needs a CALL still tests the shape it got (both hooks match `Expr::Apply` /
/// `ApplyWithin` and fall through otherwise, their pre-existing no-answer outcome
/// for an unrecognized goal). A tuple value heads as its `TupleLiteral` twin, so it
/// becomes that application, as a rule writes it.
///
/// THE `Entity` ARM DOES NOT GO THROUGH [`value_to_term`], and that is the whole
/// design decision. That pair (`value_to_term` + `materialize_from_handle`) would
/// agree with the `Term` arm BY CONSTRUCTION — but it ALLOCATES, and the arity+1
/// view's own goal is `f(a…, ?r)` whose `?r` is an unbound fresh var, so interning
/// it is verbatim the leak 7YPGM closed (a fresh `VarId` per clause opening can
/// never dedup). So the common case builds `visit_fn`'s `UnknownFn` shape —
/// `Expr::Apply { recv_type: None, functor, pos_args, named_args, type_args: [] }`
/// — directly.
///
/// WHERE THE TWO COULD DISAGREE IS NAMED, NOT ARGUED AWAY: `visit_fn` keys on the
/// functor's [`ReflectForm`], so a functor that is a reflect FORM's declaration
/// (`if_expr`/`lambda_expr`/`apply`/`ListLiteral`/…) materializes as that form and
/// NOT as an `Apply`. [`visit_fn_keys_functor`] is the predicate for exactly that
/// question, so such an `Entity` takes the `value_to_term` route and the two
/// carriers stay one reading. It is the rare arm — a form is an entity, so it is
/// reached by data beneath a goal and never by the call every caller has gated
/// the functor to — and paying a store write there is what keeps the common arm
/// free of one.
///
/// It is `visit_fn_keys_functor` and NOT [`is_reflect_form_functor`] because that
/// one omits `Dictionary` on purpose, and asking it here would have left exactly one
/// functor able to disagree — the divergence this paragraph claims is closed. Raised
/// by `/code-review` against the first form of this comment, which named that
/// function and so was not sound as written.
///
/// THE SPAN IS 0..0 on a synthesized node. That is not a loss against the `Term`
/// arm: `materialize_from_handle` gives a term with no `term_spans` stamp the same
/// offset (WI-1039), and every goal term reaching these sites is a rule-body or
/// `lower_query` term, which is never stamped.
///
/// RECURSIVE ON `Entity` NESTING, which [`materialize_from_handle`] deliberately is
/// NOT (WI-253 made it iterative after ~3 host frames per source nesting level blew
/// the debug thread stack). The depth here is the same one [`KnowledgeBase::reify`]
/// and `reify_value` already recurse over — a σ-moved goal spine — at one frame per
/// level rather than three, so this adds no shape those two do not already carry.
/// The `Term` arm still delegates to the iterative walker, so a deep TERM costs
/// nothing here.
pub fn value_as_occurrence(kb: &mut KnowledgeBase, v: &Value) -> Rc<NodeOccurrence> {
    use crate::kb::term_view::{TermView, ViewHead};
    // THREE CARRIERS OWN A MATERIALIZER, and that is the whole of the carrier match: a
    // `Node` IS an occurrence, a `Term` has `materialize_from_handle` — the iterative
    // walker that also decodes `visit_fn`'s keyed reflect forms — and an `OpRef` is
    // spliced whole (its arm says why). Everything else is read through the VIEW below
    // rather than enumerated, so a carrier added later needs no arm here.
    match v {
        Value::Node(o) => return Rc::clone(o),
        Value::Term { id, .. } => return materialize_from_handle(kb, *id),
        // A FUNCTION VALUE STAYS ONE, the third carrier with a materializer of its own: the view
        // of an `OpRef` is data that names its operation, `OpRef(op: seven)`, and nothing turns
        // that back into a value the evaluator applies. MEASURED (077 S3b.6b++): a list of
        // function values passed through a rule's column, `keepL(getL(), ?l)`, reached
        // `runFirst(?l)` as that data, and `h()` there failed, "unknown operation: h"; and
        // `seven` passed as its function value (decided with the user 2026-12-16, "Pass the
        // function") reached `runThunk` so. Read through the view, the spliced value is the same
        // shape to every reader of the goal.
        Value::OpRef { .. } => return NodeOccurrence::new_expr(Expr::Spliced(v.clone()), empty_span(), None),
        _ => {}
    }
    let ViewHead::Functor {
        functor,
        pos_arity,
        named_arity: _,
    } = v.head(kb)
    else {
        // Not an application on any carrier: a scalar / `Var` / `SymbolRef` is its
        // `Expr` leaf, and anything else rides the `Expr::Spliced` carrier WI-1040
        // added for exactly that.
        return match scalar_value_expr(v) {
            Some(expr) => NodeOccurrence::new_expr(expr, empty_span(), None),
            None => NodeOccurrence::new_expr(Expr::Spliced(v.clone()), empty_span(), None),
        };
    };
    if visit_fn_keys_functor(kb, functor) {
        // The ONE materializer, so the keyed form reads identically from both
        // carriers. An `Err` is a carrier with no term form at all (an opaque handle
        // beneath the spine) — carried as `Spliced` rather than dropped; no caller
        // can read it as a call, which is the same no-answer outcome the `Term`
        // carrier has for it.
        //
        // No call reaches this: a form is keyed by its declaration, an entity, so an
        // operation named like one (`constructor`, `apply`) takes the generic arm below.
        return match value_to_term(kb, v) {
            Ok(t) => materialize_from_handle(kb, t),
            Err(_) => NodeOccurrence::new_expr(Expr::Spliced(v.clone()), empty_span(), None),
        };
    }
    // The children come OWNED first: `pos_arg` / `named_arg` borrow `kb`, and the
    // recursion below needs it mutably. Same idiom as `occ_arg1_pattern`.
    let pos: Vec<Value> = (0..pos_arity)
        .map(|i| v.pos_arg(kb, i).map_or(Value::Unit, |item| item.to_value()))
        .collect();
    let named: Vec<(Symbol, Value)> = v
        .named_keys(kb)
        .into_iter()
        .map(|k| {
            let child = v
                .named_arg(kb, k)
                .map_or(Value::Unit, |item| item.to_value());
            (k, child)
        })
        .collect();
    let pos_args: Vec<Rc<NodeOccurrence>> =
        pos.iter().map(|c| value_as_occurrence(kb, c)).collect();
    let named_args: Vec<(Symbol, Rc<NodeOccurrence>)> = named
        .iter()
        .map(|(k, c)| (*k, value_as_occurrence(kb, c)))
        .collect();
    NodeOccurrence::new_expr(
        Expr::Apply {
            recv_type: None,
            functor,
            pos_args,
            named_args,
            type_args: Vec::new(),
        },
        empty_span(),
        None,
    )
}

// ── Substitution over a rule-body-atom occurrence ───────────────

/// WI-246: apply a resolution substitution σ to a rule-body-atom occurrence
/// — the occurrence analog of `KnowledgeBase::apply_subst` over a
/// `Value::Node` goal. Walks the occurrence *template* (preserving its
/// structure, including any typer dot-rewrites) and replaces each **bound**
/// `Expr::Var(Var::Global)` leaf with its σ value; **unbound** var leaves are
/// kept verbatim, since the resolver binds them later (the opposite of the
/// `@[simp]` RHS builder `substitute_to_occurrence`, which collapses unbound
/// vars to `⊥` under its all-vars-bound invariant). Unchanged subtrees keep
/// their `Rc` (only the ancestor chain to a substituted leaf is rebuilt).
///
/// A var bound to a matched child occurrence (`Value::Node`) is spliced in
/// place (identity preserved); a var bound to a compound term is materialized
/// via the var-preserving pair `apply_subst` + `materialize_from_handle` (so
/// nested unbound vars inside the bound value survive as `Expr::Var` too); a
/// scalar binding becomes a `Const`.
///
/// Like `open_debruijn_node`, the recursion depth is bounded by the atom's
/// (shallow) template structure — bound *values* are expanded by the
/// iterative `apply_subst`/`materialize_from_handle`, not by this recursion —
/// so the host stack stays flat. Forms that can't occur at a rule-body atom
/// position pass through unchanged.
/// WI-318: read a TermId in a lambda/let/match param/pattern position and
/// build the corresponding `Rc<NodeOccurrence>`. Two cases:
///
/// 1. **Structural pattern term** (`var_pattern` / `wildcard` /
///    `literal_pattern` / `constructor_pattern` / `tuple_pattern`) →
///    `NodeKind::Pattern(...)` mirroring the term's structure.
/// 2. **Logical variable** (`Term::Var`) — a *meta-variable* in a
///    reflection rule body atom like `lambda(param: ?x, body: ?b)`. The
///    `?x` here doesn't represent a pattern; it's bound at SLD time to
///    whatever pattern appears in the matched lambda. → `NodeKind::Expr`
///    with `Expr::Var(...)`, the same shape the rest of the rule-body
///    walkers expect.
///
/// Used at the loader / materializer build sites that feed a TermId
/// through `BuildFrame::Lambda` (etc.) and need to surface the
/// param/pattern as an `Rc<NodeOccurrence>` in the lifted
/// `Expr::Lambda.param` slot. The reverse of `pattern_to_term`.
///
/// `span` is propagated to the synthesized occurrence (no per-node
/// span tracking on the term side; caller supplies the parent span as
/// a coarse fallback). An unrecognized Fn functor falls back to
/// `Pattern::Wildcard` to avoid cascading panics.
pub fn term_to_param_occurrence(
    kb: &KnowledgeBase,
    tid: TermId,
    span: SourceSpan,
) -> Rc<NodeOccurrence> {
    param_occurrence(kb, &Src::Term(tid), span)
}

/// [`term_to_param_occurrence`] on either carrier (WI-753). A node the loader built is read in
/// place and every pattern built from it takes the node's OWN span; a stored term has none, so
/// it takes the caller's (the coarse fallback this has always used).
fn param_occurrence(kb: &KnowledgeBase, src: &Src, span: SourceSpan) -> Rc<NodeOccurrence> {
    let span = src.span_or(span);
    // WI-511: a 0-ary pattern reflect constructor (only `wildcard`) is stored
    // in the canonical `Ref(c)` form after the alloc flip, and a `Ref` heads as the
    // nullary application `Fn{c,[],[]}` — so both dispatch on the functor alike.
    // A `Ref` that is NOT a reflect pattern constructor falls to the `_ =>` arm
    // below (`pattern_as_expr_occ` → `Expr::Ref`), identical to the old Expr-leaf
    // behaviour.
    let functor = match src.head(kb) {
        ViewHead::Functor {
            functor: f, ..
        } => f,
        // Logical Var in pattern position → reflection meta-var.
        ViewHead::Var(v) => return NodeOccurrence::new_expr(Expr::Var(v), span, None),
        // Other non-application shapes (Const / Ident / Bottom) — surface
        // as an Expr leaf so the walkers stay uniform.
        ViewHead::Const(lit) => return NodeOccurrence::new_expr(Expr::Const(lit), span, None),
        ViewHead::Ident(s) => return NodeOccurrence::new_expr(Expr::Ident(s), span, None),
        _ => return NodeOccurrence::new_expr(Expr::Bottom, span, None),
    };
    // WI-318: dispatch on QUALIFIED name (not short name) to avoid
    // collisions with user-defined entities whose short name happens to
    // be one of {var_pattern, wildcard, …}. This mirrors cpp-gen's
    // analyse_pattern_occ.
    let functor_qn = kb.qualified_name_of(functor);
    let pat = match functor_qn {
        "anthill.reflect.Pattern.var_pattern" => {
            // Grammar-emitted var_pattern always has a `name: Ref(sym)`.
            // Reflection rules can carry `var_pattern(name: ?x, …)` as
            // DATA — `?x` becomes a logical Var after rule encoding,
            // which doesn't fit the `name: Symbol` field. In that case
            // fall through to the Expr-kind representation so
            // structural matchers see it as data.
            match src.field(kb, "name").and_then(|v| v.symbol(kb)) {
                // WI-819: `type_ann` is no longer read here — it is read once,
                // below, for EVERY variant, and hung on the occurrence.
                Some(name) => Pattern::Var { name },
                None => return pattern_as_expr_occ(kb, src, span),
            }
        }
        "anthill.reflect.Pattern.wildcard" => Pattern::Wildcard,
        "anthill.reflect.Pattern.literal_pattern" => {
            // CLAUDE.md: avoid silent fallbacks. If `value` isn't a
            // literal (e.g. a logical Var via a reflection-data
            // synthesizer), surface the pattern as Expr instead of
            // silently coercing to `Literal::Int(0)`.
            match src.field(kb, "value").and_then(|v| v.literal(kb)) {
                Some(lit) => Pattern::Literal { value: lit },
                None => return pattern_as_expr_occ(kb, src, span),
            }
        }
        "anthill.reflect.Pattern.constructor_pattern" => {
            match src.field(kb, "name").and_then(|v| v.symbol(kb)) {
                Some(name) => {
                    let pos_args: Vec<Rc<NodeOccurrence>> = named_list(kb, src, "args")
                        .iter()
                        .map(|t| param_occurrence(kb, t, span))
                        .collect();
                    // WI-445: named sub-patterns (`Box(v: some(x))`) ride a
                    // `named: List[NamedPattern]` field; surface each
                    // `(field, sub-pattern occurrence)` so the typer / eval
                    // bind them by field name.
                    let named_subs: Vec<(Symbol, Rc<NodeOccurrence>)> = named_list(kb, src, "named")
                        .iter()
                        .filter_map(|np| read_named_pattern_src(kb, np))
                        .map(|(field, sub)| (field, param_occurrence(kb, &sub, span)))
                        .collect();
                    Pattern::Constructor {
                        name,
                        pos_args,
                        named_args: named_subs,
                    }
                }
                None => return pattern_as_expr_occ(kb, src, span),
            }
        }
        "anthill.reflect.Pattern.tuple_pattern" => {
            let positional: Vec<Rc<NodeOccurrence>> = named_list(kb, src, "elements")
                .iter()
                .map(|t| param_occurrence(kb, t, span))
                .collect();
            // WI-819 / WI-803: `labels` HAS a term surface (`tuple_pattern(elements,
            // labels)`, emitted only when non-empty), so this reads them back instead of
            // always returning `Vec::new()` — a pattern lowered after typing and rebuilt
            // here would otherwise silently revert to reading its components BY SLOT,
            // the WI-788 wrong answer on a permuted value. A pattern with no `labels`
            // key yields an empty list, which remains the correct reading for a
            // pattern that was never typed (the matcher's positional fallback).
            let labels: Vec<Symbol> = named_list(kb, src, "labels")
                .iter()
                .filter_map(|t| t.ref_symbol(kb))
                .collect();
            // The matcher's invariant: empty, or exactly one label per binder.
            // A partially-filled list can only come from a hand-built /
            // reflection-synthesized term; drop it rather than hand the matcher
            // a list it `debug_assert`s against.
            let labels = if labels.len() == positional.len() {
                labels
            } else {
                Vec::new()
            };
            Pattern::Tuple { positional, labels }
        }
        _ => {
            // Unknown functor in a pattern slot: surface as Expr-kind so
            // downstream walkers see the shape as data, rather than
            // silently coercing to Pattern::Wildcard (which would
            // make any match unconditionally succeed). The reflection-
            // meta-var path also takes this fall-through.
            return pattern_as_expr_occ(kb, src, span);
        }
    };
    // WI-819: ONE annotation read, for every variant — the surface carries
    // `type_ann` only when the pattern is annotated (the `constructor_pattern.
    // named` / `proof_stmt.strategy` precedent: an absent key and a `none()`
    // payload carry the same information, and omitting it keeps `wildcard`
    // NULLARY, which `functor_view_head` relies on to head as `Ref` on both
    // carriers — WI-436 / WI-511). The loader attaches it to the pattern before
    // this runs, so there is no second, occurrence-side channel to reconcile with.
    //
    // The payload is read AS WRITTEN, whatever its head. WI-819 changed this key's
    // encoding from present-always and `Option`-wrapped (`type_ann: none()` /
    // `some(value: T)`) to present-only-when-annotated and unwrapped, and this
    // read used to refuse a payload headed `Option.none` / `Option.some` as the
    // old shape — by SPELLING, which is not where it came from. WI-20261221-0H36M,
    // MEASURED 2026-12-22: a written type headed so (`let y: none = 1`,
    // `let y: Option.some = 1`) and a program's reflect data in a rule body
    // (`lambda_expr(param: wildcard(type_ann: none()), …)` — `type_ann: Term`
    // holds any term) each reached it, and a debug build panicked where a release
    // build (by the code) dropped the annotation, the binder then read as unannotated. Neither
    // is the retired encoding; no producer writes that one any more. A written
    // type that names a constructor is the typer's to refuse, as it refuses
    // `let y: nil = 1` ("expected nil, got Int64"), and a pattern in reflect data
    // keeps the term the program put there.
    let type_ann = src
        .field(kb, "type_ann")
        .map(|t| expr_leaf_occ(kb, &t, span));
    NodeOccurrence::new_pattern_annotated(pat, type_ann, span, None)
}

/// The elements of the list-valued field `field` of `src` — none when it is absent.
fn named_list(kb: &KnowledgeBase, src: &Src, field: &str) -> Vec<Src> {
    src.field(kb, field).map(|l| l.list(kb)).unwrap_or_default()
}

/// The reader of [`build_named_pattern_term`]'s shape, on either carrier: `NamedPattern(name: Ref(field), pattern: sub)`.
fn read_named_pattern_src(kb: &KnowledgeBase, src: &Src) -> Option<(Symbol, Src)> {
    if !src.is_application(kb) {
        return None;
    }
    let field = src.field(kb, "name").and_then(|v| v.symbol(kb))?;
    let pat = src.field(kb, "pattern")?;
    Some((field, pat))
}

/// WI-318: build an Expr-kind leaf occurrence for a `TermId` that names
/// a type / value expression (typically a type position). Used by the
/// Pattern::Var.type_ann surfacer — type expressions go through the
/// same surface as the rest of the rule body. Compound types (Fn)
/// surface as `Expr::Apply` (the parameterised/named/sort-ref shapes
/// the typer reads as terms-as-types).
fn expr_leaf_occ(kb: &KnowledgeBase, src: &Src, span: SourceSpan) -> Rc<NodeOccurrence> {
    // A node the loader built IS the expression already (WI-753).
    if let Src::Node(n) = src {
        return Rc::clone(n);
    }
    match src.head(kb) {
        ViewHead::Var(v) => NodeOccurrence::new_expr(Expr::Var(v), span, None),
        ViewHead::Const(lit) => NodeOccurrence::new_expr(Expr::Const(lit), span, None),
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        } if src.is_ref(kb) => NodeOccurrence::new_expr(Expr::Ref(s), span, None),
        ViewHead::Ident(s) => NodeOccurrence::new_expr(Expr::Ident(s), span, None),
        ViewHead::Functor {
            functor,
            ..
        } => {
            // Surface a type-position application as an Expr::Apply with NO
            // type_args (these are types-as-terms; the args are the
            // type's structural components). Children pass through
            // `expr_leaf_occ` so a nested Var is preserved as
            // an Expr::Var occurrence.
            let pos: Vec<Rc<NodeOccurrence>> = src
                .pos_args(kb)
                .iter()
                .map(|t| expr_leaf_occ(kb, t, span))
                .collect();
            let named: Vec<(Symbol, Rc<NodeOccurrence>)> = src
                .named_args(kb)
                .iter()
                .map(|(s, t)| (*s, expr_leaf_occ(kb, t, span)))
                .collect();
            NodeOccurrence::new_expr(
                Expr::Apply {
                    recv_type: None,
                    functor,
                    pos_args: pos,
                    named_args: named,
                    type_args: Vec::new(),
                },
                span,
                None,
            )
        }
        _ => NodeOccurrence::new_expr(Expr::Bottom, span, None),
    }
}

/// WI-318: fall-back surfacer for a "pattern term whose ground structure
/// can't be captured by the `Pattern` enum" — typically a reflection
/// rule's `var_pattern(name: ?x, …)` where the name is a logical Var.
/// Surface as an `Expr::Apply` over the children so structural matchers
/// see it as data. Children are recursively projected: nested
/// var_pattern / constructor_pattern / tuple_pattern keep the
/// Pattern-or-Expr decision per-node, so a ground sub-pattern still
/// becomes Pattern-kind and only the non-ground spine stays Expr.
fn pattern_as_expr_occ(kb: &KnowledgeBase, src: &Src, span: SourceSpan) -> Rc<NodeOccurrence> {
    match src.head(kb) {
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        } if src.is_ref(kb) => NodeOccurrence::new_expr(Expr::Ref(s), span, None),
        ViewHead::Functor {
            functor,
            ..
        } => {
            let pos: Vec<Rc<NodeOccurrence>> = src
                .pos_args(kb)
                .iter()
                .map(|t| pattern_child_as_occ(kb, t, span))
                .collect();
            let named: Vec<(Symbol, Rc<NodeOccurrence>)> = src
                .named_args(kb)
                .iter()
                .map(|(s, t)| (*s, pattern_child_as_occ(kb, t, span)))
                .collect();
            NodeOccurrence::new_expr(
                Expr::Apply {
                    recv_type: None,
                    functor,
                    pos_args: pos,
                    named_args: named,
                    type_args: Vec::new(),
                },
                span,
                None,
            )
        }
        ViewHead::Var(v) => NodeOccurrence::new_expr(Expr::Var(v), span, None),
        ViewHead::Const(lit) => NodeOccurrence::new_expr(Expr::Const(lit), span, None),
        ViewHead::Ident(s) => NodeOccurrence::new_expr(Expr::Ident(s), span, None),
        _ => NodeOccurrence::new_expr(Expr::Bottom, span, None),
    }
}

/// Per-child projection inside a non-ground pattern term (see
/// `pattern_as_expr_occ`): a child that's itself a recognised
/// pattern term goes back through `term_to_param_occurrence` (so a
/// ground sub-pattern surfaces as Pattern-kind); otherwise it's lifted
/// to an Expr leaf so structural matchers see the right shape.
fn pattern_child_as_occ(kb: &KnowledgeBase, src: &Src, span: SourceSpan) -> Rc<NodeOccurrence> {
    let span = src.span_or(span);
    match src.head(kb) {
        ViewHead::Functor {
            functor: f,
            pos_arity,
            named_arity,
        } => {
            let name = kb.local_name_of(f);
            let nullary = pos_arity == 0 && named_arity == 0;
            // WI-511: the nullary `wildcard` pattern is the canonical `Ref(wildcard)`;
            // route it through `param_occurrence` so it surfaces as
            // Pattern::Wildcard, not an `Expr::Ref` data leaf.
            if (!nullary
                && matches!(
                    name,
                    "var_pattern"
                        | "wildcard"
                        | "literal_pattern"
                        | "constructor_pattern"
                        | "tuple_pattern"
                ))
                || (nullary && name == "wildcard")
            {
                return param_occurrence(kb, src, span);
            }
            match src {
                // A node the loader built is the data already (WI-753).
                Src::Node(n) => Rc::clone(n),
                Src::Term(_) if nullary && src.is_ref(kb) => {
                    NodeOccurrence::new_expr(Expr::Ref(f), span, None)
                }
                Src::Term(_) => pattern_as_expr_occ(kb, src, span),
            }
        }
        _ if matches!(src, Src::Node(_)) => match src {
            Src::Node(n) => Rc::clone(n),
            Src::Term(_) => unreachable!(),
        },
        ViewHead::Var(v) => NodeOccurrence::new_expr(Expr::Var(v), span, None),
        ViewHead::Const(lit) => NodeOccurrence::new_expr(Expr::Const(lit), span, None),
        ViewHead::Ident(s) => NodeOccurrence::new_expr(Expr::Ident(s), span, None),
        _ => NodeOccurrence::new_expr(Expr::Bottom, span, None),
    }
}

/// WI-445: build a reflect `NamedPattern(name: Ref(field), pattern: sub)` term
/// — the element shape of a constructor pattern's `named` list. The single
/// source of truth for that shape, shared by the loader
/// (`LoadBuildFrame::PatternConstructor`) and [`pattern_to_term`] so the
/// occurrence↔term round-trip cannot drift. Read back with
/// [`read_named_pattern_src`].
pub(crate) fn build_named_pattern_term(
    kb: &mut KnowledgeBase,
    field: Symbol,
    sub_pattern: TermId,
) -> TermId {
    use smallvec::SmallVec;
    let np_functor = kb.resolve_symbol("anthill.reflect.NamedPattern");
    let name_key = kb.intern("name");
    let pattern_key = kb.intern("pattern");
    let field_ref = kb.alloc(Term::Ref(field));
    kb.alloc(Term::Fn {
        functor: np_functor,
        pos_args: SmallVec::new(),
        named_args: SmallVec::from_slice(&[(name_key, field_ref), (pattern_key, sub_pattern)]),
    })
}



/// WI-318: convert a Pattern-kind occurrence back to the reflect-Term
/// shape (`var_pattern` / `wildcard` / `literal_pattern` /
/// `constructor_pattern` / `tuple_pattern`) that the loader used to
/// store before the lift. A bridge for consumers (typer's
/// `bind_and_label_pattern` / `extract_pattern_type_ann`, the printer,
/// reflection) that still operate on the term form. Each pattern
/// child is recursively converted (they too are Pattern-kind), so a
/// nested constructor pattern lowers to a cons-list of converted
/// children — byte-identical to what `load_pattern_*` produced.
///
/// `None` where a part of the pattern has no term form — an Expr-kind sub-pattern, which σ
/// may have spliced a value into, or its annotation — as [`try_occurrence_to_term`] answers
/// for any occurrence, so that variant stays total over a pattern too (WI-20261221-0H36M:
/// both were lowered by [`occurrence_to_term`], whose `⊥` stood in the part in a release
/// build). Panics on a `RuleHead` or a type in the pattern's place.
pub fn pattern_to_term(kb: &mut KnowledgeBase, occ: &Rc<NodeOccurrence>) -> Option<TermId> {
    let (pat, ann) = match &occ.kind {
        NodeKind::Pattern { pattern, type_ann } => (pattern, type_ann),
        // WI-318: `term_to_param_occurrence` legitimately surfaces Expr-
        // kind occurrences for reflection meta-vars (a `lambda(param:
        // ?x, …)` body atom has param kind Expr::Var, not Pattern).
        // Reify those back via `try_occurrence_to_term` instead of
        // returning Bottom — Bottom would silently make match_pattern /
        // bind_and_label_pattern no-op without a diagnostic.
        NodeKind::Expr { .. } => return try_occurrence_to_term(kb, occ),
        // RuleHead in a pattern slot is genuinely unreachable — bodies
        // are GOAL positions, never RuleHead: a panic in every build (WI-20261221-0H36M),
        // where Bottom made the pattern match nothing, silently.
        NodeKind::RuleHead { .. } => {
            panic!("pattern_to_term: RuleHead in pattern slot");
        }
        // WI-342: a Type/EffectExpr occurrence in a pattern slot is
        // unreachable (patterns never carry types). Mirror RuleHead.
        NodeKind::Type(_) | NodeKind::EffectExpr(_) => {
            panic!("pattern_to_term: Type/EffectExpr in pattern slot");
        }
    };
    use smallvec::SmallVec;
    let name_key = kb.intern("name");
    let type_ann_key = kb.intern("type_ann");
    let args_key = kb.intern("args");
    let value_key = kb.intern("value");
    let elements_key = kb.intern("elements");
    // WI-819: the annotation is lowered ONCE, for every variant, and appended as
    // a `type_ann` named arg ONLY when present — see the mirror note in
    // `term_to_param_occurrence` for why omission (not a `none()` payload) is
    // the encoding. An annotation with no term form makes the pattern have none (the
    // typer's reader of the same slot panics instead, [`pattern_annotation_term`]).
    let ann_tid: Option<TermId> = match ann {
        Some(t) => Some(try_occurrence_to_term(kb, t)?),
        None => None,
    };
    let with_ann =
        |kb: &mut KnowledgeBase, functor: Symbol, mut na: SmallVec<[(Symbol, TermId); 2]>| {
            if let Some(t) = ann_tid {
                na.push((type_ann_key, t));
            }
            kb.alloc(Term::Fn {
                functor,
                pos_args: SmallVec::new(),
                named_args: na,
            })
        };
    Some(match pat {
        Pattern::Var { name } => {
            let name_ref = kb.alloc(Term::Ref(*name));
            let functor = kb.resolve_symbol("anthill.reflect.Pattern.var_pattern");
            with_ann(kb, functor, SmallVec::from_slice(&[(name_key, name_ref)]))
        }
        Pattern::Wildcard => {
            let functor = kb.resolve_symbol("anthill.reflect.Pattern.wildcard");
            with_ann(kb, functor, SmallVec::new())
        }
        Pattern::Literal { value } => {
            let value_tid = kb.alloc(Term::Const(value.clone()));
            let functor = kb.resolve_symbol("anthill.reflect.Pattern.literal_pattern");
            with_ann(kb, functor, SmallVec::from_slice(&[(value_key, value_tid)]))
        }
        Pattern::Constructor {
            name,
            pos_args,
            named_args,
        } => {
            // Constructor patterns canonically lower to
            // `constructor_pattern(name: Ref, args: List[Pattern])`, plus a
            // `named: List[NamedPattern]` (WI-445) for `Foo(field: pat)`
            // sub-patterns — the inverse of `term_to_param_occurrence`. The
            // `named` key is omitted when empty, keeping the positional form
            // byte-identical.
            let name_ref = kb.alloc(Term::Ref(*name));
            let args: Vec<TermId> = pos_args
                .iter()
                .map(|c| pattern_to_term(kb, c))
                .collect::<Option<_>>()?;
            let args_list = kb.build_list(&args);
            let functor = kb.resolve_symbol("anthill.reflect.Pattern.constructor_pattern");
            let mut na: SmallVec<[(Symbol, TermId); 2]> =
                SmallVec::from_slice(&[(name_key, name_ref), (args_key, args_list)]);
            if !named_args.is_empty() {
                let named_key = kb.intern("named");
                let elems: Vec<TermId> = named_args
                    .iter()
                    .map(|(field, sub)| {
                        let sub_term = pattern_to_term(kb, sub)?;
                        Some(build_named_pattern_term(kb, *field, sub_term))
                    })
                    .collect::<Option<_>>()?;
                let named_list = kb.build_list(&elems);
                na.push((named_key, named_list));
            }
            with_ann(kb, functor, na)
        }
        Pattern::Tuple { positional, labels } => {
            // WI-819 closes WI-803's remaining gap: `labels` USED to be dropped
            // here, because the reflect surface had nowhere to put it, so a
            // pattern lowered after typing and rebuilt by
            // `term_to_param_occurrence` came back label-less and silently
            // reverted to reading its components BY SLOT — the WI-788 wrong
            // answer on a permuted value. `tuple_pattern` now declares a
            // `labels: List[Symbol]` sibling of `elements`, emitted only when
            // non-empty (so an unlabelled tuple pattern's term is byte-identical
            // to before, exactly as `constructor_pattern.named` is omitted when
            // empty).
            //
            // Fixed here rather than left as a comment because WI-819 gives the
            // reflect entity a second conditional key anyway (`type_ann`): the
            // surface change that had "no coverage to ship with" is now paid for,
            // and the two concerns land on the same arm and the same entity.
            let elements: Vec<TermId> = positional
                .iter()
                .map(|c| pattern_to_term(kb, c))
                .collect::<Option<_>>()?;
            let elements_list = kb.build_list(&elements);
            let functor = kb.resolve_symbol("anthill.reflect.Pattern.tuple_pattern");
            let mut na: SmallVec<[(Symbol, TermId); 2]> =
                SmallVec::from_slice(&[(elements_key, elements_list)]);
            if !labels.is_empty() {
                let labels_key = kb.intern("labels");
                let label_terms: Vec<TermId> =
                    labels.iter().map(|&l| kb.alloc(Term::Ref(l))).collect();
                let labels_list = kb.build_list(&label_terms);
                na.push((labels_key, labels_list));
            }
            with_ann(kb, functor, na)
        }
    })
}

pub fn substitute_occurrence(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    subst: &Substitution,
) -> Rc<NodeOccurrence> {
    // WI-318: walk through Pattern-kind occurrences uniformly — their
    // structure has no `Expr::Var` leaves to bind (names are Symbols),
    // but their Expr-kind type_ann children CAN hold a `Var::Global`
    // that the substitution should rewrite. Mirror of the
    // `open_debruijn_node` Pattern arm.
    if occ.as_pattern().is_some() {
        let mut subst_children: Vec<Rc<NodeOccurrence>> = Vec::new();
        for_each_pattern_child(occ, |c| {
            subst_children.push(substitute_occurrence(kb, c, subst))
        });
        return reassemble_pattern(occ, &subst_children);
    }
    // WI-378 step 2 / WI-342-P3: apply σ inside a Type/EffectExpr occurrence's
    // spine (a Global in a ground `TermId` child via the [`SubstTypeRewrite`] leaf,
    // child occurrences by recursion) — symmetric with the De Bruijn rewriters.
    if matches!(occ.kind, NodeKind::Type(_) | NodeKind::EffectExpr(_)) {
        return rewrite_type_occurrence(&SubstTypeRewrite { subst }, kb, occ)
            .unwrap_or_else(|| Rc::clone(occ));
    }
    let Some(expr) = occ.as_expr() else {
        return Rc::clone(occ);
    };
    let rebuilt: Option<Rc<NodeOccurrence>> = match expr {
        Expr::Var(Var::Global(vid)) => return subst_var_leaf(kb, *vid, subst, occ),
        // WI-20260911-5G28A — σ-APPLY A SPLICED TERM'S OWN VARIABLES. `Spliced` sits in
        // `for_each_child`'s no-children arm (its payload is a `Value`, not child
        // occurrences), so the generic walk below cannot reach a variable inside it — the
        // same blindness [`occurrence_has_unbound_var`] documents one screen up, here on
        // the WRITE side.
        //
        // WHAT IT COSTS TO SKIP IT, measured on this ticket's own first cut: the typed-head
        // sweep splices the rule's stored type bound as the generated goal's type operand,
        // so once a bound could carry a variable (`List[T = ?t]`) the goal — then WI-743's
        // `domain_member(?x, List[T = ?t])` — reached the MATCH with `?t` still free even
        // though a sibling goal had already pinned it to `Int64`. It then unified with the
        // head of every derived clause and enumerated TYPES — `rule r1(?x: List[T = ?t])`
        // over a bound `[1]` came back 100 rows / 100 conditional, with residuals naming
        // `Symbol`, `NodeOccurrence` and `Term`, where it has exactly one answer.
        //
        // TRANSIENT, NOT INTERNING (WI-20260906-7YPGM), like every other σ-applied goal:
        // the walked form lives for this step. `collect_vars` first so a bound with no
        // variables in it — every bound in the corpus before this ticket — returns `None`
        // here and rides on as the SAME `Rc`.
        //
        // EVERY CARRIER (WI-20260925-SHED7): the opener builds a spliced value off the
        // store — an entity spine over variable leaves — so a σ reader that took only the
        // `Value::Term` carrier left a bound `?a` inside `Box[V = (?a) -> Int64]` a
        // wildcard (restricted to `Value::Term` again, exactly
        // `wi_tcsgt_structural_bracket_entry_test::an_entry_under_a_rules_let_and_if_is_the_type`
        // fails — MEASURED). `collect_vars` and the transient reify both read through the view.
        Expr::Spliced(v) => {
            // MOVED where σ binds a variable the value holds; otherwise the SAME `Rc` rides on.
            kb.mentions_var(v, &|var| {
                matches!(var, Var::Global(vid) if subst.resolve_as_value(vid).is_some())
            })
            .then(|| {
                    let walked = kb.reify_value_transient(v, subst);
                    occ.rebuilt_expr(Expr::Spliced(walked))
                })
        }
        // WI-298: apply σ to `Apply`'s TYPE channels — the `type_args` bracket and
        // (WI-20260829-W6JH0) the form-(3) `recv_type` — so a Global appearing in one
        // gets the same rewrite as elsewhere, mirroring the opener's `open_type_args`
        // arm. Both go through [`SubstTypeRewrite`], whose leaf reads σ carrier-neutrally
        // (WI-20260903-H054K): a type-position variable the typer's `@[simp]` fire bound
        // to a `Value::Node` is instantiated here, not silently kept.
        Expr::Apply {
            functor,
            pos_args,
            named_args,
            type_args,
            recv_type,
        } => {
            let (pos, c1) = subst_vec(kb, pos_args, subst);
            let (named, c2) = subst_named(kb, named_args, subst);
            let (ta, c3) = subst_type_args(kb, type_args, subst);
            // WI-20260829-W6JH0 — the σ twin; see the opener.
            let (rt, c4) = match recv_type {
                Some(v) => {
                    let (nv, ch) = subst_value_type(kb, v, subst);
                    (Some(nv), ch)
                }
                None => (None, false),
            };
            (c1 || c2 || c3 || c4).then(|| {
                occ.rebuilt_expr(Expr::Apply {
                    recv_type: rt,
                    functor: *functor,
                    pos_args: pos,
                    named_args: named,
                    type_args: ta,
                })
            })
        }
        Expr::Constructor {
            name,
            pos_args,
            named_args,
            from_projection,
            recv_type,
            type_args,
        } => {
            let (pos, c1) = subst_vec(kb, pos_args, subst);
            let (named, c2) = subst_named(kb, named_args, subst);
            let (rt, c3) = walk_recv_type(recv_type, |v| subst_value_type(kb, v, subst));
            let (ta, c4) = subst_type_args(kb, type_args, subst);
            (c1 || c2 || c3 || c4).then(|| {
                occ.rebuilt_expr(Expr::Constructor {
                    name: *name,
                    pos_args: pos,
                    named_args: named,
                    from_projection: *from_projection,
                    recv_type: rt,
                    type_args: ta,
                })
            })
        }
        Expr::Instantiation {
            name,
            pos_args,
            named_args,
        } => {
            let (pos, c1) = subst_vec(kb, pos_args, subst);
            let (named, c2) = subst_named(kb, named_args, subst);
            (c1 || c2).then(|| {
                occ.rebuilt_expr(Expr::Instantiation {
                    name: *name,
                    pos_args: pos,
                    named_args: named,
                })
            })
        }
        Expr::HoApply { predicate, args } => {
            let p = substitute_occurrence(kb, predicate, subst);
            let (a, c2) = subst_vec(kb, args, subst);
            let c1 = !Rc::ptr_eq(&p, predicate);
            (c1 || c2).then(|| {
                occ.rebuilt_expr(Expr::HoApply {
                    predicate: p,
                    args: a,
                })
            })
        }
        Expr::DotApply {
            receiver,
            name,
            pos_args,
            named_args,
            type_args,
        } => {
            let r = substitute_occurrence(kb, receiver, subst);
            let (pos, c2) = subst_vec(kb, pos_args, subst);
            let (named, c3) = subst_named(kb, named_args, subst);
            let (ta, c4) = subst_type_args(kb, type_args, subst);
            let c1 = !Rc::ptr_eq(&r, receiver);
            (c1 || c2 || c3 || c4).then(|| {
                occ.rebuilt_expr(Expr::DotApply {
                    receiver: r,
                    name: *name,
                    pos_args: pos,
                    named_args: named,
                    type_args: ta,
                })
            })
        }
        // WI-819: no explicit `Expr::Let` arm — it existed only to σ-apply the
        // `type_annotation` field, which `for_each_child` does not enumerate.
        // The annotation is now an Expr-kind child of the PATTERN occurrence,
        // reached by the pattern arm above. Same walk, one altitude down.
        // WI-298: ApplyWithin.type_args mirrors Apply.type_args. The generic
        // fall-through would leave them un-substituted; explicit arm closes
        // that gap, parallel to the opener.
        Expr::ApplyWithin {
            functor,
            args,
            named_args,
            requirements,
            type_args,
        } => {
            let (a, c1) = subst_vec(kb, args, subst);
            let (named, c2) = subst_named(kb, named_args, subst);
            let (reqs, c3) = subst_vec(kb, requirements, subst);
            let (ta, c4) = subst_type_args(kb, type_args, subst);
            (c1 || c2 || c3 || c4).then(|| {
                occ.rebuilt_expr(Expr::ApplyWithin {
                    functor: *functor,
                    args: a,
                    named_args: named,
                    requirements: reqs,
                    type_args: ta,
                })
            })
        }
        // WI-296: a *child-bearing* control-flow / post-elaboration form CAN
        // occur at a rule-body atom position — reflection / typing rules match
        // expression structure as data (e.g. `occurrence_term(?e, lambda(...))`).
        // Substitute into each child (in `for_each_child` source order) and
        // reassemble, mirroring `open_debruijn_node`. Genuine leaves enumerate
        // no children, so `reassemble` returns `occ` unchanged.
        _ => {
            let mut subst_children: Vec<Rc<NodeOccurrence>> = Vec::new();
            for_each_child(expr, |c| {
                subst_children.push(substitute_occurrence(kb, c, subst))
            });
            return super::simp_rewrite::reassemble(occ, &subst_children);
        }
    };
    // WI-502 Step 3 / WI-1026 / WI-20260902-2NXAC: NOTHING TO CARRY HERE ANY MORE. The
    // explicit arms above used to build with `NodeOccurrence::new_expr`, which resets the
    // typer's stamps, DROPS `dot_chain`, and — unmentioned until now — resets a
    // `Synthesized` ORIGIN to `Source`. They build with [`NodeOccurrence::rebuilt_expr`]
    // instead, which carries all three, so this tail is a plain unwrap and the `_` arm's
    // `reassemble` (which always carried them) needs no special-casing beside it.
    //
    // MEASURED, over `wi_tests` with these arms instrumented:
    //   * `dot_chain`: 16 chain-bearing nodes reach the arms, and **0** are rebuilt — a
    //     citation is `field_access(Ref(ns), Ident(rel))` with `type_args: []` and
    //     `recv_type: None`, and substitution rewrites only `Var::Global` leaves, so no
    //     child can change and the old code returned `Rc::clone(occ)` every time. The bit
    //     was never actually lost; WI-20260902-2NXAC's finding (3) is correct as
    //     code-reading and was INERT in fact.
    //   * the ORIGIN: **20** nodes ARE rebuilt, every one of them `Synthesized`. That loss
    //     was real and is what this change actually repairs — the readers are
    //     `simp_rewrite`'s two `Synthesized` matches and `source_head_name`'s provenance
    //     walk (WI-20260820-5R2XT).
    //
    // NEITHER IS DRIVABLE FROM THE SUITE: with the switch in, all 36 binaries are
    // unchanged. It is made correct by construction rather than left to a comment
    // asserting the arms are safe, which is what the previous version of this one did.
    rebuilt.unwrap_or_else(|| Rc::clone(occ))
}

/// WI-342 E2 — rewrite `Expr::Ref(s)` leaves to `Expr::Ref(map[s])` inside a
/// `Value`-carried `Type` / `EffectExpression` effect-label occurrence. The
/// occurrence analog of `typing::substitute_ref_syms`: re-keys a callee's
/// `Modify[c]` to the caller's `Modify[s]` (call-site param substitution) and a
/// fresh result-region to the enclosing op's `result` (region escape). Only the
/// spines an effect label takes are walked (`denoted` / `parameterized` /
/// `effects_rows` / `arrow` + the row algebra); an `Interned` `TypeChild` — a ground
/// type, which may hold a projection off a renamed parameter (`x.E` in `(x: Box, y: x.E)
/// -> x.E`) — is re-keyed by the term-world `substitute_ref_syms`. A non-`Type`/`EffectExpr`
/// occurrence is never an effect label and is returned unchanged.
pub(crate) fn substitute_ref_syms_occ(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    map: &std::collections::HashMap<Symbol, Symbol>,
) -> Rc<NodeOccurrence> {
    match &occ.kind {
        NodeKind::Type(tn) => {
            let rebuilt = match tn {
                // WI-20260904-02ERR: a variable carries no `Ref` to re-key.
                TypeNode::Var(v) => TypeNode::Var(*v),
                TypeNode::Aliased { alias, stands_for } => TypeNode::Aliased {
                    alias: *alias,
                    stands_for: rewrite_ref_child(kb, stands_for, map),
                },
                TypeNode::Defaulted { param, stands_for } => TypeNode::Defaulted {
                    param: *param,
                    stands_for: rewrite_ref_child(kb, stands_for, map),
                },
                TypeNode::Denoted { value } => TypeNode::Denoted {
                    value: rewrite_ref_expr(value, map),
                },
                TypeNode::Parameterized { base, bindings } => TypeNode::Parameterized {
                    base: rewrite_ref_child(kb, base, map),
                    bindings: bindings
                        .iter()
                        .map(|(s, c)| (*s, rewrite_ref_child(kb, c, map)))
                        .collect(),
                },
                TypeNode::EffectsRows { effects_expr } => TypeNode::EffectsRows {
                    effects_expr: rewrite_ref_child(kb, effects_expr, map),
                },
                TypeNode::Arrow {
                    param,
                    result,
                    effects,
                    binders,
                } => TypeNode::Arrow {
                    param: rewrite_ref_child(kb, param, map),
                    result: rewrite_ref_child(kb, result, map),
                    effects: rewrite_ref_child(kb, effects, map),
                    // The arrow's own places are re-keyed with the labels that name them.
                    binders: binders.as_ref().map(|b| rewrite_ref_value(kb, b, map, true)),
                },
                TypeNode::NamedTuple { fields } => TypeNode::NamedTuple {
                    fields: rewrite_ref_value(kb, fields, map, true),
                },
                // The receiver of `o.s.E` is the field path `o.s`, an expression: its head is
                // re-keyed as a `denoted`'s is. Read as a type child, the expression passed
                // through, and an override restating its spec's `o.s.E` was refused as a
                // widening, the two naming two parameters.
                TypeNode::ExprCarried { value, member } => TypeNode::ExprCarried {
                    value: match value {
                        TypeChild::Node(n) if matches!(n.kind, NodeKind::Expr { .. }) => {
                            TypeChild::Node(rewrite_ref_expr(n, map))
                        }
                        other => rewrite_ref_child(kb, other, map),
                    },
                    member: rewrite_ref_child(kb, member, map),
                },
                // WI-1083: this rewrite re-keys `Ref(sym)` effect labels, which a
                // binder (a bare variable term) never is — so `binders` passes
                // through and only `body` is walked.
                //
                // WI-20260904-50B2K part (c): `context` IS REWRITTEN, and the first cut had
                // it passing through beside `binders` on the reason "a spec application is
                // not an effect label". That tests the wrong thing — the question is whether
                // it can CONTAIN one — and `NamedTuple` ten lines up is the proof: also a
                // `Value`-carried list, also not an effect label, and rewritten because its
                // field types can hold one. A constraint's type arguments can be arrows
                // (`Additive[T = (x: Int64) -> Int64 ! {Modify[c]}]`), so leaving it alone
                // would keep the callee's label in the constraint while `body` got the
                // caller's — the two halves of one type disagreeing. Same lockstep argument
                // `map_type_node` makes for the σ rewrite. /code-review found it.
                TypeNode::PolyType {
                    binders,
                    context,
                    body,
                } => TypeNode::PolyType {
                    binders: binders.clone(),
                    context: rewrite_ref_value(kb, context, map, true),
                    body: rewrite_ref_child(kb, body, map),
                },
            };
            NodeOccurrence::new_type(rebuilt, occ.span, occ.owner)
        }
        NodeKind::EffectExpr(en) => {
            let rebuilt = match en {
                EffectExprNode::Merge { left, right } => EffectExprNode::Merge {
                    left: rewrite_ref_child(kb, left, map),
                    right: rewrite_ref_child(kb, right, map),
                },
                EffectExprNode::Present { label } => EffectExprNode::Present {
                    label: rewrite_ref_child(kb, label, map),
                },
                EffectExprNode::Guarded { label, guard } => EffectExprNode::Guarded {
                    label: rewrite_ref_child(kb, label, map),
                    guard: rewrite_ref_value(kb, guard, map, false),
                },
                EffectExprNode::Absent { label } => EffectExprNode::Absent {
                    label: rewrite_ref_child(kb, label, map),
                },
                EffectExprNode::Open { tail } => EffectExprNode::Open {
                    tail: rewrite_ref_child(kb, tail, map),
                },
                EffectExprNode::EmptyRow => EffectExprNode::EmptyRow,
            };
            NodeOccurrence::new_effect_expr(rebuilt, occ.span, occ.owner)
        }
        _ => Rc::clone(occ),
    }
}

/// Re-key Refs inside a [`TypeChild`]. `Interned` is hash-consed `Term` (re-keyed,
/// if ever needed, by the term-world `substitute_ref_syms`); `Node` recurses.
fn rewrite_ref_child(
    kb: &mut KnowledgeBase,
    child: &TypeChild,
    map: &std::collections::HashMap<Symbol, Symbol>,
) -> TypeChild {
    match child {
        TypeChild::Interned(t) => {
            TypeChild::Interned(crate::kb::typing::substitute_ref_syms(kb, *t, map))
        }
        TypeChild::Node(n) => TypeChild::Node(substitute_ref_syms_occ(kb, n, map)),
    }
}

/// WI-361: re-key `Ref` symbols inside a `Value`-carried child (a `named_tuple`'s
/// `fields` `List[TypeField]`), mirroring [`rewrite_ref_child`]: a ground
/// `Value::Term` is re-keyed by the term-world `substitute_ref_syms` where it is a type
/// (`types`), and passes through where it is not (an effect guard's goals), a poisoned
/// `Value::Node` re-keys via [`substitute_ref_syms_occ`], and a `Value::Entity`/`Tuple`
/// rebuilds with its children rewritten. Scalars / other carriers pass through unchanged.
fn rewrite_ref_value(
    kb: &mut KnowledgeBase,
    value: &Value,
    map: &std::collections::HashMap<Symbol, Symbol>,
    types: bool,
) -> Value {
    match value {
        Value::Term { id, .. } if types => {
            Value::term(crate::kb::typing::substitute_ref_syms(kb, *id, map))
        }
        Value::Node(occ) => Value::Node(substitute_ref_syms_occ(kb, occ, map)),
        Value::Entity {
            functor,
            pos,
            named,
            ..
        } => Value::Entity {
            functor: *functor,
            pos: pos.iter().map(|v| rewrite_ref_value(kb, v, map, types)).collect(),
            named: named
                .iter()
                .map(|(s, v)| (*s, rewrite_ref_value(kb, v, map, types)))
                .collect(),
        },
        Value::Tuple { pos, named, .. } => Value::Tuple {
            pos: pos.iter().map(|v| rewrite_ref_value(kb, v, map, types)).collect(),
            named: named
                .iter()
                .map(|(s, v)| (*s, rewrite_ref_value(kb, v, map, types)))
                .collect(),
        },
        other => other.clone(),
    }
}

/// Re-key a `denoted`'s carried value. A single `Expr::Ref(s)` (`Modify[c]`) is
/// the common shape; WI-302 also mints a `DotApply` FIELD-PATH chain
/// (`Modify[c.contents]` / `Modify[result.a]`, proposal 027.1), whose head value
/// `Ref` must be re-keyed exactly like the single-`Ref` case — the field segments
/// are not values to re-map. So recurse the receiver spine and re-key its head;
/// the field names pass through. A richer carried value (bound-name reference,
/// nested NON-field apply) still needs alpha-aware rewrite — deferred with the
/// same TODO as `unify_denoted_view`; it passes through unchanged.
fn rewrite_ref_expr(
    occ: &Rc<NodeOccurrence>,
    map: &std::collections::HashMap<Symbol, Symbol>,
) -> Rc<NodeOccurrence> {
    match &occ.kind {
        NodeKind::Expr {
            expr: Expr::Ref(s), ..
        } => {
            if let Some(&new_sym) = map.get(s) {
                return NodeOccurrence::new_expr(Expr::Ref(new_sym), occ.span, occ.owner);
            }
        }
        // WI-302: a value field-access path (`c.contents`) — re-key the receiver's
        // head `Ref` (the value being substituted at the call site); a field access
        // carries no call args.
        NodeKind::Expr {
            expr:
                Expr::DotApply {
                    receiver,
                    name,
                    pos_args,
                    named_args,
                    type_args,
                },
            ..
        } if pos_args.is_empty() && named_args.is_empty() && type_args.is_empty() => {
            let new_recv = rewrite_ref_expr(receiver, map);
            if !Rc::ptr_eq(&new_recv, receiver) {
                return NodeOccurrence::new_expr(
                    Expr::DotApply {
                        receiver: new_recv,
                        name: *name,
                        pos_args: Vec::new(),
                        named_args: Vec::new(),
                        type_args: Vec::new(),
                    },
                    occ.span,
                    occ.owner,
                );
            }
        }
        _ => {}
    }
    Rc::clone(occ)
}

/// WI-298/WI-342 S4b: apply σ to a call site's `type_args` (`(name?,
/// type-Value)` pairs) via the carrier-agnostic `subst_value_type` — the
/// substitution twin of `open_type_args` / `close_type_args`.
///
/// ONE OF THE TWO CHANNELS a type position rides on, the other being the sibling
/// `recv_type` arm in [`substitute_occurrence`]; both reach the same [`SubstTypeRewrite`]
/// leaf, so a claim about "the type position" is a claim about both. NO FIXTURE DRIVES
/// THIS ONE: a `@[simp]` RHS cannot carry a call-site bracket at all (refused at load,
/// WI-20260829-BAD3V), so WI-20260903-H054K's rows all ride `recv_type` and pin that
/// refusal instead — see `wi_h054k_type_position_subst_test`'s channel census.
fn subst_type_args(
    kb: &mut KnowledgeBase,
    items: &[(Option<Symbol>, Value)],
    subst: &Substitution,
) -> (Vec<(Option<Symbol>, Value)>, bool) {
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len());
    for (name, v) in items {
        let (nv, ch) = subst_value_type(kb, v, subst);
        changed |= ch;
        out.push((*name, nv));
    }
    (out, changed)
}

/// WI-342/WI-378: apply σ to the vars of a carrier-agnostic type `Value` — a thin
/// delegate to the shared [`map_value_type`] (a `Value::Node` descends the type
/// spine; a `NamedTuple.fields` cons-list recurses), the σ twin of
/// `close_value_type` / `open_value_type`.
///
/// `pub(crate)` for WI-1083's ∀-instantiation, which needs exactly this walk and NOT
/// `typing::walk_type_deep_value`: that one routes a `Value::Node` through
/// `rewrite_occ_deep`, whose `NamedTuple` arm answers "unchanged" — so a binder
/// sitting in a Node-carried parameter LIST (any multi-parameter operation with an arrow
/// or `denoted`-bearing parameter) was left un-freshened, which is the aliasing the whole
/// design exists to retire. This walk has a real `NamedTuple` arm because close / open /
/// σ share ONE definition of "rewrite the vars of a type Value".
pub(crate) fn subst_value_type(
    kb: &mut KnowledgeBase,
    v: &Value,
    subst: &Substitution,
) -> (Value, bool) {
    map_value_type(&SubstTypeRewrite { subst }, kb, v)
}

/// Resolve a `Expr::Var(Global)` leaf against σ. `None` ⇒ unbound, keep the
/// leaf (returned as a clone of the original `occ`). See
/// [`substitute_occurrence`] for the binding-case semantics.
fn subst_var_leaf(
    kb: &mut KnowledgeBase,
    vid: VarId,
    subst: &Substitution,
    occ: &Rc<NodeOccurrence>,
) -> Rc<NodeOccurrence> {
    // WI-20260905-N20EZ: a `Value::Var(w)` binding is an ALIAS — the answer link a
    // clause opening writes for each caller var — and applying σ means substituting
    // whatever `w` ENDS at. Spelled as `Expr::Var(w)` after one hop (what
    // `scalar_value_expr` does for that carrier), the goal walk stayed blind to `w`'s
    // own binding; the discrimination tree then matched `w` as a wildcard and the
    // fact fast-path's `bind_compressed` overwrote the proved binding — MEASURED by
    // /code-review: `rule h3(?p) :- wrapped(?p), q3(?p)` answered a `Box` that does
    // not exist, and a NAF conjunct read the wrong way round. So chase the alias
    // chain first (a self-link is an unbound end), and every arm below reads the END
    // var `cur`. Only `Value::Var` links are chased here: a `Term` chain is chased by
    // `reify` below, a `Node` chain by the recursive Node arm with its occurs guard.
    let mut cur = vid;
    while let Some(Value::Var(Var::Global(w))) = subst.resolve_as_value(cur) {
        if *w == cur {
            break;
        }
        cur = *w;
    }
    // An unbound end keeps the leaf a variable: this occurrence for `vid` itself, a
    // fresh leaf naming the end var for an alias.
    let unbound_leaf = |occ: &Rc<NodeOccurrence>| {
        if cur == vid {
            Rc::clone(occ)
        } else {
            NodeOccurrence::new_expr(Expr::Var(Var::Global(cur)), occ.span, occ.owner)
        }
    };
    // `TermId` is `Copy`, so binding `*t` ends the immutable borrow of `subst`
    // at the match, freeing the `&mut kb` call below.
    let t = match subst.resolve_as_value(cur) {
        None => return unbound_leaf(occ),
        // The self-link the chase stopped on.
        Some(Value::Var(Var::Global(_))) => return unbound_leaf(occ),
        // A matched child is spliced in — but SUBSTITUTED INTO FIRST, not spliced
        // raw (WI-20260827-2YHZ3). This arm used to `return Rc::clone(o)`, which
        // made σ-application stop after ONE Node→Node hop: for `?x <=> ?y, ?y <=>
        // ?z, ?z <=> 6` — every link an occurrence, since a rule body's atoms ride
        // as occurrences (WI-246) — applying σ to `?x` handed back `Var(?z)`, still
        // a variable, and every reader downstream reported `?x` UNBOUND. The
        // `Value::Term` arm below never had the gap: `apply_subst` is already a
        // deep, fixpoint walk. So this was the one carrier where "apply σ" did not
        // mean what it says, and the asymmetry is what hid it.
        //
        // TERMINATION IS STRUCTURAL, not argued. The occurs-checks at the bind sites
        // (`unify_bind`, the `SuccessWithBindings` merge per WI-1017, the non-`Term`
        // fact bind per WI-649) make σ acyclic, and an earlier draft of this arm
        // rested on that plus a guard for the degenerate self-binding `vid ↦ Var(vid)`
        // that `compose` can synthesize (`{z↦w} ∘ {w↦z}`). That argument does not
        // cover the general cycle — `x ↦ Node(Var y)`, `y ↦ Node(Var x)`, or
        // `x ↦ Node(f(… Var x …))` — and the cost of being wrong here is not a wrong
        // answer but a STACK OVERFLOW on the resolver's per-step goal walk, since the
        // old `return Rc::clone(o)` terminated unconditionally and this does not
        // (found by /code-review). So the guard is the occurs-check itself: if the
        // bound occurrence still mentions `vid` ANYWHERE, splice it in raw exactly as
        // before rather than recursing into it. That covers the self-binding, the
        // two-cycle, and the nested cycle with one question, and it is the same
        // question `occurs_in_value` asks at the bind sites.
        //
        // Identity survives: `substitute_occurrence` returns `Rc::clone(occ)` when
        // nothing changed, so a bound occurrence with no substitutable leaf comes
        // back as the SAME `Rc` this arm used to return
        // (`value_fact_full_resolver_search_binds_node_as_value` pins that with
        // `Rc::ptr_eq`).
        Some(Value::Node(o)) => {
            let bound = Rc::clone(o);
            if kb.occurs_in_value(cur, &Value::Node(Rc::clone(&bound)), subst) {
                return bound;
            }
            return substitute_occurrence(kb, &bound, subst);
        }
        Some(Value::Term { id: t, .. }) => *t,
        // N20EZ: an answer link matched against a compound head subterm is a
        // `Value::Entity` spine over `Value::Var` leaves the body has since bound,
        // and `for_each_child` does not descend a `Spliced` value — so σ-APPLY the
        // spine's own leaves before splicing, or they ride into the match as
        // wildcards (the alias hole above, one level down). Guarded like the Node
        // arm: a spine that still mentions `cur` is spliced raw rather than recursed.
        Some(other @ (Value::Entity { .. } | Value::Tuple { .. })) => {
            let applied = if kb.occurs_in_value(cur, other, subst) {
                other.clone()
            } else {
                let other = other.clone();
                kb.reify_value(&other, subst)
            };
            return NodeOccurrence::new_expr(Expr::Spliced(applied), occ.span, occ.owner);
        }
        Some(other) => match scalar_value_expr(other) {
            Some(expr) => return NodeOccurrence::new_expr(expr, occ.span, occ.owner),
            // WI-1040 — a STRUCTURED non-`Term` value with no scalar form (a
            // requirement dictionary; an `Entity` / `Tuple` takes the σ-applying arm
            // above since N20EZ) rides into the occurrence tree as
            // `Expr::Spliced`, the carrier that exists for exactly this (WI-714: "a
            // `Spliced` occurrence carries a structured `Value`"). Every view arm
            // delegates through `spliced_value`, so the spliced node reads —
            // head, children, keys, bind-value, index-var — as the value it
            // carries, with no loss and no wrapper visible to a consumer.
            //
            // This REPLACES a panic that called itself unreachable ("the gate's
            // relational rules bind only term-shaped values"). It stopped being
            // unreachable the moment a rule-body goal could bind a variable to a
            // dictionary; discarding the binding would be the silent ⊥ the panic
            // was guarding against, and `Spliced` is the wiring the panic's own
            // text was waiting for.
            None => {
                return NodeOccurrence::new_expr(Expr::Spliced(other.clone()), occ.span, occ.owner)
            }
        },
    };
    // Bound to a (possibly compound) term: deep-apply σ CARRIER-NEUTRALLY (N20EZ —
    // the term-world `apply_subst` keeps a nested var whose binding is a
    // `Value::Var` alias or an `Entity` link, leaving it in the goal as a wildcard)
    // through `reify`, whose `fn_value` lowers an all-leaf result back to a
    // hash-consed term — so the goal keeps the `Term` carrier every reader folds
    // (a non-interning twin turned such goals into `Entity`s and the constraint
    // guard, the Bool hook and simp reassembly went blind; found by the full
    // suite). Then materialize: a term (nested unbound vars kept as `Expr::Var`),
    // a value-level var leaf, a scalar, or — when a nested binding is a spine — the
    // spliced value.
    //
    // WI-20260906-7YPGM NAMED THIS `reify` AS A SECOND INTERNING GOAL WALK BESIDE
    // `step_init`'s, AND IT IS NOT ONE — MEASURED, so the next reader does not have to
    // re-derive it. Instrumented with `kb.term_store_len()` either side of this call
    // and run over `wi_tests`: **31 084 entries, 0 that grew the store, 0 that rebuilt
    // an application at all** (the sibling `Entity`/`Tuple` arm above: 0 of both too).
    // The reason is structural rather than lucky — reaching here means σ bound this
    // occurrence's var to a `Value::Term`, and the compound bindings that would have a
    // var beneath them to move do not arrive on that carrier: an answer link is a
    // `Value::Var` / `Value::Entity` / an UNTOUCHED shared `Value::Term` since N20EZ,
    // and a fact match binds ground subterms. So `reify` here is a chase-and-
    // materialize, never a rebuild, and swapping it for the transient applier would
    // have turned ~31k materialized occurrences into `Expr::Spliced` spines for no
    // measured gain. 7YPGM therefore changed `step_init` ALONE.
    let applied = kb.reify(t, subst);
    match applied {
        // A structural type is the type value it is (proposal 055 §5): the variable was
        // bound by reading through a bracket's entry, `?v` of `nm(Box[V = ?v])` against
        // `nm(Box[V = (Int64) -> Int64])`, and [`Value::node`] unwraps the entry's node to
        // its term. Only the three forms an entry is written as: `extract`'s other forms
        // (`TypeVar(…)`, `Parameterized(…)`) are values of `TypeExtractor`, materialized below.
        Value::Term { id, .. }
            if super::typing::is_written_structural_type(kb, &super::term_view::TermIdView(id)) =>
        {
            structural_type_value_occ(kb, id, occ.span, occ.owner)
        }
        // A provider's dictionary with no variable in it stays the term it is: a node is made
        // for each place a part stands at, and a part stands at two in every level of a nested
        // type ([`TermStore::holds_var`]).
        //
        // [`TermStore::holds_var`]: crate::kb::term::TermStore::holds_var
        Value::Term { id } if is_closed_dictionary(kb, id) => {
            NodeOccurrence::new_expr(Expr::Spliced(Value::term(id)), occ.span, occ.owner)
        }
        Value::Term { id, .. } => materialize_from_handle(kb, id),
        Value::Node(o) => o,
        other => match scalar_value_expr(&other) {
            Some(expr) => NodeOccurrence::new_expr(expr, occ.span, occ.owner),
            None => NodeOccurrence::new_expr(Expr::Spliced(other), occ.span, occ.owner),
        },
    }
}

/// Is term `t` a runtime `Dictionary` that holds no variable?
fn is_closed_dictionary(kb: &KnowledgeBase, t: TermId) -> bool {
    match kb.get_term(t) {
        // `impl` is a named child, which most terms bound here have none of.
        Term::Fn { functor, named_args, .. } if !named_args.is_empty() && !kb.terms.holds_var(t) => {
            super::term_view::dictionary_view_syms(kb).is_some_and(|(ctor, _)| ctor == *functor)
        }
        _ => false,
    }
}

/// Map a *scalar* `Value` to its `Expr::Const` leaf — shared with
/// `simp_rewrite::subst_visit`. Returns `None` for non-scalar values
/// (`Node`/`Term` are handled by callers; structured/opaque values have no
/// `Const` form), letting each caller choose its own non-scalar policy.
pub(super) fn scalar_value_expr(v: &Value) -> Option<Expr> {
    Some(match v {
        Value::Int(n) => Expr::Const(Literal::Int(*n)),
        Value::BigInt(n) => Expr::Const(Literal::BigInt(n.clone())),
        Value::Float(f) => Expr::Const(Literal::Float(ordered_float::OrderedFloat(*f))),
        Value::Bool(b) => Expr::Const(Literal::Bool(*b)),
        Value::Str(s) => Expr::Const(Literal::String(s.clone())),
        // WI-109: a value-level logic variable has a direct `Expr::Var` leaf
        // — so an occurrence var bound to a `Value::Var` reconstructs as a
        // variable rather than tripping the caller's non-scalar policy.
        Value::Var(var) => Expr::Var(*var),
        // Same reconstruction for the other leaf — `Expr::Ref` is its twin.
        // Without it `subst_var_leaf` PANICS on this carrier and
        // `simp_rewrite`'s `unwrap_or(Expr::Bottom)` silently rewrites a redex
        // to bottom, five lines below the `Term::Ref` arm that works.
        Value::SymbolRef(s) => Expr::Ref(*s),
        _ => return None,
    })
}

fn subst_vec(
    kb: &mut KnowledgeBase,
    items: &[Rc<NodeOccurrence>],
    subst: &Substitution,
) -> (Vec<Rc<NodeOccurrence>>, bool) {
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len());
    for c in items {
        let r = substitute_occurrence(kb, c, subst);
        changed |= !Rc::ptr_eq(&r, c);
        out.push(r);
    }
    (out, changed)
}

fn subst_named(
    kb: &mut KnowledgeBase,
    items: &[(Symbol, Rc<NodeOccurrence>)],
    subst: &Substitution,
) -> (Vec<(Symbol, Rc<NodeOccurrence>)>, bool) {
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len());
    for (s, c) in items {
        let r = substitute_occurrence(kb, c, subst);
        changed |= !Rc::ptr_eq(&r, c);
        out.push((*s, r));
    }
    (out, changed)
}

// ── Materialization from KB-encoded handle tree ─────────────────

/// Materialize a NodeOccurrence from a stored expression term.
/// WI-251: the legacy `Handle(Occurrence, _)` wrapper is gone — every
/// child slot in the Term tree holds its inner expression term
/// directly. Spans come from `kb.term_span()` (populated by
/// `load.rs::create_occurrence`); when the term wasn't recorded, the
/// wrapping NodeOccurrence carries a zero span.
///
/// WI-253 — fully iterative via explicit work + result stacks. The
/// recursive trio (`materialize_from_handle` → `expr_from_term` →
/// `handle_child`) was ~3 host stack frames per source nesting
/// level, blowing Rust's default 2 MiB debug-build thread stack on
/// the 624-line typing-pass spec. The iterative version runs in
/// constant host stack regardless of source nesting; the loop builds
/// Exprs bottom-up by popping completed children off `results`.
pub fn materialize_from_handle(kb: &KnowledgeBase, root: TermId) -> Rc<NodeOccurrence> {
    run_rebuild(kb, Src::Term(root), &Rebuild::default())
}

/// WI-753 — MATERIALIZE A TERM THAT HAS NO PARSE NODE OF ITS OWN, AT THE SITE THAT WROTE IT.
///
/// A canonical type value the loader LOWERED rather than converted — a written effect row
/// `{}` becomes the interned `effects_rows(…)` — is a hash-consed term by design, and its
/// occurrence is that term's. What it must not take is the term's LOCATION: `term_spans`
/// is keyed on the hash-consed id and first-write-wins across files, so every `{}` in the
/// KB answered with the first one's offset (or none). Every node built here is located at
/// `site`, the written value's own span.
pub(crate) fn materialize_at(kb: &KnowledgeBase, root: TermId, site: SourceSpan) -> Rc<NodeOccurrence> {
    run_rebuild(
        kb,
        Src::Term(root),
        &Rebuild {
            site: Some(site),
            ..Rebuild::default()
        },
    )
}

/// Proposal 055 §5 — the node of a STRUCTURAL type where a value goes: a tuple type, an
/// arrow type or an effect row written as a bracket's entry (`Box[V = (Int64) -> Int64]`),
/// or a variable bound to one spliced back. It has no head to classify it by and nothing
/// to evaluate, so the node carries the type as the value it is, typed `Type`.
/// Materialized from its term instead, it is a construction in the type meta-language,
/// whose own leaves are sort names no walk classified.
///
/// A program that loads without the standard library has no `Type`; the typer then
/// reports the node as one it has no type for.
pub(crate) fn structural_type_value_occ(
    kb: &mut KnowledgeBase,
    type_tid: TermId,
    site: SourceSpan,
    owner: Option<Symbol>,
) -> Rc<NodeOccurrence> {
    let occ = NodeOccurrence::new_expr(Expr::Spliced(Value::term(type_tid)), site, owner);
    if let Some(type_ty) = kb.try_make_sort_ref_by_name("anthill.prelude.Type") {
        occ.set_inferred_type(Value::term(type_ty));
    }
    occ
}

/// WI-753 — MATERIALIZE A LOWERING'S WRAPPER AROUND A CHILD THE LOADER BUILT.
///
/// A lowering may TRANSFORM a written child rather than merely convert it —
/// `wrap_bare_option_value` turns a bare value at an `Option[..]` field into `some(value)`
/// — so the lowered term is a wrapper the author never wrote around the term the child
/// converted to. The wrapper is read from `root` and located at `site` (the written
/// child's span: it has no node of its own); wherever the walk meets `inner`, the
/// converted child, it places `node` — built from the parse tree, spans and `dot_chain`
/// its own — instead of re-deriving it from the term.
///
/// `None` when `root` does not contain `inner`: a transform that REPLACED the child
/// rather than wrapping it has no node to keep, and the caller must say so rather than
/// guess.
pub(crate) fn materialize_around(
    kb: &KnowledgeBase,
    root: TermId,
    inner: TermId,
    node: Rc<NodeOccurrence>,
    site: SourceSpan,
) -> Option<Rc<NodeOccurrence>> {
    if !term_contains(kb, root, inner) {
        return None;
    }
    Some(run_rebuild(
        kb,
        Src::Term(root),
        &Rebuild {
            site: Some(site),
            splice: Some((inner, node)),
            ..Rebuild::default()
        },
    ))
}

/// Does `root` contain `inner` (itself included)? Iterative, like the walk it guards.
fn term_contains(kb: &KnowledgeBase, root: TermId, inner: TermId) -> bool {
    let mut stack = vec![root];
    while let Some(t) = stack.pop() {
        if t == inner {
            return true;
        }
        stack.extend(kb.get_term(t).subterms());
    }
    false
}

/// What one materializing walk is told beyond the root. Every field defaults to "nothing",
/// which is the bare [`materialize_from_handle`].
///
/// WI-753: there were two more — per-atom `spans` and `dot_chains` tables keyed on the KB
/// `TermId`, which located a rule-body node re-derived from its lowered term (WI-1039,
/// WI-20260902-4NEKZ). A hash-consed key is many-to-one, so two identical siblings got one
/// span; the loader now builds every written node from its parse node and materializes
/// only what has none (a lowering's wrapper, a canonical row, a synthesized constructor),
/// which `site` locates.
#[derive(Default)]
struct Rebuild {
    /// The site every node is located at — asked BEFORE the cross-file `term_spans`
    /// (WI-753).
    site: Option<SourceSpan>,
    /// A term the walk does not descend into: it places the node instead (WI-753).
    splice: Option<(TermId, Rc<NodeOccurrence>)>,
}

/// WI-753 — REBUILD AN OCCURRENCE THE LOADER BUILT FROM ITS PARSE NODE into the form it
/// denotes. A reflect form written as DATA in a rule body (`if_expr(cond: ?c, …)`,
/// `var_ref(name: ?n)`) is built by the loader as a structural application over children it
/// built natively; this reads that application through the same arms a stored term takes
/// ([`visit_fn`]) and REUSES its children — their spans included. A node that is not such an
/// application comes back unchanged.
pub(crate) fn rebuild_reflect_node(kb: &KnowledgeBase, node: Rc<NodeOccurrence>) -> Rc<NodeOccurrence> {
    run_rebuild(kb, Src::Node(node), &Rebuild::default())
}

/// The work-stack walk both entry points run. Iterative (WI-253): constant host stack
/// whatever the nesting.
fn run_rebuild(kb: &KnowledgeBase, root: Src, ctx: &Rebuild) -> Rc<NodeOccurrence> {
    let mut work: Vec<WorkOp> = vec![WorkOp::Visit(root)];
    let mut results: Vec<Rc<NodeOccurrence>> = Vec::new();

    while let Some(op) = work.pop() {
        match op {
            WorkOp::Visit(Src::Term(t)) => {
                visit_term(kb, t, ctx, &mut work, &mut results)
            }
            WorkOp::Visit(Src::Node(n)) => visit_node(kb, n, &mut work, &mut results),
            WorkOp::Build(frame) => build_frame(kb, frame, &mut results),
        }
    }

    debug_assert_eq!(
        results.len(),
        1,
        "materialize_from_handle: expected exactly one result on the stack, got {}",
        results.len(),
    );
    results.pop().expect("root produced no NodeOccurrence")
}

/// WI-304: build the LEAF `NodeOccurrence` for a single op-body Term — the
/// native counterpart to the leaf arms of `visit_term` / `visit_fn`. The
/// op-body loader calls this directly as it converts each parse-IR leaf into
/// its KB Term, so the op body no longer round-trips through the lossy
/// term→occurrence re-walk in `materialize_from_handle`.
///
/// Only genuine leaves reach here: `Const`/`Var`/`Ref`/`Ident`/`Bottom`, and
/// the *concrete* reflect literal/var-ref forms (`int_lit(value: <Const>)`,
/// `var_ref(name: <Ref>)`) the loader emits for op-body literals. Any other
/// `Term::Fn` — or a literal/var-ref with a non-leaf payload — is a bug (an
/// op body never produces a reflection *pattern*); we panic.
///
/// WI-20260819-33H3P — THE SPAN IS A PARAMETER, NOT A LOOKUP, and that is the whole
/// point of the signature. It used to read `kb.term_span(t)`, which asks the WRONG
/// QUESTION: that table is keyed by the HASH-CONSED `TermId` and filled first-write-wins
/// (`create_occurrence`), while a leaf OCCURRENCE is a per-SITE thing. `var_ref(name:
/// Ref(p))` is ONE term for every mention of `p`, and a rule reference's is one term for
/// every mention in the whole KB — so the lookup answered "where was this term FIRST
/// seen", and every later occurrence of it inherited that. Four measured faces, all one
/// root: a SYNTHESIZED receiver (`p.join(q, λ)`, no parse node at all) got `SourceId(0)
/// 0..0` and rendered `1:1`; a second DOT mention of one binder took the first's span; the
/// same program spelled WITHOUT the dot (`join(p, q, λ)` after `takeN(p, 9)`) did too, so a
/// receiver-only repair was defeated by a keystroke; and a rule cited from TWO FILES was
/// reported at an offset from the other one, which — since a load error's FILE is stamped
/// separately, per operation body (WI-745) — rendered a line that does not exist in the
/// file it named. All four are arms of `wi_33h3p_dot_call_receiver_span_test`.
///
/// Callers therefore pass the PARSE node's own span (`Loader::push_leaf_occ`), and
/// `kb.term_spans` keeps serving its other readers untouched.
pub(crate) fn build_expr_leaf(
    kb: &KnowledgeBase,
    t: TermId,
    span: SourceSpan,
) -> Rc<NodeOccurrence> {
    let expr = match kb.get_term(t).clone() {
        Term::Const(lit) => Expr::Const(lit),
        Term::Var(v) => Expr::Var(v),
        Term::Ref(s) => Expr::Ref(s),
        Term::Ident(s) => Expr::Ident(s),
        Term::Bottom => Expr::Bottom,
        Term::Fn {
            functor,
            named_args,
            ..
        } => {
            match ReflectForm::of(kb, functor) {
                Some(
                    ReflectForm::IntLit
                    | ReflectForm::FloatLit
                    | ReflectForm::BigIntLit
                    | ReflectForm::StringLit
                    | ReflectForm::BoolLit,
                ) => {
                    match get_named_arg(kb, &named_args, "value").map(|v| kb.get_term(v)) {
                        Some(Term::Const(lit)) => Expr::Const(lit.clone()),
                        other => {
                            panic!("build_expr_leaf: literal form with non-Const value: {other:?}",)
                        }
                    }
                }
                Some(ReflectForm::VarRef) => match named_ref(kb, &named_args, "name") {
                    Some(name) => Expr::VarRef { name },
                    None => panic!("build_expr_leaf: var_ref with non-Ref name"),
                },
                form => panic!(
                    "build_expr_leaf: non-leaf Term::Fn `{}` reached the leaf builder ({form:?})",
                    kb.qualified_name_of(functor),
                ),
            }
        }
        Term::ParseAux(_) => panic!("build_expr_leaf: Term::ParseAux reached leaf builder"),
    };
    NodeOccurrence::new_expr(expr, span, None)
}

/// A work-stack item. `Visit` examines a TermId and either pushes a
/// completed leaf NodeOccurrence onto `results`, or pushes a `Build`
/// frame followed by `Visit`s for each child (in reverse order so
/// they pop in source order). `Build` pops the completed children
/// from `results` and assembles the parent NodeOccurrence.
enum WorkOp {
    Visit(Src),
    Build(BuildFrame),
}

/// WI-753 — ONE CHILD OF A FORM BEING REBUILT INTO AN OCCURRENCE, on whichever carrier it
/// rides: a stored hash-consed term, or an occurrence the loader already built from its own
/// parse node. Every read of a form's slots — a field by name, a symbol, a literal, a list,
/// an `Option` payload — goes through [`TermView`], which both carriers implement, so ONE
/// rebuild ([`visit_fn`], [`param_occurrence`]) serves both, and a node the loader built is
/// read in place: never lowered to a term only to be rebuilt from it.
///
/// That round trip is what WI-753 removes. A hash-consed `TermId` is shared by every
/// structurally identical subterm, so a node rebuilt from one had to look its location up by
/// a key many sites share: two identical siblings got one span, and a miss fell back to the
/// cross-file, first-write-wins `kb.term_spans`. A `Node` child keeps the span it was built
/// with.
#[derive(Clone, Debug)]
pub(crate) enum Src {
    Term(TermId),
    Node(Rc<NodeOccurrence>),
}

impl Src {
    fn from_item(item: ViewItem<'_>) -> Src {
        match item {
            ViewItem::Term(t) => Src::Term(t),
            ViewItem::Node(n) => Src::Node(n),
            ViewItem::Value(v) => Src::from_value(v.clone()),
            ViewItem::Owned(v) => Src::from_value(v),
        }
    }

    fn from_value(v: Value) -> Src {
        match v {
            Value::Term { id, .. } => Src::Term(id),
            Value::Node(n) => Src::Node(n),
            // Any other value carrier rides an occurrence as itself (`Expr::Spliced`
            // views through to the value, so its shape is still readable).
            other => Src::Node(NodeOccurrence::new_expr(Expr::Spliced(other), empty_span(), None)),
        }
    }

    fn head(&self, kb: &KnowledgeBase) -> ViewHead {
        match self {
            Src::Term(t) => t.head(kb),
            Src::Node(n) => n.head(kb),
        }
    }

    /// The named argument whose LOCAL name is `name` (the matching rule `get_named_arg`
    /// applies to a term).
    fn field(&self, kb: &KnowledgeBase, name: &str) -> Option<Src> {
        match self {
            Src::Term(t) => t.named_field(kb, name).map(Src::from_item),
            Src::Node(n) => n.named_field(kb, name).map(Src::from_item),
        }
    }

    fn pos_arg(&self, kb: &KnowledgeBase, i: usize) -> Option<Src> {
        match self {
            Src::Term(t) => t.pos_arg(kb, i).map(Src::from_item),
            Src::Node(n) => n.pos_arg(kb, i).map(Src::from_item),
        }
    }

    fn named_arg(&self, kb: &KnowledgeBase, sym: Symbol) -> Option<Src> {
        match self {
            Src::Term(t) => t.named_arg(kb, sym).map(Src::from_item),
            Src::Node(n) => n.named_arg(kb, sym).map(Src::from_item),
        }
    }

    fn named_keys(&self, kb: &KnowledgeBase) -> Vec<Symbol> {
        match self {
            Src::Term(t) => t.named_keys(kb),
            Src::Node(n) => n.named_keys(kb),
        }
    }

    /// The positional arguments, in order.
    fn pos_args(&self, kb: &KnowledgeBase) -> Vec<Src> {
        let n = match self.head(kb) {
            ViewHead::Functor { pos_arity, .. } => pos_arity,
            _ => 0,
        };
        (0..n).filter_map(|i| self.pos_arg(kb, i)).collect()
    }

    /// The named arguments, in the carrier's canonical order.
    fn named_args(&self, kb: &KnowledgeBase) -> Vec<(Symbol, Src)> {
        self.named_keys(kb)
            .into_iter()
            .filter_map(|k| self.named_arg(kb, k).map(|v| (k, v)))
            .collect()
    }

    /// A NAME: a bare reference (`Ref(s)`, which heads as a nullary functor) or an
    /// identifier. What `named_ref` read off a `Term::Ref` / `Term::Ident`.
    /// Is this a REFERENCE — a stored `Term::Ref`, or an `Expr::Ref` node?
    ///
    /// `TermView` heads `Ref(S)` and a stored nullary `Fn{S,[],[]}` alike (both are
    /// `Functor{S, 0, 0}`), but they are two terms: for a sort, `Fn{S}` is the concrete
    /// spec identity and `Ref(S)` the dispatch wildcard (WI-511's canon). Every reader
    /// that turned a `Term::Ref` into `Expr::Ref` — or a name out of one — asks this, so
    /// a nullary `Fn` keeps reading as the application it is.
    fn is_ref(&self, kb: &KnowledgeBase) -> bool {
        match self {
            Src::Term(t) => matches!(kb.get_term(*t), Term::Ref(_)),
            Src::Node(n) => matches!(n.as_expr(), Some(Expr::Ref(_))),
        }
    }

    fn symbol(&self, kb: &KnowledgeBase) -> Option<Symbol> {
        match self.head(kb) {
            ViewHead::Ident(s) => Some(s),
            _ => self.ref_symbol(kb),
        }
    }

    /// A REFERENCE only — not an identifier: the payload an argument LABEL carries
    /// (`ApplyArg(name: some(Ref(k)), …)`), which is never written as a bare identifier.
    fn ref_symbol(&self, kb: &KnowledgeBase) -> Option<Symbol> {
        match self.head(kb) {
            ViewHead::Functor {
                functor: s,
                pos_arity: 0,
                named_arity: 0,
            } if self.is_ref(kb) => Some(s),
            _ => None,
        }
    }

    fn literal(&self, kb: &KnowledgeBase) -> Option<Literal> {
        match self.head(kb) {
            ViewHead::Const(lit) => Some(lit),
            _ => None,
        }
    }

    fn functor(&self, kb: &KnowledgeBase) -> Option<Symbol> {
        self.head(kb).functor_sym()
    }

    /// Is this an application (with or without arguments) — the shape a `Term::Fn` has?
    fn is_application(&self, kb: &KnowledgeBase) -> bool {
        self.functor(kb).is_some()
    }

    /// The payload of a `some(…)`, `None` for anything else — `unwrap_option`'s reading.
    fn unwrap_some(&self, kb: &KnowledgeBase) -> Option<Src> {
        let f = self.functor(kb)?;
        if kb.local_name_of(f) != "some" {
            return None;
        }
        self.pos_arg(kb, 0)
            .or_else(|| self.named_keys(kb).first().and_then(|k| self.named_arg(kb, *k)))
    }

    /// The elements of a `cons(head, tail) | nil` spine — `list_to_vec`'s reading — or of a
    /// list literal an occurrence carries. Anything else is no list and yields nothing, as
    /// `list_to_vec` does for a variable.
    fn list(&self, kb: &KnowledgeBase) -> Vec<Src> {
        if let Src::Node(n) = self {
            if let Some(Expr::ListLit(items)) = n.as_expr() {
                return items.iter().cloned().map(Src::Node).collect();
            }
        }
        let mut items = Vec::new();
        let mut cur = self.clone();
        loop {
            let Some(f) = cur.functor(kb) else { break };
            match kb.local_name_of(f) {
                "cons" => {
                    if let Some(h) = cur.field(kb, "head").or_else(|| cur.pos_arg(kb, 0)) {
                        items.push(h);
                    }
                    match cur.field(kb, "tail").or_else(|| cur.pos_arg(kb, 1)) {
                        Some(t) => cur = t,
                        None => break,
                    }
                }
                _ => break,
            }
        }
        items
    }

    /// The span a node built from this source carries: an occurrence's own, or — for a term,
    /// which has none of its own here — the caller's.
    fn span_or(&self, fallback: SourceSpan) -> SourceSpan {
        match self {
            Src::Node(n) => n.span,
            Src::Term(_) => fallback,
        }
    }
}

/// Parent-assembly metadata captured at Visit time so the matching
/// `Build` step can re-shape the popped child NodeOccurrences into
/// the right `Expr` variant.
pub(crate) enum BuildFrame {
    /// Empty / missing slot — push a synthesized Bottom occurrence.
    Bottom,
    /// `syntax` on the five compound forms: built by the loader from the syntax (the
    /// `compound_syntax` field), not from a term.
    If {
        span: SourceSpan,
        syntax: bool,
    },
    /// WI-819: NO `type_annotation`. A `let`'s `: T` is attached to the PATTERN
    /// TERM by the loader (`Loader::annotate_let_pattern`) before this frame is
    /// built, and `term_to_param_occurrence` reads it from there into the pattern
    /// occurrence's one annotation slot — so the term is the single source and
    /// the two carriers cannot disagree by construction.
    ///
    /// An annotation written through a type alias is the one case the term cannot
    /// say in full: it has no place for the name. The loader then hands `pattern`
    /// over as the occurrence, its annotation slot holding the type as written
    /// ([`written_pattern_annotation`]) — the same slot, filled from the same
    /// lowering as the term.
    Let {
        span: SourceSpan,
        pattern: Src,
        syntax: bool,
    },
    Lambda {
        span: SourceSpan,
        param: Src,
        syntax: bool,
    },
    /// In-body / control-flow proof (WI-538). Children on the result
    /// stack are `[body, conclude?]`; the resolved target / strategy /
    /// using clauses are carried here.
    Proof {
        span: SourceSpan,
        target: Symbol,
        strategy: Option<Symbol>,
        using: Vec<Symbol>,
        has_conclude: bool,
        syntax: bool,
    },
    Match {
        span: SourceSpan,
        branches: Vec<BranchMeta>,
        syntax: bool,
    },
    Apply {
        span: SourceSpan,
        functor: Symbol,
        pos_count: usize,
        named_keys: Vec<Symbol>,
        type_args: Vec<(Option<Symbol>, Value)>,
        /// WI-20260829-W6JH0 — proposal 035 form (3)'s companion-receiver type.
        recv_type: Option<Value>,
        /// Written without parentheses — see `NodeKind::Expr`'s `paren_less`.
        paren_less: bool,
        /// The converter's desugaring of a dot — see `NodeKind::Expr`'s `dot_chain`.
        dot_chain: bool,
    },
    Constructor {
        span: SourceSpan,
        name: Symbol,
        pos_count: usize,
        named_keys: Vec<Symbol>,
        /// WI-762 — see [`Expr::Constructor::from_projection`]. Only the loader
        /// (which can read the parse store's provenance) ever sets this true.
        from_projection: bool,
        /// The receiver the construction is called at — see [`Expr::Constructor`]'s
        /// field of the name.
        recv_type: Option<Value>,
        /// The bracket written on the constructor — see [`Expr::Constructor`]'s field of
        /// the name.
        type_args: Vec<(Option<Symbol>, Value)>,
    },
    /// Proposal 055 — an APPLIED nominal type value (`Cell[V = Int64]`) in value
    /// position. Only the loader builds it, because only the loader can read the
    /// parse store's bracket-surface provenance; the bare form needs no frame (it
    /// has no children) and is built directly at its leaf site.
    TypeValue {
        span: SourceSpan,
        head: Symbol,
        pos_count: usize,
        named_keys: Vec<Symbol>,
    },
    /// `dot_apply(receiver, name, args)` — the receiver is the single child
    /// visited after the args, so it pops last (see `build_frame`).
    DotApply {
        span: SourceSpan,
        name: Symbol,
        pos_count: usize,
        named_keys: Vec<Symbol>,
        /// Written without parentheses — see `NodeKind::Expr`'s `paren_less`.
        paren_less: bool,
        /// The bracket written on the dot ([`Expr::DotApply`]'s `type_args`).
        type_args: Vec<(Option<Symbol>, Value)>,
    },
    ApplyWithin {
        span: SourceSpan,
        functor: Symbol,
        pos_count: usize,
        named_keys: Vec<Symbol>,
        requirements_count: usize,
        type_args: Vec<(Option<Symbol>, Value)>,
    },
    RequirementAtSort {
        span: SourceSpan,
        slot: i64,
    },
    Dictionary {
        span: SourceSpan,
        impl_sort: Symbol,
        sub_count: usize,
        labels: Option<Rc<[Symbol]>>,
        at: Option<TermId>,
        ops: crate::eval::dictionary::DictionaryOps,
    },
    ListLit {
        span: SourceSpan,
        count: usize,
    },
    SetLit {
        span: SourceSpan,
        count: usize,
    },
    /// A `TupleLiteral`'s elements ride in `named_args` (positional surface
    /// `(a, b)` becomes `_1`/`_2` labels; declared names stay) — so the frame
    /// carries the keys, like `UnknownFn`. `pos_count` covers any positional
    /// elements (always 0 for the converter's shape, kept for faithfulness).
    TupleLit {
        span: SourceSpan,
        pos_count: usize,
        named_keys: Vec<Symbol>,
    },
    /// Fallback for unknown `Term::Fn` shapes — treated as a generic
    /// Apply with the functor as-is. `pos_count` and `named_keys`
    /// follow the original `Term::Fn` arg arrangement (not the
    /// ApplyArg cons-list shape used by recognised forms).
    UnknownFn {
        span: SourceSpan,
        functor: Symbol,
        pos_count: usize,
        named_keys: Vec<Symbol>,
        /// WI-20260902-4NEKZ follow-up — the citation bit of the node being rebuilt: its
        /// own `is_dot_chain()` for a node the loader built, `false` for a materialized
        /// term (WI-753).
        dot_chain: bool,
        /// The call's own bracket, read off the term's `anthill.reflect.type_arg` slot
        /// ([`occ_build_apply`] writes it there; WI-20261129-ZY2BQ reads it back).
        type_args: Vec<(Option<Symbol>, Value)>,
    },
}

pub(crate) struct BranchMeta {
    pub(crate) pattern: Src,
    pub(crate) has_guard: bool,
    pub(crate) span: SourceSpan,
}

fn visit_term(
    kb: &KnowledgeBase,
    t: TermId,
    ctx: &Rebuild,
    work: &mut Vec<WorkOp>,
    results: &mut Vec<Rc<NodeOccurrence>>,
) {
    if let Some((inner, node)) = &ctx.splice {
        if *inner == t {
            results.push(Rc::clone(node));
            return;
        }
    }
    // The caller's SITE first (WI-753): where both answer, it is the written site while
    // `term_spans` is first-write-wins over a hash-consed key shared with every other file.
    let span = ctx
        .site
        .or_else(|| kb.term_span(t))
        .unwrap_or_else(empty_span);
    let term = kb.get_term(t).clone();
    match term {
        Term::Const(lit) => results.push(NodeOccurrence::new_expr(Expr::Const(lit), span, None)),
        Term::Var(v) => results.push(NodeOccurrence::new_expr(Expr::Var(v), span, None)),
        Term::Ref(s) => results.push(NodeOccurrence::new_expr(Expr::Ref(s), span, None)),
        Term::Ident(s) => results.push(NodeOccurrence::new_expr(Expr::Ident(s), span, None)),
        Term::Bottom => results.push(NodeOccurrence::new_expr(Expr::Bottom, span, None)),
        Term::Fn { functor, .. } => {
            let form = ReflectForm::of(kb, functor);
            // A materialized term is never a citation the author wrote: every written
            // node is built by the loader, which stamps `dot_chain` of its own parse node
            // (WI-753 retired the per-atom table that stamped it here).
            let dot_chain = false;
            visit_fn(kb, &Src::Term(t), span, functor, form, dot_chain, work, results);
        }
        Term::ParseAux(_) => unreachable!(
            "parse-only Term::ParseAux variant reached node_occurrence materialization",
        ),
    }
}

/// Visit handler for `Term::Fn` cases — dispatches on the
/// functor's [`ReflectForm`]. Children to materialize get pushed as
/// `Visit` ops in REVERSE order (so the first child pops first), with
/// the matching `Build` frame pushed first (so it pops last).
#[allow(clippy::too_many_arguments)]
fn visit_fn(
    kb: &KnowledgeBase,
    src: &Src,
    span: SourceSpan,
    functor: Symbol,
    form: Option<ReflectForm>,
    dot_chain: bool,
    work: &mut Vec<WorkOp>,
    results: &mut Vec<Rc<NodeOccurrence>>,
) {
    // WI-20260902-4NEKZ follow-up — THE BIT IS ONLY READ ON THE `_` ARM, and nothing
    // structural guarantees a citation lands there. Of `build_frame`'s 15 arms exactly one
    // (`UnknownFn`) calls `new_expr_dot_chain`; the other 14 call `new_expr`, which
    // hardcodes `false`. That is safe because a citation's functor is
    // `anthill.reflect.field_access`, which is no [`ReflectForm`]. A keyed form that carried
    // a citation would drop the bit with no compile error and no diagnostic, and the
    // per-leaf cascade this ticket removed would come back GREEN. Per the repo's "prefer a
    // loud error over a silent skip", say so.
    debug_assert!(
        !dot_chain || form.is_none(),
        "dot_chain is set on a node keyed {form:?}, but only the `_` arm forwards the bit \
         to `push_unknown_fn` — this arm builds with `new_expr` and would drop it silently"
    );
    match form {
        Some(
            ReflectForm::IntLit
            | ReflectForm::FloatLit
            | ReflectForm::BigIntLit
            | ReflectForm::StringLit
            | ReflectForm::BoolLit,
        ) => {
            match src.field(kb, "value").and_then(|v| v.literal(kb)) {
                // Concrete op-body literal → the internal literal leaf.
                Some(lit) => {
                    results.push(NodeOccurrence::new_expr(Expr::Const(lit), span, None));
                }
                // Non-literal `value` ⇒ reflection data (a pattern such as
                // `int_lit(value: ?)`); keep it structural (WI-297) so
                // `occurrence_term` can match it.
                None => push_unknown_fn(kb, span, functor, src, dot_chain, work, results),
            }
        }
        Some(ReflectForm::VarRef) => {
            match src.field(kb, "name").and_then(|v| v.symbol(kb)) {
                Some(sym) => {
                    results.push(NodeOccurrence::new_expr(
                        Expr::VarRef { name: sym },
                        span,
                        None,
                    ));
                }
                // Non-name `name` (e.g. `var_ref(name: ?n)`) ⇒ reflection data;
                // keep structural (WI-297).
                None => push_unknown_fn(kb, span, functor, src, dot_chain, work, results),
            }
        }
        Some(ReflectForm::IfExpr) => {
            let cond = src.field(kb, "cond");
            let then_b = src.field(kb, "then_branch");
            let else_b = src.field(kb, "else_branch");
            work.push(WorkOp::Build(BuildFrame::If { span, syntax: false }));
            push_visit_or_bottom(work, else_b);
            push_visit_or_bottom(work, then_b);
            push_visit_or_bottom(work, cond);
        }
        Some(ReflectForm::LetExpr) => {
            let pattern = src.field(kb, "pattern").unwrap_or_else(|| src.clone());
            // WI-814: NO `type_name` read. WI-342 T8 deleted the WRITE side (the
            // `k_type_name` slot on the reflect `let_expr` term) because it was
            // write-only — the typer types a `let` from the occurrence, never
            // from the term. This reader outlived it, leaving a slot with no
            // producer anywhere in the workspace: half a deleted feature, which
            // is worse than either state. It made the two carriers disagree about
            // a `let`'s ARITY (the loader emits 3 named args, this could rebuild
            // one carrying a 4th), and a cross-carrier arity divergence is a
            // wrong answer, not a precision loss (WI-425).
            //
            // NOT to be confused with the PARSE-IR `type_name` key
            // (`parse/convert.rs`, WI-271), which is live and load-bearing: it
            // carries `let x: T = …` from source as a `Term::ParseAux(TypeExpr)`
            // and the loader lowers it onto the occurrence via
            // `type_expr_to_value`. Different namespace, different direction.
            // Deleting THAT would drop every let annotation.
            let value = src.field(kb, "value");
            let body = src.field(kb, "body");
            work.push(WorkOp::Build(BuildFrame::Let { span, pattern, syntax: false }));
            push_visit_or_bottom(work, body);
            push_visit_or_bottom(work, value);
        }
        Some(ReflectForm::LambdaExpr) => {
            let param = src.field(kb, "param").unwrap_or_else(|| src.clone());
            let body = src.field(kb, "body");
            work.push(WorkOp::Build(BuildFrame::Lambda { span, param, syntax: false }));
            push_visit_or_bottom(work, body);
        }
        Some(ReflectForm::ProofStmt) => {
            // WI-538: rebuild Expr::Proof from a stored `proof_stmt`
            // term (the inverse of the loader's BuildFrame::Proof). The
            // target/strategy/using clauses are leaf metadata; body and
            // optional conclude are the child occurrences.
            match src.field(kb, "target").and_then(|v| v.symbol(kb)) {
                Some(target) => {
                    let strategy = src.field(kb, "strategy").and_then(|v| v.symbol(kb));
                    // WI-814: the `proof_stmt` term DOES carry its `using`
                    // cites now, as a possibly-`nil` `List[Ident]`, so the
                    // rebuild recovers them instead of yielding an empty list.
                    // The former "citation metadata, not a child" reading was
                    // wrong: `proof Y using X` and `proof Y using Z` are
                    // different proofs, so dropping the premise set made the
                    // term an INCOMPLETE representation, and a rebuild silently
                    // returned a proof that was not the one stored.
                    // A cite that is no symbol (`using: [?x]`) makes the term reflection
                    // data, not a proof this rebuild can make: it is kept structural, as a
                    // malformed `target` is below. Dropping the element built a proof
                    // citing fewer premises than the one stored (WI-20261221-0H36M; it was
                    // a debug assertion).
                    let using: Option<Vec<Symbol>> = src
                        .field(kb, "using")
                        .map(|l| l.list(kb))
                        .unwrap_or_default()
                        .iter()
                        .map(|t| t.symbol(kb))
                        .collect();
                    match using {
                        None => push_unknown_fn(kb, span, functor, src, dot_chain, work, results),
                        Some(using) => {
                            let conclude = src.field(kb, "conclude");
                            let body = src.field(kb, "body");
                            work.push(WorkOp::Build(BuildFrame::Proof {
                                span,
                                target,
                                strategy,
                                using,
                                has_conclude: conclude.is_some(),
                                syntax: false,
                            }));
                            if let Some(c) = conclude {
                                push_visit_or_bottom(work, Some(c));
                            }
                            push_visit_or_bottom(work, body);
                        }
                    }
                }
                // Malformed `proof_stmt(name: ?n)` ⇒ reflection data; keep
                // structural (mirrors the `var_ref` None arm).
                None => push_unknown_fn(kb, span, functor, src, dot_chain, work, results),
            }
        }
        Some(ReflectForm::MatchExpr) => {
            let scrutinee = src.field(kb, "scrutinee");
            let branches_src = src.field(kb, "branches");
            // Collect branch metadata + Visits in source order, then
            // push in reverse so the work stack pops them in order.
            let mut branches: Vec<BranchMeta> = Vec::new();
            let mut child_visits: Vec<WorkOp> = Vec::new();
            if let Some(list) = branches_src {
                for br in list.list(kb) {
                    if !br.is_application(kb) {
                        continue;
                    }
                    let pattern = br.field(kb, "pattern").unwrap_or_else(|| br.clone());
                    let body = br.field(kb, "body");
                    let guard_slot = br.field(kb, "guard").and_then(|opt| opt.unwrap_some(kb));
                    let has_guard = guard_slot.is_some();
                    let branch_span = empty_span();
                    branches.push(BranchMeta {
                        pattern,
                        has_guard,
                        span: branch_span,
                    });
                    // Push children in REVERSE of pop order: results
                    // stack will then have, top→bottom, b0_body,
                    // b0_guard?, b1_body, b1_guard?, ... Build's pop
                    // peels them off in source order branch-by-branch.
                    if let Some(g) = guard_slot {
                        child_visits.push(WorkOp::Visit(g));
                    }
                    child_visits.push(visit_or_bottom_op(body));
                }
            }
            work.push(WorkOp::Build(BuildFrame::Match { span, branches, syntax: false }));
            // Branches first (in reverse so pops in order), then scrutinee last (pops first).
            for v in child_visits.into_iter().rev() {
                work.push(v);
            }
            push_visit_or_bottom(work, scrutinee);
        }
        Some(ReflectForm::Apply) => {
            let fn_sym = src.field(kb, "fn").and_then(|v| v.symbol(kb)).unwrap_or(functor);
            let args_tid = src.field(kb, "args");
            let type_args = collect_type_args_src(kb, src.field(kb, "type_args"));
            push_apply_like_args(
                kb,
                args_tid,
                |span_, pos_count, named_keys| BuildFrame::Apply {
                    span: span_,
                    functor: fn_sym,
                    pos_count,
                    named_keys,
                    type_args: type_args.clone(),
                    // WI-20260829-W6JH0: this is `materialize_from_handle` — the TERM →
                    // occurrence direction — and the term twin deliberately does not carry
                    // a form-(3) receiver type (see `occurrence_to_term`'s arm), so there
                    // is nothing here to recover. Operation bodies are stored as
                    // occurrences and never make this round trip.
                    recv_type: None,
                    // A term carries no parse surface either.
                    paren_less: false,
                    dot_chain: false,
                },
                span,
                work,
            );
        }
        Some(ReflectForm::Constructor) => {
            let name = src.field(kb, "name").and_then(|v| v.symbol(kb)).unwrap_or(functor);
            let args_tid = src.field(kb, "args");
            push_apply_like_args(
                kb,
                args_tid,
                |span_, pos_count, named_keys| {
                    // WI-762: rematerialization from a KB term. A term carries no
                    // parse provenance, and a named tuple recovered from one IS a
                    // plain tuple — by the time anything materializes, a projection
                    // has already been resolved into a `project_run` call.
                    BuildFrame::Constructor {
                        span: span_,
                        name,
                        pos_count,
                        named_keys,
                        from_projection: false,
                        recv_type: None,
                        type_args: Vec::new(),
                    }
                },
                span,
                work,
            );
        }
        Some(ReflectForm::DotApply) => {
            let name = src.field(kb, "name").and_then(|v| v.symbol(kb)).unwrap_or(functor);
            let receiver = src.field(kb, "receiver");
            let args_tid = src.field(kb, "args");
            let (pos_count, named_keys, arg_visits) = collect_apply_arg_visits(kb, args_tid);
            work.push(WorkOp::Build(BuildFrame::DotApply {
                span,
                name,
                pos_count,
                named_keys,
                paren_less: false,
                type_args: Vec::new(),
            }));
            // Args first (reversed → pop in source order), receiver last so
            // it pops after the args in `build_frame`.
            for v in arg_visits.into_iter().rev() {
                work.push(v);
            }
            push_visit_or_bottom(work, receiver);
        }
        Some(ReflectForm::ApplyWithin) => {
            let fn_sym = src.field(kb, "fn").and_then(|v| v.symbol(kb)).unwrap_or(functor);
            let args_tid = src.field(kb, "args");
            let reqs_tid = src.field(kb, "requirements");
            let type_args = collect_type_args_src(kb, src.field(kb, "type_args"));
            // First collect args + requirements into reversed visit
            // slots, then push Build with the right counts.
            let (pos_count, named_keys, arg_visits) = collect_apply_arg_visits(kb, args_tid);
            let (req_count, req_visits) = collect_list_visits(kb, reqs_tid);
            work.push(WorkOp::Build(BuildFrame::ApplyWithin {
                span,
                functor: fn_sym,
                pos_count,
                named_keys,
                requirements_count: req_count,
                type_args,
            }));
            // Push requirements first (pop last), then args.
            for v in req_visits.into_iter().rev() {
                work.push(v);
            }
            for v in arg_visits.into_iter().rev() {
                work.push(v);
            }
        }
        Some(ReflectForm::RequirementAtSort) => {
            let chain = src.field(kb, "chain");
            let slot = src
                .field(kb, "slot")
                .and_then(|t| match t.literal(kb) {
                    Some(Literal::Int(n)) => Some(n),
                    _ => None,
                })
                .unwrap_or(0);
            work.push(WorkOp::Build(BuildFrame::RequirementAtSort { span, slot }));
            push_visit_or_bottom(work, chain);
        }
        // WI-1045 — the DICTIONARY construction node. Its functor is the
        // `anthill.realization.runtime.Dictionary` sort, the same one the VALUE
        // carries, and its children are read the same way: positional
        // sub-dictionaries, one named `impl` (`requirement-channel.md` §9).
        // `pos_args` directly, not `collect_list_visits` — the subs are positional
        // children here exactly as they are in the value, not a cons spine.
        //
        // Guarded on the SHAPE, not the last name segment, which every other arm
        // here keys on — and not on the symbol alone either.
        // `anthill.realization.runtime.Dictionary` is a PUBLIC, type-parameterized
        // sort (`sort S = ?`), so `Dictionary[S = Eq[Int64]]` is a legal thing to
        // write and lowers to a `Term::Fn` under this very symbol carrying a
        // `type_args` named arg. Admitting it on the symbol alone read the type
        // application as a requirement form: `impl` was absent so the fallback
        // pinned the `Dictionary` SORT as the provider, and the type arguments were
        // dropped — a dictionary over a non-provider where a type was written. The
        // shape test refuses it, and it falls through to the generic application
        // below, which is the right answer for a type application.
        None if is_dictionary_src(kb, functor, src) => {
            let impl_sort = src
                .field(kb, "impl")
                .and_then(|v| v.symbol(kb))
                .expect("is_dictionary_src just read `impl` off this node");
            let labels = dictionary_src_labels(kb, src).map(Rc::from);
            let at = dictionary_src_at(kb, src);
            let ops = dictionary_src_ops(kb, src)
                .expect("is_dictionary_src just read the `ops` this node holds, or none");
            let visits: Vec<WorkOp> = src.pos_args(kb).into_iter().map(WorkOp::Visit).collect();
            work.push(WorkOp::Build(BuildFrame::Dictionary {
                span,
                impl_sort,
                sub_count: visits.len(),
                labels,
                at,
                ops,
            }));
            for v in visits.into_iter().rev() {
                work.push(v);
            }
        }
        Some(ReflectForm::ListLiteral) => {
            // A `ListLiteral` term stores its elements as `pos_args` (see the
            // converter's `CollectionLiteral` build), NOT as a `cons`/`nil` spine
            // — so read them directly. `collect_list_visits` (a cons/nil walker)
            // would silently yield zero, dropping every element (the bug WI-027's
            // un-desugared `forall ?x in [a, b]` collection first exposed). A
            // `ListLiteral` never carries a tail (the `[h | t]` head-tail surface
            // was removed, WI-560), so `pos_args` is the complete element list.
            let visits: Vec<WorkOp> = src.pos_args(kb).into_iter().map(WorkOp::Visit).collect();
            let count = visits.len();
            work.push(WorkOp::Build(BuildFrame::ListLit { span, count }));
            for v in visits.into_iter().rev() {
                work.push(v);
            }
        }
        Some(ReflectForm::SetLiteral) => {
            // WI-559: a `SetLiteral` stores its elements as `pos_args` (the
            // converter's `SetLiteral` build uses `alloc_fn_term`, positional
            // only), exactly like `ListLiteral` — so read them directly.
            // `collect_list_visits` (a cons/nil walker) would silently yield
            // zero, dropping every element (the same pre-existing data-loss bug
            // WI-027 fixed for `ListLiteral`).
            let visits: Vec<WorkOp> = src.pos_args(kb).into_iter().map(WorkOp::Visit).collect();
            let count = visits.len();
            work.push(WorkOp::Build(BuildFrame::SetLit { span, count }));
            for v in visits.into_iter().rev() {
                work.push(v);
            }
        }
        Some(ReflectForm::TupleLiteral) => {
            // WI-559: a `TupleLiteral` stores its elements as `named_args` —
            // positional surface `(a, b)` becomes `_1`/`_2` labels, declared
            // names stay (see convert.rs `TupleLiteral` build) — NOT a cons/nil
            // spine, so `collect_list_visits` would silently drop every element.
            // Push pos then named exactly as `push_unknown_fn`/`pop_apply_like`
            // expect (named reversed, then pos reversed).
            let pos_args = src.pos_args(kb);
            let named_args = src.named_args(kb);
            let pos_count = pos_args.len();
            let named_keys: Vec<Symbol> = named_args.iter().map(|(s, _)| *s).collect();
            work.push(WorkOp::Build(BuildFrame::TupleLit {
                span,
                pos_count,
                named_keys,
            }));
            for (_, v) in named_args.into_iter().rev() {
                work.push(WorkOp::Visit(v));
            }
            for v in pos_args.into_iter().rev() {
                work.push(WorkOp::Visit(v));
            }
        }
        None => push_unknown_fn(kb, span, functor, src, dot_chain, work, results),
    }
}

/// WI-753 — a child the loader already built from its parse node. A STRUCTURAL application
/// whose functor [`visit_fn`] keys — a reflect form written as data, `if_expr(cond: ?c, …)` —
/// is read through the same arms a stored term takes, its children reused; anything else is
/// final and is kept exactly as built, with its own span.
fn visit_node(
    kb: &KnowledgeBase,
    n: Rc<NodeOccurrence>,
    work: &mut Vec<WorkOp>,
    results: &mut Vec<Rc<NodeOccurrence>>,
) {
    if let Some(Expr::Apply {
        functor, type_args, ..
    }) = n.as_expr()
    {
        if type_args.is_empty() {
            if let form @ Some(_) = ReflectForm::of(kb, *functor) {
                let functor = *functor;
                let span = n.span;
                let dot_chain = n.is_dot_chain();
                visit_fn(kb, &Src::Node(n), span, functor, form, dot_chain, work, results);
                return;
            }
        }
    }
    results.push(n);
}

/// Materialize an unrecognized `Term::Fn` as a generic *structural* occurrence
/// (`Expr::Apply`-shaped: functor + visited children, no Const/Ref leaf
/// collapse). Used for genuinely-unknown functors and — critically (WI-297) —
/// for reflect leaf-entity calls whose fields are non-literal: a reflection
/// *pattern* like `int_lit(value: ?)` or `var_ref(name: ?n)` must stay
/// structural so a rule body atom (`occurrence_term(?e, int_lit(value: ?))`)
/// survives loading. Collapsing those to `Const`/`VarRef`/`⊥` is only correct
/// for concrete op-body expressions, where the field is a literal/known name.
fn push_unknown_fn(
    kb: &KnowledgeBase,
    span: SourceSpan,
    functor: Symbol,
    src: &Src,
    dot_chain: bool,
    work: &mut Vec<WorkOp>,
    results: &mut Vec<Rc<NodeOccurrence>>,
) {
    // A node the loader built IS the structural application already (WI-753): keep it.
    if let Src::Node(n) = src {
        results.push(Rc::clone(n));
        return;
    }
    let pos_args = src.pos_args(kb);
    let mut named_args = src.named_args(kb);
    // WI-20261129-ZY2BQ — A STORED CALL'S BRACKET IS ITS BRACKET AGAIN. [`occ_build_apply`]
    // writes a call's type arguments under the `anthill.reflect.type_arg` key, which no
    // argument label can spell; read back as an argument, the call would carry a
    // parameter its operation does not have and could not be run (`put(empty[K = String,
    // V = Int64], "a", 1)`, a map a fact holds). The inverse of that writer, so the two
    // carriers of one call read alike.
    let bracket_key = kb.try_resolve_symbol("anthill.reflect.type_arg");
    let type_args = match bracket_key.and_then(|key| named_args.iter().position(|(k, _)| *k == key)) {
        Some(at) => {
            let (_, list) = named_args.remove(at);
            collect_type_args_src(kb, Some(list))
        }
        None => Vec::new(),
    };
    let pos_count = pos_args.len();
    let named_keys: Vec<Symbol> = named_args.iter().map(|(s, _)| *s).collect();
    work.push(WorkOp::Build(BuildFrame::UnknownFn {
        span,
        functor,
        pos_count,
        named_keys,
        dot_chain,
        type_args,
    }));
    for (_, v) in named_args.into_iter().rev() {
        work.push(WorkOp::Visit(v));
    }
    for v in pos_args.into_iter().rev() {
        work.push(WorkOp::Visit(v));
    }
}

/// Walk a cons-list of `ApplyArg(name, value)` entities and produce
/// `(pos_count, named_keys, visits)` for the apply-like Build path.
/// `pos_count + named_keys.len()` equals the number of Visits the
/// caller must push to feed the matching Build frame.
fn collect_apply_arg_visits(
    kb: &KnowledgeBase,
    list: Option<Src>,
) -> (usize, Vec<Symbol>, Vec<WorkOp>) {
    let mut pos_count = 0usize;
    let mut named_keys: Vec<Symbol> = Vec::new();
    let mut visits: Vec<WorkOp> = Vec::new();
    let Some(list) = list else {
        return (0, named_keys, visits);
    };
    for (arg_name, value) in apply_arg_entries_src(kb, &list) {
        match arg_name {
            None => {
                pos_count += 1;
                visits.push(visit_or_bottom_op(value));
            }
            Some(s) => {
                named_keys.push(s);
                visits.push(visit_or_bottom_op(value));
            }
        }
    }
    (pos_count, named_keys, visits)
}

/// The entries of a reflect `args: List[ApplyArg]` slot, in list order: each argument's
/// label (`None` for a positional one) and its `value` term. The ONE reader of that layout,
/// shared by [`collect_apply_arg_visits`] and the loader's native `dot_apply` builder
/// (WI-753), so the two cannot disagree about which argument is named.
pub(crate) fn apply_arg_entries(
    kb: &KnowledgeBase,
    list_tid: TermId,
) -> Vec<(Option<Symbol>, Option<TermId>)> {
    apply_arg_entries_src(kb, &Src::Term(list_tid))
        .into_iter()
        .map(|(name, value)| {
            let value = value.and_then(|v| match v {
                Src::Term(t) => Some(t),
                // A stored list's elements are stored terms.
                Src::Node(_) => None,
            });
            (name, value)
        })
        .collect()
}

/// [`apply_arg_entries`] on either carrier.
fn apply_arg_entries_src(kb: &KnowledgeBase, list: &Src) -> Vec<(Option<Symbol>, Option<Src>)> {
    list.list(kb)
        .into_iter()
        .filter_map(|arg| {
            if !arg.is_application(kb) {
                return None;
            }
            let value = arg.field(kb, "value");
            let arg_name = arg
                .field(kb, "name")
                .and_then(|t| t.unwrap_some(kb))
                .and_then(|t| t.ref_symbol(kb));
            Some((arg_name, value))
        })
        .collect()
}


/// WI-20261129-ZY2BQ — the bracket a STORED call carries in its `anthill.reflect.type_arg`
/// slot ([`occ_build_apply`], and the loader's fact conversion), as the entries an
/// occurrence's `type_args` holds. `None` for a term that is no application or carries none.
pub(crate) fn stored_call_bracket(kb: &KnowledgeBase, term: TermId) -> Option<Vec<(Option<Symbol>, Value)>> {
    let key = kb.try_resolve_symbol("anthill.reflect.type_arg")?;
    let Term::Fn { named_args, .. } = kb.get_term(term) else {
        return None;
    };
    let (_, list) = named_args.iter().find(|(k, _)| *k == key)?;
    Some(collect_type_args_src(kb, Some(Src::Term(*list))))
}

/// WI-20261129-ZY2BQ — the slot a STORED call carries its bracket in: the resolved
/// `anthill.reflect.type_arg` key and the `List[type_arg]` of `entries`, as
/// [`occ_build_apply`] writes it. The ONE builder of a stored bracket: the loader's fact
/// conversion and `decode_value` both write a map's `empty[K = …, V = …]` through it, so a
/// map a fact holds and the one decoded at its type are one term. `None` where an entry's
/// type has no term.
pub(crate) fn stored_bracket_slot(kb: &mut KnowledgeBase, entries: &[(Option<Symbol>, Value)]) -> Option<(Symbol, TermId)> {
    let key = kb.resolve_symbol("anthill.reflect.type_arg");
    Some((key, type_args_list_term(kb, entries)?))
}

/// The `type_args` list of an `apply` / `apply_within`, on either carrier. A value read off a stored term is that ground
/// `TermId` (WI-342 S4b — the term handle cannot carry a denoted occurrence); one read off an
/// occurrence the loader built is that occurrence.
fn collect_type_args_src(kb: &KnowledgeBase, list: Option<Src>) -> Vec<(Option<Symbol>, Value)> {
    let Some(list) = list else {
        return Vec::new();
    };
    list.list(kb)
        .into_iter()
        .filter_map(|entry| {
            if !entry.is_application(kb) {
                return None;
            }
            let name_opt = entry
                .field(kb, "name")
                .and_then(|t| t.unwrap_some(kb))
                .and_then(|t| t.ref_symbol(kb));
            let value = match entry.field(kb, "value")? {
                Src::Term(t) => Value::term(t),
                Src::Node(n) => Value::Node(n),
            };
            Some((name_opt, value))
        })
        .collect()
}

fn collect_list_visits(kb: &KnowledgeBase, list: Option<Src>) -> (usize, Vec<WorkOp>) {
    let Some(list) = list else {
        return (0, Vec::new());
    };
    let visits: Vec<WorkOp> = list.list(kb).into_iter().map(WorkOp::Visit).collect();
    (visits.len(), visits)
}

/// Helper for apply/constructor: builds the Build frame via `mk` and
/// pushes Visits for each arg in reverse.
fn push_apply_like_args(
    kb: &KnowledgeBase,
    args_tid: Option<Src>,
    mk: impl FnOnce(SourceSpan, usize, Vec<Symbol>) -> BuildFrame,
    span: SourceSpan,
    work: &mut Vec<WorkOp>,
) {
    let (pos_count, named_keys, visits) = collect_apply_arg_visits(kb, args_tid);
    work.push(WorkOp::Build(mk(span, pos_count, named_keys)));
    for v in visits.into_iter().rev() {
        work.push(v);
    }
}

#[inline]
fn push_visit_or_bottom(work: &mut Vec<WorkOp>, slot: Option<Src>) {
    work.push(visit_or_bottom_op(slot));
}

#[inline]
fn visit_or_bottom_op(slot: Option<Src>) -> WorkOp {
    match slot {
        Some(t) => WorkOp::Visit(t),
        None => WorkOp::Build(BuildFrame::Bottom),
    }
}

/// A compound expression's node: built from its syntax by the loader, or from a term.
fn compound_node(expr: Expr, span: SourceSpan, syntax: bool) -> Rc<NodeOccurrence> {
    if syntax {
        NodeOccurrence::new_compound_syntax(expr, span)
    } else {
        NodeOccurrence::new_expr(expr, span, None)
    }
}

pub(crate) fn build_frame(
    kb: &KnowledgeBase,
    frame: BuildFrame,
    results: &mut Vec<Rc<NodeOccurrence>>,
) {
    match frame {
        BuildFrame::Bottom => results.push(bottom_node()),
        BuildFrame::If { span, syntax } => {
            // results stack (top → bottom after Visits):
            //   else_branch, then_branch, condition
            let else_branch = results.pop().expect("if: missing else_branch");
            let then_branch = results.pop().expect("if: missing then_branch");
            let condition = results.pop().expect("if: missing condition");
            let expr = Expr::If {
                condition,
                then_branch,
                else_branch,
            };
            results.push(compound_node(expr, span, syntax));
        }
        BuildFrame::Let {
            span,
            pattern,
            syntax,
        } => {
            // WI-318: build the Pattern-kind pattern occurrence from the
            // TermId carried in the BuildFrame, same as BuildFrame::Lambda.
            // WI-819: the `: T` annotation rides the pattern TERM and lands on the
            // pattern occurrence — `Expr::Let` has no annotation slot.
            let body = results.pop().expect("let: missing body");
            let value = results.pop().expect("let: missing value");
            let pattern_occ = param_occurrence(kb, &pattern, span);
            let expr = Expr::Let {
                pattern: pattern_occ,
                value,
                body,
            };
            results.push(compound_node(expr, span, syntax));
        }
        BuildFrame::Lambda {
            span,
            param,
            syntax,
        } => {
            // WI-318: build the Pattern-kind param occurrence from the
            // TermId carried in the BuildFrame. `term_to_param_occurrence` reads
            // the loader-emitted var_pattern / constructor_pattern /
            // ... shape and produces the structural Pattern equivalent.
            let body = results.pop().expect("lambda: missing body");
            let param_occ = param_occurrence(kb, &param, span);
            let expr = Expr::Lambda {
                param: param_occ,
                body,
            };
            results.push(compound_node(expr, span, syntax));
        }
        BuildFrame::Proof {
            span,
            target,
            strategy,
            using,
            has_conclude,
            syntax,
        } => {
            // WI-538: results stack (top → bottom): conclude?, body.
            let conclude = if has_conclude {
                Some(results.pop().expect("proof: missing conclude"))
            } else {
                None
            };
            let body = results.pop().expect("proof: missing body");
            let expr = Expr::Proof {
                target,
                strategy,
                using,
                conclude,
                body,
            };
            results.push(compound_node(expr, span, syntax));
        }
        BuildFrame::Match {
            span,
            mut branches,
            syntax,
        } => {
            // results stack contents (top → bottom):
            //   bN_guard?, bN_body, bN-1_guard?, bN-1_body, ..., b0_guard?, b0_body, scrutinee
            // Pop branches in REVERSE source order.
            let mut built_branches: Vec<MatchBranch> = Vec::with_capacity(branches.len());
            while let Some(meta) = branches.pop() {
                let guard = if meta.has_guard {
                    Some(results.pop().expect("match: missing guard"))
                } else {
                    None
                };
                let body = results.pop().expect("match: missing branch body");
                // WI-318: convert the BranchMeta's pattern TermId to a
                // Pattern-kind (or Expr-kind for reflection meta-vars)
                // occurrence, mirroring BuildFrame::Lambda / Let.
                let pattern = param_occurrence(kb, &meta.pattern, meta.span);
                built_branches.push(MatchBranch {
                    pattern,
                    guard,
                    body,
                    span: meta.span,
                });
            }
            built_branches.reverse();
            let scrutinee = results.pop().expect("match: missing scrutinee");
            let expr = Expr::Match {
                scrutinee,
                branches: built_branches,
            };
            results.push(compound_node(expr, span, syntax));
        }
        BuildFrame::Apply {
            span,
            functor,
            pos_count,
            named_keys,
            type_args,
            recv_type,
            paren_less,
            dot_chain,
        } => {
            let (pos_args, named_args) = pop_apply_like(results, pos_count, named_keys);
            let expr = Expr::Apply {
                recv_type,
                functor,
                pos_args,
                named_args,
                type_args,
            };
            results.push(NodeOccurrence::new_expr_written(expr, span, None, dot_chain, paren_less));
        }
        BuildFrame::TypeValue {
            span,
            head,
            pos_count,
            named_keys,
        } => {
            let (pos_args, named_args) = pop_apply_like(results, pos_count, named_keys);
            let expr = Expr::TypeValue {
                head,
                pos_args,
                named_args,
            };
            results.push(NodeOccurrence::new_expr(expr, span, None));
        }
        BuildFrame::Constructor {
            span,
            name,
            pos_count,
            named_keys,
            from_projection,
            recv_type,
            type_args,
        } => {
            let (pos_args, named_args) = pop_apply_like(results, pos_count, named_keys);
            let expr = Expr::Constructor {
                name,
                pos_args,
                named_args,
                from_projection,
                recv_type,
                type_args,
            };
            results.push(NodeOccurrence::new_expr(expr, span, None));
        }
        BuildFrame::DotApply {
            span,
            name,
            pos_count,
            named_keys,
            paren_less,
            type_args,
        } => {
            // Args are on top (pushed after the receiver Visit); pop them
            // first, then the receiver underneath.
            let (pos_args, named_args) = pop_apply_like(results, pos_count, named_keys);
            let receiver = results.pop().expect("dot_apply: missing receiver");
            let expr = Expr::DotApply {
                receiver,
                name,
                pos_args,
                named_args,
                type_args,
            };
            results.push(NodeOccurrence::new_expr_written(expr, span, None, false, paren_less));
        }
        BuildFrame::ApplyWithin {
            span,
            functor,
            pos_count,
            named_keys,
            requirements_count,
            type_args,
        } => {
            // results stack (top → bottom):
            //   req_{R-1}, ..., req_0, named_{N-1}, ..., named_0, pos_{P-1}, ..., pos_0
            let mut requirements: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(requirements_count);
            for _ in 0..requirements_count {
                requirements.push(results.pop().expect("apply_within: missing requirement"));
            }
            requirements.reverse();
            let (pos_args, named_args) = pop_apply_like(results, pos_count, named_keys);
            let expr = Expr::ApplyWithin {
                functor,
                args: pos_args,
                named_args,
                requirements,
                type_args,
            };
            results.push(NodeOccurrence::new_expr(expr, span, None));
        }
        BuildFrame::RequirementAtSort { span, slot } => {
            let chain = results.pop().expect("requirement_at_sort: missing chain");
            let expr = Expr::RequirementAtSort { chain, slot };
            results.push(NodeOccurrence::new_expr(expr, span, None));
        }
        BuildFrame::Dictionary {
            span,
            impl_sort,
            sub_count,
            labels,
            at,
            ops,
        } => {
            let mut subs: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(sub_count);
            for _ in 0..sub_count {
                subs.push(results.pop().expect("Dictionary: missing sub-dictionary"));
            }
            subs.reverse();
            let expr = Expr::Dictionary {
                impl_sort,
                subs,
                labels,
                at,
                ops,
            };
            results.push(NodeOccurrence::new_expr(expr, span, None));
        }
        BuildFrame::ListLit { span, count } => {
            let elems = pop_n(results, count);
            results.push(NodeOccurrence::new_expr(Expr::ListLit(elems), span, None));
        }
        BuildFrame::SetLit { span, count } => {
            let elems = pop_n(results, count);
            results.push(NodeOccurrence::new_expr(Expr::SetLit(elems), span, None));
        }
        BuildFrame::TupleLit {
            span,
            pos_count,
            named_keys,
        } => {
            let (positional, named) = pop_apply_like(results, pos_count, named_keys);
            let expr = Expr::TupleLit { positional, named };
            results.push(NodeOccurrence::new_expr(expr, span, None));
        }
        BuildFrame::UnknownFn {
            span,
            functor,
            pos_count,
            named_keys,
            dot_chain,
            type_args,
        } => {
            let (pos_args, named_args) = pop_apply_like(results, pos_count, named_keys);
            let expr = Expr::Apply {
                recv_type: None,
                functor,
                pos_args,
                named_args,
                type_args,
            };
            results.push(NodeOccurrence::new_expr_dot_chain(
                expr, span, None, dot_chain,
            ));
        }
    }
}

fn pop_apply_like(
    results: &mut Vec<Rc<NodeOccurrence>>,
    pos_count: usize,
    named_keys: Vec<Symbol>,
) -> (Vec<Rc<NodeOccurrence>>, Vec<(Symbol, Rc<NodeOccurrence>)>) {
    // results stack (top → bottom):
    //   named_{N-1}, ..., named_0, pos_{P-1}, ..., pos_0
    let n_named = named_keys.len();
    let mut named: Vec<(Symbol, Rc<NodeOccurrence>)> = Vec::with_capacity(n_named);
    for key in named_keys.iter().rev() {
        named.push((*key, results.pop().expect("apply: missing named arg")));
    }
    named.reverse();
    let pos = pop_n(results, pos_count);
    (pos, named)
}

fn pop_n(results: &mut Vec<Rc<NodeOccurrence>>, n: usize) -> Vec<Rc<NodeOccurrence>> {
    let mut out: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(results.pop().expect("apply: missing positional arg"));
    }
    out.reverse();
    out
}

/// WI-20260820-5R2XT — the name a CALL-shaped `Expr` presents to a reader: the functor
/// of an application, the member of a dot call, the constructor of a construction. `None`
/// for every other form, which is the honest answer — a literal or a variable reference
/// is not a call and names no callee.
fn expr_head_name(expr: &Expr) -> Option<Symbol> {
    match expr {
        Expr::Apply { functor, .. } | Expr::ApplyWithin { functor, .. } => Some(*functor),
        Expr::DotApply { name, .. } => Some(*name),
        Expr::Constructor { name, .. } => Some(*name),
        _ => None,
    }
}

/// WI-1082 — the "no recorded location" span. `SourceId(0)` is a REAL sequential id (the
/// first loaded file), not a sentinel, so anything rendered off this reports that file's
/// start; it is for synthesized nodes that no diagnostic should point at.
#[inline]
pub(crate) fn empty_span() -> SourceSpan {
    SourceSpan::new(crate::span::SourceId::from_raw(0), 0, 0)
}

/// `pub(crate)` for `eval::eval`'s reify boundary, which pushes one as the frame
/// the thunk's entry REPLACES — see `Interpreter::enter_reify_boundary`.
pub(crate) fn bottom_node() -> Rc<NodeOccurrence> {
    NodeOccurrence::new_expr(Expr::Bottom, empty_span(), None)
}

/// A reflect form [`visit_fn`] reads as something other than the generic application: a
/// literal leaf, a variable reference, a control-flow or proof form, a reflect call form,
/// or a collection literal.
///
/// A functor is a form when it IS the form's declaration — its qualified name is the
/// form's [`Self::address`] — and never by its last segment: a user's `operation apply` or
/// `entity TupleLiteral` in any other scope is an ordinary call or constructor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReflectForm {
    IntLit,
    FloatLit,
    BigIntLit,
    StringLit,
    BoolLit,
    VarRef,
    IfExpr,
    LetExpr,
    LambdaExpr,
    MatchExpr,
    ProofStmt,
    Apply,
    Constructor,
    DotApply,
    ApplyWithin,
    RequirementAtSort,
    ListLiteral,
    SetLiteral,
    TupleLiteral,
}

impl ReflectForm {
    pub const ALL: [ReflectForm; 19] = [
        Self::IntLit,
        Self::FloatLit,
        Self::BigIntLit,
        Self::StringLit,
        Self::BoolLit,
        Self::VarRef,
        Self::IfExpr,
        Self::LetExpr,
        Self::LambdaExpr,
        Self::MatchExpr,
        Self::ProofStmt,
        Self::Apply,
        Self::Constructor,
        Self::DotApply,
        Self::ApplyWithin,
        Self::RequirementAtSort,
        Self::ListLiteral,
        Self::SetLiteral,
        Self::TupleLiteral,
    ];

    /// The qualified name of the form's declaration. The forms the converter desugars
    /// into read their address from `desugar_target`; the others are built only by the
    /// loader and the reflect builders, which resolve the same names.
    pub fn address(self) -> &'static str {
        match self {
            Self::IntLit => "anthill.reflect.Expr.int_lit",
            Self::FloatLit => "anthill.reflect.Expr.float_lit",
            Self::BigIntLit => "anthill.reflect.Expr.bigint_lit",
            Self::StringLit => "anthill.reflect.Expr.string_lit",
            Self::BoolLit => "anthill.reflect.Expr.bool_lit",
            Self::VarRef => "anthill.reflect.Expr.var_ref",
            Self::IfExpr => dt::qualified(dt::IF_EXPR),
            Self::LetExpr => dt::qualified(dt::LET_EXPR),
            Self::LambdaExpr => dt::qualified(dt::LAMBDA_EXPR),
            Self::MatchExpr => dt::qualified(dt::MATCH_EXPR),
            Self::ProofStmt => "anthill.reflect.Expr.proof_stmt",
            Self::Apply => "anthill.reflect.Expr.apply",
            Self::Constructor => "anthill.reflect.Expr.constructor",
            Self::DotApply => dt::qualified(dt::DOT_APPLY),
            Self::ApplyWithin => "anthill.reflect.Expr.apply_within",
            Self::RequirementAtSort => "anthill.reflect.Expr.requirement_at_sort",
            Self::ListLiteral => dt::qualified(dt::LIST_LITERAL),
            Self::SetLiteral => dt::qualified(dt::SET_LITERAL),
            Self::TupleLiteral => dt::qualified(dt::TUPLE_LITERAL),
        }
    }

    /// The namespace every form is declared in, which rejects a functor declared anywhere
    /// else before the forms are compared. An address outside it makes [`Self::of`] answer
    /// `None` for its own declaration, which the standard load's test of the table
    /// (`every_reflect_form_names_its_declaration`) reports by form.
    const NAMESPACE: &'static str = "anthill.reflect.";

    /// The form `functor` declares, if it is one.
    pub fn of(kb: &KnowledgeBase, functor: Symbol) -> Option<Self> {
        let qn = kb.qualified_name_of(functor);
        if !qn.starts_with(Self::NAMESPACE) {
            return None;
        }
        Self::ALL.into_iter().find(|form| form.address() == qn)
    }
}

/// WI-246: whether `materialize_from_handle` special-cases a `Term::Fn` with this functor —
/// whether it is a [`ReflectForm`]. The loader's rule-body-atom builder re-reads these
/// through `visit_fn` (`rebuild_reflect_node`): their occurrence shape is not a plain
/// `Apply`, and the literal forms collapse a concrete `value` to a `Const` leaf.
pub fn is_reflect_form_functor(kb: &KnowledgeBase, functor: Symbol) -> bool {
    ReflectForm::of(kb, functor).is_some()
}

/// WI-20260906-7YPGM — could [`visit_fn`] key this functor to anything OTHER than its
/// generic `push_unknown_fn` → `Expr::Apply` arm? The question
/// [`value_as_occurrence`] must ask before it builds that generic shape itself for a
/// `Value::Entity`, so the two carriers of one value cannot read differently.
///
/// [`is_reflect_form_functor`] answers it for every arm BUT `Dictionary`, which it
/// omits deliberately: that arm's own test reads the NAMED ARGS
/// ([`is_dictionary_src`]) and a functor-only predicate could mirror the symbol half
/// only — an OVER-admission, and the wrong trade for that function's caller, the
/// loader's rule-body-atom builder, which would then take the materialize fallback for
/// a plain `Dictionary[S = …]` TYPE application.
///
/// IT IS THE RIGHT TRADE HERE, which is why this is a separate predicate rather than a
/// widening of that one. Over-admitting sends a value through `value_to_term` +
/// [`materialize_from_handle`] — the ONE materializer, which then applies
/// `is_dictionary_src` EXACTLY and falls to the generic application if the shape does
/// not hold — so the cost is a store write on a rare ground shape and never a divergent
/// reading. UNDER-admitting is what would diverge. Raised by `/code-review`.
///
/// The `Dictionary` leg is NOT DRIVEN: a dictionary reaches a goal as an
/// `ApplyWithin.requirements` occurrence, not as an `Entity` child, so nothing this
/// loader accepts puts one in the position that would tell the two apart. It is here
/// because the alternative is a soundness argument with a named hole in it.
fn visit_fn_keys_functor(kb: &KnowledgeBase, functor: Symbol) -> bool {
    is_reflect_form_functor(kb, functor)
        || super::term_view::dictionary_view_syms(kb).is_some_and(|(ctor, _)| ctor == functor)
}

/// WI-1045 — is this `Term::Fn` the DICTIONARY construction node,
/// `Dictionary(sub₀ … subₙ₋₁, impl: S)`?
///
/// Both halves are load-bearing. The SYMBOL, because a user may name a sort or a
/// relation `Dictionary` and `construct_requirement` was a name nobody would.
/// The SHAPE — a named arg `impl` naming a symbol, and beside it only a tuple's `labels`
/// ([`dictionary_src_labels`]) — because
/// `anthill.realization.runtime.Dictionary` is itself a public parameterized sort,
/// so `Dictionary[S = …]` is a legal TYPE spelled under the same functor; see the
/// `"Dictionary"` arm of [`visit_fn`].
///
/// [`ReflectForm`] deliberately has no `Dictionary` form, though `visit_fn` has an arm
/// for it, and the reason is this predicate's second half: a form is keyed on a
/// functor alone and cannot see the named args, so it could only mirror the symbol
/// test — which is the over-admission above. Nothing is lost at
/// [`is_reflect_form_functor`]'s caller: it gates the loader's RULE-BODY-atom builder,
/// and a dictionary node is emitted into OP BODIES, which reach
/// [`materialize_from_handle`] directly.
///
/// WI-20260906-7YPGM ADDED A SECOND CALLER FOR WHICH THE TRADE INVERTS, so the
/// sentence above is now about ONE of two and says so. [`value_as_occurrence`] asks
/// "would `visit_fn` key this functor", and there an over-admission costs a store
/// write while an under-admission is a cross-carrier divergence — the opposite
/// ordering. It therefore asks [`visit_fn_keys_functor`], which adds the symbol half
/// back on top. A recorded reason not to widen is scoped to the caller it was
/// recorded for.
fn is_dictionary_src(kb: &KnowledgeBase, functor: Symbol, src: &Src) -> bool {
    // The name first: `visit_fn` asks this of every application that is no form, and the
    // symbol lookups below are two hash probes.
    kb.qualified_name_of(functor) == super::term_view::DICT_QNAME
        && super::term_view::dictionary_view_syms(kb).is_some_and(|(ctor, _)| ctor == functor)
        && src.field(kb, "impl").and_then(|v| v.symbol(kb)).is_some()
        && match src.named_keys(kb).len() {
            1 => true,
            // Every key beside `impl` a tuple's `labels`, an application's `at` or the spec's
            // `ops`.
            n @ (2..=4) => {
                1 + usize::from(dictionary_src_labels(kb, src).is_some())
                    + usize::from(dictionary_src_at(kb, src).is_some())
                    + usize::from(dictionary_src_ops(kb, src).is_some_and(|ops| !ops.is_empty()))
                    == n
            }
            _ => false,
        }
}

/// A stored dictionary construction, read off its term: what `Expr::Dictionary` holds, its
/// sub-dictionaries as the terms they are.
pub(crate) struct StoredDictionary {
    pub impl_sort: Symbol,
    pub subs: smallvec::SmallVec<[TermId; 4]>,
    pub labels: Option<Vec<Symbol>>,
    pub at: Option<TermId>,
    pub ops: crate::eval::dictionary::DictionaryOps,
}

/// The dictionary construction the term `t` is ([`is_dictionary_src`]), or `None`: the one
/// question, and the readers, that [`visit_fn`] builds an `Expr::Dictionary` with.
pub(crate) fn stored_dictionary(kb: &KnowledgeBase, t: TermId) -> Option<StoredDictionary> {
    let super::term::Term::Fn { functor, pos_args, .. } = kb.get_term(t) else {
        return None;
    };
    let src = Src::Term(t);
    if !is_dictionary_src(kb, *functor, &src) {
        return None;
    }
    Some(StoredDictionary {
        impl_sort: src.field(kb, "impl").and_then(|v| v.symbol(kb))?,
        subs: pos_args.iter().copied().collect(),
        labels: dictionary_src_labels(kb, &src),
        at: dictionary_src_at(kb, &src),
        ops: dictionary_src_ops(kb, &src)?,
    })
}

/// What a dictionary construction runs for each operation of its spec, under its `ops` key
/// (`eval::dictionary::DictionaryOps`); none where it holds no key, and `None` where the key
/// holds something else.
fn dictionary_src_ops(kb: &KnowledgeBase, src: &Src) -> Option<crate::eval::dictionary::DictionaryOps> {
    let Some(ops) = super::term_view::dictionary_ops_key(kb).and_then(|key| src.named_arg(kb, key)) else {
        return Some(crate::eval::dictionary::DictionaryOps::none());
    };
    match &ops {
        Src::Term(t) => crate::eval::dictionary::DictionaryOps::of_view(kb, t),
        Src::Node(n) => crate::eval::dictionary::DictionaryOps::of_view(kb, n),
    }
}

/// The application a dictionary construction is for, the spec view under its `at` key
/// (`eval::dictionary::Dictionary::build_at`); `None` where it holds none.
fn dictionary_src_at(kb: &KnowledgeBase, src: &Src) -> Option<TermId> {
    match src.named_arg(kb, super::term_view::dictionary_at_key(kb)?)? {
        Src::Term(t) => Some(t),
        Src::Node(_) => None,
    }
}

/// The labels a tuple's dictionary construction holds under its `labels` key
/// (`eval::dictionary::Dictionary::build_labelled`); `None` where it holds none.
fn dictionary_src_labels(kb: &KnowledgeBase, src: &Src) -> Option<Vec<Symbol>> {
    let labels = src.named_arg(kb, super::term_view::dictionary_labels_key(kb)?)?;
    match &labels {
        Src::Term(t) => super::term_view::labels_of_view(kb, t),
        Src::Node(n) => super::term_view::labels_of_view(kb, n),
    }
}

/// Extract the `Symbol` of a `Ref(sym)` or `Ident(sym)` from a named-arg slot.
fn named_ref(
    kb: &KnowledgeBase,
    named_args: &smallvec::SmallVec<[(Symbol, TermId); 2]>,
    key: &str,
) -> Option<Symbol> {
    let tid = get_named_arg(kb, named_args, key)?;
    match kb.get_term(tid) {
        Term::Ref(s) | Term::Ident(s) => Some(*s),
        _ => None,
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::SymbolTable;
    use crate::span::{SourceId, SourceSpan};

    fn make_span() -> SourceSpan {
        SourceSpan::new(SourceId::from_raw(0), 0, 10)
    }

    #[test]
    fn build_expr_apply() {
        let mut symbols = SymbolTable::new();
        let f = symbols.intern("f");
        let span = make_span();
        let const42 = NodeOccurrence::new_expr(Expr::Const(Literal::Int(42)), span, None);
        let apply = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: f,
                pos_args: vec![const42],
                named_args: vec![],
                type_args: vec![],
            },
            span,
            None,
        );
        match apply.as_expr().unwrap() {
            Expr::Apply {
                functor, pos_args, ..
            } => {
                assert_eq!(*functor, f);
                assert_eq!(pos_args.len(), 1);
            }
            _ => panic!("expected Apply"),
        }
    }

    /// WI-1129: [`child_labels`] must mirror [`for_each_child`] PER VARIANT. The
    /// naming forms are not uniformly `positional ++ named`: an `ApplyWithin` yields
    /// `args ++ named_args ++ requirements`, so deriving "the named ones are the last
    /// k children" from the count hands the author's `k:` label to a requirement
    /// dictionary and calls the real named argument `_3`.
    ///
    /// BACK-OUT: replace the per-variant `match` with `pos_count = child_count -
    /// named_count` (the shipped-then-fixed version) and this row reads
    /// `["_1", "_2", "k"]` instead of `["_1", "k", "_3"]`. The `Apply` row below
    /// passes either way BY DESIGN — its children ARE `positional ++ named`, which is
    /// exactly why the count-derived version looked right. The parallelism
    /// `debug_assert` in `reflect_sub_occurrence_labels` cannot stand in for this:
    /// both readings have length 3.
    #[test]
    fn child_labels_mirror_for_each_child_per_variant() {
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("f");
        let k = kb.intern("k");
        let span = make_span();
        let leaf = || NodeOccurrence::new_expr(Expr::Const(Literal::Int(1)), span, None);

        let count = |expr: &Expr| {
            let mut n = 0;
            for_each_child(expr, |_| n += 1);
            n
        };

        // `args ++ named_args ++ requirements` — the named arg sits in the MIDDLE.
        let within = Expr::ApplyWithin {
            functor: f,
            args: vec![leaf()],
            named_args: vec![(k, leaf())],
            requirements: vec![leaf()],
            type_args: Vec::new(),
        };
        assert_eq!(count(&within), 3);
        assert_eq!(
            child_labels(&kb, &within, 3),
            vec!["_1".to_string(), "k".to_string(), "_3".to_string()],
        );

        // The control: `pos_args ++ named_args`, the shape every ordinary call has.
        let apply = Expr::Apply {
            recv_type: None,
            functor: f,
            pos_args: vec![leaf(), leaf()],
            named_args: vec![(k, leaf())],
            type_args: Vec::new(),
        };
        assert_eq!(count(&apply), 3);
        assert_eq!(
            child_labels(&kb, &apply, 3),
            vec!["_1".to_string(), "_2".to_string(), "k".to_string()],
        );

        // A form with no named channel at all is labelled positionally end to end.
        let iff = Expr::If {
            condition: leaf(),
            then_branch: leaf(),
            else_branch: leaf(),
        };
        assert_eq!(count(&iff), 3);
        assert_eq!(
            child_labels(&kb, &iff, 3),
            vec!["_1".to_string(), "_2".to_string(), "_3".to_string()],
        );
    }

    #[test]
    fn open_debruijn_node_opens_control_flow_forms() {
        // WI-296: a rule-body atom can carry a child-bearing control-flow form
        // (reflection / typing rules match expression structure as data, e.g.
        // `occurrence_term(?e, if_expr(cond: ?c, ...))`). The opener must
        // descend into it and remap DeBruijn -> Global rather than assert it
        // can't occur (the old `_`-arm panic). WI-298: opener now threads
        // `&mut KnowledgeBase` so it can remap DeBruijn vars inside TermId
        // fields (Apply/ApplyWithin.type_args).
        let mut kb = KnowledgeBase::new();
        let v = kb.intern("v");
        let span = make_span();
        let cond = NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(0)), span, None);
        let then_b = NodeOccurrence::new_expr(Expr::Const(Literal::Int(1)), span, None);
        let else_b = NodeOccurrence::new_expr(Expr::Const(Literal::Int(2)), span, None);
        let if_occ = NodeOccurrence::new_expr(
            Expr::If {
                condition: cond,
                then_branch: then_b,
                else_branch: else_b,
            },
            span,
            None,
        );
        let fresh = [VarId::new(7, v)];
        // Must not panic, and the nested DeBruijn(0) must remap to Global(7).
        let opened = open_debruijn_node(&mut kb, &if_occ, &fresh);
        match opened.as_expr().unwrap() {
            Expr::If { condition, .. } => match condition.as_expr().unwrap() {
                Expr::Var(Var::Global(vid)) => assert_eq!(vid.raw(), 7),
                other => panic!("condition should be a Global var, got {other:?}"),
            },
            other => panic!("expected If, got {other:?}"),
        }

        // A post-elaboration form `reassemble` formerly dropped (its `_` arm
        // returned the original, discarding opened children — WI-296 review):
        // RequirementAtSort. Its child must still open DeBruijn -> Global.
        let chain = NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(0)), span, None);
        let req = NodeOccurrence::new_expr(Expr::RequirementAtSort { chain, slot: 0 }, span, None);
        match open_debruijn_node(&mut kb, &req, &fresh).as_expr().unwrap() {
            Expr::RequirementAtSort { chain, .. } => match chain.as_expr().unwrap() {
                Expr::Var(Var::Global(vid)) => assert_eq!(vid.raw(), 7),
                other => panic!("chain should be a Global var, got {other:?}"),
            },
            other => panic!("expected RequirementAtSort, got {other:?}"),
        }
    }

    #[test]
    fn materialize_dot_apply_field_form() {
        // WI-278: a `dot_apply(receiver, name)` reflect term with no args
        // (field access `recv.name`) round-trips to `Expr::DotApply` with an
        // empty arg list and the receiver materialized as a child.
        use smallvec::SmallVec;
        let mut kb = KnowledgeBase::new();
        let global = kb.global_scope();
        let dot = kb.define_symbol(
            dt::short(dt::DOT_APPLY),
            dt::qualified(dt::DOT_APPLY),
            crate::intern::SymbolKind::Entity,
            global,
        );
        let name = kb.intern("size");
        let receiver_key = kb.intern("receiver");
        let name_key = kb.intern("name");
        let recv = kb.alloc(Term::Const(Literal::Int(5)));
        let name_ref = kb.alloc(Term::Ref(name));
        let term = kb.alloc(Term::Fn {
            functor: dot,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(name_key, name_ref), (receiver_key, recv)]),
        });

        let occ = materialize_from_handle(&kb, term);
        match occ.as_expr() {
            Some(Expr::DotApply {
                receiver,
                name: n,
                pos_args,
                named_args,
                ..
            }) => {
                assert_eq!(*n, name);
                assert!(
                    pos_args.is_empty() && named_args.is_empty(),
                    "field form has no args"
                );
                assert!(
                    matches!(receiver.as_expr(), Some(Expr::Const(Literal::Int(5)))),
                    "receiver should materialize as Const(5)"
                );
            }
            other => panic!("expected DotApply, got {other:?}"),
        }
    }

    #[test]
    fn materialize_dot_apply_method_form() {
        // WI-278: `dot_apply(receiver, name, args = [ApplyArg(value)])` —
        // method call `recv.name(arg)` — round-trips with its positional arg.
        use smallvec::SmallVec;
        let mut kb = KnowledgeBase::new();
        let global = kb.global_scope();
        let dot = kb.define_symbol(
            dt::short(dt::DOT_APPLY),
            dt::qualified(dt::DOT_APPLY),
            crate::intern::SymbolKind::Entity,
            global,
        );
        let name = kb.intern("map");
        let receiver_key = kb.intern("receiver");
        let name_key = kb.intern("name");
        let args_key = kb.intern("args");
        let value_key = kb.intern("value");

        let apply_arg_sym = kb.intern("ApplyArg");
        let nil_sym = kb.intern("nil");
        let cons_sym = kb.intern("cons");
        let head_key = kb.intern("head");
        let tail_key = kb.intern("tail");

        let recv = kb.alloc(Term::Const(Literal::Int(1)));
        let name_ref = kb.alloc(Term::Ref(name));
        let arg_val = kb.alloc(Term::Const(Literal::Int(9)));
        let apply_arg = kb.alloc(Term::Fn {
            functor: apply_arg_sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(value_key, arg_val)]),
        });
        let nil = kb.alloc(Term::Fn {
            functor: nil_sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        let cons = kb.alloc(Term::Fn {
            functor: cons_sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(head_key, apply_arg), (tail_key, nil)]),
        });
        let term = kb.alloc(Term::Fn {
            functor: dot,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[
                (name_key, name_ref),
                (receiver_key, recv),
                (args_key, cons),
            ]),
        });

        let occ = materialize_from_handle(&kb, term);
        match occ.as_expr() {
            Some(Expr::DotApply {
                receiver,
                name: n,
                pos_args,
                named_args,
                ..
            }) => {
                assert_eq!(*n, name);
                assert!(named_args.is_empty());
                assert_eq!(pos_args.len(), 1, "one positional arg");
                assert!(
                    matches!(pos_args[0].as_expr(), Some(Expr::Const(Literal::Int(9)))),
                    "arg should materialize as Const(9)"
                );
                assert!(
                    matches!(receiver.as_expr(), Some(Expr::Const(Literal::Int(1)))),
                    "receiver should materialize as Const(1)"
                );
            }
            other => panic!("expected DotApply, got {other:?}"),
        }
    }

    #[test]
    fn open_debruijn_remaps_var_leaves() {
        // WI-246: a De Bruijn rule-body atom `gt(DeBruijn(0), 3)` opens to
        // `gt(Global(v0), 3)`; the unchanged `3` leaf keeps its Rc identity.
        // WI-298: opener now threads `&mut KnowledgeBase` for TermId-field
        // remap.
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        let gt = kb.intern("gt");
        let xname = kb.intern("x");
        let span = make_span();
        let db0 = NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(0)), span, None);
        let three = NodeOccurrence::new_expr(Expr::Const(Literal::Int(3)), span, None);
        let atom = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: gt,
                pos_args: vec![db0, Rc::clone(&three)],
                named_args: vec![],
                type_args: vec![],
            },
            span,
            None,
        );
        let v0 = VarId::new(7, xname);
        let opened = open_debruijn_node(&mut kb, &atom, &[v0]);
        match opened.as_expr() {
            Some(Expr::Apply {
                functor, pos_args, ..
            }) => {
                assert_eq!(*functor, gt);
                assert!(
                    matches!(pos_args[0].as_expr(), Some(Expr::Var(Var::Global(v))) if *v == v0),
                    "DeBruijn(0) should open to Global(v0), got {:?}",
                    pos_args[0].as_expr()
                );
                assert!(
                    Rc::ptr_eq(&pos_args[1], &three),
                    "unchanged const child keeps identity"
                );
            }
            other => panic!("expected Apply, got {other:?}"),
        }
    }

    #[test]
    fn node_to_debruijn_closes_var_leaves_and_round_trips() {
        // WI-246: the loader builds a Global-var atom `gt(Global(v0), 3)`;
        // `node_to_debruijn` closes it to `gt(DeBruijn(0), 3)` (matching
        // `term_to_debruijn`'s `len-1-pos` convention), and `open_debruijn_node`
        // re-opens it to a fresh Global — the loader→resolution round-trip.
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        let gt = kb.intern("gt");
        let xname = kb.intern("x");
        let span = make_span();
        let v0 = VarId::new(7, xname);
        let var0 = NodeOccurrence::new_expr(Expr::Var(Var::Global(v0)), span, None);
        let three = NodeOccurrence::new_expr(Expr::Const(Literal::Int(3)), span, None);
        let atom = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: gt,
                pos_args: vec![var0, Rc::clone(&three)],
                named_args: vec![],
                type_args: vec![],
            },
            span,
            None,
        );

        // Single-var order: v0 is the only (=last) entry → DeBruijn 0.
        let closed = node_to_debruijn(&mut kb, &atom, &[v0]);
        match closed.as_expr() {
            Some(Expr::Apply {
                functor, pos_args, ..
            }) => {
                assert_eq!(*functor, gt);
                assert!(
                    matches!(pos_args[0].as_expr(), Some(Expr::Var(Var::DeBruijn(0)))),
                    "Global(v0) should close to DeBruijn(0), got {:?}",
                    pos_args[0].as_expr()
                );
                assert!(
                    Rc::ptr_eq(&pos_args[1], &three),
                    "unchanged const child keeps identity"
                );
            }
            other => panic!("expected Apply, got {other:?}"),
        }

        // Re-open with a fresh global: the leaf comes back as that global.
        let v_fresh = VarId::new(42, xname);
        let reopened = open_debruijn_node(&mut kb, &closed, &[v_fresh]);
        match reopened.as_expr() {
            Some(Expr::Apply { pos_args, .. }) => assert!(
                matches!(pos_args[0].as_expr(), Some(Expr::Var(Var::Global(v))) if *v == v_fresh),
                "round-trip should re-open DeBruijn(0) to the fresh global",
            ),
            other => panic!("expected Apply, got {other:?}"),
        }
    }

    #[test]
    fn node_to_debruijn_uses_len_minus_one_minus_pos_index() {
        // Two vars [a, b]: position 0 (a) → DeBruijn 1, position 1 (b, last) →
        // DeBruijn 0 — exactly `term_to_debruijn`'s convention, so a natively
        // built body aligns with the De Bruijn-converted head.
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        let p = kb.intern("p");
        let aname = kb.intern("a");
        let bname = kb.intern("b");
        let span = make_span();
        let a = VarId::new(1, aname);
        let b = VarId::new(2, bname);
        let atom = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: p,
                pos_args: vec![
                    NodeOccurrence::new_expr(Expr::Var(Var::Global(a)), span, None),
                    NodeOccurrence::new_expr(Expr::Var(Var::Global(b)), span, None),
                ],
                named_args: vec![],
                type_args: vec![],
            },
            span,
            None,
        );
        let closed = node_to_debruijn(&mut kb, &atom, &[a, b]);
        let Some(Expr::Apply { pos_args, .. }) = closed.as_expr() else {
            panic!("expected Apply")
        };
        assert!(matches!(
            pos_args[0].as_expr(),
            Some(Expr::Var(Var::DeBruijn(1)))
        ));
        assert!(matches!(
            pos_args[1].as_expr(),
            Some(Expr::Var(Var::DeBruijn(0)))
        ));
    }

    #[test]
    fn lambda_param_round_trip_through_pattern_occurrence() {
        // WI-318: with param lifted to a Pattern-kind Rc<NodeOccurrence>,
        // the De Bruijn closer/opener no longer needs a special arm for
        // it — the structural for_each_child + reassemble walk uniformly
        // handles the param's children (currently always empty for a
        // typical unannotated `Pattern::Var { name: Symbol }`).
        // Verify a Lambda built with a Pattern::Var param round-trips
        // through node_to_debruijn unchanged (no vars to remap, but the
        // walker still must accept it).
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        let xname = kb.intern("x");
        let span = make_span();
        let v0 = VarId::new(7, xname);
        let param = NodeOccurrence::new_pattern(Pattern::Var { name: xname }, span, None);
        let body = NodeOccurrence::new_expr(Expr::Var(Var::Global(v0)), span, None);
        let lambda = NodeOccurrence::new_expr(Expr::Lambda { param, body }, span, None);

        let closed = node_to_debruijn(&mut kb, &lambda, &[v0]);
        match closed.as_expr() {
            Some(Expr::Lambda { param, body }) => {
                assert!(
                    matches!(param.as_pattern(), Some(Pattern::Var { .. })),
                    "param stays a Pattern-kind occurrence after close",
                );
                assert!(
                    matches!(body.as_expr(), Some(Expr::Var(Var::DeBruijn(0)))),
                    "body var closes to DeBruijn(0)",
                );
            }
            other => panic!("expected Lambda, got {other:?}"),
        }
    }

    #[test]
    fn collect_ordered_picks_up_vars_in_apply_type_args_wi318() {
        // WI-318: with patterns lifted out of TermId fields, the remaining
        // TermId-bearing positions reachable by node_to_debruijn (and that
        // for_each_child does NOT descend into) are the type-position
        // TermIds: Apply.type_args, ApplyWithin.type_args, and Let.type_
        // annotation. `collect_occurrence_global_vars_ordered` must still
        // collect a Global living exclusively in one of those — otherwise
        // it would be left as a stray Global (escaping per-call freshening)
        // and the rule's arity would undercount it.
        //
        // This test exercises Apply.type_args specifically. (See the older
        // `collect_ordered_picks_up_vars_in_apply_type_args` below for the
        // pre-WI-318 sibling.)
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        let xname = kb.intern("x");
        let yname = kb.intern("y");
        let span = make_span();

        let vx = VarId::new(7, xname);
        let vy = VarId::new(8, yname);
        // An Apply whose type_args carry Global(vx); body args reference vy.
        let type_arg_tid = kb.alloc(Term::Var(Var::Global(vx)));
        let body_arg = NodeOccurrence::new_expr(Expr::Var(Var::Global(vy)), span, None);
        let f_sym = kb.intern("f");
        let apply = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: f_sym,
                pos_args: vec![body_arg],
                named_args: vec![],
                type_args: vec![(None, Value::term(type_arg_tid))],
            },
            span,
            None,
        );

        let mut vars = Vec::new();
        let mut seen = std::collections::HashSet::new();
        collect_occurrence_global_vars_ordered(&kb, &apply, &mut vars, &mut seen);

        assert!(
            vars.contains(&vx),
            "type_args-only var vx must be collected, got {vars:?}"
        );
        assert!(
            vars.contains(&vy),
            "body-arg var vy must be collected, got {vars:?}"
        );
        assert_eq!(
            vars,
            vec![vy, vx],
            "child vars first, then TermId-field vars"
        );

        // Closing leaves NO stray Global:
        let closed = node_to_debruijn(&mut kb, &apply, &vars);
        let Some(Expr::Apply { type_args, .. }) = closed.as_expr() else {
            panic!("expected Apply");
        };
        let Value::Term { id: ta, .. } = &type_args[0].1 else {
            panic!("type-arg must be Value::Term")
        };
        assert!(
            matches!(kb.get_term(*ta), Term::Var(Var::DeBruijn(_))),
            "type_args var must close to DeBruijn (no stray Global), got {:?}",
            kb.get_term(*ta)
        );
    }

    #[test]
    fn wi298_open_remaps_debruijn_inside_apply_type_args() {
        // WI-298: a rule whose body has `Apply.type_args` containing
        // DeBruijn(0) must, on opening, surface the fresh `Global(v0)` in
        // that type-arg slot — mirroring `node_to_debruijn`'s
        // `close_type_args` on the closing side. Without the WI-298 fix
        // the opener cloned `type_args` verbatim, leaving the stored
        // DeBruijn in place.
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("f");
        let xname = kb.intern("x");
        let span = make_span();
        // A type_args entry holding a DeBruijn(0) leaf (the rule's shared
        // De Bruijn space).
        let ta_db = kb.alloc(Term::Var(Var::DeBruijn(0)));
        let atom = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: f,
                pos_args: vec![],
                named_args: vec![],
                type_args: vec![(None, Value::term(ta_db))],
            },
            span,
            None,
        );
        let v0 = VarId::new(7, xname);
        let opened = open_debruijn_node(&mut kb, &atom, &[v0]);
        let Some(Expr::Apply { type_args, .. }) = opened.as_expr() else {
            panic!("expected Apply");
        };
        let Value::Term { id: ta, .. } = &type_args[0].1 else {
            panic!("type-arg must be Value::Term")
        };
        let Term::Var(Var::Global(vid)) = kb.get_term(*ta) else {
            panic!(
                "type_args entry should open to Global, got {:?}",
                kb.get_term(*ta)
            );
        };
        assert_eq!(
            *vid, v0,
            "type_args DeBruijn(0) must open to fresh Global(v0)"
        );
    }

    /// WI-815 — the identity property `wi471_cached_term_recovers_hash_cons_identity`
    /// used to pin, now pinned on the mechanism that replaced `cached_term`.
    ///
    /// The old test asserted four things; two were about the CACHE and died with
    /// it (set-once/idempotent, and the `KbId` guard that kept a memoized `TermId`
    /// from being read against a foreign `TermStore` — a hazard a `GoalKey` cannot
    /// have, since it references no store). The two that were about IDENTITY are
    /// the ones the value-fact dedup key actually needs, and they are kept here:
    /// same structure ⇒ same key, different structure ⇒ different key.
    ///
    /// This is also the CONTROL for the claim that the fingerprint is not a
    /// constant-returning stub — case (2) fails against one.
    #[test]
    fn wi815_goal_key_recovers_structural_identity_without_a_store() {
        use crate::kb::subst::Substitution;
        use crate::kb::term_view::goal_fingerprint;

        let mut kb = KnowledgeBase::new();
        let f = kb.intern("f");
        let span = make_span();
        let build = |n: i64| {
            let arg = NodeOccurrence::new_expr(Expr::Const(Literal::Int(n)), span, None);
            NodeOccurrence::new_expr(
                Expr::Apply {
                    recv_type: None,
                    functor: f,
                    pos_args: vec![arg],
                    named_args: vec![],
                    type_args: vec![],
                },
                span,
                None,
            )
        };
        let o1 = build(42);
        let o2 = build(42);
        assert!(!std::rc::Rc::ptr_eq(&o1, &o2), "distinct Rc allocations");

        let sigma = Substitution::new();
        let key = |o: &Rc<NodeOccurrence>| {
            goal_fingerprint(&kb, &crate::eval::value::Value::Node(Rc::clone(o)), &sigma)
        };

        // (1) identical structure → identical key, across distinct `Rc`s.
        assert_eq!(
            key(&o1),
            key(&o2),
            "structurally-identical occurrences share one key"
        );

        // (2) different structure → different key.
        let o3 = build(43);
        assert_ne!(key(&o3), key(&o1), "f(43) must not collide with f(42)");

        // (3) both keys are usable AS keys — injective, so `value_fact_dedup_key`
        //     admits them rather than degrading to no-dedup.
        assert!(
            key(&o1).is_opaque_free(),
            "a goal-shaped occurrence's key carries a payload at every leaf, so \
             `value_fact_dedup_key` may use it",
        );
        // Still deliberately NOT phrased as "injective", though the reason has changed:
        // WI-1013 closed the `Expr::Apply` hole this used to name (`occ_head` dropped
        // `type_args`, so two bracket-distinct calls shared one Opaque-free key). What
        // remains is the general point — opaque-freedom is what the predicate CHECKS
        // and what dedup admits; injectivity is a joint property of that check and
        // every view arm presenting its whole structure, which no single assertion
        // here can establish. This fixture has no bracket, so the two questions
        // coincide for it; `wi1013_call_type_args_view_test` drives the case where
        // they did not.

        // (4) and no term was allocated to answer any of it: the whole point of
        //     retiring `cached_term` is that the question needs `&kb`, not `&mut kb`
        //     and not a `+1` pinned for the KB's lifetime.
        let before = kb.terms.len();
        let _ = key(&o1);
        assert_eq!(
            kb.terms.len(),
            before,
            "fingerprinting allocates nothing in the store"
        );
    }

    #[test]
    fn wi298_open_remaps_debruijn_inside_let_annotation() {
        // WI-298 / WI-819: a Let occurrence in a rule body whose PATTERN
        // ANNOTATION and `body` both contain a leaf `Var::DeBruijn(0)` (the
        // rule's shared De Bruijn space). Opening with `fresh = [v0]` must remap
        // BOTH the body leaf and the annotation to the same `Global(v0)`,
        // so a hypothetical `?p` shared between the annotation and the body
        // resolves to one fresh global. Without the WI-298 fix the
        // annotation kept its DeBruijn in place.
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        let xname = kb.intern("x");
        let span = make_span();
        let v0 = VarId::new(7, xname);
        // WI-819: the annotation is a DeBruijn(0) standing for ?p in type
        // position, carried on the PATTERN occurrence — its one home.
        let ann = NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(0)), span, None);
        let pattern = NodeOccurrence::new_pattern_annotated(
            Pattern::Var { name: xname },
            Some(ann),
            span,
            None,
        );
        // value/body are bare literals — uninteresting for this test.
        let value = NodeOccurrence::new_expr(Expr::Const(Literal::Int(1)), span, None);
        let body = NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(0)), span, None);
        let let_occ = NodeOccurrence::new_expr(
            Expr::Let {
                pattern,
                value,
                body,
            },
            span,
            None,
        );
        let opened = open_debruijn_node(&mut kb, &let_occ, &[v0]);
        let Some(Expr::Let { pattern, body, .. }) = opened.as_expr() else {
            panic!("expected Let");
        };
        let ta = pattern
            .pattern_type_ann()
            .expect("annotation must survive open");
        let Some(Expr::Var(Var::Global(ta_vid))) = ta.as_expr() else {
            panic!("annotation should open to Global, got {:?}", ta.as_expr());
        };
        assert_eq!(
            *ta_vid, v0,
            "annotation DeBruijn(0) must open to fresh Global(v0)"
        );
        // And the body's ?p must have opened to the SAME global — the
        // observable property the acceptance criterion calls for.
        let Some(Expr::Var(Var::Global(body_vid))) = body.as_expr() else {
            panic!("body should be Global, got {:?}", body.as_expr());
        };
        assert_eq!(
            *body_vid, v0,
            "body var and annotation var must share the same fresh global"
        );
    }

    #[test]
    fn wi298_close_remaps_global_inside_let_annotation() {
        // WI-298 / WI-819: complementing the opener test — node_to_debruijn must
        // also close a Global living in the let's PATTERN ANNOTATION into the rule's
        // shared De Bruijn space, mirroring the opener. Without this the
        // stored rule body would carry a stray Global that escaped
        // per-call freshening.
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        let xname = kb.intern("x");
        let span = make_span();
        let v0 = VarId::new(7, xname);
        let ann = NodeOccurrence::new_expr(Expr::Var(Var::Global(v0)), span, None);
        let pattern = NodeOccurrence::new_pattern_annotated(
            Pattern::Var { name: xname },
            Some(ann),
            span,
            None,
        );
        let value = NodeOccurrence::new_expr(Expr::Const(Literal::Int(1)), span, None);
        let body = NodeOccurrence::new_expr(Expr::Var(Var::Global(v0)), span, None);
        let let_occ = NodeOccurrence::new_expr(
            Expr::Let {
                pattern,
                value,
                body,
            },
            span,
            None,
        );
        let closed = node_to_debruijn(&mut kb, &let_occ, &[v0]);
        let Some(Expr::Let { pattern, body, .. }) = closed.as_expr() else {
            panic!("expected Let");
        };
        let ta = pattern
            .pattern_type_ann()
            .expect("annotation must survive close");
        assert!(
            matches!(ta.as_expr(), Some(Expr::Var(Var::DeBruijn(0)))),
            "the pattern annotation's Global must close to DeBruijn(0), got {:?}",
            ta.as_expr(),
        );
        assert!(
            matches!(body.as_expr(), Some(Expr::Var(Var::DeBruijn(0)))),
            "Let.body Global must close to DeBruijn(0), got {:?}",
            body.as_expr(),
        );
    }

    #[test]
    fn wi298_substitute_applies_sigma_to_apply_type_args() {
        // WI-298: `substitute_occurrence` must apply σ to the TermId
        // entries of `Apply.type_args`. Without the fix it cloned them
        // verbatim, so a rule-param Global in a call-site type argument
        // would not be replaced by its head-matched concrete value.
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("f");
        let int_sym = kb.intern("Int64");
        let xname = kb.intern("x");
        let span = make_span();
        let v0 = VarId::new(7, xname);
        // A type_args entry holding Global(v0).
        let ta_global = kb.alloc(Term::Var(Var::Global(v0)));
        let atom = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: f,
                pos_args: vec![],
                named_args: vec![],
                type_args: vec![(None, Value::term(ta_global))],
            },
            span,
            None,
        );
        let int_ref = kb.alloc(Term::Ref(int_sym));
        let mut subst = Substitution::new();
        subst.bind(&kb, v0, int_ref);

        let out = substitute_occurrence(&mut kb, &atom, &subst);
        let Some(Expr::Apply { type_args, .. }) = out.as_expr() else {
            panic!("expected Apply, got {:?}", out.as_expr());
        };
        let Value::Term { id: ta, .. } = &type_args[0].1 else {
            panic!("type-arg must be Value::Term")
        };
        assert_eq!(
            *ta,
            int_ref,
            "Apply.type_args must be substituted to Ref(Int) under σ; got {:?}",
            kb.get_term(*ta),
        );
    }

    #[test]
    fn wi298_substitute_applies_sigma_to_let_annotation() {
        // WI-298 / WI-819: σ must reach a `let`'s annotation. The explicit
        // `Expr::Let` arm this used to need is GONE — the annotation is an
        // ordinary Expr-kind child of the PATTERN occurrence, so
        // `substitute_occurrence`'s pattern arm rewrites it through the same
        // recursion as every other child. This test now pins that route.
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        let int_sym = kb.intern("Int64");
        let xname = kb.intern("x");
        let span = make_span();
        let v0 = VarId::new(7, xname);
        let ann = NodeOccurrence::new_expr(Expr::Var(Var::Global(v0)), span, None);
        let pattern = NodeOccurrence::new_pattern_annotated(
            Pattern::Var { name: xname },
            Some(ann),
            span,
            None,
        );
        let value = NodeOccurrence::new_expr(Expr::Const(Literal::Int(1)), span, None);
        let body = NodeOccurrence::new_expr(Expr::Const(Literal::Int(2)), span, None);
        let let_occ = NodeOccurrence::new_expr(
            Expr::Let {
                pattern,
                value,
                body,
            },
            span,
            None,
        );
        let int_ref = kb.alloc(Term::Ref(int_sym));
        let mut subst = Substitution::new();
        subst.bind(&kb, v0, int_ref);

        let out = substitute_occurrence(&mut kb, &let_occ, &subst);
        let Some(Expr::Let { pattern, .. }) = out.as_expr() else {
            panic!("expected Let, got {:?}", out.as_expr());
        };
        let ta = pattern
            .pattern_type_ann()
            .expect("annotation must survive subst");
        assert!(
            matches!(ta.as_expr(), Some(Expr::Ref(s)) if *s == int_sym),
            "the pattern annotation must be substituted to Ref(Int64) under σ; got {:?}",
            ta.as_expr(),
        );
    }

    #[test]
    fn wi298_apply_within_type_args_round_trip_through_debruijn() {
        // WI-298: the new explicit ApplyWithin arms in open/close handle
        // type_args symmetrically with Apply. A Global → DeBruijn → Global
        // round-trip should reproduce the fresh var.
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("f");
        let tname = kb.intern("t");
        let span = make_span();
        let v0 = VarId::new(7, tname);
        let ta_global = kb.alloc(Term::Var(Var::Global(v0)));
        let atom = NodeOccurrence::new_expr(
            Expr::ApplyWithin {
                functor: f,
                args: vec![],
                named_args: vec![],
                requirements: vec![],
                type_args: vec![(None, Value::term(ta_global))],
            },
            span,
            None,
        );
        // Close: Global(v0) → DeBruijn(0).
        let closed = node_to_debruijn(&mut kb, &atom, &[v0]);
        let Some(Expr::ApplyWithin { type_args, .. }) = closed.as_expr() else {
            panic!("expected ApplyWithin after close");
        };
        let Value::Term { id: ta, .. } = &type_args[0].1 else {
            panic!("type-arg must be Value::Term")
        };
        assert!(
            matches!(kb.get_term(*ta), Term::Var(Var::DeBruijn(0))),
            "ApplyWithin.type_args Global must close to DeBruijn(0); got {:?}",
            kb.get_term(*ta),
        );
        // Open with fresh global: DeBruijn(0) → Global(v_fresh).
        let v_fresh = VarId::new(42, tname);
        let reopened = open_debruijn_node(&mut kb, &closed, &[v_fresh]);
        let Some(Expr::ApplyWithin { type_args, .. }) = reopened.as_expr() else {
            panic!("expected ApplyWithin after open");
        };
        let Value::Term { id: ta, .. } = &type_args[0].1 else {
            panic!("type-arg must be Value::Term")
        };
        let Term::Var(Var::Global(vid)) = kb.get_term(*ta) else {
            panic!(
                "type_args entry should open to Global, got {:?}",
                kb.get_term(*ta)
            );
        };
        assert_eq!(*vid, v_fresh, "round-trip must yield the fresh global");
    }

    #[test]
    fn collect_ordered_picks_up_vars_in_apply_type_args() {
        // The `Apply.type_args` counterpart of the param-only case: a var that
        // lives only in a type argument (closed by `node_to_debruijn` via
        // `close_type_args`) must be collected.
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        let tname = kb.intern("t");
        let f = kb.intern("f");
        let span = make_span();
        let vt = VarId::new(9, tname);
        let ta_tid = kb.alloc(Term::Var(Var::Global(vt)));
        let atom = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: f,
                pos_args: vec![],
                named_args: vec![],
                type_args: vec![(None, Value::term(ta_tid))],
            },
            span,
            None,
        );

        let mut vars = Vec::new();
        let mut seen = std::collections::HashSet::new();
        collect_occurrence_global_vars_ordered(&kb, &atom, &mut vars, &mut seen);
        assert_eq!(
            vars,
            vec![vt],
            "type-arg var must be collected, got {vars:?}"
        );
    }

    /// Build the rule-body atom `gt(Global(v0), 3)` and return `(atom, v0,
    /// gt, three_child)` for the substitution tests below.
    fn gt_atom(kb: &mut KnowledgeBase) -> (Rc<NodeOccurrence>, VarId, Symbol, Rc<NodeOccurrence>) {
        let gt = kb.intern("gt");
        let xname = kb.intern("x");
        let span = make_span();
        let v0 = VarId::new(7, xname);
        let var0 = NodeOccurrence::new_expr(Expr::Var(Var::Global(v0)), span, None);
        let three = NodeOccurrence::new_expr(Expr::Const(Literal::Int(3)), span, None);
        let atom = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: gt,
                pos_args: vec![var0, Rc::clone(&three)],
                named_args: vec![],
                type_args: vec![],
            },
            span,
            None,
        );
        (atom, v0, gt, three)
    }

    #[test]
    fn substitute_occurrence_keeps_unbound_var() {
        // WI-246: an unbound `Expr::Var(Global)` survives substitution as the
        // same variable leaf (not ⊥); with no bound leaf the whole atom keeps
        // its Rc identity.
        let mut kb = KnowledgeBase::new();
        let (atom, v0, _gt, _three) = gt_atom(&mut kb);
        let out = substitute_occurrence(&mut kb, &atom, &Substitution::new());
        assert!(
            Rc::ptr_eq(&out, &atom),
            "no bound leaf → atom unchanged (identity)"
        );
        match out.as_expr() {
            Some(Expr::Apply { pos_args, .. }) => assert!(
                matches!(pos_args[0].as_expr(), Some(Expr::Var(Var::Global(v))) if *v == v0),
                "unbound var leaf preserved",
            ),
            other => panic!("expected Apply, got {other:?}"),
        }
    }

    #[test]
    fn substitute_occurrence_binds_scalar() {
        // A var bound to a scalar becomes a `Const`; the unchanged sibling
        // keeps its Rc identity.
        let mut kb = KnowledgeBase::new();
        let (atom, v0, _gt, three) = gt_atom(&mut kb);
        let mut subst = Substitution::new();
        subst.bind_value(&kb, v0, Value::Int(42));
        let out = substitute_occurrence(&mut kb, &atom, &subst);
        match out.as_expr() {
            Some(Expr::Apply { pos_args, .. }) => {
                assert!(
                    matches!(pos_args[0].as_expr(), Some(Expr::Const(Literal::Int(42)))),
                    "bound var → Const(42), got {:?}",
                    pos_args[0].as_expr()
                );
                assert!(
                    Rc::ptr_eq(&pos_args[1], &three),
                    "unchanged sibling keeps identity"
                );
            }
            other => panic!("expected Apply, got {other:?}"),
        }
    }

    /// WI-502 Step 3 — `rebuilt_expr` carries the stamped `inferred_type` onto
    /// the rebuilt occurrence (the helper every rebuild path now routes through).
    #[test]
    fn rebuilt_expr_preserves_inferred_type() {
        let mut kb = KnowledgeBase::new();
        let int64 = kb.make_sort_ref_by_name("Int64");
        let node = NodeOccurrence::new_expr(Expr::Bottom, make_span(), None);
        node.set_inferred_type(Value::term(int64));
        let rebuilt = node.rebuilt_expr(Expr::Const(Literal::Int(1)));
        assert!(
            matches!(rebuilt.inferred_type(), Some(Value::Term { id: t, .. }) if t == int64),
            "rebuilt occurrence must carry the stamped inferred_type",
        );
    }

    /// WI-502 Step 3 — substituting a child must NOT drop the parent atom's
    /// stamped type (the "original WI-502 bug"). A bound var forces the Apply to
    /// rebuild; the rebuilt node must retain `inferred_type`.
    #[test]
    fn substitute_occurrence_carries_inferred_type() {
        let mut kb = KnowledgeBase::new();
        let (atom, v0, _gt, _three) = gt_atom(&mut kb);
        let bool_ty = kb.make_sort_ref_by_name("Bool");
        atom.set_inferred_type(Value::term(bool_ty));
        let mut subst = Substitution::new();
        subst.bind_value(&kb, v0, Value::Int(42)); // change a child → forces rebuild
        let out = substitute_occurrence(&mut kb, &atom, &subst);
        assert!(
            !Rc::ptr_eq(&out, &atom),
            "the atom should have been rebuilt"
        );
        assert!(
            matches!(out.inferred_type(), Some(Value::Term { id: t, .. }) if t == bool_ty),
            "substitute_occurrence must carry the parent atom's inferred_type",
        );
    }

    #[test]
    fn substitute_occurrence_splices_node_in_place() {
        // A var bound to a matched child occurrence (`Value::Node`) is spliced
        // in place, preserving the occurrence's Rc identity (and provenance).
        let mut kb = KnowledgeBase::new();
        let (atom, v0, _gt, _three) = gt_atom(&mut kb);
        let payload = NodeOccurrence::new_expr(Expr::Bottom, make_span(), None);
        let mut subst = Substitution::new();
        subst.bind_value(&kb, v0, Value::Node(Rc::clone(&payload)));
        let out = substitute_occurrence(&mut kb, &atom, &subst);
        match out.as_expr() {
            Some(Expr::Apply { pos_args, .. }) => assert!(
                Rc::ptr_eq(&pos_args[0], &payload),
                "Value::Node binding spliced in place (identity preserved)",
            ),
            other => panic!("expected Apply, got {other:?}"),
        }
    }

    #[test]
    fn substitute_occurrence_materializes_bound_term_preserving_nested_var() {
        // A var bound to a compound term materializes to an occurrence, and a
        // nested *unbound* var inside that term survives as `Expr::Var` — the
        // var-preservation invariant the `@[simp]` RHS builder lacks.
        use smallvec::SmallVec;
        let mut kb = KnowledgeBase::new();
        let (atom, v0, _gt, _three) = gt_atom(&mut kb);
        let s = kb.intern("s");
        let yname = kb.intern("y");
        let v1 = VarId::new(8, yname);
        // bind v0 → s(Global(v1)), with v1 left unbound
        let inner_var = kb.alloc(Term::Var(Var::Global(v1)));
        let compound = kb.alloc(Term::Fn {
            functor: s,
            pos_args: SmallVec::from_elem(inner_var, 1),
            named_args: SmallVec::new(),
        });
        let mut subst = Substitution::new();
        subst.bind_value(&kb, v0, Value::term(compound));
        let out = substitute_occurrence(&mut kb, &atom, &subst);
        match out.as_expr() {
            Some(Expr::Apply { pos_args, .. }) => match pos_args[0].as_expr() {
                Some(Expr::Apply {
                    functor,
                    pos_args: inner,
                    ..
                }) => {
                    assert_eq!(*functor, s);
                    assert!(
                        matches!(inner[0].as_expr(), Some(Expr::Var(Var::Global(v))) if *v == v1),
                        "nested unbound var preserved as Expr::Var, got {:?}",
                        inner[0].as_expr()
                    );
                }
                other => panic!("expected materialized s(...), got {other:?}"),
            },
            other => panic!("expected Apply, got {other:?}"),
        }
    }

    #[test]
    fn substitute_occurrence_substitutes_named_arg() {
        // Exercises `subst_named`: a named arg whose value is a bound var gets
        // substituted, the field symbol survives, and an unbound positional
        // sibling is preserved.
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("f");
        let key = kb.intern("k");
        let xname = kb.intern("x");
        let yname = kb.intern("y");
        let span = make_span();
        let vx = VarId::new(7, xname);
        let vy = VarId::new(8, yname);
        let pos_var = NodeOccurrence::new_expr(Expr::Var(Var::Global(vx)), span, None);
        let named_var = NodeOccurrence::new_expr(Expr::Var(Var::Global(vy)), span, None);
        let atom = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: f,
                pos_args: vec![pos_var],
                named_args: vec![(key, named_var)],
                type_args: vec![],
            },
            span,
            None,
        );
        let mut subst = Substitution::new();
        subst.bind_value(&kb, vy, Value::Int(99)); // bind only the named arg
        let out = substitute_occurrence(&mut kb, &atom, &subst);
        match out.as_expr() {
            Some(Expr::Apply {
                pos_args,
                named_args,
                ..
            }) => {
                assert!(
                    matches!(pos_args[0].as_expr(), Some(Expr::Var(Var::Global(v))) if *v == vx),
                    "unbound positional preserved",
                );
                assert_eq!(named_args[0].0, key, "field symbol survives");
                assert!(
                    matches!(
                        named_args[0].1.as_expr(),
                        Some(Expr::Const(Literal::Int(99)))
                    ),
                    "named-arg var substituted, got {:?}",
                    named_args[0].1.as_expr()
                );
            }
            other => panic!("expected Apply, got {other:?}"),
        }
    }

    #[test]
    fn substitute_occurrence_passes_through_non_var_leaves() {
        // A `Ref` child (and any non-`Var` leaf) passes through untouched,
        // keeping Rc identity — exercising the leaf/`_` passthrough arm.
        let mut kb = KnowledgeBase::new();
        let f = kb.intern("f");
        let r = kb.intern("WorkItem");
        let span = make_span();
        let ref_child = NodeOccurrence::new_expr(Expr::Ref(r), span, None);
        let atom = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: f,
                pos_args: vec![Rc::clone(&ref_child)],
                named_args: vec![],
                type_args: vec![],
            },
            span,
            None,
        );
        let out = substitute_occurrence(&mut kb, &atom, &Substitution::new());
        assert!(
            Rc::ptr_eq(&out, &atom),
            "no substitutable leaf → whole atom keeps identity"
        );
        match out.as_expr() {
            Some(Expr::Apply { pos_args, .. }) => {
                assert!(
                    Rc::ptr_eq(&pos_args[0], &ref_child),
                    "Ref leaf preserved by identity"
                );
            }
            other => panic!("expected Apply, got {other:?}"),
        }
    }

    #[test]
    fn rc_ptr_eq_identity() {
        let span = make_span();
        let occ = NodeOccurrence::new_expr(Expr::Bottom, span, None);
        let cloned = Rc::clone(&occ);
        assert!(Rc::ptr_eq(&occ, &cloned));
    }

    // ── WI-378 step 2 / WI-342-P3: Type-occurrence var walk ─────────
    //
    // No producer mints a logical var inside a Type occurrence today (denoteds
    // are Ref/Const, type-vars stay ground TypeChild::Interned), so these tests
    // hand-build the substrate case: a `Parameterized` type carrying a `Var` in
    // BOTH a ground `TypeChild::Interned(TermId)` binding and a `TypeChild::Node`
    // child occurrence (the shape a denoted-bearing dependent type would mint).
    // They pin that collect / De Bruijn close+open / σ all descend the type spine.

    /// Build `param(base = Bottom, bg = Interned(Var(vg)), bn = Node(Var(vn)))`.
    fn type_with_vars(kb: &mut KnowledgeBase, vg: VarId, vn: VarId) -> Rc<NodeOccurrence> {
        let span = make_span();
        let base_t = kb.alloc(Term::Const(Literal::Int(0)));
        let vg_t = kb.alloc(Term::Var(Var::Global(vg)));
        let bg = kb.intern("bg");
        let bn = kb.intern("bn");
        let node_child = NodeOccurrence::new_expr(Expr::Var(Var::Global(vn)), span, None);
        NodeOccurrence::new_type(
            TypeNode::Parameterized {
                base: TypeChild::Interned(base_t),
                bindings: vec![
                    (bg, TypeChild::Interned(vg_t)),
                    (bn, TypeChild::Node(node_child)),
                ],
            },
            span,
            None,
        )
    }

    /// Pull the two binding children out of a `Parameterized` type occurrence.
    fn param_bindings(occ: &Rc<NodeOccurrence>) -> (TypeChild, TypeChild) {
        match &occ.kind {
            NodeKind::Type(TypeNode::Parameterized { bindings, .. }) => {
                (bindings[0].1.clone(), bindings[1].1.clone())
            }
            other => panic!("expected Parameterized type, got {other:?}"),
        }
    }

    #[test]
    fn type_occurrence_collects_vars_in_ground_and_node_children() {
        let mut kb = KnowledgeBase::new();
        let name = kb.intern("v");
        let vg = VarId::new(1, name);
        let vn = VarId::new(2, name);
        let ty = type_with_vars(&mut kb, vg, vn);

        let mut vars = Vec::new();
        let mut seen = std::collections::HashSet::new();
        collect_value_type(&kb, &Value::Node(Rc::clone(&ty)), &mut vars, &mut seen);
        // base (ground const) has no var; bindings collect vg then vn, in order.
        assert_eq!(
            vars,
            vec![vg, vn],
            "both ground- and node-child vars collected, in order"
        );
    }

    #[test]
    fn type_occurrence_close_open_roundtrips_vars() {
        let mut kb = KnowledgeBase::new();
        let name = kb.intern("v");
        let vg = VarId::new(1, name);
        let vn = VarId::new(2, name);
        let ty = type_with_vars(&mut kb, vg, vn);

        // Close with order [vg, vn]: vg (pos 0) → DeBruijn(1), vn (pos 1) → DeBruijn(0).
        let closed = node_to_debruijn(&mut kb, &ty, &[vg, vn]);
        let (bg, bn) = param_bindings(&closed);
        match bg {
            TypeChild::Interned(t) => assert!(
                matches!(kb.terms.get(t), Term::Var(Var::DeBruijn(1))),
                "ground binding var closes to DeBruijn(1), got {:?}",
                kb.terms.get(t),
            ),
            other => panic!("expected Ground, got {other:?}"),
        }
        match bn {
            TypeChild::Node(n) => assert!(
                matches!(n.as_expr(), Some(Expr::Var(Var::DeBruijn(0)))),
                "node-child var closes to DeBruijn(0), got {:?}",
                n.as_expr(),
            ),
            other => panic!("expected Node, got {other:?}"),
        }

        // Open maps DeBruijn(i) → fresh[i] (the resolver's per-index freshening).
        // With fresh [fa, fb]: the ground child's DeBruijn(1) → fb, the node
        // child's DeBruijn(0) → fa — proving open descends the Type spine and
        // remaps both carriers by index.
        let fa = VarId::new(10, name);
        let fb = VarId::new(11, name);
        let opened = open_debruijn_node(&mut kb, &closed, &[fa, fb]);
        let (bg, bn) = param_bindings(&opened);
        match bg {
            TypeChild::Interned(t) => assert!(
                matches!(kb.terms.get(t), Term::Var(Var::Global(v)) if *v == fb),
                "ground binding DeBruijn(1) re-opens to Global(fresh[1]=fb), got {:?}",
                kb.terms.get(t),
            ),
            other => panic!("expected Ground, got {other:?}"),
        }
        match bn {
            TypeChild::Node(n) => assert!(
                matches!(n.as_expr(), Some(Expr::Var(Var::Global(v))) if *v == fa),
                "node-child DeBruijn(0) re-opens to Global(fresh[0]=fa)",
            ),
            other => panic!("expected Node, got {other:?}"),
        }
    }

    #[test]
    fn type_occurrence_unchanged_when_no_var_in_order() {
        // Behavior-preserving: closing with a var_order that misses the type's
        // vars leaves the occurrence untouched (same Rc) — the no-var denoted
        // path the loader actually exercises today.
        let mut kb = KnowledgeBase::new();
        let name = kb.intern("v");
        let vg = VarId::new(1, name);
        let vn = VarId::new(2, name);
        let ty = type_with_vars(&mut kb, vg, vn);
        let other = VarId::new(99, name);
        let closed = node_to_debruijn(&mut kb, &ty, &[other]);
        assert!(
            Rc::ptr_eq(&closed, &ty),
            "no var in order → occurrence keeps identity"
        );
    }

    #[test]
    fn type_occurrence_named_tuple_field_var_is_walked() {
        // A `NamedTuple` carries its fields as a `Value`-carried cons-list
        // (`Value::Entity`/`Tuple`), whose element field-types are themselves
        // type `Value`s. A var inside one must be collected and closed — the
        // gap the shared `map_value_type` / `collect_value_type` Entity/Tuple
        // recursion closes (mirroring `close_value_head_debruijn` / occurs-check).
        let mut kb = KnowledgeBase::new();
        let name = kb.intern("v");
        let v = VarId::new(5, name);
        let f = kb.intern("cons");
        let span = make_span();
        let v_t = kb.alloc(Term::Var(Var::Global(v)));
        // fields = entity(cons, pos = [Term(Var v)]) — a one-element field carrier.
        let fields = Value::Entity {
            functor: f,
            pos: Rc::from(vec![Value::term(v_t)]),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };
        let nt = NodeOccurrence::new_type(TypeNode::NamedTuple { fields }, span, None);

        // Collect descends the cons-list and finds v.
        let mut vars = Vec::new();
        let mut seen = std::collections::HashSet::new();
        collect_value_type(&kb, &Value::Node(Rc::clone(&nt)), &mut vars, &mut seen);
        assert_eq!(
            vars,
            vec![v],
            "var inside a NamedTuple field type is collected"
        );

        // Close descends and turns it into DeBruijn(0) (single-var order).
        let closed = node_to_debruijn(&mut kb, &nt, &[v]);
        match &closed.kind {
            NodeKind::Type(TypeNode::NamedTuple {
                fields: Value::Entity { pos, .. },
            }) => match &pos[0] {
                Value::Term { id: t, .. } => assert!(
                    matches!(kb.terms.get(*t), Term::Var(Var::DeBruijn(0))),
                    "field-type var closes to DeBruijn(0), got {:?}",
                    kb.terms.get(*t),
                ),
                other => panic!("expected Term field type, got {other:?}"),
            },
            other => panic!("expected NamedTuple Entity fields, got {other:?}"),
        }
    }

    #[test]
    fn type_occurrence_substitute_rewrites_ground_var() {
        let mut kb = KnowledgeBase::new();
        let name = kb.intern("v");
        let vg = VarId::new(1, name);
        let vn = VarId::new(2, name);
        let ty = type_with_vars(&mut kb, vg, vn);

        // σ = { vg ↦ 7 }. The ground binding's Var(vg) becomes 7; vn unbound stays.
        let seven = kb.alloc(Term::Const(Literal::Int(7)));
        let mut subst = Substitution::new();
        subst.bind(&kb, vg, seven);
        let out = substitute_occurrence(&mut kb, &ty, &subst);
        let (bg, bn) = param_bindings(&out);
        match bg {
            TypeChild::Interned(t) => {
                assert_eq!(t, seven, "vg in a ground type child rewrites to 7")
            }
            other => panic!("expected Ground, got {other:?}"),
        }
        match bn {
            TypeChild::Node(n) => assert!(
                matches!(n.as_expr(), Some(Expr::Var(Var::Global(v))) if *v == vn),
                "unbound vn stays a Global var",
            ),
            other => panic!("expected Node, got {other:?}"),
        }
    }

    /// WI-20260820-5R2XT — the walk answers only for a chain that CROSSES A MACRO
    /// EXPANSION. Both arms are the same chain shape and differ only in the pass stamped
    /// on the link, which is the whole discriminator.
    ///
    /// Driven here because the diagnostic path for the negative case is not reachable from
    /// a fixture: the typer's own lowerings that would otherwise qualify (`r.(a, b)` →
    /// `project_run`, `x.f` → `field_access`) need a FAILING return-type elimination
    /// through the synthesized callee, and neither review nor I could construct one. So
    /// what a fixture pins is the joint effect (`wi5r2xt_control_a_dot_call_…`, which needs
    /// BOTH this gate and the same-name suppression backed out to fail) and this pins the
    /// gate alone. Without it, a `TupleLiteral` — a constructor, not an operation — would
    /// be reported as the operation the author called.
    #[test]
    fn the_surface_name_needs_a_macro_link_not_merely_a_synthesized_one() {
        let mut symbols = SymbolTable::new();
        // The SHARED name, not a third copy of the literal: a rename must break this test
        // rather than leave it quietly asserting about a pass nothing stamps.
        let macro_pass =
            PassId::from_symbol(symbols.intern(crate::kb::occurrence::MACRO_EXPAND_PASS_NAME));
        let simp_pass = PassId::from_symbol(symbols.intern("anthill.kb.passes.simp"));
        let written = symbols.intern("written");
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 1);

        let source = NodeOccurrence::new_expr(
            Expr::Apply {
                recv_type: None,
                functor: written,
                pos_args: Vec::new(),
                named_args: Vec::new(),
                type_args: Vec::new(),
            },
            span,
            None,
        );
        let lowered = |by| {
            NodeOccurrence::synthesized_expr(Expr::Bottom, Rc::clone(&source), by, None)
                .surface_call_name(macro_pass)
        };

        assert_eq!(
            lowered(macro_pass),
            Some(written),
            "a macro-expanded call must report the name that was written",
        );
        assert_eq!(
            lowered(simp_pass),
            None,
            "a typer lowering is not a macro expansion and names nothing the author wrote",
        );
    }

    /// WI-20260820-5R2XT — a REBUILD keeps the rebuilt node's OWN span, not its `from`'s.
    ///
    /// Driven at the unit level because nothing in the fixture corpus reaches it: the drift
    /// needs a `@[simp]` reassembly or a De Bruijn open of a node whose span and `from`'s
    /// have been made to differ, and `reparented_from` is the only constructor that can
    /// make them differ. Found by review. The CONTROL is `synthesized_inherits_span`
    /// below: `synthesized_expr` still copies `from`'s span, which is what every other
    /// construction path relies on — this is a change to `rebuilt_expr` alone.
    #[test]
    fn a_rebuild_keeps_its_own_span_not_its_origins() {
        let mut symbols = SymbolTable::new();
        let pass = PassId::from_symbol(symbols.intern("anthill.kb.passes.test_pass"));
        let template_span = SourceSpan::new(SourceId::from_raw(0), 100, 200);
        let anchor_span = SourceSpan::new(SourceId::from_raw(0), 140, 150);
        let template = NodeOccurrence::new_expr(Expr::Bottom, template_span, None);

        // A node located at the ANCHOR but an expansion OF the template — the shape
        // `try_expand_macro` produces.
        let spliced = NodeOccurrence::new_expr(Expr::Const(Literal::Int(1)), anchor_span, None)
            .reparented_from(Rc::clone(&template), pass, None, None);
        assert_eq!(
            spliced.span, anchor_span,
            "re-parenting must not move the node's location",
        );

        let rebuilt = spliced.rebuilt_expr(Expr::Const(Literal::Int(2)));
        assert_eq!(
            rebuilt.span, anchor_span,
            "a rebuild took its span from `from` ({template_span:?}), so the spliced node's \
             location drifted onto its template",
        );
        match &rebuilt.kind {
            NodeKind::Expr {
                origin: OccurrenceOrigin::Synthesized { from, .. },
                ..
            } => assert!(
                Rc::ptr_eq(from, &template),
                "a rebuild must keep the provenance it was re-parented onto",
            ),
            other => panic!("expected a Synthesized Expr, got {other:?}"),
        }
    }

    #[test]
    fn synthesized_inherits_span() {
        let mut symbols = SymbolTable::new();
        let pass_sym = symbols.intern("anthill.kb.passes.test_pass");
        let pass = PassId::from_symbol(pass_sym);
        let source_span = SourceSpan::new(SourceId::from_raw(0), 100, 200);
        let source = NodeOccurrence::new_expr(Expr::Bottom, source_span, None);

        let synth = NodeOccurrence::synthesized_expr(
            Expr::Const(Literal::Int(1)),
            Rc::clone(&source),
            pass,
            None,
        );

        assert_eq!(synth.span, source_span);
        match &synth.kind {
            NodeKind::Expr {
                origin: OccurrenceOrigin::Synthesized { from, by, .. },
                ..
            } => {
                assert!(Rc::ptr_eq(from, &source));
                assert_eq!(by.symbol(), pass_sym);
            }
            _ => panic!("expected synthesized Expr"),
        }
    }

    #[test]
    fn wi559_set_literal_round_trips_through_occurrence() {
        // WI-559: a `SetLiteral` term stores its elements as `pos_args` (like
        // `ListLiteral`). The term→occurrence build formerly walked a cons/nil
        // spine (`collect_list_visits`), which silently yielded zero — every
        // element dropped. The build now reads `pos_args`, and reify mints the
        // `SetLiteral` term twin, so a set literal round-trips losslessly.
        use crate::kb::load::register_prelude;
        use smallvec::SmallVec;
        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        let set_sym = kb.resolve_symbol(dt::qualified(dt::SET_LITERAL));
        let a = kb.alloc(Term::Const(Literal::Int(1)));
        let b = kb.alloc(Term::Const(Literal::Int(2)));
        let set_tid = kb.alloc(Term::Fn {
            functor: set_sym,
            pos_args: SmallVec::from_slice(&[a, b]),
            named_args: SmallVec::new(),
        });

        let occ = materialize_from_handle(&kb, set_tid);
        match occ.as_expr() {
            Some(Expr::SetLit(elems)) => {
                assert_eq!(elems.len(), 2, "both set elements must survive the build");
                assert!(matches!(
                    elems[0].as_expr(),
                    Some(Expr::Const(Literal::Int(1)))
                ));
                assert!(matches!(
                    elems[1].as_expr(),
                    Some(Expr::Const(Literal::Int(2)))
                ));
            }
            other => panic!("expected SetLit, got {other:?}"),
        }

        let round = occurrence_to_term(&mut kb, &occ);
        assert_eq!(
            round, set_tid,
            "set literal must reify to its original term twin"
        );
    }

    #[test]
    fn wi559_tuple_literal_round_trips_through_occurrence() {
        // WI-559: a `TupleLiteral` term stores its elements as `named_args`
        // (positional surface `(a, b)` → `_1`/`_2` labels; declared names stay).
        // The build formerly walked a cons/nil spine and dropped every element;
        // it now reads `named_args`, and reify mints the `TupleLiteral` twin.
        use crate::kb::load::register_prelude;
        use smallvec::SmallVec;
        let mut kb = KnowledgeBase::new();
        register_prelude(&mut kb);
        let tuple_sym = kb.resolve_symbol(dt::qualified(dt::TUPLE_LITERAL));
        // The converter encodes positional surface `(a, b)` as `_1`/`_2` labels
        // (convert.rs `intern_positional_label`), so build that exact shape.
        let k1 = kb.intern("_1");
        let k2 = kb.intern("_2");
        let a = kb.alloc(Term::Const(Literal::Int(1)));
        let b = kb.alloc(Term::Const(Literal::Int(2)));
        let tuple_tid = kb.alloc(Term::Fn {
            functor: tuple_sym,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(k1, a), (k2, b)]),
        });

        let occ = materialize_from_handle(&kb, tuple_tid);
        match occ.as_expr() {
            Some(Expr::TupleLit { positional, named }) => {
                assert!(positional.is_empty(), "tuple elements ride in named_args");
                assert_eq!(named.len(), 2, "both tuple elements must survive the build");
                assert_eq!(named[0].0, k1);
                assert_eq!(named[1].0, k2);
                assert!(matches!(
                    named[0].1.as_expr(),
                    Some(Expr::Const(Literal::Int(1)))
                ));
                assert!(matches!(
                    named[1].1.as_expr(),
                    Some(Expr::Const(Literal::Int(2)))
                ));
            }
            other => panic!("expected TupleLit, got {other:?}"),
        }

        let round = occurrence_to_term(&mut kb, &occ);
        assert_eq!(
            round, tuple_tid,
            "tuple literal must reify to its original term twin"
        );
    }
    /// WI-819: a pattern annotation is `Expr`-kind even when the type it came from
    /// rode the `Value::Node` (denoted) carrier — and collect/close therefore stay
    /// in LOCKSTEP over it.
    ///
    /// This is a regression pin with a measured history. An earlier cut passed a
    /// `Value::Node` straight through into the slot, to keep a compound type
    /// projection on the carrier `eliminate_type_projections` understood. That put
    /// a `Type`-kind occurrence in an ordinary occurrence-child slot, and the two
    /// walkers that must agree about a rule body's vars DISAGREE about that kind:
    /// `node_to_debruijn` closes it (via `rewrite_type_occurrence`), while
    /// `collect_occurrence_global_vars_ordered` asserts on it and collects
    /// NOTHING — a stray `Global` left in a stored rule body and an undercounted
    /// arity. The fix was at the other end: the projection resolver reads its
    /// receiver carrier-neutrally, so the annotation never needs to carry a shape
    /// merely to be understood.
    #[test]
    fn wi819_annotation_is_expr_kind_so_collect_and_close_agree() {
        use crate::kb::load::register_prelude;
        use crate::kb::term::Var;
        let mut kb = KnowledgeBase::new();
        // `value_to_term` on a `Denoted` type resolves prelude entities.
        register_prelude(&mut kb);
        let xname = kb.intern("x");
        let span = make_span();
        let v0 = VarId::new(7, xname);

        // A denoted-bearing (Node-carried) type whose spine holds a Global.
        let node_ty = Value::Node(NodeOccurrence::new_type(
            TypeNode::Denoted {
                value: NodeOccurrence::new_expr(Expr::Var(Var::Global(v0)), span, None),
            },
            span,
            None,
        ));
        let ann = value_to_pattern_annotation(&mut kb, &node_ty, span);
        assert!(
            matches!(ann.kind, NodeKind::Expr { .. }),
            "a Node-carried type must LOWER to an Expr-kind annotation, got {:?}",
            std::mem::discriminant(&ann.kind),
        );

        let pattern = NodeOccurrence::new_pattern_annotated(
            Pattern::Var { name: xname },
            Some(ann),
            span,
            None,
        );

        // The closer rewrites the annotation...
        let closed = node_to_debruijn(&mut kb, &pattern, &[v0]);
        let closed_ann = closed
            .pattern_type_ann()
            .expect("annotation survives close");
        let closer_saw_it = !Rc::ptr_eq(closed_ann, pattern.pattern_type_ann().unwrap());

        // ...and the collector must see the SAME var, or the rule body keeps a
        // stray Global that escaped per-call freshening.
        let mut vars = Vec::new();
        let mut seen = std::collections::HashSet::new();
        collect_occurrence_global_vars_ordered(&kb, &pattern, &mut vars, &mut seen);

        assert!(
            closer_saw_it,
            "control: the closer must actually rewrite this annotation"
        );
        assert_eq!(
            vars,
            vec![v0],
            "collect/close LOCKSTEP: the closer rewrote the annotation, so the collector \
             must have reported its var",
        );
    }
}
