/// Substitution Tree — discrimination tree with variable binding.
///
/// A multi-level index over terms. Query traversal is driven directly by the
/// query term's structure (no intermediate key extraction). At variable
/// positions, all subtrees are explored; bindings are recorded as `VarPath`
/// and resolved at the leaf from the fact term.
///
/// Two edge types at each node:
/// - **Concrete edges** (`HashMap<DiscrimKey, Node>`): dispatch on specific value
/// - **Variable edges** (`Vec<(VarId, Node)>`): match anything, bind VarId
///
/// See: docs/stage0/rust-term-store-design.md §7.6
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

use super::node_occurrence::NodeOccurrence;
use super::persist_subst::{ArgPos, BindValue, PersistSubst, SmallSubst, VarPath};
use super::subst::Substitution;
#[cfg(test)]
use super::term::Term;
use super::term::{Literal, TermId, Var, VarId};
use super::term_view::{TermView, ViewHead, ViewItem};
use super::KnowledgeBase;
use crate::eval::value::Value;
use crate::intern::Symbol;

// ── DiscrimKey — concrete edge labels ───────────────────────────

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum DiscrimKey {
    Functor(Symbol),
    Arity(u16),
    NamedKey(Symbol),
    Positional,
    Lit(Literal),
    Ident(Symbol),
    /// A `Rigid` (skolem / eigenvariable) var, keyed by its `VarId` *identity*.
    /// Unlike a wildcard var-edge (which matches any subterm), this concrete
    /// edge matches only the SAME rigid — a skolem is a constant, not a
    /// pattern var, so it belongs with the other constant keys (`Lit`/`Ident`/…),
    /// not in `var_edges`. This is what keeps two distinct skolems apart and
    /// stops a rigid goal var from over-matching a concrete fact.
    RigidVar(VarId),
    Bottom,
}

/// The node `keys` lead to from `node`.
fn follow<'n, L>(node: &'n DiscrimNode<L>, keys: &[DiscrimKey]) -> Option<&'n DiscrimNode<L>> {
    keys.iter().try_fold(node, |node, key| node.concrete.get(key).map(|child| &**child))
}

/// The order the tree walks a compound's NAMED arguments in
/// ([`KnowledgeBase::sort_named_keys_for_matching`]) — by symbol, whatever order the term
/// holds them in. A clause head and a goal that write one key set in two orders are one
/// application (`r(a: 3, b: 4)` answers `r(b: ?y, a: ?x)`), so they descend one path; the
/// paths a match records are keyed by the symbol ([`ArgPos::Named`]), never by where a
/// key stood. Insert, remove and both query walks read this one order. A named tuple
/// keeps the order it holds: `(x: 1, y: 2)` and `(y: 2, x: 1)` are two values and must
/// not share a path.
fn walk_named_keys<V: TermView + ?Sized>(
    kb: &KnowledgeBase,
    view: &V,
    functor: Symbol,
) -> Vec<Symbol> {
    let mut keys = view.named_keys(kb);
    kb.sort_named_keys_for_matching(functor, &mut keys);
    keys
}

// ── DiscrimNode — tree node ─────────────────────────────────────

/// Children are `Arc<DiscrimNode>`, making the tree a PERSISTENT (path-copying)
/// structure: `Clone` is O(1) — a shallow copy of this node's edge maps as
/// `Arc` bumps, sharing every subtree. Mutation goes through `Arc::make_mut`, so
/// `insert` clones only the nodes along the touched path and leaves the rest
/// shared (proposal-050 / WI-537: a `FlowEnv`'s Γ overlay forks at every
/// control-flow split, and each fork must be O(path), not O(tree) — see
/// [`SubstTree::insert_walk`]).
///
/// One representation serves BOTH consumers: the Γ overlay (snapshots shared,
/// refcount > 1 → `make_mut` path-copies) and the main KB fact index (uniquely
/// owned during its mutable build, refcount == 1 → `make_mut` is a no-op
/// clone-wise, so index build cost is unchanged). `Drop` recurses only into
/// uniquely-owned children (see below), so a shared subtree is never freed
/// twice and a deep unique chain never overflows the host stack.
///
/// `Arc`, NOT `Rc`, since WI-20261009-D0SD4, and it is what lets a third consumer in:
/// a tree holds keys, variables and leaves and nothing bound to a thread, so with
/// atomic counts it is `Send + Sync` and [`crate::kb::KnowledgeBase::deep_clone`] takes
/// it as it takes any plain field — an O(fan-out) clone that SHARES the subtrees with
/// the original, each side path-copying what it later writes. Copied node by node, as
/// an `Rc` tree had to be, it was three quarters of what a copy of a loaded stdlib
/// cost (28.6 ms of 38, optimized), and that copy recursed over the tree's depth, which
/// the `Drop` below exists to avoid.
#[derive(Clone)]
struct DiscrimNode<L> {
    concrete: HashMap<DiscrimKey, Arc<DiscrimNode<L>>>,
    var_edges: Vec<(Var, Arc<DiscrimNode<L>>)>,
    leaves: Vec<L>,
}

impl<L> DiscrimNode<L> {
    fn new() -> Self {
        DiscrimNode {
            concrete: HashMap::new(),
            var_edges: Vec::new(),
            leaves: Vec::new(),
        }
    }

    fn is_empty(&self) -> bool {
        self.concrete.is_empty() && self.var_edges.is_empty() && self.leaves.is_empty()
    }
}

/// Iterative `Drop` for `DiscrimNode`. The default Drop walks every
/// nested `DiscrimNode` value recursively (one host stack frame per
/// tree depth) — fine for shallow indexes but blows the default 2 MiB
/// debug-build stack when the discrimination tree gets deep (e.g. the
/// 624-line typing_pass_spec.anthill builds a deeply-branched index).
/// Drain children into an explicit work stack and decrement
/// iteratively so each `DiscrimNode`'s natural Drop finds emptied
/// fields and adds no further frames.
impl<L> Drop for DiscrimNode<L> {
    fn drop(&mut self) {
        let mut stack: Vec<DiscrimNode<L>> = Vec::new();
        steal_discrim_children(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            steal_discrim_children(&mut node, &mut stack);
            // `node` drops here; its `concrete` and `var_edges` have
            // been emptied so the recursive Drop call into this impl
            // finds nothing to drain.
        }
    }
}

fn steal_discrim_children<L>(node: &mut DiscrimNode<L>, stack: &mut Vec<DiscrimNode<L>>) {
    // Children are `Arc`-shared: descend only into one we solely own
    // (`into_inner` is `Some` iff refcount was 1, consuming it). A child still
    // shared by another snapshot is left to its other owners — its `Arc` here
    // just decrements: no recursion, no double free.
    for (_, child) in std::mem::take(&mut node.concrete) {
        if let Some(inner) = Arc::into_inner(child) {
            stack.push(inner);
        }
    }
    for (_, child) in std::mem::take(&mut node.var_edges) {
        if let Some(inner) = Arc::into_inner(child) {
            stack.push(inner);
        }
    }
    // `leaves` are owned `L` values (RuleId-shaped in practice) — no
    // recursive Drop concern.
}

/// Descend into the child under `key` (creating it if absent), forking it for
/// writing via `Arc::make_mut`. The single home of the persistent-tree write
/// invariant on the concrete-edge insert path: a node shared with another
/// snapshot (a Γ overlay's COW fork) is path-copied here, while a uniquely-owned
/// node (the main index during its build, refcount 1) is edited in place.
fn make_mut_child<L: Clone>(
    map: &mut HashMap<DiscrimKey, Arc<DiscrimNode<L>>>,
    key: DiscrimKey,
) -> &mut DiscrimNode<L> {
    Arc::make_mut(
        map.entry(key)
            .or_insert_with(|| Arc::new(DiscrimNode::new())),
    )
}

/// As [`make_mut_child`] but for the remove path: fork an *existing* child for
/// writing, or `None` if absent. Same `make_mut` discipline — only the main
/// (unshared) index ever removes, so this never actually clones in practice.
fn get_mut_child<'a, L: Clone>(
    map: &'a mut HashMap<DiscrimKey, Arc<DiscrimNode<L>>>,
    key: &DiscrimKey,
) -> Option<&'a mut DiscrimNode<L>> {
    map.get_mut(key).map(Arc::make_mut)
}

// ── SubstTree — top-level structure ─────────────────────────────

#[derive(Clone)]
pub(crate) struct SubstTree<L> {
    root: DiscrimNode<L>,
}

impl<L> SubstTree<L> {
    pub(crate) fn new() -> Self {
        SubstTree {
            root: DiscrimNode::new(),
        }
    }

    /// No stored pattern. The proposal-050 Γ overlay uses this to read whether
    /// the local context is the empty seed (Γ₀) vs a narrowed branch env.
    pub(crate) fn is_empty(&self) -> bool {
        self.root.is_empty()
    }
}

/// Whether [`SubstTree::insert_pattern`] can index `view` without tripping its
/// `Opaque` panic — i.e. every head along the whole structure is a concrete key
/// (`Functor` / `Const` / `Ident` / `Bottom`) or a variable (which routes to a
/// var-edge). Mirrors the [`SubstTree::insert_walk`]
/// recursion, so it is the authoritative pre-check.
///
/// The proposal-050 (WI-537) Γ overlay uses this to SKIP a non-indexable fact —
/// a raw `if`-condition occurrence carrying an elaborated / `Opaque` sub-part.
/// Such a fact could never unify with a
/// clean goal-shaped membership query, so excluding it is lossless; and it
/// spares the strict rule-head invariant `insert_pattern` rightly enforces
/// (loud panic) rather than weakening that invariant for the overlay's sake.
pub(crate) fn view_is_indexable<V: TermView>(kb: &KnowledgeBase, view: &V) -> bool {
    // A variable of any kind routes to a var-edge — always indexable.
    if view.index_var(kb).is_some() {
        return true;
    }
    match view.head(kb) {
        ViewHead::Functor {
            functor: _,
            pos_arity,
            ..
        } => {
            (0..pos_arity).all(|i| {
                view.pos_arg(kb, i)
                    .map_or(false, |a| view_is_indexable(kb, &a))
            }) && view.named_keys(kb).into_iter().all(|s| {
                view.named_arg(kb, s)
                    .map_or(false, |a| view_is_indexable(kb, &a))
            })
        }
        ViewHead::Const(_) | ViewHead::Ident(_) | ViewHead::Bottom => true,
        ViewHead::Opaque => false,
        // Routed to a var-edge by `index_var` above; unreachable, treated as ok.
        ViewHead::Var(_) => true,
    }
}

// ── OwnedView — a lifetime-free child descriptor ────────────────
//
// The remove walk flattens a nested compound's args together with the
// remaining outer args into one sequence (the pruning back-walk needs them
// contiguous). A borrowed [`ViewItem`] can't survive that splice — its
// `Value` arm borrows its parent, whose borrow ends each recursion level.
// `OwnedView` owns its payload (an `Rc`/`Value` clone — cheap; remove is the
// cold retract path), so flattened sequences carry no borrow. It re-exposes a
// [`ViewItem`] on demand via [`OwnedView::view`]. The insert walk keeps the
// borrowed `ViewItem` — it never stores a child across recursion levels.

#[derive(Clone)]
enum OwnedView {
    Term(TermId),
    Value(Value),
    Node(Rc<NodeOccurrence>),
}

impl OwnedView {
    fn from_item(item: &ViewItem<'_>) -> Self {
        match item {
            ViewItem::Term(t) => OwnedView::Term(*t),
            // A computed child is ALREADY owned — the clone is the same cost as
            // the borrowed arm's, and both land in one `OwnedView::Value`, so the
            // flattened sequence cannot tell which carrier it came from.
            ViewItem::Value(v) => OwnedView::Value((*v).clone()),
            ViewItem::Owned(v) => OwnedView::Value(v.clone()),
            ViewItem::Node(occ) => OwnedView::Node(Rc::clone(occ)),
        }
    }

    fn view(&self) -> ViewItem<'_> {
        match self {
            OwnedView::Term(t) => ViewItem::Term(*t),
            OwnedView::Value(v) => ViewItem::Value(v),
            OwnedView::Node(occ) => ViewItem::Node(Rc::clone(occ)),
        }
    }
}

// ── View-driven insert ──────────────────────────────────────────

// `L: Clone` because `insert` / `remove` descend through `Arc::make_mut`, which
// clones a node when it is shared (a Γ snapshot). The main index is uniquely
// owned, so `make_mut` there never actually clones.
impl<L: Clone> SubstTree<L> {
    /// Insert a ground term. Ground heads carry no variables, so the pattern
    /// walk indexes them identically — its var-edge arm is simply never
    /// reached. Test-only today; the live ground path is `assert_fact` →
    /// `insert_pattern`.
    #[allow(dead_code)]
    pub(crate) fn insert_ground<V: TermView>(&mut self, kb: &KnowledgeBase, term: &V, leaf: L) {
        self.insert_pattern(kb, term, leaf)
    }

    /// Insert a stored pattern (a rule / fact head), creating concrete edges
    /// for structure and var-edges for variables. Driven by [`TermView`]
    /// (WI-348): a `TermId` head and a `Value::Node`-carrying value fact
    /// decompose into the *same* structural [`DiscrimKey`]s, so both index
    /// identically.
    pub(crate) fn insert_pattern<V: TermView>(&mut self, kb: &KnowledgeBase, pattern: &V, leaf: L) {
        let node = Self::insert_walk(&mut self.root, kb, pattern);
        node.leaves.push(leaf);
    }

    /// Walk the view's structure, creating edges. Returns the final node.
    /// The "recurse into this child" pointer is a [`ViewItem`] (itself a
    /// `TermView`), not a `TermId` — so a Node child is walked in place.
    fn insert_walk<'a, V: TermView>(
        node: &'a mut DiscrimNode<L>,
        kb: &KnowledgeBase,
        view: &V,
    ) -> &'a mut DiscrimNode<L> {
        // A stored-pattern variable routes by kind (see [`TermView::index_var`]):
        // a flex `Global` / bound `DeBruijn` is a WILDCARD pattern var → a
        // var-edge (matches any subterm); a `Rigid` skolem is a CONSTANT → a
        // `RigidVar` concrete edge (matches only the same rigid).
        if let Some(var) = view.index_var(kb) {
            if let Var::Rigid(vid) = var {
                return make_mut_child(&mut node.concrete, DiscrimKey::RigidVar(vid));
            }
            let pos = node.var_edges.iter().position(|(v, _)| *v == var);
            return if let Some(idx) = pos {
                Arc::make_mut(&mut node.var_edges[idx].1)
            } else {
                node.var_edges.push((var, Arc::new(DiscrimNode::new())));
                let last = node.var_edges.len() - 1;
                Arc::make_mut(&mut node.var_edges[last].1)
            };
        }
        match view.head(kb) {
            ViewHead::Functor {
                functor,
                pos_arity,
                named_arity,
            } => {
                let arity = pos_arity + named_arity;
                let n = make_mut_child(&mut node.concrete, DiscrimKey::Functor(functor));
                let n = make_mut_child(&mut n.concrete, DiscrimKey::Arity(arity as u16));
                Self::insert_walk_args(n, kb, view, functor, pos_arity)
            }
            ViewHead::Const(lit) => make_mut_child(&mut node.concrete, DiscrimKey::Lit(lit)),
            ViewHead::Ident(sym) => make_mut_child(&mut node.concrete, DiscrimKey::Ident(sym)),
            ViewHead::Bottom => make_mut_child(&mut node.concrete, DiscrimKey::Bottom),
            // Opaque heads (closures, streams, post-elaboration forms …) carry no concrete
            // discrimination key. A leaf attached at the current node would be
            // unreachable by exact query — the query walk follows only var-edges
            // for these heads — and would collide with every other such head in
            // one undiscriminated bucket. Stored-pattern *variables* of any kind
            // (Global / Rigid / DeBruijn) do NOT reach here — `index_var` routes
            // them to a var-edge above, for every carrier including occurrence
            // value heads (WI-373). No fact/rule form in use today produces a
            // opaque stored head; fail loudly rather than silently
            // mis-index (Phase A review guard #1/#2).
            ViewHead::Opaque => panic!(
                "discrim insert: opaque head carries no \
                 discrimination key — value-fact keying is unimplemented \
                 (WI-348 Phase B/C)"
            ),
            // Variables of every kind (Global / Rigid / DeBruijn) were routed
            // to a var-edge by `index_var` above, so a bare `Var` head is
            // unreachable here.
            ViewHead::Var(_) => unreachable!("Var head handled by index_var"),
        }
    }

    /// Walk a compound's args in canonical order — positionals first, then
    /// named in [`walk_named_keys`] order — the same order the query
    /// walk uses, so insert and lookup descend the tree in lockstep.
    fn insert_walk_args<'a, V: TermView>(
        node: &'a mut DiscrimNode<L>,
        kb: &KnowledgeBase,
        view: &V,
        functor: Symbol,
        pos_arity: usize,
    ) -> &'a mut DiscrimNode<L> {
        let mut cur = node;
        for i in 0..pos_arity {
            let arg = view.pos_arg(kb, i).expect("pos_arg in range during insert");
            cur = make_mut_child(&mut cur.concrete, DiscrimKey::Positional);
            cur = Self::insert_walk(cur, kb, &arg);
        }
        for sym in walk_named_keys(kb, view, functor) {
            let arg = view
                .named_arg(kb, sym)
                .expect("named_arg present during insert");
            cur = make_mut_child(&mut cur.concrete, DiscrimKey::NamedKey(sym));
            cur = Self::insert_walk(cur, kb, &arg);
        }
        cur
    }

    // ── View-driven remove ──────────────────────────────────────

    /// Take `leaf` out from under the pattern `view`, whose variables the walk follows by
    /// identity, as the insert made them.
    pub(crate) fn remove<V: TermView>(&mut self, kb: &KnowledgeBase, view: &V, leaf: &L)
    where
        L: PartialEq,
    {
        Self::remove_walk(&mut self.root, kb, view, leaf);
    }

    /// Walk the view's structure to find and remove a leaf, pruning empty
    /// nodes on the way back. The structural mirror of [`insert_walk`]
    /// (WI-348).
    fn remove_walk<V: TermView>(
        node: &mut DiscrimNode<L>,
        kb: &KnowledgeBase,
        view: &V,
        leaf: &L,
    ) -> bool
    where
        L: PartialEq,
    {
        // Removing a var-headed pattern by structure is never requested — the
        // callers retract stored ground/`TermId` heads. Mirror the old
        // `Term::Var(_)` no-op.
        if view.index_var(kb).is_some() {
            return node.is_empty();
        }
        match view.head(kb) {
            ViewHead::Functor {
                functor,
                pos_arity,
                named_arity,
            } => {
                let arity = pos_arity + named_arity;
                let fk = DiscrimKey::Functor(functor);
                let prune_fn = if let Some(fn_child) = get_mut_child(&mut node.concrete, &fk) {
                    let ak = DiscrimKey::Arity(arity as u16);
                    let prune_ar =
                        if let Some(ar_child) = get_mut_child(&mut fn_child.concrete, &ak) {
                            let arg_seq = Self::owned_arg_seq(kb, view, functor, pos_arity);
                            Self::remove_walk_args(ar_child, kb, &arg_seq, 0, leaf)
                        } else {
                            false
                        };
                    if prune_ar {
                        fn_child.concrete.remove(&ak);
                    }
                    fn_child.is_empty()
                } else {
                    false
                };
                if prune_fn {
                    node.concrete.remove(&fk);
                }
                node.is_empty()
            }
            ViewHead::Const(lit) => Self::remove_at_leaf_key(node, DiscrimKey::Lit(lit), leaf),
            ViewHead::Ident(sym) => Self::remove_at_leaf_key(node, DiscrimKey::Ident(sym), leaf),
            ViewHead::Bottom => Self::remove_at_leaf_key(node, DiscrimKey::Bottom, leaf),
            // Mirror of `insert_walk`'s guard: such a head can never have been
            // inserted (insert panics on it), so retracting one is a logic
            // error (Phase A review guard #1/#2).
            ViewHead::Opaque => panic!(
                "discrim remove: opaque head carries no \
                 discrimination key — value-fact keying is unimplemented \
                 (WI-348 Phase B/C)"
            ),
            // Variables were routed by `index_var` above (handled at the top
            // of this fn for the structural-var no-op case).
            ViewHead::Var(_) => unreachable!("Var head handled by index_var"),
        }
    }

    /// The canonical arg sequence (positionals then named, in
    /// [`walk_named_keys`] order) as owned, borrow-free [`OwnedView`]
    /// descriptors, so a nested compound's args can be flattened with the
    /// remaining outer args.
    fn owned_arg_seq<V: TermView>(
        kb: &KnowledgeBase,
        view: &V,
        functor: Symbol,
        pos_arity: usize,
    ) -> Vec<(DiscrimKey, OwnedView)> {
        let mut seq = Vec::new();
        for i in 0..pos_arity {
            let item = view.pos_arg(kb, i).expect("pos_arg in range during remove");
            seq.push((DiscrimKey::Positional, OwnedView::from_item(&item)));
        }
        for sym in walk_named_keys(kb, view, functor) {
            let item = view
                .named_arg(kb, sym)
                .expect("named_arg present during remove");
            seq.push((DiscrimKey::NamedKey(sym), OwnedView::from_item(&item)));
        }
        seq
    }

    /// Remove leaf at a terminal key, prune if empty.
    fn remove_at_leaf_key(node: &mut DiscrimNode<L>, key: DiscrimKey, leaf: &L) -> bool
    where
        L: PartialEq,
    {
        let prune = if let Some(child) = get_mut_child(&mut node.concrete, &key) {
            if let Some(pos) = child.leaves.iter().position(|l| l == leaf) {
                child.leaves.swap_remove(pos);
            }
            child.is_empty()
        } else {
            false
        };
        if prune {
            node.concrete.remove(&key);
        }
        node.is_empty()
    }

    /// Walk through arg sequence, one arg at a time, pruning on the way back.
    fn remove_walk_args(
        node: &mut DiscrimNode<L>,
        kb: &KnowledgeBase,
        arg_seq: &[(DiscrimKey, OwnedView)],
        idx: usize,
        leaf: &L,
    ) -> bool
    where
        L: PartialEq,
    {
        if idx == arg_seq.len() {
            if let Some(pos) = node.leaves.iter().position(|l| l == leaf) {
                node.leaves.swap_remove(pos);
            }
            return node.is_empty();
        }

        let marker = arg_seq[idx].0.clone();
        let prune = if let Some(marker_child) = get_mut_child(&mut node.concrete, &marker) {
            Self::remove_walk_arg_value(marker_child, kb, &arg_seq[idx].1, arg_seq, idx, leaf)
        } else {
            false
        };
        if prune {
            node.concrete.remove(&marker);
        }
        node.is_empty()
    }

    /// Walk a single arg's value, then continue with remaining args.
    fn remove_walk_arg_value(
        node: &mut DiscrimNode<L>,
        kb: &KnowledgeBase,
        arg: &OwnedView,
        arg_seq: &[(DiscrimKey, OwnedView)],
        idx: usize,
        leaf: &L,
    ) -> bool
    where
        L: PartialEq,
    {
        let view = arg.view();
        // A variable is followed by identity, as the insert made its edge: a `Rigid` by its
        // concrete key, any other by the var-edge of that variable. A type key's open slot is
        // one (077 S3.4), and so is a rule head's variable argument.
        if let Some(var) = view.index_var(kb) {
            if let Var::Rigid(vid) = var {
                return Self::remove_value_then_continue(node, DiscrimKey::RigidVar(vid), kb, arg_seq, idx, leaf);
            }
            let Some(pos) = node.var_edges.iter().position(|(v, _)| *v == var) else {
                return node.is_empty();
            };
            let prune = Self::remove_walk_args(Arc::make_mut(&mut node.var_edges[pos].1), kb, arg_seq, idx + 1, leaf);
            if prune {
                node.var_edges.remove(pos);
            }
            return node.is_empty();
        }
        match view.head(kb) {
            ViewHead::Functor {
                functor,
                pos_arity,
                named_arity,
            } => {
                let arity = pos_arity + named_arity;
                let fk = DiscrimKey::Functor(functor);
                let prune_fn = if let Some(fn_child) = get_mut_child(&mut node.concrete, &fk) {
                    let ak = DiscrimKey::Arity(arity as u16);
                    let prune_ar =
                        if let Some(ar_child) = get_mut_child(&mut fn_child.concrete, &ak) {
                            let mut combined = Self::owned_arg_seq(kb, &view, functor, pos_arity);
                            combined.extend(arg_seq[idx + 1..].iter().cloned());
                            Self::remove_walk_args(ar_child, kb, &combined, 0, leaf)
                        } else {
                            false
                        };
                    if prune_ar {
                        fn_child.concrete.remove(&ak);
                    }
                    fn_child.is_empty()
                } else {
                    false
                };
                if prune_fn {
                    node.concrete.remove(&fk);
                }
                node.is_empty()
            }
            ViewHead::Const(lit) => {
                Self::remove_value_then_continue(node, DiscrimKey::Lit(lit), kb, arg_seq, idx, leaf)
            }
            ViewHead::Ident(sym) => Self::remove_value_then_continue(
                node,
                DiscrimKey::Ident(sym),
                kb,
                arg_seq,
                idx,
                leaf,
            ),
            ViewHead::Bottom => {
                Self::remove_value_then_continue(node, DiscrimKey::Bottom, kb, arg_seq, idx, leaf)
            }
            // Mirror of `insert_walk_args`' guard: such an arg can never have
            // been inserted, so encountering one on remove is a logic error
            // (Phase A review guard #1/#2).
            ViewHead::Opaque => panic!(
                "discrim remove: opaque arg carries no \
                 discrimination key — value-fact keying is unimplemented \
                 (WI-348 Phase B/C)"
            ),
            // Variables were handled by the `index_var` check above.
            ViewHead::Var(_) => unreachable!("Var arg handled by index_var"),
        }
    }

    /// Follow a value key, continue with remaining args, prune if empty.
    fn remove_value_then_continue(
        node: &mut DiscrimNode<L>,
        key: DiscrimKey,
        kb: &KnowledgeBase,
        arg_seq: &[(DiscrimKey, OwnedView)],
        idx: usize,
        leaf: &L,
    ) -> bool
    where
        L: PartialEq,
    {
        let prune = if let Some(child) = get_mut_child(&mut node.concrete, &key) {
            Self::remove_walk_args(child, kb, arg_seq, idx + 1, leaf)
        } else {
            false
        };
        if prune {
            node.concrete.remove(&key);
        }
        node.is_empty()
    }
}

// ── A goal's type key (077 S3.4) ────────────────────────────────

/// One step of a goal's type key as the tree spells a term: a key to follow, or `None` for the
/// goal's wildcard (`__any_type`, or a variable), which takes one whole stored term.
/// `term_end` is where the term starting here ends, for a step that starts one; an arity and an
/// argument's edge start none.
struct KeyToken {
    key: Option<DiscrimKey>,
    term_end: Option<usize>,
}

/// The TYPES a goal is asked at (`HeadTypes(t₁, …, tₙ)`, proposal 060 §6), spelled as the tree
/// spells a term ([`SubstTree::insert_pattern`]), for the walk that selects the heads with types
/// that matches it ([`SubstTree::key_ends`]).
pub(crate) struct GoalTypeKey {
    /// Each key the goal is asked at: one, or several where the load chose rules that write
    /// different types at a column (proposal 060 §4, [`GoalTypeKey::any_of`]).
    keys: Vec<Vec<KeyToken>>,
}

impl GoalTypeKey {
    /// The spelling of a goal asked at each of `keys` ([`Self::new`]).
    pub(crate) fn any_of(kb: &KnowledgeBase, keys: &[TermId], any: Option<Symbol>) -> GoalTypeKey {
        GoalTypeKey {
            keys: keys.iter().map(|&key| Self::spelled(kb, key, any)).collect(),
        }
    }

    #[cfg(test)]
    pub(crate) fn new(kb: &KnowledgeBase, key: TermId, any: Option<Symbol>) -> GoalTypeKey {
        Self::any_of(kb, &[key], any)
    }

    /// `key`'s spelling. `any` is the wildcard's symbol (`__any_type`), `None` where it was
    /// never interned and so is in no key. A variable of the key is a wildcard too: a goal
    /// whose type is not known there selects nothing by it.
    fn spelled(kb: &KnowledgeBase, key: TermId, any: Option<Symbol>) -> Vec<KeyToken> {
        enum Work {
            Term(TermId),
            Edge(DiscrimKey),
            Close(usize),
        }
        let mut tokens: Vec<KeyToken> = Vec::new();
        let mut stack = vec![Work::Term(key)];
        while let Some(work) = stack.pop() {
            let t = match work {
                Work::Edge(k) => {
                    tokens.push(KeyToken {
                        key: Some(k),
                        term_end: None,
                    });
                    continue;
                }
                Work::Close(start) => {
                    tokens[start].term_end = Some(tokens.len());
                    continue;
                }
                Work::Term(t) => t,
            };
            let start = tokens.len();
            let view = ViewItem::Term(t);
            let wildcard = match view.index_var(kb) {
                Some(Var::Rigid(_)) => false,
                Some(_) => true,
                None => matches!(view.head(kb),
                    ViewHead::Functor { functor, pos_arity: 0, named_arity: 0 } if Some(functor) == any),
            };
            if wildcard {
                tokens.push(KeyToken {
                    key: None,
                    term_end: Some(start + 1),
                });
                continue;
            }
            let leaf = |key: DiscrimKey| KeyToken {
                key: Some(key),
                term_end: Some(start + 1),
            };
            match view.head(kb) {
                ViewHead::Functor {
                    functor,
                    pos_arity,
                    named_arity,
                } => {
                    tokens.push(KeyToken {
                        key: Some(DiscrimKey::Functor(functor)),
                        term_end: None,
                    });
                    tokens.push(KeyToken {
                        key: Some(DiscrimKey::Arity((pos_arity + named_arity) as u16)),
                        term_end: None,
                    });
                    // The functor's own step is where its term starts; its end is set when
                    // the last argument is spelled.
                    stack.push(Work::Close(start));
                    let mut args: Vec<(DiscrimKey, TermId)> = Vec::with_capacity(pos_arity + named_arity);
                    for i in 0..pos_arity {
                        let arg = view.pos_arg(kb, i).and_then(|a| a.as_term_id());
                        args.push((DiscrimKey::Positional, arg.expect("a type key's argument is a term")));
                    }
                    for sym in walk_named_keys(kb, &view, functor) {
                        let arg = view.named_arg(kb, sym).and_then(|a| a.as_term_id());
                        args.push((DiscrimKey::NamedKey(sym), arg.expect("a type key's argument is a term")));
                    }
                    for (edge, arg) in args.into_iter().rev() {
                        stack.push(Work::Term(arg));
                        stack.push(Work::Edge(edge));
                    }
                }
                ViewHead::Var(Var::Rigid(vid)) => tokens.push(leaf(DiscrimKey::RigidVar(vid))),
                ViewHead::Const(lit) => tokens.push(leaf(DiscrimKey::Lit(lit))),
                ViewHead::Ident(sym) => tokens.push(leaf(DiscrimKey::Ident(sym))),
                ViewHead::Bottom => tokens.push(leaf(DiscrimKey::Bottom)),
                ViewHead::Opaque => panic!("a goal's type key is a type, which has a key at every part"),
                ViewHead::Var(_) => unreachable!("a key's flexible variable is its wildcard, read above"),
            }
        }
        tokens
    }
}

// ── Term-driven query traversal ─────────────────────────────────
//
// Arg processing uses continuation-passing: `on_done` is called when all args
// at one level are matched. For nested Fn in arg position, a closure captures
// the remaining outer args and original `on_done`, chaining naturally for
// arbitrary nesting depth — no temporary Vec allocation needed.

impl<L: Clone> SubstTree<L> {
    pub(crate) fn query_raw<V: TermView>(
        &self,
        kb: &KnowledgeBase,
        query: &V,
    ) -> Vec<(L, SmallSubst)> {
        self.query_raw_mode(kb, query, false)
    }

    /// Like [`query_raw`], but `match_mode` selects one-directional MATCHING:
    /// a flex-`Global` var in the *query* (target) is treated as an inert
    /// subterm — it matches only a stored PATTERN var (a var-edge), never a
    /// concrete stored structure, and is NOT itself bound. Resolution
    /// (`match_mode = false`) keeps the wildcard semantics (a query var binds to
    /// any stored structure). Only `query_resolved` (the matcher behind
    /// `match_view`) passes `true`; every resolution path passes `false`. The
    /// distinction is inert for a concrete/rigid target (no flex-`Global` head),
    /// so it changes nothing for existing `match_view` callers.
    pub(crate) fn query_raw_mode<V: TermView>(
        &self,
        kb: &KnowledgeBase,
        query: &V,
        match_mode: bool,
    ) -> Vec<(L, SmallSubst)> {
        let mut results = Vec::new();
        Self::query_node(
            &self.root,
            kb,
            query,
            VarPath::root(),
            SmallSubst::new(),
            match_mode,
            &mut results,
        );
        results
    }

    /// [`query_resolved_mode`] with `match_mode = false` — the resolution
    /// (wildcard) leaf-resolve with `unify_rebind = false` (WI-633). Used by
    /// `match_view` (whose target may be a live goal whose flex-`Global` query
    /// vars SHOULD bind — assumed-fact discharge, reflect matching). The
    /// simp-rewriter's one-directional matcher uses `query_resolved_mode(.., true)`
    /// via `match_view_oneway`; SLD head-selection uses [`query_resolved_value`].
    pub(crate) fn query_resolved<V: TermView, F>(
        &self,
        kb: &KnowledgeBase,
        query: &V,
        resolve_term: F,
    ) -> Vec<(L, Substitution)>
    where
        F: Fn(&L) -> TermId,
    {
        self.query_resolved_mode(kb, query, false, resolve_term)
    }

    /// [`query_resolved`] with an explicit `match_mode`. `match_view_oneway` passes
    /// `true` (one-directional matching: a flex-`Global` target var is inert —
    /// matches only a stored pattern var, never a concrete fact, and is not
    /// bound). Everything else keeps the wildcard query-var semantics via
    /// [`query_resolved`] (`false`).
    pub(crate) fn query_resolved_mode<V: TermView, F>(
        &self,
        kb: &KnowledgeBase,
        query: &V,
        match_mode: bool,
        resolve_term: F,
    ) -> Vec<(L, Substitution)>
    where
        F: Fn(&L) -> TermId,
    {
        self.query_raw_mode(kb, query, match_mode)
            .into_iter()
            .map(|(leaf, subst)| {
                let fact_term = resolve_term(&leaf);
                let s = subst.resolve_leaf(kb, fact_term, false);
                (leaf, s)
            })
            .collect()
    }

    /// Carrier-faithful peer of [`query_resolved`] (WI-348 Phase B). The fact
    /// head is resolved as a `Value`: a `Value::Term` head takes the fast term
    /// path ([`PersistSubst::resolve_leaf`]); any other carrier (a value fact
    /// with a `Value::Node` subterm) resolves deferred paths against the head's
    /// own `TermView` ([`PersistSubst::resolve_leaf_view`]), so named-arg
    /// positions read the same carrier the tree indexed (the term-store path
    /// would read a sorted-by-name skeleton — the named-order finding).
    ///
    /// This is the RESOLUTION path (SLD head selection via `query_view`, and the
    /// Γ overlay's `query_resolved_value` + `views_structurally_equal` filter),
    /// which pass `unify_rebind = true` (WI-633) so a nonlinear pattern var
    /// UNIFIES its matched subterms — the binding becomes part of the answer.
    /// `unify_rebind = false` gives the one-directional-into-the-answer semantics
    /// `match_view` uses (WI-683's carrier-neutral `match_view_value_pattern`, a
    /// `Value`-pattern peer, passes `false` here to resolve a `Value::Node`
    /// forall-antecedent pattern head without lowering it to a term).
    pub(crate) fn query_resolved_value<V: TermView, F>(
        &self,
        kb: &KnowledgeBase,
        query: &V,
        unify_rebind: bool,
        resolve_head: F,
    ) -> Vec<(L, Substitution)>
    where
        F: Fn(&L) -> Value,
    {
        Self::resolve_leaves(kb, self.query_raw(kb, query), unify_rebind, resolve_head)
    }

    /// [`Self::query_heads`], each match resolved against the application of the head it reached
    /// (`resolve_head`).
    pub(crate) fn query_heads_resolved<V: TermView, F>(
        &self,
        kb: &KnowledgeBase,
        goal: &V,
        types: Option<&GoalTypeKey>,
        resolve_head: F,
    ) -> Vec<(L, Substitution)>
    where
        F: Fn(&L) -> Value,
    {
        Self::resolve_leaves(kb, self.query_heads(kb, goal, types), true, resolve_head)
    }

    fn resolve_leaves<F>(
        kb: &KnowledgeBase,
        found: Vec<(L, SmallSubst)>,
        unify_rebind: bool,
        resolve_head: F,
    ) -> Vec<(L, Substitution)>
    where
        F: Fn(&L) -> Value,
    {
        found
            .into_iter()
            .map(|(leaf, subst)| {
                let head = resolve_head(&leaf);
                let s = match &head {
                    Value::Term { id: t, .. } => subst.resolve_leaf(kb, *t, unify_rebind),
                    _ => subst.resolve_leaf_view(kb, &head, unify_rebind),
                };
                (leaf, s)
            })
            .collect()
    }

    /// Proposal 060 §6 — THE STORED HEADS THE GOAL `goal` REACHES, in a tree of
    /// `TypedHead(relation, HeadTypes(…), HeadArgs(…))` terms ([`super::typed_head`]): those of its
    /// relation whose types match `types`, every one where it is `None`, and whose arguments match
    /// the goal's.
    ///
    /// The goal is read as the same term, part by part, and is not built: `goal` is the relation and
    /// the arguments, `types` the second part. The match of the types binds nothing: it selects, and
    /// the arguments are matched after it. Each path a match records starts at the application, not
    /// at the head's term, as the goal and the clause's body name the arguments.
    pub(crate) fn query_heads<V: TermView>(
        &self,
        kb: &KnowledgeBase,
        goal: &V,
        types: Option<&GoalTypeKey>,
    ) -> Vec<(L, SmallSubst)> {
        let syms = kb.head_symbols;
        let mut results = Vec::new();
        let Some(relation) = follow(
            &self.root,
            &[DiscrimKey::Functor(syms.typed_head), DiscrimKey::Arity(3), DiscrimKey::Positional],
        ) else {
            return results;
        };
        let subst = SmallSubst::new();
        // A goal that is a variable reaches every head; one that is no application, the heads that
        // are the same one.
        let whole = match goal.head(kb) {
            ViewHead::Functor {
                functor,
                pos_arity,
                named_arity,
            } => {
                let mut ends: Vec<&DiscrimNode<L>> = Vec::new();
                if let Some(at) = follow(
                    relation,
                    &[DiscrimKey::Functor(functor), DiscrimKey::Arity(0), DiscrimKey::Positional],
                ) {
                    match types {
                        Some(types) => {
                            for tokens in &types.keys {
                                Self::key_ends(at, tokens, &mut ends);
                            }
                            // A head that two of the goal's keys reach is one head.
                            if types.keys.len() > 1 {
                                let mut seen = std::collections::HashSet::new();
                                ends.retain(|end| seen.insert(std::ptr::from_ref(*end)));
                            }
                        }
                        None => Self::skip_one_term(at, &mut ends),
                    }
                }
                let named_keys = walk_named_keys(kb, goal, functor);
                let arity = DiscrimKey::Arity((pos_arity + named_arity) as u16);
                for end in ends {
                    let Some(args) = follow(
                        end,
                        &[DiscrimKey::Positional, DiscrimKey::Functor(syms.head_args), arity.clone()],
                    ) else {
                        continue;
                    };
                    Self::query_args(
                        args,
                        kb,
                        goal,
                        0,
                        pos_arity,
                        &named_keys,
                        0,
                        &VarPath::root(),
                        subst.clone(),
                        false,
                        &mut results,
                        &|node: &DiscrimNode<L>, subst: SmallSubst, results: &mut Vec<(L, SmallSubst)>| {
                            results.extend(node.leaves.iter().map(|leaf| (leaf.clone(), subst.clone())));
                        },
                    );
                }
                None
            }
            ViewHead::Var(Var::Global(vid)) => {
                let bound = subst.with_binding(vid, BindValue::Path(VarPath::root()));
                Self::collect_all_leaves(relation, bound, &mut results);
                return results;
            }
            ViewHead::Var(Var::Rigid(vid)) => Some(DiscrimKey::RigidVar(vid)),
            ViewHead::Var(Var::DeBruijn(_)) | ViewHead::Opaque => None,
            ViewHead::Const(lit) => Some(DiscrimKey::Lit(lit)),
            ViewHead::Ident(sym) => Some(DiscrimKey::Ident(sym)),
            ViewHead::Bottom => Some(DiscrimKey::Bottom),
        };
        if let Some(same) = whole.and_then(|key| relation.concrete.get(&key)) {
            Self::collect_all_leaves(same, subst.clone(), &mut results);
        }
        for (head_var, child) in &relation.var_edges {
            let bound = subst.clone().with_binding(head_var.as_vid(), goal.as_bind_value());
            Self::collect_all_leaves(child, bound, &mut results);
        }
        results
    }

    #[allow(clippy::too_many_arguments)]
    fn query_node<V: TermView>(
        node: &DiscrimNode<L>,
        kb: &KnowledgeBase,
        query: &V,
        path: VarPath,
        subst: SmallSubst,
        match_mode: bool,
        results: &mut Vec<(L, SmallSubst)>,
    ) {
        match query.head(kb) {
            // Flex `Global`: in RESOLUTION a WILDCARD query var — binds this
            // position and matches every stored structure here. In MATCH mode
            // (`match_view`) a target var is INERT — it matches only a stored
            // PATTERN var (a var-edge, one-way `pattern-var ↦ target-var`), never
            // concrete stored structure, and is not itself bound (exactly the
            // `DeBruijn`/`Opaque` branch below).
            ViewHead::Var(Var::Global(vid)) if !match_mode => {
                let s = subst.with_binding(vid, BindValue::Path(path));
                Self::collect_all_leaves(node, s, results);
            }
            // `Rigid` skolem: a CONSTANT — matches only the same-id `RigidVar`
            // edge (plus universal var-edges, which a stored pattern var binds
            // to it), never a concrete fact or a different skolem.
            ViewHead::Var(Var::Rigid(vid)) => {
                Self::query_leaf_key(node, &DiscrimKey::RigidVar(vid), query, subst, results);
            }
            // MATCH mode's flex `Global` (the `!match_mode` arm above did not
            // fire) joins `DeBruijn`/`Opaque`: an INERT target var — bind a
            // stored pattern var to it, match no concrete fact, never self-bind.
            // `DeBruijn` never reaches a resolution goal head (binders open to
            // `Global`), and `Opaque` (closures, streams, lazies) has no concrete
            // key — all three route to universal var-edges only.
            ViewHead::Var(Var::Global(_) | Var::DeBruijn(_)) | ViewHead::Opaque => {
                for (tree_var, child) in &node.var_edges {
                    let branch = subst
                        .clone()
                        .with_binding(tree_var.as_vid(), query.as_bind_value());
                    Self::collect_all_leaves(child, branch, results);
                }
            }
            ViewHead::Functor {
                functor,
                pos_arity,
                named_arity,
            } => {
                let arity = pos_arity + named_arity;
                if let Some(n1) = node.concrete.get(&DiscrimKey::Functor(functor)) {
                    if let Some(n2) = n1.concrete.get(&DiscrimKey::Arity(arity as u16)) {
                        let named_keys = walk_named_keys(kb, query, functor);
                        let collect_leaves = |node: &DiscrimNode<L>, subst: SmallSubst, results: &mut Vec<(L, SmallSubst)>| {
                            for leaf in &node.leaves {
                                results.push((leaf.clone(), subst.clone()));
                            }
                        };
                        // `path` is the prefix to this head's args — root at
                        // the top level; the args' own paths extend it.
                        Self::query_args(
                            n2,
                            kb,
                            query,
                            0,
                            pos_arity,
                            &named_keys,
                            0,
                            &path,
                            subst.clone(),
                            match_mode,
                            results,
                            &collect_leaves,
                        );
                    }
                }
                for (tree_var, child) in &node.var_edges {
                    let branch = subst
                        .clone()
                        .with_binding(tree_var.as_vid(), query.as_bind_value());
                    Self::collect_all_leaves(child, branch, results);
                }
            }
            ViewHead::Const(lit) => {
                Self::query_leaf_key(node, &DiscrimKey::Lit(lit), query, subst, results);
            }
            ViewHead::Ident(sym) => {
                Self::query_leaf_key(node, &DiscrimKey::Ident(sym), query, subst, results);
            }
            ViewHead::Bottom => {
                Self::query_leaf_key(node, &DiscrimKey::Bottom, query, subst, results);
            }
        }
    }

    fn query_leaf_key<V: TermView>(
        node: &DiscrimNode<L>,
        key: &DiscrimKey,
        query: &V,
        subst: SmallSubst,
        results: &mut Vec<(L, SmallSubst)>,
    ) {
        if let Some(child) = node.concrete.get(key) {
            for leaf in &child.leaves {
                results.push((leaf.clone(), subst.clone()));
            }
        }
        for (tree_var, child) in &node.var_edges {
            let branch = subst
                .clone()
                .with_binding(tree_var.as_vid(), query.as_bind_value());
            Self::collect_all_leaves(child, branch, results);
        }
    }

    /// Process args in canonical order: positionals 0..pos_total first,
    /// then named in `named_keys` starting at `named_idx`. `on_done` fires
    /// when both cursors reach their ends. `prefix` is the [`VarPath`] to this
    /// container; each arg's own path extends it by one step, recorded so a
    /// query var — at any depth — binds to the matched fact's subterm (WI-373
    /// gap 3: nested binding extraction).
    #[allow(clippy::too_many_arguments)]
    fn query_args<V: TermView>(
        node: &DiscrimNode<L>,
        kb: &KnowledgeBase,
        query: &V,
        pos_idx: usize,
        pos_total: usize,
        named_keys: &[Symbol],
        named_idx: usize,
        prefix: &VarPath,
        subst: SmallSubst,
        match_mode: bool,
        results: &mut Vec<(L, SmallSubst)>,
        on_done: &dyn Fn(&DiscrimNode<L>, SmallSubst, &mut Vec<(L, SmallSubst)>),
    ) {
        if pos_idx >= pos_total && named_idx >= named_keys.len() {
            on_done(node, subst, results);
            return;
        }

        if pos_idx < pos_total {
            let arg_path = prefix.appended(ArgPos::Positional(pos_idx));
            if let Some(mc) = node.concrete.get(&DiscrimKey::Positional) {
                if let Some(arg) = query.pos_arg(kb, pos_idx) {
                    Self::query_arg_value(
                        mc,
                        kb,
                        arg,
                        arg_path,
                        prefix,
                        query,
                        pos_idx + 1,
                        pos_total,
                        named_keys,
                        named_idx,
                        subst,
                        match_mode,
                        results,
                        on_done,
                    );
                }
            }
        } else {
            let sym = named_keys[named_idx];
            let arg_path = prefix.appended(ArgPos::Named(sym));
            if let Some(mc) = node.concrete.get(&DiscrimKey::NamedKey(sym)) {
                if let Some(arg) = query.named_arg(kb, sym) {
                    Self::query_arg_value(
                        mc,
                        kb,
                        arg,
                        arg_path,
                        prefix,
                        query,
                        pos_idx,
                        pos_total,
                        named_keys,
                        named_idx + 1,
                        subst,
                        match_mode,
                        results,
                        on_done,
                    );
                }
            }
        }
    }

    /// Process one arg value, then continue with the remaining args of the
    /// outer query via `query_args`. `arg_path` is the [`VarPath`] addressing
    /// THIS arg (the container `prefix` extended by this arg's step); `prefix`
    /// is the container's own path, used to continue its remaining args. A
    /// query var here binds to `arg_path`; descending into a nested compound
    /// uses `arg_path` as the nested container's prefix, so vars at any depth
    /// record a full path (WI-373 gap 3).
    #[allow(clippy::too_many_arguments)]
    fn query_arg_value<V: TermView>(
        node: &DiscrimNode<L>,
        kb: &KnowledgeBase,
        arg: ViewItem<'_>,
        arg_path: VarPath,
        prefix: &VarPath,
        outer: &V,
        pos_idx: usize,
        pos_total: usize,
        named_keys: &[Symbol],
        named_idx: usize,
        subst: SmallSubst,
        match_mode: bool,
        results: &mut Vec<(L, SmallSubst)>,
        on_done: &dyn Fn(&DiscrimNode<L>, SmallSubst, &mut Vec<(L, SmallSubst)>),
    ) {
        match arg.head(kb) {
            // Flex `Global`: in RESOLUTION a WILDCARD arg var — binds this
            // position to any stored subterm and continues. In MATCH mode it is
            // INERT (folded into the `DeBruijn`/`Opaque` branch below).
            ViewHead::Var(Var::Global(vid)) if !match_mode => {
                let s = subst.with_binding(vid, BindValue::Path(arg_path));
                Self::skip_subtree_then_continue(
                    node, kb, outer, pos_idx, pos_total, named_keys, named_idx, prefix, s,
                    match_mode, results, on_done,
                );
            }
            // `Rigid` skolem: a CONSTANT arg — follows only the same-id
            // `RigidVar` edge (plus universal var-edges a pattern var binds to
            // it), never a concrete arg or a different skolem.
            ViewHead::Var(Var::Rigid(vid)) => {
                Self::follow_key_then_continue(
                    node,
                    &DiscrimKey::RigidVar(vid),
                    arg,
                    kb,
                    outer,
                    pos_idx,
                    pos_total,
                    named_keys,
                    named_idx,
                    prefix,
                    subst,
                    match_mode,
                    results,
                    on_done,
                );
            }
            // MATCH mode's flex `Global` joins `DeBruijn`/`Opaque`: an INERT arg
            // var — binds a stored pattern var to it, matches no concrete arg,
            // never self-binds. `DeBruijn` never reaches a resolution goal arg;
            // `Opaque` has no concrete key.
            ViewHead::Var(Var::Global(_) | Var::DeBruijn(_)) | ViewHead::Opaque => {
                for (tree_var, child) in &node.var_edges {
                    let branch = subst
                        .clone()
                        .with_binding(tree_var.as_vid(), arg.as_bind_value());
                    Self::query_args(
                        child, kb, outer, pos_idx, pos_total, named_keys, named_idx, prefix,
                        branch, match_mode, results, on_done,
                    );
                }
            }
            ViewHead::Functor {
                functor,
                pos_arity,
                named_arity,
            } => {
                let arity = pos_arity + named_arity;
                if let Some(n1) = node.concrete.get(&DiscrimKey::Functor(functor)) {
                    if let Some(n2) = n1.concrete.get(&DiscrimKey::Arity(arity as u16)) {
                        let inner_named_keys = walk_named_keys(kb, &arg, functor);
                        let nested_cont = |node: &DiscrimNode<L>, subst: SmallSubst, results: &mut Vec<(L, SmallSubst)>| {
                            Self::query_args(
                                node, kb, outer, pos_idx, pos_total, named_keys, named_idx,
                                prefix, subst, match_mode, results, on_done,
                            );
                        };
                        // Descend with `arg_path` as the nested container's
                        // prefix — nested vars extend it, not restart at root.
                        Self::query_args(
                            n2,
                            kb,
                            &arg,
                            0,
                            pos_arity,
                            &inner_named_keys,
                            0,
                            &arg_path,
                            subst.clone(),
                            match_mode,
                            results,
                            &nested_cont,
                        );
                    }
                }
                for (tree_var, child) in &node.var_edges {
                    let branch = subst
                        .clone()
                        .with_binding(tree_var.as_vid(), arg.as_bind_value());
                    Self::query_args(
                        child, kb, outer, pos_idx, pos_total, named_keys, named_idx, prefix,
                        branch, match_mode, results, on_done,
                    );
                }
            }
            ViewHead::Const(lit) => {
                Self::follow_key_then_continue(
                    node,
                    &DiscrimKey::Lit(lit),
                    arg,
                    kb,
                    outer,
                    pos_idx,
                    pos_total,
                    named_keys,
                    named_idx,
                    prefix,
                    subst,
                    match_mode,
                    results,
                    on_done,
                );
            }
            ViewHead::Ident(sym) => {
                Self::follow_key_then_continue(
                    node,
                    &DiscrimKey::Ident(sym),
                    arg,
                    kb,
                    outer,
                    pos_idx,
                    pos_total,
                    named_keys,
                    named_idx,
                    prefix,
                    subst,
                    match_mode,
                    results,
                    on_done,
                );
            }
            ViewHead::Bottom => {
                Self::follow_key_then_continue(
                    node,
                    &DiscrimKey::Bottom,
                    arg,
                    kb,
                    outer,
                    pos_idx,
                    pos_total,
                    named_keys,
                    named_idx,
                    prefix,
                    subst,
                    match_mode,
                    results,
                    on_done,
                );
            }
        }
    }

    /// Follow a concrete key, then continue with remaining outer args.
    #[allow(clippy::too_many_arguments)]
    fn follow_key_then_continue<V: TermView>(
        node: &DiscrimNode<L>,
        key: &DiscrimKey,
        arg: ViewItem<'_>,
        kb: &KnowledgeBase,
        outer: &V,
        pos_idx: usize,
        pos_total: usize,
        named_keys: &[Symbol],
        named_idx: usize,
        prefix: &VarPath,
        subst: SmallSubst,
        match_mode: bool,
        results: &mut Vec<(L, SmallSubst)>,
        on_done: &dyn Fn(&DiscrimNode<L>, SmallSubst, &mut Vec<(L, SmallSubst)>),
    ) {
        if let Some(child) = node.concrete.get(key) {
            Self::query_args(
                child,
                kb,
                outer,
                pos_idx,
                pos_total,
                named_keys,
                named_idx,
                prefix,
                subst.clone(),
                match_mode,
                results,
                on_done,
            );
        }
        for (tree_var, child) in &node.var_edges {
            let branch = subst
                .clone()
                .with_binding(tree_var.as_vid(), arg.as_bind_value());
            Self::query_args(
                child, kb, outer, pos_idx, pos_total, named_keys, named_idx, prefix, branch,
                match_mode, results, on_done,
            );
        }
    }

    /// Skip an entire subtree (query Var at arg position), then continue.
    ///
    /// ITERATIVE, as the node's `Drop` is, and for the same reason: the walk visits every node
    /// under `node`, and a stored term's path holds one node per symbol, so recursing once per
    /// node took native stack in proportion to the LARGEST term stored under the position —
    /// whatever the query. MEASURED (WI-20261124-C6VN0) on
    /// `wi_jee0e_neq_body_test::a_bool_operation_over_an_unbound_argument_is_no_premise_search`,
    /// whose proof from Γ asks a goal with a variable argument: 454 frames of this function, and
    /// at opt-level 2 the test needed (1.9, 2.0] MiB of stack — the default test thread is 2 MiB
    /// — so adding one constructor to the stdlib's `LogicalQuery` overflowed it ((2.1, 2.4] MiB)
    /// and aborted the whole `wi_tests` binary. Iterative, that test passes at 200 KiB at
    /// opt-level 2 and in (500, 750] KiB at opt-level 0, and it is the control: with the
    /// recursion back and the stdlib as it is, it overflows a default thread. No fixture of its
    /// own guards the skip, because a stored path long enough to reach the stack is also a deep
    /// term or type for another walk: a 5 000-component tuple's type overflows
    /// `type_view_is_ground_g`, and a 5 000-field entity's reflect facts `collect_vars_rec`, each
    /// before the skip is asked (measured the same day). The order is the recursion's: a node,
    /// then each concrete child's subtree in the map's order, then each variable edge's.
    #[allow(clippy::too_many_arguments)]
    fn skip_subtree_then_continue<V: TermView>(
        node: &DiscrimNode<L>,
        kb: &KnowledgeBase,
        outer: &V,
        pos_idx: usize,
        pos_total: usize,
        named_keys: &[Symbol],
        named_idx: usize,
        prefix: &VarPath,
        subst: SmallSubst,
        match_mode: bool,
        results: &mut Vec<(L, SmallSubst)>,
        on_done: &dyn Fn(&DiscrimNode<L>, SmallSubst, &mut Vec<(L, SmallSubst)>),
    ) {
        let mut stack: Vec<&DiscrimNode<L>> = vec![node];
        while let Some(n) = stack.pop() {
            Self::query_args(
                n,
                kb,
                outer,
                pos_idx,
                pos_total,
                named_keys,
                named_idx,
                prefix,
                subst.clone(),
                match_mode,
                results,
                on_done,
            );
            // Children pushed in reverse, so the first is the next popped: preorder.
            let first_child = stack.len();
            stack.extend(n.concrete.values().map(|c| &**c));
            stack.extend(n.var_edges.iter().map(|(_, c)| &**c));
            stack[first_child..].reverse();
        }
    }

    /// 077 S3.4 — the nodes where a stored type key that `key` matches ends, under the type
    /// step's node `step`. A goal's wildcard takes one whole stored term, and so does a stored
    /// variable, an open slot (§8.17): either side's wildcard matches the other's anything. The
    /// match binds nothing: a key selects, and the head's arguments are matched after it.
    ///
    /// A key read so is a filter that does not see a stored key's variable twice: `(?a, ?a)`
    /// is matched as `(?a, ?b)` is. A fact's key repeats a variable only where its type ties two
    /// of its sort's parameters, and its arguments' match is what decides it then.
    ///
    /// ITERATIVE, as every walk of a whole stored term here is (see
    /// [`Self::skip_subtree_then_continue`]).
    fn key_ends<'n>(step: &'n DiscrimNode<L>, key: &[KeyToken], ends: &mut Vec<&'n DiscrimNode<L>>) {
        let mut stack: Vec<(&'n DiscrimNode<L>, usize)> = vec![(step, 0)];
        while let Some((node, i)) = stack.pop() {
            let Some(token) = key.get(i) else {
                ends.push(node);
                continue;
            };
            match (&token.key, token.term_end) {
                // The goal's wildcard: one whole stored term, whatever it is.
                (None, Some(end)) => {
                    let mut passed: Vec<&'n DiscrimNode<L>> = Vec::new();
                    Self::skip_one_term(node, &mut passed);
                    stack.extend(passed.into_iter().map(|n| (n, end)));
                }
                // A term of the goal's: a stored variable takes it whole, or its own key leads.
                (Some(k), Some(end)) => {
                    stack.extend(node.var_edges.iter().map(|(_, c)| (&**c, end)));
                    if let Some(c) = node.concrete.get(k) {
                        stack.push((c, i + 1));
                    }
                }
                // An arity or an argument's edge, inside a term of the goal's.
                (Some(k), None) => {
                    if let Some(c) = node.concrete.get(k) {
                        stack.push((c, i + 1));
                    }
                }
                (None, None) => unreachable!("a goal key's wildcard is a whole term"),
            }
        }
    }

    /// 077 S3.4 — the nodes where ONE whole stored term starting at `node` ends: a variable's
    /// edge, a constant's, or a functor's with its arity and that many arguments, each behind
    /// its own edge. Exact, as the tree's spelling of a term delimits itself: an argument's
    /// edge inside the term is passed while some of the term is still to come, and the walk
    /// stops where none is. ITERATIVE ([`Self::skip_subtree_then_continue`]).
    fn skip_one_term<'n>(node: &'n DiscrimNode<L>, ends: &mut Vec<&'n DiscrimNode<L>>) {
        // `(node, terms still to pass)`.
        let mut stack: Vec<(&'n DiscrimNode<L>, usize)> = vec![(node, 1)];
        while let Some((n, need)) = stack.pop() {
            if need == 0 {
                ends.push(n);
                continue;
            }
            stack.extend(n.var_edges.iter().map(|(_, c)| (&**c, need - 1)));
            for (k, c) in &n.concrete {
                match k {
                    DiscrimKey::Positional | DiscrimKey::NamedKey(_) => stack.push((c, need)),
                    DiscrimKey::Functor(_) => {
                        for (ak, a) in &c.concrete {
                            let DiscrimKey::Arity(m) = ak else {
                                unreachable!("a functor's edge is followed by its arity's")
                            };
                            stack.push((a, need - 1 + *m as usize));
                        }
                    }
                    DiscrimKey::Lit(_) | DiscrimKey::Ident(_) | DiscrimKey::RigidVar(_) | DiscrimKey::Bottom => {
                        stack.push((c, need - 1))
                    }
                    DiscrimKey::Arity(_) => unreachable!("an arity's edge follows a functor's"),
                }
            }
        }
    }

    /// Collect all leaves in the entire subtree.
    fn collect_all_leaves(
        node: &DiscrimNode<L>,
        subst: SmallSubst,
        results: &mut Vec<(L, SmallSubst)>,
    ) {
        for leaf in &node.leaves {
            results.push((leaf.clone(), subst.clone()));
        }
        for (_, child) in &node.concrete {
            Self::collect_all_leaves(child, subst.clone(), results);
        }
        for (_, child) in &node.var_edges {
            Self::collect_all_leaves(child, subst.clone(), results);
        }
    }
}

// ── Tests ───────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use smallvec::SmallVec;

    /// Holds a real `KnowledgeBase` so tests can call the generic
    /// `query_resolved`/`query_raw` APIs that need `&KB`. `env.terms`,
    /// `env.intern`, `env.alloc` delegate to the inner KB.
    struct TestEnv {
        kb: KnowledgeBase,
        next_var: u32,
    }

    impl TestEnv {
        fn new() -> Self {
            TestEnv {
                kb: KnowledgeBase::new(),
                next_var: 0,
            }
        }
        fn intern(&mut self, s: &str) -> Symbol {
            self.kb.intern(s)
        }
        fn alloc(&mut self, term: Term) -> TermId {
            self.kb.alloc(term)
        }
        fn fresh_var(&mut self, name: &str) -> VarId {
            let sym = self.kb.intern(name);
            let id = self.next_var;
            self.next_var += 1;
            VarId::new(id, sym)
        }
    }

    /// Shorthand for `&TermIdView(tid)` that the query APIs want.
    fn view(tid: TermId) -> super::super::term_view::TermIdView {
        super::super::term_view::TermIdView(tid)
    }

    fn make_resolver(mapping: Vec<(u32, TermId)>) -> impl Fn(&u32) -> TermId {
        move |leaf: &u32| mapping.iter().find(|(k, _)| k == leaf).unwrap().1
    }

    // ── Insert ground + query tests ─────────────────────────────

    #[test]
    fn insert_ground_and_exact_query() {
        let mut env = TestEnv::new();
        let mut tree: SubstTree<u32> = SubstTree::new();
        let f = env.intern("account");
        let val = env.alloc(Term::Const(Literal::String("A001".into())));
        let term = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(val, 1),
            named_args: SmallVec::new(),
        });
        tree.insert_ground(&env.kb, &view(term), 1);
        let results = tree.query_resolved(&env.kb, &view(term), |_| term);
        assert_eq!(results.len(), 1);
        assert_eq!(results[0].0, 1);
    }

    #[test]
    fn query_different_arg_finds_nothing() {
        let mut env = TestEnv::new();
        let mut tree: SubstTree<u32> = SubstTree::new();
        let f = env.intern("f");
        let v1 = env.alloc(Term::Const(Literal::Int(1)));
        let v2 = env.alloc(Term::Const(Literal::Int(2)));
        let t1 = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(v1, 1),
            named_args: SmallVec::new(),
        });
        let t2 = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(v2, 1),
            named_args: SmallVec::new(),
        });
        tree.insert_ground(&env.kb, &view(t1), 1);
        assert!(tree.query_raw(&env.kb, &view(t2)).is_empty());
    }

    /// WI-436 / WI-511, WIDENED BY WI-20260902-CZJ2N: a fact whose arg is a nullary
    /// APPLICATION `Fn{f}` must be found by a query spelling the same name BARE
    /// `Ref(f)`, and vice versa — the two are one term. Both sides key the arg under
    /// `Functor(f) → Arity(0)`, because `TermStore::alloc` stores one shape and
    /// `functor_view_head` reports one head.
    ///
    /// THE `plain` ROW IS THE ONE CZJ2N MOVES, and it is why this row runs both
    /// symbols. WI-436/511 gated the merge on `is_constructor_symbol`, so `red`
    /// matched and a NON-constructor did not — the split this ticket closes. Backed
    /// out (restore the `is_constructor_symbol` gate in `TermStore::alloc`, or the
    /// `ViewHead::Ref` arm in `functor_view_head`), the `plain` arm reports 0 matches
    /// in both directions while `red` still reports 1: the constructor arm passes
    /// either way BY DESIGN and is the control that says the axis is the GATE and not
    /// the tree.
    #[test]
    fn a_nullary_application_matches_its_bare_spelling_for_any_symbol() {
        for (label, register_as_ctor) in [("red", true), ("plain", false)] {
            let mut env = TestEnv::new();
            let f_sym = env.intern(label);
            if register_as_ctor {
                let color = env.intern("Color");
                let entity = env.alloc(Term::Fn {
                    functor: f_sym,
                    pos_args: SmallVec::new(),
                    named_args: SmallVec::new(),
                });
                let color_t = env.alloc(Term::Ref(color));
                env.kb.register_entity_of(entity, color_t);
            }
            assert_eq!(
                env.kb.is_constructor_symbol(f_sym),
                register_as_ctor,
                "{label}: the fixture must actually vary the old gate's input"
            );

            let holds = env.intern("holds");
            let nullary_fn = env.alloc(Term::Fn {
                functor: f_sym,
                pos_args: SmallVec::new(),
                named_args: SmallVec::new(),
            });
            let bare_ref = env.alloc(Term::Ref(f_sym));
            assert_eq!(
                nullary_fn, bare_ref,
                "{label}: `Fn{{f}}` and `Ref(f)` must be ONE TermId — the storage canon"
            );

            let fact = env.alloc(Term::Fn {
                functor: holds,
                pos_args: SmallVec::from_elem(nullary_fn, 1),
                named_args: SmallVec::new(),
            });
            let query = env.alloc(Term::Fn {
                functor: holds,
                pos_args: SmallVec::from_elem(bare_ref, 1),
                named_args: SmallVec::new(),
            });

            let mut tree: SubstTree<u32> = SubstTree::new();
            tree.insert_ground(&env.kb, &view(fact), 1);
            let res = make_resolver(vec![(1, fact)]);
            assert_eq!(
                tree.query_resolved(&env.kb, &view(query), &res).len(),
                1,
                "{label}: bare `Ref` query must match a stored nullary `Fn` fact"
            );

            let mut tree2: SubstTree<u32> = SubstTree::new();
            tree2.insert_ground(&env.kb, &view(query), 2);
            let res2 = make_resolver(vec![(2, query)]);
            assert_eq!(
                tree2.query_resolved(&env.kb, &view(fact), &res2).len(),
                1,
                "{label}: nullary `Fn` query must match a stored bare `Ref` fact"
            );
        }
    }

    #[test]
    fn multiple_facts_same_functor() {
        let mut env = TestEnv::new();
        let mut tree: SubstTree<u32> = SubstTree::new();
        let f = env.intern("parent");
        let a = env.alloc(Term::Const(Literal::String("alice".into())));
        let b = env.alloc(Term::Const(Literal::String("bob".into())));
        let c = env.alloc(Term::Const(Literal::String("charlie".into())));
        let f1 = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_slice(&[a, b]),
            named_args: SmallVec::new(),
        });
        let f2 = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_slice(&[b, c]),
            named_args: SmallVec::new(),
        });
        tree.insert_ground(&env.kb, &view(f1), 1);
        tree.insert_ground(&env.kb, &view(f2), 2);
        let res = make_resolver(vec![(1, f1), (2, f2)]);
        assert_eq!(tree.query_resolved(&env.kb, &view(f1), &res).len(), 1);
        assert_eq!(tree.query_resolved(&env.kb, &view(f2), &res).len(), 1);
    }

    #[test]
    fn query_with_variable_matches_all_and_binds() {
        let mut env = TestEnv::new();
        let mut tree: SubstTree<u32> = SubstTree::new();
        let f = env.intern("f");
        let v1 = env.alloc(Term::Const(Literal::Int(1)));
        let v2 = env.alloc(Term::Const(Literal::Int(2)));
        let t1 = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(v1, 1),
            named_args: SmallVec::new(),
        });
        let t2 = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(v2, 1),
            named_args: SmallVec::new(),
        });
        tree.insert_ground(&env.kb, &view(t1), 1);
        tree.insert_ground(&env.kb, &view(t2), 2);

        let vid = env.fresh_var("x");
        let var = env.alloc(Term::Var(Var::Global(vid)));
        let pat = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(var, 1),
            named_args: SmallVec::new(),
        });
        let res = make_resolver(vec![(1, t1), (2, t2)]);
        let results = tree.query_resolved(&env.kb, &view(pat), &res);
        assert_eq!(results.len(), 2);
        for (leaf, subst) in &results {
            let bound = subst
                .resolve_as_value(vid)
                .map(|v| v.expect_term())
                .expect("bound");
            match leaf {
                1 => assert_eq!(bound, v1),
                2 => assert_eq!(bound, v2),
                _ => panic!(),
            }
        }
    }

    #[test]
    fn query_named_arg_variable_binds_correctly() {
        let mut env = TestEnv::new();
        let mut tree: SubstTree<u32> = SubstTree::new();
        let f = env.intern("Account");
        let id_s = env.intern("id");
        let name_s = env.intern("name");
        let vid = env.alloc(Term::Const(Literal::String("A001".into())));
        let vname = env.alloc(Term::Const(Literal::String("Savings".into())));
        let fact = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(id_s, vid), (name_s, vname)]),
        });
        tree.insert_ground(&env.kb, &view(fact), 1);

        let xv = env.fresh_var("x");
        let var_x = env.alloc(Term::Var(Var::Global(xv)));
        let pat = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::new(),
            named_args: SmallVec::from_slice(&[(id_s, var_x), (name_s, vname)]),
        });
        let results = tree.query_resolved(&env.kb, &view(pat), |_| fact);
        assert_eq!(results.len(), 1);
        assert_eq!(
            results[0]
                .1
                .resolve_as_value(xv)
                .map(|v| v.expect_term())
                .unwrap(),
            vid
        );
    }

    #[test]
    fn query_all_variable_matches_everything() {
        let mut env = TestEnv::new();
        let mut tree: SubstTree<u32> = SubstTree::new();
        let f = env.intern("f");
        let g = env.intern("g");
        let val = env.alloc(Term::Const(Literal::Int(1)));
        let tf = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(val, 1),
            named_args: SmallVec::new(),
        });
        let tg = env.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        tree.insert_ground(&env.kb, &view(tf), 1);
        tree.insert_ground(&env.kb, &view(tg), 2);

        let vid = env.fresh_var("x");
        let var_q = env.alloc(Term::Var(Var::Global(vid)));
        let res = make_resolver(vec![(1, tf), (2, tg)]);
        let results = tree.query_resolved(&env.kb, &view(var_q), &res);
        assert_eq!(results.len(), 2);
        for (leaf, subst) in &results {
            let bound = subst
                .resolve_as_value(vid)
                .map(|v| v.expect_term())
                .unwrap();
            match leaf {
                1 => assert_eq!(bound, tf),
                2 => assert_eq!(bound, tg),
                _ => panic!(),
            }
        }
    }

    #[test]
    fn nested_var_binds_to_fact_subterm() {
        // WI-373 gap 3: a query var at a NESTED position must bind to the matched
        // fact's subterm. Insert ground fact f(g(42)), query f(g(?y)); ?y → 42.
        // Before the nested binding-extraction, ?y recorded no path and resolved
        // to None (the fact was found but the var was silently unbound).
        let mut env = TestEnv::new();
        let mut tree: SubstTree<u32> = SubstTree::new();
        let f = env.intern("f");
        let g = env.intern("g");
        let v42 = env.alloc(Term::Const(Literal::Int(42)));
        let g42 = env.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(v42, 1),
            named_args: SmallVec::new(),
        });
        let fact = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(g42, 1),
            named_args: SmallVec::new(),
        });
        tree.insert_ground(&env.kb, &view(fact), 1);

        let yv = env.fresh_var("y");
        let var_y = env.alloc(Term::Var(Var::Global(yv)));
        let gy = env.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(var_y, 1),
            named_args: SmallVec::new(),
        });
        let pat = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(gy, 1),
            named_args: SmallVec::new(),
        });
        let results = tree.query_resolved(&env.kb, &view(pat), |_| fact);
        assert_eq!(results.len(), 1, "fact should be found");
        let bound = results[0].1.resolve_as_value(yv).map(|v| v.expect_term());
        assert_eq!(
            bound,
            Some(v42),
            "nested ?y must bind to 42, got {:?}",
            bound
        );
    }

    #[test]
    fn nested_fn_exact_discrimination() {
        let mut env = TestEnv::new();
        let mut tree: SubstTree<u32> = SubstTree::new();
        let f = env.intern("f");
        let g = env.intern("g");
        let v1 = env.alloc(Term::Const(Literal::Int(1)));
        let v2 = env.alloc(Term::Const(Literal::Int(2)));
        let g1 = env.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(v1, 1),
            named_args: SmallVec::new(),
        });
        let g2 = env.alloc(Term::Fn {
            functor: g,
            pos_args: SmallVec::from_elem(v2, 1),
            named_args: SmallVec::new(),
        });
        let fg1 = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(g1, 1),
            named_args: SmallVec::new(),
        });
        let fg2 = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(g2, 1),
            named_args: SmallVec::new(),
        });
        tree.insert_ground(&env.kb, &view(fg1), 1);
        tree.insert_ground(&env.kb, &view(fg2), 2);

        let res = make_resolver(vec![(1, fg1), (2, fg2)]);
        let r1 = tree.query_resolved(&env.kb, &view(fg1), &res);
        assert_eq!(r1.len(), 1);
        assert_eq!(r1[0].0, 1);
        let r2 = tree.query_resolved(&env.kb, &view(fg2), &res);
        assert_eq!(r2.len(), 1);
        assert_eq!(r2[0].0, 2);
    }

    // ── Remove + pruning tests ──────────────────────────────────

    #[test]
    fn remove_ground_and_prune() {
        let mut env = TestEnv::new();
        let mut tree: SubstTree<u32> = SubstTree::new();
        let f = env.intern("f");
        let val = env.alloc(Term::Const(Literal::Int(42)));
        let term = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(val, 1),
            named_args: SmallVec::new(),
        });
        tree.insert_ground(&env.kb, &view(term), 1);
        assert_eq!(tree.query_raw(&env.kb, &view(term)).len(), 1);
        tree.remove(&env.kb, &view(term), &1);
        assert!(tree.query_raw(&env.kb, &view(term)).is_empty());
        assert!(tree.root.is_empty());
    }

    #[test]
    fn remove_one_of_two_leaves() {
        let mut env = TestEnv::new();
        let mut tree: SubstTree<u32> = SubstTree::new();
        let f = env.intern("f");
        let val = env.alloc(Term::Const(Literal::Int(1)));
        let term = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(val, 1),
            named_args: SmallVec::new(),
        });
        tree.insert_ground(&env.kb, &view(term), 1);
        tree.insert_ground(&env.kb, &view(term), 2);
        tree.remove(&env.kb, &view(term), &1);
        let results = tree.query_raw(&env.kb, &view(term));
        assert_eq!(results.len(), 1);
        assert_eq!(results[0].0, 2);
    }

    // ── Variable edge (pattern insertion) tests ─────────────────

    #[test]
    fn insert_pattern_with_var_and_query_ground() {
        let mut env = TestEnv::new();
        let mut tree: SubstTree<u32> = SubstTree::new();
        let f = env.intern("f");
        let vid = env.fresh_var("x");
        let var_term = env.alloc(Term::Var(Var::Global(vid)));
        let pat = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(var_term, 1),
            named_args: SmallVec::new(),
        });
        tree.insert_pattern(&env.kb, &view(pat), 100);
        let val = env.alloc(Term::Const(Literal::Int(42)));
        let ground = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(val, 1),
            named_args: SmallVec::new(),
        });
        let results = tree.query_raw(&env.kb, &view(ground));
        assert_eq!(results.len(), 1);
        assert_eq!(results[0].0, 100);
    }

    #[test]
    fn mixed_concrete_and_var_edges() {
        let mut env = TestEnv::new();
        let mut tree: SubstTree<u32> = SubstTree::new();
        let f = env.intern("f");
        let v42 = env.alloc(Term::Const(Literal::Int(42)));
        let ground = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(v42, 1),
            named_args: SmallVec::new(),
        });
        tree.insert_ground(&env.kb, &view(ground), 1);

        let vid = env.fresh_var("x");
        let var_term = env.alloc(Term::Var(Var::Global(vid)));
        let pat = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(var_term, 1),
            named_args: SmallVec::new(),
        });
        tree.insert_pattern(&env.kb, &view(pat), 2);

        assert_eq!(tree.query_raw(&env.kb, &view(ground)).len(), 2);
        let v99 = env.alloc(Term::Const(Literal::Int(99)));
        let q99 = env.alloc(Term::Fn {
            functor: f,
            pos_args: SmallVec::from_elem(v99, 1),
            named_args: SmallVec::new(),
        });
        let r = tree.query_raw(&env.kb, &view(q99));
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].0, 2);
    }
}
