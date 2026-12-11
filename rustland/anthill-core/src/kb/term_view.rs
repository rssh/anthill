//! Unified view over `TermId`-backed and `Value`-backed terms.
//!
//! Per proposal 026.1 Q2. The resolver needs to unify a rule-head pattern
//! (always `TermId`) against a target that could be either KB-resident
//! (`TermId`) or an external-sourced runtime `Value`. `TermView` is the
//! read-only shape used on the target side of unification.
//!
//! WI-276: `Value::Node` (a reflect `Expr` occurrence) is now *structural*
//! here — its `head`/`pos_arg`/`named_arg` expose the underlying `Expr` so a
//! `@[simp]` rule LHS can match against expression occurrences (the substrate
//! for the typer-phase rewriting engine, proposal 043). Previously it was
//! `Opaque`.
//!
//! This module defines the trait and implementations. Direct structural
//! unification via `match_view` lives in `kb::mod`.

use smallvec::SmallVec;
use std::rc::Rc;

use crate::eval::value::Value;
use crate::intern::Symbol;
use crate::parse::desugar_target as dt;

use super::node_occurrence::{
    canonical_ctor_args, positional_ctor_fields, EffectExprNode, Expr, MatchBranch,
    NodeOccurrence, Pattern, TypeChild, TypeNode,
};
use super::persist_subst::BindValue;
use super::term::{Literal, Term, TermId, Var};
use super::KnowledgeBase;

/// The outermost shape of a term/value, enough to drive unification
/// dispatch. Structural details beneath a head are fetched via
/// [`TermView::pos_arg`] / [`TermView::named_arg`].
#[derive(Clone, Debug)]
pub enum ViewHead {
    /// Logic variable of any kind — flex `Global`, `Rigid` skolem, or bound
    /// `DeBruijn` (mirroring `Term::Var(Var)` / `Value::Var(Var)`). The
    /// discrimination tree reads the *kind* off this `Var` to decide how it
    /// indexes/matches: a flex `Global` (and a bound `DeBruijn` rule var) is a
    /// **wildcard** (a var-edge that matches any subterm); a `Rigid` skolem is a
    /// **constant** identified by its `VarId` (a `DiscrimKey::RigidVar` concrete
    /// edge that matches only the same rigid). So a rigid goal var can't
    /// over-match a concrete fact, and two distinct skolems never conflate.
    Var(Var),
    /// Literal constant.
    Const(Literal),
    /// Function / constructor application: a `Term::Fn`, a `Value::Entity`, and a tuple
    /// value, which reads as its `TupleLiteral(_1: …)` twin.
    Functor {
        functor: Symbol,
        pos_arity: usize,
        named_arity: usize,
    },
    /// Bare identifier (not yet resolved).
    Ident(Symbol),
    /// Bottom term `⊥`.
    Bottom,
    /// Anything else — closures, streams, lazies. Treated as opaque by
    /// unification (compare by pointer identity if needed).
    Opaque,
}

impl ViewHead {
    /// WI-20260902-CZJ2N — the head of a NULLARY application, which is what a bare
    /// name IS: `Ref(f)`, `Value::SymbolRef(f)`, `Expr::Ref(f)` and a stored
    /// `Fn{f, [], []}` all read as this one head.
    ///
    /// The `ViewHead::Ref` variant this replaces was the view-layer half of the
    /// dual representation WI-436 bridged and WI-511 half-merged. It is gone
    /// because a SECOND head for the same thing is what let a reader answer one
    /// spelling and not the other — see [`functor_view_head`].
    pub(crate) fn nullary(functor: Symbol) -> ViewHead {
        ViewHead::Functor {
            functor,
            pos_arity: 0,
            named_arity: 0,
        }
    }

    /// The head's functor symbol (WI-436), or `None` for a var / const / ident / bottom /
    /// opaque head.
    ///
    /// WI-20260902-CZJ2N: it no longer has a `Ref` arm to fold in — a bare name is a
    /// nullary `Functor` head now, so this is a plain read. Kept because 40-odd readers
    /// identify a head by its SYMBOL and do not care about arity, and because keying on
    /// the symbol is stronger than a qualified-name string match (symbol identity can't
    /// collide with a same-named user sort).
    pub(crate) fn functor_sym(&self) -> Option<Symbol> {
        match self {
            ViewHead::Functor { functor, .. } => Some(*functor),
            _ => None,
        }
    }
}

/// A functor application head. WI-20260902-CZJ2N: no longer canonicalizes anything —
/// it is the plain constructor, kept as the single build site so the carriers cannot
/// drift.
///
/// WHAT IT USED TO DO, and why that is gone. WI-436 read a **0-ary application of a
/// registered constructor** as the bare `ViewHead::Ref`, bridging a dual representation
/// at the view layer; WI-511 then merged the two STORAGE forms for the same gated set.
/// Both were kind-dependent (`is_constructor_symbol`), so the merge reached sort-nested
/// constructors and nothing else: a nullary PREDICATE, a nullary OPERATION and a
/// namespace-level ENTITY each kept two shapes that do not unify.
///
/// CZJ2N widened the gate at the store ([`KnowledgeBase::nullary_canon`] — every nullary
/// `Fn` of a name with no TYPE reading is stored as `Ref`) and removed the second HEAD
/// here, so a bare name and a nullary application are one term AND one head. That is what
/// makes `:- holds` reach `rule holds()`, `:- flag` route through WI-580's relational
/// hook, and `rule tau <=> …` fire as a `@[simp]` law — each of which read the `Functor`
/// head and skipped `Ref`.
///
/// KEPT AS A FUNCTION, though it is now a plain constructor: it is the one build site the
/// ten carrier `head()` arms share, and inlining it would put ten copies of the shape
/// where one canonicalization used to be. It no longer needs the `KnowledgeBase`, which
/// is the whole of what the retirement bought — a head is now a fact about the term and
/// not about the KB's registration state, so it cannot answer differently before and
/// after a load-time registration (the order-sensitivity WI-436's own note recorded).
fn functor_view_head(functor: Symbol, pos_arity: usize, named_arity: usize) -> ViewHead {
    ViewHead::Functor {
        functor,
        pos_arity,
        named_arity,
    }
}

/// A child of a [`TermView`] — a `TermId` (borrowed from the KB's
/// hash-consed store), a `Value` (borrowed from the owning [`TermView`]),
/// or a reflect `Expr` occurrence child (`Node`). The `Node` variant *owns*
/// an `Rc<NodeOccurrence>` (a cheap clone) rather than borrowing, so that
/// [`TermView::as_bind_value`] can bind a matched child as `Value::Node`
/// (WI-276). `'a` is the lifetime of the borrowed `Value`.
///
/// `Owned` is for a child the parent COMPUTES rather than stores, so there is
/// nothing to borrow: the native-carrier views (WI-1019) derive an `OpRef`'s
/// `op`/`named` symbols and a `Dictionary`'s `impl` / sub-dictionaries from the
/// value or its arena handle, and each read mints a fresh `Value`. It is not a
/// second spelling of [`ViewItem::Value`] — a borrowed child exists in the
/// parent and an owned one does not — and every reader treats the two
/// identically, so no consumer has to know which it got.
///
/// `Clone` but **not** `Copy`: the `Node` variant carries an `Rc`.
#[derive(Clone, Debug)]
pub enum ViewItem<'a> {
    Term(TermId),
    Value(&'a Value),
    Node(Rc<NodeOccurrence>),
    Owned(Value),
}

impl ViewItem<'_> {
    /// The ground hash-consed `TermId` this child carries, if any. A `Term`
    /// carrier — or a `Value::Term` — yields its `TermId`; a `Node` (denoted /
    /// occurrence carrier) or any other `Value` has no `TermId` → `None`. The
    /// carrier-agnostic peer of reading a child as a term: a reader that only
    /// makes sense for ground children (a `SortAlias` target `Var`, a positional
    /// sort ref) uses this and treats `None` as "not a ground term, skip".
    pub fn as_term_id(&self) -> Option<TermId> {
        match self {
            ViewItem::Term(t) => Some(*t),
            ViewItem::Value(Value::Term { id: t, .. })
            | ViewItem::Owned(Value::Term { id: t, .. }) => Some(*t),
            _ => None,
        }
    }

    /// Materialize this child as an owned, carrier-agnostic [`Value`] — a cheap
    /// clone (`Term`→`Value::Term`, `Node`→`Rc` clone, borrowed `Value`→clone).
    /// Lets a `&mut KnowledgeBase` walker (e.g. the guard engine reading a
    /// `LogicalQuery` through [`TermView`]) own each structural child without
    /// holding a borrow of the parent across a mutating call.
    /// The `Node` arm goes through [`Value::node`], the NORMALIZING constructor,
    /// not a raw `Value::Node(…)`: its contract is that no walker ever meets a
    /// doubly-wrapped carrier, and it unwraps `Expr::Spliced(v)` to `v` and
    /// `Expr::Var(x)` to `Value::Var(x)`.
    ///
    /// A raw clone here was invisible while `to_value` fed only local reads, and
    /// became a silent wrong answer once `project_field` started BINDING the
    /// result into σ: a field whose child is `Expr::Spliced(Value::Var(x))` bound
    /// `?r` to a doubly-wrapped UNBOUND var, and `value_is_unbound_var` does not
    /// look through `Spliced`, so every later gate read it as bound.
    pub fn to_value(&self) -> Value {
        match self {
            ViewItem::Term(t) => Value::term(*t),
            ViewItem::Value(v) => (*v).clone(),
            ViewItem::Node(occ) => Value::node(Rc::clone(occ)),
            ViewItem::Owned(v) => v.clone(),
        }
    }
}

// ── Occurrence views (WI-276) ──────────────────────────────────
//
// `Value::Node` / `ViewItem::Node` expose a reflect `Expr` occurrence to the
// matcher. The Apply / Constructor / DotApply / ListLit / leaf forms are
// structural — those a `@[simp]` rule LHS matches — as are `Lambda` and the
// Pattern-kind occurrences it binds (WI-814: `head()` also backs IDENTITY and
// GoalKey fingerprints, where `Opaque` is a false negative, and WI-550's
// globally-unique binder gensyms make descending under the binder capture-free).
// The remaining control-flow / post-elaboration forms (Match / If / Let /
// *Within / …) stay `Opaque`.

// ── DotApply ↔ `dot_apply` term isomorphism (WI-425) ────────────
//
// A DotApply occurrence reads byte-identically to the term twin the loader
// emits for the same `r.name(args)` — `dot_apply(receiver, name,
// args: List[ApplyArg])`, always arity-3 named, `args = nil` for a bare field
// access (load.rs `LoadBuildFrame::DotApply` / `convert_term`'s dot_apply
// re-encode). Same head, same named keys in the same (builder slice) order,
// same `args` list structure — so the two carriers produce identical discrim
// keys and a fact stored under one carrier matches a query in the other
// (discrim-query-is-the-unifier: a cross-carrier miss is a wrong answer).

/// A field key of a reflect form's term twin, panicking if it was never
/// interned: any KB holding such an occurrence interned every one of that
/// form's keys when the loader built the occurrence's term twin (`ExprSyms`),
/// so a miss is an inconsistent KB — and silently dropping a key would desync
/// `named_keys` from `head`'s `named_arity` and mis-depth a discrim walk.
///
/// ONE owner for the whole file's field-key reads (`form` names the twin in the
/// message): the DotApply, VarRef and WI-814 Lambda/Pattern arms all resolve
/// keys the same way, and each restating the panic invited them to drift.
fn reflect_field_key(kb: &KnowledgeBase, k: &str, form: &str) -> Symbol {
    kb.lookup_symbol(k).unwrap_or_else(|| {
        panic!(
            "{form} view: field key `{k}` not interned — KB holds a \
             {form} occurrence but never built a {form} term twin"
        )
    })
}

/// A reflect/prelude CONSTRUCTOR symbol a view arm synthesizes a child from,
/// panicking for the same reason as [`reflect_field_key`]: the occurrence
/// exists, so its twin's constructors were resolved when the loader built it.
fn reflect_ctor_sym(kb: &KnowledgeBase, qname: &str, form: &str) -> Symbol {
    kb.try_resolve_symbol(qname).unwrap_or_else(|| {
        panic!(
            "{form} view: `{qname}` unresolved — KB holds a {form} \
             occurrence but never built a {form} term twin"
        )
    })
}

/// A synthesized constructor-occurrence child, carrying the parent's span and
/// owner. Every view arm that must present a term twin's *wrapper* node — an
/// `ApplyArg`, a `cons`/`nil` cell, an `Option.some`/`none`, a `NamedPattern` —
/// builds it through here, so the wrappers are shaped identically across arms.
/// `from_projection: false`: a synthesized wrapper is never the `.( )`
/// desugaring's tuple (WI-762).
fn synth_ctor(
    occ: &NodeOccurrence,
    name: Symbol,
    named: Vec<(Symbol, Rc<NodeOccurrence>)>,
) -> Rc<NodeOccurrence> {
    NodeOccurrence::new_expr(
        Expr::Constructor {
            name,
            pos_args: Vec::new(),
            named_args: named,
            from_projection: false,
            recv_type: None,
            type_args: Vec::new(),
        },
        occ.span,
        occ.owner,
    )
}

/// Synthesize a DotApply occurrence's `args` child — the `List[ApplyArg]`
/// occurrence mirroring the loader's `mk_apply_arg` + `build_list` encoding:
/// a positional call arg rides as `ApplyArg(name: none(), value: …)`, a named
/// one as `ApplyArg(name: some(value: Ref(k)), value: …)`. Built through
/// [`optionally_named_cell_list`], which owns the spine and the wrappers.
fn dot_apply_args_child(
    occ: &NodeOccurrence,
    kb: &KnowledgeBase,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Rc<NodeOccurrence> {
    apply_arg_cell_list(occ, kb, "dot_apply", pos_args, named_args)
}

/// WI-20260910-FDPJ8 — the `List[ApplyArg]` child shared by every reflect wrapper that
/// carries a call's ARGUMENTS: `dot_apply` and, since this ticket, `apply_within`.
///
/// ONE FUNCTION, because one encoding: positionals first as `ApplyArg(name: none(),
/// value: …)`, then named ones as `ApplyArg(name: some(value: Ref(k)), value: …)`.
/// `form` only names the twin in [`reflect_ctor_sym`]'s panic message. A second copy
/// per wrapper is how the two would drift on the order or the wrappers, which is the
/// cross-carrier miss WI-425/WI-815 make a wrong answer.
fn apply_arg_cell_list(
    occ: &NodeOccurrence,
    kb: &KnowledgeBase,
    form: &str,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Rc<NodeOccurrence> {
    let cells = pos_args
        .iter()
        .map(|v| (None, Rc::clone(v)))
        .chain(named_args.iter().map(|(k, v)| (Some(*k), Rc::clone(v))))
        .collect::<Vec<_>>();
    optionally_named_cell_list(occ, kb, form, "anthill.reflect.ApplyArg", &cells)
}

/// WI-20260910-FDPJ8 — a plain `List[T]` child whose elements are the occurrences
/// themselves, with no per-element wrapper: `apply_within`'s `requirements`
/// (`List[NodeOccurrence]`).
///
/// The cons/nil spine [`optionally_named_cell_list`] builds, minus the `ApplyArg` /
/// `type_arg` cell — and on the SAME nullary-`Fn{nil}` convention, not the bare-`Ref`
/// one, because the term side is [`KnowledgeBase::build_list`] (which is what
/// `wrap_dispatch_channel` calls) and reusing the other convention re-opens the
/// Ref ≡ nullary-Fn key divergence that helper's own note records.
fn plain_occurrence_list(
    occ: &NodeOccurrence,
    kb: &KnowledgeBase,
    form: &str,
    items: &[Rc<NodeOccurrence>],
) -> Rc<NodeOccurrence> {
    let resolve = |q: &str| reflect_ctor_sym(kb, q, form);
    let cons = resolve("anthill.prelude.List.cons");
    let nil = resolve("anthill.prelude.List.nil");
    let key = |k: &str| reflect_field_key(kb, k, form);
    let (k_head, k_tail) = (key("head"), key("tail"));
    let mut list = synth_ctor(occ, nil, Vec::new());
    for item in items.iter().rev() {
        list = synth_ctor(occ, cons, vec![(k_head, Rc::clone(item)), (k_tail, list)]);
    }
    list
}

/// The `List[C]` spine both reflect call channels use, where `C(name: Option[Symbol],
/// value: …)` — `ApplyArg` for a call's ARGUMENTS ([`dot_apply_args_child`]) and
/// `type_arg` for its CALL-SITE TYPE ARGUMENTS ([`apply_type_args_child`]). Their
/// encodings were identical down to the field keys, so they are one function: a `None`
/// name rides as `none()`, a `Some(k)` as `some(value: Ref(k))`. Panics on an
/// unresolvable constructor for the same reason as [`reflect_field_key`]; `form` names
/// the twin in that message.
///
/// The value children are the caller's existing occurrences (shared `Rc`s); only the
/// spine and the wrappers are fresh per call — the same cost class as the `name`
/// child's synthesized `Ref`.
///
/// NOT `build_occurrence_cons_list`: that helper follows the bare-pattern convention —
/// nullary `nil` as an `Expr::Ref` leaf, matching how a bare `nil` in source loads
/// (`Term::Ref`) — whereas these term twins' `build_list` emits a nullary `Fn{nil}`,
/// which reads as a `Functor` head. Reusing it would re-open exactly the cross-carrier
/// key divergence these functions exist to close (the Ref ≡ nullary-Fn identification
/// is WI-436).
fn optionally_named_cell_list(
    occ: &NodeOccurrence,
    kb: &KnowledgeBase,
    form: &str,
    cell_qname: &str,
    cells: &[(Option<Symbol>, Rc<NodeOccurrence>)],
) -> Rc<NodeOccurrence> {
    let resolve = |q: &str| reflect_ctor_sym(kb, q, form);
    let cons = resolve("anthill.prelude.List.cons");
    let nil = resolve("anthill.prelude.List.nil");
    let some = resolve("anthill.prelude.Option.some");
    let none = resolve("anthill.prelude.Option.none");
    let cell = resolve(cell_qname);
    let key = |k: &str| reflect_field_key(kb, k, form);
    let (k_head, k_tail) = (key("head"), key("tail"));
    let (k_name, k_value) = (key("name"), key("value"));
    let mk = |name: Symbol, named: Vec<(Symbol, Rc<NodeOccurrence>)>| synth_ctor(occ, name, named);
    let none_occ = mk(none, Vec::new());
    let mut items: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(cells.len());
    for (name, value) in cells {
        let name_child = match name {
            Some(k) => {
                let name_ref = NodeOccurrence::new_expr(Expr::Ref(*k), occ.span, occ.owner);
                mk(some, vec![(k_value, name_ref)])
            }
            None => Rc::clone(&none_occ),
        };
        items.push(mk(
            cell,
            vec![(k_name, name_child), (k_value, Rc::clone(value))],
        ));
    }
    let mut list = mk(nil, Vec::new());
    for item in items.into_iter().rev() {
        list = mk(cons, vec![(k_head, item), (k_tail, list)]);
    }
    list
}

// ── Apply's CALL-SITE TYPE ARGUMENTS (WI-1013) ──────────────────
//
// `f[T = Int64](x)` and `f[T = String](x)` are DIFFERENT calls, and until WI-1013
// they presented an identical view: `occ_head`'s `Expr::Apply` arm destructured
// `{ functor, pos_args, named_args, .. }` and the `..` was `type_args`, so the
// bracket reached neither `pos_arg` nor `named_arg` nor `named_keys`. Three
// consumers inherited it, each with its own failure mode — `goal_fingerprint`
// (`seen_answers` answer-dedup DROPS the second answer; `query_cache` may serve one
// goal's candidates for another), `GoalKey::is_opaque_free` (fact dedup then
// answers TRUE on a key that is not injective, and over-dedup DROPS A FACT), and
// `views_structurally_equal` (two bracket-distinct occurrences report EQUAL, which
// is what WI-762's receiver-divergence guard reads).
//
// NOT hypothetical, and the ticket's own reachability claim was wrong about why.
// WI-1013 recorded the gap as unreachable-until-WI-839 "populates" the channel;
// WI-839 in fact REFUSED a written bracket everywhere except an operation body's
// call and a rule head's bare `[T]` introducer. The live population is a different
// producer entirely: the TYPER's `synthesize_field_access` (WI-759) rewrites every
// `?x.y` into `field_access[Name = denoted("y")](?x, "y")` — 23 such occurrences in
// the stdlib alone, before a single user bracket is written.
//
// THE SHAPE IS THE LOADER'S, not an invention: `type_args_term_handle` (load.rs)
// already encodes the channel as a `List[type_arg]` of
// `type_arg(name: Option[Symbol], value: Type)`, declared in `reflect.anthill`, and
// `try_occurrence_to_term`'s `Expr::Apply` arm now builds exactly that under the
// same `type_args` key — so the occurrence and its term twin stay isomorphic
// (WI-425: a view that disagrees with its twin is a wrong answer, not a precision
// loss). The key is DECLARED ONLY WHEN THE CHANNEL IS NON-EMPTY, exactly as the
// twin emits it and as `pattern_shape` treats `labels` / `named` / `type_ann`
// (WI-819) — which is what keeps an ordinary bracket-less call keying byte-for-byte
// as before.
//
// THE KEY IS THE RESOLVED `type_arg` SYMBOL, NOT THE INTERNED NAME `type_args`, and
// that is the whole of how the slot avoids colliding with a user's argument LABEL.
// The two live in DIFFERENT tables: a label is `SymbolTable::intern(<bare
// identifier>)` (the `intern_map`), while `anthill.reflect.type_arg` is
// `SymbolTable::define`d into `by_qualified_name` and never enters `intern_map` — so
// no label a user can write is this symbol. That matters because WI-839 DECIDED the
// opposite rule deliberately: `f[T = Int64](type_args: n)` must keep loading, and it
// chose to discriminate the channel "without a reserved-name rule". Keying the slot
// on a name a user could also write would have put two same-keyed children on one
// head — a repeated label defeats key-addressed children (every reader takes the
// FIRST match, WI-805/808/809), and `views_structurally_equal` would then report two
// DIFFERENT calls equal. Refusing the program instead would reverse WI-839's decision
// as a side effect of this one. `wi839_call_bracket_channel_test`'s
// `a_parameter_named_type_args_does_not_shadow_the_channel` is that pin, and it stays
// green.

/// The named-arg key a call's CALL-SITE TYPE ARGUMENTS ride under on the DIRECT
/// spelling: the RESOLVED `anthill.reflect.type_arg` constructor — the cell type of
/// the very list the slot holds — chosen because it cannot be spelled as an argument
/// label (see the WI-1013 note above), not because the slot constructs one.
///
/// Panics when unresolved, for [`reflect_ctor_sym`]'s reason: a KB holding a
/// `type_args`-bearing `Expr::Apply` was built either by the loader or by the typer's
/// `synthesize_field_access`, and `register_prelude` pre-registers this name for the
/// bootstrap KBs that never load reflect.anthill. Degrading instead would be the
/// WI-1014 Part C defect on the surface WI-815 made a soundness one.
pub(crate) fn apply_type_args_key(kb: &KnowledgeBase) -> Symbol {
    reflect_ctor_sym(kb, "anthill.reflect.type_arg", "apply")
}

/// A `Value` as a child occurrence. An occurrence-carried value IS the occurrence —
/// never re-wrapped, since [`Value::node`]'s contract is that no walker meets a
/// doubly-wrapped carrier — and anything else rides as `Expr::Spliced`, which
/// `occ_head` reads THROUGH to the value's own head (WI-714).
fn value_child(occ: &NodeOccurrence, v: &Value) -> Rc<NodeOccurrence> {
    match v {
        Value::Node(inner) => Rc::clone(inner),
        other => NodeOccurrence::new_expr(Expr::Spliced(other.clone()), occ.span, occ.owner),
    }
}

/// Synthesize an `Expr::Apply`'s type-args child — the `List[type_arg]` occurrence
/// mirroring `type_args_term_handle`'s encoding, through the same
/// [`optionally_named_cell_list`] that builds a call's `List[ApplyArg]`. The bound
/// types are the existing `Value`s (a cheap clone / `Rc` share).
///
/// ONE DELIBERATE DIVERGENCE FROM THE LOADER'S HANDLE, stated because it is real:
/// `type_args_term_handle` OMITS a `Value::Node` (value-in-type) entry, on the
/// grounds that a hash-consed term cannot hold one. It can — WI-390 gave a
/// denoted-bearing value a lossless `occurrence_to_term` lowering — and omitting an
/// entry HERE would be the very loss this function exists to close, so every entry
/// is carried. The two do not have to agree: that handle hangs on the path-A
/// WRAPPED twin (`Fn{Expr.apply, …}`), which this view does not read.
fn apply_type_args_child(
    occ: &NodeOccurrence,
    kb: &KnowledgeBase,
    type_args: &[(Option<Symbol>, Value)],
) -> Rc<NodeOccurrence> {
    let cells: Vec<(Option<Symbol>, Rc<NodeOccurrence>)> = type_args
        .iter()
        .map(|(param, bound)| (*param, value_child(occ, bound)))
        .collect();
    optionally_named_cell_list(occ, kb, "apply", "anthill.reflect.type_arg", &cells)
}

// ── VarRef ↔ `var_ref(name)` term isomorphism (WI-537) ──────────
//
// A `let` / lambda / op-param binder reference is an `Expr::VarRef { name }`,
// whose reflect term twin is `var_ref(name: Ref(name))` (`reflect.anthill`:
// `entity var_ref(name: Symbol)`; `build_expr_leaf` reads that `Fn{var_ref}`
// back to `Expr::VarRef`). So — exactly like DotApply ↔ `dot_apply` above — the
// occurrence reads with head `Functor{var_ref}` and one named child `name`
// (a synthesized `Ref`), NOT as a bare `Ident` (which would conflate the
// distinct `var_ref` and `ident` reflect forms) and NOT as `Opaque` (which made
// a Γ fact over a binder non-indexable, so silently dropped by
// `view_is_indexable`).

/// The `ListLiteral` functor symbol, or `None` when reflect isn't loaded — the
/// occurrence then reads `Opaque` (fail-soft: such a KB holds no reflect list
/// literal). WI-683: a `[…]` list-literal occurrence reads STRUCTURALLY as its
/// `ListLiteral(e…)` term twin (`occurrence_to_term` builds exactly that
/// `Fn{anthill.reflect.ListLiteral, pos_args: e…}`), so a carrier-neutral reader
/// — the bounded-quant collection walk, a `@[simp]` LHS — walks a list literal in
/// ANY carrier, instead of the former `Opaque` collapse that forced a lowering.
fn list_literal_functor(kb: &KnowledgeBase) -> Option<Symbol> {
    kb.try_resolve_symbol(dt::qualified(dt::LIST_LITERAL))
}

/// The `SetLiteral` / `TupleLiteral` functor symbols — WI-1014, the two siblings
/// [`list_literal_functor`] was left holding alone.
///
/// Their term twins are the WI-559 arms of `try_occurrence_to_term`, which build
/// through the SAME `occ_build_fn` the list literal uses: `{e…}` →
/// `Fn{SetLiteral, pos_args: e…}` and `(p…, n…)` → `Fn{TupleLiteral, pos_args:
/// p…, named_args: n…}`. So the heads below are read off the twin, not invented.
///
/// (`occ_build_fn` passes positionals through AS positionals. The WI-559 comment
/// at the tuple arm says its elements "ride in `named_args` (positional →
/// `_1`/`_2` labels)" — that describes the LOADER's build, not this one, and a
/// view mirroring the comment instead of the code would have disagreed with the
/// twin on arity.)
fn set_literal_functor(kb: &KnowledgeBase) -> Option<Symbol> {
    kb.try_resolve_symbol(dt::qualified(dt::SET_LITERAL))
}

fn tuple_literal_functor(kb: &KnowledgeBase) -> Option<Symbol> {
    kb.try_resolve_symbol(dt::qualified(dt::TUPLE_LITERAL))
}

/// A tuple VALUE — `Value::Tuple`, and `Value::Unit`, the tuple of no components — reads as
/// the term a rule writes for the same text, `TupleLiteral(_1: …, name: …)`: all named, a
/// positional component under its `_N` label. So a tuple an operation built matches the
/// tuple of a fact or a goal, as an entity it built does. `register_prelude` defines the
/// entity, and every load runs it.
fn tuple_value_head(kb: &KnowledgeBase, pos: usize, named: usize) -> ViewHead {
    let functor = tuple_literal_functor(kb)
        .expect("tuple view: `TupleLiteral` is not defined — the KB was never given its prelude");
    functor_view_head(functor, 0, pos + named)
}

/// The `_N` key of a tuple's positional component `i`, the symbol a rule's tuple term
/// carries there. Eval interns the labels of every tuple it builds, and the typer and the
/// loader those of every tuple they type or store, so a value that reaches here without
/// its label was built by hand.
fn tuple_positional_key(kb: &KnowledgeBase, i: usize) -> Symbol {
    kb.positional_label_symbol(i).unwrap_or_else(|| {
        panic!(
            "tuple view: positional label `{}` not interned — a tuple value of that width \
             was built outside eval, the typer and the loader",
            crate::intern::positional_label(i)
        )
    })
}

// ── Lambda ↔ `lambda_expr` term isomorphism (WI-814) ────────────
//
// A `lambda p -> e` occurrence reads byte-identically to the term twin the
// loader emits for the same source: `LoadBuildFrame::Lambda` (load.rs) allocs
// `Fn{anthill.reflect.Expr.lambda_expr, named: [param, body]}` — 0 positional,
// 2 named, in that builder order — alongside the occurrence it builds from the
// same parse node. So the twin is not invented here; it already existed, and
// `Expr::Lambda` merely stopped reading as `Opaque`.
//
// WHY THE OPACITY WAS NOT LOAD-BEARING. `head()` is read by three consumers,
// and the binder question lands differently on each:
//
//  - MATCHING (discrim insert/query, `match_view`). Descending under a binder is
//    unsound only where two distinct binders can share a name, because then a
//    substitution can CAPTURE. They cannot here: WI-550 mints every binder symbol
//    through `intern_unique`, memoized on the binder's PARSE-NODE id (load.rs),
//    so a binder symbol is globally unique by construction and a `var_ref` names
//    exactly one binder. That is Barendregt's convention enforced at the producer,
//    which is what makes the descent capture-free — NOT the `Opaque` collapse,
//    which merely declined to look. (The DeBruijn arms in `discrim.rs` and
//    `resolve.rs`'s `unify_match_values` stay the second line of defence: a
//    `Var::DeBruijn` reached inside a body still keys as an inert var-edge and
//    still refuses to bind.)
//  - IDENTITY (`views_structurally_equal`). `Opaque` has no `(Opaque, Opaque)`
//    arm, so it answered FALSE for two lambdas — including a lambda and itself.
//    Correct as a matching predicate, a false negative as an identity test; this
//    is what blocked WI-762's receiver-divergence guard.
//  - FINGERPRINT (`goal_fingerprint`/`GoalKey`). `Opaque` is payload-free, so it
//    made a lambda-bearing goal both non-cacheable and OVER-deduped in
//    `seen_answers` (two answers differing only inside a lambda collapsed to one
//    key and the second was dropped). Structural tokens fix both.
//
// ALPHA-EQUIVALENCE — the view is SYNTACTIC, deliberately. Two lambdas compare
// equal iff their binder SYMBOLS and bodies match, so `lambda x -> x` and
// `lambda y -> y` written independently are UNEQUAL (WI-550 gives them distinct
// gensyms), while the N copies `convert.rs`'s distribute-dot makes of ONE source
// receiver are EQUAL (they share the parse node, hence the gensym) — which is
// exactly what WI-762's guard needs. Making the view alpha-aware would require
// normalizing binder symbols de-Bruijn-style HERE, and that is the wrong place:
// the view's whole contract is that it reads what the term twin reads, and the
// twin is a hash-consed `Fn{lambda_expr, param: Ref(gensym), …}` compared by
// structure, not up to alpha. An alpha-aware view would DISAGREE with its own
// twin — a cross-carrier miss, which is a wrong answer, not a precision loss
// (WI-425). Alpha-equivalence is a relation over both carriers; if it is ever
// wanted it belongs beside `views_structurally_equal`, not inside `head()`.

// ── The reflect-WRAPPED `Expr` forms (WI-814) ───────────────────
//
// READ THIS BEFORE ADDING AN ARM. An `Expr` occurrence is born on one of TWO
// paths that emit DIFFERENT terms for the same source, and the loader says so
// itself ("the children differ on purpose … Do NOT 'unify' the two paths",
// `load.rs`, `convert_term`):
//
//   A. an OPERATION / CONST BODY (`convert_expr_term`) → a reflect-WRAPPED term:
//      `f(a, b)` becomes `Fn{Expr.apply, fn: Ref(f), args: List[ApplyArg]}`.
//   B. a FACT / RULE HEAD / RULE BODY (`convert_term` → `materialize_from_handle`)
//      → the DIRECT term `Fn{f, a, b}`.
//
// `occ_head` is faithful to B for `Apply` / `Constructor` / `Const` (an
// `Expr::Apply` heads as `Functor{f, pos, named}`, its DIRECT spelling) and to A
// for the forms in the table below. That split is not arbitrary: the forms below
// EXIST ONLY ON PATH A — there is no direct-term spelling of an `if` or a
// `lambda` — so for them "the term twin" is unambiguous. `Apply`/`Constructor`/
// `Const` are provenance-overloaded and a single head can only be right for one
// provenance; which one they should read is a separate question and NOT settled
// here (see the note at the `_ => Opaque` arm).
//
// The table is the SINGLE owner of each form's functor and named keys, so
// `head`'s `named_arity` and `named_keys`' list cannot disagree — the desync
// `reflect_field_key`'s panic exists to catch, here made structurally
// impossible. Keys are in the loader's BUILDER SLICE order, not sorted: the
// discrim walk descends in `named_keys` order, so matching the term's stored
// order is what keeps a term-side insert and an occurrence-side query in
// lockstep.

/// A shape table's key list must be DUPLICATE-FREE. Checked, not assumed,
/// because [`views_structurally_equal`] compares using only ONE side's keys:
/// it iterates `a.named_keys` and looks each up in `b`, concluding the key SETS
/// are identical from `named_arity` equality plus `keys(a) ⊆ keys(b)`. That
/// inference is a cardinality argument — |keys(a)| = na = nb = |keys(b)| — and
/// it collapses the moment `keys(a)` repeats a name: `b` could then carry an
/// extra key that is never compared, and two structurally DIFFERENT views would
/// answer EQUAL.
///
/// It is the same failure the duplicate-label rules already refuse at their own
/// producers — a repeated label leaves a component reachable by neither name nor
/// position, so it is never checked (WI-805 tuples, WI-808 entity fields, WI-809
/// named args). Those guard what an AUTHOR writes; this guards what the shape
/// table declares, which no parser sees. Debug-only: the lists are static, so a
/// violation is a source bug caught the first time the arm is exercised, not a
/// runtime condition.
fn debug_assert_keys_distinct(qname: &str, keys: &[&str]) {
    debug_assert!(
        keys.iter().enumerate().all(|(i, k)| !keys[..i].contains(k)),
        "shape table for `{qname}` repeats a key in {keys:?} — \
         `views_structurally_equal` compares only one side's keys, so a repeat \
         lets an uncompared child on the other side pass as equal",
    );
}

/// The path-A reflect twin of `expr`: functor qualified name + named keys in
/// builder order. `None` for a form that is not reflect-wrapped (path B, a leaf,
/// or still `Opaque`).
fn expr_wrapped_shape(expr: &Expr) -> Option<(&'static str, &'static [&'static str])> {
    let shape = expr_wrapped_shape_inner(expr)?;
    debug_assert_keys_distinct(shape.0, shape.1);
    Some(shape)
}

fn expr_wrapped_shape_inner(expr: &Expr) -> Option<(&'static str, &'static [&'static str])> {
    Some(match expr {
        // WI-278 / WI-397 / WI-425 — always arity-3, `args = nil` for a bare
        // field access.
        Expr::DotApply { .. } => (dt::qualified(dt::DOT_APPLY), &["receiver", "name", "args"]),
        // WI-537.
        Expr::VarRef { .. } => ("anthill.reflect.Expr.var_ref", &["name"]),
        // WI-814 — `LoadBuildFrame::Lambda`.
        Expr::Lambda { .. } => (dt::qualified(dt::LAMBDA_EXPR), &["param", "body"]),
        // WI-814 — `LoadBuildFrame::IfExpr`. Binds nothing at all; it was opaque
        // only because no `@[simp]` LHS had ever needed it.
        Expr::If { .. } => (
            dt::qualified(dt::IF_EXPR),
            &["cond", "then_branch", "else_branch"],
        ),
        // WI-814 — `LoadBuildFrame::LetExpr`, exactly THREE keys, unconditionally.
        //
        // `Expr::Let.type_annotation` is NOT among them, and that is now exact
        // rather than lossy: WI-342 deleted the term-side `type_name` slot as
        // write-only, and WI-814 finished the deletion — the reflect field and
        // `visit_fn`'s reader are gone too, so no `let_expr` term anywhere can
        // carry an annotation. A conditional 4th key would describe a term shape
        // that no longer exists.
        //
        // What this means for identity, stated because it is real: two `let`s
        // differing ONLY in their annotation compare structurally EQUAL through
        // this view. The annotation is genuinely absent from the term carrier,
        // so any view that distinguished them would disagree with the term — a
        // cross-carrier miss, which is a wrong answer (WI-425). A consumer that
        // needs annotations in an identity test must read
        // `Let.type_annotation` off the occurrence directly, its sole carrier.
        //
        // AND THAT IS FIXABLE, so do not read the loss as permanent: WI-390 gave
        // a denoted-bearing type a faithful hash-consed twin (`value_to_term`
        // lowers a `Value::Node` type losslessly through `occurrence_to_term`),
        // so the annotation CAN be restored to the `let_expr` term and to this
        // key list. The older "a denoted type cannot be hash-consed" reasoning is
        // out of date and must not be repeated here.
        Expr::Let { .. } => (dt::qualified(dt::LET_EXPR), &["pattern", "value", "body"]),
        // WI-814 — `LoadBuildFrame::ProofStmt`, in its push order
        // `target, strategy?, using, body, conclude?`.
        //
        // `using` IS here because WI-814 put it on the TERM, which is where the
        // defect was. It had been withheld as "citation metadata, not a child",
        // and that was wrong: `proof Y using X` and `proof Y using Z` are
        // DIFFERENT proofs, because the premise set differs. A carrier omitting
        // it does not represent proofs — it is INCOMPLETE, not merely smaller —
        // so every consumer reading the term as a proof's identity conflated two
        // distinct proofs. The fix belonged in the loader, NOT in a view that
        // diverges from its term: carrier-neutral comparison presupposes the
        // carriers hold the SAME INFORMATION, so the repair is to make them
        // equivalent, never to truncate the complete one or to enrich only the
        // view. Always present as a possibly-`nil` list (the `dot_apply.args`
        // precedent) — a proof always has a premise set; it may be empty.
        //
        // `strategy` / `conclude` stay CONDITIONAL because the term pushes them
        // conditionally; that is a faithful mirror, not a loss — an absent key
        // and a `none()` payload carry the same information, and the arity
        // difference keeps the two shapes distinct on both carriers.
        Expr::Proof {
            strategy, conclude, ..
        } => (
            "anthill.reflect.Expr.proof_stmt",
            match (strategy.is_some(), conclude.is_some()) {
                (false, false) => &["target", "using", "body"],
                (true, false) => &["target", "strategy", "using", "body"],
                (false, true) => &["target", "using", "body", "conclude"],
                (true, true) => &["target", "strategy", "using", "body", "conclude"],
            },
        ),
        // WI-814 — `LoadBuildFrame::MatchExpr`; `branches` is a `List[MatchBranch]`
        // cons/nil spine (see [`match_branches_child`]).
        Expr::Match { .. } => (dt::qualified(dt::MATCH_EXPR), &["scrutinee", "branches"]),
        // WI-20260910-FDPJ8 — A WOVEN CALL READS AS ITS REFLECT TWIN, and it used to
        // fall past this table to `_ => ViewHead::Opaque`.
        //
        // THE RECORDED REASON FOR THAT OPAQUE ARGUED AGAINST A DIFFERENT HEAD. It
        // rejected a TRANSPARENT one — functor = the CALLEE — because "its faithful
        // term twin is the WRAPPED reflect shape `apply_within(fn = …, args = …,
        // requirements = …)`, whose head functor is `apply_within` and NOT the callee",
        // and a transparent head would disagree with `occurrence_to_term`. Every word
        // of that is right and none of it argues for `Opaque`: the WRAPPED head is
        // exactly what that twin says, and it is what this table is FOR. `Opaque` is
        // payload-free, so it did not lose precision — it made two structurally
        // DIFFERENT woven calls compare EQUAL and share a `GoalKey`, which is the
        // failure mode WI-1014 spells out one function down for the same collapse.
        //
        // THE KEYS ARE THE ENTITY'S OWN FIELDS, in declared order — `entity
        // apply_within(fn, args, requirements, type_args)` (reflect.anthill). Not a
        // list assembled here from what `Expr::ApplyWithin` happens to hold: the
        // schema is what `visit_fn`'s `"apply_within"` arm reads back and what
        // `try_occurrence_to_term`'s arm now writes, so all three mirror ONE
        // declaration.
        //
        // `type_args` IS CONDITIONAL, exactly as `Expr::Apply`'s own head makes it
        // (`named_args.len() + usize::from(!type_args.is_empty())`): a bracket-less
        // woven call keeps the 3-key shape its term producer writes, and only a call
        // that really carries a bracket grows the fourth child. An unconditional key
        // would announce a child `record_apply_within_concrete` does not build.
        Expr::ApplyWithin { type_args, .. } => (
            "anthill.reflect.Expr.apply_within",
            if type_args.is_empty() {
                &["fn", "args", "requirements"]
            } else {
                &["fn", "args", "requirements", "type_args"]
            },
        ),
        _ => return None,
    })
}

/// `expr`'s reflect-wrapped head, or `None` when the form is not wrapped or
/// reflect isn't loaded (the caller then falls through to the direct-form arms /
/// `Opaque` — fail-soft, as such a KB holds no loader-built occurrence of it).
///
/// **THE FAIL-SOFT HALF IS OWNED BY WI-1014**, because it contradicts its own
/// neighbour: [`reflect_field_key`], one layer down, asserts the SAME invariant
/// and PANICS on it. Both cannot be right — if the invariant holds, the `?` below
/// is dead code that DEGRADES instead of erroring; if it does not, the panic
/// fires one layer down anyway. Degrading is the worse half, because `Opaque` is
/// payload-free: it does not lose precision, it makes two structurally DIFFERENT
/// `if`s compare EQUAL and share a `GoalKey`, turning "reflect isn't loaded" into
/// wrong answers rather than an error. A structural view should not be contingent
/// on a symbol lookup at all — these are `parse::desugar_target` addresses, which the
/// converter writes into the node itself and `register_stdlib_scopes` defines before any
/// source is read. (This pointed at `wi900_implicit_tier_agreement_test` until
/// WI-20260825-5W3RJ, whose orphan check now covers the PRELUDE half alone — this vocab
/// has no separate list left to disagree with.)
fn wrapped_expr_head(expr: &Expr, kb: &KnowledgeBase) -> Option<ViewHead> {
    let (qname, keys) = expr_wrapped_shape(expr)?;
    // WI-1014 Part C — LOUD, not fail-soft. This resolved with `try_resolve_symbol(qname)?`
    // and fell through to `_ => ViewHead::Opaque`, documented as "fail-soft, as
    // such a KB holds no loader-built occurrence of it". But `reflect_field_key`,
    // ONE LAYER DOWN and reached from this very form's `wrapped_expr_keys`,
    // asserts the SAME invariant and PANICS on it. They cannot both be right: if
    // the invariant holds, the soft arm is dead code; if it does not, the panic
    // fires a layer down anyway.
    //
    // Degrading was the worse half. `ViewHead::Opaque` is PAYLOAD-FREE, so it does
    // not lose precision — it makes two structurally DIFFERENT `if`s compare EQUAL
    // and share a `GoalKey`, turning "reflect not loaded" into wrong answers
    // instead of an error. That is the silent skip CLAUDE.md forbids, on the path
    // WI-815 made a soundness surface.
    let f = reflect_ctor_sym(kb, qname, qname.rsplit('.').next().unwrap_or(qname));
    Some(ViewHead::Functor {
        functor: f,
        pos_arity: 0,
        named_arity: keys.len(),
    })
}

/// `expr`'s reflect-wrapped named keys, in builder order — empty when the form
/// is not wrapped or reflect isn't loaded (consistent with the `Opaque` head
/// [`wrapped_expr_head`] then yields).
fn wrapped_expr_keys(expr: &Expr, kb: &KnowledgeBase) -> Vec<Symbol> {
    let Some((qname, keys)) = expr_wrapped_shape(expr) else {
        return Vec::new();
    };
    // WI-1014 Part C — the head's twin guard, and it must stay in lockstep with
    // it: an early `return Vec::new()` here while `wrapped_expr_head` announced
    // `named_arity: keys.len()` would be the WI-815 shape defect (a head promising
    // N children and supplying none), so the soft arm was not even self-consistent
    // with the head it was "consistent with".
    let form = qname.rsplit('.').next().unwrap_or(qname);
    let _ = reflect_ctor_sym(kb, qname, form);
    keys.iter()
        .map(|k| reflect_field_key(kb, k, form))
        .collect()
}

/// The named child `sym` of a reflect-WRAPPED form, mirroring the child the
/// loader puts in that slot. Sub-expression children are the EXISTING
/// occurrences (shared `Rc`s); leaves (`Ref`) and wrappers (`ApplyArg` /
/// `MatchBranch` / `Option` / cons cells) are synthesized per call, the same
/// cost class as `DotApply`'s `name` child.
///
/// `sym` is matched back to its NAME in [`expr_wrapped_shape`]'s key slice, and
/// the arms below dispatch on `(variant, name)`. By NAME, not by position:
/// `Let` and `Proof` have CONDITIONAL keys, so a position would mean different
/// fields for different occurrences of the same variant. Adding a key without an
/// arm for it is what the `debug_assert` catches.
fn wrapped_expr_child(
    occ: &NodeOccurrence,
    expr: &Expr,
    kb: &KnowledgeBase,
    sym: Symbol,
) -> Option<Rc<NodeOccurrence>> {
    let (qname, names) = expr_wrapped_shape(expr)?;
    // Reflect not loaded ⇒ head reads `Opaque`, so this yields no children too.
    kb.try_resolve_symbol(qname)?;
    // Resolved lazily and short-circuited rather than through `wrapped_expr_keys`,
    // which allocates a `Vec<Symbol>` — this runs once per named-child access on
    // the discrim / `views_structurally_equal` / `goal_fingerprint` paths, so the
    // allocation was pure waste (the code this replaced used a stack array).
    let form = qname.rsplit('.').next().unwrap_or(qname);
    let idx = names
        .iter()
        .position(|k| reflect_field_key(kb, k, form) == sym)?;
    let name = names[idx];
    let leaf = |e: Expr| NodeOccurrence::new_expr(e, occ.span, occ.owner);
    Some(match (expr, name) {
        (Expr::DotApply { receiver, .. }, "receiver") => Rc::clone(receiver),
        (Expr::DotApply { name: m, .. }, "name") => leaf(Expr::Ref(*m)),
        (
            Expr::DotApply {
                pos_args,
                named_args,
                ..
            },
            "args",
        ) => dot_apply_args_child(occ, kb, pos_args, named_args),
        // WI-20260910-FDPJ8 — the woven call's four children, mirroring
        // `entity apply_within(fn, args, requirements, type_args)`. `fn` is the CALLEE
        // as a synthesized `Ref`, matching the `Term::Ref(fn_target_sym)`
        // `record_apply_within_concrete` writes; `args` reuses the one `List[ApplyArg]`
        // encoding `dot_apply` already presents, so a call's arguments read the same
        // whichever wrapper carries them.
        (Expr::ApplyWithin { functor: f, .. }, "fn") => leaf(Expr::Ref(*f)),
        (
            Expr::ApplyWithin {
                args, named_args, ..
            },
            "args",
        ) => apply_arg_cell_list(occ, kb, "apply_within", args, named_args),
        (Expr::ApplyWithin { requirements, .. }, "requirements") => {
            plain_occurrence_list(occ, kb, "apply_within", requirements)
        }
        (Expr::ApplyWithin { type_args, .. }, "type_args") => {
            apply_type_args_child(occ, kb, type_args)
        }
        (Expr::VarRef { name: n }, "name") => leaf(Expr::Ref(*n)),
        (Expr::Lambda { param, .. }, "param") => Rc::clone(param),
        (Expr::Lambda { body, .. }, "body") => Rc::clone(body),
        (Expr::If { condition, .. }, "cond") => Rc::clone(condition),
        (Expr::If { then_branch, .. }, "then_branch") => Rc::clone(then_branch),
        (Expr::If { else_branch, .. }, "else_branch") => Rc::clone(else_branch),
        (Expr::Let { pattern, .. }, "pattern") => Rc::clone(pattern),
        (Expr::Let { value, .. }, "value") => Rc::clone(value),
        (Expr::Let { body, .. }, "body") => Rc::clone(body),
        // `Ident`, NOT `Ref` — `LoadBuildFrame::ProofStmt` spells both the
        // proof target and the strategy as `Term::Ident`, and a synthesized
        // `Ref` would head as `ViewHead::Ref` against the term's `Ident`.
        (Expr::Proof { target, .. }, "target") => leaf(Expr::Ident(*target)),
        (
            Expr::Proof {
                strategy: Some(s), ..
            },
            "strategy",
        ) => leaf(Expr::Ident(*s)),
        // The premise set, as the `List[Ident]` the loader now emits.
        (Expr::Proof { using, .. }, "using") => {
            let cites = using.iter().map(|s| leaf(Expr::Ident(*s))).collect();
            synth_cons_list(occ, kb, cites)
        }
        (Expr::Proof { body, .. }, "body") => Rc::clone(body),
        (
            Expr::Proof {
                conclude: Some(c), ..
            },
            "conclude",
        ) => Rc::clone(c),
        (Expr::Match { scrutinee, .. }, "scrutinee") => Rc::clone(scrutinee),
        (Expr::Match { branches, .. }, "branches") => match_branches_child(occ, kb, branches),
        _ => {
            debug_assert!(
                false,
                "wrapped_expr_child: key `{name}` of {qname} has no child arm — \
                 `expr_wrapped_shape` declared a key this function does not build, \
                 which desyncs `named_keys` from the children a discrim walk reads",
            );
            return None;
        }
    })
}

/// Synthesize a Match occurrence's `branches` child — the `List[MatchBranch]`
/// spine mirroring `LoadBuildFrame::MatchBranch`: each cell is
/// `MatchBranch(pattern, guard, body)` with `guard` ALWAYS present as
/// `some(g)`/`none()` (unlike `constructor_pattern`'s `named`, which the twin
/// omits when empty). `pattern` is the branch's Pattern-kind occurrence, which
/// reads through the WI-814 Pattern arms.
fn match_branches_child(
    occ: &NodeOccurrence,
    kb: &KnowledgeBase,
    branches: &[MatchBranch],
) -> Rc<NodeOccurrence> {
    let branch_sym = reflect_ctor_sym(kb, "anthill.reflect.MatchBranch", "match_expr");
    let (k_pattern, k_guard, k_body) = (
        reflect_field_key(kb, "pattern", "match_expr"),
        reflect_field_key(kb, "guard", "match_expr"),
        reflect_field_key(kb, "body", "match_expr"),
    );
    let cells = branches
        .iter()
        .map(|b| {
            synth_ctor(
                occ,
                branch_sym,
                vec![
                    (k_pattern, Rc::clone(&b.pattern)),
                    (
                        k_guard,
                        synth_option(occ, kb, b.guard.as_ref().map(Rc::clone)),
                    ),
                    (k_body, Rc::clone(&b.body)),
                ],
            )
        })
        .collect();
    synth_cons_list(occ, kb, cells)
}

// ── Pattern ↔ reflect `Pattern` term isomorphism (WI-814) ───────
//
// Reached BECAUSE `Expr::Lambda` became structural: `param` is a Pattern-kind
// occurrence, and a `Functor` head over an `Opaque` child is worse than no head
// at all — `views_structurally_equal` would answer false on every lambda (the
// gap this ticket exists to close) and `GoalKey` would keep the `Opaque` token
// that makes the goal non-cacheable. So the head and its children land together.
//
// The twin is `pattern_to_term` (`node_occurrence.rs`), which `try_occurrence_to_term`
// already routes to — i.e. the `TermId` carrier of a pattern has been fully
// structural all along while the occurrence carrier read `Opaque`. This closes a
// CARRIER ASYMMETRY, it does not invent a representation.
//
// Every variant is 0-positional; `wildcard` is nullary and therefore reads as
// `ViewHead::Ref` through `functor_view_head` on BOTH carriers (WI-436).
//
// NO LONGER LOSSY (WI-819 closed WI-803's remaining gap): `Pattern::Tuple.labels`
// and the pattern's `type_ann` BOTH have a reflect surface now, so this view and
// `pattern_to_term` expose the same information. The rule they share, and which
// keeps them from diverging: a key is declared exactly when the twin EMITS it —
// `labels` when non-empty, `type_ann` when the pattern is annotated, `named` when
// non-empty. Divergence would make a labelled or annotated pattern key
// differently in the two carriers, and a cross-carrier miss is a wrong answer
// (WI-425), not a precision loss.
//
// The consequence that USED to hold and no longer does, recorded so nobody
// relies on the old note: `lambda (a: x, b: y) -> e` and `lambda (x, y) -> e`
// compared structurally EQUAL. They do not now.

/// Pattern-variant metadata: the twin's functor qualified name and its named
/// keys IN BUILDER ORDER (`pattern_to_term`). One table so `pattern_head`'s
/// arity and `pattern_named_keys`' list can never disagree — the desync
/// `reflect_field_key`'s panic exists to prevent, here made structural.
/// A key is declared exactly when the twin EMITS it: `Constructor`'s `named` when
/// non-empty ("keeping the positional form byte-identical"), `Tuple`'s `labels`
/// when non-empty, and — WI-819 — every variant's `type_ann` when the occurrence
/// carries an annotation. That last one is why an unannotated `wildcard` stays
/// NULLARY and so keeps heading as a bare `Ref` on both carriers (WI-436).
fn pattern_shape(pat: &Pattern, annotated: bool) -> (&'static str, &'static [&'static str]) {
    let shape = pattern_shape_inner(pat, annotated);
    debug_assert_keys_distinct(shape.0, shape.1);
    shape
}

/// WI-819: `annotated` is whether the enclosing occurrence carries a `type_ann`.
/// The key is declared for EVERY variant and only when present, exactly as the
/// twin emits it — which is what keeps an unannotated `wildcard` NULLARY, so it
/// still heads as `ViewHead::Ref` on both carriers (WI-436).
fn pattern_shape_inner(pat: &Pattern, annotated: bool) -> (&'static str, &'static [&'static str]) {
    match (pat, annotated) {
        (Pattern::Var { .. }, false) => ("anthill.reflect.Pattern.var_pattern", &["name"]),
        (Pattern::Var { .. }, true) => {
            ("anthill.reflect.Pattern.var_pattern", &["name", "type_ann"])
        }
        (Pattern::Wildcard, false) => ("anthill.reflect.Pattern.wildcard", &[]),
        (Pattern::Wildcard, true) => ("anthill.reflect.Pattern.wildcard", &["type_ann"]),
        (Pattern::Literal { .. }, false) => ("anthill.reflect.Pattern.literal_pattern", &["value"]),
        (Pattern::Literal { .. }, true) => (
            "anthill.reflect.Pattern.literal_pattern",
            &["value", "type_ann"],
        ),
        (Pattern::Constructor { named_args, .. }, ann) => (
            "anthill.reflect.Pattern.constructor_pattern",
            match (named_args.is_empty(), ann) {
                (true, false) => &["name", "args"],
                (true, true) => &["name", "args", "type_ann"],
                (false, false) => &["name", "args", "named"],
                (false, true) => &["name", "args", "named", "type_ann"],
            },
        ),
        // WI-803 / WI-819: `labels` IS a key now — see the `pattern_to_term`
        // tuple arm. Present only when non-empty, as the twin emits it.
        (Pattern::Tuple { labels, .. }, ann) => (
            "anthill.reflect.Pattern.tuple_pattern",
            match (labels.is_empty(), ann) {
                (true, false) => &["elements"],
                (true, true) => &["elements", "type_ann"],
                (false, false) => &["elements", "labels"],
                (false, true) => &["elements", "labels", "type_ann"],
            },
        ),
    }
}

fn pattern_head(pat: &Pattern, annotated: bool, kb: &KnowledgeBase) -> ViewHead {
    let (qname, keys) = pattern_shape(pat, annotated);
    match kb.try_resolve_symbol(qname) {
        Some(f) => functor_view_head(f, 0, keys.len()),
        // Reflect not loaded ⇒ no pattern twin exists in this KB (fail-soft,
        // mirroring the wrapped-form arms); its children then read none, which is
        // consistent with this head.
        None => ViewHead::Opaque,
    }
}

fn pattern_named_keys(pat: &Pattern, annotated: bool, kb: &KnowledgeBase) -> Vec<Symbol> {
    let (qname, keys) = pattern_shape(pat, annotated);
    if kb.try_resolve_symbol(qname).is_none() {
        return Vec::new();
    }
    keys.iter()
        .map(|k| reflect_field_key(kb, k, "pattern"))
        .collect()
}

/// A cons/nil spine of occurrences over the prelude List constructors, mirroring
/// `build_list_termid` (the `pattern_to_term` list builder). NOT
/// `build_occurrence_cons_list`, for the reason spelled out on
/// [`dot_apply_args_child`]: that helper emits `nil` as a bare `Expr::Ref`,
/// while the term twin emits a nullary `Fn{nil}`.
fn synth_cons_list(
    occ: &NodeOccurrence,
    kb: &KnowledgeBase,
    items: Vec<Rc<NodeOccurrence>>,
) -> Rc<NodeOccurrence> {
    let cons = reflect_ctor_sym(kb, "anthill.prelude.List.cons", "pattern");
    let nil = reflect_ctor_sym(kb, "anthill.prelude.List.nil", "pattern");
    let (k_head, k_tail) = (
        reflect_field_key(kb, "head", "pattern"),
        reflect_field_key(kb, "tail", "pattern"),
    );
    let mut acc = synth_ctor(occ, nil, Vec::new());
    for item in items.into_iter().rev() {
        acc = synth_ctor(occ, cons, vec![(k_head, item), (k_tail, acc)]);
    }
    acc
}

/// `some(value: inner)` / `none()` as occurrences, mirroring `build_some` /
/// `build_none`.
fn synth_option(
    occ: &NodeOccurrence,
    kb: &KnowledgeBase,
    inner: Option<Rc<NodeOccurrence>>,
) -> Rc<NodeOccurrence> {
    match inner {
        Some(v) => {
            let some = reflect_ctor_sym(kb, "anthill.prelude.Option.some", "pattern");
            synth_ctor(
                occ,
                some,
                vec![(reflect_field_key(kb, "value", "pattern"), v)],
            )
        }
        None => {
            let none = reflect_ctor_sym(kb, "anthill.prelude.Option.none", "pattern");
            synth_ctor(occ, none, Vec::new())
        }
    }
}

/// The named child `sym` of a Pattern-kind occurrence, mirroring the child
/// `pattern_to_term` builds for the same key. Sub-pattern children are the
/// EXISTING occurrences (shared `Rc`s, themselves Pattern-kind and so viewed
/// through these same arms); only leaves (`Ref`/`Const`) and wrappers
/// (`Option`/`cons`/`NamedPattern`) are synthesized, as in
/// [`dot_apply_args_child`].
fn pattern_named_child(
    occ: &NodeOccurrence,
    pat: &Pattern,
    kb: &KnowledgeBase,
    sym: Symbol,
) -> Option<Rc<NodeOccurrence>> {
    let (qname, names) = pattern_shape(pat, occ.pattern_type_ann().is_some());
    kb.try_resolve_symbol(qname)?; // reflect not loaded ⇒ head reads Opaque (no children)
                                   // Located by NAME via the shape table, mirroring `wrapped_expr_child` — so
                                   // the two halves of the WI-814 view share one dispatch shape, and a key with
                                   // no arm is caught by the same tripwire rather than silently yielding `None`.
                                   // `Wildcard` declares no keys, so it exits here without needing an arm.
    let idx = names
        .iter()
        .position(|k| reflect_field_key(kb, k, "pattern") == sym)?;
    let name = names[idx];
    let leaf = |e: Expr| NodeOccurrence::new_expr(e, occ.span, occ.owner);
    // WI-819: `type_ann` is a key of EVERY variant (declared only when present),
    // so it is served here, before the per-variant arms — it hangs on the
    // occurrence, not on the pattern. The child is the annotation occurrence
    // ITSELF, whose `occurrence_to_term` is exactly what `pattern_to_term` emits
    // for the key: the two carriers agree by construction, not by parallel code.
    if name == "type_ann" {
        return occ.pattern_type_ann().map(Rc::clone);
    }
    Some(match (pat, name) {
        (Pattern::Var { name: n }, "name") => leaf(Expr::Ref(*n)),
        (Pattern::Literal { value }, "value") => leaf(Expr::Const(value.clone())),
        (Pattern::Constructor { name: n, .. }, "name") => leaf(Expr::Ref(*n)),
        (Pattern::Constructor { pos_args, .. }, "args") => {
            synth_cons_list(occ, kb, pos_args.to_vec())
        }
        // Declared by `pattern_shape` only when non-empty, exactly as the twin
        // omits it — so this arm is unreachable for the all-positional form.
        (Pattern::Constructor { named_args, .. }, "named") => {
            let named_pattern = reflect_ctor_sym(kb, "anthill.reflect.NamedPattern", "pattern");
            let (k_name, k_pattern) = (
                reflect_field_key(kb, "name", "pattern"),
                reflect_field_key(kb, "pattern", "pattern"),
            );
            let items = named_args
                .iter()
                .map(|(field, sub)| {
                    synth_ctor(
                        occ,
                        named_pattern,
                        vec![
                            (k_name, leaf(Expr::Ref(*field))),
                            (k_pattern, Rc::clone(sub)),
                        ],
                    )
                })
                .collect();
            synth_cons_list(occ, kb, items)
        }
        (Pattern::Tuple { positional, .. }, "elements") => {
            synth_cons_list(occ, kb, positional.to_vec())
        }
        // WI-803 / WI-819: declared by `pattern_shape` only when non-empty,
        // exactly as the twin emits it — so this arm is unreachable for an
        // untyped (label-less) tuple pattern.
        (Pattern::Tuple { labels, .. }, "labels") => {
            let items = labels.iter().map(|&l| leaf(Expr::Ref(l))).collect();
            synth_cons_list(occ, kb, items)
        }
        _ => {
            debug_assert!(
                false,
                "pattern_named_child: key `{name}` of {qname} has no child arm — \
                 `pattern_shape` declared a key this function does not build, which \
                 desyncs `named_keys` from the children a discrim walk reads, and \
                 makes the pattern compare unequal to ITSELF",
            );
            return None;
        }
    })
}

/// The name a QUOTE OF A BARE NAME holds: `quoted(term: tagged)` is `tagged` (proposal 068
/// §1.3, WI-20261128-XFD17). A rule body's occurrence keeps the quote for the typer, which reads
/// its content as data; a structural reader sees the name, as the term walk stores it, so the
/// goal and the fact build one term. `None` for any other occurrence.
fn quoted_name_inner<'a>(occ: &'a NodeOccurrence, kb: &KnowledgeBase) -> Option<&'a Rc<NodeOccurrence>> {
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        ..
    }) = occ.as_expr()
    else {
        return None;
    };
    if !pos_args.is_empty() || named_args.len() != 1 || !kb.is_quote_functor(*functor) {
        return None;
    }
    let inner = &named_args[0].1;
    matches!(inner.as_expr(), Some(Expr::Ref(_) | Expr::Ident(_))).then_some(inner)
}

fn occ_head(occ: &NodeOccurrence, kb: &KnowledgeBase) -> ViewHead {
    if let Some(inner) = quoted_name_inner(occ, kb) {
        return occ_head(inner, kb);
    }
    // WI-342: a Value-carried Type / EffectExpression occurrence reads through
    // the same `ViewHead::Functor` as its hash-consed `Term::Fn` twin, so a
    // carrier-blind walker (resolver `match_view` today; the typer's
    // `unify_types` after P3) sees identical structure regardless of carrier.
    if let Some(tn) = occ.as_type() {
        return type_node_head(tn, kb);
    }
    if let Some(en) = occ.as_effect_expr() {
        return effect_expr_head(en, kb);
    }
    // WI-814: a Pattern-kind occurrence reads as its `pattern_to_term` twin —
    // the carrier asymmetry that made a lambda's `param` child `Opaque`.
    if let Some(pat) = occ.as_pattern() {
        return pattern_head(pat, occ.pattern_type_ann().is_some(), kb);
    }
    // WI-814: the reflect-WRAPPED forms (DotApply / VarRef / Lambda / If / Let /
    // Match) read as the path-A term twin the loader emits — one table owns
    // functor + keys, so arity and `named_keys` cannot drift apart.
    if let Some(expr) = occ.as_expr() {
        if let Some(head) = wrapped_expr_head(expr, kb) {
            return head;
        }
    }
    match occ.as_expr() {
        // WI-1013: a CALL-SITE TYPE-ARGUMENT bracket is one extra named child under
        // `type_args`, declared only when the channel is non-empty — see the WI-1013
        // note above. A bracket-less call heads exactly as before.
        Some(Expr::Apply {
            functor,
            pos_args,
            named_args,
            type_args,
            // WI-20260829-W6JH0: NOT counted, because `occurrence_to_term` does not put
            // it in the twin (see its arm). A view head that counted a child the term
            // twin has not got would stop the two matching.
            recv_type: _,
        }) => functor_view_head(
            *functor,
            pos_args.len(),
            named_args.len() + usize::from(!type_args.is_empty()),
        ),
        // WI-520: `Instantiation` (`Name{bindings}`) is shaped exactly like
        // `Constructor` and `occurrence_to_term` materializes BOTH via the same
        // `Term::Fn{name, …}` twin — so it reads the same `Functor` head (a
        // reflect-`Expr` instantiation occurrence must match its own term twin,
        // not collapse to `Opaque`).
        //
        // A constructor written POSITIONALLY heads as the canonical entity it builds:
        // every argument named ([`canonical_ctor_args`]). The three child readers below
        // read the same slots, so the head announces what they supply. The order the
        // named arguments are written in changes no count.
        Some(Expr::Constructor {
            name,
            pos_args,
            named_args,
            ..
        }) => match positional_ctor_fields(kb, *name, pos_args.len(), named_args) {
            Some(fields) => functor_view_head(*name, 0, named_args.len() + fields.len()),
            None => functor_view_head(*name, pos_args.len(), named_args.len()),
        },
        Some(Expr::Instantiation {
            name,
            pos_args,
            named_args,
        }) => functor_view_head(*name, pos_args.len(), named_args.len()),
        // WI-1045 — the DICTIONARY construction node reads as the dictionary it
        // builds: same functor, positional sub-dictionaries, one named `impl`.
        // That is the third carrier of the one representation
        // (`requirement-channel.md` §9) — a `TermId`, a `Value` and a
        // `NodeOccurrence` spelling one dictionary must not present three heads.
        Some(Expr::Dictionary { subs, labels, at, .. }) => ViewHead::Functor {
            functor: dictionary_ctor_sym(kb),
            pos_arity: subs.len(),
            named_arity: 1 + usize::from(labels.is_some()) + usize::from(at.is_some()),
        },
        Some(Expr::Const(lit)) => ViewHead::Const(lit.clone()),
        // WI-714: a `Spliced` occurrence carries a structured `Value` (which
        // itself implements `TermView`) — present the value's head, never
        // `Opaque`. This is the mirror of the `Value::Node(occ) => occ_head(occ)`
        // delegation below: a value carrying an occurrence views through to the
        // occurrence, so an occurrence carrying a value views through to the value.
        Some(Expr::Spliced(v)) => v.head(kb),
        Some(Expr::Ref(s)) => ViewHead::nullary(*s),
        Some(Expr::Ident(s)) => ViewHead::Ident(*s),
        // Proposal 055 — a nominal type value reads as THE TERM TWIN
        // `try_occurrence_to_term` builds for it, which is this file's standing
        // invariant (WI-425) and not a courtesy: `ViewHead::Opaque` is payload-free,
        // so leaving it there would make two structurally DIFFERENT type values compare
        // equal and share a `GoalKey` — the same wrong-answers-instead-of-an-error the
        // WI-1014 note on `wrapped_expr_head` describes.
        //
        // TWO SHAPES, because the twin has two (proposal 055 §7): the BARE face lowers
        // to the `var_ref(name: Ref(S))` a bare identifier has always lowered to, so it
        // must head exactly as an `Expr::VarRef` does — through the SAME wrapped-shape
        // table, so the two cannot drift; the APPLIED face lowers to `Fn{S, args}`, the
        // same shape a bracket-less `Expr::Apply` heads as. It is NOT in
        // `expr_wrapped_shape` for that reason: that table is static per variant and
        // this variant's twin depends on whether it carries arguments.
        // Proposal 055 — a nominal type value heads as THE TERM TWIN
        // `try_occurrence_to_term` builds for it, which is this file's standing
        // invariant (WI-425). `ViewHead::Opaque` — where this used to land, being a new
        // variant — is payload-free, so it would not merely lose precision: `Cell` and
        // `Cell[V = Int64]` would compare EQUAL and share a `GoalKey`.
        //
        // TWO FACES, because the twin has two (proposal 055 §7). The BARE one is
        // `Ref(S)`, so it heads exactly as the `Expr::Ref(s)` arm above — NOT through a
        // `var_ref` wrapped shape, which is what it would head as if the twin were still
        // route-dependent. The APPLIED one is `Fn{S, args}`, the same shape a
        // bracket-less `Expr::Apply` heads as. Keep this arm and the twin in step: the
        // carrier-agreement row of `wi_wahb6_type_value_classification_test` fails the
        // moment they disagree, which is how the two halves of this pair were found.
        Some(Expr::TypeValue {
            head,
            pos_args,
            named_args,
        }) => functor_view_head(*head, pos_args.len(), named_args.len()),
        // A var of ANY kind surfaces its `Var` — the discrim tree keys a flex
        // `Global` / bound `DeBruijn` as a wildcard var-edge and a `Rigid`
        // skolem as a `RigidVar` constant (mirrors `TermIdView`/`Value`). The
        // goal-side anti-wildcard guard for rigids is now the constant-key match,
        // not an `Opaque` collapse.
        Some(Expr::Var(v)) => ViewHead::Var(*v),
        // WI-520: a concrete nullary leaf whose term twin is `Term::Bottom`
        // (`ViewHead::Bottom`) — not opaque.
        Some(Expr::Bottom) => ViewHead::Bottom,
        // WI-683: a `[…]` list literal reads as its `ListLiteral(e…)` term twin —
        // the elements are the positional children, no tail (`occurrence_to_term`
        // builds `Fn{ListLiteral, pos_args: e…}`). Through `functor_view_head`,
        // an empty `[]` and its `Fn{ListLiteral}` twin canonicalize to the same
        // head. Reflect-not-loaded ⇒ `Opaque` (no reflect list literal exists).
        Some(Expr::ListLit(es)) => match list_literal_functor(kb) {
            Some(f) => functor_view_head(f, es.len(), 0),
            None => ViewHead::Opaque,
        },
        // WI-1014 Part A — `{e…}` reads as its `SetLiteral(e…)` twin, the same
        // shape as the list literal one line up.
        Some(Expr::SetLit(es)) => match set_literal_functor(kb) {
            Some(f) => functor_view_head(f, es.len(), 0),
            None => ViewHead::Opaque,
        },
        // WI-1014 Part B — `(…)` reads as its `TupleLiteral(_1: …, name: …)` twin:
        // ALL-NAMED, zero positional, positionals carrying `_N` labels. That is
        // what the parser builds and what `reflect.anthill` documents, and what
        // `try_occurrence_to_term` now also builds.
        //
        // The first version of this arm announced `pos_arity: positional.len()`,
        // mirroring the reifier — which was itself out of step with the parser. A
        // positional tuple literal then viewed as `Functor{TupleLiteral, N, 0}`
        // against a term twin of `Functor{TupleLiteral, 0, N}`: the exact
        // cross-carrier disagreement this ticket exists to remove.
        //
        // The remaining hazard was never in the HEAD: it was `fingerprint_into`
        // sorting named keys past an ORDERED PRODUCT's identity (WI-788), fixed
        // and pinned by `wi815_a_named_tuples_component_order_is_its_identity`.
        Some(Expr::TupleLit { positional, named }) => match tuple_literal_functor(kb) {
            Some(f) => functor_view_head(f, 0, positional.len() + named.len()),
            None => ViewHead::Opaque,
        },
        // WHAT IS STILL `Opaque`, AND WHY — each for a NAMED reason, not because
        // the arm is unwritten (WI-814 retired that catch-all reading):
        //
        //  - Rigid / DeBruijn vars and rule-head occurrences, as before.
        //  - `Expr::ApplyWithin`, and the reason CHANGED in WI-1040 — do not read the
        //    older one ("nothing produces it as an occurrence"), which is now false.
        //    `weave_calls` (typing/rule_requirements.rs) is a first-class occurrence-side
        //    producer: it rewrites a rule-body spec-op call covered by a clause
        //    `require[X]` into `ApplyWithin` carrying the dictionary variable.
        //
        //    It stays `Opaque` because its faithful term twin is the WRAPPED reflect
        //    shape `apply_within(fn = …, args = …, requirements = …)`, whose head
        //    functor is `apply_within` and NOT the callee. A TRANSPARENT head (functor
        //    = the callee) would read one way here and another through
        //    `occurrence_to_term` — the cross-carrier miss WI-425/WI-815 make a wrong
        //    answer, not a precision loss.
        //
        //    THE PRICE IS PAID AT THE PRODUCER, not hidden here: an `Opaque` goal is
        //    invisible to builtin dispatch, to the discrim query and to the WI-938
        //    hook, so `collect_covered_calls` weaves ONLY bodied callees the WI-938 hook
        //    recognizes (`functional_relation_arity`, whose host-mapped admissions it
        //    leaves unwoven). Widening that population needs
        //    a goal-position reader, or this head's twin problem solved — not a
        //    quiet transparent head.
        //
        //  - The rest of the `*Within` family. Their TERM side is LIVE, not
        //    vestigial: the requirement-insertion pass (`req_insertion.rs`, WI-231)
        //    rewrites a classified call to `apply_within` as a `Term::Fn` recorded in
        //    `kb.dispatch_rewrites` (`record_apply_within_concrete`, typing.rs), NOT
        //    as an occurrence — the occurrence stays `Expr::Apply` carrying its
        //    `CallClass` tag, which is what the runtime reads post-WI-248 ("the
        //    term-keyed redirect is now diagnostic-only"). `HoApplyWithin` /
        //    `ConstructorWithin` / `LambdaWithin` go further: NOTHING constructs
        //    them, in either carrier. `LambdaWithin` is SUPERSEDED — NOT an
        //    "unimplemented gap", which would predict a failure nobody can
        //    reproduce. A lambda whose body calls a spec op ALREADY gets its
        //    dictionaries, by a different mechanism: WI-223 has `reduce_lambda`
        //    (`eval/eval.rs`) SNAPSHOT the enclosing `frame.requirements` into
        //    `Closure.requirements` at lambda-CONSTRUCTION time and restore them
        //    on invocation, so the requirement scope rides the closure VALUE and
        //    the IR node is not needed. Whether to FINISH that supersession
        //    (delete the variants) or REVERSE it is WI-816. Either way, a head
        //    here could not be tested against a producer.
        //  - `HoApply` / `RequirementAtSort`: rebuild-only — `visit_fn`
        //    materializes them from terms nothing in the pipeline emits, so again
        //    there is no live pair to align.
        //
        //  (`Dictionary` WAS on that line and is NOT any more — WI-1045. It is
        //  live: `typing::build_dictionary_term` emits the term and
        //  `eta_dispatch_dict` materializes it at run time. And unlike
        //  `ApplyWithin`, its faithful term twin IS what its head would say —
        //  `Dictionary(sub₀ … subₙ₋₁, impl: S)`, the same functor and key set the
        //  VALUE carries — so a transparent head is not a cross-carrier miss but
        //  the third side of one representation. It has an arm above.)
        //
        //  (`SetLit` / `TupleLit` were the fourth entry here and are GONE — they
        //  now read as their WI-559 twins, above. The lesson their absence leaves
        //  behind: WI-814's other three gaps each got a TICKET NUMBER (WI-819 /
        //  WI-803 / WI-816) while this one got a JUSTIFICATION — "entangled with
        //  tuple identity, not a place to guess" — which read as a principled
        //  exclusion and was not one. WI-559 had already fixed functor, child
        //  carrier and labels on the term side, so mirroring the twin is what
        //  REMOVED the guessing. A reason in place of an owner is what kept it off
        //  every list; WI-1014 was filed to give it one.)
        //
        _ => ViewHead::Opaque,
    }
}

/// The logic variable at an occurrence's head, for discrimination-tree
/// *indexing* — `Expr::Var` of ANY kind (Global / Rigid / DeBruijn), the
/// occurrence twin of `TermIdView`'s `Term::Var(v) => Some(*v)` (WI-373). The
/// *index* side keys every binder kind as a distinct var-edge, so a stored value
/// rule head's De Bruijn vars index exactly like a term head's. (Goal-side,
/// [`occ_head`] now surfaces every var kind as `ViewHead::Var`; a rigid goal var
/// is kept from matching concrete keys not by an `Opaque` collapse but by the
/// discrim tree's `RigidVar` constant edge — see `discrim::DiscrimKey`.) `None`
/// for a non-`Var` head — the walk then keys on [`occ_head`].
fn occ_index_var(occ: &Rc<NodeOccurrence>) -> Option<Var> {
    // WI-20260904-02ERR: a TYPE-kind variable occurrence is a var for INDEXING too. The
    // goal side (`occ_head` -> `type_node_head`) already surfaces it as `ViewHead::Var`;
    // without this the index side would fall through to the head walk and key a stored type
    // var differently from the goal that must match it.
    if let super::node_occurrence::NodeKind::Type(TypeNode::Var(v)) = &occ.kind {
        return Some(*v);
    }
    match occ.as_expr() {
        Some(Expr::Var(v)) => Some(*v),
        _ => None,
    }
}

/// The i-th positional child occurrence of an Apply/Constructor occurrence.
/// Type / EffectExpression occurrences expose only named children (none
/// positional), so this is `None` for them.
fn occ_pos_child(
    occ: &NodeOccurrence,
    kb: &KnowledgeBase,
    i: usize,
) -> Option<Rc<NodeOccurrence>> {
    match occ.as_expr()? {
        // A constructor's positional arguments are presented NAMED where the canonical
        // entity form names them — the head counted none here.
        Expr::Constructor {
            name,
            pos_args,
            named_args,
            ..
        } => match positional_ctor_fields(kb, *name, pos_args.len(), named_args) {
            Some(_) => None,
            None => pos_args.get(i).map(Rc::clone),
        },
        // WI-425: a DotApply has NO positional children — its call args live
        // inside the `args` named child, mirroring the term twin.
        Expr::Apply { pos_args, .. }
        // WI-520: `Instantiation` reads like `Constructor` — expose its children.
        | Expr::Instantiation { pos_args, .. }
        // Proposal 055 — an APPLIED type value's type arguments are its positional /
        // named children, mirroring the `Fn{S, args}` twin. (The bare face has none.)
        | Expr::TypeValue { pos_args, .. } => pos_args.get(i).map(Rc::clone),
        // WI-683: a list literal's elements are its positional children, mirroring
        // the `Fn{ListLiteral, pos_args: e…}` term twin.
        Expr::ListLit(es) => es.get(i).map(Rc::clone),
        // WI-1014: same for the two siblings — a set literal's elements and a
        // tuple literal's POSITIONAL components are the positional children,
        // mirroring what `occ_build_fn` puts in `pos_args`.
        Expr::SetLit(es) => es.get(i).map(Rc::clone),
        // WI-1045 — the sub-dictionaries the head just counted.
        Expr::Dictionary { subs, .. } => subs.get(i).map(Rc::clone),
        // NOT `TupleLit`: its canonical twin is all-named (`_N` labels), so it has
        // no positional children to expose — see `occ_head`.
        //
        // The head is the only thing that could have made this look right: it
        // promised `pos_arity: positional.len()`, and children that agree with a
        // WRONG head are still wrong.
        //
        // `SetLit` genuinely is positional in both the parser and the reifier.
        _ => None,
    }
}

/// The named child keyed by `sym` of an Apply/Constructor occurrence, or — for
/// a Value-carried Type / EffectExpression occurrence (WI-342) — the matching
/// named field. A poisoned `TypeChild::Node` child is itself a child
/// occurrence; a `TypeChild::Interned` child is a hash-consed `TermId`, which
/// `occ_named_child` cannot return as an `Rc<NodeOccurrence>` — Type/EffectExpr
/// callers go through [`type_node_named`] / [`effect_expr_named`] (returning a
/// `ViewItem`) instead. This `Rc`-returning helper stays Expr-only.
fn occ_named_child(
    occ: &NodeOccurrence,
    kb: &KnowledgeBase,
    sym: Symbol,
) -> Option<Rc<NodeOccurrence>> {
    // WI-814: a Pattern-kind occurrence's children mirror its `pattern_to_term`
    // twin (checked before `as_expr()`, which is `None` for a Pattern).
    if let Some(pat) = occ.as_pattern() {
        return pattern_named_child(occ, pat, kb, sym);
    }
    // WI-814: the reflect-WRAPPED forms expose exactly their twin's children.
    // A wrapped form NEVER falls through to the direct-form lookup below — its
    // `named_args` (a call's arguments) are not addressable at the top level;
    // they ride inside the twin's `args` list, as in the term.
    if let Some(expr) = occ.as_expr() {
        if expr_wrapped_shape(expr).is_some() {
            return wrapped_expr_child(occ, expr, kb, sym);
        }
    }
    let named = match occ.as_expr()? {
        // WI-1013: the `type_args` child, when the bracket channel is non-empty.
        // Checked BEFORE the argument slice so the synthesized key wins over a
        // same-named user argument — which `convert.rs` refuses outright, so this
        // ordering decides nothing today and exists only to keep `named_keys`'
        // promise readable from one place.
        Expr::Apply { named_args, type_args, .. } => {
            if !type_args.is_empty() && sym == apply_type_args_key(kb) {
                return Some(apply_type_args_child(occ, kb, type_args));
            }
            named_args
        }
        // The field a positional argument fills is where it is found by name. A node
        // with no positional argument is read by name as it is written: the order of
        // its named arguments is the key list's question, not this one's.
        Expr::Constructor {
            name,
            pos_args,
            named_args,
            ..
        } => {
            if !pos_args.is_empty() {
                if let Some(slots) = canonical_ctor_args(kb, *name, pos_args, named_args) {
                    return slots
                        .iter()
                        .find(|(s, _)| *s == sym)
                        .map(|(_, c)| Rc::clone(c));
                }
            }
            named_args
        }
        // WI-520: `Instantiation` reads like `Constructor`.
        Expr::Instantiation { named_args, .. }
        // Proposal 055 — see the positional peer above.
        | Expr::TypeValue { named_args, .. } => named_args,
        // WI-1014: a tuple literal's children are ALL named — the declared ones
        // under their own labels, the positional ones under `_N`. Handled below
        // rather than here, because the `_N` half is not in this slice.
        Expr::TupleLit { positional, named } => {
            if let Some(hit) = named.iter().find(|(s, _)| *s == sym) {
                return Some(Rc::clone(&hit.1));
            }
            // `positional_label_index` is `positional_label`'s exact inverse and
            // refuses everything outside its image (`_b`, `_0`, `_01`), so a USER
            // label that merely starts with `_` cannot be re-slotted positionally
            // (WI-790).
            let idx = crate::intern::positional_label_index(kb.local_name_of(sym))?;
            return positional.get(idx).map(Rc::clone);
        }
        _ => return None,
    };
    named
        .iter()
        .find(|(s, _)| *s == sym)
        .map(|(_, c)| Rc::clone(c))
}

fn occ_named_keys(occ: &NodeOccurrence, kb: &KnowledgeBase) -> Vec<Symbol> {
    if let Some(tn) = occ.as_type() {
        return type_node_keys(tn, kb);
    }
    if let Some(en) = occ.as_effect_expr() {
        return effect_expr_keys(en, kb);
    }
    // WI-814: a Pattern-kind occurrence's keys, in `pattern_to_term`'s builder
    // order (the discrim walk descends in this order).
    if let Some(pat) = occ.as_pattern() {
        return pattern_named_keys(pat, occ.pattern_type_ann().is_some(), kb);
    }
    // WI-814: the reflect-WRAPPED forms' keys, from the same table `head`'s
    // `named_arity` counts — so the two cannot disagree.
    if let Some(expr) = occ.as_expr() {
        if expr_wrapped_shape(expr).is_some() {
            return wrapped_expr_keys(expr, kb);
        }
    }
    match occ.as_expr() {
        // WI-1013: the arguments' own labels, then `type_args` when the bracket
        // channel is non-empty — the same list, same order, that `occ_head` counted
        // and `try_occurrence_to_term` builds, so arity and keys cannot disagree.
        Some(Expr::Apply { named_args, type_args, .. }) => {
            let mut keys: Vec<Symbol> = named_args.iter().map(|(s, _)| *s).collect();
            if !type_args.is_empty() {
                keys.push(apply_type_args_key(kb));
            }
            keys
        }
        // WI-1045 — the keys the head counted, the symbols the value's `named_keys`
        // answers: `impl`, a tuple's `labels` and an application's `at`.
        Some(Expr::Dictionary { labels, at, .. }) => {
            let mut keys = vec![(dictionary_impl_key(kb), ())];
            if labels.is_some() {
                keys.push((dictionary_labels_key(kb).expect("a dictionary node holds labels"), ()));
            }
            if at.is_some() {
                keys.push((dictionary_at_key(kb).expect("a dictionary node holds an application"), ()));
            }
            if keys.len() > 1 {
                // In the order the value's are (`Dictionary::build_at`).
                kb.canonicalize_record_named_args(dictionary_ctor_sym(kb), &mut keys);
            }
            keys.into_iter().map(|(k, ())| k).collect()
        }
        // The canonical entity form's keys, in declaration order whatever order they
        // are written in — the order `try_occurrence_to_term` builds, and the one a
        // discrimination walk descends.
        Some(Expr::Constructor {
            name,
            pos_args,
            named_args,
            ..
        }) => match canonical_ctor_args(kb, *name, pos_args, named_args) {
            Some(slots) => slots.iter().map(|(s, _)| *s).collect(),
            None => named_args.iter().map(|(s, _)| *s).collect(),
        },
        // WI-520: `Instantiation` reads like `Constructor`.
        Some(Expr::Instantiation { named_args, .. })
        // Proposal 055 — the applied type value's keys, which is what `occ_head` counted
        // for it and what `try_occurrence_to_term` builds; all three read one list.
        | Some(Expr::TypeValue { named_args, .. }) => {
            named_args.iter().map(|(s, _)| *s).collect()
        }
        // WI-1014: a tuple literal's keys are its declared labels PLUS an `_N` per
        // positional component — the same list, in the same order, that
        // `try_occurrence_to_term` builds and `occ_head` counted. All three read
        // the two slices the same way, so arity and keys cannot disagree.
        Some(Expr::TupleLit { positional, named }) => {
            let mut keys: Vec<Symbol> = named.iter().map(|(s, _)| *s).collect();
            for i in 0..positional.len() {
                keys.push(kb.positional_label_symbol(i).unwrap_or_else(|| {
                    panic!(
                        "TupleLiteral view: positional label `{}` not interned — the \
                         KB holds a tuple-literal occurrence but never built its twin",
                        crate::intern::positional_label(i),
                    )
                }));
            }
            keys
        }
        // Every reflect-WRAPPED form returned above, from the shape table.
        _ => Vec::new(),
    }
}

// ── Type / EffectExpression view arms (WI-342) ──────────────────
//
// These read a `Value`-carried Type / EffectExpression occurrence through the
// SAME functor + named-key surface as its `Term::Fn` twin. Functor symbols are
// resolved via the (immutable) qualified-name table; field keys via the bare
// intern table — the exact symbols the `make_*` `TermId` builders used, so the
// two carriers are indistinguishable through `TermView`.
//
// Rep A (collapse): `parameterized.bindings` (a `List[TypeBinding]` of generic
// entities) is NOT exposed through the generic named-key surface in this slice
// — it is read type-specifically (`as_type`) and its carrier-faithful generic
// view is deferred to P3 (where `unify_parameterized`-on-`TermView` drives it).
//
// DEFERRED TO P3 (decided): symbol resolution here is provisional. (1) The
// `format!` + table lookup runs per view call; (2) `type_node_head` /
// `effect_expr_head` report `named_arity` from a hardcoded count while
// `type_node_keys` / `effect_expr_keys` resolve keys via `lookup_symbol` and
// `filter_map`-drop any not-yet-interned key — so on a KB where a field key was
// never interned, `head` arity and `named_keys` can disagree (a discrim walk
// would then mis-depth). Neither bites this slice: the only caller is the
// producer↔view test on a `register_prelude`d KB where every field key is
// interned. P3 replaces all of this with a KB-cached `TypeSyms` (mirroring
// `ReflectSyms` below) resolved once at prelude time — one source of truth for
// functor + field-key symbols, no per-call alloc, no silent drop — validated by
// the first live consumer.

fn type_functor_sym(kb: &KnowledgeBase, short: &str) -> Option<Symbol> {
    kb.try_resolve_symbol(&format!("anthill.prelude.TypeExtractor.{short}"))
}

fn effect_functor_sym(kb: &KnowledgeBase, short: &str) -> Option<Symbol> {
    kb.try_resolve_symbol(&format!("anthill.prelude.EffectExpression.{short}"))
}

/// A `TypeChild` as a non-borrowing [`ViewItem`]: ground → `Term`, poisoned →
/// `Node` (a cheap `Rc` clone). Neither variant borrows from `child`, so the
/// returned item is free of the caller's borrow.
pub(crate) fn type_child_view_item<'a>(child: &TypeChild) -> ViewItem<'a> {
    match child {
        TypeChild::Interned(t) => ViewItem::Term(*t),
        TypeChild::Node(rc) => ViewItem::Node(Rc::clone(rc)),
    }
}

/// The base sort symbol of a `Parameterized` carrier's `base` child. WI-361: the
/// occurrence carrier mirrors the term-backed `Fn{S, named}`, so this symbol is
/// the view-head *functor* (no `parameterized` wrapper). A parameterized base is
/// always a concrete sort `Ref(S)` (spec gate: a type param "must be a concrete
/// type, not a type constructor"); anything else is malformed → `None`.
fn parameterized_base_functor(base: &TypeChild, kb: &KnowledgeBase) -> Option<Symbol> {
    match base {
        TypeChild::Interned(t) => match kb.get_term(*t) {
            Term::Ref(s) | Term::Ident(s) => Some(*s),
            _ => None,
        },
        TypeChild::Node(_) => None,
    }
}

fn type_node_head(tn: &TypeNode, kb: &KnowledgeBase) -> ViewHead {
    // WI-20260904-02ERR: A VARIABLE HAS NO FUNCTOR — it heads as `ViewHead::Var`, exactly
    // as its interned twin `Term::Var(v)` does. This is load-bearing for the discrimination
    // tree, not cosmetic: `ViewHead::Var` is what makes a flex `Global` index and match as a
    // WILDCARD and a `Rigid` as a `DiscrimKey::RigidVar` constant edge. Falling through to
    // the functor table below would give `None => ViewHead::Opaque`, and an opaque head
    // matches nothing — a type variable would silently stop unifying.
    if let TypeNode::Var(v) = tn {
        return ViewHead::Var(*v);
    }
    // A type written through an alias heads as the type it stands for: no reader of a
    // type's structure can tell the two apart. So does a slot holding its default.
    if let Some(stands_for) = tn.stands_for() {
        return match stands_for {
            TypeChild::Interned(t) => t.head(kb),
            TypeChild::Node(n) => n.head(kb),
        };
    }
    let (functor, named_arity) = match tn {
        // Unreachable: returned above, as `Var` is.
        TypeNode::Aliased { .. } | TypeNode::Defaulted { .. } => (None, 0),
        // Unreachable: returned above. Kept so this match stays exhaustive over `TypeNode`
        // and a future arm still has to answer here.
        TypeNode::Var(_) => (None, 0),
        // WI-361: a parameterized type's occurrence carrier mirrors the term-backed
        // `Fn{S, named}` — its head functor IS the base sort and the named args ARE
        // the bindings (no `parameterized` wrapper), so `TermView` reads the carrier
        // and its term twin identically. The other forms are genuine structural
        // entities whose head functor is the form name.
        TypeNode::Parameterized { base, bindings } => {
            (parameterized_base_functor(base, kb), bindings.len())
        }
        TypeNode::Denoted { .. } => (type_functor_sym(kb, "Denoted"), 1),
        TypeNode::EffectsRows { .. } => (type_functor_sym(kb, "EffectsRows"), 1),
        // Three children — `param`/`result`/`effects` — and a fourth where the arrow records
        // its own `binders`, as its term twin does.
        TypeNode::Arrow { binders, .. } => {
            (type_functor_sym(kb, "Arrow"), 3 + usize::from(binders.is_some()))
        }
        // WI-361: one `fields` child (a `Value`-carried `List[NamedTupleElement]`),
        // matching the term form `NamedTuple(fields: List[NamedTupleElement])`.
        TypeNode::NamedTuple { .. } => (type_functor_sym(kb, "NamedTuple"), 1),
        // WI-397: the Node carrier for a compound-receiver projection reads as the
        // same `ExprCarried(value, member)` head/arity as its single-ref term twin.
        TypeNode::ExprCarried { .. } => (type_functor_sym(kb, "ExprCarried"), 2),
        // WI-1083: `binders` (a `Value`-carried `List[Term]`, read like `NamedTuple`'s
        // `fields`) and `body`. WI-20260904-50B2K part (c) added `context`, the `=>` of
        // `∀a. C a => t` — THREE children, and the arity here must move with the entity's
        // declared field list or the two spellings of one type stop reading alike.
        TypeNode::PolyType { .. } => (type_functor_sym(kb, "PolyType"), 3),
    };
    match functor {
        Some(f) => ViewHead::Functor {
            functor: f,
            pos_arity: 0,
            named_arity,
        },
        None => ViewHead::Opaque,
    }
}

fn type_node_keys(tn: &TypeNode, kb: &KnowledgeBase) -> Vec<Symbol> {
    let short_keys: &[&str] = match tn {
        // WI-20260904-02ERR: a leaf has no children, hence no named-arg keys.
        TypeNode::Var(_) => &[],
        TypeNode::Aliased { stands_for, .. } | TypeNode::Defaulted { stands_for, .. } => {
            return match stands_for {
                TypeChild::Interned(t) => t.named_keys(kb),
                TypeChild::Node(n) => n.named_keys(kb),
            };
        }
        // Bindings ARE the named args (WI-361) — the keys are the binding params,
        // which come from terms (already interned), so return them directly.
        TypeNode::Parameterized { bindings, .. } => {
            return bindings.iter().map(|(s, _)| *s).collect();
        }
        TypeNode::Denoted { .. } => &["value"],
        TypeNode::EffectsRows { .. } => &["effects_expr"],
        TypeNode::Arrow { binders: None, .. } => &["param", "result", "effects"],
        TypeNode::Arrow { binders: Some(_), .. } => &["param", "result", "effects", "binders"],
        // WI-361: the single `fields` child (the `List[TypeField]` Value).
        TypeNode::NamedTuple { .. } => &["fields"],
        TypeNode::ExprCarried { .. } => &["value", "member"],
        TypeNode::PolyType { .. } => &["binders", "context", "body"],
    };
    short_keys
        .iter()
        .filter_map(|k| kb.lookup_symbol(k))
        .collect()
}

fn type_node_named<'a>(
    tn: &'a TypeNode,
    kb: &'a KnowledgeBase,
    sym: Symbol,
) -> Option<ViewItem<'a>> {
    let key = |k: &str| kb.lookup_symbol(k);
    match tn {
        TypeNode::Aliased { stands_for, .. } | TypeNode::Defaulted { stands_for, .. } => {
            match stands_for {
                TypeChild::Interned(t) => t.named_arg(kb, sym),
                TypeChild::Node(n) => n.named_arg(kb, sym),
            }
        }
        TypeNode::Denoted { value } if Some(sym) == key("value") => {
            Some(ViewItem::Node(Rc::clone(value)))
        }
        // WI-361: the single `fields` child — the `Value`-carried `List[TypeField]`,
        // borrowed (`ViewItem::Value`) so `TermView` walks it like the term's list.
        TypeNode::NamedTuple { fields } if Some(sym) == key("fields") => {
            Some(ViewItem::Value(fields))
        }
        // Bindings ARE the named args (WI-361): resolve the child by binding param.
        TypeNode::Parameterized { bindings, .. } => bindings
            .iter()
            .find(|(s, _)| *s == sym)
            .map(|(_, c)| type_child_view_item(c)),
        TypeNode::EffectsRows { effects_expr } if Some(sym) == key("effects_expr") => {
            Some(type_child_view_item(effects_expr))
        }
        TypeNode::Arrow {
            param,
            result,
            effects,
            binders,
        } => {
            if Some(sym) == key("param") {
                Some(type_child_view_item(param))
            } else if Some(sym) == key("result") {
                Some(type_child_view_item(result))
            } else if Some(sym) == key("effects") {
                Some(type_child_view_item(effects))
            } else if Some(sym) == key("binders") {
                binders.as_ref().map(ViewItem::Value)
            } else {
                None
            }
        }
        // WI-397: `value` (receiver occurrence, a `Node`) and `member` (a ground
        // `Ref` child) — read identically to the term twin's named args, so
        // `extract_type` yields `TypeExtractor::ExprCarried { value, member }`.
        TypeNode::ExprCarried { value, member } => {
            if Some(sym) == key("value") {
                Some(type_child_view_item(value))
            } else if Some(sym) == key("member") {
                Some(type_child_view_item(member))
            } else {
                None
            }
        }
        // WI-1083: `binders` is borrowed as a `Value` (the `List[Term]`, read the way
        // `NamedTuple`'s `fields` is); `body` is an ordinary type child.
        TypeNode::PolyType {
            binders,
            context,
            body,
        } => {
            if Some(sym) == key("binders") {
                Some(ViewItem::Value(binders))
            } else if Some(sym) == key("context") {
                Some(ViewItem::Value(context))
            } else if Some(sym) == key("body") {
                Some(type_child_view_item(body))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn effect_expr_head(en: &EffectExprNode, kb: &KnowledgeBase) -> ViewHead {
    let (short, named_arity) = match en {
        EffectExprNode::Merge { .. } => ("merge", 2),
        EffectExprNode::Present { .. } => ("present", 1),
        EffectExprNode::Guarded { .. } => ("guarded", 2),
        EffectExprNode::Absent { .. } => ("absent", 1),
        EffectExprNode::Open { .. } => ("open", 1),
        EffectExprNode::EmptyRow => ("empty_row", 0),
    };
    match effect_functor_sym(kb, short) {
        Some(f) => ViewHead::Functor {
            functor: f,
            pos_arity: 0,
            named_arity,
        },
        None => ViewHead::Opaque,
    }
}

fn effect_expr_keys(en: &EffectExprNode, kb: &KnowledgeBase) -> Vec<Symbol> {
    let keys: &[&str] = match en {
        EffectExprNode::Merge { .. } => &["left", "right"],
        EffectExprNode::Present { .. } | EffectExprNode::Absent { .. } => &["label"],
        // Declared field order `guarded(label, guard)` — matches the term twin's
        // canonical named-arg order (as `merge`'s `[left, right]`).
        EffectExprNode::Guarded { .. } => &["label", "guard"],
        EffectExprNode::Open { .. } => &["tail"],
        EffectExprNode::EmptyRow => &[],
    };
    keys.iter().filter_map(|k| kb.lookup_symbol(k)).collect()
}

fn effect_expr_named<'a>(
    en: &'a EffectExprNode,
    kb: &KnowledgeBase,
    sym: Symbol,
) -> Option<ViewItem<'a>> {
    let key = |k: &str| kb.lookup_symbol(k);
    match en {
        EffectExprNode::Merge { left, right } => {
            if Some(sym) == key("left") {
                Some(type_child_view_item(left))
            } else if Some(sym) == key("right") {
                Some(type_child_view_item(right))
            } else {
                None
            }
        }
        EffectExprNode::Present { label } | EffectExprNode::Absent { label }
            if Some(sym) == key("label") =>
        {
            Some(type_child_view_item(label))
        }
        // `label` is a `TypeChild`; `guard` is the `Value`-carried `List[reflect.Term]`
        // (borrowed as `ViewItem::Value`, walked like the term's list — as NamedTuple).
        EffectExprNode::Guarded { label, guard } => {
            if Some(sym) == key("label") {
                Some(type_child_view_item(label))
            } else if Some(sym) == key("guard") {
                Some(ViewItem::Value(guard))
            } else {
                None
            }
        }
        EffectExprNode::Open { tail } if Some(sym) == key("tail") => {
            Some(type_child_view_item(tail))
        }
        _ => None,
    }
}

/// Shared `named_arg` for a Value-carried Type / EffectExpression occurrence —
/// returns a `ViewItem` (a ground child is a `Term`, a poisoned child a
/// `Node`). Returns `None` for any other kind, so Expr callers fall back to the
/// `Rc`-returning `occ_named_child`.
fn occ_type_named<'a>(
    occ: &'a NodeOccurrence,
    kb: &'a KnowledgeBase,
    sym: Symbol,
) -> Option<ViewItem<'a>> {
    if let Some(tn) = occ.as_type() {
        return type_node_named(tn, kb, sym);
    }
    if let Some(en) = occ.as_effect_expr() {
        return effect_expr_named(en, kb, sym);
    }
    None
}

/// Read-only view over a term or value, used on the target side of
/// unification. The blanket impls on `TermId` and `Value` mean callers can
/// pass either representation into `match_view` / future Value-aware
/// resolver paths.
pub trait TermView {
    fn head(&self, kb: &KnowledgeBase) -> ViewHead;
    fn pos_arg<'a>(&'a self, kb: &'a KnowledgeBase, i: usize) -> Option<ViewItem<'a>>;
    fn named_arg<'a>(&'a self, kb: &'a KnowledgeBase, sym: Symbol) -> Option<ViewItem<'a>>;

    /// The symbol keys of all named args, in canonical order. Used by the
    /// discrim tree walker to iterate named positions without needing GATs
    /// or borrow-through-trait. Allocating a `Vec` here parallels the
    /// existing SmallVec-clone that `query_node` already did on the
    /// TermId path.
    fn named_keys(&self, kb: &KnowledgeBase) -> Vec<Symbol>;

    /// Capture this view's identity as a [`BindValue`] — used when the
    /// tree's variable-edge captures the current query side. TermId-backed
    /// views produce `BindValue::Term`; Value-backed views clone into
    /// `BindValue::Value`. Called at the top level (when the query's head
    /// itself matches a tree-var) and at sub-arg var-edge captures.
    fn as_bind_value(&self) -> BindValue;

    /// WI-20260827-W1YKH — the named argument called `name`, on whatever carrier it
    /// rides, with the child handed back on ITS OWN carrier.
    ///
    /// BY LOCAL NAME, which is the whole difference from [`Self::named_arg`]: a named
    /// arg's symbol may be qualified, and a caller holding a string — a reflect
    /// accessor's `name` parameter, a `meta(…)` block's key — has no symbol to match
    /// on. Four sites open-coded this same `named_keys` → `find` → `named_arg` chain
    /// before it lived here (`term_field`, the kernel's meta readers, the reflect spine
    /// walker, `project_field`), which is three chances for the name-matching rule to
    /// drift from the other one.
    ///
    /// IT JUDGES ONLY THE FIELD, NOT THE RECEIVER. A value with no named args at all —
    /// a closure, a literal, a term of the wrong shape — answers `None` here, the same
    /// as a term that simply lacks the key. A caller that must tell those apart (only
    /// `term_field` does; the others already pin their receiver's functor) asks about
    /// the receiver separately, which keeps that judgement where its contract is
    /// written rather than buried in a shared read.
    fn named_field<'a>(&'a self, kb: &'a KnowledgeBase, name: &str) -> Option<ViewItem<'a>> {
        // The generic route: `named_keys` allocates on every impl, so a carrier that can
        // scan its own storage in place overrides this (see `impl TermView for TermId`,
        // which is what the `@[simp]` gate reads through).
        let sym = self
            .named_keys(kb)
            .into_iter()
            .find(|s| kb.local_name_of(*s) == name)?;
        self.named_arg(kb, sym)
    }

    /// The LITERAL this view denotes, on whatever carrier it rides — `None` if it
    /// denotes something else.
    ///
    /// WI-20260827-2YHZ3. Every scalar carrier already answers `ViewHead::Const`
    /// here: a hash-consed `Term::Const`, a `Value::Node` occurrence whose expr is
    /// `Expr::Const`, AND the native `Value::Int`/`Bool`/`Str`/`Float`/`BigInt`
    /// variants (see this file's `impl TermView for Value`). So a consumer that asks
    /// THIS question needs no carrier match and no conversion step ahead of it.
    /// `Int64.add` used to match `Value::Int` alone and refused a column bound by a
    /// rule-body builtin (`"Int64 and Node"`) AND one bound by a fact
    /// (`"Int64 and Term"`) — the gap was never about occurrences; the numeric
    /// surface could read neither handle.
    ///
    /// Clones the literal (`String`/`BigInt` are owned) — these are operand reads,
    /// not hot structural walks; the structural walkers key off [`Self::head`]
    /// directly. THE BORROWING VARIANT THIS USED TO ASK FOR NOW EXISTS and is
    /// `eval::builtins::str_operand_opt`: a native `Value::Str` borrows, only a handle
    /// carrier clones. Every String consumer on a path that can be hot — the `String`
    /// builtins (WI-20260827-3ZNBC) and the Console write handlers
    /// (WI-20260827-14EV6) — reads through it rather than through `literal_string`.
    ///
    /// NAMED `literal_*`, NOT `as_*`, AND THE REASON HAS CHANGED — kept because the
    /// hazard it names recurs. WI-20260827-2YHZ3 chose the stem to dodge a collision:
    /// `Value` carried inherent `as_bool` / `as_int` / `as_str` reading the NATIVE
    /// variant only, and an inherent method WINS over a trait method, so a
    /// `literal_bool` spelled `as_bool` would have resolved silently to the
    /// carrier-blind one at every `Value` call site.
    ///
    /// WI-20260827-14EV6 DELETED those three, so nothing shadows this pair any more
    /// and the stem is now free. It stays anyway, because renaming it back to `as_*`
    /// would re-open the trap for the next inherent accessor someone adds — and
    /// because the name says which question is asked: which VALUE this denotes, on
    /// whatever carrier, not which `Value` variant carries it. A caller that really
    /// wants the variant narrows explicitly (`if let Value::Str(s) = …`), which reads
    /// as the deliberate act it is. Two spellings of one question were tolerable;
    /// two spellings that answered DIFFERENTLY under the same name were not, and
    /// there is now only one.
    fn as_literal(&self, kb: &KnowledgeBase) -> Option<Literal> {
        match self.head(kb) {
            ViewHead::Const(lit) => Some(lit),
            _ => None,
        }
    }

    /// The `Bool` this view denotes, on any carrier. See [`Self::as_literal`].
    fn literal_bool(&self, kb: &KnowledgeBase) -> Option<bool> {
        match self.as_literal(kb)? {
            Literal::Bool(b) => Some(b),
            _ => None,
        }
    }

    /// The `Int64` this view denotes, on any carrier. See [`Self::as_literal`].
    fn literal_int64(&self, kb: &KnowledgeBase) -> Option<i64> {
        match self.as_literal(kb)? {
            Literal::Int(n) => Some(n),
            _ => None,
        }
    }

    /// The `Float` this view denotes, on any carrier. See [`Self::as_literal`].
    fn literal_f64(&self, kb: &KnowledgeBase) -> Option<f64> {
        match self.as_literal(kb)? {
            Literal::Float(f) => Some(f.into_inner()),
            _ => None,
        }
    }

    /// The `BigInt` this view denotes, on any carrier. See [`Self::as_literal`].
    fn literal_big_int(&self, kb: &KnowledgeBase) -> Option<num_bigint::BigInt> {
        match self.as_literal(kb)? {
            Literal::BigInt(b) => Some(b),
            _ => None,
        }
    }

    /// The `String` this view denotes, on any carrier. See [`Self::as_literal`].
    fn literal_string(&self, kb: &KnowledgeBase) -> Option<String> {
        match self.as_literal(kb)? {
            Literal::String(s) => Some(s),
            _ => None,
        }
    }

    /// The logic variable at this view's head, returning the full `Var` of
    /// *any* kind (Global / Rigid / DeBruijn) — so the discrimination-tree
    /// insert can route a flex `Global` / bound `DeBruijn` to a wildcard
    /// var-edge and a `Rigid` skolem to its `RigidVar` constant key, and the
    /// unifier / structural-equality test can compare two var heads by full
    /// `Var` identity. `None` for non-variable heads — the walk then keys on
    /// [`Self::head`]. (`head` now also surfaces every var kind as `ViewHead::Var`, so
    /// the default suffices; the `TermId` / `Value` carriers keep a direct
    /// override that reads the carrier without a `head` round-trip.)
    fn index_var(&self, kb: &KnowledgeBase) -> Option<Var> {
        match self.head(kb) {
            ViewHead::Var(var) => Some(var),
            _ => None,
        }
    }

    /// WI-1023 — does this view, or ANY structure beneath it, present
    /// [`ViewHead::Opaque`]? The view-level twin of
    /// [`GoalKey::is_opaque_free`]'s negation, for a reader that has a VALUE
    /// rather than a key: an opaque nested in a `Tuple`/`Entity` erases a
    /// difference exactly as a bare one does, so the test cannot be a head test.
    ///
    /// A reader asks THIS rather than listing carriers, and so cannot drift when a
    /// carrier gains a structural head — as `OpRef` and `Requirement` did in
    /// WI-1019, which is how the four hand-written lists WI-1023 removed got out
    /// of step in the first place.
    ///
    /// A trait method rather than a free function so a carrier that can ANSWER
    /// WITHOUT BUILDING A HEAD may say so — [`ViewHead`] owns a `Literal` by
    /// value, so `head()` clones a `String`/`BigInt` payload it is about to drop,
    /// and this runs once per σ binding per solution. [`TermIdView`] overrides it
    /// to a constant `false`.
    ///
    /// Mirrors [`crate::kb::discrim::view_is_indexable`]'s recursion — the same
    /// walk.
    fn bears_opaque(&self, kb: &KnowledgeBase) -> bool {
        match self.head(kb) {
            ViewHead::Opaque => true,
            ViewHead::Functor { pos_arity, .. } => {
                (0..pos_arity).any(|i| self.pos_arg(kb, i).map_or(false, |a| a.bears_opaque(kb)))
                    || self
                        .named_keys(kb)
                        .into_iter()
                        .any(|s| self.named_arg(kb, s).map_or(false, |a| a.bears_opaque(kb)))
            }
            // Leaves: a var, a literal, a name, `⊥`. Nothing beneath them.
            ViewHead::Var(_) | ViewHead::Const(_) | ViewHead::Ident(_) | ViewHead::Bottom => false,
        }
    }
}

/// Representation-independent structural equality between two term views.
///
/// Two views are equal iff their heads match and every child recurses equal —
/// regardless of whether either side rides as a hash-consed `TermId`, a
/// `Value`, or a `Value::Node` occurrence (children are themselves [`ViewItem`]s,
/// which are `TermView`, so the recursion is carrier-blind). This is the
/// structural primitive consumers should reach for instead of comparing
/// rendered display names: a name compare is fragile in both directions — two
/// distinct terms can render the same string, and one logical term can render
/// two ways across representations (an abstract sort's row-variable effect `E`
/// reads as `Ref(S.E)` → `"E"` in a signature but as its `SortAlias` `Var` →
/// `"?_"` once walked; see the WI-365 op-boundary effect check). Variables
/// compare by `VarId`, constants by value, functors/refs/idents by symbol plus
/// recursive children. `Opaque` heads (closures, streams, Rigid/DeBruijn vars)
/// and head-kind mismatches are conservatively unequal — there is no shared
/// structure to compare. WI-486 made this the SINGLE structural `Value` compare,
/// replacing the carrier-blind `Value::structural_eq` (which returned `false` for
/// every cross-carrier `Term`-vs-`Node`/`Entity` pair) and subsuming the
/// `Value::Node`-only `occurrence_structural_eq`.
///
/// Purely structural: it does NOT resolve a substitution or a `SortAlias`.
/// Callers that need two differently-encoded-but-equal forms to agree (e.g.
/// `Ref(S.E)` vs its alias `Var`) canonicalize first (walk through the subst),
/// then compare.
pub fn views_structurally_equal<A: TermView, B: TermView>(
    kb: &KnowledgeBase,
    a: &A,
    b: &B,
) -> bool {
    // WI-392: a rigid (Skolem) or DeBruijn var has a comparable identity (its
    // `Var`); `head` now surfaces it (no `Opaque` collapse), so two var heads
    // compare by full `Var` identity for every kind — two occurrences of the same
    // rigid effect / type parameter are the same. A rigid vs a different-flavoured
    // var or a non-var head is unequal (`Var`'s `Eq`, else the walk's `_ => false`
    // arm). `Global` vars are handled identically.
    views_equal_matching_vars(kb, a, b, &mut |va, vb| va == vb)
}

/// [`views_structurally_equal`], with `vars` deciding whether two variable heads are
/// equal: every other head compares as it does there, and a `Var` opposite a `Var` is
/// equal exactly when `vars(a's, b's)` says so. A `Var` opposite anything else is
/// unequal, whatever `vars` would say.
///
/// WI-20261126-JR3AD — for a comparison UP TO A RENAMING of some variables: an
/// override's contract clause restates the spec operation's under variables of its
/// own, and `vars` is where the renaming is read and extended (`Renaming::extended_to`
/// in `kb/typing/contract_renaming.rs`). `vars` may record what it answered; a walk that comes back
/// `false` can have consulted it on a pair before the mismatch, so a caller that
/// extends state there extends a copy and keeps it only when the whole walk is `true`.
pub fn views_equal_matching_vars<A: TermView, B: TermView, F: FnMut(&Var, &Var) -> bool>(
    kb: &KnowledgeBase,
    a: &A,
    b: &B,
    vars: &mut F,
) -> bool {
    match (a.head(kb), b.head(kb)) {
        (ViewHead::Var(va), ViewHead::Var(vb)) => vars(&va, &vb),
        (ViewHead::Const(la), ViewHead::Const(lb)) => la == lb,
        (ViewHead::Ident(sa), ViewHead::Ident(sb)) => sa == sb,
        (ViewHead::Bottom, ViewHead::Bottom) => true,
        (
            ViewHead::Functor {
                functor: fa,
                pos_arity: pa,
                named_arity: na,
            },
            ViewHead::Functor {
                functor: fb,
                pos_arity: pb,
                named_arity: nb,
            },
        ) => {
            if fa != fb || pa != pb || na != nb {
                return false;
            }
            for i in 0..pa {
                match (a.pos_arg(kb, i), b.pos_arg(kb, i)) {
                    (Some(ca), Some(cb)) if views_equal_matching_vars(kb, &ca, &cb, vars) => {}
                    _ => return false,
                }
            }
            // `named_arity` equal + every one of `a`'s keys found-and-equal in
            // `b` ⇒ identical key sets (named args are duplicate-free and in
            // canonical order, so no extra-key escape).
            for key in a.named_keys(kb) {
                match (a.named_arg(kb, key), b.named_arg(kb, key)) {
                    (Some(ca), Some(cb)) if views_equal_matching_vars(kb, &ca, &cb, vars) => {}
                    _ => return false,
                }
            }
            true
        }
        // Two OPAQUE carriers. `Opaque` says the view has no structure to walk; it
        // does NOT say the value has no identity, and reading it as the latter is
        // what made an `OpRef` unequal to ITSELF.
        //
        // WI-1019 RE-FOUNDED THIS ARM rather than retiring it. It began as a
        // stopgap for `OpRef`, whose real defect was being opaque AT ALL — that is
        // fixed at the head now, and `OpRef` never reaches here. What remains is
        // the general law for a carrier that genuinely has no shape: its equality
        // is its identity, and its KEY stays payload-free. Those two do not
        // "disagree" in any way that costs a wrong answer — the key is
        // deliberately coarser, and every consumer of it already guards
        // (`GoalKey::is_opaque_free` for fact dedup, `is_cacheable` for the query
        // cache), so an opaque carrier degrades to no-dedup instead of merging.
        //
        // Both sides must be `Value`-backed to have a value to compare: a
        // `TermId`-backed view never heads `Opaque` (`TermIdView::head` has an
        // arm for every `Term`), so this costs nothing on the term path.
        (ViewHead::Opaque, ViewHead::Opaque) => match (a.as_bind_value(), b.as_bind_value()) {
            (BindValue::Value(va), BindValue::Value(vb)) => va.opaque_carrier_eq(&vb),
            _ => false,
        },
        _ => false,
    }
}

/// A single node of a [`GoalKey`] — a kb-free structural token. `Const` carries
/// the literal value, `Open` the functor plus arities, the rest a leaf symbol/var. Derives `Hash`/`Eq`, so
/// a `Vec<StructToken>` is self-contained — no `kb` needed to compare or hash.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum StructToken {
    Open(Symbol, usize, usize),
    NamedKey(Symbol),
    Const(Literal),
    Ref(Symbol),
    Ident(Symbol),
    Var(Var),
    Bottom,
    Opaque,
}

/// A **carrier-agnostic structural fingerprint** of a goal, walked through σ
/// (WI-348). Two goals that are structurally identical after substitution —
/// regardless of carrier (`Term` / `Node` / `Entity`) — produce the same
/// `GoalKey`, because the walk reads everything through [`TermView`] (which
/// abstracts the carrier) and the tokens hold no `TermId`. So it keys the
/// resolver's answer-dedup set directly with **no materialization** to a
/// `TermId` and **no `kb` in `Hash`/`Eq`**, replacing the former
/// materialized `HashSet<TermId>` key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GoalKey(Vec<StructToken>);

impl GoalKey {
    /// One token's contribution to both predicates below: is it payload-BEARING?
    ///
    /// Only `Opaque` is not. Every other token carries what distinguishes it — a
    /// `Bottom` is a real `⊥` leaf, an `Open` its functor and both arities, a
    /// `Var` its id, a `Const` its literal — and children are walked, so two keys
    /// that differ structurally differ token-wise. An `Opaque` (a
    /// `Map`/`Cell`/`Closure`/`Stream`/`Substitution`/`FactRef`/`Relation` carrier
    /// — NOT `OpRef`, which WI-1019 gave a structural head, and this list said
    /// otherwise until WI-1023 — or one of the occurrence forms `occ_head` still
    /// declines to decompose) is payload-free and not even
    /// structurally self-comparable — `views_structurally_equal` answers `false`
    /// for it — so two genuinely distinct views differing only inside an `Opaque`
    /// child produce ONE key.
    ///
    /// One owner so [`Self::is_opaque_free`] and [`Self::is_cacheable`] cannot
    /// disagree about what "opaque" means, while each still makes a SINGLE pass —
    /// `is_cacheable` is called once per goal expansion in the SLD loop.
    fn token_bears_payload(t: &StructToken) -> bool {
        !matches!(t, StructToken::Opaque)
    }

    /// No `Opaque` leaf anywhere in the key.
    ///
    /// This is what fact-dedup needs (WI-815): dedup DROPS the duplicate, so a key
    /// two distinct heads share silently discards one of them, and `Opaque` is the
    /// one token that erases a difference. See
    /// [`KnowledgeBase::value_fact_dedup_key`], which carries the full argument.
    ///
    /// THE ONE KNOWN COUNTEREXAMPLE IS CLOSED (WI-1013): `occ_head`'s `Expr::Apply`
    /// arm used to drop `type_args`, so two calls differing only in a `[T = …]`
    /// bracket produced ONE `Opaque`-free key and this predicate answered `true` on a
    /// key that was not injective. The bracket is a child now, on both carriers.
    ///
    /// THE NAME STAYS `is_opaque_free`, and not as an oversight. It says what the
    /// function CHECKS; "is_injective" would claim a property no single predicate can
    /// establish — injectivity is a joint property of this check AND every view arm
    /// presenting its whole structure, and the WI-1013 hole is exactly what a
    /// promising name would have hidden. A view that drops a field is a defect at the
    /// view, not something to rename this after.
    ///
    /// Named for the property rather than a consumer because two consumers need
    /// different amounts of it — [`Self::is_cacheable`] additionally excludes flex
    /// vars, which fact-dedup must NOT.
    pub fn is_opaque_free(&self) -> bool {
        self.0.iter().all(Self::token_bears_payload)
    }

    /// The tokens, in walk order — for a reader that renders the structure rather than
    /// comparing it (a derived clause's content label, `KnowledgeBase::label_clause`).
    pub(crate) fn tokens(&self) -> &[StructToken] {
        &self.0
    }

    /// True when this key may safely index the resolver's per-query cache. Two
    /// conditions, both restoring exactly what the former hash-consed `TermId`
    /// cache key guaranteed:
    ///
    /// - **No unresolved flex (`Global`) var.** Its candidate substitutions are
    ///   tied to specific var-ids, so they aren't reusable. `fingerprint_into`
    ///   emits a `Var` token only for a var that didn't resolve through the
    ///   substitution; a `Rigid` skolem / `DeBruijn` binder is instead a
    ///   *constant* whose identity is baked into the key, so it stays cacheable —
    ///   mirroring [`KnowledgeBase::collect_vars`] (Global-only, DeBruijn/Rigid
    ///   ignored), the predicate the old key used.
    /// - **No `Opaque` leaf** ([`Self::token_bears_payload`]) — one may itself hide
    ///   unbound vars the fingerprint can't see, so it is not truly "ground", on
    ///   top of collapsing distinct goals. The old `TermId` key never faced this (a
    ///   `Term` can't hold an `Opaque` child); excluding it restores that immunity
    ///   locally, mirroring the opaque guards the answer-dedup sibling
    ///   [`SearchStream::is_duplicate_answer`] applies for the same reason.
    pub fn is_cacheable(&self) -> bool {
        self.0
            .iter()
            .all(|t| Self::token_bears_payload(t) && !matches!(t, StructToken::Var(Var::Global(_))))
    }
}

/// Append `view`'s structural fingerprint to `out`, resolving each `Var`
/// through `subst` (so the key is over the *reified* goal). Named args are
/// emitted in **sorted** key order — `named_keys` order differs by carrier
/// (a `Term::Fn` is sorted-by-name, an occurrence is a fixed slice), so sorting
/// is what makes a `Term` and a `Node` of the same structure agree.
fn fingerprint_into<V: TermView>(
    kb: &KnowledgeBase,
    view: &V,
    subst: &crate::kb::subst::Substitution,
    out: &mut Vec<StructToken>,
) {
    match view.head(kb) {
        // Only a flex `Global` resolves through σ; a `Rigid` skolem / `DeBruijn`
        // binder is a constant whose identity IS the fingerprint (two distinct
        // skolems must key distinct goals), so emit its `Var` token directly.
        ViewHead::Var(var @ (Var::Rigid(_) | Var::DeBruijn(_))) => out.push(StructToken::Var(var)),
        ViewHead::Var(var) => match subst.resolve_as_value(var.as_vid()) {
            None => out.push(StructToken::Var(var)),
            // Self-referential binding (a var bound to itself) — stop, mirroring
            // `walk`/`walk_view`'s guard, so a cyclic σ can't recurse unboundedly.
            Some(Value::Var(Var::Global(w))) if *w == var.as_vid() => {
                out.push(StructToken::Var(var))
            }
            Some(Value::Term { id: t, .. }) if matches!(kb.get_term(*t), Term::Var(Var::Global(w)) if *w == var.as_vid()) => {
                out.push(StructToken::Var(var))
            }
            // Resolve through σ and fingerprint the binding's own view.
            Some(bound) => {
                let bound = bound.clone();
                fingerprint_into(kb, &bound, subst, out);
            }
        },
        ViewHead::Const(lit) => out.push(StructToken::Const(lit)),
        ViewHead::Ident(s) => out.push(StructToken::Ident(s)),
        ViewHead::Bottom => out.push(StructToken::Bottom),
        ViewHead::Opaque => out.push(StructToken::Opaque),
        ViewHead::Functor {
            functor,
            pos_arity,
            named_arity,
        } => {
            out.push(StructToken::Open(functor, pos_arity, named_arity));
            for i in 0..pos_arity {
                match view.pos_arg(kb, i) {
                    Some(child) => fingerprint_into(kb, &child, subst, out),
                    // FAIL CLOSED. `Open` has just PROMISED `pos_arity` children;
                    // emitting nothing for a missing one lets `f(<missing>, X)` and
                    // `f(X, <missing>)` produce ONE key with no marker that anything
                    // was lost — a key that fails OPEN, which for a dedup consumer
                    // means silently DROPPING a fact (WI-815). `Opaque` is the token
                    // that says "something here is not represented", and it is
                    // exactly what `GoalKey::is_opaque_free` exists to see.
                    // `discrim::view_is_indexable` answers the same question the same
                    // way (`map_or(false, …)`), and `insert_walk_args` treats it as an
                    // invariant violation outright.
                    None => out.push(StructToken::Opaque),
                }
            }
            // NAMED-ARG ORDER IS NOT ALWAYS SORTABLE. Sorting is what makes a
            // `Term::Fn` and an occurrence of the same structure agree, because the
            // record builders canonicalize (`canonicalize_record_named_args`) while an
            // occurrence holds a fixed slice — but that function deliberately EXEMPTS
            // an ORDERED PRODUCT, since "a tuple's component source order IS its
            // identity" (WI-788, CLAUDE.md). `value_to_term` ran it and inherited the
            // exemption; this walk did not, so `(x: 1, y: 2)` and `(y: 2, x: 1)` —
            // two DIFFERENT tuples, distinct hash-consed terms — produced ONE key and
            // the second fact was discarded. MEASURED, and fixed here rather than in
            // the ticket that found it, because over-dedup drops a fact.
            let mut keys = view.named_keys(kb);
            // THE HEAD PROMISED `named_arity` KEYS; a view that supplies fewer has
            // dropped a child, and dropping it SILENTLY is what makes the key lossy.
            // `type_node_keys` is the live case: `type_node_head` returns a HARDCODED
            // arity per form (`Arrow` → 3, `ExprCarried` → 2) while the key list is
            // `short_keys.iter().filter_map(|k| kb.lookup_symbol(k))`, which comes up
            // short on any KB where one of those names was never interned — so two
            // `ExprCarried` types differing only in `member` would key identically,
            // with no `Opaque` to mark the loss, and LOAD-ORDER-DEPENDENTLY (the same
            // head keys differently before and after that name is interned). The
            // positional side is guarded by `pos_arg`'s `None`; this is its named twin.
            if keys.len() != named_arity {
                out.push(StructToken::Opaque);
            }
            kb.sort_named_keys_for_matching(functor, &mut keys);
            // A REPEATED LABEL DEFEATS KEY-ADDRESSED CHILDREN. `named_arg` resolves by
            // SYMBOL and returns the FIRST match, so `(d: 1, d: 2)` and `(d: 1, d: 3)`
            // both fingerprint as `d↦1, d↦1`. Distinctness is enforced at the
            // producers (WI-805/808/809), which is what keeps this unreached — but a
            // shared structural primitive must not depend on someone else's check, and
            // reading a duplicate correctly needs POSITIONAL access `TermView` does not
            // offer. So the key degrades instead: no dedup, never a collapse.
            if keys.iter().enumerate().any(|(i, k)| keys[..i].contains(k)) {
                out.push(StructToken::Opaque);
            }
            for key in keys {
                out.push(StructToken::NamedKey(key));
                match view.named_arg(kb, key) {
                    Some(child) => fingerprint_into(kb, &child, subst, out),
                    None => out.push(StructToken::Opaque),
                }
            }
        }
    }
}

/// Carrier-agnostic structural fingerprint of `view` reified through `subst`
/// (WI-348) — see [`GoalKey`].
pub fn goal_fingerprint<V: TermView>(
    kb: &KnowledgeBase,
    view: &V,
    subst: &crate::kb::subst::Substitution,
) -> GoalKey {
    // NOT pre-sized, and that is measured rather than assumed. A `with_capacity(16)`
    // was added on the reasoning that an un-sized `Vec` regrows 4→8→16→32; driving
    // it showed 16 is wrong for BOTH callers — real value-fact head keys run 25–93
    // tokens (mean ~57), so it removes one malloc from the chain rather than all of
    // them, while the resolver's short goal keys would over-allocate 512 B where an
    // un-sized `Vec` settles at 128 B. These allocations are RETAINED (a `GoalKey` is
    // a map key in `value_fact_dedup`, `seen_goals` and `query_cache`), so
    // over-allocating is the costlier error. Reverted until someone sizes it from a
    // measured distribution.
    let mut out = Vec::new();
    fingerprint_into(kb, view, subst, &mut out);
    GoalKey(out)
}

/// Wrapper so we can `impl TermView for TermIdView` without orphan-rule
/// issues on the bare `TermId` type.
#[derive(Clone, Copy, Debug)]
pub struct TermIdView(pub TermId);

impl TermView for TermIdView {
    fn head(&self, kb: &KnowledgeBase) -> ViewHead {
        match kb.get_term(self.0) {
            // A var of ANY kind surfaces its `Var`; the discrim tree decides
            // wildcard-vs-constant by the kind (Global/DeBruijn → var-edge,
            // Rigid → `RigidVar` constant key). WI-108's goal-side anti-wildcard
            // guard for a rigid is now the constant-key match itself: a rigid
            // goal var keys `RigidVar(id)`, which can't match a concrete fact.
            Term::Var(v) => ViewHead::Var(*v),
            Term::Const(lit) => ViewHead::Const(lit.clone()),
            Term::Fn {
                functor,
                pos_args,
                named_args,
            } => functor_view_head(*functor, pos_args.len(), named_args.len()),
            Term::Ref(s) => ViewHead::nullary(*s),
            Term::Ident(s) => ViewHead::Ident(*s),
            Term::Bottom => ViewHead::Bottom,
            Term::ParseAux(_) => {
                unreachable!("parse-only Term::ParseAux variant reached the KB-side TermIdView",)
            }
        }
    }

    /// A hash-consed term tree can hold NO opaque carrier: every arm of `head`
    /// above is `Var`/`Const`/`Fn`/`Ref`/`Ident`/`Bottom`, and a `Term`'s children
    /// are `TermId`s, so the recursion could only reach more of the same. Answering
    /// `false` outright skips both the walk and — the reason this override exists —
    /// the `Literal` clone `head` performs for a `Term::Const`, on a path that runs
    /// per σ binding per solution (WI-1023).
    fn bears_opaque(&self, _kb: &KnowledgeBase) -> bool {
        false
    }

    fn pos_arg<'a>(&'a self, kb: &'a KnowledgeBase, i: usize) -> Option<ViewItem<'a>> {
        match kb.get_term(self.0) {
            Term::Fn { pos_args, .. } => pos_args.get(i).copied().map(ViewItem::Term),
            _ => None,
        }
    }

    fn named_arg<'a>(&'a self, kb: &'a KnowledgeBase, sym: Symbol) -> Option<ViewItem<'a>> {
        match kb.get_term(self.0) {
            Term::Fn { named_args, .. } => named_args
                .iter()
                .find(|(s, _)| *s == sym)
                .map(|(_, t)| ViewItem::Term(*t)),
            _ => None,
        }
    }

    fn named_keys(&self, kb: &KnowledgeBase) -> Vec<Symbol> {
        match kb.get_term(self.0) {
            Term::Fn { named_args, .. } => named_args.iter().map(|(s, _)| *s).collect(),
            _ => Vec::new(),
        }
    }

    // Mirrors `impl TermView for TermId` (see the note at the top of that impl): in
    // place, no `Vec`. The two must not disagree about which does the fast thing.
    fn named_field<'a>(&'a self, kb: &'a KnowledgeBase, name: &str) -> Option<ViewItem<'a>> {
        match kb.get_term(self.0) {
            Term::Fn { named_args, .. } => named_args
                .iter()
                .find(|(s, _)| kb.local_name_of(*s) == name)
                .map(|(_, t)| ViewItem::Term(*t)),
            _ => None,
        }
    }

    fn as_bind_value(&self) -> BindValue {
        BindValue::Term(self.0)
    }

    fn index_var(&self, kb: &KnowledgeBase) -> Option<Var> {
        match kb.get_term(self.0) {
            Term::Var(v) => Some(*v),
            _ => None,
        }
    }
}

/// WI-349: a bare `TermId` is itself a `TermView` (delegating to [`TermIdView`]),
/// so the representation-neutral KB query/resolution interface (`query` /
/// `resolve`, generic over `V: TermView`) accepts a `TermId` ground pattern
/// directly — alongside a `Value` or a `Value::Node` occurrence — with no
/// term-only entry point and no caller churn. `TermView` is local and `TermId`
/// is local, so this is not an orphan-rule violation (the `TermIdView` wrapper's
/// original rationale notwithstanding); the wrapper stays for callers that hold
/// a `TermId` where a distinct view type reads better.
impl TermView for TermId {
    // Bodies mirror `TermIdView` (a `TermId` *is* a `TermIdView(self)`); inlined
    // rather than delegated because `ViewItem<'a>` would otherwise tie `'a` to a
    // borrowed temporary `TermIdView` instead of the caller's `&'a self`/`&'a kb`.
    fn head(&self, kb: &KnowledgeBase) -> ViewHead {
        match kb.get_term(*self) {
            // A var of ANY kind surfaces its `Var` (see `TermIdView::head`).
            Term::Var(v) => ViewHead::Var(*v),
            Term::Const(lit) => ViewHead::Const(lit.clone()),
            Term::Fn {
                functor,
                pos_args,
                named_args,
            } => functor_view_head(*functor, pos_args.len(), named_args.len()),
            Term::Ref(s) => ViewHead::nullary(*s),
            Term::Ident(s) => ViewHead::Ident(*s),
            Term::Bottom => ViewHead::Bottom,
            Term::ParseAux(_) => unreachable!(
                "parse-only Term::ParseAux variant reached the KB-side TermView for TermId",
            ),
        }
    }
    fn pos_arg<'a>(&'a self, kb: &'a KnowledgeBase, i: usize) -> Option<ViewItem<'a>> {
        match kb.get_term(*self) {
            Term::Fn { pos_args, .. } => pos_args.get(i).copied().map(ViewItem::Term),
            _ => None,
        }
    }
    fn named_arg<'a>(&'a self, kb: &'a KnowledgeBase, sym: Symbol) -> Option<ViewItem<'a>> {
        match kb.get_term(*self) {
            Term::Fn { named_args, .. } => named_args
                .iter()
                .find(|(s, _)| *s == sym)
                .map(|(_, t)| ViewItem::Term(*t)),
            _ => None,
        }
    }
    fn named_keys(&self, kb: &KnowledgeBase) -> Vec<Symbol> {
        match kb.get_term(*self) {
            Term::Fn { named_args, .. } => named_args.iter().map(|(s, _)| *s).collect(),
            _ => Vec::new(),
        }
    }
    // WI-20260827-W1YKH — IN PLACE, no `Vec`. The default `named_field` goes through
    // `named_keys`, which allocates on every impl; this carrier can scan its own
    // storage, and it is the one the `@[simp]` firing gate reads through
    // (`equation_is_directional_rewrite` asks twice per candidate rule, per
    // resolution). Same answer, no allocation — raised by /code-review, which measured
    // the default onto that path.
    fn named_field<'a>(&'a self, kb: &'a KnowledgeBase, name: &str) -> Option<ViewItem<'a>> {
        match kb.get_term(*self) {
            Term::Fn { named_args, .. } => named_args
                .iter()
                .find(|(s, _)| kb.local_name_of(*s) == name)
                .map(|(_, t)| ViewItem::Term(*t)),
            _ => None,
        }
    }
    fn as_bind_value(&self) -> BindValue {
        BindValue::Term(*self)
    }
    fn index_var(&self, kb: &KnowledgeBase) -> Option<Var> {
        match kb.get_term(*self) {
            Term::Var(v) => Some(*v),
            _ => None,
        }
    }
}

// ── Native-carrier structural views (WI-1019) ───────────────────
//
// `Value::OpRef` is a RESOLVED VALUE, not a handle into mutable state: two
// symbols and a dictionary. So it HAS a shape, and presenting it is what makes
// equality, `goal_fingerprint` keying, discrim indexing and unification fall out
// of the machinery every other structural form already uses — with no second
// compare path to keep in sync by hand, which is the duplication WI-486
// collapsed.
//
// THE SHAPE IS THE EQUALITY. Before this it viewed as `ViewHead::Opaque` and the
// head match had no `(Opaque, Opaque)` arm, so an `OpRef` MEASURED as not equal
// to ITSELF. WI-1014's stopgap repaired that with a bespoke
// `Value::native_carrier_eq`, which fixed equality and nothing else — the head
// stayed payload-free, so two distinct `OpRef`s still shared one fingerprint.
// A shape fixes both at once, because both read the same view.
//
// It views under its OWN DECLARED SORT (`anthill.realization.runtime.OpRef`,
// `stdlib/anthill/realization/runtime.anthill`). This is NOT a new surface: that
// sort is constructor-less and stays so, and `ViewHead` is internal machinery —
// a structural view adds no syntax and grants a user no way to match. That is
// the layer split `requirement-dictionaries.md` §2.3 draws and §2.4.1 states.
//
// THE DICTIONARY IS NO LONGER HERE, and its absence is the delivery, not a gap.
// WI-1019 gave `Value::Requirement` — an arena handle — the shape
// `Dictionary(sub₀ … subₙ₋₁, impl: S)`. WI-1045 retired the arena, so a
// dictionary IS an ordinary `Value::Entity` in exactly that shape and reads
// through the `Entity` arms below with no arm of its own. One representation, so
// there is nothing left for a second arm to present differently
// (`requirement-channel.md` §9). [`dictionary_view_syms`] survives as the one
// owner of the two NAMES.
//
// `Value::FactRef` is deliberately NOT here, and the reason is not that it is a
// "reference" — an `OpRef` is one too. It is what the reference is spelled IN: an
// `OpRef` names its target with a `Symbol`, which has a `Value` carrier and
// denotes the same operation to every reader, while a `FactRef` locates its row
// by a private slot index (`RuleId` / `RowKey`) that has no `Value` carrier and
// means nothing outside the KB that minted it. It is an identity to hold, not a
// shape to present, so it keeps a payload-free `Opaque` head and compares by that
// identity — [`Value::opaque_carrier_eq`], proposal 005.

const OPREF_QNAME: &str = "anthill.realization.runtime.OpRef";
pub(crate) const DICT_QNAME: &str = "anthill.realization.runtime.Dictionary";

/// Field keys come from the DECLARED ACCESSOR names, not from bare short names.
///
/// [`reflect_field_key`] resolves a short name through `lookup_symbol`, which
/// finds it only if something already interned it — for the reflect `Expr` forms
/// that is guaranteed, because the loader interned every key when it built the
/// occurrence's term twin. These carriers have NO term twin, so nothing
/// guarantees it; `named` in particular is spelled nowhere in the stdlib and
/// would have panicked on the first `OpRef` carrying one. A declared accessor's
/// qualified name resolves in any KB that could hold one of these values, for the
/// same reason `reflect_ctor_sym`'s do — so the key cannot fail to resolve,
/// rather than being checked and hoped for.
/// One owner for both carriers' key reads, so the head's functor and its field
/// keys cannot come to name different namespaces: `accessor` is checked to be a
/// member of `sort`, which is the invariant a rename would otherwise break
/// SILENTLY — both halves resolve, just in different places, and the view would
/// go on producing plausible heads with keys nothing ever matches.
///
/// Not `format!("{sort}.{k}")`: this runs once per named-child access on the
/// discrim / `views_structurally_equal` / `goal_fingerprint` paths, where an
/// allocation per read is pure waste (the same reason `wrapped_expr_child`
/// resolves lazily instead of through `wrapped_expr_keys`).
fn accessor_key(kb: &KnowledgeBase, sort: &str, accessor: &'static str, form: &str) -> Symbol {
    debug_assert!(
        accessor
            .strip_prefix(sort)
            .is_some_and(|rest| rest.starts_with('.')),
        "accessor `{accessor}` is not a member of `{sort}` — the head functor and \
         its field keys would resolve in different namespaces",
    );
    reflect_ctor_sym(kb, accessor, form)
}

fn opref_key(kb: &KnowledgeBase, k: &str) -> Symbol {
    let accessor = match k {
        "op" => "anthill.realization.runtime.OpRef.op",
        "dict" => "anthill.realization.runtime.OpRef.dict",
        "named" => "anthill.realization.runtime.OpRef.named",
        "spread" => "anthill.realization.runtime.OpRef.spreadLabels",
        "opreqs" => "anthill.realization.runtime.OpRef.opRequirements",
        other => unreachable!("opref_key: `{other}` is not an OpRef accessor"),
    };
    accessor_key(kb, OPREF_QNAME, accessor, "OpRef")
}

/// 077 S3b step 6a — the operation an `OpRef` names, read off the term an `OpRef` is
/// ([`opref_shape`]), which the evaluator's `Value::OpRef` views as too, so one reader serves
/// both: `Some(op)` when `functor` heads `v`, is the `OpRef` constructor, and its `op` field holds
/// a name. `None` for any other value, an `OpRef` pattern whose `op` is a variable among them.
pub(crate) fn opref_operation<V: TermView>(kb: &KnowledgeBase, v: &V, functor: Symbol) -> Option<Symbol> {
    if kb.qualified_name_of(functor) != OPREF_QNAME {
        return None;
    }
    match v.named_arg(kb, opref_key(kb, "op"))?.head(kb) {
        ViewHead::Functor {
            functor: op,
            pos_arity: 0,
            named_arity: 0,
        }
        | ViewHead::Ident(op) => Some(op),
        _ => None,
    }
}

/// WI-1040 — the `(constructor, `impl` key)` a dictionary is spelled with.
///
/// THE ONE OWNER OF BOTH NAMES, for every side: the σ producer, the eval
/// producer, [`crate::eval::dictionary::Dictionary`]'s boundary check, the
/// resolver's `impl` read, and the IR term the typer emits. Exposing the pair
/// (rather than letting each site spell `"Dictionary"` / `"impl"` itself) is what
/// makes one representation structural rather than a convention: a change to
/// either name moves every side at once.
///
/// `None` in a KB that never loaded `anthill.realization.runtime` — a producer
/// then reports that it cannot build one, which is a real state (a minimal KB),
/// not a defect to panic on.
/// The dictionary CONSTRUCTOR, for a reader that already holds one.
///
/// Panics for the same reason [`reflect_ctor_sym`] does: the occurrence exists, so
/// the KB resolved this name to build it. A producer (which may be asked in a
/// minimal KB) uses [`dictionary_view_syms`] and reports that it cannot build one.
fn dictionary_ctor_sym(kb: &KnowledgeBase) -> Symbol {
    reflect_ctor_sym(kb, DICT_QNAME, "Dictionary")
}

/// The `impl` key, same rule as [`dictionary_ctor_sym`].
fn dictionary_impl_key(kb: &KnowledgeBase) -> Symbol {
    accessor_key(
        kb,
        DICT_QNAME,
        "anthill.realization.runtime.Dictionary.impl",
        "Dictionary",
    )
}

pub(crate) fn dictionary_view_syms(kb: &KnowledgeBase) -> Option<(Symbol, Symbol)> {
    let ctor = kb.try_resolve_symbol(DICT_QNAME)?;
    let key = kb.try_resolve_symbol("anthill.realization.runtime.Dictionary.impl")?;
    Some((ctor, key))
}

/// The `labels` key of a tuple's labelled dictionary (`TypeValue`, `Fillable`, `PartialEq`)
/// ([`crate::eval::dictionary::Dictionary::build_labelled`]): the declared accessor
/// `Dictionary.labels`. `None` in a KB that never loaded it.
pub(crate) fn dictionary_labels_key(kb: &KnowledgeBase) -> Option<Symbol> {
    kb.try_resolve_symbol("anthill.realization.runtime.Dictionary.labels")
}

/// The `at` key of a dictionary whose provider provides its spec at more than one application
/// ([`crate::eval::dictionary::Dictionary::build_at`]): the declared accessor `Dictionary.at`.
/// `None` in a KB that never loaded it.
pub(crate) fn dictionary_at_key(kb: &KnowledgeBase) -> Option<Symbol> {
    kb.try_resolve_symbol("anthill.realization.runtime.Dictionary.at")
}

/// The labels a tuple's dictionary holds under its `labels` key, on any carrier: a tuple of
/// symbols, which views as `TupleLiteral(_1: a, _2: b)`. `None` for anything else.
pub(crate) fn labels_of_view<V: TermView + ?Sized>(kb: &KnowledgeBase, v: &V) -> Option<Vec<Symbol>> {
    let ViewHead::Functor {
        functor,
        pos_arity: 0,
        named_arity,
    } = v.head(kb)
    else {
        return None;
    };
    if Some(functor) != tuple_literal_functor(kb) {
        return None;
    }
    (0..named_arity)
        .map(|i| {
            let key = kb.positional_label_symbol(i)?;
            match v.named_arg(kb, key)?.head(kb) {
                ViewHead::Functor {
                    functor: label,
                    pos_arity: 0,
                    named_arity: 0,
                }
                | ViewHead::Ident(label) => Some(label),
                _ => None,
            }
        })
        .collect()
}

/// An `OpRef`'s named keys, in accessor-declaration order.
///
/// CONDITIONAL on the optional halves being present — the `Expr::Proof`
/// precedent: an absent key and a `none()` payload carry the same information, and the
/// shapes stay distinct without one, so no `Option` wrapper has to be synthesized on
/// every child read.
///
/// WHAT KEEPS THEM DISTINCT IS THE KEY SET, NOT THE ARITY, and WI-1088 had to correct
/// this sentence when it added the third optional payload. With two of them the two
/// readings coincided and the doc said "the arity difference"; with three they part
/// company — `{op, dict}`, `{op, named}` and `{op, spread}` all report `named_arity: 2`.
/// The distinction is carried by the KEY SYMBOLS: [`views_structurally_equal`] looks
/// each of `a`'s keys up on `b` BY SYMBOL, and [`goal_fingerprint`] emits a
/// `StructToken::NamedKey(sym)` before each child. Reading it as an arity claim is
/// exactly how a fourth optional payload would ship the WI-815 false-equality this doc
/// exists to prevent.
///
/// ALL THREE OPTIONAL PAYLOADS ARE HERE BECAUSE ALL THREE ARE IDENTITY. Two `OpRef`s
/// with the same `op` but different dictionaries dispatch under different requirement
/// environments; `named` records the op the call NAMED when that differs from the
/// resolved `op` (WI-857); and `spread` decides which of `A`'s components fills which
/// parameter, so two `OpRef`s to one op eta'd at `Function[A = (acc, x)]` and at
/// `Function[A = (x, acc)]` answer DIFFERENTLY from the same argument. Dropping any of
/// them would make two distinct values compare equal and share a key — a false
/// positive, and this feeds fact dedup, where merging DROPS A FACT (WI-815).
///
/// `spread` IS WI-1088's DELIVERY, and the reason WI-1087 could not take it is worth
/// keeping: the keys here ARE declared accessors (`opref_key`), so listing a fourth
/// means declaring a fourth operation on the reflect `OpRef` sort — a stdlib surface
/// decision that moves every corpus tier's fact totals, which WI-1087's acceptance held
/// fixed. Measured on this ticket's tree, the whole seven-tier corpus moved by exactly
/// **+2 facts per tier**, zero rules and zero errors — one declared operation's own
/// load facts, uniform across tiers because the declaration is in the stdlib every tier
/// loads.
///
/// THE ALTERNATIVE — establishing that the two values cannot both exist and be compared
/// — was REFUTED rather than declined: two such `OpRef`s co-exist under one KB whenever
/// one operation is eta'd at two slots that order `A`'s labels differently. WI-1088's
/// refusal does not reach them, because it relates a declared slot to a value flowing
/// INTO it and two independent slots are never so related, and
/// `views_structurally_equal` compares whatever it is handed.
/// The keys an `OpRef` presents, in a fixed order, one per half it actually carries.
///
/// WI-1091 turned an eight-arm `match` over the presence bits into this builder. The
/// arms were already at the edge of legibility at three optional halves; the op-scoped
/// channel makes four, and sixteen literal arms is a table nobody would check. The
/// order is the declaration order and stays fixed, which is what the head arity, the
/// key list and `named_arg`'s lookup all agree on.
fn opref_shape(present: OpRefHalves) -> SmallVec<[&'static str; 5]> {
    let mut keys: SmallVec<[&'static str; 5]> = SmallVec::new();
    keys.push("op");
    if present.dict {
        keys.push("dict");
    }
    if present.named {
        keys.push("named");
    }
    if present.spread {
        keys.push("spread");
    }
    if present.op_reqs {
        keys.push("opreqs");
    }
    debug_assert_keys_distinct(OPREF_QNAME, &keys);
    keys
}

/// Which optional halves an `OpRef` value carries — the one argument
/// [`opref_shape`], [`opref_head`] and the two `TermView` arms share, so a reader
/// cannot pass the bits in a different order than another reader does.
#[derive(Clone, Copy)]
struct OpRefHalves {
    dict: bool,
    named: bool,
    spread: bool,
    op_reqs: bool,
}

impl OpRefHalves {
    /// Read off the value itself, so the four bits are derived in ONE place.
    fn of(value: &Value) -> Self {
        match value {
            Value::OpRef {
                dict,
                named,
                spread_labels,
                op_reqs,
                ..
            } => Self {
                dict: dict.is_some(),
                named: named.is_some(),
                spread: spread_labels.is_some(),
                op_reqs: op_reqs.is_some(),
            },
            _ => Self {
                dict: false,
                named: false,
                spread: false,
                op_reqs: false,
            },
        }
    }
}

fn opref_head(present: OpRefHalves, kb: &KnowledgeBase) -> ViewHead {
    ViewHead::Functor {
        functor: reflect_ctor_sym(kb, OPREF_QNAME, "OpRef"),
        pos_arity: 0,
        named_arity: opref_shape(present).len(),
    }
}

impl TermView for Value {
    fn head(&self, kb: &KnowledgeBase) -> ViewHead {
        match self {
            Value::Term { id: tid, .. } => TermIdView(*tid).head(kb),
            Value::Int(n) => ViewHead::Const(Literal::Int(*n)),
            Value::BigInt(n) => ViewHead::Const(Literal::BigInt(n.clone())),
            Value::Float(f) => ViewHead::Const(Literal::Float(ordered_float::OrderedFloat(*f))),
            Value::Bool(b) => ViewHead::Const(Literal::Bool(*b)),
            Value::Str(s) => ViewHead::Const(Literal::String(s.clone())),
            Value::Unit => tuple_value_head(kb, 0, 0),
            Value::Tuple { pos, named, .. } => tuple_value_head(kb, pos.len(), named.len()),
            Value::Entity {
                functor,
                pos,
                named,
                ..
            } => functor_view_head(*functor, pos.len(), named.len()),
            // WI-276: a reflect Expr occurrence is structural — expose its Expr.
            // WI-342: Type / EffectExpr occurrences expose their functor too.
            Value::Node(occ) => occ_head(occ, kb),
            // WI-109: a value-level logic variable views the same as the
            // matching `Term::Var` (TermIdView) — a var of ANY kind surfaces its
            // `Var`, and the discrim tree keys flex `Global`/`DeBruijn` as a
            // wildcard var-edge, `Rigid` as a `RigidVar` constant.
            Value::Var(v) => ViewHead::Var(*v),
            // The whole contract of the variant: indistinguishable from its
            // `Term::Ref` twin here, so every structural consumer — matching,
            // unification, `goal_fingerprint`, discrim keys — reads one symbol
            // one way regardless of which carrier it arrived on. NOT through
            // `functor_view_head`: this IS the canonical bare-`Ref` spelling
            // that function canonicalizes a nullary application TO.
            Value::SymbolRef(s) => ViewHead::nullary(*s),
            // WI-1019 — the two RESOLVED values read structurally; see the
            // section above for why these two and not the rest.
            Value::OpRef { .. } => opref_head(OpRefHalves::of(self), kb),
            // WHAT IS STILL `Opaque`, AND WHY — a payload-free head is the right
            // answer for a carrier with no shape to present, NOT a gap. Equality
            // is carrier identity ([`Value::opaque_carrier_eq`]) and the key stays
            // deliberately coarse, which every consumer already guards on
            // (`GoalKey::is_opaque_free` for fact dedup, `is_cacheable` for the
            // query cache), so an opaque carrier degrades to no-dedup rather than
            // merging two values.
            //
            //  - `FactRef` — a row locator spelled in a private slot index with no
            //    `Value` carrier (proposal 005). An identity, not a shape.
            //  - `Cell` — content MUTATES behind the slot (`Cell.set`), so a
            //    content view would not be stable; its identity IS the slot.
            //  - `Closure` / `Stream` / `Substitution` / `Map` — arena handles
            //    whose contents are not resolved-value structure; unexamined here
            //    rather than endorsed, and WI-1019 measured only what it changed.
            //  - `Relation` — an intensional query value, not structural data (it
            //    never unifies or indexes; it is consumed only through
            //    `Relation.splitFirst`). WI-714.
            Value::Closure(_)
            | Value::Stream(_)
            | Value::Substitution(_)
            | Value::Map(_)
            | Value::Cell(_)
            | Value::Kb(_)
            | Value::FactRef(_)
            | Value::Relation { .. } => ViewHead::Opaque,
        }
    }

    fn pos_arg<'a>(&'a self, kb: &'a KnowledgeBase, i: usize) -> Option<ViewItem<'a>> {
        // Can't construct a temporary TermIdView and delegate — the
        // returned ViewItem would outlive it. Inline the TermId path.
        match self {
            Value::Term { id: tid, .. } => match kb.get_term(*tid) {
                Term::Fn { pos_args, .. } => pos_args.get(i).copied().map(ViewItem::Term),
                _ => None,
            },
            Value::Entity { pos, .. } => pos.get(i).map(ViewItem::Value),
            Value::Node(occ) => occ_view_pos_arg(occ, kb, i),
            _ => None,
        }
    }

    fn named_arg<'a>(&'a self, kb: &'a KnowledgeBase, sym: Symbol) -> Option<ViewItem<'a>> {
        match self {
            Value::Term { id: tid, .. } => match kb.get_term(*tid) {
                Term::Fn { named_args, .. } => named_args
                    .iter()
                    .find(|(s, _)| *s == sym)
                    .map(|(_, t)| ViewItem::Term(*t)),
                _ => None,
            },
            Value::Tuple { pos, named } => {
                if let Some((_, v)) = named.iter().find(|(s, _)| *s == sym) {
                    return Some(ViewItem::Value(v));
                }
                let idx = crate::intern::positional_label_index(kb.local_name_of(sym))?;
                pos.get(idx).map(ViewItem::Value)
            }
            Value::Entity { named, .. } => named
                .iter()
                .find(|(s, _)| *s == sym)
                .map(|(_, v)| ViewItem::Value(v)),
            // WI-342: a Type/EffectExpr child may be ground (`Term`) — handle
            // both via `occ_type_named`; fall back to the Expr `Rc` reader.
            Value::Node(occ) => occ_view_named_arg(occ, kb, sym),
            // WI-1019 — resolved by NAME against the same shape `named_keys`
            // lists, so a key the head counted always has a child and no other
            // key does. The `Some` unwraps below cannot fire: `opref_shape`
            // emits `dict`/`named`/`spread` only when that half is present.
            Value::OpRef {
                op,
                dict,
                named,
                spread_labels,
                op_reqs,
            } => {
                let keys = opref_shape(OpRefHalves::of(self));
                let idx = keys.iter().position(|k| opref_key(kb, k) == sym)?;
                Some(ViewItem::Owned(match keys[idx] {
                    "op" => Value::SymbolRef(*op),
                    "dict" => dict
                        .as_ref()
                        .expect("opref_shape listed `dict` without one")
                        .as_value()
                        .clone(),
                    "named" => {
                        Value::SymbolRef(named.expect("opref_shape listed `named` without one"))
                    }
                    // WI-1088: the labels as a POSITIONAL TUPLE of symbols, which is
                    // what makes ORDER the identity it has to be — `(acc, x)` and
                    // `(x, acc)` are two tuples, not one set. The anthill accessor
                    // renders the same field as a `List` instead
                    // (`builtins::opref_spread_labels` says why the two spellings are
                    // not two representations); a `cons` chain HERE would be an
                    // allocation per child read on the equality / `goal_fingerprint` /
                    // discrim path this view exists to serve.
                    "spread" => Value::Tuple {
                        pos: spread_labels
                            .as_ref()
                            .expect("opref_shape listed `spread` without one")
                            .iter()
                            .copied()
                            .map(Value::SymbolRef)
                            .collect(),
                        named: Vec::new().into(),
                    },
                    // WI-1091: the op-scoped slots as a POSITIONAL tuple too, and for
                    // the same reason — these are CHAIN-ORDER slots, so position IS
                    // which requirement each one answers. An UNFILLED slot views as
                    // `Unit`, which keeps two `OpRef`s that filled different slots
                    // distinguishable; collapsing absences would merge them, and this
                    // view feeds fact dedup, where merging drops a fact (WI-815).
                    "opreqs" => Value::Tuple {
                        pos: op_reqs
                            .as_ref()
                            .expect("opref_shape listed `opreqs` without one")
                            .iter()
                            .map(|slot| match slot {
                                Some(d) => d.as_value().clone(),
                                None => Value::Unit,
                            })
                            .collect(),
                        named: Vec::new().into(),
                    },
                    other => unreachable!("opref named_arg: no arm for key `{other}`"),
                }))
            }
            _ => None,
        }
    }

    fn named_keys(&self, kb: &KnowledgeBase) -> Vec<Symbol> {
        match self {
            Value::Term { id: tid, .. } => match kb.get_term(*tid) {
                Term::Fn { named_args, .. } => named_args.iter().map(|(s, _)| *s).collect(),
                _ => Vec::new(),
            },
            // Positional first: eval keeps a leading run of `_N`-labelled components
            // positional and the rest named (`classify_ctor_arg`), so this is the order
            // they were written in, the order the rule's term holds them in.
            Value::Tuple { pos, named } => {
                let mut keys: Vec<Symbol> =
                    (0..pos.len()).map(|i| tuple_positional_key(kb, i)).collect();
                keys.extend(named.iter().map(|(s, _)| *s));
                keys
            }
            Value::Entity { named, .. } => named.iter().map(|(s, _)| *s).collect(),
            Value::Node(occ) => occ_view_named_keys(occ, kb),
            // WI-1019 — the SAME shape the head counted and `named_arg` resolves
            // against, so head arity, keys and children cannot drift apart (the
            // WI-814 discipline).
            Value::OpRef { .. } => opref_shape(OpRefHalves::of(self))
                .iter()
                .map(|k| opref_key(kb, k))
                .collect(),
            _ => Vec::new(),
        }
    }

    fn as_bind_value(&self) -> BindValue {
        match self {
            Value::Term { id: tid, .. } => BindValue::Term(*tid),
            // Through the shared owner, so a SPLICED occurrence binds the value it
            // carries rather than the wrapper — the same answer the
            // `Rc<NodeOccurrence>` carrier gives. The catch-all below would clone
            // `Value::Node(occ)` verbatim, which for every other occurrence IS the
            // right answer and is what this arm still produces.
            Value::Node(occ) => occ_view_bind_value(occ),
            // Everything else clones cheaply (Rc), preserving carrier identity.
            other => BindValue::Value(other.clone()),
        }
    }

    fn index_var(&self, kb: &KnowledgeBase) -> Option<Var> {
        match self {
            Value::Term { id: tid, .. } => match kb.get_term(*tid) {
                Term::Var(v) => Some(*v),
                _ => None,
            },
            Value::Var(v) => Some(*v),
            // An occurrence head surfaces a var of ANY kind (Global / Rigid /
            // DeBruijn) as a var-edge — same form as the `Term` / `Value::Var`
            // arms above and `TermIdView` (WI-373). A stored value rule head's
            // De Bruijn binder thus indexes like a term head's, instead of
            // collapsing to `Opaque` and panicking at insert.
            Value::Node(occ) => occ_view_index_var(occ, kb),
            _ => None,
        }
    }
}

/// WI-277: an occurrence is itself a first-class match target. Implementing
/// `TermView` directly on `Rc<NodeOccurrence>` keeps the typer-phase rewrite
/// loop `Rc<NodeOccurrence> → Rc<NodeOccurrence>` — `match_view(lhs, &occ)`
/// reads the occurrence in place, the rebuilt result is the next `Rc` — with
/// no `Value::Node` wrap/unwrap between match and rebuild on each iteration.
/// (`Value::Node` still appears *inside* the substitution as a bound child,
/// which is intrinsic and a single `Rc` bump.) Reuses the `occ_*` helpers.
/// WI-714: if `occ` is a `Spliced(value)` leaf, the carried `Value` — which
/// itself implements [`TermView`] — is the structural view. The occurrence-child
/// helpers (`occ_pos_child`, …) return *occurrence* children, and a `Spliced`
/// leaf has none, so the occurrence `TermView` impl delegates to the value here
/// (the head delegates in `occ_head`). Symmetric to `Value::Node`'s delegation
/// to its occurrence — the two carriers view through to whatever they carry.
fn spliced_value(occ: &NodeOccurrence) -> Option<&Value> {
    match occ.as_expr() {
        Some(Expr::Spliced(v)) => Some(v),
        _ => None,
    }
}

// THE SPLICED DELEGATION BELONGS TO THE OCCURRENCE, NOT TO ONE IMPL OF IT.
//
// An occurrence is read through THREE `TermView` impls — `Rc<NodeOccurrence>`
// directly, `Value::Node(occ)`, and `ViewItem::Node(occ)` — and each used to reach
// the `occ_*` child helpers on its own. Only `Rc<NodeOccurrence>` remembered to
// check `spliced_value` first, so ONE occurrence answered DIFFERENTLY depending on
// which carrier reached it: `occ_head` announced the carried value's functor and
// arity (it delegates internally), while the other two carriers then supplied NO
// children for it. MEASURED: through `Rc<NodeOccurrence>` two spliced occurrences
// carrying `g(1)` and `g(2)` key as `[Open(g,1,0), Const(1)]` / `[Open(g,1,0),
// Const(2)]`; through `Value::Node` both keyed as `[Open(g,1,0)]` — identical, and
// (before the arity guard) usable.
//
// That is a WI-425 cross-carrier miss — a WRONG ANSWER, not a precision loss — and
// WI-815 made it load-bearing by keying fact dedup on the same walk. The repair is
// altitude, not another `if`: these four helpers own the check, and every impl
// calls them, so a carrier CANNOT forget. `head` needs no twin because `occ_head`
// already delegates inside itself, which is exactly why the asymmetry was invisible.
//
// WI-1099 — THERE IS NOW A FOURTH READER, `ReflectedExpr`, and it joins by calling
// these same helpers rather than by growing its own reading. It reads an occurrence
// through the reflect lens, which for every form but `Expr::Const` IS the plain
// reading; routing it here is what keeps that true as the helpers change. Its one
// departure, `as_bind_value`, is stated at its site.

fn occ_view_pos_arg<'a>(
    occ: &'a Rc<NodeOccurrence>,
    kb: &'a KnowledgeBase,
    i: usize,
) -> Option<ViewItem<'a>> {
    if let Some(inner) = quoted_name_inner(occ, kb) {
        return occ_view_pos_arg(inner, kb, i);
    }
    if let Some(v) = spliced_value(occ) {
        return v.pos_arg(kb, i);
    }
    // A type written through an alias has the children of the type it stands for — here
    // as in the head, the keys and the named children, so the head never announces a
    // child this does not supply.
    if let Some(stands_for) = occ.as_type().and_then(TypeNode::stands_for) {
        return match stands_for {
            TypeChild::Interned(t) => t.pos_arg(kb, i),
            TypeChild::Node(n) => n.pos_arg(kb, i),
        };
    }
    occ_pos_child(occ, kb, i).map(ViewItem::Node)
}

fn occ_view_named_arg<'a>(
    occ: &'a Rc<NodeOccurrence>,
    kb: &'a KnowledgeBase,
    sym: Symbol,
) -> Option<ViewItem<'a>> {
    if let Some(inner) = quoted_name_inner(occ, kb) {
        return occ_view_named_arg(inner, kb, sym);
    }
    if let Some(v) = spliced_value(occ) {
        return v.named_arg(kb, sym);
    }
    // WI-1045 — a dictionary node's `impl` child is a SYMBOL, so it cannot ride
    // the `Rc<NodeOccurrence>` channel `occ_named_child` returns. Answered as an
    // owned `Value::SymbolRef`, which views as `ViewHead::Ref` — the same head the
    // term twin's `Term::Ref(impl)` child gives.
    if let Some(Expr::Dictionary { impl_sort, labels, at, .. }) = occ.as_expr() {
        if dictionary_impl_key(kb) == sym {
            return Some(ViewItem::Owned(Value::SymbolRef(*impl_sort)));
        }
        if let Some(at) = at.filter(|_| dictionary_at_key(kb) == Some(sym)) {
            return Some(ViewItem::Term(at));
        }
        return labels
            .as_ref()
            .filter(|_| dictionary_labels_key(kb) == Some(sym))
            .map(|labels| ViewItem::Owned(crate::eval::dictionary::labels_value(labels)));
    }
    occ_type_named(occ, kb, sym).or_else(|| occ_named_child(occ, kb, sym).map(ViewItem::Node))
}

fn occ_view_named_keys(occ: &Rc<NodeOccurrence>, kb: &KnowledgeBase) -> Vec<Symbol> {
    if let Some(inner) = quoted_name_inner(occ, kb) {
        return occ_view_named_keys(inner, kb);
    }
    if let Some(v) = spliced_value(occ) {
        return v.named_keys(kb);
    }
    occ_named_keys(occ, kb)
}

fn occ_view_bind_value(occ: &Rc<NodeOccurrence>) -> BindValue {
    if let Some(v) = spliced_value(occ) {
        return v.as_bind_value();
    }
    BindValue::Value(Value::Node(Rc::clone(occ)))
}

fn occ_view_index_var(occ: &Rc<NodeOccurrence>, kb: &KnowledgeBase) -> Option<Var> {
    if let Some(v) = spliced_value(occ) {
        return v.index_var(kb);
    }
    // An alias of a type parameter is indexed as that parameter's variable is.
    if let Some(stands_for) = occ.as_type().and_then(TypeNode::stands_for) {
        return match stands_for {
            TypeChild::Interned(t) => t.index_var(kb),
            TypeChild::Node(n) => n.index_var(kb),
        };
    }
    occ_index_var(occ)
}

impl TermView for Rc<NodeOccurrence> {
    fn head(&self, kb: &KnowledgeBase) -> ViewHead {
        occ_head(self, kb)
    }

    fn pos_arg<'a>(&'a self, kb: &'a KnowledgeBase, i: usize) -> Option<ViewItem<'a>> {
        occ_view_pos_arg(self, kb, i)
    }

    fn named_arg<'a>(&'a self, kb: &'a KnowledgeBase, sym: Symbol) -> Option<ViewItem<'a>> {
        occ_view_named_arg(self, kb, sym)
    }

    fn named_keys(&self, kb: &KnowledgeBase) -> Vec<Symbol> {
        occ_view_named_keys(self, kb)
    }

    fn as_bind_value(&self) -> BindValue {
        occ_view_bind_value(self)
    }

    /// Override the `Global`-only default: an occurrence keys a stored-pattern
    /// var of any kind (Global / Rigid / DeBruijn) as a var-edge, like the
    /// `TermId` carrier (WI-373).
    fn index_var(&self, kb: &KnowledgeBase) -> Option<Var> {
        occ_view_index_var(self, kb)
    }
}

// EVERY ARM BELOW PAIRS `Value` WITH `Owned` (WI-1019). The two differ only in
// who holds the `Value` — a borrowed child lives in the parent, an owned one was
// computed by the read — and nothing downstream may be able to tell them apart:
// splitting their behaviour would be a cross-carrier disagreement of exactly the
// kind WI-425 calls a wrong answer, on a value whose carrier is an accident of
// how its parent stores it.
impl TermView for ViewItem<'_> {
    fn head(&self, kb: &KnowledgeBase) -> ViewHead {
        match self {
            ViewItem::Term(t) => TermIdView(*t).head(kb),
            ViewItem::Value(v) => (**v).head(kb),
            ViewItem::Owned(v) => v.head(kb),
            ViewItem::Node(occ) => occ_head(occ, kb),
        }
    }

    fn pos_arg<'a>(&'a self, kb: &'a KnowledgeBase, i: usize) -> Option<ViewItem<'a>> {
        match self {
            ViewItem::Term(t) => match kb.get_term(*t) {
                Term::Fn { pos_args, .. } => pos_args.get(i).copied().map(ViewItem::Term),
                _ => None,
            },
            ViewItem::Value(v) => (*v).pos_arg(kb, i),
            ViewItem::Owned(v) => v.pos_arg(kb, i),
            ViewItem::Node(occ) => occ_view_pos_arg(occ, kb, i),
        }
    }

    fn named_arg<'a>(&'a self, kb: &'a KnowledgeBase, sym: Symbol) -> Option<ViewItem<'a>> {
        match self {
            ViewItem::Term(t) => match kb.get_term(*t) {
                Term::Fn { named_args, .. } => named_args
                    .iter()
                    .find(|(s, _)| *s == sym)
                    .map(|(_, t)| ViewItem::Term(*t)),
                _ => None,
            },
            ViewItem::Value(v) => (*v).named_arg(kb, sym),
            ViewItem::Owned(v) => v.named_arg(kb, sym),
            ViewItem::Node(occ) => occ_view_named_arg(occ, kb, sym),
        }
    }

    fn named_field<'a>(&'a self, kb: &'a KnowledgeBase, name: &str) -> Option<ViewItem<'a>> {
        // Delegate, so a `ViewItem::Term` gets `TermId`'s in-place scan instead of the
        // allocating default — the same reason every other method here delegates.
        match self {
            ViewItem::Term(t) => t.named_field(kb, name),
            ViewItem::Value(v) => v.named_field(kb, name),
            ViewItem::Node(occ) => occ.named_field(kb, name),
            ViewItem::Owned(v) => v.named_field(kb, name),
        }
    }

    fn named_keys(&self, kb: &KnowledgeBase) -> Vec<Symbol> {
        match self {
            ViewItem::Term(t) => match kb.get_term(*t) {
                Term::Fn { named_args, .. } => named_args.iter().map(|(s, _)| *s).collect(),
                _ => Vec::new(),
            },
            ViewItem::Value(v) => (*v).named_keys(kb),
            ViewItem::Owned(v) => v.named_keys(kb),
            ViewItem::Node(occ) => occ_view_named_keys(occ, kb),
        }
    }

    fn as_bind_value(&self) -> BindValue {
        match self {
            ViewItem::Term(t) => BindValue::Term(*t),
            ViewItem::Value(v) => BindValue::Value((*v).clone()),
            ViewItem::Owned(v) => v.as_bind_value(),
            ViewItem::Node(occ) => occ_view_bind_value(occ),
        }
    }

    fn index_var(&self, kb: &KnowledgeBase) -> Option<Var> {
        match self {
            ViewItem::Term(t) => match kb.get_term(*t) {
                Term::Var(v) => Some(*v),
                _ => None,
            },
            ViewItem::Value(v) => (*v).index_var(kb),
            ViewItem::Owned(v) => v.index_var(kb),
            // An occurrence surfaces a var of any kind as a var-edge — see
            // `occ_index_var` / `Value::index_var` (WI-373).
            ViewItem::Node(occ) => occ_view_index_var(occ, kb),
        }
    }
}

// ── Reflect lens over an occurrence (WI-297) ────────────────────
//
// The plain `Rc<NodeOccurrence>` view (above) reads an occurrence in its
// *goal* shape — `Expr::Const(42)` → the literal `42`, `Expr::Apply{foo}` →
// `foo(...)`. The typing relation, however, matches expression structure as
// *reflect data*: `int_lit(value: ?)`, `apply(fn: ?f, args: ?Args)`, … . The
// `occurrence_term` builtin bridges the two by *showing* the same occurrence
// through this reflect lens — no hash-consed term is built and no subtree is
// copied: a leaf's payload child is the occurrence itself (read in its plain
// shape), compound children are the existing child occurrences, and only the
// head label is supplied by the lens.

/// Reflect-`Expr` constructor symbols the [`ReflectedExpr`] lens reports as
/// functors, resolved once from the KB. `None` when reflect isn't loaded (the
/// lens then reads `Opaque`, so nothing matches — fail-soft, not a panic).
#[derive(Clone, Copy, Default, Debug)]
pub struct ReflectSyms {
    pub int_lit: Option<Symbol>,
    pub bigint_lit: Option<Symbol>,
    pub float_lit: Option<Symbol>,
    pub string_lit: Option<Symbol>,
    pub bool_lit: Option<Symbol>,
    /// Field key `value` (the single named arg of every `*_lit` entity).
    pub value: Option<Symbol>,
}

impl ReflectSyms {
    /// Resolve the reflect symbols the lens needs. Qualified entity names go
    /// through `try_resolve_symbol` (already interned by the stdlib load);
    /// the bare field key `value` is interned so it matches the key the
    /// loader stored on the rule pattern.
    pub fn resolve(kb: &mut KnowledgeBase) -> Self {
        Self {
            int_lit: kb.try_resolve_symbol("anthill.reflect.Expr.int_lit"),
            bigint_lit: kb.try_resolve_symbol("anthill.reflect.Expr.bigint_lit"),
            float_lit: kb.try_resolve_symbol("anthill.reflect.Expr.float_lit"),
            string_lit: kb.try_resolve_symbol("anthill.reflect.Expr.string_lit"),
            bool_lit: kb.try_resolve_symbol("anthill.reflect.Expr.bool_lit"),
            value: Some(kb.intern("value")),
        }
    }
}

/// Reflect-shape `TermView` over a `NodeOccurrence` (WI-297). See the module
/// note above.
///
/// THE LENS DIVERGES FROM THE PLAIN VIEW IN EXACTLY ONE FORM AT ITS ROOT —
/// `Expr::Const`, which reads as the bare literal `42` plainly and as
/// `int_lit(value: 42)` here. Every other form DELEGATES, and must: the plain
/// view is already the
/// occurrence's `occurrence_to_term` TERM TWIN, arm for arm and by explicit
/// design — `var_ref`/`lambda_expr`/`if_expr`/`let_expr`/`match_expr`/`dot_apply`
/// through `wrapped_expr_head` (WI-814), `ListLiteral`/`SetLiteral`/`TupleLiteral`
/// through the collection-literal arms (WI-683/WI-1014), applications and
/// constructors through `functor_view_head` (WI-520). Presenting `Opaque` for
/// those instead is the WI-425 cross-carrier miss in its plainest form: a pattern
/// the reifier WOULD produce for an occurrence could not be matched against that
/// same occurrence, so `occurrence_term` answered for literals and refused
/// everything else.
///
/// WI-1099 measured that refusal: `occurrence_term(?e, ListLiteral(?a, ?b))` over
/// a list-literal occurrence failed, as did `cons(head: ?h, tail: ?t)` over a
/// `cons` one — not because of the list-literal surface mark this ticket added,
/// but because NO compound form was reflected at all. The delegation is what makes
/// the twin reachable from a rule body; the mark (parse/ir.rs) is what keeps a
/// written `ListLiteral(?a, ?b)` PATTERN from lowering to a `cons` spine before it
/// gets here. Both are needed, and neither substitutes for the other.
///
/// The literal wrap stays the lens's own because the twin of a `Const` is the
/// bare `Term::Const` (`try_occurrence_to_term`) — the reflect READING adds the
/// `*_lit` head, which is what `typing_pass_spec.anthill`'s synth rules match.
///
/// AT THE ROOT ONLY, and deliberately. `pos_arg`/`named_arg` hand a child back as
/// `ViewItem::Node(child)`, which is read through the PLAIN view — so a literal
/// child matches as `7`, not as `int_lit(value: 7)`. That is the shipped idiom:
/// descend with `sub_occurrences` and reflect each child with its own
/// `occurrence_term` (`typing_test.rs`'s `wi297_..._sub_occurrences` row does
/// exactly that). Making the wrap recursive would mean a `ViewItem` variant
/// carrying this lens; nothing asks for one today. DRIVEN by
/// `wi1099_list_literal_twin_test::the_literal_wrapper_is_still_the_lenss_own`,
/// so the boundary is a row and not a claim.
///
/// `as_bind_value` IS THE ONE READ THAT DOES NOT DELEGATE, also deliberately: the
/// builtin's contract is that `occurrence_term(?e, ?t)` binds `?t` to the
/// OCCURRENCE, identity preserved (see `builtin_occurrence_term`). Delegating
/// would hand a spliced occurrence's carried `BindValue::Term(id)` instead and
/// trade that identity away — a different question from "what shape does this
/// match as", which is what the four reads above answer.
pub struct ReflectedExpr {
    occ: Rc<NodeOccurrence>,
    syms: ReflectSyms,
}

impl ReflectedExpr {
    pub fn new(occ: Rc<NodeOccurrence>, syms: ReflectSyms) -> Self {
        Self { occ, syms }
    }

    /// The reflect functor for a literal payload (e.g. `Int` → `int_lit`).
    fn lit_functor(&self, lit: &Literal) -> Option<Symbol> {
        match lit {
            Literal::Int(_) => self.syms.int_lit,
            Literal::BigInt(_) => self.syms.bigint_lit,
            Literal::Float(_) => self.syms.float_lit,
            Literal::String(_) => self.syms.string_lit,
            Literal::Bool(_) => self.syms.bool_lit,
        }
    }
}

impl TermView for ReflectedExpr {
    fn head(&self, kb: &KnowledgeBase) -> ViewHead {
        match self.occ.as_expr() {
            // A literal reflects as `*_lit(value: <the literal>)` — one named
            // arg, no positionals.
            Some(Expr::Const(lit)) => match self.lit_functor(lit) {
                Some(f) => ViewHead::Functor {
                    functor: f,
                    pos_arity: 0,
                    named_arity: 1,
                },
                None => ViewHead::Opaque,
            },
            _ => occ_head(&self.occ, kb),
        }
    }

    fn pos_arg<'a>(&'a self, kb: &'a KnowledgeBase, i: usize) -> Option<ViewItem<'a>> {
        match self.occ.as_expr() {
            // A reflect literal entity has named fields only.
            Some(Expr::Const(_)) => None,
            _ => occ_view_pos_arg(&self.occ, kb, i),
        }
    }

    fn named_arg<'a>(&'a self, kb: &'a KnowledgeBase, sym: Symbol) -> Option<ViewItem<'a>> {
        match self.occ.as_expr() {
            // `value` is the occurrence itself, read in its plain `Const`
            // shape — no new term, no copy.
            Some(Expr::Const(_)) => {
                (Some(sym) == self.syms.value).then(|| ViewItem::Node(Rc::clone(&self.occ)))
            }
            _ => occ_view_named_arg(&self.occ, kb, sym),
        }
    }

    fn named_keys(&self, kb: &KnowledgeBase) -> Vec<Symbol> {
        match self.occ.as_expr() {
            Some(Expr::Const(_)) => self.syms.value.into_iter().collect(),
            _ => occ_view_named_keys(&self.occ, kb),
        }
    }

    /// Delegated for the same reason as the child reads: the plain view
    /// overrides this so an occurrence keys a stored-pattern var of ANY kind as
    /// a var-edge (WI-373), and a lens that answered the trait default instead
    /// would key one carrier's var differently from the other's.
    fn index_var(&self, kb: &KnowledgeBase) -> Option<Var> {
        match self.occ.as_expr() {
            Some(Expr::Const(_)) => None,
            _ => occ_view_index_var(&self.occ, kb),
        }
    }

    fn as_bind_value(&self) -> BindValue {
        // If the whole reflected term binds a var (`occurrence_term(?e, ?t)`),
        // bind the occurrence itself — identity preserved.
        BindValue::Value(Value::Node(Rc::clone(&self.occ)))
    }
}

#[cfg(test)]
mod nullary_head_tests {
    //! WI-436 / WI-511, REWRITTEN BY WI-20260902-CZJ2N — a nullary application and its
    //! bare spelling are ONE TERM and ONE HEAD, for every symbol WITHOUT a type reading.
    //!
    //! WI-436 read a 0-ary CONSTRUCTOR as a separate `ViewHead::Ref` and left every
    //! other nullary functor with a `Functor` head, so `Ref(c)` and `Fn{c}` were one
    //! representation only when `is_constructor_symbol(c)`. This module used to assert
    //! that split — its second row was called `nullary_non_constructor_stays_functor_-
    //! and_distinct_from_ref` and passed. CZJ2N removes the split at the STORE
    //! (`KnowledgeBase::nullary_canon`) and the second HEAD here
    //! (`functor_view_head`), so that row now asserts the opposite.
    //!
    //! THE LINE THAT REMAINED was type-hood: a symbol carrying `SymbolKind::Sort` kept
    //! BOTH spellings, `Ref(S)` the dispatch WILDCARD and a nullary `Fn{S}` the concrete
    //! spec identity (§8.3 / WI-391). WI-20260902-JB6RS removed it — the wildcard is read
    //! off the role (WI-20260829-7QVD5) — and the third row now pins the one term.
    use super::*;
    use crate::intern::SymbolKind;
    use crate::span::{SourceId, SourceSpan};
    use smallvec::SmallVec;
    use std::rc::Rc;

    fn dummy_span() -> SourceSpan {
        SourceSpan::new(SourceId::from_raw(0), 0, 0)
    }

    /// A KB with `red` registered as a constructor of sort `Color`, a plain
    /// non-constructor `plain`, and a SORT-kinded `Shape`. Three inputs to the two
    /// gates this change is about — WI-511's `is_constructor_symbol` and CZJ2N's
    /// `has_kind(Sort)` — so no row can pass by the fixture being homogeneous.
    fn kb_with_symbols() -> (KnowledgeBase, Symbol, Symbol, Symbol) {
        let mut kb = KnowledgeBase::new();
        let red = kb.intern("Color.red");
        let color = kb.intern("Color");
        let red_entity = kb.alloc(Term::Fn {
            functor: red,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        let color_t = kb.alloc(Term::Ref(color));
        kb.register_entity_of(red_entity, color_t);
        assert!(kb.is_constructor_symbol(red));
        // DEFINED, not merely interned: `SymbolKind::Sort` only sticks to a RESOLVED
        // symbol (`SymbolTable::add_kind`), so a fixture built with `intern` alone
        // cannot vary the gate this module is about.
        let global = kb.global_scope();
        let plain = kb.define_symbol("plain", "plain", SymbolKind::Goal, global);
        assert!(!kb.is_constructor_symbol(plain));
        assert!(!kb.has_kind(plain, SymbolKind::Sort));
        let shape = kb.define_symbol("Shape", "Shape", SymbolKind::Sort, global);
        assert!(kb.has_kind(shape, SymbolKind::Sort));
        assert!(!kb.is_constructor_symbol(shape));
        (kb, red, plain, shape)
    }

    /// The CONSTRUCTOR row — WI-436's, unchanged in verdict and kept as the CONTROL:
    /// it passes with CZJ2N backed out, which is what says the next row's axis is the
    /// gate and not the view layer as a whole.
    #[test]
    fn a_nullary_constructor_reads_as_one_head_across_carriers() {
        let (mut kb, red, _, _) = kb_with_symbols();

        let bare_ref = kb.alloc(Term::Ref(red));
        let nullary_fn = kb.alloc(Term::Fn {
            functor: red,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        let entity_val = Value::Entity {
            functor: red,
            pos: Rc::from(Vec::<Value>::new()),
            named: Rc::from(Vec::<(Symbol, Value)>::new()),
        };
        let ctor_occ = Value::Node(NodeOccurrence::new_expr(
            Expr::Constructor {
                name: red,
                pos_args: Vec::new(),
                named_args: Vec::new(),
                from_projection: false,
                recv_type: None,
                type_args: Vec::new(),
            },
            dummy_span(),
            None,
        ));

        assert_eq!(bare_ref, nullary_fn, "one storage form");
        for h in [
            bare_ref.head(&kb),
            nullary_fn.head(&kb),
            entity_val.head(&kb),
            ctor_occ.head(&kb),
        ] {
            assert!(matches!(
                h,
                ViewHead::Functor { functor: s, pos_arity: 0, named_arity: 0 } if s == red
            ));
            assert_eq!(h.functor_sym(), Some(red));
        }

        assert!(views_structurally_equal(&kb, &bare_ref, &nullary_fn));
        assert!(views_structurally_equal(&kb, &nullary_fn, &bare_ref));
        assert!(views_structurally_equal(&kb, &bare_ref, &entity_val));
        assert!(views_structurally_equal(&kb, &bare_ref, &ctor_occ));
        assert!(views_structurally_equal(&kb, &entity_val, &ctor_occ));
    }

    /// THE ROW CZJ2N MOVES. Its predecessor asserted the opposite —
    /// `!views_structurally_equal(plain_ref, plain_fn)` — and was green: a nullary
    /// NON-constructor kept two terms, which is why `rule holds :- b(1)` could not
    /// answer `:- holds()`.
    ///
    /// BACKED OUT (restore the `is_constructor_symbol` gate in
    /// `KnowledgeBase::nullary_canon`, or the `ViewHead::Ref` arm in
    /// `functor_view_head`): both assertions here fail; the constructor row above and
    /// the sort row below pass either way.
    #[test]
    fn a_nullary_non_constructor_is_one_term_with_its_bare_spelling() {
        let (mut kb, _, plain, _) = kb_with_symbols();
        let plain_ref = kb.alloc(Term::Ref(plain));
        let plain_fn = kb.alloc(Term::Fn {
            functor: plain,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        assert_eq!(
            plain_ref, plain_fn,
            "`plain` and `plain()` are ONE TermId — the storage canon, ungated by \
             constructor-hood"
        );
        assert!(matches!(
            plain_fn.head(&kb),
            ViewHead::Functor { functor: s, pos_arity: 0, named_arity: 0 } if s == plain
        ));
        assert!(views_structurally_equal(&kb, &plain_ref, &plain_fn));
    }

    /// THE EXCEPTION, and it is a decision rather than an oversight: a name with a TYPE
    /// reading keeps both spellings, because §8.3 and WI-391/WI-387 give them different
    /// meanings there — `Ref(S)` is the dispatch WILDCARD a `provides Spec[T = T]`
    /// lowers to, a nullary `Fn{S}` the CONCRETE spec identity `sort_inst_to_value`
    /// builds. `KnowledgeBase::register_self_sort`'s note records the same thing from
    /// the other side (24 tests failed `expected Type, got WorkItem` when a
    /// free-standing entity's name term was re-spelled).
    ///
    /// MEASURED: dropping the `has_kind(Sort)` test from `nullary_canon` made 792
    /// symbols change spelling and the STDLIB FAILED TO LOAD —
    /// `anthill.prelude.FiniteCollection.collect` stopped covering its own `requires`.
    ///
    /// AND THEN IT WAS DROPPED (WI-20260902-JB6RS): once dispatch read the wildcard off the
    /// symbol's role (WI-20260829-7QVD5) the stdlib loaded without it, and the split the
    /// test was measured holding up was the value/type one, which now lives between a
    /// constructor's instance and its type face. The row pins the ONE term.
    #[test]
    fn a_nullary_sort_name_keeps_both_spellings() {
        let (mut kb, _, _, shape) = kb_with_symbols();
        let shape_ref = kb.alloc(Term::Ref(shape));
        let shape_fn = kb.alloc(Term::Fn {
            functor: shape,
            pos_args: SmallVec::new(),
            named_args: SmallVec::new(),
        });
        assert_eq!(
            shape_ref, shape_fn,
            "since WI-20260902-JB6RS a sort's nullary application IS its bare name, one term (kernel-language.md §6): the wildcard is read off the symbol's ROLE (WI-20260829-7QVD5), never off the store"
        );
        // AND THE SPLIT IS AT THE STORE ONLY — the VIEW merges them, which is stated
        // here because it is a real narrowing of where the distinction lives and it
        // was not obvious. `functor_view_head` no longer has a second head to give a
        // bare name, so both spellings read as `Functor{S, 0, 0}` and compare
        // structurally equal. `sort_inst_to_value` builds each deliberately, by the
        // symbol's role; dispatch's wildcard test `impl_param_ref` reads the same role
        // through the view, in either spelling (WI-20260829-7QVD5). That the stdlib
        // loads is the measurement that no type-level reader needs the store's split.
        assert!(
            views_structurally_equal(&kb, &shape_ref, &shape_fn),
            "the VIEW merges what the STORE keeps apart — see above"
        );
    }
}

#[cfg(test)]
mod wi520_tests {
    //! WI-520 — a reflect-`Expr` `Instantiation`/`Bottom` occurrence reads through
    //! the SAME head as its `occurrence_to_term` twin (`Term::Fn{name}` /
    //! `Term::Bottom`) instead of collapsing to `Opaque`. So `views_structurally_equal`
    //! (the single WI-486 comparator) compares two such occurrences structurally,
    //! and an `Instantiation` occurrence matches its own materialized term.
    use super::*;
    use crate::kb::node_occurrence::occurrence_to_term;
    use crate::kb::term::Literal;
    use crate::span::{SourceId, SourceSpan};
    use std::rc::Rc;

    fn span() -> SourceSpan {
        SourceSpan::new(SourceId::from_raw(0), 0, 0)
    }

    fn inst(name: Symbol, key: Symbol, child: Expr) -> Rc<NodeOccurrence> {
        NodeOccurrence::new_expr(
            Expr::Instantiation {
                name,
                pos_args: Vec::new(),
                named_args: vec![(key, NodeOccurrence::new_expr(child, span(), None))],
            },
            span(),
            None,
        )
    }

    #[test]
    fn instantiation_reads_like_its_term_twin_and_compares_structurally() {
        let mut kb = KnowledgeBase::new();
        let foo = kb.intern("Foo");
        let x = kb.intern("x");

        let a = inst(foo, x, Expr::Const(Literal::Int(1)));
        let b = inst(foo, x, Expr::Const(Literal::Int(1))); // structurally equal
        let c = inst(foo, x, Expr::Const(Literal::Int(2))); // distinct child

        let av = Value::Node(Rc::clone(&a));
        // Head is the SAME `Functor` head its term twin produces — NOT `Opaque`.
        assert!(matches!(av.head(&kb), ViewHead::Functor { functor: s, .. } if s == foo));
        let twin = occurrence_to_term(&mut kb, &a);
        assert_eq!(av.head(&kb).functor_sym(), twin.head(&kb).functor_sym());

        // Two structurally-equal instantiations compare equal; a distinct one not.
        assert!(views_structurally_equal(&kb, &av, &Value::Node(b)));
        assert!(!views_structurally_equal(&kb, &av, &Value::Node(c)));
    }

    /// A constructor reads, as a term, in the canonical entity form whatever spelling it
    /// is written in — positional, mixed, or all named out of declaration order: one
    /// head, one key order and one child per field, and the node matches the term its
    /// own twin builds. The view's four readers and `try_occurrence_to_term` are held to
    /// each other here, where the integration rows (`wi_cr6gd_clause_defined_call_test`,
    /// `wi_12vzb_constructor_named_out_of_order_test`) drive each through its own
    /// consumer.
    ///
    /// CONTROL — with `positional_ctor_fields` answering `None` the three positional
    /// spellings head `pos_arity: 2` / `1` and this fails on its first assertion. With
    /// `named_out_of_declared_order` answering `false` the fourth, `pair(b: 2, a: 7)`,
    /// fails on its key order — its head and its children by name pass, the order of
    /// the named arguments changing neither. The last block, a functor with no declared
    /// field, passes either way by design.
    #[test]
    fn a_constructor_reads_as_its_canonical_entity_and_as_its_twin() {
        let mut kb = KnowledgeBase::new();
        let pair = kb.intern("Pair.pair");
        let (a, b) = (kb.intern("a"), kb.intern("b"));
        kb.register_entity_fields(pair, vec![a, b]);
        let lit = |n: i64| NodeOccurrence::new_expr(Expr::Const(Literal::Int(n)), span(), None);
        let ctor = |name: Symbol,
                    pos: Vec<Rc<NodeOccurrence>>,
                    named: Vec<(Symbol, Rc<NodeOccurrence>)>| {
            NodeOccurrence::new_expr(
                Expr::Constructor {
                    name,
                    pos_args: pos,
                    named_args: named,
                    from_projection: false,
                    recv_type: None,
                    type_args: Vec::new(),
                },
                span(),
                None,
            )
        };
        let int_at = |kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, field: Symbol| match occ
            .named_arg(kb, field)
            .map(|item| item.head(kb))
        {
            Some(ViewHead::Const(Literal::Int(n))) => Some(n),
            _ => None,
        };

        let canonical = ctor(pair, vec![], vec![(a, lit(7)), (b, lit(2))]);
        let canonical_twin = occurrence_to_term(&mut kb, &canonical);
        // `pair(7, 2)`, `pair(7, b: 2)`, `pair(2, a: 7)` — which puts 2 in `b` — and
        // `pair(b: 2, a: 7)`.
        let written = [
            ctor(pair, vec![lit(7), lit(2)], vec![]),
            ctor(pair, vec![lit(7)], vec![(b, lit(2))]),
            ctor(pair, vec![lit(2)], vec![(a, lit(7))]),
            ctor(pair, vec![], vec![(b, lit(2)), (a, lit(7))]),
        ];
        for occ in &written {
            assert!(
                matches!(
                    occ.head(&kb),
                    ViewHead::Functor { functor: f, pos_arity: 0, named_arity: 2 } if f == pair
                ),
                "{:?}",
                occ.head(&kb)
            );
            assert_eq!(occ.named_keys(&kb), vec![a, b]);
            assert!(occ.pos_arg(&kb, 0).is_none());
            assert_eq!((int_at(&kb, occ, a), int_at(&kb, occ, b)), (Some(7), Some(2)));
            assert!(views_structurally_equal(&kb, occ, &canonical));
            assert_eq!(occurrence_to_term(&mut kb, occ), canonical_twin);
            assert!(kb.match_view(canonical_twin, occ).is_some());
        }

        // A functor that declares no field has nothing to name a position by, and no
        // order to put a name in.
        let free = kb.intern("free");
        let loose = ctor(free, vec![lit(1), lit(2)], vec![]);
        assert!(matches!(
            loose.head(&kb),
            ViewHead::Functor { pos_arity: 2, named_arity: 0, .. }
        ));
        assert!(loose.pos_arg(&kb, 1).is_some());
        assert!(loose.named_keys(&kb).is_empty());
        let labelled = ctor(free, vec![], vec![(b, lit(2)), (a, lit(7))]);
        assert_eq!(labelled.named_keys(&kb), vec![b, a]);
    }

    #[test]
    fn bottom_occurrence_reads_as_bottom_not_opaque() {
        let kb = KnowledgeBase::new();
        let a = Value::Node(NodeOccurrence::new_expr(Expr::Bottom, span(), None));
        let b = Value::Node(NodeOccurrence::new_expr(Expr::Bottom, span(), None));
        assert!(matches!(a.head(&kb), ViewHead::Bottom));
        assert!(views_structurally_equal(&kb, &a, &b));
    }
}
